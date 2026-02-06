import TamaleanMinimal.BackwardSolverCore

/-!
# Automatic Source Generation from Protocol Rules

This file implements automatic source generation from protocol rule specifications.
Instead of manually implementing sources for each protocol rule, we:
1. Define rules as data (ProtocolRuleSpec)
2. Automatically derive sources by syntactic analysis

## Key Design

A `ProtocolRuleSpec` captures all syntactic information about a rule:
- `name`: Human-readable rule name
- `numVars`: Number of variables used in the rule (for fresh metavar allocation)
- `premise`: List of facts consumed by the rule
- `actions`: List of actions emitted by the rule
- `conclusion`: List of facts produced by the rule
- `freshVars`: List of variable indices that must be fresh (from Fr premises)
- `constVars`: List of variable indices that must be constants
- `isProtocolNonceVars`: List of variable indices that are protocol nonces

The backward search then:
- For a fact goal F: Find all rules R whose conclusion contains a fact matching F
- For an action goal A: Find all rules R whose actions contain an action matching A
- Generate sources by unifying the goal with the rule's pattern

This eliminates the error-prone manual source implementation.
-/

-- ============================================================================
-- Variable References (indices into the rule's variable array)
-- ============================================================================

/-- A variable reference in a rule pattern. Variables are numbered 0, 1, 2, ... -/
abbrev VarRef := Nat

-- ============================================================================
-- Term Patterns (symbolic terms with variable references)
-- ============================================================================

/-- A term pattern used in rule specifications.
    Variables are represented by their index. -/
inductive TermPattern where
  | var : VarRef → TermPattern
  | const : String → TermPattern
  | hash : TermPattern → TermPattern
  | senc : TermPattern → TermPattern → TermPattern
  | pair : TermPattern → TermPattern → TermPattern
  deriving DecidableEq, Repr, BEq

/-- Convert a TermPattern to a SymTerm, mapping variable references to metavars -/
def TermPattern.toSymTerm (p : TermPattern) (baseVar : Nat) : SymTerm :=
  match p with
  | .var n => .metaVar (baseVar + n)
  | .const s => .const s
  | .hash t => .hash (t.toSymTerm baseVar)
  | .senc m k => .senc (m.toSymTerm baseVar) (k.toSymTerm baseVar)
  | .pair x y => .pair (x.toSymTerm baseVar) (y.toSymTerm baseVar)

def TermPattern.toString : TermPattern → String
  | .var n => s!"?v{n}"
  | .const s => s!"${s}"
  | .hash t => s!"h({t.toString})"
  | .senc m k => s!"senc({m.toString}, {k.toString})"
  | .pair x y => s!"<{x.toString}, {y.toString}>"

instance : ToString TermPattern := ⟨TermPattern.toString⟩

-- ============================================================================
-- Fact Patterns (for premise and conclusion)
-- ============================================================================

/-- Pattern for Tamarin facts in rule specifications -/
inductive FactPattern where
  | In : TermPattern → FactPattern
  | Out : TermPattern → FactPattern
  | Fr : TermPattern → FactPattern
  | KD : TermPattern → FactPattern
  | KU : TermPattern → FactPattern
  -- Protocol-specific facts use a generic extensible encoding
  | Ext : String → List TermPattern → FactPattern
  deriving DecidableEq, Repr, BEq

def FactPattern.toSymFact (f : FactPattern) (baseVar : Nat) : SymTamarinFact :=
  match f with
  | .In t => .In (t.toSymTerm baseVar)
  | .Out t => .Out (t.toSymTerm baseVar)
  | .Fr t => .Fr (t.toSymTerm baseVar)
  | .KD t => .KD (t.toSymTerm baseVar)
  | .KU t => .KU (t.toSymTerm baseVar)
  | .Ext name ts => .Ext name.hash.toNat (ts.map (·.toSymTerm baseVar))

def FactPattern.toString : FactPattern → String
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .Ext name ts => s!"{name}({ts})"

instance : ToString FactPattern := ⟨FactPattern.toString⟩

-- ============================================================================
-- Action Patterns (for action labels)
-- ============================================================================

/-- Pattern for action facts in rule specifications -/
inductive ActionPattern where
  | Fresh : TermPattern → ActionPattern
  | K : TermPattern → ActionPattern
  | KU : TermPattern → ActionPattern
  -- Protocol-specific actions use a generic extensible encoding
  | Ext : String → List TermPattern → ActionPattern
  deriving DecidableEq, Repr, BEq

def ActionPattern.toSymAction (a : ActionPattern) (baseVar : Nat) : SymActionFact :=
  match a with
  | .Fresh t => .Fresh (t.toSymTerm baseVar)
  | .K t => .K (t.toSymTerm baseVar)
  | .KU t => .KU (t.toSymTerm baseVar)
  | .Ext name ts => .Ext name.hash.toNat (ts.map (·.toSymTerm baseVar))

def ActionPattern.toString : ActionPattern → String
  | .Fresh t => s!"Fresh({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Ext name ts => s!"{name}({ts})"

instance : ToString ActionPattern := ⟨ActionPattern.toString⟩

-- ============================================================================
-- Protocol Rule Specification
-- ============================================================================

/-- A data-level specification of a protocol rule.
    This captures all syntactic information needed for automatic source generation. -/
structure ProtocolRuleSpec where
  /-- Human-readable name for the rule -/
  name : String
  /-- Number of variables used in this rule (for fresh metavar allocation) -/
  numVars : Nat
  /-- Facts consumed by the rule (premise) -/
  premise : List FactPattern
  /-- Actions emitted by the rule (action label) -/
  actions : List ActionPattern
  /-- Facts produced by the rule (conclusion) -/
  conclusion : List FactPattern
  /-- Variable indices that must be fresh (from Fr premises) -/
  freshVars : List VarRef := []
  /-- Variable indices that must be constants -/
  constVars : List VarRef := []
  /-- Variable indices that are protocol nonces (attacker cannot generate) -/
  protocolNonceVars : List VarRef := []
  deriving Repr

def ProtocolRuleSpec.toString (r : ProtocolRuleSpec) : String :=
  s!"{r.name}: {r.premise} --{r.actions}--> {r.conclusion}"

instance : ToString ProtocolRuleSpec := ⟨ProtocolRuleSpec.toString⟩

-- ============================================================================
-- Unification between SymTamarinFact and FactPattern
-- ============================================================================

/-- Try to unify a SymTamarinFact with a FactPattern.
    Returns the updated constraint system if successful. -/
def unifyFactWithPattern (fact : SymTamarinFact) (pattern : FactPattern)
    (cs : ConstraintSystem) (baseVar : Nat) : Option ConstraintSystem :=
  let patFact := pattern.toSymFact baseVar
  match fact, patFact with
  | .In t1, .In t2 => cs.unify t1 t2
  | .Out t1, .Out t2 => cs.unify t1 t2
  | .Fr t1, .Fr t2 => cs.unify t1 t2
  | .KD t1, .KD t2 => cs.unify t1 t2
  | .KU t1, .KU t2 => cs.unify t1 t2
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      ts1.zip ts2 |>.foldlM (fun cs (t1, t2) => cs.unify t1 t2) cs
    else none
  | _, _ => none

/-- Try to unify a SymActionFact with an ActionPattern.
    Returns the updated constraint system if successful. -/
def unifyActionWithPattern (action : SymActionFact) (pattern : ActionPattern)
    (cs : ConstraintSystem) (baseVar : Nat) : Option ConstraintSystem :=
  let patAction := pattern.toSymAction baseVar
  match action, patAction with
  | .Fresh t1, .Fresh t2 => cs.unify t1 t2
  | .K t1, .K t2 => cs.unify t1 t2
  | .KU t1, .KU t2 => cs.unify t1 t2
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      ts1.zip ts2 |>.foldlM (fun cs (t1, t2) => cs.unify t1 t2) cs
    else none
  | _, _ => none

-- ============================================================================
-- Automatic Source Generation
-- ============================================================================

/-- Generate a source from a rule for a given fact goal.
    Finds the first fact in the conclusion that matches the goal. -/
def generateFactSource (rule : ProtocolRuleSpec) (goal : SymTamarinFact)
    (cs : ConstraintSystem) : Option SourceResult := do
  -- Allocate fresh metavars for the rule's variables
  let baseVar := cs.nextMetaVar
  let cs' := { cs with nextMetaVar := cs.nextMetaVar + rule.numVars }

  -- Find a matching fact in the conclusion
  let matchingFact ← rule.conclusion.findSome? fun pat =>
    unifyFactWithPattern goal pat cs' baseVar

  -- Claim Fr for fresh variables
  let cs'' ← rule.freshVars.foldlM (fun cs v =>
    cs.claimFr (.metaVar (baseVar + v))) matchingFact

  -- Add freshness constraints
  let cs''' := rule.freshVars.foldl (fun cs v =>
    cs.addConstraint (.isFresh (baseVar + v))) cs''

  -- Add const constraints
  let cs'''' := rule.constVars.foldl (fun cs v =>
    cs.addConstraint (.isConst (baseVar + v))) cs'''

  -- Add protocol nonce constraints
  let cs5 := rule.protocolNonceVars.foldl (fun cs v =>
    cs.addConstraint (.isProtocolNonce (baseVar + v))) cs''''

  guard cs5.constraintsOk

  -- Convert actions to SymActionFacts
  let emittedActions := rule.actions.map (·.toSymAction baseVar)

  -- Convert non-Fr premises to new goals
  let newGoals := rule.premise.filterMap fun pat =>
    match pat with
    | .Fr _ => none  -- Fr is handled by claiming
    | _ => some (.factSource (pat.toSymFact baseVar))

  return {
    name := rule.name
    emittedActions := emittedActions
    newGoals := newGoals
    cs := cs5
  }

/-- Generate a source from a rule for a given action goal.
    Checks if any action in the rule matches the goal. -/
def generateActionSource (rule : ProtocolRuleSpec) (goal : SymActionFact)
    (cs : ConstraintSystem) : Option SourceResult := do
  -- Allocate fresh metavars for the rule's variables
  let baseVar := cs.nextMetaVar
  let cs' := { cs with nextMetaVar := cs.nextMetaVar + rule.numVars }

  -- Find a matching action in the rule's action label
  let matchingAction ← rule.actions.findSome? fun pat =>
    unifyActionWithPattern goal pat cs' baseVar

  -- Claim Fr for fresh variables
  let cs'' ← rule.freshVars.foldlM (fun cs v =>
    cs.claimFr (.metaVar (baseVar + v))) matchingAction

  -- Add freshness constraints
  let cs''' := rule.freshVars.foldl (fun cs v =>
    cs.addConstraint (.isFresh (baseVar + v))) cs''

  -- Add const constraints
  let cs'''' := rule.constVars.foldl (fun cs v =>
    cs.addConstraint (.isConst (baseVar + v))) cs'''

  -- Add protocol nonce constraints
  let cs5 := rule.protocolNonceVars.foldl (fun cs v =>
    cs.addConstraint (.isProtocolNonce (baseVar + v))) cs''''

  guard cs5.constraintsOk

  -- Convert ALL actions to SymActionFacts (the whole label is emitted)
  let emittedActions := rule.actions.map (·.toSymAction baseVar)

  -- Convert non-Fr premises to new goals
  let newGoals := rule.premise.filterMap fun pat =>
    match pat with
    | .Fr _ => none
    | _ => some (.factSource (pat.toSymFact baseVar))

  return {
    name := rule.name
    emittedActions := emittedActions
    newGoals := newGoals
    cs := cs5
  }

/-- Generate all fact sources from a list of rules -/
def generateFactSources (rules : List ProtocolRuleSpec) (goal : SymTamarinFact)
    (cs : ConstraintSystem) : List SourceResult :=
  rules.filterMap fun rule => generateFactSource rule goal cs

/-- Generate all action sources from a list of rules -/
def generateActionSources (rules : List ProtocolRuleSpec) (goal : SymActionFact)
    (cs : ConstraintSystem) : List SourceResult :=
  rules.filterMap fun rule => generateActionSource rule goal cs

-- ============================================================================
-- Protocol Configuration from Rule Specs
-- ============================================================================

/-- Create a ProtocolBackwardConfig from a list of rule specifications.
    This automatically generates sources based on syntactic analysis of the rules. -/
def protocolConfigFromRules (rules : List ProtocolRuleSpec) : ProtocolBackwardConfig where
  protocolFactSources := fun fact cs =>
    generateFactSources rules fact cs
  protocolActionSources := fun action cs =>
    generateActionSources rules action cs

-- ============================================================================
-- MinimalPSK Protocol Rules as Specifications
-- ============================================================================

/-- Protocol-specific fact names for MinimalPSK -/
def pskFactName := "Psk"
def setupIFactName := "Setup_I"
def setupRFactName := "Setup_R"
def stI1FactName := "St_I_1"
def stR1FactName := "St_R_1"
def stI2FactName := "St_I_2"
def stR2FactName := "St_R_2"

/-- Protocol-specific action names for MinimalPSK -/
def registerActionName := "Register"
def revealActionName := "Reveal"
def runningActionName := "Running"
def commitActionName := "Commit"
def secretActionName := "Secret"
def honestActionName := "Honest"
def finishActionName := "Finish"

/-- Helper to create protocol-specific fact patterns -/
def pskFact (a b psk : TermPattern) : FactPattern :=
  .Ext pskFactName [a, b, psk]

def setupIFact (i sid r psk : TermPattern) : FactPattern :=
  .Ext setupIFactName [i, sid, r, psk]

def setupRFact (r sid i psk : TermPattern) : FactPattern :=
  .Ext setupRFactName [r, sid, i, psk]

def stI1Fact (i sid r psk n : TermPattern) : FactPattern :=
  .Ext stI1FactName [i, sid, r, psk, n]

def stR1Fact (r sid i psk n : TermPattern) : FactPattern :=
  .Ext stR1FactName [r, sid, i, psk, n]

def stI2Fact (i sid r psk n : TermPattern) : FactPattern :=
  .Ext stI2FactName [i, sid, r, psk, n]

def stR2Fact (r sid i psk n : TermPattern) : FactPattern :=
  .Ext stR2FactName [r, sid, i, psk, n]

/-- Helper to create protocol-specific action patterns -/
def registerAction (a b psk : TermPattern) : ActionPattern :=
  .Ext registerActionName [a, b, psk]

def revealAction (x : TermPattern) : ActionPattern :=
  .Ext revealActionName [x]

def runningAction (role peer data : TermPattern) : ActionPattern :=
  .Ext runningActionName [role, peer, data]

def commitAction (role peer data : TermPattern) : ActionPattern :=
  .Ext commitActionName [role, peer, data]

def secretAction (a b s : TermPattern) : ActionPattern :=
  .Ext secretActionName [a, b, s]

def honestAction (x : TermPattern) : ActionPattern :=
  .Ext honestActionName [x]

def finishAction : ActionPattern :=
  .Ext finishActionName []

/-- MinimalPSK protocol rules as specifications.
    Variable convention:
    - Rule-specific variables are numbered starting from 0
    - Each rule documents its variable mapping -/
def minimalPSKRules : List ProtocolRuleSpec := [
  -- registerPsk: Fr(psk) --[Register(A,B,psk)]--> Psk(A,B,psk)
  -- Variables: 0=A, 1=B, 2=psk
  { name := "registerPsk"
    numVars := 3
    premise := [.Fr (.var 2)]
    actions := [registerAction (.var 0) (.var 1) (.var 2)]
    conclusion := [pskFact (.var 0) (.var 1) (.var 2)]
    freshVars := [2]
    constVars := [0, 1]
  },

  -- revealPsk: Psk(A,B,psk) --[Reveal(A), Reveal(B)]--> Out(psk)
  -- Variables: 0=A, 1=B, 2=psk
  { name := "revealPsk"
    numVars := 3
    premise := [pskFact (.var 0) (.var 1) (.var 2)]
    actions := [revealAction (.var 0), revealAction (.var 1)]
    conclusion := [.Out (.var 2)]
  },

  -- initA: Fr(sid) + Psk(I,R,psk) --> Setup_I(I,sid,R,psk) + Psk(I,R,psk)
  -- Variables: 0=I, 1=sid, 2=R, 3=psk
  { name := "initA"
    numVars := 4
    premise := [.Fr (.var 1), pskFact (.var 0) (.var 2) (.var 3)]
    actions := []
    conclusion := [setupIFact (.var 0) (.var 1) (.var 2) (.var 3),
                   pskFact (.var 0) (.var 2) (.var 3)]
    freshVars := [1]
    constVars := [0, 2]
  },

  -- initB: Fr(sid) + Psk(I,R,psk) --> Setup_R(R,sid,I,psk) + Psk(I,R,psk)
  -- Variables: 0=I, 1=sid, 2=R, 3=psk
  { name := "initB"
    numVars := 4
    premise := [.Fr (.var 1), pskFact (.var 0) (.var 2) (.var 3)]
    actions := []
    conclusion := [setupRFact (.var 2) (.var 1) (.var 0) (.var 3),
                   pskFact (.var 0) (.var 2) (.var 3)]
    freshVars := [1]
    constVars := [0, 2]
  },

  -- i1Send: Setup_I(I,sid,R,psk) + Fr(n) --[Running('R','I',<<I,R>,n>)]--> St_I_1(I,sid,R,psk,n) + Out(senc(<"1",n>,psk))
  -- Variables: 0=I, 1=sid, 2=R, 3=psk, 4=n
  { name := "i1Send"
    numVars := 5
    premise := [setupIFact (.var 0) (.var 1) (.var 2) (.var 3), .Fr (.var 4)]
    actions := [runningAction (.const "R") (.const "I")
                (.pair (.pair (.var 0) (.var 2)) (.var 4))]
    conclusion := [stI1Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4),
                   .Out (.senc (.pair (.const "1") (.var 4)) (.var 3))]
    freshVars := [4]
  },

  -- r1Receive: Setup_R(R,sid,I,psk) + In(senc(<"1",n>,psk)) --> St_R_1(R,sid,I,psk,n)
  -- Variables: 0=R, 1=sid, 2=I, 3=psk, 4=n
  { name := "r1Receive"
    numVars := 5
    premise := [setupRFact (.var 0) (.var 1) (.var 2) (.var 3),
                .In (.senc (.pair (.const "1") (.var 4)) (.var 3))]
    actions := []
    conclusion := [stR1Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
  },

  -- b2Send: St_R_1(R,sid,I,psk,n) --[Secret(R,I,n), Running('I','R',<<I,R>,n>), Commit('R','I',<<I,R>,n>), Honest(R), Honest(I)]-->
  --         St_R_2(R,sid,I,psk,n) + Out(senc(<"2",h(n)>,psk))
  -- Variables: 0=R, 1=sid, 2=I, 3=psk, 4=n
  { name := "b2Send"
    numVars := 5
    premise := [stR1Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
    actions := [secretAction (.var 0) (.var 2) (.var 4),
                runningAction (.const "I") (.const "R") (.pair (.pair (.var 2) (.var 0)) (.var 4)),
                commitAction (.const "R") (.const "I") (.pair (.pair (.var 2) (.var 0)) (.var 4)),
                honestAction (.var 0),
                honestAction (.var 2)]
    conclusion := [stR2Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4),
                   .Out (.senc (.pair (.const "2") (.hash (.var 4))) (.var 3))]
    -- n is a protocol nonce (created by initiator, received by responder)
    protocolNonceVars := [4]
  },

  -- a2Receive: St_I_1(I,sid,R,psk,n) + In(senc(<"2",h(n)>,psk)) --[Finish, Secret(I,R,n), Commit('I','R',<<I,R>,n>), Honest(I), Honest(R)]-->
  --            St_I_2(I,sid,R,psk,n)
  -- Variables: 0=I, 1=sid, 2=R, 3=psk, 4=n
  { name := "a2Receive"
    numVars := 5
    premise := [stI1Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4),
                .In (.senc (.pair (.const "2") (.hash (.var 4))) (.var 3))]
    actions := [finishAction,
                secretAction (.var 0) (.var 2) (.var 4),
                commitAction (.const "I") (.const "R") (.pair (.pair (.var 0) (.var 2)) (.var 4)),
                honestAction (.var 0),
                honestAction (.var 2)]
    conclusion := [stI2Fact (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)]
    -- n is a protocol nonce (created by initiator)
    protocolNonceVars := [4]
  }
]

/-- MinimalPSK protocol configuration derived automatically from rules -/
def minimalPSKConfig : ProtocolBackwardConfig :=
  protocolConfigFromRules minimalPSKRules

-- ============================================================================
-- Test: Verify auto-generated sources
-- ============================================================================

#eval! do
  IO.println "=== Testing auto-generated sources ==="

  -- Test: Sources for Out(psk)
  let cs : ConstraintSystem := { nextMetaVar := 1 }
  let psk := SymTerm.metaVar 0
  let outGoal := SymTamarinFact.Out psk

  let sources := minimalPSKConfig.protocolFactSources outGoal cs
  IO.println s!"\nSources for Out(?0): {sources.length}"
  for src in sources do
    IO.println s!"  - {src.name}: {src.newGoals.length} new goals, {src.emittedActions.length} actions"

  -- Test: Sources for Secret action
  let cs2 : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mS := SymTerm.metaVar 2
  let secretGoal := SymActionFact.Ext secretActionName.hash.toNat [mA, mB, mS]

  let actionSources := minimalPSKConfig.protocolActionSources secretGoal cs2
  IO.println s!"\nSources for Secret(?0, ?1, ?2): {actionSources.length}"
  for src in actionSources do
    IO.println s!"  - {src.name}: {src.newGoals.length} new goals, {src.emittedActions.length} actions"

-- ============================================================================
-- Trace Contradiction Check for Secrecy Properties
-- ============================================================================

/-- Helper: Check if two SymActionFacts match (modulo substitution) -/
def extActionMatches (a1 a2 : SymActionFact) (σ : Substitution) : Bool :=
  match a1.applySubst σ, a2.applySubst σ with
  | .Ext n1 ts1, .Ext n2 ts2 =>
    n1 == n2 && ts1.length == ts2.length &&
    (ts1.zip ts2 |>.all fun (t1, t2) => t1.matchesPattern t2)
  | _, _ => false

/-- Check for Honest(X) ∧ Reveal(X) contradiction on the trace.
    This witnesses the existential in the secrecy lemma. -/
def checkSecrecyContradiction (actions : List SymActionFact) (σ : Substitution)
    : Option (SymActionFact × SymActionFact) :=
  let honestId := honestActionName.hash.toNat
  let revealId := revealActionName.hash.toNat
  actions.findSome? fun a1 =>
    match a1.applySubst σ with
    | .Ext n1 [x] =>
      if n1 == honestId then
        actions.findSome? fun a2 =>
          match a2.applySubst σ with
          | .Ext n2 [y] =>
            if n2 == revealId && x.matchesPattern y then
              some (a1, a2)
            else none
          | _ => none
      else none
    | _ => none

-- ============================================================================
-- Setup for Nonce Secrecy Backward Search
-- ============================================================================

/-- Setup the nonce_secrecy negation attack scenario.
    Goal: Secret(A,B,s) @ i ∧ K(s) @ j (attacker knows the secret)
    Contradiction: Honest(X) ∧ Reveal(X) on trace -/
def setupNonceSecrecyAuto : BackwardState :=
  let cs : ConstraintSystem := { nextMetaVar := 3 }
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mS := SymTerm.metaVar 2
  { goals := [.actionSource (SymActionFact.Ext secretActionName.hash.toNat [mA, mB, mS]),
              .actionSource (.K mS)]
    cs := cs
    traceActions := []
    resolvedGoals := []
    depth := 0
    checkContradiction := checkSecrecyContradiction
  }

-- ============================================================================
-- Test: Full Backward Search with Auto-Generated Sources
-- ============================================================================

#eval! do
  IO.println "\n=== Debug: Test contradiction check ==="
  -- Simulate what happens when b2Send and revealPsk are both on the trace
  let honestId := honestActionName.hash.toNat
  let revealId := revealActionName.hash.toNat
  IO.println s!"Honest hash: {honestId}"
  IO.println s!"Reveal hash: {revealId}"

  let x := SymTerm.metaVar 0
  let actions : List SymActionFact := [
    .Ext honestId [x],  -- Honest(X)
    .Ext revealId [x]   -- Reveal(X)
  ]
  let σ : Substitution := []

  match checkSecrecyContradiction actions σ with
  | some (a1, a2) => IO.println s!"✓ Found contradiction: {a1} vs {a2}"
  | none => IO.println "✗ No contradiction found"

#eval! do
  IO.println "\n=== Debug: Sources for KD(n) with new decomposition rules ==="
  let cs : ConstraintSystem := { nextMetaVar := 1 }
  let n := SymTerm.metaVar 0

  -- All sources for KD(n)
  let kdGoal := SymTamarinFact.KD n
  let kdSources := builtInKDFactSources n cs
  IO.println s!"Sources for KD(?0): {kdSources.length}"
  for src in kdSources do
    IO.println s!"  - {src.name}: goals={src.newGoals}"

  IO.println "\n=== Debug: Sources for KU(n) via coerce ==="
  let kuGoal := SymTamarinFact.KU n
  let kuSources := builtInKUFactSources n cs
  IO.println s!"Sources for KU(?0): {kuSources.length}"
  for src in kuSources do
    IO.println s!"  - {src.name}: goals={src.newGoals}"

-- NOTE: Full backward search with KD decomposition rules creates exponential branching.
-- The auto-generated sources are correct, but search efficiency requires pruning strategies
-- (e.g., only decomposing terms that appear in protocol Out patterns).
-- For now, we demonstrate that the sources are generated correctly.

