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

-- ============================================================================
-- Protocol-Aware Extraction Sources
-- ============================================================================

/-- Collect all Out patterns from protocol rules -/
def collectOutPatterns (rules : List ProtocolRuleSpec) : List (ProtocolRuleSpec × TermPattern) :=
  rules.foldl (fun acc rule =>
    let outPats := rule.conclusion.filterMap fun f =>
      match f with
      | .Out t => some (rule, t)
      | _ => none
    acc ++ outPats
  ) []

/-- Generate extraction source for KU(target) from an Out(senc(m, k)) pattern.
    If target can unify with a subterm of m, generate a source that:
    - Requires Out(senc(m, k)) from the rule's premises
    - Requires KU(k) for decryption -/
def generateExtractionSource (rule : ProtocolRuleSpec) (outPat : TermPattern)
    (target : SymTerm) (cs : ConstraintSystem) : List SourceResult :=
  match outPat with
  | .senc m k =>
    -- Check if target could be extracted from the plaintext m
    let baseVar := cs.nextMetaVar
    let cs' := { cs with nextMetaVar := cs.nextMetaVar + rule.numVars }
    -- Try to unify target with subterms of m
    let extractions := tryExtractSubterm m target k baseVar cs' rule
    extractions
  | _ => []
where
  /-- Try to extract target from a term pattern -/
  tryExtractSubterm (pat : TermPattern) (target : SymTerm) (key : TermPattern)
      (baseVar : Nat) (cs : ConstraintSystem) (rule : ProtocolRuleSpec) : List SourceResult :=
    -- Direct match
    let direct := tryUnify pat target key baseVar cs rule
    -- Nested extraction from pairs
    let nested := match pat with
      | .pair x y =>
        tryUnify x target key baseVar cs rule ++
        tryUnify y target key baseVar cs rule
      | _ => []
    direct ++ nested

  /-- Try to unify pattern with target and generate source -/
  tryUnify (pat : TermPattern) (target : SymTerm) (key : TermPattern)
      (baseVar : Nat) (cs : ConstraintSystem) (rule : ProtocolRuleSpec) : List SourceResult :=
    let patSym := pat.toSymTerm baseVar
    match cs.unify target patSym with
    | some cs' =>
      -- Apply rule constraints
      let cs'' := rule.freshVars.foldl (fun c v => c.addConstraint (.isFresh (baseVar + v))) cs'
      let cs''' := rule.constVars.foldl (fun c v => c.addConstraint (.isConst (baseVar + v))) cs''
      let cs4 := rule.protocolNonceVars.foldl (fun c v => c.addConstraint (.isProtocolNonce (baseVar + v))) cs'''
      if cs4.constraintsOk then
        -- Need: rule's premises (to get the Out) + KU(key) for decryption
        let premiseGoals := rule.premise.filterMap fun f =>
          match f with
          | .Fr _ => none
          | _ => some (.factSource (f.toSymFact baseVar))
        let keyGoal := BackwardGoal.factSource (.KU (key.toSymTerm baseVar))
        [{ name := s!"{rule.name}→sdec"
           emittedActions := rule.actions.map (·.toSymAction baseVar)
           newGoals := premiseGoals ++ [keyGoal]
           cs := cs4 }]
      else []
    | none => []

/-- Generate all extraction sources for KU(target) from protocol Out patterns -/
def generateExtractionSources (rules : List ProtocolRuleSpec) (target : SymTerm)
    (cs : ConstraintSystem) : List SourceResult :=
  let outPatterns := collectOutPatterns rules
  outPatterns.foldl (fun acc (rule, outPat) =>
    acc ++ generateExtractionSource rule outPat target cs
  ) []

/-- Create a ProtocolBackwardConfig from a list of rule specifications.
    This automatically generates sources based on syntactic analysis of the rules. -/
def protocolConfigFromRules (rules : List ProtocolRuleSpec) : ProtocolBackwardConfig where
  protocolFactSources := fun fact cs =>
    let directSources := generateFactSources rules fact cs
    -- For KU facts, also generate protocol-aware extraction sources
    let extractionSources := match fact with
      | .KU t => generateExtractionSources rules t cs
      | _ => []
    directSources ++ extractionSources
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

-- ============================================================================
-- Name Lookup for Pretty Printing
-- ============================================================================

/-- Map from hash IDs to human-readable names for facts -/
def factNameLookup : List (Nat × String) :=
  [ (pskFactName.hash.toNat, "Psk")
  , (setupIFactName.hash.toNat, "Setup_I")
  , (setupRFactName.hash.toNat, "Setup_R")
  , (stI1FactName.hash.toNat, "St_I_1")
  , (stR1FactName.hash.toNat, "St_R_1")
  , (stI2FactName.hash.toNat, "St_I_2")
  , (stR2FactName.hash.toNat, "St_R_2")
  ]

/-- Map from hash IDs to human-readable names for actions -/
def actionNameLookup : List (Nat × String) :=
  [ (registerActionName.hash.toNat, "Register")
  , (revealActionName.hash.toNat, "Reveal")
  , (runningActionName.hash.toNat, "Running")
  , (commitActionName.hash.toNat, "Commit")
  , (secretActionName.hash.toNat, "Secret")
  , (honestActionName.hash.toNat, "Honest")
  , (finishActionName.hash.toNat, "Finish")
  ]

/-- Look up a human-readable name for a hash ID -/
def lookupName (id : Nat) (lookup : List (Nat × String)) : String :=
  match lookup.find? (·.1 == id) with
  | some (_, name) => name
  | none => s!"Ext({id})"

/-- Format a list of terms without brackets -/
def formatTerms (ts : List SymTerm) : String :=
  ", ".intercalate (ts.map toString)

/-- Pretty print a SymTamarinFact with human-readable names -/
def prettyFact (f : SymTamarinFact) : String :=
  match f with
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .Ext n ts => s!"{lookupName n factNameLookup}({formatTerms ts})"

/-- Pretty print a SymActionFact with human-readable names -/
def prettyAction (a : SymActionFact) : String :=
  match a with
  | .Fresh t => s!"Fresh({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Ext n ts => s!"{lookupName n actionNameLookup}({formatTerms ts})"

/-- Pretty print a BackwardGoal with human-readable names -/
def prettyGoal (g : BackwardGoal) : String :=
  match g with
  | .actionSource a => s!"actionSource({prettyAction a})"
  | .factSource f => s!"factSource({prettyFact f})"

/-- Pretty print a Contradiction with human-readable names -/
def prettyContradiction (c : Contradiction) : String :=
  match c with
  | .noSource g => s!"noSource({prettyGoal g})"
  | .forbiddenClauseSatisfied fc => s!"forbiddenClauseSatisfied({fc.name})"
  | .constraintConflict => "constraintConflict"
  | .frLinearityViolation t => s!"frLinearityViolation({t})"
  | .cycle g => s!"cycle({prettyGoal g})"
  | .fuelExhausted g => s!"FUEL_EXHAUSTED({prettyGoal g})"
  | .openBranch g => s!"OPEN({prettyGoal g})"

/-- Pretty print a BackwardProofTree with human-readable names -/
partial def prettyPrintProofTree (tree : BackwardProofTree) (indent : Nat := 0) : IO Unit := do
  let pad := String.ofList (List.replicate (indent * 2) ' ')
  match tree with
  | .closed c => IO.println s!"{pad}✗ {prettyContradiction c}"
  | .caseSplit goal branches => do
    IO.println s!"{pad}? {prettyGoal goal}"
    for (name, subtree) in branches do
      IO.println s!"{pad}  ├─ {name}:"
      prettyPrintProofTree subtree (indent + 2)

-- ============================================================================
-- DOT Export for Visualization (Tamarin-style)
-- ============================================================================

/-- Escape special characters for DOT labels -/
def escapeDOT (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n"

/-- Get fill color for a closed branch based on contradiction type (Tamarin-style) -/
def closedFillColor : Contradiction → String
  | .fuelExhausted _ => "\"#FFD700\""  -- gold/orange for incomplete
  | .openBranch _ => "\"#FFFF99\""      -- light yellow for open
  | .noSource _ => "\"#98FB98\""        -- pale green for no source (leaf)
  | .forbiddenClauseSatisfied _ => "\"#90EE90\""  -- light green for attack contradicted
  | .constraintConflict => "\"#87CEEB\""  -- sky blue for constraint conflict
  | .frLinearityViolation _ => "\"#87CEEB\""  -- sky blue
  | .cycle _ => "\"#DDA0DD\""  -- plum for cycle

/-- Get node shape for a closed branch (Tamarin-style) -/
def closedShape : Contradiction → String
  | .noSource _ => "trapezium"  -- missing conclusion (no source = dead end)
  | .fuelExhausted _ => "ellipse"
  | .openBranch _ => "ellipse"
  | _ => "ellipse"  -- other closures

/-- Classify a goal for edge styling (Tamarin-style colors) -/
def goalEdgeStyle (g : BackwardGoal) : String :=
  match g with
  | .factSource (.KU _) => "color=\"orangered2\""  -- K-facts in orange-red
  | .factSource (.KD _) => "color=\"orangered2\""
  | .actionSource (.K _) => "color=\"orangered2\""
  | .actionSource (.KU _) => "color=\"orangered2\""
  | .factSource (.Fr _) => "color=\"blue3\""  -- Fresh facts in blue
  | .actionSource (.Fresh _) => "color=\"blue3\""
  | .factSource (.Out _) => "color=\"gray30\""  -- Out facts in gray
  | .factSource (.In _) => "style=\"bold\", weight=\"10.0\""  -- In facts bold (protocol)
  | _ => "color=\"gray50\""  -- Protocol-specific facts

/-- Convert BackwardProofTree to Graphviz DOT format (Tamarin-style visualization) -/
partial def BackwardProofTree.toDOT (tree : BackwardProofTree) : String :=
  let (nodes, edges, _) := go tree none 0
  let header := String.join [
    "digraph ProofTree {\n",
    "  // Tamarin-style proof tree visualization\n",
    "  rankdir=TB;\n",
    "  nodesep=0.3;\n",
    "  ranksep=0.3;\n",
    "  node [fontname=\"Helvetica\", fontsize=11];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]
  header ++ nodes ++ edges ++ "}\n"
where
  go (t : BackwardProofTree) (_parentGoal : Option BackwardGoal) (id : Nat) : String × String × Nat :=
    match t with
    | .closed c =>
      let label := escapeDOT (prettyContradiction c)
      let fillColor := closedFillColor c
      let shape := closedShape c
      let nodeStr := s!"  n{id} [label=\"{label}\", shape={shape}, style=filled, fillcolor={fillColor}];\n"
      (nodeStr, "", id + 1)
    | .caseSplit goal branches =>
      let label := escapeDOT (prettyGoal goal)
      -- Use ellipse shape for goal nodes (Tamarin-style)
      let nodeStr := s!"  n{id} [label=\"{label}\", shape=ellipse];\n"
      let myId := id
      -- Process all branches
      let (childNodes, childEdges, nextId) := branches.foldl (init := ("", "", id + 1)) fun acc (branchName, subtree) =>
        let (nodes, edges, currentId) := acc
        let (subNodes, subEdges, newId) := go subtree (some goal) currentId
        -- Apply edge styling based on goal type
        let edgeStyle := goalEdgeStyle goal
        let edge := s!"  n{myId} -> n{currentId} [label=\"{escapeDOT branchName}\", {edgeStyle}];\n"
        (nodes ++ subNodes, edges ++ edge ++ subEdges, newId)
      (nodeStr ++ childNodes, childEdges, nextId)

-- ============================================================================
-- Tamarin-style Constraint System DOT (shows rules with premises/conclusions)
-- ============================================================================

/-- A rule application in the proof graph visualization.
    Stores the rule name, premises (input facts), actions, and conclusions (output facts). -/
structure ProofRuleApp where
  id : Nat
  ruleName : String
  /-- Input facts consumed by this rule (premises) -/
  premises : List String
  /-- Action labels emitted by this rule -/
  actions : List String
  /-- Output facts produced by this rule (conclusions) -/
  conclusions : List String
  /-- Is this a KU (attacker knowledge) derivation? -/
  isKU : Bool := false
  /-- Is this an isend (coerce/send) rule? -/
  isIsend : Bool := false
  /-- The goal this rule satisfies (for correct edge drawing) -/
  satisfiesGoal : String := ""
  /-- Index of the rule whose premise this satisfies (for edge drawing) -/
  satisfiesRuleId : Option Nat := none

/-- Extract the fact name from a goal for display -/
def goalToFactString (g : BackwardGoal) : String :=
  match g with
  | .factSource f => prettyFact f
  | .actionSource a => prettyAction a

/-- Check if a goal is a KU fact -/
def isKUGoal (g : BackwardGoal) : Bool :=
  match g with
  | .factSource (.KU _) => true
  | _ => false

/-- Check if a rule name indicates isend/coerce -/
def isIsendRule (name : String) : Bool :=
  name == "coerce" || (name.splitOn "isend").length > 1

/-- Look up a protocol rule by name -/
def lookupRule (rules : List ProtocolRuleSpec) (name : String) : Option ProtocolRuleSpec :=
  rules.find? (·.name == name)

/-- Format a FactPattern for display with variable names -/
def formatFactPattern (f : FactPattern) : String :=
  match f with
  | .In t => s!"In({t})"
  | .Out t => s!"Out({t})"
  | .Fr t => s!"Fr({t})"
  | .KD t => s!"KD({t})"
  | .KU t => s!"KU({t})"
  | .Ext name ts => s!"{name}({", ".intercalate (ts.map toString)})"

/-- Format an ActionPattern for display -/
def formatActionPattern (a : ActionPattern) : String :=
  match a with
  | .Fresh t => s!"Fresh({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Ext name ts => s!"{name}({", ".intercalate (ts.map toString)})"

/-- Get all premises as strings from a rule spec -/
def getRulePremises (spec : ProtocolRuleSpec) : List String :=
  spec.premise.map formatFactPattern

/-- Get all actions as strings from a rule spec -/
def getRuleActions (spec : ProtocolRuleSpec) : List String :=
  spec.actions.map formatActionPattern

/-- Get all conclusions as strings from a rule spec -/
def getRuleConclusions (spec : ProtocolRuleSpec) : List String :=
  spec.conclusion.map formatFactPattern

/-- Result of extracting a single path through the proof tree -/
structure PathExtraction where
  /-- Rule applications along this path -/
  rules : List ProofRuleApp
  /-- The contradiction at the end of this path (if any) -/
  contradiction : Option Contradiction
  /-- Available branch choices at each step (for navigation) -/
  branchChoices : List (Nat × List String)  -- (step, available branches)
  /-- Next available rules at current position (for Tamarin-style exploration) -/
  nextRules : List String
  /-- Current goal being explored (for showing "what's next") -/
  currentGoal : Option String
  deriving Inhabited

/-- Extract premises from a subtree -/
def extractPremisesFromTree (t : BackwardProofTree) : List String :=
  match t with
  | .closed _ => []
  | .caseSplit goal _ => [goalToFactString goal]

/-- Extract a single path through the proof tree following specified branch choices.
    branchPath is a list of branch indices to follow at each choice point.
    Returns the path of rule applications and the final contradiction. -/
partial def extractPath (tree : BackwardProofTree) (branchPath : List Nat := []) : PathExtraction :=
  go tree branchPath 0 [] []
where
  go (t : BackwardProofTree) (path : List Nat) (nextId : Nat)
      (accRules : List ProofRuleApp) (accChoices : List (Nat × List String))
      : PathExtraction :=
    match t with
    | .closed c =>
      { rules := accRules, contradiction := some c, branchChoices := accChoices,
        nextRules := [], currentGoal := none }
    | .caseSplit goal branches =>
      if branches.isEmpty then
        { rules := accRules, contradiction := none, branchChoices := accChoices,
          nextRules := [], currentGoal := some (prettyGoal goal) }
      else
        -- Record available branches at this step
        let branchNames := branches.map (·.1)
        let choices := accChoices ++ [(accRules.length, branchNames)]
        -- Select which branch to follow
        let branchIdx := path.head?.getD 0
        let branchIdx' := if branchIdx < branches.length then branchIdx else 0
        match branches[branchIdx']? with
        | none =>
          { rules := accRules, contradiction := none, branchChoices := choices,
            nextRules := branchNames, currentGoal := some (prettyGoal goal) }
        | some (ruleName, subtree) =>
          -- Build the rule application
          let conclusion := goalToFactString goal
          let premises := extractPremisesFromTree subtree
          let isKU := isKUGoal goal
          let isIsend := isIsendRule ruleName
          let app : ProofRuleApp := {
            id := nextId
            ruleName := ruleName
            premises := premises
            actions := []
            conclusions := [conclusion]
            isKU := isKU
            isIsend := isIsend
          }
          go subtree (path.tail) (nextId + 1) (accRules ++ [app]) choices

/-- Helper for building closed nodes in DOT visualization -/
partial def buildClosedNodesHelper (t : BackwardProofTree) (id : Nat) : String × Nat :=
  match t with
  | .closed c =>
    let label := escapeDOT (prettyContradiction c)
    let fillColor := closedFillColor c
    let node := s!"  closed_{id} [label=\"{label}\", shape=ellipse, style=filled, fillcolor={fillColor}];\n"
    (node, id + 1)
  | .caseSplit _ branches =>
    branches.foldl (fun (acc, nextId) (_, subtree) =>
      let (subNodes, newId) := buildClosedNodesHelper subtree nextId
      (acc ++ subNodes, newId)
    ) ("", id)

/-- Generate Tamarin-style DOT with record nodes showing premises/actions/conclusions.
    Format matches Tamarin's visualization from PR #771:
    - Green record boxes for protocol rules: premises | rule_name[actions] | conclusions
    - Gray ellipses for !KU facts (attacker knowledge)
    - Black filled ellipses for isend rules
    - Dashed blue edges from KU nodes
    - Dashed red edges from isend nodes

    branchPath specifies which branches to follow at each choice point.
    maxDepth limits how many rules to show (for viewing partial proof states). -/
def BackwardProofTree.toTamarinDOT (tree : BackwardProofTree) (branchPath : List Nat := [])
    (maxDepth : Option Nat := none) : String :=
  let pathResult := extractPath tree branchPath
  -- Limit to maxDepth rules if specified
  let apps := match maxDepth with
    | some d => pathResult.rules.take d
    | none => pathResult.rules
  -- Only show contradiction if we're showing the full path
  let showContradiction := maxDepth.isNone || maxDepth.getD 0 >= pathResult.rules.length
  let header := String.join [
    "digraph ConstraintSystem {\n",
    "  // Tamarin-style constraint system visualization\n",
    "  rankdir=TB;\n",
    "  nodesep=0.5;\n",
    "  ranksep=0.7;\n",
    "  node [fontname=\"Helvetica\", fontsize=10];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]

  -- Build nodes and edges
  let (nodes, edges, _) := buildGraph apps
  -- Add the single closed node for this path and connect it (only if showing full path)
  let closedInfo := if showContradiction then
    match pathResult.contradiction with
    | some c =>
      let label := escapeDOT (prettyContradiction c)
      let fillColor := closedFillColor c
      let nodeId := apps.length
      let node := s!"  closed_{nodeId} [label=\"{label}\", shape=ellipse, style=filled, fillcolor={fillColor}];\n"
      -- Connect from the last rule
      let edge := if apps.isEmpty then "" else s!"  rule_{apps.length - 1} -> closed_{nodeId};\n"
      node ++ edge
    | none => ""
  else ""

  header ++ nodes ++ closedInfo ++ edges ++ "}\n"
where
  -- Escape for DOT record labels (need to escape | { } < > as well)
  escapeRecordLabel (s : String) : String :=
    s.replace "\\" "\\\\"
     |>.replace "\"" "\\\""
     |>.replace "|" "\\|"
     |>.replace "{" "\\{"
     |>.replace "}" "\\}"
     |>.replace "<" "\\<"
     |>.replace ">" "\\>"
     |>.replace "\n" "\\n"

  -- Build a record-style node for a protocol rule (green box)
  buildProtocolRuleNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    let premisesStr := if app.premises.isEmpty then " "
      else " | ".intercalate (app.premises.map escapeRecordLabel)
    let actionsStr := if app.actions.isEmpty then ""
      else s!"[{", ".intercalate (app.actions.map escapeRecordLabel)}]"
    let ruleStr := escapeRecordLabel app.ruleName ++ actionsStr
    let conclusionsStr := if app.conclusions.isEmpty then " "
      else " | ".intercalate (app.conclusions.map escapeRecordLabel)
    -- Record format: {premises | rule_name | conclusions}
    let label := "{" ++ premisesStr ++ "|" ++ ruleStr ++ "|" ++ conclusionsStr ++ "}"
    s!"  {nodeId} [label=\"{label}\", shape=record, style=filled, fillcolor=\"#90EE90\"];\n"

  -- Build a KU node (gray ellipse for attacker knowledge)
  buildKUNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    let label := if app.conclusions.isEmpty then app.ruleName
      else s!"!{app.conclusions.head!} @ #vk.{app.id}"
    s!"  {nodeId} [label=\"{escapeRecordLabel label}\", shape=ellipse, style=filled, fillcolor=\"#D3D3D3\"];\n"

  -- Build an isend node (black filled ellipse)
  buildIsendNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    -- Show what the isend is providing (the goal it satisfies)
    let goalStr := if app.satisfiesGoal.isEmpty then "?" else escapeRecordLabel app.satisfiesGoal
    let label := s!"isend: {goalStr}"
    s!"  {nodeId} [label=\"{label}\", shape=ellipse, style=filled, fillcolor=\"black\", fontcolor=\"white\"];\n"

  -- Build the appropriate node type
  buildNode (app : ProofRuleApp) : String :=
    if app.isIsend then buildIsendNode app
    else if app.isKU then buildKUNode app
    else buildProtocolRuleNode app

  -- Build edge with appropriate style
  buildEdge (fromId toId : Nat) (fromApp : ProofRuleApp) : String :=
    let style := if fromApp.isIsend then "style=dashed, color=\"red\""
      else if fromApp.isKU then "style=dashed, color=\"blue\""
      else ""
    if style.isEmpty then
      s!"  rule_{fromId} -> rule_{toId};\n"
    else
      s!"  rule_{fromId} -> rule_{toId} [{style}];\n"

  -- Build the complete graph
  buildGraph (apps : List ProofRuleApp) : String × String × Nat :=
    -- Create nodes for each rule application
    let nodes := apps.foldl (fun acc app => acc ++ buildNode app) ""

    -- Create edges: connect rules that share facts
    -- A rule's conclusion becomes another rule's premise
    let edges := apps.foldl (fun acc app =>
      -- Find rules whose premises match this rule's conclusions
      let outEdges := apps.foldl (fun edgeAcc otherApp =>
        if app.id != otherApp.id then
          -- Check if any conclusion of app matches a premise of otherApp
          let hasConnection := app.conclusions.any (fun c =>
            otherApp.premises.any (fun p => c == p))
          if hasConnection then
            edgeAcc ++ buildEdge app.id otherApp.id app
          else edgeAcc
        else edgeAcc
      ) ""
      acc ++ outEdges
    ) ""
    (nodes, edges, apps.length)

  -- Build closed nodes (contradictions at leaves)
  buildClosedNodes (t : BackwardProofTree) : String :=
    buildClosedNodesHelper t 0 |>.1

/-- Generate Tamarin-style DOT from pre-extracted rule applications.
    This allows external control over which rules to show.
    nextRules: available rules to explore next
    currentPath: the path taken so far (for generating clickable URLs)
    currentGoal: the goal at the current position (shown when apps is empty) -/
def BackwardProofTree.toTamarinDOTWithApps (_tree : BackwardProofTree) (apps : List ProofRuleApp)
    (contradiction : Option Contradiction) (showContradiction : Bool)
    (nextRules : List String := []) (currentPath : List String := []) (_fuel : Nat := 50)
    (currentGoal : Option String := none) : String :=
  let header := String.join [
    "digraph ConstraintSystem {\n",
    "  // Tamarin-style constraint system visualization\n",
    "  // Graph grows upward: newer nodes at top, initial goal at bottom\n",
    "  rankdir=BT;\n",
    "  nodesep=0.5;\n",
    "  ranksep=0.7;\n",
    "  node [fontname=\"Helvetica\", fontsize=10];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]
  let (nodes, edges, _) := buildGraphHelper apps
  -- Show initial goal node when no rules applied yet
  let initialGoalNode := if apps.isEmpty then
    match currentGoal with
    | some goal =>
      s!"  initial_goal [label=\"Goal: {escapeDOT goal}\", shape=ellipse, style=filled, fillcolor=\"#FFE4B5\"];\n"
    | none => ""
  else ""
  -- Metadata comment for JavaScript to parse next steps and current goal (not shown in graph)
  let nextStepsMetadata :=
    let rulesStr := if nextRules.isEmpty then "" else ", ".intercalate nextRules
    let pathStr := "/".intercalate currentPath
    let goalStr := currentGoal.getD ""
    s!"  // META_NEXT_RULES: {rulesStr}\n  // META_CURRENT_PATH: {pathStr}\n  // META_CURRENT_GOAL: {goalStr}\n"
  let closedInfo := if showContradiction then
    match contradiction with
    | some c =>
      let label := escapeDOT (prettyContradiction c)
      let fillColor := closedFillColor c
      let nodeId := apps.length
      let node := s!"  closed_{nodeId} [label=\"{label}\", shape=ellipse, style=filled, fillcolor={fillColor}];\n"
      -- Edge goes from last rule to closed node (with BT, target is at TOP)
      let edge := if apps.isEmpty then "" else s!"  rule_{apps.length - 1} -> closed_{nodeId};\n"
      node ++ edge
    | none => ""
  else ""
  header ++ nextStepsMetadata ++ initialGoalNode ++ nodes ++ closedInfo ++ edges ++ "}\n"
where
  -- HTML escaping for labels inside HTML-like DOT labels
  escapeHTMLLabel (s : String) : String :=
    s.replace "&" "&amp;"
     |>.replace "<" "&lt;"
     |>.replace ">" "&gt;"
     |>.replace "\"" "&quot;"

  -- Build HTML table for protocol rule (Tamarin style)
  -- Format: premises row | rule name + actions row | conclusions row
  buildProtocolRuleNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    -- Build premises row - each premise in its own cell with PORT
    let premisesCells := if app.premises.isEmpty then "<TD>&nbsp;</TD>"
      else
        let (cells, _) := app.premises.foldl (fun (acc, i) p =>
          (acc ++ [s!"<TD PORT=\"p{i}\">{escapeHTMLLabel p}</TD>"], i + 1)
        ) ([], 0)
        "".intercalate cells
    let premisesColspan := if app.premises.isEmpty then 1 else app.premises.length
    -- Build actions line (Tamarin style: --[action1, action2]-->)
    let actionsLine := if app.actions.isEmpty then ""
      else "<BR/>--[" ++ ", ".intercalate (app.actions.map escapeHTMLLabel) ++ "]--&gt;"
    -- Colspan for rule row should span all premise/conclusion cells
    let maxCols := max premisesColspan (if app.conclusions.isEmpty then 1 else app.conclusions.length)
    let ruleCell := s!"<TD COLSPAN=\"{maxCols}\">#{app.id}: {escapeHTMLLabel app.ruleName}{actionsLine}</TD>"
    -- Build conclusions row - each conclusion in its own cell with PORT
    let conclusionsCells := if app.conclusions.isEmpty then "<TD>&nbsp;</TD>"
      else
        let (cells, _) := app.conclusions.foldl (fun (acc, i) c =>
          (acc ++ [s!"<TD PORT=\"c{i}\">{escapeHTMLLabel c}</TD>"], i + 1)
        ) ([], 0)
        "".intercalate cells
    -- Build the full HTML table
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#90EE90\">",
      "<TR>", premisesCells, "</TR>",
      "<TR>", ruleCell, "</TR>",
      "<TR>", conclusionsCells, "</TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  -- Extract inner term from "KU(...)" string
  extractKUTerm (s : String) : String :=
    if s.startsWith "KU(" && s.endsWith ")" then
      s.drop 3 |>.dropRight 1  -- Remove "KU(" prefix and ")" suffix
    else s

  buildKUNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    -- Extract the term from inside KU(...) if present
    let rawConc := if app.conclusions.isEmpty then "?" else app.conclusions.head!
    let termStr := escapeHTMLLabel (extractKUTerm rawConc)
    -- Tamarin style: !KU( term ) @ #vk.id
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#D3D3D3\">",
      "<TR><TD PORT=\"c0\">!KU( ", termStr, " ) @ #vk.", toString app.id, "</TD></TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  buildIsendNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    -- Show what the isend is providing (the goal it satisfies)
    let goalStr := if app.satisfiesGoal.isEmpty then "?" else escapeHTMLLabel app.satisfiesGoal
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"black\">",
      "<TR><TD><FONT COLOR=\"white\">isend: ", goalStr, "</FONT></TD></TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  buildNode (app : ProofRuleApp) : String :=
    if app.isIsend then buildIsendNode app
    else if app.isKU then buildKUNode app
    else buildProtocolRuleNode app

  -- Extract fact type (e.g., "St_R_1" from "St_R_1(?v0, ?v1)")
  getFactType (s : String) : String :=
    match s.splitOn "(" with
    | [] => s
    | h :: _ => h

  -- Find the index of a premise that matches a given fact type
  findPremiseIndex (premises : List String) (factType : String) : Option Nat :=
    premises.findIdx? fun p => getFactType p == factType

  -- Find the index of a conclusion that matches a given fact type
  findConclusionIndex (conclusions : List String) (factType : String) : Option Nat :=
    conclusions.findIdx? fun c => getFactType c == factType

  -- Build edge from consumer's premise to provider's conclusion (with ports for subboxes)
  -- Provider produces a fact that consumer needs
  buildEdgeWithPorts (providerId consumerId : Nat) (providerApp _consumerApp : ProofRuleApp)
      (providerConcIdx consumerPremIdx : Option Nat) : String :=
    let style := if providerApp.isIsend then "style=dashed, color=\"red\""
      else if providerApp.isKU then "style=dashed, color=\"blue\""
      else ""
    -- Build port references if we have valid indices
    let providerPort := match providerConcIdx with
      | some idx => s!":c{idx}"
      | none => ""
    let consumerPort := match consumerPremIdx with
      | some idx => s!":p{idx}"
      | none => ""
    -- Arrow goes from consumer's premise to provider's conclusion (with rankdir=BT, provider at TOP)
    if style.isEmpty then
      s!"  rule_{consumerId}{consumerPort} -> rule_{providerId}{providerPort};\n"
    else
      s!"  rule_{consumerId}{consumerPort} -> rule_{providerId}{providerPort} [{style}];\n"

  buildGraphHelper (apps : List ProofRuleApp) : String × String × Nat :=
    let nodes := apps.foldl (fun acc app => acc ++ buildNode app) ""
    -- Connect each rule to the rule whose premise it satisfies
    -- Match by fact type (ignoring variable names which differ between spec and instantiation)
    let edges := apps.foldl (fun acc app =>
      let goalType := getFactType app.satisfiesGoal
      -- Find a rule whose premises have the same fact type as what this rule satisfies
      let targetRule := apps.find? fun other =>
        other.id != app.id &&
        other.premises.any fun p => getFactType p == goalType
      match targetRule with
      | some target =>
        -- Find specific port indices for precise connections
        let providerConcIdx := findConclusionIndex app.conclusions goalType
        let consumerPremIdx := findPremiseIndex target.premises goalType
        -- Provider (app) satisfies consumer's (target) premise
        acc ++ buildEdgeWithPorts app.id target.id app target providerConcIdx consumerPremIdx
      | none =>
        -- Fallback: connect to previous rule (first rule has id 0)
        if app.id > 0 then
          let prevApp := (apps.find? (·.id == app.id - 1)).getD app
          acc ++ buildEdgeWithPorts app.id (app.id - 1) app prevApp none none
        else acc
    ) ""
    (nodes, edges, apps.length)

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
-- Test: Verify auto-generated sources (commented out for faster imports)
-- ============================================================================

/-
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
-/

-- ============================================================================
-- Forbidden Clauses for Property Verification
-- ============================================================================

/-- Forbidden clause for secrecy: Honest(X) ∧ Reveal(X)
    If both appear on the trace, the attack scenario is contradicted
    (we've witnessed the existential in the lemma conclusion). -/
def secrecyForbiddenClause : ForbiddenClause :=
  let honestId := honestActionName.hash.toNat
  let revealId := revealActionName.hash.toNat
  let mX := SymTerm.metaVar 1000  -- Use high metavar to avoid conflict
  { actions := [.Ext honestId [mX], .Ext revealId [mX]]
    name := "Honest∧Reveal" }

/-- Forbidden clause for agreement: Running(r,p,d) with matching Commit
    Also includes the Honest∧Reveal alternative. -/
def agreementForbiddenClauses (role peer : SymTerm) (data : SymTerm) : List ForbiddenClause :=
  let runningId := runningActionName.hash.toNat
  [ -- Running witnesses the existential
    { actions := [.Ext runningId [role, peer, data]]
      name := "Running" },
    -- Reveal∧Honest alternative
    secrecyForbiddenClause ]

-- ============================================================================
-- Setup for Nonce Secrecy Backward Search
-- ============================================================================

/-- Setup the nonce_secrecy negation attack scenario.
    Goal: Secret(A,B,s) @ i ∧ K(s) @ j (attacker knows the secret)
    Contradiction: Honest(X) ∧ Reveal(X) on trace (via forbidden clause) -/
def setupNonceSecrecyAuto : BackwardState :=
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mS := SymTerm.metaVar 2
  let cs : ConstraintSystem := {
    nextMetaVar := 3
    forbiddenClauses := [secrecyForbiddenClause]
  }
  { goals := [.actionSource (SymActionFact.Ext secretActionName.hash.toNat [mA, mB, mS]),
              .actionSource (.K mS)]
    cs := cs
    resolvedGoals := []
    depth := 0
  }

-- ============================================================================
-- Test: Full Backward Search with Auto-Generated Sources (commented out for faster imports)
-- ============================================================================

/-
#eval! do
  IO.println "\n=== Debug: Test forbidden clause check ==="
  let honestId := honestActionName.hash.toNat
  let revealId := revealActionName.hash.toNat
  IO.println s!"Honest hash: {honestId}"
  IO.println s!"Reveal hash: {revealId}"

  let x := SymTerm.metaVar 0
  let cs : ConstraintSystem := {
    nextMetaVar := 1
    traceActions := [.Ext honestId [x], .Ext revealId [x]]
    forbiddenClauses := [secrecyForbiddenClause]
  }

  match cs.checkForbidden with
  | some fc => IO.println s!"✓ Found forbidden clause satisfied: {fc.name}"
  | none => IO.println "✗ No forbidden clause satisfied"

#eval! do
  IO.println "\n=== Debug: Sources for KD(n) ==="
  let cs : ConstraintSystem := { nextMetaVar := 1 }
  let n := SymTerm.metaVar 0

  let kdSources := builtInKDFactSources n cs
  IO.println s!"Sources for KD(?0): {kdSources.length}"
  for src in kdSources do
    IO.println s!"  - {src.name}: goals={src.newGoals}"

  IO.println "\n=== Debug: Sources for KU(n) via coerce ==="
  let kuSources := builtInKUFactSources n cs
  IO.println s!"Sources for KU(?0): {kuSources.length}"
  for src in kuSources do
    IO.println s!"  - {src.name}: goals={src.newGoals}"
-/

-- ============================================================================
-- Setup for Agreement Lemmas
-- ============================================================================

/-- Setup for noninjective_agreement_A:
    Commit('I', 'R', <<A,B>,t>) @ i ==> Running('I','R',<<A,B>,t>) | Reveal∧Honest -/
def setupAgreementA_Auto : BackwardState :=
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mT := SymTerm.metaVar 2
  let commitId := commitActionName.hash.toNat
  let cs : ConstraintSystem := {
    nextMetaVar := 3
    forbiddenClauses := agreementForbiddenClauses (.const "I") (.const "R") (.pair (.pair mA mB) mT)
  }
  { goals := [.actionSource (SymActionFact.Ext commitId [.const "I", .const "R", .pair (.pair mA mB) mT])]
    cs := cs
    resolvedGoals := []
    depth := 0
  }

/-- Setup for noninjective_agreement_B:
    Commit('R', 'I', <<A,B>,t>) @ i ==> Running('R','I',<<A,B>,t>) | Reveal∧Honest -/
def setupAgreementB_Auto : BackwardState :=
  let mA := SymTerm.metaVar 0
  let mB := SymTerm.metaVar 1
  let mT := SymTerm.metaVar 2
  let commitId := commitActionName.hash.toNat
  let cs : ConstraintSystem := {
    nextMetaVar := 3
    forbiddenClauses := agreementForbiddenClauses (.const "R") (.const "I") (.pair (.pair mA mB) mT)
  }
  { goals := [.actionSource (SymActionFact.Ext commitId [.const "R", .const "I", .pair (.pair mA mB) mT])]
    cs := cs
    resolvedGoals := []
    depth := 0
  }

-- ============================================================================
-- Investigation: PSK Secrecy with controllable fuel
-- ============================================================================

/-- Check if a proof tree is complete (no OPEN or FUEL_EXHAUSTED branches) -/
partial def isProofTreeComplete : BackwardProofTree → Bool
  | .closed (.fuelExhausted _) => false
  | .closed (.openBranch _) => false
  | .closed _ => true
  | .caseSplit _ branches => branches.all (isProofTreeComplete ·.2)

/-- Run backward search with specified fuel and print proof tree.
    Adjust 'fuel' to control search depth:
    - Small values (5-10): See initial branching structure
    - Medium values (20-50): See more of the proof
    - Large values (100+): Full proof (if it terminates)

    The tree shows:
    - ✗ forbiddenClauseSatisfied(...) = branch closed (attack contradicted)
    - ✗ constraintConflict = branch closed (impossible constraints)
    - ✗ FUEL_EXHAUSTED(...) = search stopped here (need more fuel)
    - ✗ OPEN(...) = branch not yet explored -/
def investigatePskSecrecy (fuel : Nat := 10) : IO Unit := do
  IO.println s!"\n=== PSK Secrecy with fuel={fuel} ==="
  -- Use showPartial=true to see partial trees
  match backwardSearch minimalPSKConfig setupNonceSecrecyAuto fuel (showPartial := true) with
  | some tree =>
    if isProofTreeComplete tree then
      IO.println "✓ Search completed (all branches closed)"
    else
      IO.println "⚠ Partial tree (some branches need more fuel)"
    prettyPrintProofTree tree
  | none =>
    IO.println "✗ No goals to process"

-- Try with small fuel first - adjust the number to explore (commented out for faster imports)
-- #eval! investigatePskSecrecy 5

-- ============================================================================
-- DOT Generation for Visualization Server
-- ============================================================================

/-- Generate DOT string for PSK secrecy proof tree (goal-centric view) -/
def generatePskSecrecyDOT (fuel : Nat := 50) : String :=
  match backwardSearch minimalPSKConfig setupNonceSecrecyAuto fuel (showPartial := true) with
  | some tree => tree.toDOT
  | none => "digraph G { n0 [label=\"No goals to process\"]; }"

/-- Generate Tamarin-style DOT showing constraint system state (rule-centric view).
    branchPath specifies which branches to follow (by index).
    maxDepth limits how many rules to show (for viewing partial proof states). -/
def generatePskSecrecyTamarinDOT (fuel : Nat := 50) (branchPath : List Nat := [])
    (maxDepth : Option Nat := none) : String :=
  match backwardSearch minimalPSKConfig setupNonceSecrecyAuto fuel (showPartial := true) with
  | some tree => tree.toTamarinDOT branchPath maxDepth
  | none => "digraph G { n0 [label=\"No goals to process\"]; }"

/-- Find branch index by rule name in a list of branches -/
def findBranchByName (branches : List (String × BackwardProofTree)) (name : String) : Option Nat :=
  branches.findIdx? (·.1 == name)

/-- Extract path following rule names instead of indices.
    The path determines how deep to go - we stop when the path is exhausted.
    An empty path means show the initial state (no rules applied).

    Note: For premises, we use the rule spec patterns because:
    1. The actual instantiated premises would require tracking SourceResult through the tree
    2. Fr premises are filtered from newGoals, so extracting from subtree gives wrong results
    For conclusions, we use actual metavariables from the tree's goal. -/
partial def extractPathByName (tree : BackwardProofTree) (ruleNames : List String)
    (rules : List ProtocolRuleSpec := []) : PathExtraction :=
  go tree ruleNames 0 [] []
where
  go (t : BackwardProofTree) (names : List String) (nextId : Nat)
      (accRules : List ProofRuleApp) (accChoices : List (Nat × List String))
      : PathExtraction :=
    match t with
    | .closed c =>
      { rules := accRules, contradiction := some c, branchChoices := accChoices,
        nextRules := [], currentGoal := none }
    | .caseSplit goal branches =>
      let branchNames := branches.map (·.1)
      if branches.isEmpty then
        { rules := accRules, contradiction := none, branchChoices := accChoices,
          nextRules := [], currentGoal := some (prettyGoal goal) }
      else
        let choices := accChoices ++ [(accRules.length, branchNames)]
        -- If no more path elements, stop here (Tamarin-style: path IS the depth)
        match names.head? with
        | none =>
          -- Path exhausted - return current state with available next rules
          { rules := accRules, contradiction := none, branchChoices := choices,
            nextRules := branchNames, currentGoal := some (prettyGoal goal) }
        | some name =>
          let branchIdx := (findBranchByName branches name).getD 0
          match branches[branchIdx]? with
          | none =>
            { rules := accRules, contradiction := none, branchChoices := choices,
              nextRules := branchNames, currentGoal := some (prettyGoal goal) }
          | some (ruleName, subtree) =>
            let isKU := isKUGoal goal
            let isIsend := isIsendRule ruleName
            -- The goal this rule satisfies (conclusion) - uses actual metavariables from tree
            let satisfiesGoal := goalToFactString goal
            -- Use rule spec for premises/actions (pattern variables, but correct structure)
            -- This is necessary because:
            -- 1. Fr premises are filtered from newGoals
            -- 2. The subtree's first goal may be from a different rule entirely
            let (premises, actions) := match lookupRule rules ruleName with
              | some spec => (getRulePremises spec, getRuleActions spec)
              | none => ([], [])
            let app : ProofRuleApp := {
              id := nextId
              ruleName := ruleName
              premises := premises
              actions := actions
              conclusions := [satisfiesGoal]  -- Use actual goal from tree
              isKU := isKU
              isIsend := isIsend
              satisfiesGoal := satisfiesGoal
            }
            go subtree (names.tail) (nextId + 1) (accRules ++ [app]) choices

/-- Invert a substitution: if σ maps ?n -> ?m, return a substitution mapping ?m -> ?n.
    Only works for metavar-to-metavar mappings. -/
def invertSubst (σ : Substitution) : Substitution :=
  σ.filterMap fun (n, t) =>
    match t with
    | .metaVar m => some (m, .metaVar n)
    | _ => none

/-- Apply substitution repeatedly until fixed point (transitive closure).
    This ensures chains like ?13 -> ?10 -> ?5 get fully resolved.
    Uses fuel to prevent infinite loops from cyclic substitutions. -/
def SymTerm.applySubstFix (t : SymTerm) (σ : Substitution) (fuel : Nat := 100) : SymTerm :=
  match fuel with
  | 0 => t  -- Fuel exhausted, return current term
  | fuel + 1 =>
    let t' := t.applySubst σ
    if t == t' then t else t'.applySubstFix σ fuel

def SymTamarinFact.applySubstFix (σ : Substitution) : SymTamarinFact → SymTamarinFact
  | .In t => .In (t.applySubstFix σ)
  | .Out t => .Out (t.applySubstFix σ)
  | .Fr t => .Fr (t.applySubstFix σ)
  | .KD t => .KD (t.applySubstFix σ)
  | .KU t => .KU (t.applySubstFix σ)
  | .Ext n ts => .Ext n (ts.map (·.applySubstFix σ))

def SymActionFact.applySubstFix (σ : Substitution) : SymActionFact → SymActionFact
  | .Fresh t => .Fresh (t.applySubstFix σ)
  | .K t => .K (t.applySubstFix σ)
  | .KU t => .KU (t.applySubstFix σ)
  | .Ext n ts => .Ext n (ts.map (·.applySubstFix σ))

def BackwardGoal.applySubstFix (σ : Substitution) : BackwardGoal → BackwardGoal
  | .actionSource a => .actionSource (a.applySubstFix σ)
  | .factSource f => .factSource (f.applySubstFix σ)

/-- Convert PathSearchResult from followPath to ProofRuleApp list for visualization.
    Uses actual instantiated terms from SourceResult with substitution applied
    to show consistent variable names across premises and conclusions. -/
def pathSearchResultToApps (result : PathSearchResult) (rules : List ProtocolRuleSpec)
    : List ProofRuleApp :=
  let pathApps : List (String × BackwardGoal × SourceResult) := PathSearchResult.pathApps result
  let indexed := List.zip pathApps (List.range pathApps.length)
  indexed.map fun (entry, idx) =>
    let (ruleName, goal, src) := entry
    let srcCS := src.cs
    let isKU := match goal with | .factSource (.KU _) => true | _ => false
    let isIsend := isIsendRule ruleName
    -- The substitution maps GOAL metavars to PATTERN metavars (e.g., ?8 -> ?15)
    -- We need the inverse to map all metavars back to the initial goal's namespace
    -- Using applySubstFix for transitive closure (e.g., ?13 -> ?10 -> ?5)
    let invSubst := invertSubst srcCS.subst
    -- Apply inverted substitution to the goal (conclusion) to get consistent variable names
    let goalSubst := BackwardGoal.applySubstFix invSubst goal
    let satisfiesGoal := match goalSubst with
      | .factSource f => prettyFact f
      | .actionSource a => prettyAction a
    -- Apply forward substitution to premises to show unified values
    -- This ensures premises and conclusions use consistent variable resolution
    let premises := src.newGoals.map fun g =>
      let gSubst := BackwardGoal.applySubstFix srcCS.subst g
      match gSubst with
      | .factSource f => prettyFact f
      | .actionSource a => prettyAction a
    -- For Fr premises: compute actual metavars and apply forward substitution
    let frPremises := match lookupRule rules ruleName with
      | some spec =>
        let baseVar := srcCS.nextMetaVar - spec.numVars
        let frVarIndices := spec.freshVars
        frVarIndices.map fun varIdx =>
          let symTerm := SymTerm.metaVar (baseVar + varIdx)
          let actualTerm := symTerm.applySubstFix srcCS.subst
          s!"Fr({actualTerm})"
      | none => []
    let allPremises := frPremises ++ premises
    -- Apply forward substitution to actions to show unified values
    let actions := src.emittedActions.map fun a =>
      prettyAction (a.applySubstFix srcCS.subst)
    -- Get actual conclusions from rule spec, instantiated with actual metavars.
    -- Use forward substitution (not inverted) because conclusions may unify with
    -- concrete terms (e.g., ?22 -> senc(<$1, ?2>, ?6)), which must be shown.
    let conclusions := match lookupRule rules ruleName with
      | some spec =>
        let baseVar := srcCS.nextMetaVar - spec.numVars
        spec.conclusion.map fun (concPattern : FactPattern) =>
          let symFact := FactPattern.toSymFact concPattern baseVar
          -- Apply forward substitution to show unified values
          let symFactSubst := symFact.applySubstFix srcCS.subst
          prettyFact symFactSubst
      | none => [satisfiesGoal]  -- Fallback to satisfied goal if rule not found
    { id := idx
      ruleName := ruleName
      premises := allPremises
      actions := actions
      conclusions := conclusions
      isKU := isKU
      isIsend := isIsend
      satisfiesGoal := satisfiesGoal }

/-- Build Tamarin-style DOT from ProofRuleApp list (standalone version).
    Same as toTamarinDOTWithApps but doesn't require a BackwardProofTree. -/
def buildTamarinDOT (apps : List ProofRuleApp) (contradiction : Option Contradiction)
    (nextRules : List String) (currentPath : List String) (currentGoal : Option String) : String :=
  let header := String.join [
    "digraph ConstraintSystem {\n",
    "  // Tamarin-style constraint system visualization (lazy path-following)\n",
    "  // Graph grows upward: newer nodes at top, initial goal at bottom\n",
    "  rankdir=BT;\n",
    "  nodesep=0.5;\n",
    "  ranksep=0.7;\n",
    "  node [fontname=\"Helvetica\", fontsize=10];\n",
    "  edge [fontname=\"Helvetica\", fontsize=9];\n\n"
  ]
  -- Metadata comment for JavaScript to parse next steps and current goal
  let nextStepsMetadata :=
    let rulesStr := if nextRules.isEmpty then "" else ", ".intercalate nextRules
    let pathStr := "/".intercalate currentPath
    let goalStr := currentGoal.getD ""
    s!"  // META_NEXT_RULES: {rulesStr}\n  // META_CURRENT_PATH: {pathStr}\n  // META_CURRENT_GOAL: {goalStr}\n"
  -- Show initial goal node when no rules applied yet
  let initialGoalNode := if apps.isEmpty then
    match currentGoal with
    | some goal =>
      s!"  initial_goal [label=\"Goal: {escapeDOT goal}\", shape=ellipse, style=filled, fillcolor=\"#FFE4B5\"];\n"
    | none => ""
  else ""
  -- Build nodes and edges using helper functions
  let (nodes, edges, _) := buildGraphHelper apps
  -- Show contradiction if present
  let closedInfo := match contradiction with
    | some c =>
      let label := escapeDOT (prettyContradiction c)
      let fillColor := closedFillColor c
      let nodeId := apps.length
      let node := s!"  closed_{nodeId} [label=\"{label}\", shape=ellipse, style=filled, fillcolor={fillColor}];\n"
      let edge := if apps.isEmpty then "" else s!"  rule_{apps.length - 1} -> closed_{nodeId};\n"
      node ++ edge
    | none => ""
  header ++ nextStepsMetadata ++ initialGoalNode ++ nodes ++ closedInfo ++ edges ++ "}\n"
where
  escapeHTMLLabel (s : String) : String :=
    s.replace "&" "&amp;" |>.replace "<" "&lt;" |>.replace ">" "&gt;" |>.replace "\"" "&quot;"

  extractKUTerm (s : String) : String :=
    if s.startsWith "KU(" && s.endsWith ")" then s.drop 3 |>.dropRight 1 else s

  buildProtocolRuleNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    let premisesCells := if app.premises.isEmpty then "<TD>&nbsp;</TD>"
      else
        let (cells, _) := app.premises.foldl (fun (acc, i) p =>
          (acc ++ [s!"<TD PORT=\"p{i}\">{escapeHTMLLabel p}</TD>"], i + 1)) ([], 0)
        "".intercalate cells
    let premisesColspan := if app.premises.isEmpty then 1 else app.premises.length
    let actionsLine := if app.actions.isEmpty then ""
      else "<BR/>--[" ++ ", ".intercalate (app.actions.map escapeHTMLLabel) ++ "]--&gt;"
    let maxCols := max premisesColspan (if app.conclusions.isEmpty then 1 else app.conclusions.length)
    let ruleCell := s!"<TD COLSPAN=\"{maxCols}\">#{app.id}: {escapeHTMLLabel app.ruleName}{actionsLine}</TD>"
    let conclusionsCells := if app.conclusions.isEmpty then "<TD>&nbsp;</TD>"
      else
        let (cells, _) := app.conclusions.foldl (fun (acc, i) c =>
          (acc ++ [s!"<TD PORT=\"c{i}\">{escapeHTMLLabel c}</TD>"], i + 1)) ([], 0)
        "".intercalate cells
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#90EE90\">",
      "<TR>", premisesCells, "</TR>",
      "<TR>", ruleCell, "</TR>",
      "<TR>", conclusionsCells, "</TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  buildKUNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    let rawConc := if app.conclusions.isEmpty then "?" else app.conclusions.head!
    let termStr := escapeHTMLLabel (extractKUTerm rawConc)
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"#D3D3D3\">",
      "<TR><TD PORT=\"c0\">!KU( ", termStr, " ) @ #vk.", toString app.id, "</TD></TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  buildIsendNode (app : ProofRuleApp) : String :=
    let nodeId := s!"rule_{app.id}"
    let goalStr := if app.satisfiesGoal.isEmpty then "?" else escapeHTMLLabel app.satisfiesGoal
    let table := String.join [
      "<TABLE BORDER=\"0\" CELLBORDER=\"1\" CELLSPACING=\"0\" BGCOLOR=\"black\">",
      "<TR><TD><FONT COLOR=\"white\">isend: ", goalStr, "</FONT></TD></TR>",
      "</TABLE>"
    ]
    s!"  {nodeId} [shape=none, label=<{table}>];\n"

  buildNode (app : ProofRuleApp) : String :=
    if app.isIsend then buildIsendNode app
    else if app.isKU then buildKUNode app
    else buildProtocolRuleNode app

  getFactType (s : String) : String :=
    match s.splitOn "(" with | [] => s | h :: _ => h

  findPremiseIndex (premises : List String) (factType : String) : Option Nat :=
    premises.findIdx? fun p => getFactType p == factType

  findConclusionIndex (conclusions : List String) (factType : String) : Option Nat :=
    conclusions.findIdx? fun c => getFactType c == factType

  buildEdgeWithPorts (providerId consumerId : Nat) (providerApp _consumerApp : ProofRuleApp)
      (providerConcIdx consumerPremIdx : Option Nat) : String :=
    let style := if providerApp.isIsend then "style=dashed, color=\"red\""
      else if providerApp.isKU then "style=dashed, color=\"blue\""
      else ""
    let providerPort := match providerConcIdx with | some idx => s!":c{idx}" | none => ""
    let consumerPort := match consumerPremIdx with | some idx => s!":p{idx}" | none => ""
    if style.isEmpty then
      s!"  rule_{consumerId}{consumerPort} -> rule_{providerId}{providerPort};\n"
    else
      s!"  rule_{consumerId}{consumerPort} -> rule_{providerId}{providerPort} [{style}];\n"

  -- Extract the first argument from a fact string for matching
  -- E.g., "Psk(?20, ?21, ?22)" -> "?20"
  -- Find first '(' then take until first ','
  extractFirstArg (s : String) : String :=
    -- Find position of first '('
    match s.toList.dropWhile (· != '(') with
    | [] => ""
    | _ :: rest =>
      -- Take until first ',' or ')'
      let chars := rest.takeWhile fun c => c != ',' && c != ')'
      String.mk chars

  -- Check if two fact strings refer to the same logical fact
  -- by comparing fact type and first argument (usually the entity identifier)
  factsMatch (p goal : String) : Bool :=
    getFactType p == getFactType goal &&
    (p == goal || (extractFirstArg p == extractFirstArg goal && extractFirstArg p != ""))

  -- Find the premise index that best matches a goal string
  findMatchingPremise (premises : List String) (goal : String) : Option Nat :=
    -- First try exact match
    match premises.findIdx? (· == goal) with
    | some idx => some idx
    | none =>
      -- Then try prefix match (for cases where variables differ due to substitution)
      match premises.findIdx? (factsMatch · goal) with
      | some idx => some idx
      | none =>
        -- Fall back to type match
        let goalType := getFactType goal
        premises.findIdx? fun p => getFactType p == goalType

  buildGraphHelper (apps : List ProofRuleApp) : String × String × Nat :=
    let nodes := apps.foldl (fun acc app => acc ++ buildNode app) ""
    let edges := apps.foldl (fun acc app =>
      -- Find the rule whose PREMISE best matches this rule's satisfiesGoal
      -- Prioritize rules that match on variable prefix, not just fact type
      let goalType := getFactType app.satisfiesGoal
      let candidates := apps.filter fun other =>
        other.id != app.id && other.premises.any fun p => getFactType p == goalType
      -- Among candidates, prefer those with matching variable prefix
      let targetRule := candidates.find? fun other =>
        other.premises.any fun p => factsMatch p app.satisfiesGoal
      -- Fall back to any candidate if no prefix match found
      let targetRule := targetRule.orElse (fun _ => candidates.head?)
      match targetRule with
      | some target =>
        let providerConcIdx := findConclusionIndex app.conclusions goalType
        let consumerPremIdx := findMatchingPremise target.premises app.satisfiesGoal
        acc ++ buildEdgeWithPorts app.id target.id app target providerConcIdx consumerPremIdx
      | none =>
        if app.id > 0 then
          let prevApp := (apps.find? (·.id == app.id - 1)).getD app
          acc ++ buildEdgeWithPorts app.id (app.id - 1) app prevApp none none
        else acc
    ) ""
    (nodes, edges, apps.length)

/-- Apply inverted substitution to a contradiction's goal for consistent variable naming -/
def normalizeContradiction (c : Contradiction) (invSubst : Substitution) : Contradiction :=
  match c with
  | .cycle g => .cycle (BackwardGoal.applySubstFix invSubst g)
  | .noSource g => .noSource (BackwardGoal.applySubstFix invSubst g)
  | .fuelExhausted g => .fuelExhausted (BackwardGoal.applySubstFix invSubst g)
  | .openBranch g => .openBranch (BackwardGoal.applySubstFix invSubst g)
  | other => other  -- frLinearityViolation, constraintConflict, forbiddenClauseSatisfied don't have goals

/-- Generate Tamarin-style DOT using rule names for path (Tamarin URL convention).
    branchPath is a list of rule names like ["b2Send", "r1Receive"].
    Uses lazy path-following for O(path_length) complexity instead of O(branching_factor^depth). -/
def generatePskSecrecyTamarinDOTByName (_fuel : Nat := 50) (branchPath : List String := []) : String :=
  -- Use lazy path-following instead of building full tree
  let pathResult := followPath minimalPSKConfig setupNonceSecrecyAuto branchPath
  -- Convert to visualization format using actual instantiated terms
  let apps := pathSearchResultToApps pathResult minimalPSKRules
  -- Get current goal for metadata
  let currentGoalStr := pathResult.currentGoal.map prettyGoal
  -- Apply inverted substitution to contradiction's goal for consistent variable naming
  let invSubst := invertSubst pathResult.cs.subst
  let normalizedContradiction := pathResult.contradiction.map (normalizeContradiction · invSubst)
  -- Build DOT output
  buildTamarinDOT apps normalizedContradiction pathResult.availableRules branchPath currentGoalStr

/-- Escape HTML special characters -/
def escapeHTML (s : String) : String :=
  s.replace "&" "&amp;"
   |>.replace "<" "&lt;"
   |>.replace ">" "&gt;"
   |>.replace "\"" "&quot;"

/-- Generate an HTML tree view of the proof tree with clickable links.
    Uses Tamarin-style URLs where the path acts like a directory structure:
    - /graph?path=b2Send shows state after b2Send
    - /graph?path=b2Send/r1Receive shows state after both rules
    The path determines how deep we go - no separate depth parameter needed. -/
partial def BackwardProofTree.toHTMLTree (tree : BackwardProofTree) (baseUrl : String := "/graph")
    (fuel : Nat := 50) : String :=
  "<div class=\"proof-tree\">\n" ++ go tree [] 0 ++ "</div>"
where
  -- ruleNames tracks the path of rule names (Tamarin-style directory structure)
  go (t : BackwardProofTree) (ruleNames : List String) (indent : Nat) : String :=
    let pad := String.ofList (List.replicate (indent * 2) ' ')
    match t with
    | .closed c =>
      -- For closed nodes, path is complete - show the full derivation
      let pathStr := "/".intercalate ruleNames
      let url := s!"{baseUrl}?fuel={fuel}&style=tamarin&path={pathStr}"
      let colorClass := match c with
        | .fuelExhausted _ => "fuel-exhausted"
        | .openBranch _ => "open-branch"
        | .noSource _ => "no-source"
        | .forbiddenClauseSatisfied _ => "forbidden-satisfied"
        | .constraintConflict => "constraint-conflict"
        | .frLinearityViolation _ => "fr-violation"
        | .cycle _ => "cycle"
      s!"{pad}<div class=\"closed {colorClass}\">" ++
      s!"<a href=\"{url}\" target=\"graph-frame\">✗ {escapeHTML (prettyContradiction c)}</a></div>\n"
    | .caseSplit goal branches =>
      let goalStr := escapeHTML (prettyGoal goal)
      -- Goal just shows what we're trying to prove (not clickable - click the rules instead)
      let goalLine := s!"{pad}<div class=\"goal\">? {goalStr}</div>\n"
      -- Each branch name is a clickable link (Tamarin-style: clicking enters that subtree)
      let (branchesHtml, _) := branches.foldl (fun (acc, idx) (name, subtree) =>
        -- Path after entering this branch
        let newPath := ruleNames ++ [name]
        let newPathStr := "/".intercalate newPath
        let branchUrl := s!"{baseUrl}?fuel={fuel}&style=tamarin&path={newPathStr}"
        let branchLine := s!"{pad}  <div class=\"branch\">" ++
          s!"<a class=\"branch-name\" href=\"{branchUrl}\" target=\"graph-frame\">├─ {escapeHTML name}</a>\n"
        let subtreeHtml := go subtree newPath (indent + 2)
        (acc ++ branchLine ++ subtreeHtml ++ s!"{pad}  </div>\n", idx + 1)
      ) ("", 0)
      goalLine ++ branchesHtml

/-- Generate HTML tree for PSK secrecy proof -/
def generatePskSecrecyHTMLTree (fuel : Nat := 10) : String :=
  match backwardSearch minimalPSKConfig setupNonceSecrecyAuto fuel (showPartial := true) with
  | some tree => tree.toHTMLTree "/graph" fuel
  | none => "<div class=\"error\">No goals to process</div>"

-- Test DOT generation (commented out for faster imports)
-- #eval! IO.println (generatePskSecrecyDOT 10)
-- #eval! IO.println "--- Tamarin-style ---"
-- #eval! IO.println (generatePskSecrecyTamarinDOT 5)
