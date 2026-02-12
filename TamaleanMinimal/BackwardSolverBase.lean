import TamaleanMinimal.BuiltIn

/-!
# Backward Solver Base

Foundation types for the backward solver, shared by all backward solver modules. Defines:
- **Type-safe identifiers**: `MetaVarId`, `FreshId`
- **Symbolic terms**: `SymTerm` (metaVar, fresh, const, pair, senc, hash) with substitution
- **Constraint system**: `Substitution`, `TermConstraint`, `ConstraintSystem` with unification
- **Symbolic facts**: `SymTamarinFact`, `SymActionFact` with unification and matching
- **Forbidden clauses**: `ForbiddenClause` with satisfaction checking
- **Protocol action matcher**: `ProtocolActionMatcher` typeclass for mapping Ext actions to concrete types
-/

-- ============================================================================
-- Type-Safe Identifiers
-- ============================================================================

/-- A metavariable identifier (distinct from GoalId, FreshId, etc.)
    Using a wrapper type prevents accidental mixing with other Nat-based IDs. -/
structure MetaVarId where
  id : Nat
  deriving DecidableEq, Repr, Hashable, BEq, Ord

namespace MetaVarId
def zero : MetaVarId := ⟨0⟩
def succ (m : MetaVarId) : MetaVarId := ⟨m.id + 1⟩
instance : ToString MetaVarId where toString m := s!"?{m.id}"
instance : Nonempty MetaVarId := ⟨zero⟩
instance : Inhabited MetaVarId := ⟨zero⟩
instance : OfNat MetaVarId n := ⟨⟨n⟩⟩
instance : HAdd MetaVarId Nat MetaVarId := ⟨fun m n => ⟨m.id + n⟩⟩
instance : HSub MetaVarId Nat MetaVarId := ⟨fun m n => ⟨m.id - n⟩⟩
instance : HAdd MetaVarId MetaVarId MetaVarId := ⟨fun m n => ⟨m.id + n.id⟩⟩
instance : LT MetaVarId := ⟨fun m n => m.id < n.id⟩
instance : LE MetaVarId := ⟨fun m n => m.id ≤ n.id⟩
instance : DecidableRel (α := MetaVarId) (· < ·) := fun m n => inferInstanceAs (Decidable (m.id < n.id))
instance : DecidableRel (α := MetaVarId) (· ≤ ·) := fun m n => inferInstanceAs (Decidable (m.id ≤ n.id))
end MetaVarId

/-- Fresh value identifier (for ~n in terms) -/
structure FreshId where
  id : Nat
  deriving DecidableEq, Repr, Hashable, BEq, Ord

namespace FreshId
instance : ToString FreshId where toString f := s!"~{f.id}"
end FreshId

-- ============================================================================
-- Symbolic Terms
-- ============================================================================

inductive SymTerm where
  | metaVar : MetaVarId → SymTerm
  | fresh : FreshId → SymTerm
  | const : String → SymTerm
  | hash : SymTerm → SymTerm
  | senc : SymTerm → SymTerm → SymTerm
  | pair : SymTerm → SymTerm → SymTerm
  deriving DecidableEq, Repr, Hashable, BEq, Ord

-- ============================================================================
-- Conversion between Term and SymTerm
-- ============================================================================

def Term.toSym : Term → SymTerm
  | .Fresh n => .fresh ⟨n⟩
  | .Const s => .const s
  | .Hash t => .hash t.toSym
  | .SEnc m k => .senc m.toSym k.toSym
  | .Pair x y => .pair x.toSym y.toSym

def SymTerm.toConcrete : SymTerm → Option Term
  | .metaVar _ => none
  | .fresh f => some (.Fresh f.id)
  | .const s => some (.Const s)
  | .hash t => t.toConcrete.map .Hash
  | .senc m k => do let m' ← m.toConcrete; let k' ← k.toConcrete; return .SEnc m' k'
  | .pair x y => do let x' ← x.toConcrete; let y' ← y.toConcrete; return .Pair x' y'

-- ============================================================================
-- SymTerm Display
-- ============================================================================

def SymTerm.toString : SymTerm → String
  | .metaVar m => s!"?{m.id}"
  | .fresh f => s!"~{f.id}"
  | .const s => s!"${s}"
  | .hash t => s!"h({t.toString})"
  | .senc m k => s!"senc({m.toString}, {k.toString})"
  | .pair x y => s!"<{x.toString}, {y.toString}>"

instance : ToString SymTerm := ⟨SymTerm.toString⟩

-- ============================================================================
-- Substitution
-- ============================================================================

abbrev Substitution := List (MetaVarId × SymTerm)

/-- Lookup a metavar in a substitution -/
def Substitution.lookup (σ : Substitution) (m : MetaVarId) : Option SymTerm :=
  σ.find? (·.1 == m) |>.map (·.2)

/-- Apply a substitution to a SymTerm (single-level, no chain following) -/
def SymTerm.applySubst (σ : Substitution) : SymTerm → SymTerm
  | .metaVar m => match σ.lookup m with
    | some t => t
    | none => .metaVar m
  | .fresh f => .fresh f
  | .const s => .const s
  | .hash t => .hash (t.applySubst σ)
  | .senc m k => .senc (m.applySubst σ) (k.applySubst σ)
  | .pair x y => .pair (x.applySubst σ) (y.applySubst σ)

-- ============================================================================
-- Occurs Check
-- ============================================================================

def SymTerm.occursIn (n : MetaVarId) : SymTerm → Bool
  | .metaVar m => n == m
  | .fresh _ => false
  | .const _ => false
  | .hash t => t.occursIn n
  | .senc m k => m.occursIn n || k.occursIn n
  | .pair x y => x.occursIn n || y.occursIn n

/-- Collect all metavar IDs in a SymTerm -/
def SymTerm.metaVars : SymTerm → List MetaVarId
  | .metaVar m => [m]
  | .fresh _ => []
  | .const _ => []
  | .hash t => t.metaVars
  | .senc m k => m.metaVars ++ k.metaVars
  | .pair x y => x.metaVars ++ y.metaVars

-- ============================================================================
-- Unification (with fuel for termination)
-- ============================================================================

/-- Resolve the top-level metaVar using the substitution -/
def SymTerm.resolve (σ : Substitution) : SymTerm → SymTerm
  | .metaVar n => σ.lookup n |>.getD (.metaVar n)
  | t => t

/-- Fully resolve a term by repeatedly applying substitution until fixed point.
    Uses fuel to prevent infinite loops from cyclic substitutions. -/
def SymTerm.fullyResolve (t : SymTerm) (σ : Substitution) (fuel : Nat := 100) : SymTerm :=
  match fuel with
  | 0 => t  -- Fuel exhausted, return current term
  | fuel + 1 =>
    let t' := t.applySubst σ
    if t == t' then t else t'.fullyResolve σ fuel

def symUnify (t1 t2 : SymTerm) (σ : Substitution) (fuel : Nat := 100) : Option Substitution :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let t1' := t1.resolve σ
    let t2' := t2.resolve σ
    match t1', t2' with
    | .metaVar n, .metaVar m =>
      if n == m then some σ
      -- Map the newer (higher ID) metavar to the older (lower ID) one
      -- This keeps goal variables stable as we apply rules backward
      else if n.id < m.id then some ((m, .metaVar n) :: σ)
      else some ((n, .metaVar m) :: σ)
    | .metaVar n, t =>
      if t.occursIn n then none else some ((n, t) :: σ)
    | t, .metaVar n =>
      if t.occursIn n then none else some ((n, t) :: σ)
    | .fresh n, .fresh m => if n == m then some σ else none
    | .const s1, .const s2 => if s1 == s2 then some σ else none
    | .hash a, .hash b => symUnify a b σ fuel
    | .senc m1 k1, .senc m2 k2 => do
      let σ' ← symUnify m1 m2 σ fuel
      symUnify k1 k2 σ' fuel
    | .pair x1 y1, .pair x2 y2 => do
      let σ' ← symUnify x1 x2 σ fuel
      symUnify y1 y2 σ' fuel
    | _, _ => none

-- ============================================================================
-- Pattern Matching (metaVars match anything)
-- ============================================================================

def SymTerm.matchesPattern : SymTerm → SymTerm → Bool
  | _, .metaVar _ => true
  | .metaVar _, _ => true
  | .fresh n, .fresh m => n == m
  | .const s1, .const s2 => s1 == s2
  | .hash a, .hash b => a.matchesPattern b
  | .senc m1 k1, .senc m2 k2 => m1.matchesPattern m2 && k1.matchesPattern k2
  | .pair x1 y1, .pair x2 y2 => x1.matchesPattern x2 && y1.matchesPattern y2
  | _, _ => false

-- ============================================================================
-- Term Constraints
-- ============================================================================

inductive TermConstraint where
  | isFresh : MetaVarId → TermConstraint
  | isConst : MetaVarId → TermConstraint
  | isProtocolNonce : MetaVarId → TermConstraint  -- attacker cannot generate this
  deriving DecidableEq, Repr, BEq

-- ============================================================================
-- Symbolic Action Facts (needed for action constraints)
-- ============================================================================

/-- Symbolic action facts for constraint tracking.
    These are defined here (not in BackwardSolverState) to avoid circular imports. -/
inductive SymActionFact where
  | Fresh : SymTerm → SymActionFact
  | K : SymTerm → SymActionFact
  | KU : SymTerm → SymActionFact
  | Ext : String → List SymTerm → SymActionFact
  deriving DecidableEq, Repr, BEq

def SymActionFact.applySubst (σ : Substitution) : SymActionFact → SymActionFact
  | .Fresh t => .Fresh (t.applySubst σ)
  | .K t => .K (t.applySubst σ)
  | .KU t => .KU (t.applySubst σ)
  | .Ext name ts => .Ext name (ts.map (·.applySubst σ))

def SymActionFact.toString : SymActionFact → String
  | .Fresh t => s!"Fresh({t})"
  | .K t => s!"K({t})"
  | .KU t => s!"KU({t})"
  | .Ext name ts => s!"{name}({ts})"

instance : ToString SymActionFact := ⟨SymActionFact.toString⟩

-- ============================================================================
-- Protocol Action Matcher (typeclass for Ext action matching)
-- ============================================================================

/-- Typeclass for matching protocol-specific `Ext` symbolic actions to concrete `ActionFact`s.
    Protocols implement this to define how their `Ext` actions (e.g., "Secret", "Honest", "Reveal")
    correspond to concrete `ActionFact` constructors under a substitution.

    The default implementation returns `False` for all `Ext` actions, preserving backward
    compatibility with the original behavior. -/
class ProtocolActionMatcher (Proto : Protocol) where
  /-- Match an Ext symbolic action to a concrete ActionFact under substitution.
      Returns `True` when the Ext action with the given name and symbolic arguments
      matches the concrete action fact under the substitution σ. -/
  extMatchesConcrete : String → List SymTerm → ActionFact → Substitution → Prop

/-- Default instance: Ext actions match nothing (preserves original behavior) -/
instance (priority := low) : ProtocolActionMatcher Proto where
  extMatchesConcrete := fun _ _ _ _ => False

-- ============================================================================
-- Forbidden Clauses (for general contradiction detection)
-- ============================================================================

/-- A forbidden clause represents a conjunction of actions that, if all present
    on the trace (with compatible substitution), makes the constraints unsatisfiable.

    This models the negation of existentials in lemma conclusions:
    - For secrecy: ¬(∃ X. Reveal(X) ∧ Honest(X)) → forbidden [Reveal(?X), Honest(?X)]
    - For agreement: ¬(∃ j. Running(r,p,d)) → forbidden [Running(r,p,d)]

    When all actions in a forbidden clause are found on the trace, the attack
    scenario is contradicted (we've witnessed the existential). -/
structure ForbiddenClause where
  /-- Actions that must all be present (with unifiable arguments) to trigger -/
  actions : List SymActionFact
  /-- Human-readable name for proof output -/
  name : String
  deriving Repr

def ForbiddenClause.toString (fc : ForbiddenClause) : String :=
  s!"Forbidden({fc.name}): {fc.actions}"

instance : ToString ForbiddenClause := ⟨ForbiddenClause.toString⟩

-- ============================================================================
-- Fr Claim Tracking (for proof composition)
-- ============================================================================

/-- Information about where an Fr fact was claimed in the proof tree.
    Used to generate proofs of Fr linearity violation. -/
structure FrClaimInfo where
  /-- The claimed term (fully resolved at time of claim) -/
  term : SymTerm
  /-- The rule that claimed this Fr (e.g., "b2Send", "fr") -/
  ruleName : String
  /-- The depth at which this claim was made (corresponds to trace index) -/
  depth : Nat
  deriving Repr, BEq

def FrClaimInfo.toString (info : FrClaimInfo) : String :=
  s!"FrClaim({info.term}, rule={info.ruleName}, depth={info.depth})"

instance : ToString FrClaimInfo := ⟨FrClaimInfo.toString⟩

-- ============================================================================
-- Constraint System
-- ============================================================================

structure ConstraintSystem where
  subst : Substitution := []
  constraints : List TermConstraint := []
  nextMetaVar : MetaVarId := MetaVarId.zero
  /-- Fr claims with provenance for proof generation -/
  claimedFrInfo : List FrClaimInfo := []
  /-- Legacy: simple list of claimed Fr terms (for backwards compatibility) -/
  claimedFr : List SymTerm := []
  /-- Actions on the trace -/
  traceActions : List SymActionFact := []
  /-- Forbidden clauses from the negated lemma -/
  forbiddenClauses : List ForbiddenClause := []
  /-- Current depth in the proof tree (for Fr claim tracking) -/
  currentDepth : Nat := 0
  deriving Nonempty

def ConstraintSystem.freshMeta (cs : ConstraintSystem) : SymTerm × ConstraintSystem :=
  (.metaVar cs.nextMetaVar, { cs with nextMetaVar := cs.nextMetaVar.succ })

def ConstraintSystem.freshMetas (cs : ConstraintSystem) : (n : Nat) → List SymTerm × ConstraintSystem
  | 0 => ([], cs)
  | n + 1 =>
    let (t, cs') := cs.freshMeta
    let (ts, cs'') := cs'.freshMetas n
    (t :: ts, cs'')

def ConstraintSystem.unify (cs : ConstraintSystem) (t1 t2 : SymTerm) : Option ConstraintSystem :=
  match symUnify t1 t2 cs.subst with
  | some σ' => some { cs with subst := σ' }
  | none => none

def ConstraintSystem.addConstraint (cs : ConstraintSystem) (c : TermConstraint) : ConstraintSystem :=
  { cs with constraints := c :: cs.constraints }

/-- Claim a Fr fact with provenance information for proof generation.
    Returns the updated constraint system, or none if conflict.
    The ruleName parameter tracks which rule made this claim for Fr linearity violation messages.
    Checks BOTH claimedFrInfo and claimedFr for conflicts. -/
def ConstraintSystem.claimFr (cs : ConstraintSystem) (t : SymTerm) (ruleName : String := "unknown")
    : Option ConstraintSystem :=
  let t' := t.fullyResolve cs.subst
  -- Check claimedFrInfo for conflicts (has provenance info)
  let conflictInInfo := cs.claimedFrInfo.any (fun info => info.term.fullyResolve cs.subst == t')
  -- Also check claimedFr for conflicts (may be populated without claimedFrInfo)
  let conflictInFr := cs.claimedFr.any (fun f => f.fullyResolve cs.subst == t')
  if conflictInInfo || conflictInFr then
    none
  else
    let info : FrClaimInfo := { term := t', ruleName := ruleName, depth := cs.currentDepth }
    some { cs with
      claimedFrInfo := info :: cs.claimedFrInfo
      claimedFr := t' :: cs.claimedFr }

/-- Check if claiming an Fr fact would cause a linearity violation.
    Returns `some t'` if claiming Fr(t) would conflict (t' is the resolved term),
    `none` if no conflict. Used to detect Fr violations before source enumeration. -/
def ConstraintSystem.checkFrConflict (cs : ConstraintSystem) (t : SymTerm) : Option SymTerm :=
  let t' := t.fullyResolve cs.subst
  if cs.claimedFr.any (fun f => f.fullyResolve cs.subst == t') then
    some t'
  else
    none

/-- Result of checking for Fr linearity violation with full provenance.
    Contains both the conflicting term and the original claim that conflicts. -/
structure FrConflictInfo where
  /-- The term that was claimed twice -/
  term : SymTerm
  /-- The original claim that conflicts with the new one -/
  originalClaim : FrClaimInfo
  /-- The current depth where the conflict was detected -/
  conflictDepth : Nat
  /-- The rule that is causing the conflict (e.g., "gen_fresh", "pub") -/
  conflictingRule : String := ""
  deriving Repr

def FrConflictInfo.toString (info : FrConflictInfo) : String :=
  s!"FrConflict({info.term}, original={info.originalClaim}, conflictAt={info.conflictDepth}, rule={info.conflictingRule})"

instance : ToString FrConflictInfo := ⟨FrConflictInfo.toString⟩

/-- Check for Fr linearity violation with full provenance information.
    Returns conflict info including the original claim's position.
    This is used for generating composable proof terms.
    Checks BOTH claimedFrInfo and claimedFr for conflicts (the latter may be
    populated without claimedFrInfo in some code paths). -/
def ConstraintSystem.checkFrConflictWithInfo (cs : ConstraintSystem) (t : SymTerm)
    : Option FrConflictInfo :=
  let t' := t.fullyResolve cs.subst
  -- First check claimedFrInfo (has provenance)
  match cs.claimedFrInfo.find? (fun info => info.term.fullyResolve cs.subst == t') with
  | some originalClaim => some {
      term := t'
      originalClaim := originalClaim
      conflictDepth := cs.currentDepth }
  | none =>
    -- Also check claimedFr (may be populated without claimedFrInfo)
    if cs.claimedFr.any (fun f => f.fullyResolve cs.subst == t') then
      -- Create a synthetic FrClaimInfo for the conflict
      some {
        term := t'
        originalClaim := { term := t', ruleName := "unknown", depth := 0 }
        conflictDepth := cs.currentDepth }
    else
      none

/-- Increment the depth counter (called when entering a new rule application) -/
def ConstraintSystem.incrementDepth (cs : ConstraintSystem) : ConstraintSystem :=
  { cs with currentDepth := cs.currentDepth + 1 }

/-- Check if a term constraint is satisfied, violated, or undetermined -/
def checkTermConstraint (σ : Substitution) : TermConstraint → Option Bool
  | .isFresh n =>
    match (SymTerm.metaVar n).resolve σ with
    | .fresh _ => some true
    | .const _ => some false
    | .hash _ => some false
    | .senc _ _ => some false
    | .pair _ _ => some false
    | .metaVar _ => none
  | .isConst n =>
    match (SymTerm.metaVar n).resolve σ with
    | .const _ => some true
    | .fresh _ => some false
    | .hash _ => some false
    | .senc _ _ => some false
    | .pair _ _ => some false
    | .metaVar _ => none
  | .isProtocolNonce _ => some true  -- always satisfied (it's just a marker)

/-- Check if a term (after substitution) is marked as a protocol nonce -/
def ConstraintSystem.isProtocolNonce (cs : ConstraintSystem) (t : SymTerm) : Bool :=
  let t' := t.applySubst cs.subst
  cs.constraints.any fun c =>
    match c with
    | .isProtocolNonce n =>
      let n' := (SymTerm.metaVar n).resolve cs.subst
      t' == n'
    | _ => false

/-- Add an action to the trace -/
def ConstraintSystem.addAction (cs : ConstraintSystem) (a : SymActionFact) : ConstraintSystem :=
  { cs with traceActions := a :: cs.traceActions }

/-- Add multiple actions to the trace -/
def ConstraintSystem.addActions (cs : ConstraintSystem) (as : List SymActionFact) : ConstraintSystem :=
  { cs with traceActions := as ++ cs.traceActions }

/-- Check if two actions match (after applying substitution).
    Uses pattern matching where metaVars can match anything. -/
def SymActionFact.matches (a1 a2 : SymActionFact) (σ : Substitution) : Bool :=
  let a1' := a1.applySubst σ
  let a2' := a2.applySubst σ
  match a1', a2' with
  | .Fresh t1, .Fresh t2 => t1.matchesPattern t2
  | .K t1, .K t2 => t1.matchesPattern t2
  | .KU t1, .KU t2 => t1.matchesPattern t2
  | .Ext n1 ts1, .Ext n2 ts2 =>
    n1 == n2 && ts1.length == ts2.length &&
    (ts1.zip ts2).all fun (t1, t2) => t1.matchesPattern t2
  | _, _ => false

/-- Try to unify two action facts, returning extended substitution on success -/
def SymActionFact.unify (a1 a2 : SymActionFact) (σ : Substitution) : Option Substitution :=
  match a1, a2 with
  | .Fresh t1, .Fresh t2 => symUnify t1 t2 σ
  | .K t1, .K t2 => symUnify t1 t2 σ
  | .KU t1, .KU t2 => symUnify t1 t2 σ
  | .Ext n1 ts1, .Ext n2 ts2 =>
    if n1 == n2 && ts1.length == ts2.length then
      (ts1.zip ts2).foldlM (fun σ' (t1, t2) => symUnify t1 t2 σ') σ
    else none
  | _, _ => none

/-- Check if an action pattern has a matching action on the trace -/
def ConstraintSystem.hasMatchingAction (cs : ConstraintSystem) (pattern : SymActionFact) : Bool :=
  cs.traceActions.any fun a => pattern.matches a cs.subst

/-- Fully resolve an action fact -/
def SymActionFact.fullyResolve (a : SymActionFact) (σ : Substitution) : SymActionFact :=
  match a with
  | .Fresh t => .Fresh (t.fullyResolve σ)
  | .K t => .K (t.fullyResolve σ)
  | .KU t => .KU (t.fullyResolve σ)
  | .Ext n ts => .Ext n (ts.map (·.fullyResolve σ))

/-- Check if two terms are equal after full resolution.
    Metavars that don't resolve to concrete values are compared by identity. -/
def SymTerm.equalsResolved (t1 t2 : SymTerm) (σ : Substitution) : Bool :=
  t1.fullyResolve σ == t2.fullyResolve σ

/-- Check if two action facts are equal after full resolution -/
def SymActionFact.equalsResolved (a1 a2 : SymActionFact) (σ : Substitution) : Bool :=
  match a1, a2 with
  | .Fresh t1, .Fresh t2 => t1.equalsResolved t2 σ
  | .K t1, .K t2 => t1.equalsResolved t2 σ
  | .KU t1, .KU t2 => t1.equalsResolved t2 σ
  | .Ext n1 ts1, .Ext n2 ts2 =>
    n1 == n2 && ts1.length == ts2.length &&
    (ts1.zip ts2).all fun (t1, t2) => t1.equalsResolved t2 σ
  | _, _ => false

/-- Collect all metavar IDs from an action fact -/
def SymActionFact.metaVars : SymActionFact → List MetaVarId
  | .Fresh t => t.metaVars
  | .K t => t.metaVars
  | .KU t => t.metaVars
  | .Ext _ ts => ts.flatMap (·.metaVars)

/-- Check if a forbidden clause is satisfied by the current trace.
    A clause is satisfied when ALL its actions can be matched to trace actions
    with a CONSISTENT binding for clause variables.

    For example, [Honest(?X), Reveal(?X)] requires finding trace actions
    Honest(t1) and Reveal(t2) where t1 and t2 resolve to the SAME value
    under the constraint system's substitution.

    Simply having Honest(?0) and Reveal(?20) on the trace is NOT enough
    if ?0 and ?20 resolve to different values (or are unrelated metavars). -/
def ForbiddenClause.isSatisfied (fc : ForbiddenClause) (cs : ConstraintSystem) : Bool :=
  -- Collect clause variable IDs (the metavars that appear in the clause patterns)
  let clauseVars := fc.actions.flatMap (·.metaVars)
  -- Try to find a consistent assignment of clause variables to trace terms
  -- clauseSubst maps clause variables (like ?1000) to terms from trace actions
  go clauseVars fc.actions []
where
  go (clauseVars : List MetaVarId) : List SymActionFact → Substitution → Bool
    | [], _ => true  -- All patterns matched with consistent binding
    | pattern :: rest, clauseSubst =>
      -- Apply clause substitution to pattern
      let pattern' := pattern.applySubst clauseSubst
      cs.traceActions.any fun traceAction =>
        -- Fully resolve the trace action using cs.subst
        let traceAction' := traceAction.fullyResolve cs.subst
        -- Try to match pattern' against traceAction', building new clause bindings
        match tryMatch clauseVars pattern' traceAction' clauseSubst with
        | some clauseSubst' => go clauseVars rest clauseSubst'
        | none => false

  /-- Try to match a pattern against a trace action, binding clause variables.
      Returns extended substitution on success. Unlike unification, this only
      binds pattern metavars that are clause variables (one-directional matching). -/
  tryMatch (clauseVars : List MetaVarId) (pattern traceAction : SymActionFact)
      (σ : Substitution) : Option Substitution :=
    match pattern, traceAction with
    | .Fresh p, .Fresh t => tryMatchTerm clauseVars p t σ
    | .K p, .K t => tryMatchTerm clauseVars p t σ
    | .KU p, .KU t => tryMatchTerm clauseVars p t σ
    | .Ext n1 ps, .Ext n2 ts =>
      if n1 == n2 && ps.length == ts.length then
        (ps.zip ts).foldlM (fun σ' (p, t) => tryMatchTerm clauseVars p t σ') σ
      else none
    | _, _ => none

  /-- Match a pattern term against a trace term, binding only clause metavars -/
  tryMatchTerm (clauseVars : List MetaVarId) (pattern traceTerm : SymTerm)
      (σ : Substitution) : Option Substitution :=
    -- First resolve pattern through existing clause substitution
    let pattern' := pattern.fullyResolve σ
    match pattern' with
    | .metaVar m =>
      if clauseVars.contains m then
        -- This is an unbound clause variable - bind it to the trace term
        some ((m, traceTerm) :: σ)
      else
        -- This is a constraint system variable - check equality
        if pattern' == traceTerm then some σ else none
    | _ =>
      -- Pattern is concrete - check equality
      if pattern' == traceTerm then some σ else none

/-- Check if any forbidden clause is satisfied.
    Returns the first satisfied clause (for proof tree output). -/
def ConstraintSystem.checkForbidden (cs : ConstraintSystem) : Option ForbiddenClause :=
  cs.forbiddenClauses.find? fun fc => fc.isSatisfied cs

/-- Check all term constraints; false if any is definitely violated or if
    the same metavar has both isFresh and isConst. -/
def ConstraintSystem.termConstraintsOk (cs : ConstraintSystem) : Bool :=
  cs.constraints.all (fun c =>
    match checkTermConstraint cs.subst c with
    | some false => false
    | _ => true)
  &&
  -- Check for isFresh/isConst conflict on related metavars
  cs.constraints.all fun c1 =>
    cs.constraints.all fun c2 =>
      match c1, c2 with
      | .isFresh n1, .isConst n2 =>
        let t1 := (SymTerm.metaVar n1).resolve cs.subst
        let t2 := (SymTerm.metaVar n2).resolve cs.subst
        t1 != t2
      | _, _ => true

/-- Check all constraints including forbidden clauses.
    Returns false if term constraints are violated OR if a forbidden clause is satisfied.
    (A satisfied forbidden clause means the attack scenario is impossible.) -/
def ConstraintSystem.constraintsOk (cs : ConstraintSystem) : Bool :=
  cs.termConstraintsOk && cs.checkForbidden.isNone

-- ============================================================================
-- Ground Terms and Substitutions (for soundness proofs)
-- ============================================================================

/-- A SymTerm is ground if it has no metavariables -/
def SymTerm.isGround : SymTerm → Bool
  | .metaVar _ => false
  | .fresh _ => true
  | .const _ => true
  | .hash t => t.isGround
  | .senc m k => m.isGround && k.isGround
  | .pair x y => x.isGround && y.isGround

/-- A ground SymTerm can be converted to a concrete Term -/
lemma SymTerm.toConcrete_of_isGround {t : SymTerm} (h : t.isGround = true) : t.toConcrete.isSome := by
  induction t with
  | metaVar n => simp [isGround] at h
  | fresh n => simp [toConcrete]
  | const s => simp [toConcrete]
  | hash t ih =>
    simp [isGround] at h
    simp [toConcrete, ih h]
  | senc m k ihm ihk =>
    simp [isGround] at h
    simp only [toConcrete]
    rw [Option.isSome_iff_exists]
    have hm := Option.isSome_iff_exists.mp (ihm h.1)
    have hk := Option.isSome_iff_exists.mp (ihk h.2)
    obtain ⟨m', hm'⟩ := hm
    obtain ⟨k', hk'⟩ := hk
    exact ⟨Term.SEnc m' k', by simp [hm', hk']⟩
  | pair x y ihx ihy =>
    simp [isGround] at h
    simp only [toConcrete]
    rw [Option.isSome_iff_exists]
    have hx := Option.isSome_iff_exists.mp (ihx h.1)
    have hy := Option.isSome_iff_exists.mp (ihy h.2)
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨Term.Pair x' y', by simp [hx', hy']⟩

/-- Extract the concrete term from a ground SymTerm -/
def SymTerm.toConcreteGround (t : SymTerm) (h : t.isGround = true) : Term :=
  t.toConcrete.get (SymTerm.toConcrete_of_isGround h)

/-- Converting a Term to SymTerm and back gives the original -/
lemma Term.toSym_toConcrete (t : Term) : t.toSym.toConcrete = some t := by
  induction t with
  | Fresh n => simp [toSym, SymTerm.toConcrete]
  | Const s => simp [toSym, SymTerm.toConcrete]
  | Hash t ih => simp [toSym, SymTerm.toConcrete, ih]
  | SEnc m k ihm ihk => simp [toSym, SymTerm.toConcrete, ihm, ihk]
  | Pair x y ihx ihy => simp [toSym, SymTerm.toConcrete, ihx, ihy]

/-- A Term converted to SymTerm is always ground -/
lemma Term.toSym_isGround (t : Term) : t.toSym.isGround = true := by
  induction t with
  | Fresh n => simp [toSym, SymTerm.isGround]
  | Const s => simp [toSym, SymTerm.isGround]
  | Hash t ih => simp [toSym, SymTerm.isGround, ih]
  | SEnc m k ihm ihk => simp [toSym, SymTerm.isGround, ihm, ihk]
  | Pair x y ihx ihy => simp [toSym, SymTerm.isGround, ihx, ihy]

/-- A substitution is grounding for a term if applying it produces a ground term -/
def Substitution.groundsTo (σ : Substitution) (t : SymTerm) : Bool :=
  (t.applySubst σ).isGround

/-- If a substitution grounds a term, the result can be converted to concrete -/
lemma Substitution.toConcrete_of_grounds {σ : Substitution} {t : SymTerm}
    (h : σ.groundsTo t = true) : (t.applySubst σ).toConcrete.isSome :=
  SymTerm.toConcrete_of_isGround h
