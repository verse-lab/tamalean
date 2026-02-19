import TamaleanMinimal.BackwardSolverProofs
import TamaleanMinimal.BackwardSolver
import TamaleanMinimal.Rule
import TamaleanMinimal.Term

/-!
# Intrinsic Verified Backward Search

This file defines the core types and lemmas for a backward search that carries
its soundness proof intrinsically via Lean 4's `Subtype` pattern.

## Key Idea

The function `backwardSearchVerified` IS the backward search but returns
`{ tree : Option BackwardProofTree // tree.isSome → SearchInvariant ... }`.
The proof fields are `Prop` (erased at runtime), so the function is computable.

## Structure

1. **SearchInvariant** — Strengthened `NoAttackInternal` with substitution
   consistency and trace-action witnessing
2. **SearchInvariant_root_eq** — At root (empty CS), `SearchInvariant` reduces
   to `NoAttackInternal`
3. **forbiddenClause_from_searchInvariant** — Forbidden clause leaf proof
4. **SourceComplete** — Typeclass for source exhaustiveness
5. **sourceExhaustive_searchInvariant** — Case split composition
6. **backwardSearchVerified** — The intrinsic verified search function
7. **prove_from_searchInvariant** — Final theorem extraction

Note: Like `NoAttackInternal` and the rest of the existing proof infrastructure,
these definitions use the default `ProtocolActionMatcher` instance. Protocol-specific
instance parameterization can be added in a future refactoring.
-/

-- ============================================================================
-- SearchInvariant
-- ============================================================================

/-- The search invariant threaded through the backward search tree.

    This strengthens `NoAttackInternal` with two additional conditions needed
    at intermediate nodes:
    - **Substitution consistency**: σ respects the constraint system's substitution
    - **Trace-action witnessing**: accumulated trace actions are witnessed on concrete traces

    At root (empty CS with no subst/traceActions), this reduces to `NoAttackInternal`.
    At leaves, this is provable from contradictions.
    At case splits, σ' from source completeness maintains all conditions. -/
def SearchInvariant (Proto : Protocol)
    (goals : List BackwardGoal)
    (fcs : List ForbiddenClause)
    (cs : ConstraintSystem) : Prop :=
  ¬∃ dt σ, DetailedTraces (Proto := Proto) dt ∧ DetailedValid dt ∧
    (∀ m t, (m, t) ∈ cs.subst →
      (SymTerm.metaVar m).fullyResolve σ = t.fullyResolve σ) ∧
    (∀ g ∈ goals, g.holdsOn Proto dt σ) ∧
    (∀ fc ∈ fcs, ¬fc.triggeredBy Proto dt σ) ∧
    (∀ a ∈ cs.traceActions, actionWitnessed Proto dt a σ)

-- ============================================================================
-- SearchInvariant_root_eq
-- ============================================================================

/-- At root (empty constraint system), `SearchInvariant` is equivalent to
    `NoAttackInternal`. The extra conditions (substitution consistency and
    trace-action witnessing) are vacuously true for empty lists. -/
theorem SearchInvariant_root_eq (Proto : Protocol)
    (goals : List BackwardGoal) (fcs : List ForbiddenClause) :
    SearchInvariant Proto goals fcs
      { subst := [], traceActions := [], forbiddenClauses := fcs } ↔
    NoAttackInternal Proto goals fcs := by
  constructor
  · -- Forward: SearchInvariant → NoAttackInternal
    intro hSI ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
    apply hSI
    refine ⟨dt, σ, htraces, hvalid, ?_, hgoals, hforbidden, ?_⟩
    · intro _ _ h; simp at h
    · intro _ h; simp at h
  · -- Backward: NoAttackInternal → SearchInvariant
    intro hNAI ⟨dt, σ, htraces, hvalid, _, hgoals, hforbidden, _⟩
    exact hNAI ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩

-- ============================================================================
-- Forbidden Clause Contradiction
-- ============================================================================

/-- Bridge lemma: if `isSatisfied` finds a match between clause actions and trace
    actions, and the trace actions are semantically witnessed under σ (consistent
    with cs.subst), then the clause is semantically triggered.

    This bridges the symbolic `tryMatch` (used by `isSatisfied`) with the semantic
    `matchesConcrete` (used by `triggeredBy`). -/
lemma isSatisfied_implies_triggeredBy (Proto : Protocol)
    (fc : ForbiddenClause) (cs : ConstraintSystem)
    (dt : DetailedTrace Proto) (σ : Substitution)
    (hSat : fc.isSatisfied cs = true)
    (hSubst : ∀ m t, (m, t) ∈ cs.subst →
      (SymTerm.metaVar m).fullyResolve σ = t.fullyResolve σ)
    (hTrace : ∀ a ∈ cs.traceActions, actionWitnessed Proto dt a σ)
    : fc.triggeredBy Proto dt σ := by
  sorry

/-- When checkForbidden finds a satisfied clause that's in the forbidden list,
    the SearchInvariant holds (no valid trace can satisfy all conditions).

    Proof: Assume a witness (dt, σ). From the invariant conditions, the clause
    is both triggered (via isSatisfied bridge) and not triggered (from the
    forbidden clause condition). Contradiction. -/
lemma forbiddenClause_from_searchInvariant (Proto : Protocol)
    (fc : ForbiddenClause) (fcs : List ForbiddenClause)
    (cs : ConstraintSystem) (goals : List BackwardGoal)
    (hCheck : cs.checkForbidden = some fc)
    (hIn : fc ∈ fcs)
    : SearchInvariant Proto goals fcs cs := by
  intro ⟨dt, σ, htraces, hvalid, hSubst, hgoals, hforbidden, hTrace⟩
  -- From hIn and hforbidden: ¬fc.triggeredBy Proto dt σ
  have hNotTriggered := hforbidden fc hIn
  -- checkForbidden = some fc implies fc.isSatisfied cs = true
  have hSat : fc.isSatisfied cs = true := by
    have h : cs.forbiddenClauses.find? (fun x => x.isSatisfied cs) = some fc := hCheck
    exact @List.find?_some _ (fun x => x.isSatisfied cs) fc cs.forbiddenClauses h
  -- Bridge: isSatisfied + subst consistency + trace witnessing → triggeredBy
  have hTriggered := isSatisfied_implies_triggeredBy Proto fc cs dt σ hSat hSubst hTrace
  exact hNotTriggered hTriggered

-- ============================================================================
-- Source Exhaustiveness
-- ============================================================================

/-- When source enumeration is exhaustive and every branch satisfies the invariant,
    the invariant holds for the parent goal set.

    Proof sketch: Assume ∃ (dt, σ). The goal is witnessed on dt. By source
    exhaustiveness, some source explains it under σ'. The branch's invariant
    for that source gives a contradiction. -/
lemma sourceExhaustive_searchInvariant (Proto : Protocol)
    (config : ProtocolBackwardConfig) (goal : BackwardGoal)
    (rest : List BackwardGoal) (fcs : List ForbiddenClause)
    (cs : ConstraintSystem)
    (hBranches : ∀ src ∈ enumerateSources config goal cs,
      SearchInvariant Proto (src.newGoals ++ rest) fcs
        (src.cs.addActions src.emittedActions))
    : SearchInvariant Proto (goal :: rest) fcs cs := by
  sorry

-- ============================================================================
-- Intrinsic Backward Search
-- ============================================================================

/-
idea: we want to prove Running implies Fresh
1. we encode this property by extracting the premises of all rules R whose
    application results in the corresponding Running event.
2. we have to prove that the premise P of each rule r ∈ R is impossible
3. we show impossibility by proving that there is a fact in P that cannot
    be derived

visually:
Running ==> Fresh
        /\
       /  \
   r1 /    \ r2   R = {r1, r2}
     /      \
   P_1      P_2    P_1 is premise of r1, P_2 is premise of r2
   / \       |
  /   \      |
G_11 G_12   G_21    G_11 is goal deriving the first fact in P_1


after step 1, we have to proof systems with the following constraints:
system 1: detailedRuleAppliedAt tr r1 i
system 2: detailedRuleAppliedAt tr r2 i

focusing on system 1, we obtain two goals G_11 and G_12
G_11: detailedRuleAppliedAt tr r1 i ∧
      factOccursAt tr G_11 j ∧ j ≤ i
G_12: detailedRuleAppliedAt tr r1 i ∧
      factOccursAt tr G_12 j ∧ j ≤ i

-/

-- ============================================================================
-- Type-Safe Meta Variable IDs
-- ============================================================================

/-- Opaque ID for index meta variables. Distinct from Nat (concrete indices)
    and from TermMetaId to prevent mix-ups. -/
structure IndexMetaId where
  val : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Ord

instance : LT IndexMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := IndexMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

/-- Opaque ID for term meta variables. Distinct from IndexMetaId
    and from Term to prevent mix-ups. -/
structure TermMetaId where
  val : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Ord

instance : LT TermMetaId := ⟨fun a b => a.val < b.val⟩
instance : DecidableRel (α := TermMetaId) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.val < b.val))

-- ============================================================================
-- Index Variables and Constraints
-- ============================================================================

/-- Index variable: either a concrete trace step index, a meta variable
    to be determined by constraint solving, or a named Skolem constant. -/
inductive IndexVar where
  | concrete : Nat → IndexVar
  | metaIdx : IndexMetaId → IndexVar
  | skolem : String → Nat → IndexVar
  deriving DecidableEq, Repr, BEq, Hashable

/-- Ordering constraint: smaller < larger -/
structure IndexConstraint where
  smaller : IndexVar
  larger : IndexVar
  deriving DecidableEq, Repr

/-- Assignment of index meta variables to concrete indices -/
abbrev IndexValuation := IndexMetaId → Nat

def IndexVar.eval : IndexVar → IndexValuation → Nat
  | .concrete n, _ => n
  | .metaIdx id, v => v id
  | .skolem _ n, _ => n

def IndexVar.describe : IndexVar → String
  | .concrete n => toString n
  | .metaIdx id => s!"?i{id.val}"
  | .skolem name _ => name

def IndexConstraint.describe (ic : IndexConstraint) : String :=
  s!"{IndexVar.describe ic.smaller} < {IndexVar.describe ic.larger}"

/-- All meta variable indices in this IndexVar are strictly less than bound.
    Used to express that nextIndexMeta is fresh w.r.t. existing index variables. -/
def IndexVar.metaLt : IndexVar → IndexMetaId → Prop
  | .concrete _, _ => True
  | .metaIdx id, bound => id < bound
  | .skolem _ _, _ => True

/-- If iv.metaLt bound, then evaluations agree when valuations agree below bound -/
lemma IndexVar.eval_eq_of_metaLt {iv : IndexVar} {bound : IndexMetaId}
    (hlt : iv.metaLt bound) (v₁ v₂ : IndexValuation)
    (heq : ∀ x : IndexMetaId, x < bound → v₁ x = v₂ x) :
    iv.eval v₁ = iv.eval v₂ := by
  cases iv with
  | concrete n => rfl
  | metaIdx id => exact heq id hlt
  | skolem name n => rfl

-- ============================================================================
-- Term Variables
-- ============================================================================

/-- Term variable: either a concrete term, a meta variable to be determined,
    or a named Skolem constant (concrete term with a human-readable display name). -/
inductive TermVar where
  | concrete : Term → TermVar
  | metaVar : TermMetaId → TermVar
  | skolem : String → Term → TermVar
  deriving DecidableEq, Repr, BEq, Hashable

/-- Assignment of term meta variables to concrete terms -/
abbrev TermValuation := TermMetaId → Term

def TermVar.eval : TermVar → TermValuation → Term
  | .concrete t, _ => t
  | .metaVar id, tv => tv id
  | .skolem _ t, _ => t

def TermVar.describe : TermVar → String
  | .concrete t => toString t
  | .metaVar id => s!"?t{id.val}"
  | .skolem name _ => name

/-- Name-based equality for TermVar: for skolem variables, compares only the name,
    ignoring the concrete Term witness. This makes validation independent of
    the actual term values carried by skolem variables. -/
def TermVar.nameEq : TermVar → TermVar → Bool
  | .concrete t1, .concrete t2 => t1 == t2
  | .metaVar id1, .metaVar id2 => id1 == id2
  | .skolem s1 _, .skolem s2 _ => s1 == s2
  | _, _ => false

def TermVar.metaLt : TermVar → TermMetaId → Prop
  | .concrete _, _ => True
  | .metaVar id, bound => id < bound
  | .skolem _ _, _ => True

lemma TermVar.eval_eq_of_metaLt {tv : TermVar} {bound : TermMetaId}
    (hlt : tv.metaLt bound) (val₁ val₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → val₁ x = val₂ x) :
    tv.eval val₁ = tv.eval val₂ := by
  cases tv with
  | concrete t => rfl
  | metaVar id => exact heq id hlt
  | skolem name t => rfl

-- ============================================================================
-- Fact Patterns (TamarinFact with TermVar instead of Term)
-- ============================================================================

namespace Intrinsic

/-- A fact pattern mirrors TamarinFact but uses TermVar instead of Term,
    allowing term meta variables in fact arguments. -/
inductive FactPattern where
  | In : TermVar → FactPattern
  | Out : TermVar → FactPattern
  | Fr : TermVar → FactPattern
  | Psk : TermVar → TermVar → TermVar → FactPattern
  | KD : TermVar → FactPattern
  | KU : TermVar → FactPattern
  | Setup_I : TermVar → TermVar → TermVar → TermVar → FactPattern
  | Setup_R : TermVar → TermVar → TermVar → TermVar → FactPattern
  | St_I_1 : TermVar → TermVar → TermVar → TermVar → TermVar → FactPattern
  | St_R_1 : TermVar → TermVar → TermVar → TermVar → TermVar → FactPattern
  | St_I_2 : TermVar → TermVar → TermVar → TermVar → TermVar → FactPattern
  | St_R_2 : TermVar → TermVar → TermVar → TermVar → TermVar → FactPattern
  deriving Repr

def FactPattern.eval (fp : FactPattern) (tv : TermValuation) : TamarinFact :=
  match fp with
  | .In t => .In (t.eval tv)
  | .Out t => .Out (t.eval tv)
  | .Fr t => .Fr (t.eval tv)
  | .Psk a b c => .Psk (a.eval tv) (b.eval tv) (c.eval tv)
  | .KD t => .KD (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .Setup_I a b c d => .Setup_I (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv)
  | .Setup_R a b c d => .Setup_R (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv)
  | .St_I_1 a b c d e => .St_I_1 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_R_1 a b c d e => .St_R_1 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_I_2 a b c d e => .St_I_2 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)
  | .St_R_2 a b c d e => .St_R_2 (a.eval tv) (b.eval tv) (c.eval tv) (d.eval tv) (e.eval tv)

def FactPattern.describe (fp : FactPattern) : String :=
  match fp with
  | .In t => s!"In({t.describe})"
  | .Out t => s!"Out({t.describe})"
  | .Fr t => s!"Fr({t.describe})"
  | .Psk a b c => s!"Psk({a.describe}, {b.describe}, {c.describe})"
  | .KD t => s!"KD({t.describe})"
  | .KU t => s!"KU({t.describe})"
  | .Setup_I a b c d => s!"Setup_I({a.describe}, {b.describe}, {c.describe}, {d.describe})"
  | .Setup_R a b c d => s!"Setup_R({a.describe}, {b.describe}, {c.describe}, {d.describe})"
  | .St_I_1 a b c d e => s!"St_I_1({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_R_1 a b c d e => s!"St_R_1({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_I_2 a b c d e => s!"St_I_2({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"
  | .St_R_2 a b c d e => s!"St_R_2({a.describe}, {b.describe}, {c.describe}, {d.describe}, {e.describe})"

/-- Wrap a concrete TamarinFact as a FactPattern with all-concrete TermVars -/
def FactPattern.ofFact : TamarinFact → FactPattern
  | .In t => .In (.concrete t)
  | .Out t => .Out (.concrete t)
  | .Fr t => .Fr (.concrete t)
  | .Psk a b c => .Psk (.concrete a) (.concrete b) (.concrete c)
  | .KD t => .KD (.concrete t)
  | .KU t => .KU (.concrete t)
  | .Setup_I a b c d => .Setup_I (.concrete a) (.concrete b) (.concrete c) (.concrete d)
  | .Setup_R a b c d => .Setup_R (.concrete a) (.concrete b) (.concrete c) (.concrete d)
  | .St_I_1 a b c d e => .St_I_1 (.concrete a) (.concrete b) (.concrete c) (.concrete d) (.concrete e)
  | .St_R_1 a b c d e => .St_R_1 (.concrete a) (.concrete b) (.concrete c) (.concrete d) (.concrete e)
  | .St_I_2 a b c d e => .St_I_2 (.concrete a) (.concrete b) (.concrete c) (.concrete d) (.concrete e)
  | .St_R_2 a b c d e => .St_R_2 (.concrete a) (.concrete b) (.concrete c) (.concrete d) (.concrete e)

@[simp] lemma FactPattern.eval_ofFact (f : TamarinFact) (tv : TermValuation) :
    (FactPattern.ofFact f).eval tv = f := by
  cases f <;> rfl

/-- All term meta IDs in this pattern are below the bound -/
def FactPattern.metaLt (fp : FactPattern) (bound : TermMetaId) : Prop :=
  match fp with
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.metaLt bound
  | .Psk a b c => a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound
  | .Setup_I a b c d | .Setup_R a b c d =>
    a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound ∧ d.metaLt bound
  | .St_I_1 a b c d e | .St_R_1 a b c d e | .St_I_2 a b c d e | .St_R_2 a b c d e =>
    a.metaLt bound ∧ b.metaLt bound ∧ c.metaLt bound ∧ d.metaLt bound ∧ e.metaLt bound

lemma FactPattern.eval_eq_of_metaLt {fp : FactPattern} {bound : TermMetaId}
    (hlt : fp.metaLt bound) (tv₁ tv₂ : TermValuation)
    (heq : ∀ x : TermMetaId, x < bound → tv₁ x = tv₂ x) :
    fp.eval tv₁ = fp.eval tv₂ := by
  cases fp <;> simp [FactPattern.eval, FactPattern.metaLt] at hlt ⊢ <;>
    (try exact TermVar.eval_eq_of_metaLt hlt tv₁ tv₂ heq) <;>
    (try (obtain ⟨h1, h2, h3⟩ := hlt
          exact ⟨TermVar.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h3 tv₁ tv₂ heq⟩)) <;>
    (try (obtain ⟨h1, h2, h3, h4⟩ := hlt
          exact ⟨TermVar.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h3 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h4 tv₁ tv₂ heq⟩)) <;>
    (try (obtain ⟨h1, h2, h3, h4, h5⟩ := hlt
          exact ⟨TermVar.eval_eq_of_metaLt h1 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h2 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h3 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h4 tv₁ tv₂ heq,
                 TermVar.eval_eq_of_metaLt h5 tv₁ tv₂ heq⟩))

/-- An action fact pattern mirrors ActionFact but uses TermVar instead of Term,
    allowing term meta variables in action fact arguments. -/
inductive ActionFactPattern where
  | Fresh : TermVar → ActionFactPattern
  | Register : TermVar → TermVar → TermVar → ActionFactPattern
  | Reveal : TermVar → ActionFactPattern
  | K : TermVar → ActionFactPattern
  | KU : TermVar → ActionFactPattern
  | Running : TermVar → TermVar → TermVar → ActionFactPattern
  | Commit : TermVar → TermVar → TermVar → ActionFactPattern
  | Secret : TermVar → TermVar → TermVar → ActionFactPattern
  | Honest : TermVar → ActionFactPattern
  | Finish : ActionFactPattern
  deriving Repr, BEq

def ActionFactPattern.eval (afp : ActionFactPattern) (tv : TermValuation) : ActionFact :=
  match afp with
  | .Fresh t => .Fresh (t.eval tv)
  | .Register a b c => .Register (a.eval tv) (b.eval tv) (c.eval tv)
  | .Reveal t => .Reveal (t.eval tv)
  | .K t => .K (t.eval tv)
  | .KU t => .KU (t.eval tv)
  | .Running a b c => .Running (a.eval tv) (b.eval tv) (c.eval tv)
  | .Commit a b c => .Commit (a.eval tv) (b.eval tv) (c.eval tv)
  | .Secret a b c => .Secret (a.eval tv) (b.eval tv) (c.eval tv)
  | .Honest t => .Honest (t.eval tv)
  | .Finish => .Finish

def ActionFactPattern.describe (afp : ActionFactPattern) : String :=
  match afp with
  | .Fresh t => s!"Fresh({t.describe})"
  | .Register a b c => s!"Register({a.describe}, {b.describe}, {c.describe})"
  | .Reveal t => s!"Reveal({t.describe})"
  | .K t => s!"K({t.describe})"
  | .KU t => s!"KU({t.describe})"
  | .Running a b c => s!"Running({a.describe}, {b.describe}, {c.describe})"
  | .Commit a b c => s!"Commit({a.describe}, {b.describe}, {c.describe})"
  | .Secret a b c => s!"Secret({a.describe}, {b.describe}, {c.describe})"
  | .Honest t => s!"Honest({t.describe})"
  | .Finish => "Finish"

/-- Name-based equality for ActionFactPattern: uses TermVar.nameEq to compare
    term variables, ignoring concrete Term values in skolem variables. -/
def ActionFactPattern.nameEq : ActionFactPattern → ActionFactPattern → Bool
  | .Fresh t1, .Fresh t2 => t1.nameEq t2
  | .Register a1 b1 c1, .Register a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Reveal t1, .Reveal t2 => t1.nameEq t2
  | .K t1, .K t2 => t1.nameEq t2
  | .KU t1, .KU t2 => t1.nameEq t2
  | .Running a1 b1 c1, .Running a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Commit a1 b1 c1, .Commit a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Secret a1 b1 c1, .Secret a2 b2 c2 => a1.nameEq a2 && b1.nameEq b2 && c1.nameEq c2
  | .Honest t1, .Honest t2 => t1.nameEq t2
  | .Finish, .Finish => true
  | _, _ => false

/-- Structured action existence constraint: tracks whether an action fact
    is known to exist or known not to exist. Enables runtime contradiction
    detection when both exist and notExist for the same pattern. -/
inductive ActionExistenceConstraint where
  | «exists» : ActionFactPattern → ActionExistenceConstraint
  | notExists : ActionFactPattern → ActionExistenceConstraint
  deriving BEq, Repr

def ActionExistenceConstraint.describe : ActionExistenceConstraint → String
  | .exists afp => s!"∃ k, {afp.describe} @ k"
  | .notExists afp => s!"¬∃ j, {afp.describe} @ j"

end Intrinsic
open Intrinsic

-- ============================================================================
-- Backward Search Goals
-- ============================================================================

/-- Structured goal type: inspectable at runtime, derives proposition via toProp -/
inductive BackwardSearchGoal {Proto : Protocol} where
  | factGoal : FactPattern → IndexVar → BackwardSearchGoal
  | custom : String → (DetailedTrace Proto → TermValuation → Prop) → BackwardSearchGoal

/-- Convert structured goal to its underlying proposition.
    factGoal goals depend on both index and term valuations; custom goals ignore index valuation. -/
def BackwardSearchGoal.toProp {Proto : Protocol}
    : @BackwardSearchGoal Proto → DetailedTrace Proto → IndexValuation → TermValuation → Prop
  | .factGoal fp iv => fun dt v tv => factOccursAt dt (fp.eval tv) (iv.eval v)
  | .custom _ p => fun dt _ tv => p dt tv

@[simp] lemma BackwardSearchGoal.toProp_factGoal {Proto : Protocol}
    (fp : FactPattern) (iv : IndexVar) (dt : DetailedTrace Proto) (v : IndexValuation) (tv : TermValuation) :
    (@BackwardSearchGoal.factGoal Proto fp iv).toProp dt v tv ↔ factOccursAt dt (fp.eval tv) (iv.eval v) :=
  Iff.rfl

/-- Human-readable description of a structured goal -/
def BackwardSearchGoal.describe {Proto : Protocol}
    : @BackwardSearchGoal Proto → String
  | .factGoal fp iv => s!"{fp.describe} at {iv.describe}"
  | .custom desc _ => desc

-- ============================================================================
-- Backward Search State
-- ============================================================================

structure BackwardSearchState {Proto : Protocol} where
  constraints : (dt : DetailedTrace Proto) → TermValuation → Prop
  goals : List (@BackwardSearchGoal Proto)
  indexConstraints : List IndexConstraint
  actionConstraints : List ActionExistenceConstraint
  nextIndexMeta : IndexMetaId
  nextTermMeta : TermMetaId

/-- Check if the action constraints contain a contradiction:
    some action fact pattern appears in both an `exists` and a `notExists` constraint. -/
def BackwardSearchState.hasActionContradiction {Proto : Protocol}
    (s : @BackwardSearchState Proto) : Bool :=
  s.actionConstraints.any fun c1 =>
    s.actionConstraints.any fun c2 =>
      match c1, c2 with
      | .notExists afp1, .exists afp2 => afp1.nameEq afp2
      | _, _ => false

/-- Well-formedness: all meta variable indices in the state are < nextIndexMeta/nextTermMeta.
    This ensures that nextIndexMeta/nextTermMeta are fresh and can be safely allocated. -/
def BackwardSearchState.wf {Proto : Protocol} (s : @BackwardSearchState Proto) : Prop :=
  (∀ ic ∈ s.indexConstraints,
    ic.smaller.metaLt s.nextIndexMeta ∧ ic.larger.metaLt s.nextIndexMeta) ∧
  (∀ g ∈ s.goals, ∀ fp iv,
    g = @BackwardSearchGoal.factGoal Proto fp iv →
      iv.metaLt s.nextIndexMeta ∧ fp.metaLt s.nextTermMeta)

def BackwardSearchState.proved {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt →
    ∃ tv : TermValuation, s.constraints dt tv ∧
      ∃ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) ∧
        ∀ g ∈ s.goals, g.toProp dt v tv

def BackwardSearchState.contradicts {Proto : Protocol} (s : @BackwardSearchState Proto) : (DetailedTrace Proto) → Prop :=
  fun dt => DetailedTraces dt → DetailedValid dt →
    ∀ tv : TermValuation, s.constraints dt tv →
      ∀ v : IndexValuation,
        (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) →
        ∃ g ∈ s.goals, ¬(g.toProp dt v tv)

abbrev BackwardSearchState.mkContradiction {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop) :=
  BackwardSearchState.mk (fun dt _ => constraints dt) [] [] [] ⟨0⟩ ⟨0⟩

lemma BackwardSearchState.mkContradictionProof {Proto : Protocol}
    (constraints : (dt : DetailedTrace Proto) → Prop)
    (hcontra : ∀ dt, DetailedValid dt → constraints dt → False) :
    ∀ dt, (BackwardSearchState.mkContradiction constraints).contradicts dt := by
  intro dt _htraces hvalid _tv hconst _v _hic
  exfalso
  exact hcontra dt hvalid hconst

-- ============================================================================
-- Generic Backward Search Framework (Protocol-Independent)
-- ============================================================================

/-- Result of a backward search step: successor states + soundness proof.
    - .successors: computable data — Lean can reduce this to a concrete list
    - .soundness: proof (Prop) — erased at runtime, used only during typechecking -/
structure StepResult {Proto : Protocol} (s : @BackwardSearchState Proto) where
  successors : List (@BackwardSearchState Proto)
  soundness :
    (∀ succ ∈ successors, ∀ dt, succ.contradicts dt) →
    ∀ dt, s.contradicts dt

/-- One source: a rule that can produce a fact.
    Specifies the rule name, any additional constraints learned,
    and the premises of the rule (as FactPatterns).
    The backward search framework handles introducing index meta variables
    and ordering constraints — the source just lists its premises. -/
structure FactSource {Proto : Protocol} where
  name : String
  /-- Additional constraints learned from this source (e.g., ∃ k, Fresh n at k) -/
  newConstraints : (dt : DetailedTrace Proto) → TermValuation → Prop
  /-- Premises of the producing rule — become factGoal subgoals at the rule's step index -/
  premises : List FactPattern
  /-- Action facts emitted by this rule application -/
  actionFacts : List ActionFactPattern

/-- Complete enumeration of rules producing a fact matching pattern fp.
    The protocol must provide this for each fact type.
    Completeness: for any occurrence of fp.eval tv at step i, some source explains it
    via a rule application at step j < i, with all premises holding at j under the same tv. -/
structure FactSourceEnumeration {Proto : Protocol} (fp : FactPattern) where
  sources : List (@FactSource Proto)
  complete : ∀ dt (i : Nat) (tv : TermValuation),
    DetailedTraces dt → DetailedValid dt →
    factOccursAt dt (fp.eval tv) i →
    ∃ src ∈ sources, ∃ j, j < i ∧
      src.newConstraints dt tv ∧
      ∀ p ∈ src.premises, factOccursAt dt (p.eval tv) j

/-- Helper: if l[n]? = some a then a ∈ l -/
private lemma mem_of_getElem?_eq_some {α : Type*} {l : List α} {n : Nat} {a : α}
    (h : l[n]? = some a) : a ∈ l := by
  simp [List.getElem?_eq_some_iff] at h
  obtain ⟨hlt, heq⟩ := h
  exact heq ▸ List.getElem_mem hlt

/-- Helper: membership in eraseIdx implies membership in original -/
private lemma mem_of_mem_eraseIdx {α : Type*} {l : List α} {i : Nat} {a : α}
    (h : a ∈ l.eraseIdx i) : a ∈ l := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => exact List.Mem.tail _ (by simpa [List.eraseIdx] using h)
    | succ i =>
      simp [List.eraseIdx] at h
      cases h with
      | inl h => exact h ▸ List.Mem.head _
      | inr h => exact List.Mem.tail _ (ih h)

/-- Internal: construct a StepResult from a completeness proof.
    If all goals hold under some valuations, some successor is fully satisfied
    under an extended index valuation (same term valuation). -/
def goalResolution {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (successors : List (@BackwardSearchState Proto))
    (hcomplete : ∀ dt v tv, DetailedTraces dt → DetailedValid dt → s.constraints dt tv →
      (∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v) →
      (∀ g ∈ s.goals, g.toProp dt v tv) →
      ∃ succ ∈ successors, ∃ v',
        succ.constraints dt tv ∧
        (∀ ic ∈ succ.indexConstraints, ic.smaller.eval v' < ic.larger.eval v') ∧
        (∀ sg ∈ succ.goals, sg.toProp dt v' tv))
    : StepResult s :=
  { successors := successors
    soundness := by
      intro hAllContra dt
      unfold BackwardSearchState.contradicts
      intro htraces hvalid tv hconst v hic
      by_contra hnotContra
      push_neg at hnotContra
      obtain ⟨succ, hsucc_mem, v', hsucc_const, hsucc_ic, hsucc_goals⟩ :=
        hcomplete dt v tv htraces hvalid hconst hic hnotContra
      have hcontra := hAllContra succ hsucc_mem dt
      unfold BackwardSearchState.contradicts at hcontra
      obtain ⟨sg, hsg_mem, hsg_neg⟩ := hcontra htraces hvalid tv hsucc_const v' hsucc_ic
      exact hsg_neg (hsucc_goals sg hsg_mem) }

/-- One step of backward search for a factOccursAt goal.
    The framework introduces a fresh index meta variable jMeta for the rule
    application step, adds constraint jMeta < iv, and creates factGoal subgoals
    for each premise at jMeta.
    Executable: computes successors from fse.sources (one per source).
    Intrinsic: .soundness proves that closing all successors implies s contradicts. -/
def factResolutionStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (fp : FactPattern) (iv : IndexVar)
    (hGoalIsFact : s.goals[goalIdx]? = some (.factGoal fp iv))
    (fse : @FactSourceEnumeration Proto fp)
    (hwf : s.wf)
    : StepResult s :=
  let jMeta := IndexVar.metaIdx s.nextIndexMeta
  goalResolution s
    (fse.sources.map fun src =>
      @BackwardSearchState.mk Proto
        (fun dt tv => s.constraints dt tv ∧ src.newConstraints dt tv)
        (src.premises.map (fun p => @BackwardSearchGoal.factGoal Proto p jMeta) ++ s.goals.eraseIdx goalIdx)
        ({ smaller := jMeta, larger := iv } :: s.indexConstraints)
        (s.actionConstraints ++ src.actionFacts.map .exists)
        ⟨s.nextIndexMeta.val + 1⟩
        s.nextTermMeta)
    (by
      obtain ⟨hFreshIC, hFreshGoals⟩ := hwf
      intro dt v tv htraces hvalid hconst hic hallgoals
      -- The resolved goal holds under v, tv
      have hGoalMem := mem_of_getElem?_eq_some hGoalIsFact
      have hFactHolds : factOccursAt dt (fp.eval tv) (iv.eval v) :=
        (BackwardSearchGoal.toProp_factGoal fp iv dt v tv).mp (hallgoals _ hGoalMem)
      -- FSE completeness gives a source and rule application step j
      obtain ⟨src, hsrc_mem, j, hj_lt, hnew_const, hprems⟩ :=
        fse.complete dt (iv.eval v) tv htraces hvalid hFactHolds
      -- The successor for this source is in the mapped list
      refine ⟨_, List.mem_map.mpr ⟨src, hsrc_mem, rfl⟩, ?_⟩
      -- Extended valuation: maps nextIndexMeta to j, agrees with v elsewhere
      let v' : IndexValuation := fun (x : IndexMetaId) => if x = s.nextIndexMeta then j else v x
      have hv'_agree : ∀ x : IndexMetaId, x < s.nextIndexMeta → v' x = v x :=
        fun x hx => if_neg (by intro heq; subst heq; exact Nat.lt_irrefl _ hx)
      refine ⟨v', ⟨hconst, hnew_const⟩, ?_, ?_⟩
      -- Index constraints (new + old)
      · intro ic hic_mem
        simp only [List.mem_cons] at hic_mem
        rcases hic_mem with rfl | hic_old
        · -- New constraint: jMeta < iv
          show v' s.nextIndexMeta < iv.eval v'
          simp only [v', if_pos rfl]
          rw [IndexVar.eval_eq_of_metaLt (hFreshGoals _ hGoalMem fp iv rfl).1 v' v hv'_agree]
          exact hj_lt
        · -- Old constraint: holds under v, transfer to v' via freshness
          have ⟨hsf, hlf⟩ := hFreshIC _ hic_old
          rw [IndexVar.eval_eq_of_metaLt hsf v' v hv'_agree,
              IndexVar.eval_eq_of_metaLt hlf v' v hv'_agree]
          exact hic _ hic_old
      -- Goals (new premises + surviving)
      · intro sg hsg_mem
        simp only [List.mem_append, List.mem_map] at hsg_mem
        rcases hsg_mem with ⟨p, hp_mem, rfl⟩ | hsg_old
        · -- New premise goal: factOccursAt dt (p.eval tv) j
          simp only [BackwardSearchGoal.toProp_factGoal, IndexVar.eval]
          show factOccursAt dt (p.eval tv) (v' s.nextIndexMeta)
          simp only [v', if_pos rfl]
          exact hprems p hp_mem
        · -- Surviving goal from eraseIdx
          have hg_mem := mem_of_mem_eraseIdx hsg_old
          cases sg with
          | factGoal fp' giv =>
            simp only [BackwardSearchGoal.toProp_factGoal]
            have ⟨hiv_lt, hfp_lt⟩ := hFreshGoals _ hg_mem fp' giv rfl
            rw [IndexVar.eval_eq_of_metaLt hiv_lt v' v hv'_agree]
            exact (BackwardSearchGoal.toProp_factGoal fp' giv dt v tv).mp (hallgoals _ hg_mem)
          | custom desc p =>
            exact hallgoals _ hg_mem)

/-- Contradiction from unsatisfiable constraints.
    Returns StepResult with empty successors (vacuously sound). -/
def constraintContradiction {Proto : Protocol} (s : @BackwardSearchState Proto)
    (h : ∀ dt tv, DetailedValid dt → s.constraints dt tv → False) :
    StepResult s :=
  { successors := []
    soundness := fun _ dt => by
      unfold BackwardSearchState.contradicts
      intro _htraces hvalid tv hconst _v _hic
      exact False.elim (h dt tv hvalid hconst) }

/-- Contradiction from unsatisfiable index constraints.
    When ordering constraints form a cycle, no valuation can satisfy them. -/
def indexContradiction {Proto : Protocol} (s : @BackwardSearchState Proto)
    (h : ∀ v : IndexValuation, ¬(∀ ic ∈ s.indexConstraints, ic.smaller.eval v < ic.larger.eval v))
    : StepResult s :=
  { successors := []
    soundness := fun _ dt => by
      unfold BackwardSearchState.contradicts
      intro _htraces _hvalid _tv _hconst v hic
      exact absurd hic (h v) }

def goal {Proto : Protocol} := ∀ tr I R n, @Traces Proto tr → @Valid Proto tr → ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j
def step1 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∃ i, detailedAtIdx dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, detailedAtIdx dt (ActionFact.Fresh n) j
def step1neg {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ i, detailedAtIdx dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g11 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ sid psk i, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g12 {Proto : Protocol} (dt : DetailedTrace Proto) (n : Term) (_hValid : @DetailedValid Proto dt) := ∀ i, factOccursAt dt (TamarinFact.Fr n) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False
def g21 {Proto : Protocol} (dt : DetailedTrace Proto) (I R n : Term) (_hValid : @DetailedValid Proto dt) := ∀ sid psk i, factOccursAt dt (TamarinFact.St_R_1 R sid I psk n) i → (∃ j, ¬detailedAtIdx dt (ActionFact.Fresh n) j) → False

abbrev i1SendApp (I R sid psk n : Term) (hn : IsFresh n) := RuleApplication.mk
  { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n }
  { ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n) }
  { TamarinFact.St_I_1 I sid R psk n, TamarinFact.Out (Term.SEnc (Term.Pair (Term.Const "1") n) psk) }
  (Rule.protocol (@MinimalProtocolRule.i1Send n I sid R psk hn))

def overallproperty := @BackwardSearchState.mk MinimalProtocol (fun _ _ => true) [.custom "∀ I R n i, Running i → ∃ j, Fresh j" (fun dt _tv => (∀ I R n i, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j))] [] [] ⟨0⟩ ⟨0⟩
def state1 (n : Term) := @BackwardSearchState.mk MinimalProtocol (fun dt _tv => ¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) [.custom "∃ I R i, Running i" (fun dt _tv => ∃ I R i, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i)] [] [.notExists (.Fresh (.skolem "n" n))] ⟨0⟩ ⟨0⟩
def state2 (I R n : Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol
  (fun dt _tv => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i)
  [.factGoal (.Setup_I (.skolem "I" I) (.metaVar ⟨0⟩) (.skolem "R" R) (.metaVar ⟨1⟩)) (.skolem "i" i),
   .factGoal (.Fr (.skolem "n" n)) (.skolem "i" i)]
  [] [.notExists (.Fresh (.skolem "n" n))] ⟨0⟩ ⟨2⟩
-- def state3 (n: Term) (i : Nat) := @BackwardSearchState.mk MinimalProtocol (fun dt => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ (∃ I R, @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i) ∧ (∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k)) []
def state3 (I R n : Term) (i : Nat) := BackwardSearchState.mkContradiction (fun dt => (¬∃ j, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) j) ∧ @detailedAtIdx MinimalProtocol dt (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i ∧ (∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh n) k))

theorem state3_contradicted (I R n : Term) (i : Nat) :
    ∀ dt, (state3 I R n i).contradicts dt := by
  intro dt _htraces hvalid _tv hconst v _hic
  simp only [state3] at hconst
  obtain ⟨hnfresh, _, hfresh⟩ := hconst
  exact absurd hfresh hnfresh

theorem state3_contradicted2 (I R n : Term) (i : Nat) :
    ∀ dt, (state3 I R n i).contradicts dt := by
  apply BackwardSearchState.mkContradictionProof
  intro dt _hvalid ⟨hnfresh, _, hfresh⟩
  exact absurd hfresh hnfresh

theorem state2_contradicted (I R n : Term) (i : Nat) :
    ∀ dt, (state2 I R n i).contradicts dt := by
  sorry

theorem state2_to_state1 (n : Term) :
    (∀ I R i (dt : DetailedTrace MinimalProtocol), (state2 I R n i).contradicts dt) →
    (∀ dt : DetailedTrace MinimalProtocol, (state1 n).contradicts dt) := by
  sorry

theorem state1_to_overallproperty :
    (∀ n (dt : DetailedTrace MinimalProtocol), (state1 n).contradicts dt) →
    (∀ dt : DetailedTrace MinimalProtocol, overallproperty.proved dt) := by
  sorry

theorem overallproperty_to_goal :
    (∀ dt : DetailedTrace MinimalProtocol, overallproperty.proved dt) →
    @goal MinimalProtocol := by
  sorry

-- ============================================================================
-- MinimalPSK FactSourceEnumeration Instances (Framework Usage Example)
-- ============================================================================

/-- FactSourceEnumeration for Fr(t): the only rule producing Fr is the built-in fr rule.
    When Fr(t.eval tv) is in the state, Fr_implies_creation gives us ∃ k, Fresh (t.eval tv) at k. -/
def frSourceEnumeration (t : TermVar) : @FactSourceEnumeration MinimalProtocol (.Fr t) where
  sources := [{ name := "fr"
                newConstraints := fun dt tv => ∃ k, @detailedAtIdx MinimalProtocol dt (ActionFact.Fresh (t.eval tv)) k
                premises := []
                actionFacts := [.Fresh t] }]
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    refine ⟨_, List.Mem.head _, ?_⟩
    -- Fr was produced by the built-in fr rule at some step idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    refine ⟨idx', hidx, ?_, by intro p hp; simp at hp⟩
    -- newConstraints: ∃ k, Fresh n at k
    unfold factOccursAt at hfact
    obtain ⟨dt', tail, s', hdt_eq, hsteps, hFr_in_s⟩ := hfact
    obtain ⟨k, _, hFresh_k, _⟩ := Fr_implies_creation hsteps hFr_in_s
    refine ⟨k, ?_⟩
    have htraces' : DetailedTraces (dt' ++ tail) := by rw [hdt_eq]; exact htraces
    have := detailedAtIdx_transitive hFresh_k htraces'
    rw [hdt_eq] at this
    exact this

/-- FactSourceEnumeration for Setup_I: the only rule producing Setup_I is initA.
    When Setup_I(I, sid, R, psk) is in the state, it was produced by initA,
    which consumed Fr(sid) and Psk(I, R, psk) from the state at the rule's step.

    ## General Pattern for Implementing FSE for an Arbitrary Fact

    To implement `FactSourceEnumeration` for a fact `f` in a protocol:

    1. **Identify all rules producing `f`**: Scan `ProtocolRule` for rules with `f ∈ Q`
       (conclusion). Each such rule becomes one entry in `sources`.

    2. **For each producing rule**: Create a `FactSource` with:
       - `name`: human-readable rule name
       - `newConstraints`: additional conditions learned (often `fun _ => True`)
       - `premises`: the TamarinFacts consumed by the rule. The framework handles
         introducing a fresh index meta variable j for the rule step and creating
         `factGoal p j` subgoals for each premise p.

    3. **Prove completeness**: Use `factOccursAt_ruleAppliedAt` to get the producing
       rule and its step `idx'`, then case-split on rules (`cases r`). For each case:
       - Built-in rules: `simp at hq` to eliminate non-producing rules
       - Protocol rules: `cases pr` to match the specific rule constructor
       - For the matching rule: provide `idx'` as the witness for `j`, `hidx` for
         `j < i`, and use `ruleAppliedAt_factOccursAt` to show premises occur at `idx'`. -/
def setupISourceEnumeration (a b c d : TermVar) :
    @FactSourceEnumeration MinimalProtocol (.Setup_I a b c d) where
  sources := [{ name := "initA"
                newConstraints := fun _ _ => True
                premises := [.Fr b, .Psk a c d]
                actionFacts := [] }]
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    -- Setup_I was produced by some rule at idx' < i
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    -- Case split: only initA produces Setup_I
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @initA sid' I' R' psk' hid hI hR =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq, hd_eq⟩ := hq
        refine ⟨_, List.Mem.head _, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        cases hp with
        | inl hfr =>
          subst hfr; simp [FactPattern.eval]
          rw [hb_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
        | inr hpsk =>
          subst hpsk; simp [FactPattern.eval]
          rw [ha_eq, hc_eq, hd_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | registerPsk _ _ _ => simp at hq
      | revealPsk => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

/-- FactSourceEnumeration for Psk(a, b, c): the only rule producing Psk is registerPsk.
    registerPsk consumes Fr(psk) and produces Psk(A, B, psk). -/
def pskSourceEnumeration (a b c : TermVar) :
    @FactSourceEnumeration MinimalProtocol (.Psk a b c) where
  sources := [{ name := "registerPsk"
                newConstraints := fun _ _ => True
                premises := [.Fr c]
                actionFacts := [.Register a b c] }]
  complete := by
    intro dt i tv htraces _hvalid hfact
    simp [FactPattern.eval] at hfact
    obtain ⟨P, L, Q, r, idx', hraa, hq, hidx⟩ := factOccursAt_ruleAppliedAt hfact
    cases r with
    | builtIn bir => cases bir <;> simp at hq
    | protocol pr =>
      cases pr with
      | @registerPsk psk' A' B' hfr hA hB =>
        simp at hq
        obtain ⟨ha_eq, hb_eq, hc_eq⟩ := hq
        refine ⟨_, List.Mem.head _, idx', hidx, trivial, ?_⟩
        intro p hp
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        subst hp; simp [FactPattern.eval]
        rw [hc_eq]; exact ruleAppliedAt_factOccursAt _ (by simp) hraa
      | revealPsk => simp at hq
      | initA _ _ _ => simp at hq
      | initB _ _ _ => simp at hq
      | i1Send _ => simp at hq
      | r1Receive => simp at hq
      | b2Send => simp at hq
      | a2Receive _ => simp at hq

-- ============================================================================
-- Runtime Step Execution (for REPL)
-- ============================================================================

/-- Attempt a fact resolution step at runtime. Returns none if:
    - goalIdx is out of range
    - goal at goalIdx is not a factGoal
    - no FactSourceEnumeration is available for the fact -/
def performStep {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (goalIdx : Nat)
    (fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp))
    : Option (StepResult s) :=
  match s.goals[goalIdx]? with
  | some (.factGoal fp iv) =>
    match fseLookup fp with
    | some fse =>
      some (factResolutionStep s goalIdx fp iv (by sorry) fse (by sorry))
    | none => none
  | _ => none

/-- FSE lookup for MinimalPSK protocol.
    Maps each fact pattern to its FactSourceEnumeration (if available). -/
def minimalPSKFseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration MinimalProtocol fp)
  | .Fr t => some (frSourceEnumeration t)
  | .Setup_I a b c d => some (setupISourceEnumeration a b c d)
  | .Psk a b c => some (pskSourceEnumeration a b c)
  | _ => none

-- ============================================================================
-- Proof Replay System
-- ============================================================================

/-- A proof replay tree: records the backward search strategy.
    `.step goalIdx cont` resolves the goal at goalIdx using the first source,
    then continues with `cont` on the resulting successor state.
    `.contradiction` marks a leaf where action constraints contradict.
    Note: assumes each FSE has exactly one source (sufficient for MinimalPSK). -/
inductive ProofReplay where
  | contradiction : ProofReplay
  | step : (goalIdx : Nat) → ProofReplay → ProofReplay
  deriving Repr

/-- Validate a proof replay against a backward search state.
    Checks structural validity: goal indices, FSE availability,
    and that leaves have genuine action constraint contradictions.
    Structurally recursive on ProofReplay, giving definitional reduction. -/
def validateReplay {Proto : Protocol}
    (s : @BackwardSearchState Proto)
    (fseLookup : (fp : FactPattern) → Option (@FactSourceEnumeration Proto fp))
    : ProofReplay → Bool
  | .contradiction => s.hasActionContradiction
  | .step goalIdx cont =>
    match performStep s goalIdx fseLookup with
    | some sr => match sr.successors with
      | [succ] => validateReplay succ fseLookup cont
      | _ => false
    | none => false

-- Future work: replayToProof that chains StepResult.soundness calls
-- to produce a formal `∀ dt, s.contradicts dt` proof from a validated replay.
-- Requires PLift to wrap Prop into Type for Option, plus an action-constraint
-- soundness invariant connecting structured actionConstraints to opaque constraints.

-- Smoke test: validate the proof replay for path 0/0/0/0/1/0
#eval! validateReplay
  (state2 (Term.Fresh 1) (Term.Fresh 2) (Term.Fresh 0) 0)
  minimalPSKFseLookup
  (.step 0 (.step 0 (.step 1 .contradiction)))

/-- Use the framework to prove state2 contradicts via factResolutionStep on the Fr goal.
    Replaces the manual `state2_contradicted` proof using the generic framework. -/
theorem state2_contradicted_via_framework (I R n : Term) (i : Nat) :
    ∀ dt, (state2 I R n i).contradicts dt := by
  let step := factResolutionStep (state2 I R n i) 1
    (.Fr (.skolem "n" n)) (.skolem "i" i)
    (by simp [state2])
    (frSourceEnumeration (.skolem "n" n))
    ⟨by simp [state2], by
      intro g hg fp iv heq; simp [state2] at hg
      rcases hg with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := heq
        simp only [state2, IndexVar.metaLt, FactPattern.metaLt, TermVar.metaLt]
        decide
      · simp at heq; obtain ⟨rfl, rfl⟩ := heq
        exact ⟨trivial, trivial⟩⟩
  apply step.soundness
  intro succ hmem dt
  simp only [step, factResolutionStep, goalResolution, frSourceEnumeration,
    List.map, List.mem_cons, List.mem_nil_iff, or_false] at hmem
  subst hmem
  unfold BackwardSearchState.contradicts
  intro _htraces hvalid tv hconst v _hic
  simp only [state2] at hconst
  obtain ⟨⟨hnfresh, _⟩, hfresh⟩ := hconst
  exact absurd hfresh hnfresh

/--
def greedySearchInternal {Proto : Protocol}
    (s : BackwardSearchState)
    (R : Trace → Prop)
    (fuel : Nat)
    (hR : (tr : Trace) → R = ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j)
    : { done : Bool // done → ∀ tr, Traces tr → Valid tr → R tr } :=
  match s.goals with
  | [] => sorry

  match fuel with
  | 0 => ⟨false, fun h => absurd h (by decide)⟩
  | fuel + 1 =>
    have nextStates := backwardSearchStep s
    sorry

def greedySearch {Proto : Protocol}
    (R : Trace → Prop)
    (fuel : Nat)
    (hR : (tr : Trace) → R = ∃ i, atIdx Proto tr (ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n)) i → ∃ j, atIdx Proto tr (ActionFact.Fresh n) j)
    : { done : Bool // done → ∀ tr, Traces tr → Valid tr → R tr } :=
  have initSS := initBackwardSearchExample
  sorry

-- Q is the RHS of the implication that we want to prove
def initBackwardSearchExample {Proto : Protocol} (dt : DetailedTrace Proto) (f : ActionFact) (Q : DetailedTrace Proto → Prop)
  (hdt : DetailedTraces dt)
  (hvalid : DetailedValid dt)
  (hf : f = ActionFact.Running (Term.Const "R") (Term.Const "I") (Term.Pair (Term.Pair I R) n))
  (hdai : ∃ i, @detailedAtIdx Proto dt f i)
  (hq : ∃ j, @detailedAtIdx Proto dt (ActionFact.Fresh n) j)
  : {ss : List BackwardSearchState // (hcontradictions: ∀ s, s ∈ ss → s.closed Proto) → Q dt} :=
    sorry

def initBackwardSearch {Proto : Protocol} (f : ActionFact)
  (hdai : ∃ dt i, @detailedAtIdx Proto dt f i)
  : {ss : List BackwardSearchState // (hcontradictions: ∀ s, s ∈ ss → )} :=
    sorry

def BackwardSearchInvariant (Proto : Protocol) (state : BackwardSearchState) (goals : List BackwardSearchGoal) : Prop :=
  -- Placeholder for the actual invariant conditions needed at each search node
  True

def backwardSearchStep (Proto : Protocol)
  (state : BackwardSearchState)
  : { res : BackwardSearchState × List BackwardSearchGoal // BackwardSearchInvariant Proto res.1 res.2 } :=
  sorry


def proveP1
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @g11 MinimalProtocol dt I R n hvalid ∨ @g12 MinimalProtocol dt n hvalid := by
  sorry


def proveP2
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @g21 MinimalProtocol dt I R n hvalid := by
  sorry

def proveStep1
    (dt : DetailedTrace MinimalProtocol)
    (hvalid : @DetailedValid MinimalProtocol dt)
    : @step1 MinimalProtocol dt I R n hvalid := by
  have hstep1neg : @step1neg MinimalProtocol dt I R n hvalid := by
    intro i hrunning hnfresh
    obtain ⟨P, L, Q, r, happ, hmem⟩ := detailedAtIdx_ruleAppliedAt hrunning
    -- Running at step i means some rule r was applied with Running ∈ L.
    -- For MinimalPSK, the rules producing Running("R","I",<<I,R>,n>) are:
    --   i1Send: premises {Setup_I(I,sid,R,psk), Fr(n)} → use proveP1
    --   b2Send: produces Running("I","R",...) ≠ Running("R","I",...), ruled out
    -- For b2Send, the premise {St_R_1(R,sid,I,psk,n)} → would use proveP2
    have hrule :
      ((∃ sid psk, factOccursAt dt (TamarinFact.Setup_I I sid R psk) i) ∧
       factOccursAt dt (TamarinFact.Fr n) i) ∨
      (∃ sid psk, factOccursAt dt (TamarinFact.St_R_1 R sid I psk n) i) := by
      apply detailedAtIdx_ruleAppliedAt at hrunning
      obtain ⟨P, L, Q, r, hraa, hL⟩ := hrunning
      have hP : ∃ sid psk, P = { TamarinFact.Setup_I I sid R psk, TamarinFact.Fr n } ∨ P = { TamarinFact.St_R_1 R sid I psk n } := by
        cases r with
        | builtIn bir => cases bir <;> simp at hL
        | protocol pr =>
          cases pr with
          | @i1Send n' I' sid' R' psk' hn =>
            simp at hL
            grind
          | _ =>
            simp at hL
      obtain ⟨sid, psk, hP⟩ := hP
      cases hP with
      | inl hP1 =>
        left
        apply And.intro
        {
          apply Exists.intro sid
          apply Exists.intro psk
          apply ruleAppliedAt_factOccursAt r _ hraa
          rw [hP1]
          simp
        }
        {
          apply ruleAppliedAt_factOccursAt r _ hraa
          rw [hP1]
          simp
        }
      | inr hP2 =>
        right
        apply Exists.intro sid
        apply Exists.intro psk
        apply ruleAppliedAt_factOccursAt r _ hraa
        rw [hP2]
        simp
    cases hrule with
    | inl hP1 =>
      obtain ⟨⟨sid, psk, hsetup⟩, hfr⟩ := hP1
      have hp1 := proveP1 (I := I) (R := R) (n := n) dt hvalid
      cases hp1 with
      | inl hg11 =>
        unfold g11 at hg11
        exact hg11 sid psk i hsetup hnfresh
      | inr hg12 =>
        unfold g12 at hg12
        exact hg12 i hfr hnfresh
    | inr hP2 =>
      obtain ⟨sid, psk, hSt⟩ := hP2
      have hp2 := proveP2 (I := I) (R := R) (n := n) dt hvalid
      unfold g21 at hp2
      exact hp2 sid psk i hSt hnfresh
  by_contra h
  unfold step1neg at hstep1neg
  unfold step1 at h
  push_neg at h
  -- h : ∀ i, Running_i ∧ ∀ j, ¬Fresh_j
  obtain ⟨hrun, hnfresh⟩ := h 0
  exact hstep1neg 0 hrun ⟨0, hnfresh 0⟩

def proveGoal
    : @goal MinimalProtocol := by
  intro tr I R n htraces hvalid
  obtain ⟨dt, hdt, heq⟩ := Traces_has_DetailedTrace htraces
  have hdetailedValid : @DetailedValid MinimalProtocol dt := by
    apply Valid_to_DetailedValid hdt heq hvalid
  subst heq
  obtain ⟨i, hi⟩ := proveStep1 dt hdetailedValid
  refine ⟨i, fun hatIdx => ?_⟩
  obtain ⟨j, hj⟩ := hi (atIdx_to_detailedAtIdx hdt rfl hatIdx)
  exact ⟨j, detailedAtIdx_to_atIdx hj⟩

-- Backward search with intrinsic soundness proof.
    The `.val` (tree) is the search result — computable.
    The `.property` (proof) is ghost code — erased at runtime.

    `fcs` is the forbidden clause list threaded through the search. The caller
    must ensure `cs.forbiddenClauses ⊆ fcs` for forbidden clause leaves.

    Note: This is a simplified version of `backwardSearch` without goal
    reordering or Fr linearity checks. It may need more fuel than `backwardSearch`
    for some inputs, but produces equivalent results for well-behaved searches. -/
def backwardSearchVerified (Proto : Protocol) (config : ProtocolBackwardConfig)
    (state : BackwardState) (fcs : List ForbiddenClause) (fuel : Nat)
    : { tree : Option BackwardProofTree //
        tree.isSome → SearchInvariant Proto state.goals fcs state.cs } :=
  match fuel with
  | 0 => ⟨none, fun h => absurd h (by decide)⟩
  | fuel + 1 =>
    if state.depth > 50 then
      ⟨none, fun h => absurd h (by decide)⟩
    else if !state.cs.termConstraintsOk then
      ⟨some (.closed .constraintConflict), fun _ => sorry⟩
    else match h_fc : state.cs.checkForbidden with
    | some fc =>
      ⟨some (.closed (.forbiddenClauseSatisfied fc)),
       fun _ => forbiddenClause_from_searchInvariant Proto fc fcs state.cs state.goals
                  h_fc sorry⟩
    | none =>
      match state.goals with
      | [] => ⟨none, fun h => absurd h (by decide)⟩
      | goal :: rest =>
        let normGoal := normalizeGoal goal state.cs.subst
        if state.resolvedGoals.any (fun g => normalizeGoal g state.cs.subst == normGoal) then
          ⟨some (.closed (.cycle normGoal)), fun _ => sorry⟩
        else
          let sources := enumerateSources config goal state.cs
          if sources.isEmpty then
            ⟨some (.closed (.noSource normGoal)), fun _ => sorry⟩
          else
            let results : List (String × Option BackwardProofTree) := sources.map fun src =>
              let csWithActions := src.cs.addActions src.emittedActions
              let newState : BackwardState := {
                goals := src.newGoals ++ rest
                cs := csWithActions
                resolvedGoals := normGoal :: state.resolvedGoals
                depth := state.depth + 1
              }
              (src.name, (backwardSearchVerified Proto config newState fcs fuel).val)
            if results.all (·.2.isSome) then
              let branches := results.filterMap fun (n, r) => r.map (n, ·)
              ⟨some (.caseSplit normGoal branches), fun _ => sorry⟩
            else
              ⟨none, fun h => absurd h (by decide)⟩

-- ============================================================================
-- Final Theorem Extraction
-- ============================================================================

/-- Extract a property proof from SearchInvariant at the root.

    At root (cs with empty subst and traceActions), SearchInvariant reduces to
    NoAttackInternal, which implies NoAttackExists (for actionSource goals),
    which (via encoding correctness) implies the property holds. -/
theorem prove_from_searchInvariant (Proto : Protocol) (prop : EncodableProperty)
    (cs : ConstraintSystem)
    (hSubst : cs.subst = []) (hTrace : cs.traceActions = [])
    (hAllAction : ∀ g ∈ prop.encode.goals, ∃ a, g = .actionSource a)
    (hInv : SearchInvariant Proto prop.encode.goals prop.encode.forbiddenClauses cs)
    : ∀ dt, DetailedTraces (Proto := Proto) dt → DetailedValid dt → prop.holds Proto dt := by
  -- Convert SearchInvariant to NoAttackInternal
  have hNAI : NoAttackInternal Proto prop.encode.goals prop.encode.forbiddenClauses := by
    intro ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩
    apply hInv
    refine ⟨dt, σ, htraces, hvalid, ?_, hgoals, hforbidden, ?_⟩
    · intro m t hmem; simp [hSubst] at hmem
    · intro a hmem; simp [hTrace] at hmem
  -- NoAttackInternal → NoAttackExists (all initial goals are actionSource)
  have hNAE := NoAttackInternal_implies_NoAttackExists Proto _ _ hAllAction hNAI
  -- NoAttackExists + encoding correctness → property holds
  intro dt htraces hvalid
  by_contra hnP
  have hattack := (EncodableProperty.encode_correct Proto prop dt htraces hvalid).mpr hnP
  obtain ⟨σ, hgoals, hforbidden⟩ := hattack
  exact hNAE ⟨dt, σ, htraces, hvalid, hgoals, hforbidden⟩

def myReplay : ProofReplay :=
  .step 0 <| -- Setup_I(I, ?t0, R, ?t1) at i → initA
  .step 0 <| -- Fr(?t0) at ?i0 → fr
  .step 0 <| -- Psk(I, R, ?t1) at ?i0 → registerPsk
  .step 0 <| -- Fr(?t1) at ?i2 → fr
  .step 0 <| -- Fr(n) at i → fr
  .contradiction

-- Universal validity: works for all I, R, n, i
theorem replay_valid (I R n : Term) (i : Nat) :
    validateReplay (state2 I R n i) minimalPSKFseLookup myReplay = true := by
  rfl
