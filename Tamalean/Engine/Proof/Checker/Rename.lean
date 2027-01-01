module

public import Tamalean.Engine.Proof.Constraints.Irreducible
public import Tamalean.Engine.Normalized.FormulaInst

/-!
# Renaming a leaf of a checked partial plan at a use

A plan checked on a goal (`checkLeafPlan`) leaves its open leaves over the goal's metavariables
and slots, below the goal's ceilings, and the local ones the reductions took above them.  At a
use of the goal in another context, a leaf is renamed: each metavariable of the goal (`goalMetas`,
those the goal has free outside its normal-form conditions) becomes the use's pattern for it, each
slot of the goal the use's slot for it, and every other metavariable and each local slot moves
above the using context's supply (`useSubst`, `useSlots`, `Constraint.rename`).  A metavariable of
the leaf below the goal's ceiling that the goal does not have, one a reduction named without
reading it from the goal, moves too, and so does one the goal has only under a normal-form
condition, which the check may find after the context's definitions, by its value and not by a
name of the context (`Constraint.foundAfterDefs`).  So a case names below the supply only what the
using context has free
(`GraphSource.caseAt_freeMetas_of_goalAt`), as Tamarin renames a source's case apart from the
constraint system before it unifies the goal (`refineWithSource`,
`Theory/Constraint/Solver/Sources.hs`).
A renamed constraint means what the constraint means under the composed valuations where no
binder of a formula captures a substituted variable, and the substitute of each metavariable of a
normal-form condition has a normal-form instance (`Constraint.renameSafe`): by its shape, or
because the metavariable is one whose substitute the using context says is a normal form (a
metavariable under a normal-form condition of the goal that the using context has as written,
`knownMetasAt`).

The cases of a source table's entry are renamed so at a use (`SourceEntry.caseAt`,
`Sources/SourceCases.lean`), by the renaming lemma (`leaf_rename_holds`, `checkLeafPlan_rename`).
The proofs are in `RenameSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A constraint with its metavariables substituted by `σ` and its slots renamed by `ρ`.**  A
node gets the instance of its rule at every parameter (`Node.ofSubst`), so a parameter beyond its
instance is substituted too. -/
def Constraint.rename (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    Constraint Sig → Constraint Sig
  | .formula φ => .formula (φ.subst σ ρ)
  | .termCondition c => .termCondition (c.subst σ)
  | .node s n => .node (ρ s) (Node.ofSubst n.rule fun m => (n.σ m).subst σ)
  | .edge s k t l => .edge (ρ s) k (ρ t) l
  | .chain s k t l => .chain (ρ s) k (ρ t) l
  | .irreducible p => .irreducible (p.subst σ)
  | .irreducibleAC p => .irreducibleAC (p.subst σ)
  | .last s => .last (ρ s)
  | .solved φ => .solved (φ.subst σ ρ)

/-- **The renaming means what it says** for the constraint: no binder of a formula captures a
variable of what is substituted under it (`NNFFormula.captureFree`), and the substitute of every
metavariable of a normal-form condition (`irreducible`, or `irreducibleAC` up to the arrangement
of AC factors) has a normal-form instance under normal forms.  It has one
when its shape says so (`evalNormal`: a metavariable has), or when the metavariable is one of
`known`, whose substitutes the caller knows to have one: at a use of a source table's entry, the
metavariables under the goal's own normal-form conditions that the using context has as written
(`knownMetasAt`), so that each substitute is a subterm of a normal form
(`GTheory.subtermNormal`). -/
def Constraint.renameSafe (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (known : List TermMetaId) : Constraint Sig → Bool
  | .formula φ | .solved φ => φ.captureFree σ ρ
  | .irreducible p | .irreducibleAC p =>
      p.metas.all fun m => known.contains m || evalNormal T (σ m)
  | _ => true

/-- **The renaming of the constraint can fail to mean what it says** (`Constraint.renameSafe`): a
formula that is no atom, the record of an opened existential, and a normal-form condition.  For
every other constraint the test holds whatever the renaming
(`Constraint.renameSafe_of_asksSafe_eq_false`), so a check of a source's case reads these only
(`GraphSource.asked`). -/
def Constraint.asksSafe : Constraint Sig → Bool
  | .formula (.atom _ _) => false
  | .formula _ | .solved _ | .irreducible _ | .irreducibleAC _ => true
  | _ => false

/-- **A renaming is safe for a constraint that does not ask** (`Constraint.asksSafe`): an atom has
no binder, and a constraint that is no formula, no record and no normal-form condition is safe to
rename by definition. -/
theorem Constraint.renameSafe_of_asksSafe_eq_false {T : GTheory Sig}
    {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId} {known : List TermMetaId}
    {c : Constraint Sig} (h : c.asksSafe = false) : c.renameSafe T σ ρ known = true := by
  cases c with
  | formula φ => cases φ <;> first | rfl | cases h
  | solved φ | irreducible p | irreducibleAC p => cases h
  | _ => rfl

/-- **The metavariables a constraint has free**: those of a formula that no binder of it binds
(`NNFFormula.freeTermMetas`), and every metavariable of any other constraint
(`Constraint.termMetas`). -/
def Constraint.freeMetas : Constraint Sig → List TermMetaId
  | .formula φ | .solved φ => φ.freeTermMetas
  | c => c.termMetas

/-- **The metavariables of a goal's constraint that a use renames to its patterns**: those the
constraint has free, and for a node those of the pattern at every position below its rule's
parameter ceiling, which `Node.ofSubst` rebuilds, a parameter or not, as the goal's check renames
them (`Constraint.rename`).  A normal-form condition `irreducible` has none: the check may find it
after the context's definitions (`Constraint.foundAfterDefs`), by the value of the use's pattern
and not by a name of the context. -/
def Constraint.renamedMetas : Constraint Sig → List TermMetaId
  | .node _ n => (List.range (Node.paramCeil n.rule)).flatMap fun k => (n.σ ⟨k⟩).metas
  | .irreducible _ => []
  | c => c.freeMetas

/-- **The metavariables of a goal that a use renames to its patterns**: those of the goal's
constraints (`Constraint.renamedMetas`) below the goal's ceiling, where a plan checked on the goal
keeps their values (`checkLeafPlan`).  They are the metavariables the goal has free outside its
normal-form conditions, and a metavariable at a position of a goal node's instance that is no
parameter of its rule. -/
def goalMetas (goal : Ctx Sig) : List TermMetaId :=
  (goal.flatMap Constraint.renamedMetas).filter fun m => m.val < ctxTermCeil goal

/-- **The metavariables of a leaf at a use**: one of the goal's (one of `goal`, `goalMetas`) is
the use's pattern `θ` for it; any other moves up by `cU`, the using context's supply, above every
name of the using context and of the use's patterns.  Those are the leaf's local metavariables,
from the goal's ceiling up, and those below it that the goal does not have. -/
def useSubst (θ : TermMetaId → Sig.GTermPattern) (goal : List TermMetaId) (cU : Nat) :
    TermMetaId → Sig.GTermPattern :=
  fun m => if m ∈ goal then θ m else .metaVar ⟨m.val + cU⟩

/-- **The slots of a leaf at a use**: one of the goal's (below `b`, its ceiling) is the use's slot
`ς` for it; a local one moves from `b` up to `sU`, the using context's ceiling. -/
def useSlots (ς : TimeMetaId → TimeMetaId) (b sU : Nat) : TimeMetaId → TimeMetaId :=
  fun x => if x.val < b then ς x else ⟨x.val - b + sU⟩

end Tamalean.Engine.Refutation.Checker
