import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Engine.Normalized.FormulaInst

/-!
# Renaming a leaf of a checked partial plan at a use

A plan checked on a goal (`checkLeafPlan`) leaves its open leaves over the goal's metavariables
and slots, below the goal's ceilings, and the local ones the reductions took above them.  At a
use of the goal in another context, a leaf is renamed: each metavariable of the goal becomes the
use's pattern for it, each slot of the goal the use's slot for it, and each local metavariable
and slot moves above the using context's ceilings (`useSubst`, `useSlots`, `Constraint.rename`).
A renamed constraint means what the constraint means under the composed valuations where no
binder of a formula captures a substituted variable, and the substitute of each metavariable of a
normal-form condition has a normal-form instance (`Constraint.renameSafe`): by its shape, or
because the metavariable is one whose substitute the using context says is a normal form (a
metavariable under the goal's own normal-form condition, `SourceEntry.normalMetas`).

The cases of a source table's entry are renamed so at a use (`SourceEntry.caseAt`,
`Sources/SourceCases.lean`), by the renaming lemma (`leaf_rename_holds`, `checkLeafPlan_rename`).
The proofs are in `RenameSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **A constraint with its metavariables substituted by `σ` and its slots renamed by `ρ`.**  A
node gets the instance of its rule at every parameter (`Node.ofSubst`), so a parameter beyond its
instance is substituted too. -/
def Constraint.rename (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    Constraint Sig → Constraint Sig
  | .formula φ => .formula (φ.subst σ ρ)
  | .frPremise n s => .frPremise (n.subst σ) (ρ s)
  | .factInState F s => .factInState (F.subst σ) (ρ s)
  | .premiseAt F s => .premiseAt (F.subst σ) (ρ s)
  | .termCondition c => .termCondition (c.subst σ)
  | .ruleAt r s => .ruleAt r (ρ s)
  | .conclusionAt F s => .conclusionAt (F.subst σ) (ρ s)
  | .node s n => .node (ρ s) (Node.ofSubst n.rule fun m => (n.σ m).subst σ)
  | .edge s k t l => .edge (ρ s) k (ρ t) l
  | .chain s k t l => .chain (ρ s) k (ρ t) l
  | .irreducible p => .irreducible (p.subst σ)
  | .irreducibleAC p => .irreducibleAC (p.subst σ)

/-- **The renaming means what it says** for the constraint: no binder of a formula captures a
variable of what is substituted under it (`NNFFormula.captureFree`), and the substitute of every
metavariable of a normal-form condition (`irreducible`, or `irreducibleAC` up to the arrangement
of AC factors) has a normal-form instance under normal forms.  It has one
when its shape says so (`evalNormal`: a metavariable has), or when the metavariable is one of
`known`, whose substitutes the caller knows to have one: at a use of a source table's entry, the
metavariables under the goal's own normal-form conditions, which the using context has, so that
each substitute is a subterm of a normal form (`GTheory.subtermNormal`). -/
def Constraint.renameSafe (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) (known : List TermMetaId) : Constraint Sig → Bool
  | .formula φ => φ.captureFree σ ρ
  | .irreducible p | .irreducibleAC p =>
      p.metas.all fun m => known.contains m || evalNormal T (σ m)
  | _ => true

/-- **The metavariables of a leaf at a use**: one of the goal's (below `a`, its ceiling) is the
use's pattern `θ` for it; a local one moves from `a` up to `cU`, the using context's ceiling. -/
def useSubst (θ : TermMetaId → Sig.GTermPattern) (a cU : Nat) : TermMetaId → Sig.GTermPattern :=
  fun m => if m.val < a then θ m else .metaVar ⟨m.val - a + cU⟩

/-- **The slots of a leaf at a use**: one of the goal's (below `b`, its ceiling) is the use's slot
`ς` for it; a local one moves from `b` up to `sU`, the using context's ceiling. -/
def useSlots (ς : TimeMetaId → TimeMetaId) (b sU : Nat) : TimeMetaId → TimeMetaId :=
  fun x => if x.val < b then ς x else ⟨x.val - b + sU⟩

end Tamalean.Core.Refutation.Checker
