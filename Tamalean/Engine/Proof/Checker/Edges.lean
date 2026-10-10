import Tamalean.Engine.Proof.Checker.NodeEq
import Tamalean.Engine.Normalized.Linearity

/-!
# Edge uniqueness: `edgeUnique`

An edge `edge s k t l` says that conclusion `k` of the step at `#s` supplies premise `l` of the
step at `#t`, as the trace's provider assignment `π` says (`Providers`, `Constraint.holds`).  The
assignment is a function, and it is injective on linear premises, so two edges are one where
Tamarin's dependency graphs say so (`enforceEdgeUniqueness`, `Theory/Constraint/Solver/
Simplify.hs`):

* **two edges into one premise** come from one conclusion of one step (DG2₁, for every premise,
  linear or persistent): `#t` and `#t'` are one time point and `l = l'`, so `#s = #s'` and
  `k = k'`;
* **two edges out of one linear conclusion** go to one premise of one step (DG3): `#s` and `#s'`
  are one time point, `k = k'`, and the context records a node at `#s` or at `#s'` whose
  conclusion `k` is a linear fact, so `#t = #t'` and `l = l'`.

The reduction `edgeUnique e₁ e₂` (`checkEdgeUniqueReduction`) takes two edges of the context, by
their positions.  Where the indices that must be equal differ there is no case, and the branch is
closed; otherwise one case adds the equality of the two other time points, which `nodeEq` then
reads.  It is sound on every trace (`edgeUnique_sound`, in `EdgesSound.lean`).
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- An edge, by its positions: the source slot and conclusion index, the target slot and premise
index. -/
abbrev EdgePos := TimeMetaId × Nat × TimeMetaId × Nat

/-- The constraint of an edge given by its positions. -/
def EdgePos.constraint (e : EdgePos) : Constraint Sig := .edge e.1 e.2.1 e.2.2.1 e.2.2.2

/-- The two slots are one, or two of one class of the context's slot equations. -/
def sameSlot (ctx : Ctx Sig) (s t : TimeMetaId) : Bool :=
  decide (s = t) || (let cls := slotClasses ctx; classRep cls s.val == classRep cls t.val)

/-- The context records a node at `s` whose conclusion `k` is a linear fact. -/
def linearConclusionAt (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) : Bool :=
  (nodesAt ctx s).any fun n => match n.conclusion? k with
    | some C => C.isLinear
    | none => false

/-- **The `edgeUnique e₁ e₂` reduction**, on two edges of the context:
* into one premise (`#t`, `#t'` one time point, `l = l'`): no case if `k ≠ k'`, else one case
  with `#s = #s'`;
* out of one linear conclusion (`#s`, `#s'` one time point, `k = k'`, a node at `#s` or `#s'`
  with a linear conclusion `k`): no case if `l ≠ l'`, else one case with `#t = #t'`. -/
def checkEdgeUniqueReduction (next : Supply) (ctx : Ctx Sig) (e₁ e₂ : EdgePos) :
    Option (List (Supply × Ctx Sig)) :=
  let (s, k, t, l) := e₁
  let (s', k', t', l') := e₂
  if ctx.contains (.edge s k t l) && ctx.contains (.edge s' k' t' l') then
    if l == l' && sameSlot ctx t t' then
      if k == k' then some [next.case [Constraint.eqIdx s s'] ctx] else some []
    else if k == k' && sameSlot ctx s s'
        && (linearConclusionAt ctx s k || linearConclusionAt ctx s' k) then
      if l == l' then some [next.case [Constraint.eqIdx t t'] ctx] else some []
    else none
  else none

end Tamalean.Core.Refutation.Checker
