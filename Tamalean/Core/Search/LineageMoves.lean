module

public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Core.Proof.Uniqueness.LineageTargetsSound

/-!
# The collision moves through a lineage: the same moves

`chainUniqueMoves` and `consumerCollideMoves` (`RefutationSearch.lean`) find their chains with
the rules read once per action and per fact (`findChainCollisionFast`, `factChainToFrFast`).  They
are the moves the plain searches give (`findChainCollision`, `factChainToFr`): the same list, in
the same order, at every context.
-/

public section

open Tamalean.Spec Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **`chainUniqueMoves` is the generator with the plain lineage search.** -/
theorem chainUniqueMoves_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply) :
    chainUniqueMoves registry ctx next =
      let obs := observedList (readCtx ctx)
      let collidable := (obs.filterMap fun (A, s) =>
        if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
      collidable.filterMap fun A =>
        let off := max (metaCeil A.metas) next.term
        (findChainCollision registry A A off 8).map fun (mval, idxs) =>
          .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off := by
  simp only [chainUniqueMoves, findChainCollisionFast_eq]

/-- **`consumerCollideMoves` is the generator with the plain lineage search.** -/
theorem consumerCollideMoves_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig)
    (next : Supply) (substituted : Bool) :
    consumerCollideMoves registry ctx next substituted =
      if registry.theory.constructorStructural then [] else
      let prems := ctx.flatMap fun c => match c with
        | .node s n => n.consumed.filterMap fun F => if F.isLinear then some (F, s) else none
        | _ => []
      let off := next.term
      let args : GFactPattern Sig → List Sig.GTermPattern := fun F => match F with
        | .ProtoFact _ as => as
        | .In t | .Out t | .Fr t | .KD t | .KU t | .K t => [t]
      let sharesMeta := fun (F G : GFactPattern Sig) =>
        (List.zip (args F) (args G)).any fun (p, q) => match p, q with
          | .metaVar a, .metaVar b => a == b
          | _, _ => false
      let found := prems.filterMap fun (F, s) =>
        if prems.any (fun (G, t) => t ≠ s && G.sameHead F && sharesMeta F G) then
          let F := if substituted then generalizeApplications registry off F else F
          (factChainToFr registry F off 8).map fun (mval, tail) =>
            let top := generalizeExcept ⟨mval⟩ off F
            ((mval, top), Reduction.consumerCollide (.metaVar ⟨mval⟩)
              (top :: buildChainF registry off top tail) off)
        else none
      (dedupFirst found).map (·.2) := by
  simp only [consumerCollideMoves, factChainToFrFast_eq]
  rfl

end Tamalean.Core.Refutation.Search
