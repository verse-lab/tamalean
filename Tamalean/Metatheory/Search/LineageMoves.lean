module

public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Metatheory.Proof.Uniqueness.LineageTargetsSound

/-!
# The collision moves through a lineage: the same moves

`chainUniqueMoves` and `consumerCollideMoves` (`RefutationSearch.lean`) find their chains with
the rules read once per action and per fact (`findChainCollisionFast`, `lineageChainsFrom`).  They
are the moves the plain searches give (`findChainCollision`, `lineageChainsFromPlain`, each link
tested as the checker tests it): the same list, in the same order, at every context.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The chain of `F` a collision takes, each link tested as the checker tests it.** -/
def lineageFirstPlain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) (off : Nat) : Option (Nat × List (Nat × Nat)) :=
  let back := F.metas.eraseDups
  let K := canonOf F back
  selectChain ((firstPerNonce (lineageChainsFromPlain registry K.metas.eraseDups.length K)).map
      (LineageChain.renameBack back)) off

/-- **The chain a collision takes is the one of the plain lineage search**, at each fact and
supply. -/
theorem lineageFirst_eq_plain_at (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) (off : Nat) :
    lineageFirst registry F off = lineageFirstPlain registry F off := by
  simp only [lineageFirst, lineageFirstPlain, lineageChains, lineageKeyChains,
    lineageChainsFrom_eq_plain]

/-- **The chain a collision takes is the one of the plain lineage search.** -/
theorem lineageFirst_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    lineageFirst registry = lineageFirstPlain registry :=
  funext fun F => funext fun off => lineageFirst_eq_plain_at registry F off

/-- **`chainUniqueMoves` is the generator with the plain lineage search.** -/
theorem chainUniqueMoves_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply) (tamarin : Bool) :
    chainUniqueMoves registry (lineageFirst registry) ctx next tamarin =
      if tamarin then [] else
      let obs := observedList (readCtx ctx)
      let collidable := (obs.filterMap fun (A, s) =>
        if obs.any fun (A', t) => A' == A && t ≠ s then some A else none).eraseDups
      collidable.filterMap fun A =>
        let off := max (metaCeil A.metas) next.term
        (findChainCollision registry A A off fun Lk => lineageFirstPlain registry Lk off).map
          fun (mval, idxs) =>
            .chainUnique A (.metaVar ⟨mval⟩) (buildChain registry A off idxs) off := by
  simp only [chainUniqueMoves, findChainCollisionFast_eq, lineageFirst_eq_plain_at]

/-- **`consumerCollideMoves` is the generator with the plain lineage search.** -/
theorem consumerCollideMoves_eq_plain (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (next : Supply) (substituted tamarin : Bool) :
    consumerCollideMoves registry (lineageFirst registry) ctx next substituted tamarin =
      consumerCollideMoves registry (lineageFirstPlain registry) ctx next substituted tamarin := by
  rw [lineageFirst_eq_plain]

end Tamalean.Metatheory.Refutation.Search
