module

public import Tamalean.Engine.Normalized.ModuloTheory
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# The prover's normalizer decides the registry's equations

The class `LawfulCarrier registry`: the normalizer of the registry (`RegistryCarrier`,
`Carrier.lean`) decides exactly the equations its statements are about (`ModuloTheory`,
`ModuloTheory.lean`), and fixes fresh names and public constants.  The bridge from a statement
over the equations to the checker's statement over normal forms needs it
(`ModuloTheory.holds_iff`, `ModuloTheorySound.lean`).  `LawfulCarrier.ofCarrier` transports a
normalizer's certificate along `registry.theory = T`, which is how a generated model registers it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The registry's normalizer decides exactly its equations**, and fixes fresh names and public
constants. -/
class LawfulCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] : Prop where
  /-- The registry's normalizer decides exactly the equations. -/
  normalizing : IsNormalizingFor (ModuloTheory.equations registry) registry.theory.normTerm
  /-- Normalization fixes fresh names… -/
  fresh_fixed : ∀ n, registry.theory.normTerm (.fresh n) = .fresh n := by intro _; rfl
  /-- …and public constants.  (Both hold by `rfl` for every `norm`-based carrier.) -/
  const_fixed : ∀ c, registry.theory.normTerm (.const c) = .const c := by intro _; rfl

/-- Transport a normalizer's certificate along `registry.theory = T`: how a theory library or a
generated model proves `LawfulCarrier` for its registry. -/
theorem LawfulCarrier.ofCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] (T : GTheory Sig) (hth : registry.theory = T)
    (hT : IsNormalizingFor (ModuloTheory.equations registry) T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) :
    LawfulCarrier registry where
  normalizing := by rw [hth]; exact hT
  fresh_fixed := by rw [hth]; exact hfresh
  const_fixed := by rw [hth]; exact hconst

end Tamalean.Engine
