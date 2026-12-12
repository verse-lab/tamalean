module

public import Tamalean.Engine.Syntax.Rule
import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.ModuloE.Equations
public import Tamalean.Engine.Normalized.Registry
public import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Theory.ACNormalize

/-!
# The equations a registry's statements are about

The class `ModuloTheory registry`: the equations a registry's statements are about, with the
certificate that the registry's normalizer decides exactly them and the union symbols among their
symbols, and `ModuloTheory.ofCarrier`, which transports a carrier's certificate along
`registry.theory = T`.  The proofs about these definitions
are in `ModuloTheorySound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-- The equational theory a registry's statements are about, with the proof that the
registry's normalizer decides exactly it. -/
class ModuloTheory (registry : GRuleRegistry Sig) where
  /-- The equations — for a frontend model, the builtin's together with the model's own. -/
  equations : Equations Sig.toGTermSignature
  /-- The registry's normalizer decides exactly those equations. -/
  faithful : IsNormalizingFor equations registry.theory.normTerm
  /-- Normalization fixes fresh names… -/
  fresh_fixed : ∀ n, registry.theory.normTerm (.fresh n) = .fresh n := by intro _; rfl
  /-- …and public constants.  (Both hold by `rfl` for every `norm`-based carrier.) -/
  const_fixed : ∀ c, registry.theory.normTerm (.const c) = .const c := by intro _; rfl
  /-- **The union symbols of the equations**: the symbol of the multiset theory
  (`Tamalean.Theories.Multiset.Symbols`), for a model over multiset union, and none otherwise.  The
  textbook attacker takes their applications apart (`TextbookAttacker.takeApart`). -/
  unions : List (Tamalean.Theories.Multiset.Symbols Sig.toGTermSignature) := []

/-- Transport a carrier's faithfulness along `registry.theory = T`: how a theory library
turns its own `IsNormalizingFor` into the instance a generated model registers, with the union
symbols of its equations (`unions`, none by default). -/
@[instance_reducible] def ModuloTheory.ofCarrier (registry : GRuleRegistry Sig)
    (E : Equations Sig.toGTermSignature) (T : GTheory Sig) (hth : registry.theory = T)
    (hT : IsNormalizingFor E T.normTerm)
    (hfresh : ∀ n, T.normTerm (.fresh n) = .fresh n)
    (hconst : ∀ c, T.normTerm (.const c) = .const c)
    (unions : List (Tamalean.Theories.Multiset.Symbols Sig.toGTermSignature) := []) :
    ModuloTheory registry where
  equations := E
  faithful := by rw [hth]; exact hT
  fresh_fixed := by rw [hth]; exact hfresh
  const_fixed := by rw [hth]; exact hconst
  unions := unions

end Tamalean.Core
