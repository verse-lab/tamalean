import Mathlib.Tactic.Lemma
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import TamaleanCore.Theory.Theory
import TamaleanCore.Normalized.ModuloTheory

open TamaleanCore

/-!
# The multiset theory

One associative-commutative symbol `mun`: the engine's AC carrier `GTheory.ofACSpec`
at the one-AC-symbol spec `AC.acSpec₁ mun`.
-/

namespace TamaleanTheories.Multiset

/-- **The multiset theory**: one associative-commutative symbol `mun`. -/
def theory (Sig : GProtocolSignature) (mun : Sig.FunSym) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ mun)


/-- The multiset theory, as a `ModuloTheory`. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig) {mun : Sig.FunSym}
    (hth : registry.theory = theory Sig mun) : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (AC.acSpec₁ mun).equations _ hth
    (fun s t => (GTheory.ofACSpec_termEq_iff (AC.acSpec₁ mun) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end TamaleanTheories.Multiset
