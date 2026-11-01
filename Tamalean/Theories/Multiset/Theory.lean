module

public import Tamalean.Core.Theory.TheorySound
public import Tamalean.Core.Normalized.ModuloTheorySound

@[expose] public section

open Tamalean.Core

/-!
# The multiset theory

One associative-commutative symbol `mun`: the engine's AC carrier `GTheory.ofACSpec`
at the one-AC-symbol spec `AC.acSpec₁ mun`.
-/

namespace Tamalean.Theories.Multiset

/-- **The multiset theory**: one associative-commutative symbol `mun`. -/
def theory (Sig : GProtocolSignature) (mun : Sig.FunSym) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ mun)


/-- The multiset theory, as a `ModuloTheory`. -/
@[instance_reducible] def moduloTheory (registry : GRuleRegistry Sig) {mun : Sig.FunSym}
    (hth : registry.theory = theory Sig mun) : ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (AC.acSpec₁ mun).equations _ hth
    (fun s t => (GTheory.ofACSpec_termEq_iff (AC.acSpec₁ mun) s t).symm)
    (fun _ => rfl) (fun _ => rfl)

end Tamalean.Theories.Multiset
