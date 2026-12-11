module

public import Tamalean.Core.Theory.TheorySound
import Tamalean.Core.Normalized.ModuloTheorySound
import Tamalean.Core.Theory.ACNormalizeSpec
public import Tamalean.Engine.Normalized.CarrierFaithful
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Core

/-!
# The multiset theory

One associative-commutative symbol, the union `mun` of the theory's symbols (`Symbols`, in
`Tamalean/Engine/Theory/ACNormalize.lean`): the engine's AC carrier `GTheory.ofACSpec` at the
one-AC-symbol spec `AC.acSpec₁ mun`.  The theory names its union, as the Diffie–Hellman theory
names its symbols, and its equations list it among their union symbols (`moduloTheory`), from
which the textbook attacker takes the rule that takes a union apart
(`TextbookAttacker.takeApart`).
-/

namespace Tamalean.Theories.Multiset

variable {Sig : GProtocolSignature}

/-- **The multiset theory** over the union `S.mun`. -/
@[expose] def theory (Sig : GProtocolSignature) (S : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ S.mun)

/-- **The multiset theory, as a `ModuloTheory`**: the equations of the union, whose one union
symbol is `S.mun`. -/
@[expose, instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    {S : Symbols Sig.toGTermSignature} (hth : registry.theory = theory Sig S) :
    ModuloTheory registry :=
  ModuloTheory.ofCarrier registry (AC.acSpec₁ S.mun).equations _ hth
    (AC.acNorm_isNormalizingFor _) (fun _ => rfl) (fun _ => rfl) [S]

end Tamalean.Theories.Multiset
