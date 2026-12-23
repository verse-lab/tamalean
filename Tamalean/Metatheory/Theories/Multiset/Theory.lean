module

public import Tamalean.Metatheory.Theory.TheorySound
import Tamalean.Metatheory.Normalized.ModuloTheorySound
import Tamalean.Metatheory.Theory.ACNormalizeSpec
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The multiset theory

One associative-commutative symbol, the union `mun` of the theory's symbols (`Symbols`, in
`Tamalean/Engine/Theory/ACNormalize.lean`): the engine's AC carrier `GTheory.ofACSpec` at the
one-AC-symbol spec `AC.acSpec₁ mun`.  The theory names its union, as the Diffie–Hellman theory
names its symbols, and its equations list it among their union symbols (`moduloTheory`), from
which the textbook attacker takes the rule that takes a union apart
(`Theories.Multiset.takeApart`).
-/

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Engine.Theories.Multiset

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The multiset theory** over the union `S.mun`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofACSpec (AC.acSpec₁ S.mun)

/-- **The multiset theory, as a `ModuloTheory`**: the equations of the union, whose one union
symbol is `S.mun`. -/
@[expose, instance_reducible] def moduloTheory (registry : GRuleRegistry Sig)
    (S : Symbols Sig.toGTermSignature) : ModuloTheory registry where
  equations := (AC.acSpec₁ S.mun).equations
  unions := [S]

/-- The multiset normalizer decides the equations of the union. -/
theorem lawfulCarrier (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] {S : Symbols Sig.toGTermSignature}
    (heq : ModuloTheory.equations registry = (AC.acSpec₁ S.mun).equations)
    (hth : registry.theory = theory Sig S) : LawfulCarrier registry :=
  .ofCarrier registry _ hth (by rw [heq]; exact AC.acNorm_isNormalizingFor _) (fun _ => rfl)
    (fun _ => rfl)

end Tamalean.Metatheory.Theories.Multiset
