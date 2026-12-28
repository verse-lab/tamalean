module

public import Tamalean.Metatheory.Theory.RTheorySound
public import Mathlib.Data.Finset.Basic

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The multiset theory

One associative-commutative symbol, the union `mun` of the theory's symbols (`Symbols`, in
`Tamalean/Engine/Theory/ACNormalize.lean`): the carrier of the rewrite theory with no rules at the
one-AC-symbol spec `AC.acSpec₁ mun`.  The theory names its union, as the Diffie–Hellman theory
names its symbols; a model whose equations list it among their union symbols gets from the
textbook attacker the rule that takes a union apart (`Theories.Multiset.takeApart`).
-/

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Engine.Theories.Multiset

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The multiset theory** over the union `S.mun`. -/
@[expose] def theory (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) : GTheory Sig :=
  GTheory.ofRTheory (RTheory.ofAC (AC.acSpec₁ S.mun))

end Tamalean.Metatheory.Theories.Multiset
