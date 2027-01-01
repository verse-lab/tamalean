module

public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Theory symbols whose application keeps its arguments

A theory can declare symbols at which normalization is argument-wise at the declared arity
(`RTheory.keepsArgs`): the normal form of `f(t₁, …, tₙ)` is `f` applied to the normal forms of the
`tᵢ`.  The homomorphic tally declares its shape-safe symbols, which no rule has at the root:
`henc`, `pk`, `hunit` and `pzero`.  The model's
carrier keeps the declaration (`GTheory.keepsArgs`), and the checker and the search split an
equation of two such applications into the equations of their arguments, as at a free
constructor.

What is checked here:

* the carrier's declaration, by the kernel: those four, not `hdec`, `hadd` or `padd`, and none of
  them argument-wise at every arity (`GTheory.argwise`, which says that a symbol is not the
  theory's);
* the checker's gate for decomposing an equation (`sharpTermGate`), by the kernel: it admits a
  ciphertext, not one at the wrong arity, nor a decryption;
* the equation with which a chain ends (`unifyParts`), by the kernel: two ciphertexts come to the
  equations of their plaintexts and of their keys;
* the search: a vote cast as `henc(v₂, pk(k₂))` is `v₂`.  The search unifies the ballot with the
  one the rule logs, `henc(~v, pkT)`, argument by argument, and splits `pk(k₁) = pk(k₂)`.  Without
  the declaration it stops at that equation.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.KeptArgs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Checker
open Tamalean.Examples.HEncMonoid Tamalean.Examples.HEncMonoid.HEncTally

abbrev P := protocolSig.GTermPattern

private def mv (n : Nat) : P := .metaVar ⟨n⟩

/-- The carrier keeps the theory's declaration: `henc`, `pk`, `hunit` and `pzero`, not `hdec`,
`hadd` or `padd`. -/
example : registry.theory.keepsArgs Fun.henc = true ∧ registry.theory.keepsArgs Fun.pk = true ∧
    registry.theory.keepsArgs Fun.hunit = true ∧ registry.theory.keepsArgs Fun.pzero = true ∧
    registry.theory.keepsArgs Fun.hdec = false ∧ registry.theory.keepsArgs Fun.hadd = false ∧
    registry.theory.keepsArgs Fun.padd = false ∧ registry.theory.argwise Fun.henc = false ∧
    registry.theory.argwise Fun.pk = false := by
  decide +kernel

/-- **The checker decomposes an equation of two ciphertexts**, at the declared arity only, and
not one of two decryptions. -/
example : sharpTermGate registry (.func Fun.henc [mv 0, mv 1]) = true ∧
    sharpTermGate registry (.func Fun.henc [mv 0]) = false ∧
    sharpTermGate registry (.func Fun.hdec [mv 0, mv 1]) = false := by
  decide +kernel

/-- **A chain that ends at a ciphertext**: the equation of two ciphertexts is the equations of
their parts. -/
example : unifyParts registry.theory (.func Fun.henc [.func Fun.pk [mv 0], mv 1])
    (.func Fun.henc [mv 2, .func Fun.pk [mv 3]]) =
      some [(.func Fun.pk [mv 0], mv 2), (mv 1, .func Fun.pk [mv 3])] := by
  decide +kernel

/- The tally's normalizer is its example's code, which no library precompiles, so the search runs
it interpreted, which the check of the test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false in
/-- **A vote cast as `henc(v₂, pk(k₂))` is `v₂`**: the search splits the ballot's equation. -/
theorem cast_plaintext :
    model.Holds
      (tamarinFormula All k1 k2 v1 v2 #i.
        Cast(pk(k1), v1, henc(v2, pk(k2))) @ #i ==> v1 = v2) := by
  certify_all_traces

end Tamalean.Test.Theories.KeptArgs
