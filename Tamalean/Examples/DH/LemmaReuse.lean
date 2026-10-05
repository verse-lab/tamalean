import Tamalean.Examples.DH.PossibilityLaw
import Tamalean.Examples.DH.Properties
import Tamalean.Examples.DH.Modulo
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Reusing a lemma modulo the DH theory

Tamarin instantiates a reuse lemma whenever its guard matches the constraint system's actions
modulo AC, on terms it keeps in normal form for the rest of the theory, where `('g'^x)^y` is
only ever `'g'^(x*y)`.  The search does the same (`Refutation.Search.matchActModE`), and the
checker accepts the instance because it compares the instantiated guard with the observation
modulo the theory (`Refutation.Checker.atomEquiv`).

## One role's key lemma, reused for the other role

The two sides of a session compute one key in two ways: Alice's `Y^~x` with `Y = 'g'^~y`, and
Bob's `X^~y` with `X = 'g'^~x`.  Both statements below are well-formed for Tamarin: their terms
are variables, pairs and public constants.  The two forms of the key meet only while solving.

* `alice_key_secrecy`: the key of Alice's `Running('R', 'I', <A, B, k>)` is known only after a
  corruption of `A` or `B`.  `certify` proves it over the model's default sources.
* `bob_key_secrecy`: the same for the key of Bob's `Commit('R', 'I', <A, B, k>)`, by
  `certify using noPossibility with [aliceKeySecrecy]`.  `noPossibility` is the model's sources
  without the DH-key possibility analysis, the source that closes `forward_secrecy` directly;
  without the lemma `certify` then fails, on an attacker fact it has no source for.  Solving
  Bob's `Commit` reaches Alice's session through the signature on her message, whose
  `Running('R', 'I', <A, B, ('g'^~y)^~x>)` completes the lemma's guard together with the
  goal's `K(('g'^~x)^~y)`: only modulo the theory, by commutation of exponents.

## Matcher tests

`key_secrecy_commuted` writes a key `('g'^x)^y` that the attacker knows as `('g'^y)^x`.  Tamarin
rejects the statement as ill-formed: `^` is a reducible symbol of its DH theory
(`dhReducibleFunSig`, `Term/Maude/Signature.hs`), and a formula may not contain one
(`Theory/Tools/Wellformedness.hs`).  Here the statement is a test of the matcher: it puts side by
side the two forms of one key that a well-formed statement meets only after solving.  It is
proved by `certify using [] with [keySecrecy]`, from `key_secrecy` alone and with no sources.
(`ReuseChecker.lean` pins the syntactic failure and the search's instance on a context of the
same shape.)

All are proved over `DH.baseRegistry` and transferred to the upstream model `DH.registry`
(`Modulo.holds_of_base`), as the lemmas of `Certified.lean` are.
-/

namespace Tamalean.Examples.DH.LemmaReuse

open Tamalean.Core Tamalean.Examples.DH

section Formulas

open Tamalean.Examples.DH.DH

/-- The key of Alice's `Running` is known only after a corruption of one of its agents. -/
abbrev aliceKeySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B k #i #j. Running("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of Bob's `Commit` is known only after a corruption of one of its agents. -/
abbrev bobKeySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B k #i #j. Commit("R", "I", ⟨A, ⟨B, k⟩⟩) @ #i & K(k) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The key of a `Secret` is known only after a corruption of one of its agents. -/
abbrev keySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B m #i #j. Secret(A, B, m) @ #i & K(m) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The same, for a key the attacker knows with its exponents in the other order (not
well-formed for Tamarin: a matcher test). -/
abbrev keySecrecyCommutedFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x y #i #j. Secret(A, B, exp(exp("g", x), y)) @ #i & K(exp(exp("g", y), x)) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

end Formulas

/-! ## One role's key lemma, reused for the other role -/

set_option maxHeartbeats 1000000 in
/-- `alice_key_secrecy` over the base model, by plan search over the default sources. -/
theorem alice_key_secrecy_base : ModuloTheory.Holds DH.baseRegistry aliceKeySecrecyFormula := by
  certify

/-- `alice_key_secrecy`, ready to be seeded. -/
def aliceKeySecrecy : ReusableLemma DH.baseRegistry :=
  ReusableLemma.ofModuloHolds alice_key_secrecy_base

/-- The model's sources without the DH-key possibility analysis: the derived signature source
and the exposure analysis of honest names. -/
def noPossibility : List (SourceRefinement DH.baseRegistry) :=
  SignatureCheck.sources ++ [ExposureLaw.source]

instance : CertifiedSources noPossibility :=
  ⟨by simpa [noPossibility, or_imp, forall_and] using
    ⟨SignatureCheck.sources_sound, ExposureLaw.source_sound⟩⟩

set_option maxHeartbeats 1000000 in
/-- `bob_key_secrecy` over the base model, from `alice_key_secrecy`: its guard meets Bob's
key only modulo the theory. -/
theorem bob_key_secrecy_base : ModuloTheory.Holds DH.baseRegistry bobKeySecrecyFormula := by
  certify using noPossibility with [aliceKeySecrecy]

/-- **`alice_key_secrecy`**, modulo all of the model's equations. -/
theorem alice_key_secrecy : ModuloTheory.Holds DH.registry aliceKeySecrecyFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp alice_key_secrecy_base)

/-- **`bob_key_secrecy`**, modulo all of the model's equations. -/
theorem bob_key_secrecy : ModuloTheory.Holds DH.registry bobKeySecrecyFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp bob_key_secrecy_base)

/-! ## Matcher tests -/

set_option maxHeartbeats 1000000 in
/-- `key_secrecy` over the base model, by plan search over the default sources. -/
theorem key_secrecy_base : ModuloTheory.Holds DH.baseRegistry keySecrecyFormula := by
  certify

/-- `key_secrecy`, ready to be seeded. -/
def keySecrecy : ReusableLemma DH.baseRegistry := ReusableLemma.ofModuloHolds key_secrecy_base

set_option maxHeartbeats 1000000 in
/-- `key_secrecy_commuted` over the base model, from `key_secrecy` alone, with no sources: its
guard matches only modulo the theory. -/
theorem key_secrecy_commuted_base :
    ModuloTheory.Holds DH.baseRegistry keySecrecyCommutedFormula := by
  certify using [] with [keySecrecy]

/-- **`key_secrecy`**, modulo all of the model's equations. -/
theorem key_secrecy : ModuloTheory.Holds DH.registry keySecrecyFormula :=
  Modulo.holds_of_base (by decide) ((ModuloTheory.holds_iff DH.baseRegistry _).mp key_secrecy_base)

/-- **`key_secrecy_commuted`**, modulo all of the model's equations. -/
theorem key_secrecy_commuted : ModuloTheory.Holds DH.registry keySecrecyCommutedFormula :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp key_secrecy_commuted_base)

#print axioms alice_key_secrecy
#print axioms bob_key_secrecy
#print axioms key_secrecy
#print axioms key_secrecy_commuted

end Tamalean.Examples.DH.LemmaReuse
