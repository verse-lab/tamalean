import TamaleanDHExample.PossibilityLaw
import TamaleanDHExample.Properties
import TamaleanDHExample.Modulo
import TamaleanCore.RefutationInteractive

/-!
# Reusing a lemma modulo the DH theory

Tamarin instantiates a reuse lemma whenever its guard matches the constraint system's actions
modulo AC, on terms it keeps in normal form for the rest of the theory, where `('g'^x)^y` is
only ever `'g'^(x*y)`.  The search does the same (`Refutation.Search.matchActModE`), and the
checker accepts the instance because it compares the instantiated guard with the observation
modulo the theory (`Refutation.Checker.atomEquiv`).

* `key_secrecy`: the key of a `Secret` stays secret unless one of its agents was corrupted
  before, `dh.spthy`'s `forward_secrecy` with the attacker's knowledge moved into the
  antecedent.  `certify` proves it over the model's default sources, as it proves
  `forward_secrecy` (`Certified.lean`).
* `key_secrecy_commuted`: the same statement for a key `('g'^x)^y` that the attacker knows as
  `('g'^y)^x`.  `certify using [] with [keySecrecy]` proves it from `key_secrecy` alone, with no
  sources at all.  The guard `Secret(A, B, m) @ #i & K(m) @ #j` matches the goal's observations
  only modulo the theory: `Secret` binds `m := ('g'^x)^y`, and `K(('g'^x)^y)` is the observed
  `K(('g'^y)^x)` only by commutation of exponents.  (`ReuseChecker.lean` pins the syntactic
  failure and the search's instance on a context of the same shape.)

Both are proved over `DH.baseRegistry` and transferred to the upstream model `DH.registry`
(`Modulo.holds_of_base`), as the lemmas of `Certified.lean` are.
-/

namespace TamaleanDHExample.LemmaReuse

open TamaleanCore TamaleanDHExample

section Formulas

open TamaleanDHExample.DH

/-- The key of a `Secret` is known only after a corruption of one of its agents. -/
abbrev keySecrecyFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B m #i #j. Secret(A, B, m) @ #i & K(m) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

/-- The same, for a key the attacker knows with its exponents in the other order. -/
abbrev keySecrecyCommutedFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x y #i #j. Secret(A, B, exp(exp("g", x), y)) @ #i & K(exp(exp("g", y), x)) @ #j
      ==> (Ex #r. Corrupt(A) @ #r & #r < #i) | (Ex #r. Corrupt(B) @ #r & #r < #i)

end Formulas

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

#print axioms key_secrecy
#print axioms key_secrecy_commuted

end TamaleanDHExample.LemmaReuse
