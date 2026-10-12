import Tamalean.Core
import Tamalean.Theories.DHGroup
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Equations between exponents with a product, solved modulo Diffie–Hellman

`spthy/dh_exponent_product.spthy` reads exponents by patterns with a product.  `Blind` raises a
registered public key `'g'^~x` to a fresh `~r`, and `Unblind` reads the result by `'g'^(e*r)`, with
`e` of no sort; `Gen` publishes `'g'^(~x*~y)` under `~x`, which `Recover` reads by `'g'^(e*x)` and
`Check` by `'g'^~z`.  Tamarin 1.10.0 verifies the three lemmas in 3, 3 and 2 steps, and warns that
`Gen`, whose conclusion multiplies two exponents, is not multiplication restricted: a
wellformedness condition of Tamarin's.  The frontend checks it to decide whether the model gets
normal deduction among its redundancy criteria: this one does not, as the frontend says below
(`tamalean.criteriaInfo`), and its lemmas are proved with the criteria without it.

The variants of the two exponentiations and their decomposition (`Reduction.variants`,
`Reduction.irreducibleEq`) leave an equation between their exponents: `?e·~r = ~x·~r` for
`Unblind`.  The search used to have no move for it, and ran out of fuel decomposing the same
equation again.  It now solves it for `?e` (`Reduction.solveFor`, in the group of exponents the
carrier records): `?e = ~x·~r·~r⁻¹`, which is `~x` modulo the theory, and the lemmas follow.  For
`Check`, `~z = ~x·~y` has no solution: `~z` is a fresh name, which the search does not solve for,
and the leaf is closed as it stands.  The leaves in Lean's context include ones without a solution,
such as a fresh name equal to the inverse of another, which the coefficients of the
Diffie–Hellman group's lemma set refute.
-/

namespace Tamalean.Test.Spthy

/--
info: tamarin_theory: no normal deduction for `registry`, since these of its rules fail the
multiplication restriction: `Gen` (a product in a conclusion, or a conclusion variable that no
premise exposes outside a symbol of the theory). Its redundancy criteria are those without it.
-/
#guard_msgs in
set_option tamalean.criteriaInfo true in
tamarin_theory_file "spthy/dh_exponent_product.spthy"

namespace DHExponentProduct

open Tamalean.Core Tamalean.Core.Refutation

/-- **The exponent a blinded key is read with is the registered one.** -/
theorem unblinded_registered : Lemmas.unblinded_registered := by
  certify

/-- **The exponent a published product is read with is the other factor.** -/
theorem recovered_generated : Lemmas.recovered_generated := by
  certify

/-- **A product of two exponents is no single fresh exponent.** -/
theorem no_single_exponent : Lemmas.no_single_exponent := by
  certify

/--
info: 'Tamalean.Test.Spthy.DHExponentProduct.unblinded_registered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unblinded_registered

/--
info: 'Tamalean.Test.Spthy.DHExponentProduct.recovered_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms recovered_generated

/-! The leaves of the plans, where the search's oracle sends them, and that the leaf tactics close
them. -/

/--
info: unblinded_registered: 6 leaves, all in Lean's context and closed
recovered_generated: 2 leaves, all in Lean's context and closed
no_single_exponent: 0 leaves, all in Lean's context and closed
total: 8 leaves; 8 in Lean's context, all closed; 0 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [unblinded_registered, recovered_generated, no_single_exponent]

end DHExponentProduct

end Tamalean.Test.Spthy
