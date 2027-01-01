module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Equations between exponents with a product, solved modulo Diffie–Hellman

`spthy/dh_exponent_product.spthy` reads exponents by patterns with a product.  `Blind` raises a
registered public key `'g'^~x` to a fresh `~r`, and `Unblind` reads the result by `'g'^(e*r)`, with
`e` of no sort; `Gen` publishes `'g'^(~x*~y)` under `~x`, which `Recover` reads by `'g'^(e*x)` and
`Check` by `'g'^~z`.  Tamarin 1.10.0 verifies the three lemmas in 3, 3 and 2 steps, and warns that
`Gen`, whose conclusion multiplies two exponents, is not multiplication restricted: a
wellformedness condition of Tamarin's.  The frontend's own check, which decides whether a model
gets normal deduction among its redundancy criteria, reads nothing under an exponent of a
conclusion: this model passes it, the frontend has nothing to say of it
(`tamalean.criteriaInfo`), and its lemmas are proved with normal deduction among the criteria.

The variants of the two exponentiations and their decomposition (`Reduction.variants`,
`Reduction.irreducibleEq`) leave an equation between their exponents: `?e·~r = ~x·~r` for
`Unblind`.  Both are taken once, in the plan of the entry of the reading rule's premise in the
model's table of premise goals, which stores its cases in normal form
(`Search.normalFormMove?`), so the plans of the lemmas start from the equation between the
exponents.  The search used to have no move for it, and ran out of fuel decomposing the same
equation again.  It now solves it for `?e` (`Reduction.solveFor`, in the group of exponents the
carrier records): `?e = ~x·~r·~r⁻¹`, which is `~x` modulo the theory, and the lemmas follow.  For
`Check`, `~z = ~x·~y` has no solution: `~z` is a fresh name, which the search does not solve for,
and the leaf is closed as it stands, by the degrees of the group of exponents
(`groupConflict`).  The leaf tactics close the leaves in Lean's context too, those without a
solution among them, such as a fresh name equal to the inverse of another, which the coefficients
of the Diffie–Hellman group's lemma set refute.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

-- With `tamalean.criteriaInfo` the frontend names the rules of a model that gets no normal
-- deduction; of this model it says nothing.
#guard_msgs in
set_option tamalean.criteriaInfo true in
tamarin_theory_file "spthy/dh_exponent_product.spthy"

namespace DHExponentProduct

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation

/-- **The model has normal deduction among its criteria**: the product of `Gen` sits under an
exponent of its conclusion, which the multiplication restriction does not read.  Deconstruction
before construction with fresh names comes on top (`kdFresh`), and the impossible-chain closer
last, with the Diffie–Hellman table of heads. -/
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain",
      "forbiddenExp"] := rfl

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
info: unblinded_registered: 1 leaf; 1 by a reflected closer (openContra ×1), all closed by the leaf tactics too
recovered_generated: 1 leaf; 1 by a reflected closer (openContra ×1), all closed by the leaf tactics too
no_single_exponent: 1 leaf; 1 by a reflected closer (atomDistinctClash ×1), all closed by the leaf tactics too
total: 3 leaves; 0 in Lean's context, all closed; 3 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [unblinded_registered, recovered_generated, no_single_exponent]

end DHExponentProduct

end Tamalean.Test.Spthy
