import Tamalean.Core
import Tamalean.Theories.DHGroup
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Tactics.GrindLeaves

/-!
# An equation between two exponentiations, solved modulo Diffie–Hellman

`spthy/dh_exponent.spthy` registers public keys `'g'^~x` and has two rules that read a public key
by a pattern: `Use` by `'g'^e`, with `e` of no sort, and `Other_generator` by `'h'^e`.  Its
lemmas say that the exponent `Use` reads is a registered one, and that `Other_generator` never
fires.  Tamarin proves both by unification: `'g'^e` and `'g'^~x` are irreducible, `exp` is free
on normal forms, so `e = ~x`; and `'h'^e` unifies with no `'g'^~x`.

Here the producer of `!Pk(owner, 'g'^e)` leaves the equation `'g'^~x = 'g'^e` in the context:
normalization is not argument-wise at `exp`, and `e` is no fresh name, so neither the
decomposition of equations nor the split on the ways to identify nonces applies, and the search
used to stop there with no move.  `certify` now solves it as Tamarin does, with two checked
reductions (`Tamalean/Engine/Proof/Constraints/Irreducible.lean`):

* **the variants of each exponentiation** (`Reduction.variants`, at the carrier's table for
  `exp`): `'g'^~x`, an exponentiation of two atoms, has the one case that it is irreducible;
  `'g'^e` has two, `e = one` (and then `'g' = 'g'^~x`, which no irreducible exponentiation
  equals) and irreducible;
* **decomposition** of the equation between the two irreducible exponentiations
  (`Reduction.irreducibleEq`): `'g' = 'g'` and `~x = e`, which defines `e`.

The leaves are closed in Lean's context, where an irreducible pattern is the hypothesis that its
instance is its own normal form (`Leaf.realC`), with the Diffie–Hellman group's lemma set; the
last test pins where the search's oracle sends them.  For the second lemma the decomposition
gives `'g' = 'h'`, which the search judges closed by its clash test modulo the theory.

A third lemma says that a registered exponent stays secret.  The attacker receives `'g'^~x` and
raises it to exponents of his own: a chain of deconstruction steps that ends at `('g'^~x)^?y`,
which a `Fr` premise equates with the fresh name `~x`.  Tamarin rejects such a chain by the root
symbols its end can have (`hasImpossibleChain`).  Here the equation defines the sorted `~x` as a
tower, no closer decides a tower with a variable in it, and the search stopped with no move.
`certify` now splits the definition on the variants of the tower
(`Reduction.defVariants`, `Tamalean/Engine/Proof/Checker/DefVariants.lean`): `~x` is then
`DH-neutral`, the base `'g'` of `'g'^~x`, or an irreducible exponentiation, and none is a fresh
name.  `Tamalean/Test/Checker/DefVariants.lean` has the cases.

The model has normal deduction among its criteria, so the frontend registers its source table
(4 entries, 40 cases, `Tamalean/Test/Sources/SourceTables.lean`), and `certify` reads it: the
entry of a fresh name has the chain from `'g'^~x` unfolded, and the plan of the third lemma has
30 nodes where the search by the rules and by chains has 53.
-/

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/dh_exponent.spthy"

namespace DHExponent

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-- The carrier keeps the table of variants of `exp`, through the destructor layer of implicit
pairing: the split on the variants of an exponentiation applies. -/
example : (variantsOf registry.theory .exp 2).isSome = true := by decide

/-- **The exponent a public-key pattern reads is the registered one.** -/
theorem used_registered : Lemmas.used_registered := by
  certify

/-- **No registered key is an exponentiation of another generator.** -/
theorem no_other_base : Lemmas.no_other_base := by
  certify

set_option tamalean.certifyStats true in
/--
info: certify: plan of 30 nodes, 16 leaves, all closed in Lean's context, 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
/-- **A registered exponent stays secret.** -/
theorem exponent_secret : Lemmas.exponent_secret := by
  certify

set_option tamalean.certifyStats true in
set_option tamalean.certifySourceTables false in
/--
info: certify: plan of 53 nodes, 35 leaves (23 closed in Lean's context, 12 by a reflected closer: forbidden pattern 3 ×1, forbidden pattern 1 ×6, forbidden pattern 2 ×2, forbidden pattern 0 ×3), 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
/-- The same without the model's source table, by the rules and by chains. -/
theorem exponent_secret_rules : Lemmas.exponent_secret := by
  certify

/--
info: 'Tamalean.Test.Spthy.DHExponent.used_registered' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms used_registered

/--
info: 'Tamalean.Test.Spthy.DHExponent.no_other_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_other_base

/--
info: 'Tamalean.Test.Spthy.DHExponent.exponent_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exponent_secret

/-! The leaves of the two plans, where the search's oracle sends them, and that the leaf tactics
close them: all in Lean's context, those of the irreducibility test (`irreducibleClash`) and the
clash `'g' = 'h'` alike. -/

/--
info: used_registered: 2 leaves, all in Lean's context and closed
no_other_base: 2 leaves, all in Lean's context and closed
total: 4 leaves; 4 in Lean's context, all closed; 0 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [used_registered, no_other_base]

end DHExponent

end Tamalean.Test.Spthy
