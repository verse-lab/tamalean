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

Both are taken once, in the plan of the entry of `Use`'s premise in the model's table of premise
goals, which stores its case in normal form (`Search.normalFormMove?`), as Tamarin stores a
precomputed source; the plan of the first lemma takes that case, with `e = ~x`, and has one leaf.

The leaves are closed in Lean's context, where an irreducible pattern is the hypothesis that its
instance is its own normal form (`Leaf.realC`), with the Diffie–Hellman group's lemma set; the
last test pins where the search's oracle sends them.  For the second lemma the clash test modulo
the theory tells `'h'^e` and `'g'^~x` apart at once, two towers of exponentiations over different
constants (`GTermPattern.towerApart`): the premise has no producer, and the plan no leaf.

A third lemma says that a registered exponent stays secret.  The attacker receives `'g'^~x` and
raises it to exponents of his own: a chain of deconstruction steps that ends at `('g'^~x)^?y`,
which a `Fr` premise equates with the fresh name `~x`.  Tamarin rejects such a chain by the root
symbols its end can have (`hasImpossibleChain`).  Here the equation defines the sorted `~x` as a
tower, no closer decides a tower with a variable in it, and the search stopped with no move.
`certify` now splits the definition on the variants of the tower
(`Reduction.defVariants`, `Tamalean/Engine/Proof/Checker/DefVariants.lean`): `~x` is then the
base `'g'` of `'g'^~x` or an irreducible exponentiation (the clash test leaves out the case of
`DH-neutral`), and neither is a fresh name.  `Tamalean/Test/Checker/DefVariants.lean` has the cases.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/dh_exponent.spthy"

namespace DHExponent

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- The carrier keeps the table of variants of `exp`, through the destructor layer of implicit
pairing: the split on the variants of an exponentiation applies. -/
example : (variantsOf registry.theory Fun.exp 2).isSome = true := by decide

/-- **The exponent a public-key pattern reads is the registered one.** -/
theorem used_registered : Lemmas.used_registered := by
  certify

/-- **No registered key is an exponentiation of another generator.** -/
theorem no_other_base : Lemmas.no_other_base := by
  certify

/-- **A registered exponent stays secret.** -/
theorem exponent_secret : Lemmas.exponent_secret := by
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
close them too: all by a reflected closer; the second plan has none. -/

/--
info: used_registered: 1 leaf; 1 by a reflected closer (openContra ×1), all closed by the leaf tactics too
no_other_base: 0 leaves, all in Lean's context and closed
total: 1 leaves; 0 in Lean's context, all closed; 1 by a reflected closer, of which the leaf tactics close 1; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [used_registered, no_other_base]

end DHExponent

end Tamalean.Test.Spthy
