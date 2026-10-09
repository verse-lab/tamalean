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

* **the variants of each exponentiation** (`Reduction.expVariants`): `'g'^~x`, an exponentiation
  of two atoms, has the one case that it is irreducible; `'g'^e` has two, `e = one` (and then
  `'g' = 'g'^~x`, which no irreducible exponentiation equals) and irreducible;
* **decomposition** of the equation between the two irreducible exponentiations
  (`Reduction.irreducibleEq`): `'g' = 'g'` and `~x = e`, which defines `e`.

The leaves are closed in Lean's context, where an irreducible pattern is the hypothesis that its
instance is its own normal form (`Leaf.realC`); the last test pins where the search's oracle
sends them.  For the second lemma the decomposition gives `'g' = 'h'`, which the reflected closer
for an equation that clashes closes.
-/

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/dh_exponent.spthy"

namespace DHExponent

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-- The carrier records its symbols of exponentiation, through the destructor layer of implicit
pairing: the split on the variants of an exponentiation applies. -/
example : registry.theory.expSyms.isSome = true := by decide

/-- **The exponent a public-key pattern reads is the registered one.** -/
theorem used_registered : Lemmas.used_registered := by
  certify

/-- **No registered key is an exponentiation of another generator.** -/
theorem no_other_base : Lemmas.no_other_base := by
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

/-! The leaves of the two plans, where the search's oracle sends them, and that the leaf tactics
close them: those of the irreducibility test (`irreducibleClash`) in Lean's context, and the clash
`'g' = 'h'` by its reflected closer. -/

/--
info: used_registered: 2 leaves, all in Lean's context and closed
no_other_base: 2 leaves; 1 in Lean's context, all closed; 1 by a reflected closer: 1 (clashEquation, closed)
total: 4 leaves; 3 in Lean's context, all closed; 1 by a reflected closer, of which the leaf tactics close 1; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [used_registered, no_other_base]

end DHExponent

end Tamalean.Test.Spthy
