module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Group terms against atoms, in models

Three models whose rules read a product or a sum by a pattern that no such term equals, or
equals only where two names are one.  Before the search read the degrees of a group
(`Checker.groupConflict`) and split a product of fresh names sorted as a name on its names
(`Search.splitEqMoves`), `certify` was stuck at such a leaf, or ran out of fuel after it.

* `spthy/dh_product_atoms.spthy` keeps its products under exponents, so it is multiplication
  restricted, and the frontend has nothing to say of it.  `'g'^((~a·~b)·(~c·~d)⁻¹)` is read by
  `'g'^h(z)`: the product has degree `0`, a hash `1`; and `'g'^(~a·~b·~c⁻¹)` too: of degree `1`,
  but `0` at the hashes.  The search ran out of fuel on both, and proves them now.  Read by
  `'g'^~n`, the first was proved before too, and so was the second's counterpart with a solution:
  `'g'^(~a·k1·k2⁻¹)`, over two keys, read by `'g'^~n`, is `'g'^~a` where the keys are one (an
  equation between the exponents, which `splitAtoms` splits), and the exists-trace lemma has the
  trace of that case.
* `spthy/dh_product_out.spthy` sends `~x·~y` in clear, so it is not multiplication restricted,
  and the frontend names its rules `Gen`, `Mix` and `Triple`.  It stores `~x·(~y·~z)⁻¹`, which
  `Recover` reads by `e·y⁻¹`: the equation has the solution `e = ~x·~z⁻¹` (`solveFor`), through
  which the search proves that what is recovered was generated, and finds the attack on the
  lemma that nothing is.  Read by a fresh name or a hash, the product, of degree `-1`, was
  stuck, and is closed now.
  `~a·k1·k2⁻¹`, read by a fresh name, was stuck too: it is the name `~a` where the keys are one,
  which the search now splits on, so the lemma is proved and the exists-trace lemma has a trace.
  The search solves the equation for the second key at once, and one of its leaves, where the
  names are distinct, is closed by its reflected closer (`atomDistinctClash`), for which the leaf
  tactics are no substitute: the Diffie–Hellman group's lemma set does not tell Lean's context
  that `~a·k1·k2⁻¹` over three distinct names is no name.  `~a·~b·~c⁻¹` over three names that one step takes, read by a fresh
  name, is a name only where two of them are one, and then the step takes one fresh name twice:
  the closer for such a step closes the three cases of the split (`freshTwiceClash`), and the
  lemma is proved.
* `spthy/xor_sum_atoms.spthy`: `~a ⊕ h(~b)` read by a fresh name and `<~a, ~b> ⊕ ~c` by a pair,
  both of degree `0` modulo 2, and `~a ⊕ ~b ⊕ ~c` read by a hash, of degree `0` at the hashes,
  were stuck, and are closed now.

A leaf the degrees of a group close (`groupConflict`) goes to that test's reflected closer, sound
by the carrier's degree law; the logs of `#grind_leaves` show that the leaf tactics close it in
Lean's context too, by `grind` with the group's lemmas on degrees.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

#guard_msgs in
set_option tamalean.criteriaInfo true in
tamarin_theory_file "spthy/dh_product_atoms.spthy"

namespace DHProductAtoms

/-- **A product of degree `0` is no fresh name.** -/
theorem no_name : Lemmas.no_name := by
  certify

/-- **…and no hash.** -/
theorem no_hash : Lemmas.no_hash := by
  certify

/-- **A product of names is no hash.** -/
theorem no_hash_odd : Lemmas.no_hash_odd := by
  certify

/-- **A product of names that is a name is its one factor left**, where two keys are one. -/
theorem read_mixed : Lemmas.read_mixed := by
  certify

/-- **…which it can be.** -/
theorem mixed_readable : Lemmas.mixed_readable := by
  certify

/-! The leaves of the plans, where the search's oracle sends them, and that the leaf tactics close
them.  Three leaves of `no_hash` identify two names of `Store`, which then takes one fresh name
twice: the plan hints them to the closer for such a step (`freshTwiceClash`).  The leaf tactics
do not close them, and trying takes the command past the default heartbeats. -/

/--
info: no_name: 0 leaves, all in Lean's context and closed
no_hash: 4 leaves; 4 by a reflected closer (freshTwiceClash ×3, groupConflict ×1), the leaf tactics close 1, not 0 (freshTwiceClash), 1 (freshTwiceClash), 2 (freshTwiceClash)
no_hash_odd: 2 leaves; 2 by a reflected closer (groupConflict ×2), all closed by the leaf tactics too
read_mixed: 3 leaves; 3 by a reflected closer (openContra ×2, freshTwiceClash ×1), all closed by the leaf tactics too
total: 9 leaves; 0 in Lean's context, all closed; 9 by a reflected closer, of which the leaf tactics close 6; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
set_option maxHeartbeats 400000 in
#grind_leaves certify [no_name, no_hash, no_hash_odd, read_mixed]

/--
info: 'Tamalean.Test.Spthy.DHProductAtoms.no_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_name

/--
info: 'Tamalean.Test.Spthy.DHProductAtoms.read_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms read_mixed

/--
info: 'Tamalean.Test.Spthy.DHProductAtoms.mixed_readable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mixed_readable

end DHProductAtoms

/--
info: tamarin_theory: no normal deduction for `registry`, since these of its rules fail the multiplication restriction: `Gen`, `Mix`, `Triple` (outside the exponents of a conclusion, a product or a variable that no premise exposes and that is no product of terms the attacker knows). Its redundancy criteria are those without it.
-/
#guard_msgs in
set_option tamalean.criteriaInfo true in
tamarin_theory_file "spthy/dh_product_out.spthy"

namespace DHProductOut

/-- **What is recovered was generated**, through the solution of an equation with a product. -/
theorem recovered_generated : Lemmas.recovered_generated := by
  certify

-- Nothing is recovered: false, by the attack that recovers `~x·~z⁻¹` from the stored product.
/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (5 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. fr: [] --[FreshBuiltin(~3)]-> [Fr(~3)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. Gen: [Fr(~0), Fr(~3), Fr(~6)] --[Gen(~0, ~3, ~6)]-> [Out(mult(~0, ~3)), S(~0, ~3, mult(~0, inv(mult(~3, ~6))))]
  4. Recover: [S(~0, ~3, mult(~0, inv(mult(~3, ~6))))] --[Recovered(~0, mult(~0, inv(~6)))]-> []
-/
#guard_msgs in
example : Lemmas.never_recovered := by
  certify

/-- **A product of names that is a name is its one factor left**, where two keys are one. -/
theorem read_mixed : Lemmas.read_mixed := by
  certify

/-- **…which it can be.** -/
theorem mixed_readable : Lemmas.mixed_readable := by
  certify

/-- **A product of degree `-1` is no fresh name…** -/
theorem no_name : Lemmas.no_name := by
  certify

/-- **…and no hash.** -/
theorem no_hash : Lemmas.no_hash := by
  certify

/-- **A product of three names that one step takes is no name**: it is one only where two of
them are one, and no step takes one fresh name twice. -/
theorem no_triple : Lemmas.no_triple := by
  certify

/--
info: recovered_generated: 0 leaves, all in Lean's context and closed
no_name: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
no_hash: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
read_mixed: 4 leaves; 4 by a reflected closer (freshTwiceClash ×2, openContra ×1, atomDistinctClash ×1), the leaf tactics close 3, not 3 (atomDistinctClash)
no_triple: 4 leaves; 4 by a reflected closer (freshTwiceClash ×3, atomDistinctClash ×1), the leaf tactics close 0, not 0 (freshTwiceClash), 1 (freshTwiceClash), 2 (freshTwiceClash), 3 (atomDistinctClash)
total: 10 leaves; 0 in Lean's context, all closed; 10 by a reflected closer, of which the leaf tactics close 5; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [recovered_generated, no_name, no_hash, read_mixed, no_triple]

/--
info: 'Tamalean.Test.Spthy.DHProductOut.recovered_generated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms recovered_generated

/--
info: 'Tamalean.Test.Spthy.DHProductOut.no_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_name

end DHProductOut

tamarin_theory_file "spthy/xor_sum_atoms.spthy"

namespace XorSumAtoms

/-- **Two summands are no fresh name.** -/
theorem no_name : Lemmas.no_name := by
  certify

/-- **…and no pair.** -/
theorem no_pair : Lemmas.no_pair := by
  certify

/-- **Three names are no hash.** -/
theorem no_hash : Lemmas.no_hash := by
  certify

/--
info: no_name: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
no_pair: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
no_hash: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
total: 3 leaves; 0 in Lean's context, all closed; 3 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [no_name, no_pair, no_hash]

/--
info: 'Tamalean.Test.Spthy.XorSumAtoms.no_name' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_name

/--
info: 'Tamalean.Test.Spthy.XorSumAtoms.no_hash' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_hash

end XorSumAtoms

end Tamalean.Test.Spthy
