module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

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
* `spthy/dh_product_out.spthy` sends `~x·~y` in clear, so it is not multiplication restricted:
  the frontend reports an error that names its rules `Gen`, `Mix` and `Triple`, and declares it
  without criteria, so its lemmas are proved over every trace (`certify_all_traces`).  It stores `~x·(~y·~z)⁻¹`, which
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

open Tamalean.Spec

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
them.  The entries of the premises of `ReadHash` and `ReadHashOdd` in the model's table of
premise goals are stored in normal form (`Search.normalFormMove?`), and no case is left of them:
the plans of `no_hash` and `no_hash_odd` have no leaf.  Two leaves of `read_mixed` identify two
names, so that two steps take one fresh name: the plan hints them to the closer for such steps
(`freshTwiceClash`).  The leaf tactics do not close two of its leaves. -/

/--
info: no_name: 2 leaves; 2 by a reflected closer (sortedClash ×1, atomDistinctClash ×1), the leaf tactics close 1, not 1 (atomDistinctClash)
no_hash: 0 leaves, all in Lean's context and closed
no_hash_odd: 0 leaves, all in Lean's context and closed
read_mixed: 4 leaves; 4 by a reflected closer (freshTwiceClash ×2, openContra ×1, atomDistinctClash ×1), the leaf tactics close 2, not 1 (openContra), 3 (atomDistinctClash)
total: 6 leaves; 0 in Lean's context, all closed; 6 by a reflected closer, of which the leaf tactics close 3; axioms: propext, Classical.choice, Quot.sound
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
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Gen`, `Mix`, `Triple`
-/
#guard_msgs (substring := true) in
tamarin_theory_file "spthy/dh_product_out.spthy"

namespace DHProductOut

/-- **What is recovered was generated**, through the solution of an equation with a product. -/
theorem recovered_generated : Lemmas.recovered_generated := by
  certify_all_traces

-- Nothing is recovered: false, by the leaf that recovers `~x·~z⁻¹` from the stored product.
/--
error: certify_all_traces: this leaf is solved: it passes the solved check, so the lemma is probably false (a candidate attack)
-/
#guard_msgs (substring := true) in
example : Lemmas.never_recovered := by
  certify_all_traces

/-- **A product of names that is a name is its one factor left**, where two keys are one. -/
theorem read_mixed : Lemmas.read_mixed := by
  certify_all_traces

/-- **…which it can be.** -/
theorem mixed_readable : Lemmas.mixed_readable := by
  certify

/-- **A product of degree `-1` is no fresh name…** -/
theorem no_name : Lemmas.no_name := by
  certify_all_traces

/-- **…and no hash.** -/
theorem no_hash : Lemmas.no_hash := by
  certify_all_traces

/-- **A product of three names that one step takes is no name**: it is one only where two of
them are one, and no step takes one fresh name twice. -/
theorem no_triple : Lemmas.no_triple := by
  certify_all_traces

/--
info: recovered_generated: 0 leaves, all in Lean's context and closed
no_name: 1 leaf; 1 by a reflected closer (atomDistinctClash ×1), the leaf tactics close 0, not 0 (atomDistinctClash)
no_hash: 1 leaf; 1 by a reflected closer (groupConflict ×1), all closed by the leaf tactics too
read_mixed: 4 leaves; 4 by a reflected closer (freshTwiceClash ×2, openContra ×1, atomDistinctClash ×1), the leaf tactics close 3, not 3 (atomDistinctClash)
no_triple: 4 leaves; 4 by a reflected closer (freshTwiceClash ×3, atomDistinctClash ×1), the leaf tactics close 0, not 0 (freshTwiceClash), 1 (freshTwiceClash), 2 (freshTwiceClash), 3 (atomDistinctClash)
total: 10 leaves; 0 in Lean's context, all closed; 10 by a reflected closer, of which the leaf tactics close 4; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify_all_traces [recovered_generated, no_name, no_hash, read_mixed, no_triple]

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
info: no_name: 1 leaf; 1 by a reflected closer (atomDistinctClash ×1), the leaf tactics close 0, not 0 (atomDistinctClash)
no_pair: 0 leaves, all in Lean's context and closed
no_hash: 0 leaves, all in Lean's context and closed
total: 1 leaves; 0 in Lean's context, all closed; 1 by a reflected closer, of which the leaf tactics close 0; axioms:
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
