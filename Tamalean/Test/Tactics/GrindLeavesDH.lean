import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, where the search's oracle sends them

A sample of `Examples/DH/Certified.lean` for the leaf tactics and the oracle (`#grind_leaves`,
see `GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts
or heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2_lin`) give
`grind`.  The others the closers find only **modulo the theory**:

* a DH term over a nonce said to be a fresh name (`'g'^~y` against `~sk`; the reflected closer
  `atomDistinctClash`), which the shape of an `exp` node over an atom (`DHGroup.dh_exp_atom`)
  refutes;
* two open DH terms whose normal forms are equal by the algebra (`(g^x)^y = (g^y)^x`), against
  the branch (`openContra`), which the tower law (`DHGroup.dh_tower`) and `grind`'s AC module on
  `mult` (`Leaf.opN`) identify.

The model's `Leaf.LeafTheory` instance, which the frontend emits for a model over
`diffie-hellman` (`DHGroup.leafTheory`), gives `grind` the DH group's lemma set, and the oracle
then sends those leaves to Lean's context too (`CriteriaData.theoryLeaves`): every such leaf goes
there, on the constraints its closing test needs (`Search.leafKeep`), and closes.

The other leaves are cases of the model's graph sources whose step at the goal is a construction
at a symbol of the theory (`exp`, `mult`, `inv`), which can log the `KU` of a name or of a
signature over arbitrary traces: the criteria's normal construction forbids such a step, and its
forbidden pattern closes them.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

/--
info: niAgreementInit_base: 14 leaves; 5 in Lean's context, all closed; 9 by a reflected closer: 4 (forbidden pattern 0), 5 (forbidden pattern 0), 6 (forbidden pattern 0), 7 (forbidden pattern 0), 8 (forbidden pattern 0), 9 (forbidden pattern 0), 11 (forbidden pattern 0), 12 (forbidden pattern 0), 13 (forbidden pattern 0)
forwardSecrecy_base: 26 leaves; 8 in Lean's context, all closed; 18 by a reflected closer: 3 (forbidden pattern 0), 4 (forbidden pattern 0), 5 (forbidden pattern 0), 6 (forbidden pattern 0), 7 (forbidden pattern 0), 8 (forbidden pattern 0), 10 (forbidden pattern 0), 11 (forbidden pattern 0), 12 (forbidden pattern 0), 16 (forbidden pattern 0), 17 (forbidden pattern 0), 18 (forbidden pattern 0), 19 (forbidden pattern 0), 20 (forbidden pattern 0), 21 (forbidden pattern 0), 23 (forbidden pattern 0), 24 (forbidden pattern 0), 25 (forbidden pattern 0)
total: 40 leaves; 13 in Lean's context, all closed; 27 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
