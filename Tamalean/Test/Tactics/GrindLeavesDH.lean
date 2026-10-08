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
sends those leaves to Lean's context too, as it sends every leaf but a forbidden pattern's: every
leaf goes there, on the part of it a proof in Lean's context reads (`Search.leafKeep`), and
closes.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 8 leaves, all in Lean's context and closed
forwardSecrecy_base: 14 leaves, all in Lean's context and closed
total: 22 leaves; 22 in Lean's context, all closed; 0 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
