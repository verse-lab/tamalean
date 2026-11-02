module

public import Tamalean.Examples.DH.Certified
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.DH.Certified
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Theories
meta import Tamalean.Theories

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

`certify` closes every leaf by the reflected closer of the test that closes it.  The model's
`Leaf.LeafTheory` instance, which the frontend emits for a model over `diffie-hellman`
(`DHGroup.leafTheory`), gives `grind` the DH group's lemma set, with which the leaf tactics close
every leaf too, on the constraints its closing test needs (`Search.leafKeep`).  The model's
graph sources for its criteria have no case of a construction at `exp`, `mult` or `inv` at the
goal, which normal construction rules out (`DefaultGraphSourcesUnderCriteria`).
-/

public section

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

/--
info: niAgreementInit_base: 6 leaves; 6 by a reflected closer (sortedClash ×1, openContra ×3, clashEquation ×1, syntactic ×1), all closed by the leaf tactics too
forwardSecrecy_base: 8 leaves; 8 by a reflected closer (sortedClash ×2, clashEquation ×2, syntactic ×2, timeGuardClash ×2), all closed by the leaf tactics too
total: 14 leaves; 0 in Lean's context, all closed; 14 by a reflected closer, of which the leaf tactics close 14; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
