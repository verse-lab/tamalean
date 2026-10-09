import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, in Lean's context

A sample of `Examples/DH/Certified.lean` for the leaf tactics (`#grind_leaves`, see
`GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts or
heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2_lin`) give
`grind`.  The leaves the reflected closer `atomDistinctClash` closes are a DH term over a nonce
said to be a fresh name (`'g'^~y` against `~sk`): the carrier's weak freshness law
(`Leaf.norm2_fresh`) or the shape of an `exp` node over an atom (`DHGroup.dh_exp_atom`) refutes
them.  The leaves the reflected closer `openContra` closes are two open DH terms equal by the
algebra, `(g^x)^y` and `(g^y)^x`, against the branch: the model's `Leaf.LeafTheory` instance,
which the frontend emits for a model over `diffie-hellman` (`DHGroup.leafTheory`), gives `grind`
the DH group's lemma set, whose tower law turns both into `g^(x·y)`, and `mult`'s normal form
to `grind`'s AC module, which identifies `x·y` and `y·x`.  Every leaf closes.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 8 of 8 leaves closed
forwardSecrecy_base: 14 of 14 leaves closed
total: 22 leaves, 22 closed by the leaf tactics; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
