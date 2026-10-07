import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, in Lean's context, and those that resist

A sample of `Examples/DH/Certified.lean` for the leaf tactics (`#grind_leaves`, see
`GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts or
heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2_lin`) give
`grind`.  The leaves the reflected closer `atomDistinctClash` closes are a DH term over a nonce
said to be a fresh name (`'g'^~y` against `~sk`); the carrier's weak freshness law
(`Leaf.norm2_fresh`: `'g'^~y` is a fresh name only if it is `~y`), the uniqueness of fresh names
and a clash of rules close them.  One kind of leaf does not close, and is pinned here as an
expected failure: a contradiction **modulo the theory**, two open DH terms whose normal forms
are equal by the algebra (`(g^x)^y = (g^y)^x`), against the branch (the reflected closer
`openContra`).  Only the DH normalizer decides it: `grind` sees `T.normTerm` as an uninterpreted
function, and no lemma states the theory's equations.  `certify` closes it with the reflected
closer, which stays.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 7 of 8 leaves closed; left: 2 (openContra)
forwardSecrecy_base: 14 of 14 leaves closed
total: 22 leaves, 21 closed by the leaf tactics; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
