import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, in Lean's context, and those that resist

A sample of `Examples/DH/Certified.lean` for the leaf tactics (`#grind_leaves`, see
`GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts or
heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2`) give `grind`.
Two kinds of leaf do not close, and are pinned here as expected failures: a contradiction
**modulo the theory**, which only the DH normalizer decides, and which `grind` sees through
`T.normTerm` as an uninterpreted function:

* two DH terms over nonces known to be distinct whose normal forms differ (the reflected closer
  `atomDistinctClash`);
* two open DH terms whose normal forms are equal by the algebra (`(g^x)^y = (g^y)^x`), against
  the branch (`openContra`).

`certify` closes them with the reflected closers, which stay.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 6 of 8 leaves closed; left: 2 (openContra), 5 (atomDistinctClash)
forwardSecrecy_base: 12 of 14 leaves closed; left: 4 (atomDistinctClash), 11 (atomDistinctClash)
total: 22 leaves, 18 closed by the leaf tactics; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
