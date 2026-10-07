import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, where the search's oracle sends them

A sample of `Examples/DH/Certified.lean` for the leaf tactics and the oracle (`#grind_leaves`,
see `GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts
or heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2_lin`) give
`grind`; the oracle sends those to Lean's context, and they close.  It also sends there the
leaves the reflected closer `atomDistinctClash` closes by its half about sort conditions
(`Search.atomSortClash`), a DH term over a nonce said to be a fresh name (`'g'^~y` against
`~sk`): the carrier's weak freshness law (`Leaf.norm2_fresh`: `'g'^~y` is a fresh name only if
it is `~y`), the uniqueness of fresh names and a clash of rules close them, on the whole leaf
(`Search.leafKeep`), since the last two read the facts of steps.

It sends to a reflected closer the leaves whose contradiction holds only **modulo the theory**:
two open DH terms whose normal forms are equal by the algebra (`(g^x)^y = (g^y)^x`), against the
branch (`openContra`, where its contradiction is not one of syntactic equality after the
context's definitions are substituted, `Search.openContraSyn`).  The harness tries the leaf
tactics on that one too, and it does not close: it needs the theory's equations, and `grind`
sees `T.normTerm` as an uninterpreted function.  `certify` closes it with the reflected closer,
which stays.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 8 leaves; 7 in Lean's context, all closed; 1 by a reflected closer: 2 (openContra)
forwardSecrecy_base: 14 leaves, all in Lean's context and closed
total: 22 leaves; 21 in Lean's context, all closed; 1 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
