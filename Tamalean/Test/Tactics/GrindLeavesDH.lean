import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves

/-!
# Diffie–Hellman: the leaves of a plan, where the search's oracle sends them

A sample of `Examples/DH/Certified.lean` for the leaf tactics and the oracle (`#grind_leaves`,
see `GrindLeaves.lean`).  The plans of the DH lemmas close their leaves mostly by a clash of sorts
or heads, which the realization and the carrier's alien-head law (`Leaf.alien_head2_lin`) give
`grind`; the oracle sends those to Lean's context, and they close.  It sends to a reflected
closer the leaves whose contradiction the closers find only **modulo the theory**:

* a DH term over a nonce said to be a fresh name (`'g'^~y` against `~sk`; the reflected closer
  `atomDistinctClash`);
* two open DH terms whose normal forms are equal by the algebra (`(g^x)^y = (g^y)^x`), against
  the branch (`openContra`, where its contradiction is not one of syntactic equality after the
  context's definitions are substituted, `Search.openContraSyn`).

The harness tries the leaf tactics on those too, on the part of the leaf a proof in Lean's
context reads (`Search.leafKeep`), and none closes.  The first kind closes on the whole leaf,
through the carrier's weak freshness law (`Leaf.norm2_fresh`: `'g'^~y` is a fresh name only if
it is `~y`), the uniqueness of fresh names and a clash of rules, which read the facts of steps
the part drops; the second needs the theory's equations: `grind` sees `T.normTerm` as an
uninterpreted function.  `certify` closes both kinds with the reflected closers, which a leaf
only a closer specific to the theory closes keeps until the DH group has its own lemma set for
Lean's context.
-/

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Examples.DH.Certified

set_option maxRecDepth 8000

/--
info: niAgreementInit_base: 8 leaves; 6 in Lean's context, all closed; 2 by a reflected closer: 2 (openContra), 5 (atomDistinctClash)
forwardSecrecy_base: 14 leaves; 12 in Lean's context, all closed; 2 by a reflected closer: 4 (atomDistinctClash), 11 (atomDistinctClash)
total: 22 leaves; 18 in Lean's context, all closed; 4 by a reflected closer, of which the leaf tactics close 0; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindLeavesDH
