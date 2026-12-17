module

public import Tamalean.Examples.DH.Types
public import Tamalean.Test.Frontend.DHModel
public import Tamalean.Test.Tactics.GrindLeaves
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Test.Frontend.DHModel
meta import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Diffie–Hellman: the leaves of a plan, where the search's oracle sends them

A sample of `Examples/DH/Lemmas.lean` for the leaf tactics and the oracle (`#grind_leaves`,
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

open Tamalean.Spec

namespace Tamalean.Test.Tactics.GrindLeavesDH

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH Tamalean.Test.Frontend

/-- `ni_agreement_init`, against the registry's attacker. -/
theorem niAgreementInit : ModuloTheory.Holds Dh.registry DHModel.niAgreementInitFormula := by
  certify

/-- `ni_agreement_resp`, against the registry's attacker. -/
theorem niAgreementResp : ModuloTheory.Holds Dh.registry DHModel.niAgreementRespFormula := by
  certify

/--
info: niAgreementInit: 4 leaves; 4 by a reflected closer (clashEquation ×1, openContra ×2, freshTwiceClash ×1), all closed by the leaf tactics too
niAgreementResp: 4 leaves; 4 by a reflected closer (openContra ×2, clashEquation ×1, freshTwiceClash ×1), all closed by the leaf tactics too
total: 8 leaves; 0 in Lean's context, all closed; 8 by a reflected closer, of which the leaf tactics close 8; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit, niAgreementResp]

end Tamalean.Test.Tactics.GrindLeavesDH
