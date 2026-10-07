import Tamalean.Examples.DH.Certified
import Tamalean.Test.Tactics.GrindLeaves
import Tamalean.Theories.DHGroup.Leaves

/-!
# Diffie–Hellman: every leaf of `certify`'s plans, with the DH group's lemma sets (experiment)

The model hands the leaf tactics the DH group's carrier fact (`Leaf.LeafTheory`): its carrier is a
carrier of the DH group (`DHCarrier`, proved from the theory's certificate for the DH group with
the model's destructor equations layered on, `withDestructors_dhCarrier`), is sound for AC at
`mult` (`ACAt`), and so `mult`'s normal form is an associative-commutative operation for `grind`'s
AC module (`Leaf.opN`).  With the DH group's lemma sets (`tamalean_dh`: the tower law, the `exp`
node over an atom; `tamalean_ac`: `mult` for the AC module; `tamalean_dh_coef`: the coefficient
map), every leaf of the five lemmas closes, including the four `openContra` leaves
`(g^x)^y = (g^y)^x` that the generic set leaves (`GrindLeavesDH.lean`).
-/

namespace Tamalean.Test.Tactics.GrindTheoriesDH

open Tamalean.Core Tamalean.Examples.DH Tamalean.Examples.DH.Certified
open Tamalean.Theories.DHGroup Tamalean.Core.Refutation.Leaf

/-- The model's carrier is a carrier of the DH group. -/
theorem baseCarrier : DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv
    DH.Fun.one DH.Fun.DH_neutral :=
  withDestructors_dhCarrier DH.theorySymbols DH.destructors _ _

/-- The DH group's facts for the leaf tactics. -/
instance : LeafTheory DH.baseRegistry where
  fact := DHCarrier DH.baseRegistry.theory DH.Fun.exp DH.Fun.mult DH.Fun.inv DH.Fun.one
      DH.Fun.DH_neutral ∧ ACAt DH.baseRegistry.theory DH.Fun.mult ∧
    Std.Associative (opN DH.baseRegistry.theory DH.Fun.mult) ∧
    Std.Commutative (opN DH.baseRegistry.theory DH.Fun.mult)
  proof := ⟨baseCarrier, baseCarrier.acAt, opN_assoc baseCarrier.acAt, opN_comm baseCarrier.acAt⟩
  attrs := ["tamalean_dh", "tamalean_ac", "tamalean_dh_coef"]

set_option maxRecDepth 8000
set_option maxHeartbeats 0
set_option tamalean.test.grindLeaves.fuel 60

/--
info: niAgreementInit_base: 8 of 8 leaves closed
niAgreementResp_base: 8 of 8 leaves closed
iAgreementInit_base: 25 of 25 leaves closed
iAgreementResp_base: 32 of 32 leaves closed
forwardSecrecy_base: 14 of 14 leaves closed
total: 87 leaves, 87 closed by the leaf tactics; axioms: propext, Classical.choice, Quot.sound
-/
#guard_msgs in
#grind_leaves certify [niAgreementInit_base, niAgreementResp_base, iAgreementInit_base,
  iAgreementResp_base, forwardSecrecy_base]

end Tamalean.Test.Tactics.GrindTheoriesDH
