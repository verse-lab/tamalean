import Tamalean.Examples.Minimal.AnchoredIntegration
import Tamalean.Examples.Minimal.RefutationPlans

/-!
# MinimalPSK: the hand-written plans, against the derived sources

The protocol's properties, re-proved by the plans of
`Tamalean/Examples/Minimal/RefutationPlans.lean` against the derived source lists of
`Tamalean/Examples/Minimal/AnchoredIntegration.lean`: the anchored list and the flat one.
-/

namespace Tamalean.Examples.Minimal.AnchoredPlans

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.NonceSources Tamalean.Examples.Minimal.AnchoredSources
open Tamalean.Examples.Minimal.RefutationPlans Tamalean.Examples.Minimal.AnchoredIntegration
open Tamalean.Core.Refutation
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-! ## The properties, re-proved against the derived source

Same plans, same tactics as `CheckVsCheckOpen` / `HybridChecks` — only the source list differs.
That the plans need no edit is the point: the derived source is a drop-in for the hand-written
one, down to its branch structure. -/

set_option maxRecDepth 8000 in
/-- **Nonce secrecy**, fully reified — the whole refutation in one kernel `decide`, now with the
ciphertext sources derived rather than hand-proved. -/
theorem secrecy_check_anchored : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlan using minimalPSKSourcesAnchored

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Nonce secrecy** again through the hybrid checker: decidable spine, native
leaves. -/
theorem secrecy_check_open_anchored : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShort using minimalPSKSourcesAnchored

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)** — the headline property, on the derived
source. -/
theorem noninjective_agreement_A_ordered_anchored :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAOrderedPlanShort using minimalPSKSourcesAnchored

set_option maxRecDepth 8000 in
/-- **Nonce secrecy** against the flat sources with the flattened + pruned plan. -/
theorem secrecy_check_flat : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlanFlat using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Nonce secrecy**, hybrid: flattened + pruned spine, same three open leaves. -/
theorem secrecy_check_open_flat : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShortFlat using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)**, flattened + pruned. -/
theorem noninjective_agreement_A_ordered_flat :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAOrderedPlanFlatShort using minimalPSKSourcesFlat

#print axioms secrecy_check_anchored
#print axioms secrecy_check_open_anchored
#print axioms noninjective_agreement_A_ordered_anchored
#print axioms secrecy_check_flat
#print axioms secrecy_check_open_flat
#print axioms noninjective_agreement_A_ordered_flat

end Tamalean.Examples.Minimal.AnchoredPlans
