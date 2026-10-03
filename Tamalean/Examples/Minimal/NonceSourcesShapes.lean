import Tamalean.Examples.Minimal.NonceSources

/-!
# MinimalPSK: the hand-written sources, pinned down

The case structures of the hand-written source refinements of
`Tamalean/Examples/Minimal/NonceSources.lean`.
-/

namespace Tamalean.Examples.Minimal.NonceSourcesShapes

open Tamalean.Core Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.NonceSecrecy Tamalean.Examples.Minimal.NonceSources

/-! ## Source-shape checks -/

example :
    (firstCipherKUAlternatives (mv 0) (mv 1) []).map
        (fun cases => cases.map (·.description)) =
      some ["first ciphertext learned via KD",
        "first ciphertext constructed from known nonce and key"] := by
  native_decide

example :
    (secondCipherKUAlternatives (mv 0) (mv 1) []).map
        (fun cases => cases.map (·.description)) =
      some ["second ciphertext learned via KD",
        "second ciphertext constructed from known hash and key"] := by
  native_decide

example :
    (firstCipherKUAlternatives (mv 0) (mv 1)
      [.factInState (.KU (mv 0)) ⟨0⟩]).map
        (fun cases => cases.map (·.description)) =
      some ["first ciphertext learned via KD",
        "first ciphertext constructed from known nonce and key"] := by
  native_decide

example :
    (honestFreshKDAlternatives (mv 0)
      [.frPremise (mv 0) ⟨0⟩, .ruleAt i1Send ⟨0⟩]).map
        (fun cases => cases.map (·.description)) =
      some ["honest fresh value received directly from the network",
        "honest fresh value extracted from a first ciphertext"] := by
  native_decide

end Tamalean.Examples.Minimal.NonceSourcesShapes
