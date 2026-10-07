import Tamalean.Examples.Minimal.Properties
import Tamalean.Examples.DH.PossibilityLaw
import Tamalean.Examples.DH.Properties
import Tamalean.Test.LeanLeaves.Tactic

/-!
# Experiment: `certify` with every leaf closed in Lean's context, on a few lemmas

The prototype on lemmas of the two benchmark files.  `certify_lean_leaves "noPrune"` runs
`certify`'s search, has the kernel check the plan's spine with no closer at all
(`checkPlanLeavesM .none .none`), and proves every leaf, the branches `certify` prunes inside a
reduction included, as a theorem of its own: the fast prelude (`realizeFast`), then `omega`, then
`grind only [tamaleaf]`.

On MinimalPSK the option `tamalean.leanLeaves.strict` is set: a leaf Lean's automation does not
close is an error, so these proofs use no reflected closer.  The Diffie–Hellman lemma is not
strict: two of its eight leaves (an equality and a disequality modulo the DH theory) are closed
by the reflected closer, which the log says (`fallback=2`).

Each proof logs one line per leaf (class, prelude, closer, kernel).  The whole corpus is run by
the scripts of the experiment's work folder; this file is the part of it that builds with the
tests.
-/

namespace Tamalean.Test.LeanLeaves.Examples

open Tamalean.Core

set_option tamalean.leanLeaves.prelude "fastTheory"
set_option tamalean.leanLeaves.closers "omega,grindR"
set_option tamalean.leanLeaves.measure false

section Minimal

open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

set_option tamalean.leanLeaves.strict true

/-- A leaf on time points only: `omega`. -/
theorem running_before_commit :
    tamarinProperty
      All A B t #i #j.
        Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j & Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> #j < #i := by
  certify_lean_leaves "noPrune"

set_option maxRecDepth 8000 in
/-- Five leaves: sorts, an or-shaped escape, an equality of two pairs. -/
theorem noninjective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify_lean_leaves "noPrune"

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- Nonce secrecy: 24 leaves. -/
theorem nonce_secrecy : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify_lean_leaves "noPrune"

set_option tamalean.leanLeaves.prelude "fastAll" in
set_option tamalean.leanLeaves.strict false in
set_option maxRecDepth 8000 in
/-- The same lemma with the plan cut where the closing suffix stops looking sources up
(`+suffixP`): the suffix's collisions and equations are `grind`'s, from the step instances and
the uniqueness of fresh names. -/
theorem noninjective_agreement_A_cut :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify_lean_leaves "noPrune+suffixP"

end Minimal

section DH

open Tamalean.Examples.DH

set_option maxHeartbeats 1000000 in
/-- Six of eight leaves in Lean (sorts through the carrier's alien-head law); the two that need
the DH normalizer fall back to the reflected closer. -/
theorem niAgreementInit_base :
    ModuloTheory.Holds DH.baseRegistry Properties.niAgreementInitFormula := by
  certify_lean_leaves "noPrune"

end DH

#print axioms running_before_commit
#print axioms noninjective_agreement_A
#print axioms nonce_secrecy
#print axioms noninjective_agreement_A_cut
#print axioms niAgreementInit_base

end Tamalean.Test.LeanLeaves.Examples
