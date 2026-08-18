import TamaleanCore.RefutationInteractive
import TamaleanMinimalExample.AnchoredIntegration

/-!
# The tactic language, on MinimalPSK's headline properties

Two properties, each proved twice: **fully automatically** (`check!` — state the
property, the synthesizer finds the refutation, `native_decide` accepts it against the
verified checker) and **guided** (the named surface — every step still runs through the
verified `checkReductionPruned_step`; the names only *select* facts and actions from
what the goal displays, they never trust anything).

The guided proofs demonstrate the intended workflow:

* bare `chase` takes the search's own next step (useful for bookkeeping like formula
  decomposition, which has no protocol name);
* `origin secret`, `chase stR1`, `chase In`, `chase KU 1`, `chase psk 1` speak the
  protocol's vocabulary — ambiguous names are an *error listing the candidates*, so the
  1-based indices in this file were dictated by the tactic itself;
* `saturate` runs the closing suffix (collisions, step equations, rewriting — including
  the `chainUnique` lineage collision that discharges injective agreement's uniqueness);
* `refute!` finishes a branch the way `check!` finishes a property: compiled search,
  `native_decide` acceptance — the fast hand-off once the interesting steps are done.

Every automatic piece degrades gracefully: if `check!`/`refute!` fails, its error names
the exact attacker fact no source engages for, and the named surface continues by hand
from that very context.
-/

namespace TamaleanMinimalExample.TacticShowcase

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry TamaleanMinimalExample.NonceSources
  TamaleanMinimalExample.RefutationPlans TamaleanMinimalExample.AnchoredIntegration
open TamaleanCore.Refutation TamaleanCore.Refutation.Checker
open TamaleanCore.Refutation.Interactive

/-! ## Nonce secrecy -/

set_option maxRecDepth 8000 in
/-- **Automatic**: `Secret(A,B,s)@i ⟹ (¬∃j. K(s)@j) ∨ (∃X r. Reveal(X)@r ∧ Honest(X)@i)`,
in one tactic. -/
theorem nonce_secrecy_auto : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check! using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Guided**: the responder's story told step by step — recover the session state,
its setup, the registered key, and the accepted ciphertext; split how the attacker
came to *know* that ciphertext; refute the impossible case by hand and hand the deep
branches to the native finisher. -/
theorem nonce_secrecy_guided : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter using minimalPSKSourcesFlat
  chase using minimalPSKSourcesFlat        -- decompose `K(s) ∧ no-escape`
  chase using minimalPSKSourcesFlat        -- open the knowledge witness `∃j. K(s)@j`
  chase using minimalPSKSourcesFlat        -- the `K` observation consumed `KU(s)`
  origin secret using minimalPSKSourcesFlat -- who emitted `Secret`?  b2Send | a2Receive
  · -- responder (`b2Send`)
    chase stR1 using minimalPSKSourcesFlat   -- its state came from `r1Receive`
    chase setupR using minimalPSKSourcesFlat -- whose setup came from `initB`
    chase psk using minimalPSKSourcesFlat    -- whose key came from `registerPsk`
    chase In using minimalPSKSourcesFlat     -- the accepted ciphertext came off the net
    -- `chase KU` alone reports two candidates (the ciphertext and the nonce)
    -- and dictates the index used here:
    chase KU 1 using minimalPSKSourcesFlat   -- … replayed from an output, or constructed?
    · -- replayed: the anchored source names the exact output
      chase Out using minimalPSKSourcesFlat  -- compromise output | honest `i1Send`
      · -- a compromised psk is a fresh atom — it cannot be the structured ciphertext
        chase psk 1 using minimalPSKSourcesFlat
      · -- honest replay: the nonce's own knowledge chase (reveal-escape at the bottom)
        refute! using minimalPSKSourcesFlat
    · -- constructed: then the attacker knew the session key — reveal-escape again
      refute! using minimalPSKSourcesFlat
  · -- initiator (`a2Receive`): the mirror story, fully automatic
    refute! using minimalPSKSourcesFlat

/-! ## Injective agreement (initiator) -/

set_option maxRecDepth 8000 in
/-- **Automatic**: agreement plus commit uniqueness, in one tactic. -/
theorem injective_agreement_A_auto :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check! using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Guided**: the negated consequent splits into "no `Running` witness" and "a second
`Commit` at a different time".  The witness branch is the agreement chase (native
finisher); the uniqueness branch opens the second `Commit` and `saturate` collides the
two commits through the certified linear lineage `St_I_1 ← Fr n` — the `chainUnique`
close, fueled and kernel-checked. -/
theorem injective_agreement_A_guided :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  refute_enter using minimalPSKSourcesFlat
  chase using minimalPSKSourcesFlat  -- decompose the negated consequent's conjunction
  chase using minimalPSKSourcesFlat  -- split `¬witness ∨ ¬unique`
  · -- no `Running` witness: chase the commit back to the responder's send
    refute! using minimalPSKSourcesFlat
  · -- a second `Commit` at `#ii ≠ #i`
    chase using minimalPSKSourcesFlat  -- open it at a fresh slot
    saturate using minimalPSKSourcesFlat -- both commits consume the same `St_I_1 ← Fr n`:
                                         -- `chainUnique` forces `#i = #ii` — contradiction

-- Trust: every named/manual step runs through the verified checker and adds nothing;
-- all four proofs end in a native hand-off (`check!`/`refute!`), so all four carry the
-- usual `native_decide` compiler trust (`Lean.ofReduceBool`).  For an axiom-clean
-- interactive proof, replace `refute!` with the kernel-driving `refute` (slower) — see
-- `InteractiveRefutation.lean`'s register/running proofs, which are axiom-clean.
#print axioms nonce_secrecy_guided
#print axioms injective_agreement_A_guided
#print axioms nonce_secrecy_auto
#print axioms injective_agreement_A_auto

end TamaleanMinimalExample.TacticShowcase
