import TamaleanCore.RefutationVisualize
import TamaleanMinimalExample.AnchoredIntegration

/-!
# The tactic language, on MinimalPSK's headline properties

Two properties, each proved twice: **fully automatically** (`check!` — state the
property, the synthesizer finds the refutation, `native_decide` accepts it against the
verified checker) and **guided** (the named surface — every step still runs through the
verified `checkReductionPruned_step`; the names only *select* facts and actions from
what the goal displays, they never trust anything).

No tactic below names a source list: `AnchoredIntegration` registers the fully derived
`minimalPSKSourcesFlat` as the registry's `DefaultSources` instance, so importing it is
all the setup a proof needs.  An explicit `using refs` overrides the default (e.g.
`check! using myRefs`), and `using myRefs ++ DefaultSources.sources` extends it.

The guided proofs demonstrate the intended workflow:

* bare `chase` takes the search's own next step (useful for bookkeeping like formula
  decomposition, which has no protocol name);
* `origin Secret`, `chase St_R_1`, `chase In`, `chase KU 1`, `chase Psk 1` speak the
  protocol's vocabulary — a fact or action has exactly one name here, the registry's
  own (`Sig.factName`/`Sig.actionName`), which is what the goal, `visualize`, `steps?`
  and the panel all print.  Ambiguous names are an *error listing the candidates*, so
  the 1-based indices in this file were dictated by the tactic itself;
* `tamarin_panel` (below) turns on the **always-on graph panel**: every goal in this
  file displays the Tamarin-style dependency graph — one box per equality-merged rule
  instance with its premise cells, actions and rule name; arrows for direct
  happens-before edges labelled with the transported facts — together with the
  applicable steps, **each a link that inserts that tactic into the proof**.  It
  renders on demand in the language server, so it costs nothing at build time;
* `visualize` shows that same panel anchored at one tactic (and logs a plain-text
  rendering, which is what CI and `#print`-style views see);
* `steps?` prints Tamarin's applicable-proof-methods list — every accepted move in
  the order the automation tries them (bare `chase` applies the first) — and offers
  each named step as a clickable "try this" suggestion;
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

/- Show the Tamarin-style graph panel for every goal in this file: put the cursor
anywhere in a guided proof below and the infoview draws the dependency graph plus
the clickable applicable steps. -/
tamarin_panel

/-! ## Nonce secrecy -/

set_option maxRecDepth 8000 in
/-- **Automatic**: `Secret(A,B,s)@i ⟹ (¬∃j. K(s)@j) ∨ (∃X r. Reveal(X)@r ∧ Honest(X)@i)`,
in one tactic. -/
theorem nonce_secrecy_auto : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check!

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Guided**: the responder's story told step by step — recover the session state,
its setup, the registered key, and the accepted ciphertext; split how the attacker
came to *know* that ciphertext; refute the impossible case by hand and hand the deep
branches to the native finisher. -/
theorem nonce_secrecy_guided : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  chase        -- decompose `K(s) ∧ no-escape`
  chase        -- open the knowledge witness `∃j. K(s)@j`
  chase        -- the `K` observation consumed `KU(s)`
  origin Secret -- who emitted `Secret`?  b2Send | a2Receive
  · -- responder (`b2Send`)
    chase St_R_1  -- its state came from `r1Receive`
    chase Setup_R -- whose setup came from `initB`
    chase Psk     -- whose key came from `registerPsk`
    chase In      -- the accepted ciphertext came off the net
    visualize    -- the story so far, as Tamarin would draw it:
                 -- registerPsk ─Psk→ initB ─Setup_R→ r1Receive ←In─ isend,
                 -- r1Receive ─St_R_1→ b2Send, plus the open K(?2) node
    -- `steps?` lists every applicable move as a clickable suggestion, exactly
    -- like Tamarin's interactive mode (`chase KU` alone is ambiguous here —
    -- the listing dictates the `1`):
    steps?
    chase KU 1    -- … replayed from an output, or constructed?
    · -- replayed: the anchored source names the exact output
      chase Out  -- compromise output | honest `i1Send`
      · -- a compromised psk is a fresh atom — it cannot be the structured ciphertext
        chase Psk 1
      · -- honest replay: the nonce's own knowledge chase (reveal-escape at the bottom)
        refute!
    · -- constructed: then the attacker knew the session key — reveal-escape again
      refute!
  · -- initiator (`a2Receive`): the mirror story, fully automatic
    refute!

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
  check!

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
  refute_enter
  chase  -- decompose the negated consequent's conjunction
  chase  -- split `¬witness ∨ ¬unique`
  · -- no `Running` witness: chase the commit back to the responder's send
    refute!
  · -- a second `Commit` at `#ii ≠ #i`
    chase    -- open it at a fresh slot
    saturate -- both commits consume the same `St_I_1 ← Fr n`:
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
