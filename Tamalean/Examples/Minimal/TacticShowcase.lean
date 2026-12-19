module

public import Tamalean.Engine.Tactics.RefutationVisualize
public import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationVisualize
meta import Tamalean.Examples.Minimal.Properties

/-!
# The tactic language, on MinimalPSK's headline properties

Two properties, each proved twice: **fully automatically** (state the property and let
the synthesizer find the refutation) and **guided** (the named surface — every step
still runs through the verified checker; the names only *select*
facts and actions from what the goal displays, they never trust anything).  Both work
over the model's non-redundant traces, to which the bridge takes each property.

No tactic below names a source list: the frontend computes the model's source tables and
registers them as its graph sources (`MinimalPSK.lean`), which every tactic reads, so importing
the model is all the setup a proof needs.  An explicit `using srcs` adds handwritten graph
sources in front of them (e.g. `certify using mySources`).

The guided proofs demonstrate the intended workflow:

* bare `chase` takes the search's own next step (useful for bookkeeping like formula
  decomposition, which has no protocol name);
* each step is one of the search's: its move, then the search's simplification of every case
  (substitutions, collisions — including the `chainUnique` lineage collision that discharges
  injective agreement's uniqueness — and the cases it refutes), which `tamarin_panel` traces;
* `origin Secret`, `chase St_R_1`, `origin KU #8` speak the
  protocol's vocabulary — a fact or action has exactly one name here, the registry's
  own (`Sig.factName`/`Sig.actionName`), which is what the goal, `visualize`, `steps?`
  and the panel all print.  Ambiguous names are an *error listing the candidates*, each
  named by its time point, which is how the `#8` in this file was dictated by the tactic;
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
* `certify_leaf` finishes a branch the way `certify` finishes a property: compiled,
  untrusted search emits a plan, then the kernel accepts it through the verified
  checker — the fast, axiom-clean hand-off once the interesting steps are done.

Every automatic piece degrades gracefully: if `certify`/`certify_leaf` fails, its error
names the exact attacker fact no source engages for, and the named surface continues by
hand from that very context.
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Minimal.TacticShowcase

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)
open Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Engine.Refutation.Interactive

/- Show the Tamarin-style graph panel for every goal in this file: put the cursor
anywhere in a guided proof below and the infoview draws the dependency graph plus
the clickable applicable steps. -/
tamarin_panel

/-! ## Nonce secrecy -/

/-- **Automatic**: `Secret(A,B,s)@i ⟹ (¬∃j. K(s)@j) ∨ (∃X r. Reveal(X)@r ∧ Honest(X)@i)`,
in one tactic. -/
theorem nonce_secrecy_auto : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-- **Guided**: the responder's story told step by step — recover the session state with its
setup and the registered key, by the model's table of premise goals; split how the attacker came
to *know* the ciphertext the responder accepted, by the model's source table; hand the branches to
the kernel-certified finisher. -/
theorem nonce_secrecy_guided : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  chase        -- decompose `K(s) ∧ no-escape`
  chase        -- open the knowledge witness `∃j. K(s)@j`
  origin K     -- the `K` observation was sent: `isend` took `KU(s)`
  origin Secret -- who emitted `Secret`?  b2Send | a2Receive
  · -- responder (`b2Send`)
    chase St_R_1  -- its state came from `r1Receive`, whose setup came from `initB`, whose key
                  -- came from `registerPsk`: one case of the table of premise goals
    -- `steps?` lists every applicable move as a clickable suggestion, exactly
    -- like Tamarin's interactive mode (`origin KU` alone is ambiguous here —
    -- the listing dictates the `#8`): the ciphertext the responder accepted, by
    -- the source table's entry for it; the step closes the case of a responder's output
    origin KU #8
    · certify_leaf -- an initiator's output
    · certify_leaf -- the attacker built it, and the step split the pair: it knows the key
  · -- initiator (`a2Receive`)
    certify_leaf

/-! ## Injective agreement (initiator) -/

/-- **Automatic**: agreement plus commit uniqueness, in one tactic. -/
theorem injective_agreement_A_auto :
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

/-- **Guided**: the negated consequent splits into "no `Running` witness" and "a second
`Commit` at a different time".  The witness branch is the agreement chase (certified
finisher); the uniqueness branch opens the second `Commit`, and the step's simplification
collides the two commits through the certified linear lineage `St_I_1 ← Fr n` — the
`chainUnique` close, kernel-checked. -/
theorem injective_agreement_A_guided :
    model.Holds (tamarinFormula
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  refute_enter
  chase  -- decompose the negated consequent's conjunction
  chase  -- split `¬witness ∨ ¬unique`
  · -- no `Running` witness: chase the commit back to the responder's send
    certify_leaf
  · -- a second `Commit` at `#ii ≠ #i`
    chase    -- open it at a fresh slot: both commits consume the same `St_I_1 ← Fr n`, so
             -- `chainUnique` forces `#i = #ii` — contradiction

-- Trust: every named/manual step runs through the verified checker and adds nothing.
-- `certify` and `certify_leaf` run only their untrusted search natively; their emitted plans
-- are kernel-checked, so all four proofs are axiom-clean.
#print axioms nonce_secrecy_guided
#print axioms injective_agreement_A_guided
#print axioms nonce_secrecy_auto
#print axioms injective_agreement_A_auto

end Tamalean.Examples.Minimal.TacticShowcase
