import TamaleanMinimalExample.ExampleTraces
import TamaleanMinimalExample.Properties
import TamaleanMinimalExample.RefutationPlans

/-!
# Status of the `minimal.spthy` lemmas

This file records, for each lemma in `minimal.spthy`, whether it is proved here
and — where it is skipped — why.  Per the agreed scope we prove the lemmas that
hold and lie in the current prover's fragment (`∀ vars #i, A@i ⟹ ∃#j, C@j`,
plus exists-trace), and skip the rest with a documented reason rather than
forcing them.

PROVED
------
* **`executable`** (`exists-trace "Ex #i. Finish() @ i"`) —
  `ExampleTraces.HappyPath.executable`, witnessed by the 17-step happy path.

* **`runningImpliesFreshLemma`**, in its *holding* form — constant roles, i.e.
  the `I_1_send` sender event `Running("R","I", ⟨⟨I,R⟩,n⟩) ⟹ ∃ Fresh(n)` —
  `Properties.running_implies_fresh` (manual) and
  `PropertiesChecked.running_implies_fresh_auto` (`by tamarin_check`).

* **First nonce-secrecy target** —
  `Secret(A,B,s)@i ⟹ ¬(∃j. K(s)@j) ∨ (∃X r. Reveal(X)@r)` —
  `RefutationPlans.nonce_secrecy_check`, checked from the finite
  `nonceSecrecyWoHonestyPlan` using the fact-only, proof-carrying
  `nonceSources` AND--OR refinements.

* **`nonce_secrecy`, full `minimal.spthy` form** —
  `Secret(A,B,s)@i ⟹ ¬(∃j. K(s)@j) ∨ (∃X #r. Reveal(X)@r ∧ Honest(X)@i)` —
  `RefutationPlans.nonce_secrecy_full_check` (aliased below as
  `nonce_secrecy`), checked from `nonceSecrecyFullPlan`.  The `Honest(X)@i`
  conjunct comes from the antecedent step's own sibling actions
  (`actionOrigin` surfaces them); each compromise leaf ties the revealed psk
  to the known registration (`freshUnique` + `stepActionEq` +
  `rewriteObserved`) and closes against the or-shaped negated escape.

SKIPPED (do not hold as stated, or outside the current fragment)
----------------------------------------------------------------
* **`runningImpliesFreshLemma`, full disjunctive form** (the current
  `minimal.spthy`): `∀ S1 S2 I R n #i. Running(S1,S2,⟨I,R,n⟩)@i ⟹ (∃#j.
  Fresh(n)@j) ∨ (∃ X #r. Reveal(X)@r & Honest(X)@i)`.  This **holds** in our
  model — `I_1_send` gives `Fresh(n)` (left); `B_2_send`'s `n` is *received*, and
  either it traces to an honest `I_1_send` (fresh, left) or the attacker forged
  the `senc(⟨'1',n⟩,psk)`, which requires `Reveal_psk` to have leaked the key
  (right, with the matching `Honest`).  But it is **not provable by the current
  prover**: the `B_2_send` branch must chase a received encrypted message through
  the attacker's knowledge to its fresh origin *or* a key reveal — across the
  projection-matcher gap (the search reaches neither disjunct from `B_2_send`).
  Needs the agreement/secrecy-tier machinery: disjunctive + conjunctive
  (`Reveal & Honest`) consequents *and* a unification matcher / attacker-knowledge
  search (stage-2).  The *constant-role sender* fragment of it
  (`Running("R","I",…) ⟹ ∃ Fresh(n)`, the left disjunct alone) is proved above.

* **`noninjective_agreement_A` / `noninjective_agreement_B`** — the consequent is
  a **disjunction** (honest correspondence ∨ `Reveal`).  The `∧`/`∨` consequent
  layer now exists and is verified (`checkGoal`/`checkGoal_sound`, with
  `tamarin_check` reflecting `&`/`|`), so the *shape* is in fragment.  What is
  still missing is the right disjunct's content: `∃ X #r. Reveal(X) @ r &
  Honest(X) @ i` needs (a) an action-at-the-antecedent-timepoint leaf
  (`Honest(X) @ i`), and (b) attacker-knowledge backward search so a producer
  that can only be forged discharges via `Reveal`.  Neither disjunct of these
  lemmas is individually backward-reachable, so the present `orL`/`orR` (prove
  one disjunct) does not yet close them — that is the agreement tier.

* **`injective_agreement_A`** — the above plus step **uniqueness**
  (`∀ #ii. Commit@ii ⟹ #i = #ii`), i.e. a universal-over-time / injectivity
  argument.

The deep-embedded `TraceFormula` language already expresses all of these; the
gap is purely in the proof automation (the prover currently automates the single
reachability shape).  Extending it — disjunctive/negated consequents, secrecy,
injectivity — is the next body of work.
-/

namespace TamaleanMinimalExample.SpthyLemmas

open TamaleanCore

/-- `minimal.spthy`'s `executable`. -/
theorem executable :
    Registry.registry.existsTrace
      (fun dt => ∃ i, dt.actionAtIdx (GAction.ProtoAction .finish []) i) :=
  ExampleTraces.HappyPath.executable

/-- `minimal.spthy`'s `nonce_secrecy`, in its full form. -/
theorem nonce_secrecy : RefutationPlans.nonceSecrecyProperty :=
  RefutationPlans.nonce_secrecy_full_check

end TamaleanMinimalExample.SpthyLemmas
