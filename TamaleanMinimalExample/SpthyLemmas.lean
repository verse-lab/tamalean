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
  `minimalPSKSources` AND--OR refinements.

* **`nonce_secrecy`, full `minimal.spthy` form** —
  `Secret(A,B,s)@i ⟹ ¬(∃j. K(s)@j) ∨ (∃X #r. Reveal(X)@r ∧ Honest(X)@i)` —
  `RefutationPlans.nonce_secrecy_full_check` (aliased below as
  `nonce_secrecy`), checked from `nonceSecrecyFullPlan`.  The `Honest(X)@i`
  conjunct comes from the antecedent step's own sibling actions
  (`actionOrigin` surfaces them); each compromise leaf ties the revealed psk
  to the known registration (`freshUnique` + `stepActionEq` +
  `rewriteObserved`) and closes against the or-shaped negated escape.

* **`noninjective_agreement_A` / `noninjective_agreement_B`** —
  `RefutationPlans.noninjective_agreement_A_check` / `_B_check` (aliased
  below), checked from `noninjectiveAgreementAPlan`/`BPlan` using
  `minimalPSKSources`.  The `Running` witness lives on the other role's send
  step: the plan chases the accepted ciphertext (second for A, first for B) to
  the honest producer, aligns its freshened agents with the antecedent's
  through the shared psk registration (`freshUnique` + `stepActionEq` +
  `rewriteObserved`), and closes the negated witness syntactically; the
  compromise branches reuse the nonce-secrecy `Reveal ∧ Honest` escape.

* **`runningImpliesFreshLemma`, full disjunctive form** —
  `RefutationPlans.running_implies_fresh_full_check` (aliased below).  The
  quantified roles defeat the directional matcher, so `actionOrigin`'s
  conditional bodies freshen both emitters; `stepActionEq` +
  `decomposeTermEq` recover the argument equations, the `Fresh` witness comes
  from the built-in `fr` producer, and the `B_2_send` branch reuses the
  first-ciphertext chase with the `Reveal ∧ Honest` escape.

* **`injective_agreement_A`** —
  `RefutationPlans.injective_agreement_A_check` (aliased below).  The
  uniqueness conjunct negates to a second `Commit` observation:
  `openExistsFormula` introduces it at a fresh slot, and `chainUnique`
  collides the two observations through the certified linear lineage
  `St_I_1 ← Fr n` (`chainCollision_sound`).

NOT APPLICABLE
--------------
* **`injective_agreement_B`** — commented out in `minimal.spthy`; it does not
  hold (the responder commits before the initiator confirms, so one first
  message replayed to two responder sessions yields two commits).

Every `minimal.spthy` lemma that holds is proved.  The remaining work is
automation: the refutation plans above are supplied proof data, and searching
for them is the open problem.
-/

namespace TamaleanMinimalExample.SpthyLemmas

open TamaleanCore TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern TamaleanMinimalExample.Registry

/-- `minimal.spthy`'s `executable`. -/
theorem executable :
    Registry.registry.existsTrace
      (fun dt => ∃ i, dt.actionAtIdx (GAction.ProtoAction .finish []) i) :=
  ExampleTraces.HappyPath.executable

/-- `minimal.spthy`'s `nonce_secrecy`, in its full form. -/
theorem nonce_secrecy : RefutationPlans.nonceSecrecyProperty :=
  RefutationPlans.nonce_secrecy_full_check

/-- `minimal.spthy`'s `noninjective_agreement_A`. -/
theorem noninjective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  RefutationPlans.noninjective_agreement_A_check

/-- `minimal.spthy`'s `runningImpliesFreshLemma`, full disjunctive form. -/
theorem runningImpliesFresh :
    tamarinProperty
      All S1 S2 I R n #i.
        Running(S1, S2, ⟨⟨I, R⟩, n⟩) @ #i
          ==> (Ex #j. Fresh(n) @ #j)
            | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) :=
  RefutationPlans.running_implies_fresh_full_check

/-- `minimal.spthy`'s `injective_agreement_A`. -/
theorem injective_agreement_A :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  RefutationPlans.injective_agreement_A_check

/-- `minimal.spthy`'s `noninjective_agreement_B`. -/
theorem noninjective_agreement_B :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) :=
  RefutationPlans.noninjective_agreement_B_check

end TamaleanMinimalExample.SpthyLemmas
