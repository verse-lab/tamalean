module

public import Tamalean.Examples.Minimal.CertifiedProofs
meta import Tamalean.Examples.Minimal.CertifiedProofs

/-!
# Reusing proved lemmas

`certify … with lemmas` seeds proved lemmas into the refutation, as Tamarin does with its
`[reuse]` lemmas, and the search treats them as Tamarin's simplifier does: at every node, before
any other move, it instantiates a lemma whose guard matches (`Reduction.instantiate`).  The guard
is every action of the lemma's antecedent, matched at once against the branch's observations,
also through the branch's equations; a node's `KU` premise counts too: it is logged as an action
when the node is added (`withExploit`).  The instance's consequence is then opened
(`openExistsMsg`, `openExistsFormula`), and a disjunction that genuinely branches waits until
the protocol moves are done.

A reusable lemma has to hold on every valid trace of the registry's attacker
(`ReusableLemma.Holds`), over whose traces the tactics search.  A lemma proved against the full
attacker, as `tamarinProperty` states it, holds there (`ReusableLemma.ofFullAttacker`).  The
lemmas on `KU` below are what this file is about: `KU` is the action of the steps that conclude
the attacker's knowledge fact, which neither the bridge to the full attacker nor the bridge to
non-redundant traces takes.  They are therefore stated explicitly against the registry's attacker
(`ModuloTheory.Holds registry (tamarinFormula …)`), proved over every trace, by
`certify_all_traces`, and then seeded into proofs that `certify` makes over non-redundant
traces.  `secrecy_K` is `secrecy_KU` restated over `K`, the action of the attacker sending a
message: a lemma against the full attacker, which `certify` proves through the bridges.  The
ordered lemmas are so restated in `Tamalean/Test/Textbook/DestructorConstructions/Frontend.lean`
(`secrecy_K_ordered`, `secrecy_K_ordered_honest`); `first_message_KU`, whose consequent says that
the attacker knows the key, has no such restatement.

* Nonce secrecy proves a corollary: with the lemma the plan has four steps; `certify` alone
  proves it too, with the model's source tables.
* `secrecy_KU`, whose guard is two actions (`Secret(A, B, s) @ #i & KU(s) @ #j`), proves nonce
  secrecy itself in seven steps (the search without it takes 88): the branch's `K(s)` becomes a
  logged `KU(s)`, which completes the guard.  `secrecy_KU` is itself found by the search: its
  antecedent's logged `KU(s)` is solved by its origin (`solveAction`), as Tamarin solves a `KU`
  action.  The step that logs it is at the action's time, so a consequent ordered against that
  time is in reach too (`secrecy_KU_ordered`).
* `certify_leaf` takes a `with` clause as `certify` does.
* A model can register lemmas that every bare `certify` or `certify_leaf` seeds
  (`DefaultLemmas`).
* Lemmas whose antecedents hold equalities, which are guards as in Tamarin, are reused in
  `Tamalean/Test/DSL/Equalities.lean`.
* `first_message_KU` is a lemma on the knowledge action of a first-message ciphertext: it was
  sent by an initiator, or the attacker knows its key.  Its negated consequent is two guarded
  universals, one over two messages ruling out `Running`, one ruling out `KU` of the key, and
  the search closes its branches through their instances, as Tamarin's `S_∀` does with the
  goal's own formulas: the received ciphertext's branch by an instance, the constructed one by
  the key's `KU`, which is logged before the construction step (`withExploit`).  Seeded into
  the responder's
  agreement, the lemma's guard matches the `KU` of the received first message, which the step
  that sent it logs: the checker adds that step with the responder's node (`withExploit`), as
  Tamarin adds the sending node of an `In` premise.
-/

@[expose] public section

namespace Tamalean.Test.Reuse.Lemmas

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-! ## A test aid: the steps of a synthesized plan -/

/-- The step tags of the plan `certify` synthesizes at a refutation leaf, if it finds one, over
the traces the criteria keep, with their data `D`. -/
meta def synthTags {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option (List String) :=
  (Refutation.Search.synthPlan? registry D 26 ctx).map Refutation.Search.planTags

open Lean Meta in
meta unsafe def evalTagsImpl (e : Expr) : MetaM (Option (List String)) := do
  evalExpr (Option (List String)) (← mkAppM ``Option #[← mkAppM ``List #[mkConst ``String]]) e

open Lean Meta in
@[implemented_by evalTagsImpl]
meta def evalTags (_e : Expr) : MetaM (Option (List String)) := return none

open Lean Meta Elab Tactic in
/-- The step tags of the plan synthesized at the current refutation leaf, with the registry's
graph sources, its source tables among them, as the step tactics read them (`stepData`); an
error if the search finds no plan.  The search runs compiled; the goal is left for the proof. -/
meta def leafPlanTags (tactic : String) : TacticM (List String) := do
  let g ← getMainGoal
  g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    match ← evalTags
        (← mkAppM ``synthTags #[registry, (← stepData tactic registry).D, ctx]) with
    | some tags => return tags
    | none => throwError "{tactic}: the search finds no plan here"

open Lean Elab Tactic in
/-- `guard_plan_steps "t₁" … "tₙ"` fails unless the plan the search synthesizes at the current
refutation leaf has a step tagged with each `tᵢ` (`Search.reductionTag`). -/
elab (name := guardPlanSteps) "guard_plan_steps " tags:str* : tactic => do
  let found ← leafPlanTags "guard_plan_steps"
  for t in tags do
    unless found.contains t.getString do
      throwError "guard_plan_steps: the synthesized plan has no `{t.getString}` step: {found}"

open Lean Elab Tactic in
/-- `guard_plan_lacks "t₁" … "tₙ"` fails if the search synthesizes no plan at the current
refutation leaf, or one with a step tagged with some `tᵢ`. -/
elab (name := guardPlanLacks) "guard_plan_lacks " tags:str* : tactic => do
  let found ← leafPlanTags "guard_plan_lacks"
  for t in tags do
    if found.contains t.getString then
      throwError "guard_plan_lacks: the synthesized plan has a `{t.getString}` step: {found}"

-- The two guards are checks by design, which leave the goal as it is.
allow_unused_tactic Tamalean.Test.Reuse.Lemmas.guardPlanSteps
  Tamalean.Test.Reuse.Lemmas.guardPlanLacks

/-- Nonce secrecy, ready to be seeded. -/
def secrecy : ReusableLemma registry :=
  ReusableLemma.ofFullAttacker
    (show ModuloTheory.Holds registry.withDestructorConstructions _ from
      CertifiedProofs.nonce_secrecy)

/-- A leaked secret implies a reveal, from nonce secrecy alone. -/
theorem leak_needs_reveal :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify with [secrecy]

set_option maxHeartbeats 1000000 in
/-- Without the lemma, with the model's source tables alone, the search proves it too. -/
theorem leak_needs_reveal_raw :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify

/-- The same lemma, seeded by hand before the search takes over. -/
theorem leak_needs_reveal_interactive :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  refute_enter
  reuse [secrecy]
  certify_leaf

/-- The attacker learns a session's secret only through an earlier reveal of an honest agent:
Tamarin's `secrecy_KU` reuse lemma, stated on the knowledge action `KU`, and so against the
registry's attacker, over every trace. -/
theorem secrecy_KU :
    ModuloTheory.Holds registry (tamarinFormula
      All A B s #i #j. Secret(A, B, s) @ #i & KU(s) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify_all_traces

/-- **`secrecy_KU` restated over `K`**, against the full attacker: the attacker sends a session's
secret only after a reveal of an honest agent.  The restatement keeps what the lemma says about
the protocol: the consequent does not mention the time of the attacker's action, and the attacker
can send whatever he knows, so a trace in which he knows the secret extends to one in which he
sends it, with the same reveals.  What it does not keep is the `KU` guard, which the proofs below
that seed `secrecy_KU` are about. -/
theorem secrecy_K :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i := by
  certify

/-- `secrecy_KU`, ready to be seeded. -/
def secrecyKU : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds (show ModuloTheory.Holds registry _ from secrecy_KU)

/-- An initiator's nonce is known to the attacker only after a reveal of the initiator's key:
the reveal is ordered before the knowledge action `KU(n) @ #j`.  The origin of the action
(`solveAction`) puts the step that logs `KU(n)` at `#j` itself, so the reveal its sources find
before that step lies strictly before `#j`.  The same statement over every
`Secret` is false: the responder accepts whatever nonce arrives under its key, so an attacker
who knows a public name, then reveals the key and sends the name encrypted under it, makes the
responder claim as secret a name the attacker knew before any reveal.

On `KU`, so against the registry's attacker, as `secrecy_KU`; `secrecy_K_ordered`
(`Tamalean/Test/Textbook/DestructorConstructions/Frontend.lean`) is its restatement over `K`. -/
theorem secrecy_KU_ordered :
    ModuloTheory.Holds registry (tamarinFormula
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex #r. Reveal(I) @ #r & #r < #j) := by
  certify_all_traces

/-- Nonce secrecy from `secrecy_KU`: a guard of two actions, completed by logging `KU(s)`. -/
theorem nonce_secrecy_by_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKU]

/-! ## A lemma over the traces the criteria keep, reused over them

`secrecy_KU` also holds over the traces the criteria keep, where `certify` proves it, as Tamarin
reads a lemma about `KU`.  A lemma proved over them only holds on them
(`ReusableLemma.ofHoldsNonRedundant`, `ReusableLemma.HoldsOn`), so it is seeded only into a
refutation over them, written apart: `with_nonredundant` in `certify` and `certify_leaf`, and
`reuse_nonredundant`.  It proves nonce secrecy as `secrecy_KU` does.  `with`, which seeds lemmas
that hold on every trace, refuses it, and so does `certify_all_traces`, which refutes over every
trace. -/

/-- `secrecy_KU` over the traces the criteria keep. -/
theorem secrecy_KU_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry (tamarinFormula
      All A B s #i #j. Secret(A, B, s) @ #i & KU(s) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify

/-- `secrecy_KU` over the traces the criteria keep, ready to be seeded over them. -/
def secrecyKUNonRedundant : ReusableLemma registry :=
  ReusableLemma.ofHoldsNonRedundant secrecy_KU_nonRedundant

/-- **Nonce secrecy from `secrecy_KU` over the traces the criteria keep.** -/
theorem nonce_secrecy_by_nonRedundant_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with_nonredundant [secrecyKUNonRedundant]

/--
info: 'Tamalean.Test.Reuse.Lemmas.nonce_secrecy_by_nonRedundant_reuse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy_by_nonRedundant_reuse

/-- The same, by the step tactics: `reuse_nonredundant`, then `certify_leaf`. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  reuse_nonredundant [secrecyKUNonRedundant]
  certify_leaf

/-- **Both clauses at once**: a lemma over every trace (`with`) and one over the traces the
criteria keep (`with_nonredundant`).  `with_nonredundant` is a keyword, so the term of `with`
ends before it (it once read `[secrecy]` applied to two arguments). -/
theorem leak_needs_reveal_both_clauses :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify with [secrecy] with_nonredundant [secrecyKUNonRedundant]

/-- The same in `certify_leaf`, and after a `using` clause, whose term ends before it too. -/
example :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  refute_enter
  certify_leaf using [] with [secrecy] with_nonredundant [secrecyKUNonRedundant]

/-- `using`, then `with_nonredundant`, in `certify`. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify using [] with_nonredundant [secrecyKUNonRedundant]

/--
error: reuse: the lemma
  secrecyKUNonRedundant
holds only on the traces some redundancy criteria keep (`ReusableLemma.HoldsOn`), and `with` seeds lemmas that hold on every trace.  Seed it with `with_nonredundant` in `certify` or `certify_leaf`, or with `reuse_nonredundant`, which refute over the traces the criteria keep, or refine a table by its theorem (`source_table with [thm]`); `certify_all_traces`, which refutes over every trace, cannot use it, nor can a goal `refute_enter` entered over every trace.
-/
#guard_msgs in
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKUNonRedundant]

/--
error: reuse: the lemma
  secrecyKUNonRedundant
holds only on the traces some redundancy criteria keep
-/
#guard_msgs (substring := true) in
example : ModuloTheory.Holds registry (tamarinFormula
    All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j
      ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify_all_traces with [secrecyKUNonRedundant]

/-- A lemma that matches the antecedent is instantiated at once: the plan is the instance and
the opening of its consequence. -/
theorem running_implies_fresh_reuse :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify with [ReusableLemma.ofFullAttacker
    (show ModuloTheory.Holds registry.withDestructorConstructions _ from
      CertifiedProofs.running_implies_fresh)]

/-! ## Lemmas in `certify_leaf`

It takes a `with` clause as `certify` does. -/

/-- `certify_leaf` seeds the lemma into the leaf it closes. -/
example :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  refute_enter
  certify_leaf with [secrecy]

section DefaultSeeding

local instance : DefaultLemmas registry := ⟨[secrecyKU]⟩

/-- In a model that registers `secrecyKU` as a default lemma, a bare `certify` seeds it. -/
theorem nonce_secrecy_by_default : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

/-- And `certify_leaf` on a leaf, except a lemma the leaf already holds: after `reuse` it seeds
nothing more. -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  refute_enter
  reuse [secrecyKU]
  certify_leaf

end DefaultSeeding

/-! ## An ordered consequent over any honest agent

`secrecy_KU_ordered` over any honest agent of the session, as `secrecy_KU` states it, with
`secrecy_KU` seeded.  The search instantiates every guarded universal of the context, the lemma
and the negated consequent `∀X #r. ¬Reveal(X) @ #r ∨ ¬Honest(X) @ #i ∨ ¬(#r < #j)` alike, as
Tamarin's simplifier does.  The lemma's instance gives a reveal of an honest agent, but not its
order against `#j`; the `KU(n)` action does.  Its `n` is the initiator's fresh nonce, and the
search solves the `KU` of a fresh value with the action goals, before the protocol's premises
(Tamarin ranks such fresh-knows goals before every other `KU` goal): the origin of the logged
`KU(n)` (`solveAction`) finds the reveal of the session's key, ordered before `#j`,
and the instance of the negated consequent at that reveal closes the branch.  Solved after the
premises, as the other `KU` actions are, it came too late: the search chased the initiator's
received message first, into other sessions, and failed. -/

/-- `secrecy_KU_ordered` over any honest agent of the session, as `secrecy_KU` states it, and
against the registry's attacker as both are. -/
theorem secrecy_KU_ordered_honest :
    ModuloTheory.Holds registry (tamarinFormula
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j) := by
  certify_all_traces with [secrecyKU]

/-- The same lemma over non-redundant traces, where a goal is entered by hand, checked to solve
the `KU(n)` action by its origin (`solveAction`) and to use instances (`instantiate`).  The
lemma seeded there is one proved over every trace. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j) := by
  refute_enter
  reuse [secrecyKU]
  guard_plan_steps "solveAction" "instantiate"
  certify_leaf

/-! ## `KU` of a first-message ciphertext, and the responder's agreement from it -/

/-- The attacker knows a first-message ciphertext only if an initiator sent it, or if he knows
its key: coerced from the initiator's output, or constructed from the key.  The search closes it
through instances of the negated consequent's own universals, as Tamarin's `S_∀` does.

On `KU`, so against the registry's attacker.  Over `K` it would say that the attacker sends the
key, which is false (`first_message_KU_over_K_false`,
`Tamalean/Test/Textbook/DestructorConstructions/Frontend.lean`). -/
theorem first_message_KU :
    ModuloTheory.Holds registry (tamarinFormula
      All x k #i. KU(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. KU(k) @ #j)) := by
  certify_all_traces

/-- `first_message_KU`, ready to be seeded. -/
def firstMessageKU : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds (show ModuloTheory.Holds registry _ from first_message_KU)

/-- Non-injective agreement for the responder, with `first_message_KU` seeded. -/
theorem noninjective_agreement_B_by_reuse :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  certify with [firstMessageKU]

/-- The same proof, the lemma seeded by `reuse`: the sending step of the responder's received
first message and the `KU` the lemma's guard matches are there from the moment the responder's
node is added (the exploitation of its `In` premise). -/
example :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  refute_enter
  reuse [firstMessageKU]
  certify_leaf

#print axioms leak_needs_reveal
#print axioms leak_needs_reveal_interactive
#print axioms secrecy_KU
#print axioms secrecy_K
#print axioms nonce_secrecy_by_reuse
#print axioms leak_needs_reveal_both_clauses
#print axioms running_implies_fresh_reuse
#print axioms nonce_secrecy_by_default
#print axioms secrecy_KU_ordered
#print axioms secrecy_KU_ordered_honest
#print axioms first_message_KU
#print axioms noninjective_agreement_B_by_reuse

end Tamalean.Test.Reuse.Lemmas
