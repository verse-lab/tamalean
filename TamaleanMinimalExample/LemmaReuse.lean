import TamaleanMinimalExample.CertifiedProofs

/-!
# Reusing proved lemmas

`certify … with lemmas` seeds proved lemmas into the refutation, as Tamarin does with its
`[reuse]` lemmas, and the search treats them as Tamarin's simplifier does: at every node, before
any other move, it instantiates a lemma whose guard matches (`Reduction.instantiate`).  The guard
is every action of the lemma's antecedent, matched at once against the branch's observations,
also through the branch's equations; a reachable `KU t` counts too, once it is logged as the
action `KU t` it must have been (`Reduction.kuLog`).  The instance's consequence is then opened
(`openExistsMsg`, `openExistsFormula`), and a disjunction that genuinely branches waits until
the protocol moves are done.

* Nonce secrecy proves a corollary with no sources at all: `certify using []` alone fails on the
  first attacker fact (`KU(senc(pair($1, ?2), ?7))` has no source); with the lemma the plan has
  four steps.
* `secrecy_KU`, whose guard is two actions (`Secret(A, B, s) @ #i & KU(s) @ #j`), proves nonce
  secrecy itself in seven steps (the search without it takes 88): the branch's `K(s)` becomes a
  logged `KU(s)`, which completes the guard.  `secrecy_KU` is itself found by the search: its
  antecedent's logged `KU(s)` is solved through the sources of the reachable `KU(s)`
  (`Reduction.kuFact`), as Tamarin solves a `KU` action.  That fact is recorded right after the
  action, with no step between them, so a consequent ordered against the action's time is in
  reach too (`secrecy_KU_ordered`).
* `check?`, `check!` and `refute!` take a `with` clause as `certify` does.
* A model can register lemmas that every bare `certify` or `check?` seeds (`DefaultLemmas`).
-/

namespace TamaleanMinimalExample.LemmaReuse

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.Refutation.Interactive
open TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.RefutationPlans

/-- Nonce secrecy, ready to be seeded. -/
def secrecy : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds
    (show ModuloTheory.Holds registry _ from CertifiedProofs.nonce_secrecy)

set_option maxRecDepth 8000 in
/-- A leaked secret implies a reveal, from nonce secrecy alone. -/
theorem leak_needs_reveal :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  certify using [] with [secrecy]

set_option maxRecDepth 8000 in
/-- The same lemma, seeded by hand before the search takes over. -/
theorem leak_needs_reveal_interactive :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  refute_enter using []
  reuse [secrecy]
  certify_leaf using []

set_option maxRecDepth 8000 in
/-- The attacker learns a session's secret only through an earlier reveal of an honest agent:
Tamarin's `secrecy_KU` reuse lemma, stated on the knowledge action `KU`. -/
theorem secrecy_KU :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & KU(s) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i := by
  certify

/-- `secrecy_KU`, ready to be seeded. -/
def secrecyKU : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds (show ModuloTheory.Holds registry _ from secrecy_KU)

set_option maxRecDepth 8000 in
/-- An initiator's nonce is known to the attacker only after a reveal of the initiator's key:
the reveal is ordered before the knowledge action `KU(n) @ #j`.  `kuFact` records that the
reachable `KU(n)` it solves is right after `#j`, with no step between them, so the reveal its
sources find before that fact lies strictly before `#j`.  The same statement over every
`Secret` is false: the responder accepts whatever nonce arrives under its key, so an attacker
who knows a public name, then reveals the key and sends the name encrypted under it, makes the
responder claim as secret a name the attacker knew before any reveal. -/
theorem secrecy_KU_ordered :
    tamarinProperty
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex #r. Reveal(I) @ #r & #r < #j := by
  certify

set_option maxRecDepth 8000 in
/-- Nonce secrecy from `secrecy_KU`: a guard of two actions, completed by logging `KU(s)`. -/
theorem nonce_secrecy_by_reuse : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify with [secrecyKU]

set_option maxRecDepth 8000 in
/-- A lemma that matches the antecedent is instantiated at once: the plan is the instance and
the opening of its consequence. -/
theorem running_implies_fresh_reuse :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify with [ReusableLemma.ofModuloHolds
    (show ModuloTheory.Holds registry _ from CertifiedProofs.running_implies_fresh)]

/-! ## Lemmas in `check?`, `check!` and `refute!`

They take a `with` clause as `certify` does. -/

set_option maxRecDepth 8000 in
/-- `check?` seeds the lemma and runs the search in the kernel; without the lemma the search has
no source for the attacker's knowledge. -/
theorem leak_needs_reveal_check :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  fail_if_success check? using []
  check? using [] with [secrecy]

set_option maxRecDepth 8000 in
/-- `check!` seeds it too (its plan is accepted by compiled code, which adds the compiler's
axiom). -/
example : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check! with [secrecyKU]

set_option maxRecDepth 8000 in
/-- `refute!` seeds the lemma into the leaf it closes. -/
example :
    tamarinProperty
      All A B s #i #j. Secret(A, B, s) @ #i & K(s) @ #j ==> Ex X #r. Reveal(X) @ #r := by
  refute_enter using []
  refute! using [] with [secrecy]

section DefaultSeeding

local instance : DefaultLemmas registry := ⟨[secrecyKU]⟩

set_option maxRecDepth 8000 in
/-- In a model that registers `secrecyKU` as a default lemma, a bare `certify` seeds it. -/
theorem nonce_secrecy_by_default : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  certify

set_option maxRecDepth 8000 in
/-- So does a bare `check?`, whose search runs in the kernel. -/
theorem nonce_secrecy_by_default_check : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check?

end DefaultSeeding

/-! ## A lemma the first pass cannot use

`certify` runs the search with the lemmas seeded; when that fails, it runs it again with only the
instances that do not branch and the ranking of the search without lemmas, and then without any
lemma (`synthPlanData`).  The consequent of `secrecy_KU_ordered` over any honest agent of the
session needs all of this.

* Without lemmas the search has no step for the negated consequent
  `∀X #r. ¬Reveal(X) @ #r ∨ ¬Honest(X) @ #i ∨ ¬(#r < #j)`, whose shape none of the leaf closers
  covers: it wanders into the responder's session and stops at the attacker building
  `senc(<'1', n>, k)`, where `KU(<'1', n>)` has no source.
* With `secrecy_KU` seeded the search instantiates every guarded universal of the context, the
  negated consequent included, as Tamarin's simplifier does.  The first pass also ranks the moves
  as it does with lemmas (`kuDiscipline`): origins on `KU` after the protocol's moves.  So it
  chases the initiator's received message before the `KU(n)` action, and stops at the same
  missing source.
* The second pass solves `KU(n)` before the protocol's moves; its sources find the reveal of the
  session's key, ordered before `#j` by `kuFact`'s adjacency, and the instance of the negated
  consequent at that reveal closes the branch.
-/

set_option maxRecDepth 8000 in
/-- `secrecy_KU_ordered` over any honest agent of the session, as `secrecy_KU` states it. -/
theorem secrecy_KU_ordered_honest :
    tamarinProperty
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j := by
  certify with [secrecyKU]

section Passes

open Lean Elab Tactic Meta Refutation.Search

/-- Whether each of `synthPlanData`'s passes finds a plan for a context: the search with the
lemmas, with only their instances that do not branch, and without them. -/
def passesFindingPlan {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (fuel : Nat) (ctx : Ctx Sig) : List Bool :=
  [({} : Memo Sig), { cautious := true }, { saturate := false }].map fun memo =>
    (goGreedyMin registry refs fuel ctx memo).isOk

private unsafe def evalBoolsImpl (e : Expr) : MetaM (List Bool) :=
  evalExpr (List Bool) (mkApp (mkConst ``List [.zero]) (mkConst ``Bool)) e

@[implemented_by evalBoolsImpl]
private opaque evalBools (e : Expr) : MetaM (List Bool)

/-- `passes? with lemmas` reports which of `synthPlanData`'s passes find a plan for the property
goal with the lemmas seeded, as `certify … with lemmas` seeds them (default sources, `certify`'s
fuel).  The goal is left as it was. -/
elab "passes? " "with " ls:term : tactic => do
  let saved ← saveState
  refuteEnterCore none
  seedWithClause (some ls.raw)
  let g ← getMainGoal
  let found ← g.withContext do
    let (_, registry, _, ctx) ← parseInteractiveGoal g
    let refs ← elabRefs registry none
    evalBools (← mkAppM ``passesFindingPlan #[registry, refs, mkNatLit 26, ctx])
  saved.restore
  logInfo m!"passes finding a plan: {found}"

-- The first pass fails, the second finds the plan, and the third, without the lemma, fails.
-- (`passes?` only reports, so the unused-tactic linter is off.)
set_option linter.unusedTactic false in
set_option maxRecDepth 8000 in
/-- info: passes finding a plan: [false, true, false] -/
#guard_msgs in
example :
    tamarinProperty
      All I R n #i #j. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & KU(n) @ #j
        ==> Ex X #r. Reveal(X) @ #r & Honest(X) @ #i & #r < #j := by
  passes? with [secrecyKU]
  exact secrecy_KU_ordered_honest

end Passes

#print axioms leak_needs_reveal
#print axioms leak_needs_reveal_interactive
#print axioms secrecy_KU
#print axioms nonce_secrecy_by_reuse
#print axioms running_implies_fresh_reuse
#print axioms nonce_secrecy_by_default
#print axioms secrecy_KU_ordered
#print axioms leak_needs_reveal_check
#print axioms nonce_secrecy_by_default_check
#print axioms secrecy_KU_ordered_honest

end TamaleanMinimalExample.LemmaReuse
