import Tamalean.Examples.Minimal.AnchoredIntegration
import Tamalean.Examples.DH.Certified
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Redundancy criteria and non-redundant traces

Every lemma is stated over every trace: `tamarinProperty`, a `.spthy` file, or a hand-written
`ModuloTheory.Holds`.  A model's redundancy criteria rule out attacker derivations for which an
equivalent derivation remains, and the tactics may refute a bridgeable lemma over the traces the
criteria keep.  A lemma that mentions `KU` may be stated by hand over them, as a fallback, to
prove it in Tamarin's exact reading: `ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`.
Every generated model has the built-in criteria (`Builtin.criteria`): pairing and the merges, whose
eliminations change traces (`Tamalean.Examples.Minimal.Pairing`, `Tamalean.Examples.Minimal.Merges`),
and, for a model without an equational builtin, fresh names and deconstruction before
construction (`Tamalean.Examples.Minimal.FreshNames`, `Tamalean.Examples.Minimal.DeconstructionFirst`).

What is checked here:

* the bridge's side condition (`TraceFormula.bridgeableB`: no `KU` action, time-guarded,
  closed), decided by `decide`;
* every generated model has a `HasRedundancyCriteria` instance, the Diffie-Hellman one included;
* statements over non-redundant traces proved by `certify`, for the model's criteria and for
  explicit ones;
* a criterion supplied by the user: two `RedundancyStep`s composed by `extend`, each discharging
  the composition obligation, and a model declaring them as its criteria;
* the bridge for all criteria (`RedundancyCriteria.holds_iff`), in term mode, and crossed by the
  tactics for criteria whose elimination is the identity only propositionally
  (`Tamalean.Examples.Minimal.NoIEquality` has criteria whose elimination changes traces);
* how the tactics enter a goal: a bridgeable lemma over non-redundant traces when it is entered
  without a plan (`refute_enter`, which introduces `hnonredundant`), a lemma that mentions `KU`
  over every trace, even when the entry over non-redundant traces is asked for; and `certify`'s
  proof of a bridgeable lemma, whose plan uses no reduction that needs non-redundant traces, does
  not go through them at all.
-/

namespace Tamalean.Examples.Minimal.NonRedundantTraces

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK

private abbrev S := protocolSig

/-! ## The bridge's side condition -/

/-- Reachability: no `KU`, both time quantifiers guarded, closed. -/
example : (tamarinFormula All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j :
    TraceFormula S).bridgeableB = true := by decide

/-- A nested universal in the consequent is guarded by its own antecedent. -/
example : (tamarinFormula All I R n #i.
      Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i
        ==> All #ii. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #ii ==> #i = #ii :
    TraceFormula S).bridgeableB = true := by decide

/-- A `KU` atom anywhere keeps a formula off the bridge. -/
example : (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j :
    TraceFormula S).bridgeableB = false := by decide

example : (tamarinFormula All x #i. Reveal(x) @ #i ==> Ex #j. KU(x) @ #j :
    TraceFormula S).bridgeableB = false := by decide

private def reveal (x : Nat) : GActionPattern S := .ProtoAction .Reveal [.metaVar ⟨x⟩]
private def honest (x : Nat) : GActionPattern S := .ProtoAction .Honest [.metaVar ⟨x⟩]

/-- `∃ #i. ⊤` is not guarded, and neither is `∀ #i. ∀ #j. ¬ A @ #j`. -/
example : ((.exT ⟨0⟩ .tt : TraceFormula S).toNNF true).timeGuarded = false := by decide

example : ((.allT ⟨0⟩ (.allT ⟨1⟩ (.neg (.action (reveal 0) ⟨1⟩))) : TraceFormula S).toNNF
    true).timeGuarded = false := by decide

/-- A guard may sit under further quantifiers of its kind… -/
example : ((.exT ⟨0⟩ (.exM .msg ⟨0⟩ (.exT ⟨1⟩
    (.and (.action (reveal 0) ⟨1⟩) (.action (honest 0) ⟨0⟩)))) : TraceFormula S).toNNF
    true).timeGuarded = true := by decide

/-- …but not under a quantifier that binds its variable again. -/
example : ((.exT ⟨0⟩ (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).toNNF
    true).timeGuarded = false := by decide

/-- A negated existential is a universal, guarded by the negated action. -/
example : ((.neg (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).toNNF
    true).timeGuarded = true := by decide

/-- A free variable, time or message, keeps a formula off the bridge. -/
example : (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩) : TraceFormula S).bridgeableB = false := by decide

example : (.exM .msg ⟨0⟩ (.action (reveal 0) ⟨1⟩) : TraceFormula S).bridgeableB = false := by
  decide

example : (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (reveal 0) ⟨0⟩)) : TraceFormula S).bridgeableB =
    true := by decide

/-- A plan that splits no pair needs no non-redundant traces… -/
example : (Plan.reduce (.freshUnique (.metaVar ⟨0⟩)) [.close .contra] : Plan S).needsNonRedundant =
    false := rfl

/-- …one that does, needs them. -/
example : (Plan.reduce (.kuImplicit (.metaVar ⟨0⟩) ⟨0⟩) [.close .contra] : Plan S).needsNonRedundant =
    true := rfl

/-! ## Every generated model declares its criteria -/

/-- MinimalPSK's are the built-in ones, pairing, fresh names, the merges and deconstruction before
construction, whose elimination keeps the empty trace. -/
example : (HasRedundancyCriteria.criteria (registry := registry)).eliminate [] = [] := rfl

example : GDetailedTrace.kuFreeLabels ([] : GDetailedTrace S) = [] := rfl

-- The Diffie-Hellman model has criteria too: normal construction, pairing and the merges.
run_meta do
  let inst? ← Lean.Meta.synthInstance?
    (← Lean.Meta.mkAppM ``HasRedundancyCriteria #[Lean.mkConst ``Tamalean.Examples.DH.DH.registry])
  if inst?.isNone then throwError "the Diffie-Hellman model has no `HasRedundancyCriteria` instance"

/-! ## Statements over non-redundant traces -/

example {φ : TraceFormula S} (h : ModuloTheory.SatNonRedundant registry φ) :
    ModuloTheory.Sat registry φ :=
  ModuloTheory.sat_of_satNonRedundant h

/-- A witness becomes a non-redundant one through the bridge for all criteria. -/
example {φ : TraceFormula S} (hb : φ.bridgeableB = true) (h : ModuloTheory.Sat registry φ) :
    ModuloTheory.SatNonRedundant registry φ :=
  (ModuloTheory.sat_iff_satNonRedundant hb).mp h

/-- An attack on a bridgeable lemma is an attack on the model's non-redundant traces. -/
example {φ : TraceFormula S} (hb : φ.bridgeableB = true) (h : ¬ ModuloTheory.Holds registry φ) :
    ¬ ModuloTheory.HoldsNonRedundant registry φ :=
  (ModuloTheory.not_holds_iff_not_holdsNonRedundant hb).mp h

set_option maxRecDepth 8000 in
/-- A hand-written statement over the model's non-redundant traces. -/
theorem running_implies_fresh_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify

set_option maxRecDepth 8000 in
/-- A statement about `KU` over the model's non-redundant traces: the reading in which Tamarin
proves `first_message_payload`, once the model's criteria are Tamarin's conditions. -/
theorem first_message_payload_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x k #i. KU(senc(⟨"1", x⟩, k)) @ #i
        ==> (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) | (Ex #j. KU(x) @ #j)) := by
  certify

set_option maxRecDepth 8000 in
/-- Entered over non-redundant traces, the hypothesis `hnonredundant` is in scope. -/
theorem running_implies_fresh_nonRedundant_steps :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

/-! ## A criterion supplied by the user

Two criteria that every valid trace already meets, so that their elimination is the identity:
every step fires one of the registry's rules, and fresh names are generated at most once.  They
are not `True`, and the second is stated on top of the first, so its elimination must keep the
first (`preserves`): the composition obligation. -/

/-- Every step of a run fires one of the registry's rules. -/
private theorem steps_registered {s₀ s : GState S} {dt : GDetailedTrace S}
    (h : GSteps registry s₀ dt s) : ∀ st ∈ dt, st.lawfulRule ∈ registry.rules := by
  induction h with
  | refl => intro st hst; simp at hst
  | ext _ hlast ih =>
      intro st hst
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with hp | hp
      · exact ih st hp
      · subst hp; cases hlast; assumption

/-- The first criterion, on top of none. -/
def registeredStep :
    RedundancyStep registry (RedundancyCriteria.none : RedundancyCriteria registry).NonRedundant
    where
  criterion dt := ∀ st ∈ dt, st.lawfulRule ∈ registry.rules
  eliminate dt := dt
  valid _ hv _ := hv
  establishes _ hv _ := let ⟨_, hs⟩ := hv.1; steps_registered hs
  preserves _ _ h := h
  labels _ _ _ := rfl

/-- The criteria with the first criterion. -/
def registeredCriteria : RedundancyCriteria registry :=
  RedundancyCriteria.none.extend registeredStep

/-- The second criterion, on top of the first: its elimination must keep it. -/
def freshStep : RedundancyStep registry registeredCriteria.NonRedundant where
  criterion dt := dt.FreshUnique
  eliminate dt := dt
  valid _ hv _ := hv
  establishes _ hv _ := hv.2
  preserves _ _ h := h
  labels _ _ _ := rfl

/-- The user's criteria. -/
def userCriteria : RedundancyCriteria registry := registeredCriteria.extend freshStep

/-- The criteria the user declared: the steps are registered, and fresh names are unique. -/
example (dt : GDetailedTrace S) :
    userCriteria.NonRedundant dt ↔
      (True ∧ ∀ st ∈ dt, st.lawfulRule ∈ registry.rules) ∧ dt.FreshUnique := Iff.rfl

set_option maxRecDepth 8000 in
/-- A statement over the user's criteria, by `certify`. -/
theorem register_fresh_unique_user :
    (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S)
      |>.HoldsNonRedundant registry userCriteria := by
  certify

set_option maxRecDepth 8000 in
/-- The same, entered over the traces the user's criteria keep: the checker over them takes the
criteria. -/
theorem register_fresh_unique_user_steps :
    (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S)
      |>.HoldsNonRedundant registry userCriteria := by
  refute_enter
  have _hn : userCriteria.NonRedundant _ := hnonredundant
  certify_leaf

/-- Back over every trace, through the bridge: the user's elimination changes no trace. -/
example : (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S).Holds
    registry :=
  (userCriteria.holds_iff_of_eliminate_id fun _ => rfl).mpr register_fresh_unique_user_steps

/-- The same through the bridge for all criteria, which takes the side condition instead. -/
example : (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j : TraceFormula S).Holds
    registry :=
  (userCriteria.holds_iff (by decide)).mpr register_fresh_unique_user_steps

section Declared

/-- A model that declares the user's criteria as its own: here MinimalPSK, locally. -/
local instance (priority := high) userDeclared : HasRedundancyCriteria registry :=
  ⟨userCriteria⟩

/-- A statement over the model's non-redundant traces now refers to the user's criteria. -/
example (φ : TraceFormula S) :
    ModuloTheory.HoldsNonRedundant registry φ ↔ φ.HoldsNonRedundant registry userCriteria :=
  Iff.rfl

set_option maxRecDepth 8000 in
/-- A bridgeable lemma, entered without a plan: over the traces the declared criteria keep. -/
theorem register_fresh_unique_declared :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  refute_enter
  have _hn : userCriteria.NonRedundant _ := hnonredundant
  certify_leaf

end Declared

/-! ### Criteria whose elimination is the identity only propositionally

`dt ++ []` is `dt`, but not by `rfl`.  The bridge is proved for all criteria, so a lemma over
every trace is entered over the non-redundant traces all the same, as a statement over them is. -/

/-- A criterion whose elimination appends nothing. -/
def appendNilStep :
    RedundancyStep registry (RedundancyCriteria.none : RedundancyCriteria registry).NonRedundant
    where
  criterion _ := True
  eliminate dt := dt ++ []
  valid dt hv _ := by simpa using hv
  establishes _ _ _ := trivial
  preserves _ _ _ := trivial
  labels dt _ _ := by simp

/-- The criteria with it. -/
def appendNilCriteria : RedundancyCriteria registry := RedundancyCriteria.none.extend appendNilStep

section AppendNil

local instance (priority := high) appendNilDeclared : HasRedundancyCriteria registry :=
  ⟨appendNilCriteria⟩

set_option maxRecDepth 8000 in
/-- The bridge applies: the lemma is refuted over the non-redundant traces. -/
theorem running_implies_fresh_appendNil :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  have _hn : appendNilCriteria.NonRedundant _ := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
/-- A statement over the model's non-redundant traces needs no bridge: it is entered over them. -/
theorem running_implies_fresh_appendNil_explicit :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  refute_enter
  have _hn : appendNilCriteria.NonRedundant _ := hnonredundant
  certify_leaf

end AppendNil

/-! ## How the tactics enter a lemma over every trace -/

set_option maxRecDepth 8000 in
/-- A bridgeable lemma, by `certify`: its plan uses no reduction that needs non-redundant traces,
so the proof is made over every trace. -/
theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify

set_option maxRecDepth 8000 in
/-- The same lemma entered without a plan: over non-redundant traces, through the bridge. -/
theorem running_implies_fresh_bridged :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
/-- The same with the bridge switched off: over every trace. -/
theorem running_implies_fresh_unbridged :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  set_option tamalean.redundancyBridge false in
  refute_enter
  fail_if_success have := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
/-- A lemma that mentions `KU` is never bridged: it is refuted over every trace, as before. -/
theorem first_payload_pair :
    tamarinProperty
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  refute_enter
  fail_if_success have := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
theorem first_payload_pair_certify :
    tamarinProperty
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  certify

set_option maxHeartbeats 1000000 in
/-- A lemma of the Diffie-Hellman model, `ni_agreement_init` over its base model, entered without
a plan: over its non-redundant traces, through the bridge. -/
theorem dh_ni_agreement_init_bridged :
    ModuloTheory.Holds Tamalean.Examples.DH.DH.baseRegistry
      Tamalean.Examples.DH.Certified.niAgreementInitFormula := by
  refute_enter
  have _hn := hnonredundant
  certify_leaf

/-- Entry over non-redundant traces, asked for whatever the goal: the bridge's gate still
decides. -/
elab "refute_enter_over_nonredundant" : tactic =>
  refuteEnterCore none (mode? := some .nonRedundant)

set_option maxRecDepth 8000 in
/-- Asked for on a bridgeable lemma, the entry crosses the bridge. -/
example :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  refute_enter_over_nonredundant
  have _hn := hnonredundant
  certify_leaf

set_option maxRecDepth 8000 in
/-- Asked for on a lemma that mentions `KU`, or with the bridge switched off, it is refused. -/
example :
    tamarinProperty
      All x #i. KU(⟨"1", x⟩) @ #i
        ==> (Ex #j. KU(x) @ #j) | (Ex I R #j. Running("R", "I", ⟨⟨I, R⟩, x⟩) @ #j) := by
  fail_if_success refute_enter_over_nonredundant
  certify

set_option maxRecDepth 8000 in
example :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  set_option tamalean.redundancyBridge false in
  fail_if_success refute_enter_over_nonredundant
  certify

/-! ### Which proofs go through non-redundant traces

A proof goes through non-redundant traces exactly when it mentions
`RedundancyCriteria.NonRedundant`: the bridge and the checker over non-redundant traces do. -/

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

open Lean Meta in
/-- Fail unless the proof of `thm` mentions `c` exactly when `expected`. -/
private def expectMention (thm c : Name) (expected : Bool) : MetaM Unit := do
  let found := (← proofConstants thm).contains c
  unless found == expected do
    throwError "the proof of {thm} {if found then "mentions" else "does not mention"} {c}"

run_meta do
  let bridge := ``Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant
  -- `certify` proves a bridgeable lemma over every trace, `hnonredundant` never introduced
  expectMention ``running_implies_fresh ``RedundancyCriteria.NonRedundant false
  expectMention ``running_implies_fresh bridge false
  expectMention ``running_implies_fresh ``checkPlan_sound true
  -- entered without a plan, the same lemma goes through the bridge
  expectMention ``running_implies_fresh_bridged bridge true
  expectMention ``running_implies_fresh_bridged ``leavesClosedR_sound true
  expectMention ``dh_ni_agreement_init_bridged bridge true
  expectMention ``dh_ni_agreement_init_bridged ``leavesClosedR_sound true
  expectMention ``register_fresh_unique_declared bridge true
  expectMention ``register_fresh_unique_declared ``userCriteria true
  -- unless the bridge is switched off
  expectMention ``running_implies_fresh_unbridged ``RedundancyCriteria.NonRedundant false
  -- a `KU` lemma never does
  expectMention ``first_payload_pair ``RedundancyCriteria.NonRedundant false
  expectMention ``first_payload_pair_certify ``RedundancyCriteria.NonRedundant false
  -- a statement over non-redundant traces proved by a plan over every trace
  expectMention ``running_implies_fresh_nonRedundant ``TraceFormula.holdsNonRedundant_of_holds true
  expectMention ``running_implies_fresh_nonRedundant ``checkPlanR_sound false
  expectMention ``register_fresh_unique_user ``TraceFormula.holdsNonRedundant_of_holds true
  -- entered without a plan, over non-redundant traces
  expectMention ``running_implies_fresh_nonRedundant_steps ``leavesClosedR_sound true
  expectMention ``register_fresh_unique_user_steps ``leavesClosedR_sound true
  -- criteria whose elimination is the identity only propositionally: bridged all the same
  expectMention ``running_implies_fresh_appendNil bridge true
  expectMention ``running_implies_fresh_appendNil ``leavesClosedR_sound true
  expectMention ``running_implies_fresh_appendNil ``appendNilCriteria true
  expectMention ``running_implies_fresh_appendNil_explicit ``leavesClosedR_sound true
  expectMention ``running_implies_fresh_appendNil_explicit bridge false
  -- the identity bridge is no longer what the tactics cross
  expectMention ``running_implies_fresh_bridged
    ``Tamalean.Core.ModuloTheory.holds_iff_holdsNonRedundant_of_eliminate_id false

-- Lean's axioms only.
run_meta do
  for thm in [``running_implies_fresh_nonRedundant, ``first_message_payload_nonRedundant,
      ``running_implies_fresh_nonRedundant_steps, ``register_fresh_unique_user,
      ``register_fresh_unique_user_steps, ``register_fresh_unique_declared,
      ``running_implies_fresh, ``running_implies_fresh_bridged,
      ``running_implies_fresh_unbridged, ``first_payload_pair, ``first_payload_pair_certify,
      ``dh_ni_agreement_init_bridged, ``running_implies_fresh_appendNil,
      ``running_implies_fresh_appendNil_explicit] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms running_implies_fresh_nonRedundant
#print axioms first_message_payload_nonRedundant
#print axioms register_fresh_unique_user_steps
#print axioms register_fresh_unique_declared
#print axioms dh_ni_agreement_init_bridged

end Tamalean.Examples.Minimal.NonRedundantTraces
