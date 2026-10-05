import Tamalean.Test.Reuse.Lemmas
import Tamalean.Test.Frontend.Builtins
import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Core.Proof.Checker.RedundancyBuiltin

/-!
# The pairing criterion end to end

Every generated model declares the built-in redundancy criteria (`Builtin.criteria`): pairing,
Tamarin's normal-form condition N2, for implicit pairing's `pair` — no `coerce` step concludes
`KU(<a, b>)`, since the attacker can take the pair apart and rebuild it.  MinimalPSK has no
equational builtin, so its criteria also let the checker split a logged `KU(<a, b>)` into
`KU(a)` and `KU(b)` at earlier slots (`Reduction.kuImplicit`), and the search does so eagerly,
as Tamarin's `insertAction` does.

What is checked here:

* the model's criteria: pairing with the pattern `illegalCoerce` (then fresh names, with
  `kdFresh`: `FreshNames`; the merges, `Merges`; and deconstruction before construction,
  `DeconstructionFirst`), and the checker's evidence the model registers for them, eager
  splitting of `pair`;
* which other models split eagerly: those whose normalizer brings no argument-wise head to the
  root (`GTheory.KeepsArgwiseRoots`), over multiset union or a ground equation; those over
  Diffie-Hellman or xor, where a construction can cancel to a pair, through normal construction
  (`NormalConstruction`); and `KU(<'1', x>) ⇒ KU(x)` over a multiset model's and a
  ground-equation model's non-redundant traces, by `certify`;
* the elimination on a concrete trace, by `decide`: an attacker who decrypts an initiator's first
  message after a reveal and coerces the pair `<'1', ~n>` has the `coerce` replaced by the
  projections, the components' coercions and `ku_pair`; the result replays, has the same labels
  once `KU` actions and silent steps are dropped, and coerces no pair (the model's fresh names
  then construct the component `'1'` instead of projecting and coercing it);
* the branch of eager splitting, by `decide`: the checker over non-redundant traces adds the
  components' `KU` before the pair's, the checker over every trace rejects the reduction, and so
  do criteria without the evidence;
* the forbidden pattern closing a leaf that names a coerced pair;
* `KU(<'1', x>) @ #i ⇒ ∃ #j. KU(x) @ #j`, false over every trace (`certify` must fail on it), proved by
  `certify` as an explicit statement over non-redundant traces, in one split; stated over every
  trace it still fails, and the failure says how to state Tamarin's reading;
* the proofs' axioms.
-/

namespace Tamalean.Test.Redundancy.Pairing

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Test.Reuse.Lemmas

private abbrev S := protocolSig

/-! ## The model's criteria -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The checker's evidence for them, which the model registers: eager splitting of `pair`, with
its arity… -/
example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] := by decide

/-- …and the forbidden pattern `illegalCoerce`, then fresh names' `kdFresh` (`FreshNames`). -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh"] := rfl

/-- The traces they keep: those without a coerced pair, without a deconstructed message without a
fresh name, with the merges (`Merges`), and with deconstruction before construction
(`DeconstructionFirst`). -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      ((((True ∧ StepLocal (NoTransparentCoerce registry [registryPairingHead]) dt) ∧
        freshNamesCriterion dt) ∧ MergedBy GFact.isKU dt) ∧ MergedBy GFact.isKD dt) ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead]) dt := Iff.rfl

/-! ## Which models split eagerly -/

/-- A multiset model has pairing, and eager splitting: its normalizer keeps the head of every
constructor (AC union keeps `+` at the root), so it brings no pair to the root of another
construction… -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbMset.registry)) =
      [(.pair, 2)] := by decide

/-- …whose theory passes the decidable side condition: every constructor is argument-wise or
keeps its head (`RTheory.rootsKeptB`)… -/
example : Tamalean.Test.Frontend.Builtins.FbMset.rtheory.rootsKeptB = true := by decide +kernel

/-- …and a model with a ground equation, `verify(sign(m, k), pk(k)) = true`, whose ground head
`verify` normalizes to itself or to the constant `true` (`RTheory.withGround_keepsArgwiseRoots`). -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.GroundEquations.GrPair.registry)) =
      [(.pair, 2)] := by decide

/-- A Diffie-Hellman model fails the side condition: under its equations a construction can
cancel to a pair, `(<a, b>^x)^(x⁻¹) = <a, b>`.  The same holds over xor, where
`(<a, b> ⊕ c) ⊕ c = <a, b>`. -/
example : Tamalean.Test.Frontend.Builtins.FbDHG.rtheory.rootsKeptB = false := by decide +kernel

example : Tamalean.Test.Frontend.Builtins.FbXor.rtheory.rootsKeptB = false := by decide +kernel

/-- Such models split eagerly all the same, through normal construction, which comes before
pairing among their criteria and rules out the constructions that cancel to a pair
(`NormalConstruction`). -/
example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbDHG.registry)) =
      [(.pair, 2)] := by
  decide

example : ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := Tamalean.Test.Frontend.Builtins.FbXor.registry)) =
      [(.pair, 2)] := by
  decide

/-! ## The elimination on a concrete trace -/

private def A : Term := .const "A"
private def B : Term := .const "B"
private def psk : Term := .fresh 0
private def sid : Term := .fresh 1
private def n : Term := .fresh 2
private def one : Term := .const "1"

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List Term) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- An initiator sends `senc(<'1', ~n>, ~psk)`; the key is revealed; the attacker decrypts the
message and coerces the pair it holds by deconstruction to construction knowledge, then sends
it. -/
private def coercedPair : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [psk]),
   (registerPsk, vals [psk, A, B]),
   (AttackerRules.fr S, vals [sid]),
   (initA, vals [sid, A, B, psk]),
   (AttackerRules.fr S, vals [n]),
   (i1Send, vals [A, sid, B, psk, n]),
   (revealPsk, vals [A, B, psk]),
   (AttackerRules.irecv S, vals [psk]),
   (AttackerRules.coerce S, vals [psk]),
   (AttackerRules.irecv S, vals [sencT (pairT one n) psk]),
   (AttackerRules.kdApply S sdecAxiom, vals [pairT one n, psk]),
   (AttackerRules.coerce S, vals [pairT one n]),
   (AttackerRules.isend S, vals [pairT one n])]

private def dt : GDetailedTrace S := registry.traceOf coercedPair

/-- The run is a run of MinimalPSK… -/
example : (registry.replay coercedPair).isSome = true := by decide

/-- …with one coerced pair. -/
example : dt.map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "coerce", "isend"] := by decide

/-- **The pairing elimination replaces the coerced pair** by its projections, the components'
coercions and `ku_pair`, and keeps every other step… -/
example : (pairingEliminate registry [registryPairingHead] dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "kd_fst", "coerce", "kd_snd", "coerce", "ku_pair", "isend"] := by
  decide

/-- …and the model's fresh names, which come next, construct the public `'1'` instead of
projecting and coercing it: -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "registerPsk", "fr", "initA", "fr", "i1Send", "revealPsk", "irecv", "coerce",
      "irecv", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair", "isend"] := by
  decide

/-- …which still replay… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by decide

/-- …with the same labels once `KU` actions and silent steps are dropped (the `K` of the sent
pair among them)… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide

/-- …and coerce no pair, where the input coerces one. -/
example : (dt.filter (transparentCoerce registry [registryPairingHead])).length = 1 := by
  decide

example :
    ((criteria.eliminate dt).filter (transparentCoerce registry [registryPairingHead])).length =
      0 := by
  decide

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## The branch of eager splitting -/

private def pairPat : S.GTermPattern := .func .pair [.concrete one, .metaVar ⟨0⟩]

/-- A logged `KU(<'1', ?0>)` at `#0`. -/
private def splitCtx : Ctx S := [Constraint.observed (.KU pairPat) ⟨0⟩]

/-- **Over non-redundant traces the pair splits** into its components' `KU`, logged at fresh
slots before it: one branch. -/
example : checkReductionR registry [] criteria.checkerData splitCtx (.kuImplicit pairPat ⟨0⟩) =
    some [[Constraint.observed (.KU (.concrete one)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ splitCtx] :=
  rfl

/-- The checker over every trace rejects the reduction… -/
example : checkReduction registry [] splitCtx (.kuImplicit pairPat ⟨0⟩) = none := rfl

/-- …and so does the checker over the traces of criteria without the evidence. -/
example : checkReductionR registry [] (RedundancyCriteria.none (registry := registry)).checkerData
    splitCtx (.kuImplicit pairPat ⟨0⟩) = none := rfl

/-- A `KU` that is not logged in the context does not split. -/
example : checkReductionR registry [] criteria.checkerData [] (.kuImplicit pairPat ⟨0⟩) = none :=
  rfl

/-- The reduction is one that needs non-redundant traces. -/
example : (Plan.reduce (.kuImplicit pairPat ⟨0⟩) [] : Plan S).needsNonRedundant = true := rfl

/-! ## The forbidden pattern -/

/-- A leaf naming a `coerce` step that concludes `KU(<'1', ?0>)`. -/
private def coerceCtx : Ctx S :=
  [.ruleAt (AttackerRules.coerce S) ⟨0⟩, .conclusionAt (.KU pairPat) ⟨0⟩]

/-- The checker over every trace cannot close it… -/
example : checkPlan registry [] coerceCtx (.close .contra) = false := by decide

/-- …the checker over non-redundant traces can, by `illegalCoerce`. -/
example : checkPlanR registry [] criteria.checkerData coerceCtx (.close .contra) = true := by
  decide

theorem coerceCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coerceCtx :=
  checkPlanR_sound registry [] (fun _ h => nomatch h) criteria hv hn (.close .contra) coerceCtx
    (by decide)

/-! ## A lemma on `KU`, in Tamarin's reading -/

set_option maxRecDepth 8000 in
/-- **`KU(<'1', x>) ⇒ KU(x)` over non-redundant traces**: Tamarin's reading of the lemma, where no
pair is coerced.  `certify` splits the logged pair into its components' `KU`, and the component's
`KU(x)` contradicts the negated consequent: a plan of one step.  Over every trace the same
lemma is false (the `example` below). -/
theorem ku_pair_component :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-- **Where Tamalean's semantics differ from Tamarin's.**  In Tamarin, the attacker knowing
`<'1', x>` means he knows `x`: a pair is never coerced from deconstruction knowledge (normal-form
condition N2), so the action `KU(<'1', x>)` is always preceded by `KU(x)`.  Tamalean's traces
are not restricted to normal form, and the property is false in them: after a reveal of the
key, the attacker decrypts an initiator's first message into `KD(<'1', ~n>)` and coerces that
to `KU(<'1', ~n>)` without ever logging `KU(~n)`.  So `certify` must fail on it. -/
example : True := by
  fail_if_success
    have : tamarinProperty
        All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j := by
      certify
  trivial

open Lean Elab Tactic in
/-- `guard_plan_exactly "t₁" … "tₙ"` fails unless the plan the search synthesizes at the current
refutation leaf has exactly the steps tagged `t₁`, …, `tₙ`, in pre-order. -/
elab (name := guardPlanExactly) "guard_plan_exactly " tags:str* : tactic => do
  let found ← leafPlanTags "guard_plan_exactly"
  unless found == tags.toList.map (·.getString) do
    throwError "guard_plan_exactly: the synthesized plan has the steps {found}"

-- A check by design, which leaves the goal as it is.
#allow_unused_tactic! Tamalean.Test.Redundancy.Pairing.guardPlanExactly

set_option maxRecDepth 8000 in
/-- The search's plan is the split, alone: the component's `KU` contradicts the negated
consequent, so its one branch closes at once. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  refute_enter
  guard_plan_exactly "kuImplicit"
  certify_leaf

/-- The same lemma with the order: the component is known strictly before the pair. -/
theorem ku_pair_component_before :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j & #j < #i) := by
  certify

set_option maxRecDepth 8000 in
/-- The same lemma over a multiset model's non-redundant traces, by the same one split. -/
theorem mset_ku_pair_component :
    ModuloTheory.HoldsNonRedundant Tamalean.Test.Frontend.Builtins.FbMset.registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

set_option maxRecDepth 8000 in
/-- …and over a ground-equation model's. -/
theorem ground_ku_pair_component :
    ModuloTheory.HoldsNonRedundant Tamalean.Test.Frontend.GroundEquations.GrPair.registry
      (tamarinFormula All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j) := by
  certify

/-!
Over every trace the lemma still fails, and the failure says why the bridge does not apply (the
lemma mentions `KU`) and how to state Tamarin's reading.  The note is decided from the statement:
no second search runs for it.  (`DeadEnds` pins the whole report, with why its leaf gives no
attack trace.)
-/

/--
error: certify: the chase bound withholds Fr(~?0) at #6: facts of its shape were chased 2 times on this path already (chaseBound = 2)
  needed by i1Send at #6
note: the search ran over all traces, because the bridge to non-redundant traces does not apply: the lemma mentions `KU`.  Tamarin reads such a lemma over its normal dependency graphs, where it may hold although it fails over all traces.  To prove that reading, state the theorem as `ModuloTheory.HoldsNonRedundant registry (tamarinFormula …)`; or restate the lemma without `KU`, e.g. with `K`, the action logged when the attacker sends a message.
-/
#guard_msgs (substring := true) in
set_option maxRecDepth 8000 in
example : tamarinProperty All x #i. KU(⟨"1", x⟩) @ #i ==> Ex #j. KU(x) @ #j := by
  certify

/-! ## Which proofs go through non-redundant traces -/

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

run_meta do
  let consts ← proofConstants ``ku_pair_component
  for c in [``checkPlanR_sound, ``Reduction.kuImplicit] do
    unless consts.contains c do throwError "the proof of ku_pair_component does not mention {c}"

-- Lean's axioms only.
run_meta do
  for thm in [``ku_pair_component, ``ku_pair_component_before, ``eliminate_dt, ``dt_valid,
      ``coerceCtx_not_realized, ``mset_ku_pair_component, ``ground_ku_pair_component,
      ``Tamalean.Core.RTheory.keepsArgwiseRoots, ``Tamalean.Core.RTheory.withGround_keepsArgwiseRoots,
      ``Tamalean.Core.GTheory.keepsArgwiseRoots_of_constructorStructural,
      ``Tamalean.Core.pairingEliminate_valid, ``Tamalean.Core.pairingEliminate_criterion,
      ``Tamalean.Core.kuFreeLabels_pairingEliminate, ``Tamalean.Core.deriveKU_runs,
      ``Tamalean.Core.transparentSplit, ``Tamalean.Core.Builtin.nonRedundant_iff,
      ``Tamalean.Core.Refutation.Checker.checkKuImplicitReduction_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkPlanR_sound] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms ku_pair_component
#print axioms Tamalean.Core.pairingEliminate_valid
#print axioms Tamalean.Core.transparentSplit
#print axioms Tamalean.Core.RTheory.keepsArgwiseRoots
#print axioms Tamalean.Core.RTheory.withGround_keepsArgwiseRoots
#print axioms mset_ku_pair_component

end Tamalean.Test.Redundancy.Pairing
