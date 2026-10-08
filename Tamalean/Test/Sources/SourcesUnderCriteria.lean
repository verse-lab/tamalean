import Tamalean.Test.Redundancy.FreshNames

/-!
# A source certified only under the model's redundancy criteria

A source's certificate is over every valid trace (`SourceRefinement.Sound`), or over the traces a
model's redundancy criteria keep (`SourceRefinement.SoundOn criteria.NonRedundant`).  A source of
the second kind may leave out the cases the criteria rule out, and only the tactics that work
over non-redundant traces may use it.  What is checked here, in the model whose one rule sends
`h('c')` (`FreshNames`):

* the lemma `K(h('c')) @ #i ⇒ ∃ #j. KU('c') @ #j`, over non-redundant traces.  With the model's
  derived sources `certify` fails on it: they are sound over every trace, so `KU(h('c'))` has the
  case that the attacker received `h('c')`, which the fresh-names criterion rules out and nothing
  in the leaf contradicts;
* the source `hcByConstruction`: the attacker's knowledge of `h('c')` comes from its
  construction, from `KU('c')`.  Tamarin solves the `KU` goal by `c_h` alone.  Its certificate
  over the traces the model's criteria keep (`hcByConstruction_soundOn`), from the fresh-names
  criterion: a `coerce` of `KD(h('c'))` needs a step that concludes it;
* it is not sound over every trace (`hcByConstruction_not_sound`): on the trace where the
  attacker receives `h('c')` and coerces it, `KU(h('c'))` is in a state and `KU('c')` in none;
* what that keeps out: with the source, the plan checker over every trace accepts a refutation
  of a context that this trace realizes, whose one leaf Lean's context closes, and only the
  hypothesis of `checkLeafPlan_sound_all` stands between the check and a false theorem;
  `checkLeafPlan_sound` applies, with the certificate above;
* registered as the model's `DefaultSourcesUnderCriteria`, it is used by bare `certify`, which
  now proves the lemma, and by the step tactics; a `using` clause takes it too;
* `certify_all_traces` does not use it, and refuses it in a `using` clause, by name; the lemma is
  false over every trace, with a trace the kernel checks;
* a trace built from a leaf the source's case explains: the case's recorded derivation runs as
  any other, and the kernel checks the trace and the criteria on it;
* which theorems the proof goes through, and the axioms.
-/

namespace Tamalean.Test.Sources.SourcesUnderCriteria

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive Tamalean.Core.KnowledgeInvariant
open Tamalean.Test.Redundancy.FreshNames.FreshNamesModel

private abbrev S := protocolSig

/-- The model's criteria, as the frontend declares them: pairing, fresh names, the merges and
deconstruction before construction. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

private def c : S.GTerm := .const "c"
private def hc : S.GTerm := .func .h [c]
private def hcPat : S.GTermPattern := .func .h [.concrete c]

/-- `All #i. K(h('c')) @ #i ==> Ex #j. KU('c') @ #j`: the attacker who sends `h('c')` knows
`'c'`.  (A formula term: the property DSL asks for a message variable in the `All` prefix.) -/
private abbrev sentHc : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.K (.func .h [.concrete (.const "c")])) ⟨0⟩)
    (.exT ⟨1⟩ (.action (.KU (.concrete (.const "c"))) ⟨1⟩)))

/-! ## The lemma, with the sources certified over every trace

The model's derived sources are sound over every trace, so `KU(h('c'))` has two cases: the
attacker received `h('c')` from the protocol, or built it.  The first is what the fresh-names
criterion rules out, and the search over non-redundant traces has nothing to close it by: the
case names no `KD(h('c'))`, which the forbidden pattern `kdFresh` reads.  The trace built from
the leaf, a non-redundant one, builds `h('c')` from `'c'` and is no attack.  The report says
that the search is stuck: the negated lemma's universal is guarded by `KU`, which the solved
check does not decide, and the search has no move for it. -/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails
(formulas: (∀#1. ¬KU($c) @ #1) is guarded by `KU` or the built-in `Fresh`: the steps the trace's
construction adds log such actions, and the leaf does not record them)
  outside the fragment the solved check is designed for: the leaf has a universal guarded by `KU`
(or the built-in `Fresh`)
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the
formula: no step satisfies (∃#0. (K(h($c)) @ #0 ∧ (∀#1. ¬KU($c) @ #1)))
path from the goal (4 steps):
  1. K(h($c)) consumes KU(h($c)) from the state → KU(h($c)) at #0
  2. `origin K` — the step that emitted K(h($c)) → isend at #0
  3. `chase KU 1` — case-split the sources of KU(h($c)) → case 1 of 2: Out(h($c)) at #2
  4. `chase Out` — case-split the sources of Out(h($c)) → Publish at #3
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #3  Publish
    ⤷ before #2  [Out(h($c))]
■ #2  ?
    in state: Out(h($c))
    ⤷ before #0  [KU(h($c))]
■ #0  isend
    consumes: KU(h($c))
    actions:  K(h($c))
constraints: (∀#1. ¬KU($c) @ #1)
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide
<n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify

/-! ## The source -/

/-- The one case: `h('c')` was built by `ku_h`, from `KU('c')`. -/
def constructed : FactSourceCase S :=
  { description := "constructed", ingredientFacts := [.KU (.concrete c)],
    derivation := some .construct }

/-- The refined query of `KU(h('c'))`: `constructed`, in every context. -/
def hcRefined : RefinedSources registry (.KU hcPat) := ⟨fun _ => some [constructed]⟩

/-- **The attacker's knowledge of `h('c')` comes from its construction.** -/
def hcByConstruction : SourceRefinement registry where
  pattern := .KU hcPat
  sourcesFor _ := { registry.rawSources (.KU hcPat) with refined := some hcRefined }

/-! ## Its certificate over the traces the criteria keep -/

/-- `'c'` and `h('c')` are in normal form. -/
private theorem norm_c : registry.theory.normTerm c = c := by decide

private theorem norm_hc : registry.theory.normTerm hc = hc := by decide

/-- The queried fact, at any valuation: it has no variable. -/
private theorem hcPat_evalT (tv : S.TermValuation) :
    (GFactPattern.KU hcPat).evalT registry.theory tv = GFact.KU hc := by
  rw [evalT_KU]
  exact congrArg GFact.KU norm_hc

/-- **On a valid trace the model's criteria keep, `KU(h('c'))` was built by `ku_h`**: when it is
in a state, `KU('c')` is in an earlier one.  The step that concluded it is no `coerce`: that
would read `KD(h('c'))`, which a step concluded, and `h('c')` has no fresh name (the fresh-names
criterion).  It is neither `pub` nor `gen_fresh`, which conclude a name.  So it is a
construction, and of `h`: the normalizer brings no other head to the root. -/
theorem ku_c_before {dt : GDetailedTrace S} (htr : registry.DetailedTraces dt)
    (hn : criteria.NonRedundant dt) {i : Nat} {s : GState S}
    (hpre : GSteps registry initialState (dt.take i) s) (h : GFact.KU hc ∈ s) :
    ∃ p, p < i ∧ ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ GFact.KU c ∈ s₀ := by
  obtain ⟨axs, ps, thys, _unions, hs⟩ := registry_splitFacts.split
  have hfresh : freshNamesCriterion dt := (Builtin.nonRedundant_iff_order.mp hn).2.1
  obtain ⟨p, hp, hpi, hconcl, hrule, -⟩ := fact_origin hpre h
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨s₀, _s₁, hpre₀, htrans⟩ := hsteps.decompose hp
  have hth : (dt[p]'hp).theory = registry.theory := registry.step_theory ⟨_, hsteps⟩ hp
  refine ⟨p, hpi, s₀, hpre₀, ?_⟩
  rcases ku_producer hs hrule hconcl with hco | hpub | hgen | ⟨g, hnd, hku⟩
  · -- `coerce`: its premise `KD(h('c'))` was concluded by a step
    have heq : hc = coerceTerm (dt[p]'hp) := GFact.KU.inj ((coerce_mem_conclusion hco).mp hconcl)
    have hKD : GFact.KD hc ∈ s₀ := htrans.premise_avail _ (heq ▸ coerce_mem_premise hco)
    obtain ⟨q, hq, -, hcq, -, -⟩ := fact_origin hpre₀ hKD
    exact absurd (hfresh _ (List.getElem_mem hq) _ hcq) (by decide)
  · -- `pub`: a public name
    have := AttackerRules.pub_concludes_const hp hpub hconcl htrans.side
    simp [GTerm.IsConst, hc] at this
  · -- `gen_fresh`: a fresh name
    have hFr := AttackerRules.genFresh_consumes_fresh hp hgen hconcl
    have := reachable_Fr_isFresh registry registry_splitFacts.payload hpre₀
      (htrans.premise_avail _ (Multiset.mem_of_mem_filter hFr))
    simp [GTerm.IsFresh, hc] at this
  · -- a construction: `ku_h`, whose premise is `KU('c')`
    rw [GStep.conclusion, hku] at hconcl
    simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
      List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func, List.map_map,
      Function.comp_def, GTermPattern.eval_metaVar, hth] at hconcl
    obtain rfl : g = .h := registry_splitFacts.roots g hnd .h (by decide) _ [c] hconcl.symm
    rw [registry.theory.argwise_sound _ (by decide), show protocolSig.funArity Fun.h = 1 from rfl]
      at hconcl
    have harg : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = c := by
      simpa [hc] using hconcl.symm
    refine htrans.premise_avail _ ?_
    rw [GStep.mem_premise, hku]
    refine ⟨.KU (.metaVar ⟨0⟩), by decide, ?_⟩
    rw [evalT_KU, GTermPattern.eval_metaVar, hth, harg]

/-- **The certificate of `hcRefined` over the traces the model's criteria keep.** -/
theorem hcRefined_soundOn : hcRefined.SoundOn criteria.NonRedundant := by
  intro dt htr _ hn ctx cases hcases querySlot hknow hreal
  cases hcases
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨state, hpre, hKU⟩ := henv _ hknow
  refine ⟨constructed, List.mem_singleton_self _, ?_⟩
  refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv
    (slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])) ?_ rfl
  intro G hG
  simp only [constructed, List.mem_singleton] at hG
  subst G
  obtain ⟨p, hpi, s₀, hpre₀, hmem⟩ := ku_c_before htr hn hpre (hcPat_evalT tv ▸ hKU)
  refine ⟨p, hpi, s₀, hpre₀, ?_⟩
  rw [evalT_KU, registry.theory.normFact_eq]
  simpa [GFact.mapTerms, norm_c] using hmem

/-- **The certificate of `hcByConstruction` over the traces the model's criteria keep**: the raw
rules, which are sound over every trace, with the refined query. -/
theorem hcByConstruction_soundOn : hcByConstruction.SoundOn criteria.NonRedundant :=
  fun _ => (Sources.Sound.soundOn (registry.rawSources_sound _)).withRefined hcRefined_soundOn

/-! ## It is not sound over every trace -/

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals (ts : List S.GTerm) : S.TermValuation := fun id => ts.getD id.val (.const "undef")

/-- The protocol sends `h('c')`; the attacker receives it and coerces it: `KU(h('c'))` with no
`KU('c')`. -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(Publish, vals []),
   (AttackerRules.irecv S, vals [hc]),
   (AttackerRules.coerce S, vals [hc])]

private def dt : GDetailedTrace S := registry.traceOf received

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide), GDetailedTrace.freshUnique_of_occ (by decide)⟩

/-- `KU(h('c'))` in the state at `#0`. -/
private def knownCtx : Ctx S := [Constraint.factInState (.KU hcPat) ⟨0⟩]

/-- **`hcByConstruction` is not sound over every trace.**  On the trace above, a valid one,
`KU(h('c'))` is in the state after its three steps, and no step concludes `KU('c')`: the
source's one case is realized nowhere. -/
theorem hcByConstruction_not_sound : ¬ hcByConstruction.Sound := by
  intro h
  have hR : hcRefined.Sound := (h []).refined _ rfl
  have hreal : CtxRealized registry dt knownCtx := by
    obtain ⟨s, hs, hmem⟩ :=
      avail_after dt_valid.1 (j := 2) (by decide) (f := GFact.KU hc) (by decide)
    refine CtxRealized.of_trace dt_valid.1 (fun _ => .const "") (fun _ => 3) fun _ => ?_
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨s, hs, hcPat_evalT _ ▸ hmem⟩
  obtain ⟨sc, hsc, tv, iv, π, -, henv⟩ :=
    hR dt_valid.1 dt_valid.2 (ctx := knownCtx) rfl (querySlot := ⟨0⟩) (List.mem_singleton_self _)
      hreal
  obtain rfl := List.mem_singleton.mp hsc
  obtain ⟨state, hpre, hmem⟩ := henv (Constraint.factInState (.KU (.concrete c)) ⟨1⟩) (by decide)
  rw [evalT_KU, GTermPattern.eval_concrete, norm_c] at hmem
  obtain ⟨p, hp, -, hconcl, -, -⟩ := fact_origin hpre hmem
  have hno : ∀ k (hk : k < dt.length), GFact.KU c ∉ dt[k].conclusion := by decide
  exact hno p hp hconcl

/-! ## What the certificate keeps out

A plan check reads the sources as data, and no certificate: with `hcByConstruction` the plan
checker over every trace accepts a refutation of a context that a valid trace realizes, and Lean's
context closes its one leaf.  What keeps a false theorem out is the hypothesis of the checker's
soundness theorem: `checkLeafPlan_sound_all` takes the certificate over every trace, which this
source does not have, and `checkLeafPlan_sound` the certificate over the traces the criteria
keep, which it has. -/

/-- `KU(h('c'))` in the state at `#0`, and `KU('c')` logged nowhere. -/
private def refutedCtx : Ctx S :=
  [Constraint.factInState (.KU hcPat) ⟨0⟩,
    .formula (.allT ⟨1⟩ (.atom false (.action (.KU (.concrete c)) ⟨1⟩)))]

/-- Where `KU(h('c'))` came from, by the source's one case, whose `KU('c')` was logged: one
leaf. -/
private def refutation : LeafPlan S :=
  .reduce (.producer (.KU hcPat)) [.reduce (.kuLog (.concrete c) ⟨2⟩) [.leaf .lean]]

/-- The leaf: `KU('c')` logged at `#3`, before the state at `#2` that holds it, before the one at
`#0` that holds `KU(h('c'))`, and `KU('c')` logged nowhere. -/
private def refutedLeaf : Ctx S :=
  [.formula (.atom true (.action (.KU (.concrete c)) ⟨3⟩)),
    .formula (.atom true (.tLt ⟨3⟩ ⟨2⟩)),
    .factInState (.KU (.concrete c)) ⟨2⟩,
    .formula (.atom true (.tLt ⟨2⟩ ⟨0⟩)),
    .factInState (.KU hcPat) ⟨0⟩,
    .formula (.allT ⟨1⟩ (.atom false (.action (.KU (.concrete c)) ⟨1⟩)))]

/-- The plan checker over every trace accepts the plan against the source, with that leaf… -/
private theorem refutation_checks :
    checkLeafPlan registry [hcByConstruction]
      (RedundancyCriteria.none (registry := registry)).checkerData refutedCtx refutation =
      some [refutedLeaf] := by decide

/-- …which Lean's context closes, on every trace: a logged `KU('c')` against none logged… -/
private theorem refutedLeaf_not_realized (dt : GDetailedTrace S) :
    CtxRealized registry dt refutedLeaf → False := by
  grind_leaf

/-- …and the trace on which the attacker receives `h('c')` and coerces it realizes the context. -/
theorem refutedCtx_realized : CtxRealized registry dt refutedCtx := by
  obtain ⟨s, hs, hmem⟩ :=
    avail_after dt_valid.1 (j := 2) (by decide) (f := GFact.KU hc) (by decide)
  have hno : ∀ k (hk : k < dt.length), GAction.KU c ∉ dt[k].label := by decide
  refine CtxRealized.of_trace dt_valid.1 (fun _ => .const "") (fun _ => 3) fun _ => ?_
  intro x hx
  simp only [refutedCtx, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨s, hs, hcPat_evalT _ ▸ hmem⟩
  · intro k ⟨hk, hlab⟩
    rw [evalT_actKU, GTermPattern.eval_concrete, norm_c] at hlab
    exact hno k hk hlab

/-- So the hypothesis of `checkLeafPlan_sound_all` fails for it, as it must: the theorem would
refute a realized context. -/
example : ¬ ∀ r ∈ [hcByConstruction], r.Sound :=
  fun h => checkLeafPlan_sound_all registry [hcByConstruction] h dt_valid refutation refutedCtx
    [refutedLeaf] refutation_checks
    (by simp only [List.mem_singleton, forall_eq]; exact refutedLeaf_not_realized dt)
    refutedCtx_realized

/-- Over the traces the criteria keep, the same plan refutes the context, by
`checkLeafPlan_sound` with the source's certificate over them. -/
theorem refutedCtx_not_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt refutedCtx :=
  checkLeafPlan_sound registry [hcByConstruction] criteria
    (by simp only [List.mem_singleton, forall_eq]; exact hcByConstruction_soundOn) hv hn
    refutation refutedCtx [refutedLeaf] (by decide)
    (by simp only [List.mem_singleton, forall_eq]; exact refutedLeaf_not_realized dt)

/-! ## Registered, it is used over non-redundant traces

A model registers such sources as its `DefaultSourcesUnderCriteria`, with their certificate for
its criteria (`CertifiedSourcesOn`).  `certify` and the step tactics then resolve sources in them
first, and in the `DefaultSources` after them. -/

section Registered

local instance : DefaultSourcesUnderCriteria registry := ⟨[hcByConstruction]⟩

local instance : CertifiedSourcesOn criteria.NonRedundant [hcByConstruction] :=
  ⟨by simp only [List.mem_singleton, forall_eq]; exact hcByConstruction_soundOn⟩

open Lean Meta in
-- The default sources over non-redundant traces are the two lists, these first; over every
-- trace they are the `DefaultSources` alone.
run_meta do
  let reg := mkConst ``registry
  let nr ← defaultSources reg
  unless nr.isAppOfArity ``HAppend.hAppend 6
      && nr.getAppArgs[4]!.isAppOf ``DefaultSourcesUnderCriteria.sources
      && nr.getAppArgs[5]!.isAppOf ``DefaultSources.sources do
    throwError "the default sources over non-redundant traces are{indentExpr nr}"
  let every ← defaultSources reg (overEveryTrace := true)
  unless every.isAppOf ``DefaultSources.sources do
    throwError "the default sources over every trace are{indentExpr every}"

set_option maxRecDepth 8000 in
/-- **The attacker who sends `h('c')` knows `'c'`, over non-redundant traces**, by bare
`certify`: `KU(h('c'))` has the one case of `hcByConstruction`, and its `KU('c')`, once logged,
contradicts the negated consequent. -/
theorem sent_hc : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify

set_option maxRecDepth 8000 in
/-- The same by the step tactics, which use the same default sources: `chase KU` leaves the one
case. -/
theorem sent_hc_steps : ModuloTheory.HoldsNonRedundant registry sentHc := by
  refute_enter
  origin K
  chase KU
  chase

set_option maxRecDepth 8000 in
/-- A `using` clause takes sources of either certificate, also appended. -/
theorem sent_hc_using : ModuloTheory.HoldsNonRedundant registry sentHc := by
  certify using [hcByConstruction] ++ DefaultSources.sources

/-! ## Over every trace it is refused

Over every trace the lemma is false: the attacker receives `h('c')`, coerces it and sends it.
`certify_all_traces` proves a lemma over every trace, so it does not use the registered source,
and refuses it in a `using` clause, before any search: with it the search would close the lemma.
What stops a proof that slipped through is the statement of `checkLeafPlan_sound_all`, which
takes `∀ r ∈ refs, r.Sound`. -/

/-- **Over every trace the lemma is false**: the kernel checks the trace. -/
theorem sent_hc_fails : ¬ ModuloTheory.Holds registry sentHc := by
  witness Witness.ofNamed registry
    [("Publish", []), ("irecv", [hc]), ("coerce", [hc]), ("isend", [hc])]

set_option maxRecDepth 8000 in
/-- Without a `using` clause, `certify_all_traces` searches in the `DefaultSources`, and fails as
`certify` failed above. -/
example : True := by
  fail_if_success
    have : ModuloTheory.Holds registry sentHc := by
      certify_all_traces
  trivial

/--
error: certify_all_traces: these source refinements are certified only under the model's
redundancy criteria, that is, over its non-redundant traces (`CertifiedSourcesOn`):
  [hcByConstruction]
`certify_all_traces` proves a lemma over every trace, which takes sources certified over every
trace (`CertifiedSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces with `certify`.
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : ModuloTheory.Holds registry sentHc := by
  certify_all_traces using [hcByConstruction]

-- Of an appended list, the message names the part certified only under the criteria.
/--
error: certify_all_traces: these source refinements are certified only under the model's
redundancy criteria, that is, over its non-redundant traces (`CertifiedSourcesOn`):
  DefaultSourcesUnderCriteria.sources
`certify_all_traces` proves a lemma over every trace, which takes sources certified over every
trace (`CertifiedSources`): a case these sources leave out may be the one a redundant trace
takes.  Leave them out, or prove the lemma over non-redundant traces with `certify`.
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : ModuloTheory.Holds registry sentHc := by
  certify_all_traces using DefaultSourcesUnderCriteria.sources ++ DefaultSources.sources

/-! ## A trace built from a leaf the source explains

`certify` builds a trace from an open leaf by the derivation each source case records
(`SolvedForm.build`), which it reads from the sources the search ran with, whatever their
certificate.  The case of `hcByConstruction` records `construct`: the trace below builds
`h('c')` by `pub` and `ku_h`, with no `Publish`, which the case of the derived sources starts
from (the example after the section, without the registered source).  The kernel checks the
trace, and the model's criteria on it. -/

/-- `All #i. K(h('c')) @ #i ==> F`: the attacker never sends `h('c')`.  False. -/
private abbrev neverSent : TraceFormula S :=
  .allT ⟨0⟩ (.imp (.action (.K (.func .h [.concrete (.const "c")])) ⟨0⟩) .ff)

/--
error: certify: the search found an attack, and the kernel checked that it is a trace of the model
that violates the lemma's formula and passes the built-in redundancy criteria
(`Witness.nonRedundantB`).  The lemma, which is stated over non-redundant traces, is false if
these are the model's criteria: they are unless the model has an equational builtin or criteria of
its own
attack trace (3 steps; ~n is a fresh name, $c a public name):
  0. pub: [] --[KU($c)]-> [KU($c)]
  1. ku_h: [KU($c)] --[KU(h($c))]-> [KU(h($c))]
  2. isend: [KU(h($c))] --[K(h($c))]-> [In(h($c))]
-/
#guard_msgs in
set_option maxRecDepth 8000 in
example : ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify

set_option maxRecDepth 8000 in
/-- The same trace proves the negation, and an exists-trace lemma, over non-redundant traces. -/
theorem neverSent_fails : ¬ ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify

set_option maxRecDepth 8000 in
theorem sends_hc : ModuloTheory.SatNonRedundant registry
    (.exT ⟨0⟩ (.action (.K (.func .h [.concrete (.const "c")])) ⟨0⟩)) := by
  certify

end Registered

/--
error: certify: the search found an attack, and the kernel checked that it is a trace of the model
that violates the lemma's formula and passes the built-in redundancy criteria
(`Witness.nonRedundantB`).  The lemma, which is stated over non-redundant traces, is false if
these are the model's criteria: they are unless the model has an equational builtin or criteria of
its own
attack trace (4 steps; ~n is a fresh name, $c a public name):
  0. Publish: [] --[]-> [Out(h($c))]
  1. pub: [] --[KU($c)]-> [KU($c)]
  2. ku_h: [KU($c)] --[KU(h($c))]-> [KU(h($c))]
  3. isend: [KU(h($c))] --[K(h($c))]-> [In(h($c))]
-/
#guard_msgs in
set_option maxRecDepth 8000 in
-- Without the registered source, the leaf's `KU(h('c'))` is explained by the derived sources'
-- case, that the attacker received it: the trace has the `Publish` that the case starts from.
example : ModuloTheory.HoldsNonRedundant registry neverSent := by
  certify

/-! ## What the proofs go through -/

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

-- The checker over non-redundant traces, with the certificate over the criteria's traces for
-- the registered source; never the checker over every trace.
run_meta do
  for thm in [``sent_hc, ``sent_hc_steps, ``sent_hc_using] do
    let consts ← proofConstants thm
    for c in [``CertifiedSourcesOn.sound, ``SourceRefinement.soundOn_append] do
      unless consts.contains c do throwError "the proof of {thm} does not mention {c}"
    unless consts.contains ``checkLeafPlan_sound || consts.contains ``checkReductionR_step do
      throwError "the proof of {thm} does not go through the checker over non-redundant traces"
    if consts.contains ``checkLeafPlan_sound_all then
      throwError "the proof of {thm} mentions checkLeafPlan_sound_all"

-- Lean's axioms only.
run_meta do
  for thm in [``sent_hc, ``sent_hc_steps, ``sent_hc_using, ``sent_hc_fails, ``neverSent_fails,
      ``sends_hc, ``ku_c_before, ``hcByConstruction_soundOn, ``hcByConstruction_not_sound,
      ``refutedCtx_realized, ``refutedCtx_not_realized,
      ``Tamalean.Core.RefinedSources.Sound.soundOn, ``Tamalean.Core.RefinedSources.SoundOn.weaken,
      ``Tamalean.Core.RefinedSources.soundOn_true, ``Tamalean.Core.Sources.Sound.soundOn,
      ``Tamalean.Core.Sources.SoundOn.weaken, ``Tamalean.Core.Sources.soundOn_true,
      ``Tamalean.Core.SourceRefinement.Sound.soundOn,
      ``Tamalean.Core.SourceRefinement.SoundOn.weaken,
      ``Tamalean.Core.SourceRefinement.soundOn_true,
      ``Tamalean.Core.GRuleRegistry.resolveSources_soundOn,
      ``Tamalean.Core.Refutation.Checker.producer_soundOn,
      ``Tamalean.Core.Refutation.Checker.checkReduction_soundOn,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_sound,
      ``Tamalean.Core.Refutation.Checker.checkLeafPlan_sound,
      ``Tamalean.Core.Refutation.Checker.checkReductionR_step,
      ``Tamalean.Core.Refutation.Checker.checkLeafPlan_sound_all] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.sent_hc' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sent_hc

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.hcByConstruction_soundOn' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hcByConstruction_soundOn

/--
info: 'Tamalean.Test.Sources.SourcesUnderCriteria.hcByConstruction_not_sound' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hcByConstruction_not_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkLeafPlan_sound' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Refutation.Checker.checkLeafPlan_sound

end Tamalean.Test.Sources.SourcesUnderCriteria
