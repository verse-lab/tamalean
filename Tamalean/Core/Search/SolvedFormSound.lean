import Tamalean.Engine.Search.SolvedForm
import Tamalean.Core.Normalized.WitnessSound
import Tamalean.Core.Normalized.ConstraintEvalSound
import Tamalean.Core.Proof.Checker.RedundancyBuiltin
import Tamalean.Core.Search.Invariant.Unifiers

/-!
# The redundancy criteria on a witness: soundness

`Witness.nonRedundantB` (`SolvedForm.lean`) decides the built-in redundancy criteria on a witness.
This file proves it sound: a witness that passes it, with the data the built-in criteria give
(`Builtin.criteria` without normal construction, that is, for a model without Diffie-Hellman or
xor), has a trace those criteria keep (`Builtin.nonRedundant_of_nonRedundantB`, and
`Builtin.nonRedundant_of_checkerData` for the data read off the criteria with their evidence).
The criteria of a model over multiset union are not among them: they have union elements on top
(`Builtin.unionCriteria`), which `nonRedundantB` does not decide.

So a checked witness that passes it proves an exists-trace statement over non-redundant traces
(`satNonRedundant_of_check`) and refutes an all-traces one (`not_holdsNonRedundant_of_check`).
Statements over every trace need none of this: `sat_of_check` and `not_holds_of_check`
(`WitnessSound.lean`) take the witness check alone; and nor do statements over the traces any
criteria keep, where the formula is bridgeable: the bridge takes the checked witness there,
whether the criteria keep its trace or not (`satNonRedundant_of_check_of_bridgeable`,
`not_holdsNonRedundant_of_check_of_bridgeable`), which is how criteria `nonRedundantB` does not
decide are reached.  The trace they keep is the checked trace's redundancy elimination
(`eliminate_of_check_of_bridgeable`), which `certify` reports where it changes the trace.

Each criterion is read off the steps' rules, conclusions and labels (`viewOf`), on which the
Boolean check and the criterion agree step by step, or pair by pair.

**A trace that realizes a leaf.**  The construction returns a witness with how it realizes the
leaf's context (`SolvedForm.buildRealized`): the values of the metavariables, the time points
of the slots and the providers of the premises (`Witness.Realization`).  A witness that replays,
generates each fresh name once, passes `nonRedundantB`, has those providers as a provider
assignment (`providersB`) and realizes the context under those valuations and providers
(`Witness.realizesB`) gives a valid trace the criteria keep that realizes the context:
`Builtin.realized_of_realizesB`, the statement that a solved leaf has such a trace, with the
five checks as hypotheses.  That the construction's result passes them on a leaf the solved
check accepts is not proved here.  It replays, generates each fresh name once and passes the
criteria from every leaf, an invariant the construction keeps by design
(`SolvedForm.sound_of_buildRealized`), and it realizes a solved leaf's constraints at its steps
where their slots have time points (`RealizationSound.lean`); `SearchReachable.attack_of_solved`
(`Tamalean/Core/Search/Completeness.lean`) composes this with those, and with each other check of
the trace built from a solved leaf as a hypothesis of its own (`ConstructionGaps`), and
`SearchReachable.attack_of_solved_anyCriteria` the same without the criteria.

**What the construction reads of a leaf's edges and actions.**  The construction reads a leaf
after its definitions (`SolvedForm.View.res`, `resFact`, `resAct`).  The invariant of reached
contexts says that every edge joins two facts, and every node's actions are observed at its
slot, under every solution of the leaf's equations (`EdgesUnified`, `ActionsUnified`,
`Invariant/Unified.lean`).  At a leaf that passes the solved check's condition on equations, the
resolution by the definitions is such a solution (`SolvedForm.unifies_resolve`), so the two facts
of every edge, and every action and its observation, have one value after the definitions, under
every valuation of what the definitions leave open (`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`).  These are the forms the realization of a
solved leaf's edges reads (`BuiltFromSolved.edge_facts`).
-/

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The steps, as the check reads them -/

/-- A step of a trace, as the criteria read it. -/
def viewOf (st : GStep Sig) : StepView Sig :=
  ⟨st.lawfulRule, st.lawfulRule.rule.conclusions.map (·.evalT st.theory st.valuation),
    st.lawfulRule.rule.actions.map (·.evalT st.theory st.valuation)⟩

/-- The check reads the steps of the witness's trace. -/
theorem views_eq (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    views registry w = (traceOfD registry w).map viewOf := by
  simp [views, traceOfD, GRuleRegistry.traceOf, GRuleRegistry.stepOf, viewOf, conclusionsOf,
    List.map_map, Function.comp_def]

theorem mem_conclusions (st : GStep Sig) (f : GFact Sig) :
    f ∈ (viewOf st).conclusions ↔ f ∈ st.conclusion := by
  simp [viewOf, GStep.conclusion]

theorem mem_label (st : GStep Sig) (a : GAction Sig) :
    a ∈ (viewOf st).label ↔ a ∈ st.label := by
  simp [viewOf, GStep.label]

theorem isKUFact_eq (f : GFact Sig) : isKUFact f = f.isKU := by cases f <;> rfl

theorem isKDFact_eq (f : GFact Sig) : isKDFact f = f.isKD := by cases f <;> rfl

/-- The check's transparent terms are the heads' (`transparentTerm`). -/
theorem transparentB_eq (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (t : Sig.GTerm) :
    transparentB (heads.map fun h => (h.f, h.arity)) t = transparentTerm registry heads t := by
  cases t with
  | func f args =>
      simp only [transparentB, transparentTerm, headFor]
      rw [Bool.eq_iff_iff, List.find?_isSome, List.contains_iff_mem, List.mem_map]
      constructor
      · rintro ⟨h, hh, heq⟩
        have h₁ : h.f = f := congrArg Prod.fst heq
        have h₂ : h.arity = args.length := congrArg Prod.snd heq
        exact ⟨h, hh, by simp [h₁, h₂]⟩
      · rintro ⟨h, hh, hp⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        exact ⟨h, hh, by rw [hp.1, hp.2]⟩
  | fresh _ => rfl
  | const _ => rfl

/-! ## The criteria, step by step and pair by pair -/

theorem noTransparentCoerce_of_B {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {st : GStep Sig}
    (h : noTransparentCoerceB (heads.map fun h => (h.f, h.arity)) (viewOf st) = true) :
    NoTransparentCoerce registry heads st := by
  intro hco hd hmem args hlen hku
  simp only [noTransparentCoerceB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at h
  rcases h with h | h
  · exact h hco
  · have ht := h _ ((mem_conclusions st _).mpr hku)
    simp only [transparentB_eq, Bool.not_eq_true'] at ht
    have := headFor_isSome registry heads hmem hlen
    rw [transparentTerm, this] at ht
    cases ht

theorem kdHasFreshName_of_B {st : GStep Sig} (h : kdHasFreshNameB (viewOf st) = true) :
    KDHasFreshName st := by
  intro t ht
  simp only [kdHasFreshNameB, List.all_eq_true] at h
  simpa using h _ ((mem_conclusions st _).mpr ht)

theorem mergedPair_of_B {P P' : GFact Sig → Bool} (hP : ∀ f, P' f = P f) {a b : GStep Sig}
    (h : mergedPairB P' (viewOf a) (viewOf b) = true) : MergedPair P a b := by
  intro f hf hPf hder hfa
  simp only [mergedPairB, List.all_eq_true] at h
  have hd : derivesB (viewOf b) f = true := by
    simp only [derivesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun g hg => hder.2.1 g ((mem_conclusions b g).mp hg),
      fun x hx => hder.2.2 x ((mem_label b x).mp hx)⟩
  have := h f ((mem_conclusions b f).mpr hf)
  simp [hP, hPf, hd, (mem_conclusions a f).mpr hfa] at this

theorem deconstructionFirstPair_of_B {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {a b : GStep Sig}
    (h : deconstructionFirstPairB (heads.map fun h => (h.f, h.arity)) (viewOf a) (viewOf b) =
      true) :
    DeconstructionFirstPair (transparentTerm registry heads) a b := by
  simp only [deconstructionFirstPairB, List.all_eq_true] at h
  refine ⟨fun t hku hkd => ?_, fun t hkd hku => ?_⟩
  · have := h _ ((mem_conclusions a _).mpr hku)
    simp [(mem_conclusions b _).mpr hkd] at this
  · have := h _ ((mem_conclusions a _).mpr hkd)
    simp only [Bool.or_eq_true, decide_eq_true_eq, transparentB_eq] at this
    rcases this with (hc | hco) | htr
    · simp [(mem_conclusions b _).mpr hku] at hc
    · exact .inl hco
    · exact .inr htr

theorem pairwise_of_B {α β : Type} {rel : β → β → Bool} {R : α → α → Prop} {f : α → β}
    (hR : ∀ a b, rel (f a) (f b) = true → R a b) :
    ∀ l : List α, pairwiseOrderedB rel (l.map f) = true → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
      simp only [List.map_cons, pairwiseOrderedB, Bool.and_eq_true, List.all_eq_true,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h
      exact List.Pairwise.cons (fun b hb => hR a b (h.1 b hb)) (pairwise_of_B hR l h.2)

end Tamalean.Core.Witness

namespace Tamalean.Core

open Tamalean.Core.Witness Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The built-in criteria -/

/-- **`nonRedundantB` is sound for the built-in criteria**: a witness that passes it, with data
`D` that names the criteria's transparent heads, has both merges on, and has the fresh-names
criterion and the ordering on when the criteria include them, has a trace the criteria keep. -/
theorem Builtin.nonRedundant_of_nonRedundantB {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    {D : CriteriaData Sig} {w : List (StepD Sig)}
    (hT : D.transparent = heads.map fun h => (h.f, h.arity))
    (hku : D.kuUnique = true) (hkd : D.kdUnique = true)
    (hF : fresh.isSome = true → D.freshNames = true)
    (hO : order.isSome = true → D.kdBeforeKu = true)
    (h : nonRedundantB registry D w = true) :
    (Builtin.criteria registry heads fresh order).NonRedundant (traceOfD registry w) := by
  simp only [nonRedundantB, views_eq, hT, hku, hkd, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨⟨⟨hpair, hfresh⟩, hmku⟩, hmkd⟩, hord⟩ := h
  have hp : pairingCriterion registry heads (traceOfD registry w) :=
    fun st hst => noTransparentCoerce_of_B (hpair st hst)
  have hmu : MergedBy GFact.isKU (traceOfD registry w) :=
    pairwise_of_B (fun _ _ => mergedPair_of_B isKUFact_eq) _ hmku
  have hmd : MergedBy GFact.isKD (traceOfD registry w) :=
    pairwise_of_B (fun _ _ => mergedPair_of_B isKDFact_eq) _ hmkd
  have hfn : fresh.isSome = true → freshNamesCriterion (traceOfD registry w) := by
    intro hs st hst
    simp only [hF hs, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hfresh
    exact kdHasFreshName_of_B (hfresh st hst)
  have hdf : order.isSome = true →
      DeconstructionFirst (transparentTerm registry heads) (traceOfD registry w) := by
    intro hs
    simp only [hO hs, Bool.not_true, Bool.false_or] at hord
    exact pairwise_of_B (fun _ _ => deconstructionFirstPair_of_B) _ hord
  cases fresh with
  | none =>
      cases order with
      | none => exact ⟨⟨⟨trivial, hp⟩, hmu⟩, hmd⟩
      | some _ => exact ⟨⟨⟨⟨trivial, hp⟩, hmu⟩, hmd⟩, hdf rfl⟩
  | some _ =>
      cases order with
      | none => exact ⟨⟨⟨⟨trivial, hp⟩, hfn rfl⟩, hmu⟩, hmd⟩
      | some _ => exact ⟨⟨⟨⟨⟨trivial, hp⟩, hfn rfl⟩, hmu⟩, hmd⟩, hdf rfl⟩

/-- **`nonRedundantB` with the data read off the built-in criteria** and their evidence
(`Builtin.evidence`), which is the data the search and `certify` run with. -/
theorem Builtin.nonRedundant_of_checkerData {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} (hm : MergeFacts registry)
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)} {w : List (StepD Sig)}
    (h : nonRedundantB registry
      (@RedundancyCriteria.checkerData Sig registry (Builtin.criteria registry heads fresh order)
        (Builtin.evidence registry heads hm fresh order)) w = true) :
    (Builtin.criteria registry heads fresh order).NonRedundant (traceOfD registry w) :=
  Builtin.nonRedundant_of_nonRedundantB rfl rfl rfl (fun h => h) (fun h => h) h

/-! ## Statements over non-redundant traces -/

section Statements

variable {registry : GRuleRegistry Sig} {R : RedundancyCriteria registry} {φ : TraceFormula Sig}
  {w : List (StepD Sig)}

/-- **A checked witness whose trace the criteria keep proves the formula satisfiable over
non-redundant traces.** -/
theorem Witness.satNonRedundant_of_check (hc : check registry φ w = true)
    (hn : R.NonRedundant (traceOfD registry w)) : φ.SatNonRedundant registry R :=
  ⟨traceOfD registry w, ⟨traces_of_check hc, freshUnique_of_check hc⟩, hn, evalT_of_check hc⟩

/-- **A checked witness against `φ` whose trace the criteria keep refutes `φ` over non-redundant
traces.** -/
theorem Witness.not_holdsNonRedundant_of_check (hc : check registry φ.neg w = true)
    (hn : R.NonRedundant (traceOfD registry w)) : ¬ φ.HoldsNonRedundant registry R :=
  fun h => evalT_of_check hc (h _ ⟨traces_of_check hc, freshUnique_of_check hc⟩ hn)

/-- **A checked witness proves a bridgeable formula satisfiable over the traces any criteria
keep**, whether they keep the witness's trace or not: it is satisfiable
(`Witness.sat_of_check`), and the bridge carries that to the non-redundant traces
(`RedundancyCriteria.sat_iff`). -/
theorem Witness.satNonRedundant_of_check_of_bridgeable (hc : check registry φ w = true)
    (hb : φ.bridgeableB = true) : φ.SatNonRedundant registry R :=
  (R.sat_iff hb).mp (sat_of_check hc)

/-- **A checked witness against a bridgeable `φ` refutes `φ` over the traces any criteria
keep**, whether they keep the witness's trace or not: it refutes `φ` over every trace
(`Witness.not_holds_of_check`), and the bridge carries that to the non-redundant traces
(`RedundancyCriteria.not_holds_iff`). -/
theorem Witness.not_holdsNonRedundant_of_check_of_bridgeable (hc : check registry φ.neg w = true)
    (hb : φ.bridgeableB = true) : ¬ φ.HoldsNonRedundant registry R :=
  (R.not_holds_iff hb).mp (not_holds_of_check hc)

/-- **The redundancy elimination of a checked attack on a bridgeable `φ` is an attack the
criteria keep**: a valid trace that the criteria `R` keep and that violates `φ`
(`RedundancyCriteria.eliminate_counterexample`).  So the trace `certify` reports over criteria
`nonRedundantB` does not decide, the redundancy elimination of the trace it built where that
changes it, is one of the traces they keep. -/
theorem Witness.eliminate_of_check_of_bridgeable (hc : check registry φ.neg w = true)
    (hb : φ.bridgeableB = true) :
    registry.ValidTrace (R.eliminate (traceOfD registry w)) ∧
      R.NonRedundant (R.eliminate (traceOfD registry w)) ∧
      ¬ φ.evalT registry.theory (R.eliminate (traceOfD registry w)) (TraceFormula.dummyTV Sig)
        TraceFormula.dummyIV :=
  R.eliminate_counterexample hb ⟨traces_of_check hc, freshUnique_of_check hc⟩ (evalT_of_check hc)

end Statements

/-! ## A trace that realizes a leaf -/

section Realized

variable {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {tv : Sig.TermValuation}
  {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)} {ctx : Ctx Sig}

/-- **A witness that realizes a context, on a trace the criteria keep**: a witness that replays,
generates each fresh name once and realizes `ctx` under `tv`, `iv` and the provider assignment
`π` of its trace (`Witness.realizesB`, `providersB`), and whose trace the criteria `R` keep, gives
a valid non-redundant trace that realizes `ctx`. -/
theorem Witness.realized_of_realizesB {R : RedundancyCriteria registry}
    (hreplay : (replayD registry w).isSome = true)
    (hfresh : freshUniqueB (labelsD registry w) = true)
    (hn : R.NonRedundant (traceOfD registry w))
    (hπ : providersB (traceOfD registry w) π = true)
    (hreal : realizesB registry w tv iv π ctx = true) :
    ∃ dt, registry.ValidTrace dt ∧ R.NonRedundant dt ∧ CtxRealized registry dt ctx :=
  ⟨traceOfD registry w,
    ⟨traces_of_replayD hreplay,
      freshUnique_of_freshUniqueB (by rw [labelsOf_traceOfD]; exact hfresh)⟩,
    hn, ctxRealized_of_realizesB hπ hreal⟩

/-- **The solved-leaf statement, in evaluator form**: a context has a valid trace that the
built-in criteria keep and that realizes it, when a witness `w`, valuations `tv` and `iv` and a
provider assignment `π` pass five checks, each a Boolean the kernel evaluates: `w` replays
(`Witness.replayD`), it generates each fresh name once (`Witness.freshUniqueB`), it passes the
criteria (`Witness.nonRedundantB`, with data `D` as `Builtin.nonRedundant_of_nonRedundantB` asks
of it), `π` is a provider assignment of its trace (`providersB`), and it realizes `ctx` under
`tv`, `iv` and `π` (`Witness.realizesB`).

It is meant for what the construction returns from a leaf (`SolvedForm.buildRealizedFrom`: the
witness, and its realization, `Witness.Realization.tv`, `iv` and `π`), and it is the
composition of the five checks' soundness theorems.  It claims nothing about the construction or
the solved check: not that the construction succeeds on a leaf the solved check accepts, nor
that its result passes the five checks (it passes three:
`SolvedForm.sound_of_buildRealized`).  The trace it gives is the witness's, so nothing is
searched for. -/
theorem Builtin.realized_of_realizesB {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)} {D : CriteriaData Sig}
    (hT : D.transparent = heads.map fun h => (h.f, h.arity))
    (hku : D.kuUnique = true) (hkd : D.kdUnique = true)
    (hF : fresh.isSome = true → D.freshNames = true)
    (hO : order.isSome = true → D.kdBeforeKu = true)
    (hreplay : (replayD registry w).isSome = true)
    (hfresh : freshUniqueB (labelsD registry w) = true)
    (hn : nonRedundantB registry D w = true)
    (hπ : providersB (traceOfD registry w) π = true)
    (hreal : realizesB registry w tv iv π ctx = true) :
    ∃ dt, registry.ValidTrace dt ∧
      (Builtin.criteria registry heads fresh order).NonRedundant dt ∧
      CtxRealized registry dt ctx :=
  Witness.realized_of_realizesB hreplay hfresh
    (Builtin.nonRedundant_of_nonRedundantB hT hku hkd hF hO hn) hπ hreal

end Realized

end Tamalean.Core

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-! ## What the construction reads of a solved leaf's edges and actions -/

/-- The first of the tests is none when every one is. -/
theorem firstOf_cons_eq_none {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)} :
    firstOf (t :: ts) = none ↔ t () = none ∧ firstOf ts = none := by
  simp only [firstOf]
  split <;> simp_all

/-- An action after definitions is the action under the one substitution the resolution is
(`resolveN_eq_subst`). -/
theorem resolveAct_eq_subst (defs : List (TermMetaId × Sig.GTermPattern)) (k : Nat)
    (A : GActionPattern Sig) :
    resolveAct defs k A = A.subst fun m => resolveN defs k (.metaVar m) := by
  cases A <;> simp only [resolveAct, GActionPattern.subst, ← resolveN_eq_subst]

/-- **A leaf that passes the solved check passes its condition on equations**, the first of its
tests, with the certificate the leaf's path gives. -/
theorem equationFailure_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (h : leafFailure registry refs D lemmas l = .ok none) :
    ∃ cert, certificate registry refs l = .ok cert ∧
      equationFailure registry (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
        (readCtx l.ctx) = none := by
  unfold leafFailure at h
  cases hc : certificate registry refs l with
  | error e => simp [hc, Except.map] at h
  | ok cert =>
      simp only [hc, Except.map, Except.ok.injEq] at h
      simp only [firstFailure, firstOf_cons_eq_none] at h
      exact ⟨cert, rfl, h.1⟩

/-- **Every positive equation of a leaf that passes the condition on equations has its sides
equated after the definitions** (`Search.equated`), as the condition tests them. -/
theorem equated_of_equationFailure {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    (h : equationFailure registry v ctx = none) {a b : Sig.GTermPattern}
    (hab : Constraint.formula (.atom true (.mEq a b)) ∈ ctx) :
    equated registry v.defs (v.defs.length + 1) a b = true := by
  unfold equationFailure at h
  simp only [Option.map_eq_none_iff, List.findSome?_eq_none_iff] at h
  have := h _ hab
  simp only at this
  split at this
  · assumption
  · cases this

/-- **At a leaf that passes the condition on equations, the resolution solves the equations**:
under every valuation `θ`, resolving by the leaf's definitions first (`View.res`) gives the two
sides of every positive equation of the leaf one value.  The condition equates them after the
definitions: as one pattern, or, where the carrier compares open terms, as equal open terms,
which over a structural carrier and without destructors have one value
(`eval_eq_of_openEq`). -/
theorem unifies_resolve {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor ctx)
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (θ : Sig.TermValuation) :
    Unifies (fun m => ((View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) ctx := by
  intro a b hab
  have hco := hnd _ hab
  simp only [Constraint.constructorOnly, NNFFormula.constructorOnly, FormulaAtom.toTrace,
    TraceFormula.constructorOnly, Bool.and_eq_true] at hco
  have heq := equated_of_equationFailure h (mem_expand_of_mem_atom hab)
  have hres : ∀ p : Sig.GTermPattern,
      p.eval (fun m => ((View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) =
        ((View.of registry (readCtx ctx) cert).res p).eval θ := fun p => by
    simp only [View.res]
    rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]
  rw [hres, hres]
  simp only [equated, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at heq
  rcases heq with heq | ⟨-, heq⟩
  · simp only [View.res]
    rw [heq]
  · have hnd' : NoDestructor (readCtx ctx) := hnd.expand
    exact eval_eq_of_openEq hT (hnd'.resolveN registry.theory _ hco.1)
      (hnd'.resolveN registry.theory _ hco.2) heq θ

/-- **At a leaf that passes the condition on equations, every edge joins two facts of one value
after the definitions**, under every valuation of what the definitions leave open, as the
construction reads them (`View.resFact`): the resolution solves the leaf's equations
(`unifies_resolve`), and every solution makes the two facts of an edge one (`EdgesUnified`, a
conjunct of the invariant of reached contexts). -/
theorem edgesJoin_of_edgesUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx)
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (hu : EdgesUnified ctx) :
    ∀ s k t l, Constraint.edge s k t l ∈ ctx →
      ∃ n n' F G, Constraint.node s n ∈ ctx ∧ Constraint.node t n' ∈ ctx ∧
        n.conclusion? k = some F ∧ n'.premise? l = some G ∧
        ∀ θ, ((View.of registry (readCtx ctx) cert).resFact F).eval θ =
          ((View.of registry (readCtx ctx) cert).resFact G).eval θ := by
  intro s k t l he
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hFG⟩ := hu s k t l he
  refine ⟨n, n', F, G, hn, hn', hF, hG, fun θ => ?_⟩
  simp only [View.resFact, resolveFact, GFactPattern.eval_subst]
  exact hFG _ (unifies_resolve hT hnd h θ)

/-- **At a leaf that passes the condition on equations, every node's action is observed at its
slot as an action of one value after the definitions**, under every valuation of what the
definitions leave open, as the construction reads them (`View.resAct`): the resolution solves
the leaf's equations (`unifies_resolve`), and every solution makes a node's action one with its
observation (`ActionsUnified`, a conjunct of the invariant of reached contexts). -/
theorem actionsObserved_of_actionsUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx)
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (hu : ActionsUnified ctx) :
    ∀ s n, Constraint.node s n ∈ ctx → ∀ A ∈ n.actions,
      ∃ B, Constraint.observed B s ∈ ctx ∧
        ∀ θ, ((View.of registry (readCtx ctx) cert).resAct A).eval θ =
          ((View.of registry (readCtx ctx) cert).resAct B).eval θ := by
  intro s n hn A hA
  obtain ⟨B, hB, hAB⟩ := hu s n hn A hA
  refine ⟨B, hB, fun θ => ?_⟩
  simp only [View.resAct, resolveAct_eq_subst, GActionPattern.eval_subst]
  exact hAB _ (unifies_resolve hT hnd h θ)

end Tamalean.Core.Refutation.SolvedForm
