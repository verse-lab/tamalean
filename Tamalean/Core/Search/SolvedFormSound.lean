import Tamalean.Engine.Search.SolvedForm
import Tamalean.Core.Normalized.WitnessSound
import Tamalean.Core.Normalized.ConstraintEvalSound
import Tamalean.Core.Proof.Checker.RedundancyBuiltin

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
(`WitnessSound.lean`) take the witness check alone.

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
the trace built from a solved leaf as a hypothesis of its own (`SolvedGaps`).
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
