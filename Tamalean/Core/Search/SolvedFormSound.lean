module

public import Tamalean.Engine.Search.SolvedForm
public import Tamalean.Core.Normalized.WitnessSound
import Tamalean.Core.Normalized.ConstraintEvalSound
public import Tamalean.Core.Proof.Checker.RedundancyBuiltin
public import Tamalean.Core.Proof.Checker.RedundancyDeductionOrderFree
public import Tamalean.Core.Search.Invariant.Unifiers
public import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Core.Search.ReachedSound
public import Tamalean.Core.Search.Genericity
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Normalized.NodeNormalSound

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
check accepts is not proved here.  The check's last condition decides that it replays, generates
each fresh name once and passes the criteria (`SolvedForm.traceFailure`), and it realizes a solved
leaf's constraints at its steps (`RealizationSound.lean`); `SearchReachable.attack_of_solved`
(`Tamalean/Core/Search/Completeness.lean`) composes this with those, and with each other check of
the trace built from a solved leaf, the providers read off its edges among them
(`BuiltFromSolved.edgeProviders`), and `SearchReachable.attack_of_solved_anyCriteria` the same
without the criteria's check.

**What the construction reads of a leaf's edges and actions.**  The construction reads a leaf
after its definitions (`SolvedForm.View.res`, `resFact`, `resAct`).  The invariant of reached
contexts says that every edge joins two facts, and every node's actions are observed at its
slot, under every solution of the leaf's equations modulo the carrier's theory (`EdgesUnified`,
`ActionsUnified`, `Invariant/Unified.lean`).  At a leaf that passes the solved check's condition on
equations, the resolution by the definitions is such a solution, for every carrier: the check
equates the sides of each equation as open terms, which have one normal form under every valuation
(`openEq_sound`, `SolvedForm.unifies_resolve`).  So the two facts of every edge, and every action
and its observation, have one normal form after the definitions, under every valuation of what the
definitions leave open (`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`).  These are the forms the realization of a
solved leaf's edges reads (`BuiltFromSolved.edge_facts`).
-/

public section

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

/-- **`nonRedundantB` is sound for the criteria with normal deduction on a model without theory
symbols**: there normal construction, normal deduction and the commutative criterion hold of every
trace (`Builtin.nonRedundant_iff_deductionOrderFresh_empty`), and the check decides the rest, with
data that name the transparent heads and have both merges, fresh names and the ordering on.  The
theory's symbols and its declared symbols are stated as equations, which `rfl` proves where the
requirements are those of the theory without symbols (`DeductionOrder.Requirements.ofEmpty`). -/
theorem Builtin.deductionOrderFresh_nonRedundant_of_nonRedundantB {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {D : CriteriaData Sig} {w : List (StepD Sig)}
    (hTh : R.deduction.deduction.inT = fun _ => false) (hs : R.deduction.deduction.single = [])
    (hT : D.transparent = heads.map fun h => (h.f, h.arity))
    (hku : D.kuUnique = true) (hkd : D.kdUnique = true) (hF : D.freshNames = true)
    (hO : D.kdBeforeKu = true) (h : nonRedundantB registry D w = true) :
    (Builtin.deductionOrderFreshCriteria registry heads R F).NonRedundant (traceOfD registry w) := by
  have hT' : ∀ g, R.deduction.deduction.inT g = false := fun g => by rw [hTh]
  simp only [nonRedundantB, views_eq, hT, hku, hkd, hF, hO, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at h
  obtain ⟨⟨⟨⟨hpair, hfresh⟩, hmku⟩, hmkd⟩, hord⟩ := h
  exact Builtin.nonRedundant_iff_deductionOrderFresh.mpr
    ⟨normalConstructionCriterion_of_inT hT' _, normalDeduction_of_inT hT' hs _,
      fun st hst => noTransparentCoerce_of_B (hpair st hst),
      pairwise_of_B (fun _ _ => mergedPair_of_B isKUFact_eq) _ hmku,
      pairwise_of_B (fun _ _ => mergedPair_of_B isKDFact_eq) _ hmkd,
      CommutativeDeconstruction.criterion_of_nil (R.commutative_nil hT') _,
      pairwise_of_B (fun _ _ => deconstructionFirstPair_of_B) _ hord,
      fun st hst => kdHasFreshName_of_B (hfresh st hst)⟩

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

It is meant for what the construction returns from a leaf (`SolvedForm.buildRealized`: the
witness, and its realization, `Witness.Realization.tv`, `iv` and `π`), and it is the
composition of the five checks' soundness theorems.  It claims nothing about the construction or
the solved check: not that the construction's result on a leaf the solved check accepts passes
the five checks (the check decides three: `SolvedForm.traceFailure`).  The trace it gives is the
witness's, so nothing is searched for. -/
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

/-- **What the construction of the trace read off a solved leaf, and the moves of an open leaf,
read of the carrier's terms**: the facts these proofs take instead of the carrier itself, each
with what reads it.  Over a structural carrier argument-wise at every constructor, each holds
(`TermFacts.of_structural`). -/
structure TermFacts (registry : GRuleRegistry Sig) : Prop where
  /-- **Two patterns the check equates have one value**: two patterns without destructors of a
  context that passes the shape tests, which the check equates after the context's definitions
  (`Search.equated`: one pattern, or equal as open terms), resolve to patterns of one value under
  every valuation.  The walk behind a `KD` of a variable reads it
  (`VariableWalk.Leaf.res_eq_of_equated`).  The construction does not: the check's equated
  patterns have one normal form under the construction's valuation on every carrier
  (`normTerm_eval_eq_of_equated`), which is what the built trace's equations, instances and
  actions read, and the resolution by the definitions solves a leaf's equations modulo the theory
  (`unifies_resolve`, from `openEq_sound`). -/
  equatedValues : ∀ {ctx : Ctx Sig} {a b : Sig.GTermPattern}, Passes ShapeTest.scope ctx →
    a.passes ShapeTest.scope = true → b.passes ShapeTest.scope = true →
    equated registry (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a b =
      true → ∀ θ,
    (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a).eval θ =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b).eval θ
  /-- **Normalization commutes with every constructor**, so that a pattern without destructors
  under a valuation of normal forms is a normal form (`normTerm_eval_of_constructorOnly`): the
  values of the built trace are the construction's, and the check's comparisons drop the
  normalizer.  Read by the replay where the merges' comparison is syntactic: two observed `KU` of
  one value are one term after the definitions, so of one class (`SolvedPre.classRep_eq_of_ku`,
  through `SolvedPre.res_eq_of_eval`); by the criteria the built trace meets
  (`SolvedPre.normTerm_eval`), the walk behind a `KD` of a variable, and the matches of the
  saturation (`matchRead_of_guardsObserved`, `evalT_guarded`).  The rest of the replay reads
  normal forms, and the carrier's argument-wise gate at a head the criteria split
  (`SolvedPre.stepless_func`, `logsB_kuStep`). -/
  constructorsNormal : registry.theory.NormArgwiseOnConstructors
  /-- **The carrier's argument-wise gate admits every constructor** (`GTheory.argwise`), so that
  the split of a `KU` and the decomposition of an equation descend through its head, and a
  sorted application of it is closed.  Read by the steps of the classes without a node
  (`SolvedLaid.steplessSupplied`), the criteria the built trace meets
  (`SolvedLaid.nonRedundantB_of`), the walk behind a `KD` of a variable
  (`VariableWalk.cyclicOrder_of_kdOfVariable`), and the moves of an equation, of a sort condition
  and of a fresh name two nodes take (`not_equation_of_noMove`, `resolved_of_eager`,
  `not_sortUndecided`, `not_unrestatedFresh_of_eager`). -/
  argwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true
  /-- **The carrier is generic** (`Normalization.Generic`): an injective renaming of fresh atoms
  into names two terms do not mention, fresh or public, reflects equality of their normal forms.
  The construction's names for the variables a leaf leaves open are such a renaming of the
  encodings the check compares (`openEq`), so two patterns of a leaf the check does not identify
  have two values modulo the theory on the built trace (`evalT_ne_of_not_equated`), and two of one
  value are equal as open terms (`openEq_of_valuation_eq`).  Read by the disequations and the
  negated actions of the built trace (`SolvedBuilt.evalT_disequation`,
  `SolvedBuilt.evalT_notAction`, `SolvedBuilt.evalT_notAction_stepless`, through
  `actOpenEq_of_evalT_eq`), by the repeated `KU`s of a leaf (`SolvedPre.res_eq_of_eval`, through
  `SolvedPre.res_openEq_of_evalT`), and by the fresh names of the replay: a name no class takes
  (`SolvedPre.not_taken`) and a fresh name two nodes take (`SolvedLaid.node_node`).  A carrier
  argument-wise at every constructor has it (`GTheory.generic_of_normArgwise`), and so has every
  rewrite theory whose equations mention no name (`ModuloTheory.generic`). -/
  generic : Normalization.Generic registry.theory.normTerm

/-- **Over a structural carrier argument-wise at every constructor, the construction and the
moves read what they need of its terms**: two patterns without destructors equal as open terms
have one value (`eval_eq_of_openEq`), normalization commutes with every constructor
(`GTheory.constructorStructural_sound`), and so the carrier is generic
(`GTheory.generic_of_normArgwise`). -/
theorem TermFacts.of_structural {registry : GRuleRegistry Sig}
    (hT : registry.theory.constructorStructural = true)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true) :
    TermFacts registry where
  equatedValues hsh ha hb h θ := by
    simp only [equated, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h]
    · exact eval_eq_of_openEq hT
        (GTermPattern.constructorOnly_of_scope (hsh.resolveN registry.theory _ ha))
        (GTermPattern.constructorOnly_of_scope (hsh.resolveN registry.theory _ hb)) h θ
  constructorsNormal := (registry.theory.constructorStructural_sound hT).2.2
  argwise := hargwise
  generic := GTheory.generic_of_normArgwise (registry.theory.constructorStructural_sound hT).2.2

/-- The view of a context reads terms under the registry's carrier. -/
@[simp] theorem View.of_theory (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) : (View.of registry ctx cert).theory = registry.theory := rfl

/-- **A step of the view of a context concludes `F`** where one of its steps, one per class, has
`F` among its conclusions in normal form. -/
theorem View.of_concluded (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (F : GFactPattern Sig) : (View.of registry ctx cert).concluded F =
      (View.of registry ctx cert).distinctSteps.any fun x =>
        ((View.of registry ctx cert).conclusions x.2.1 x.2.2).contains
          (F.normNode registry.theory) := by
  simp only [View.concluded]
  change (View.stepConclusions _).contains _ = _
  simp only [View.stepConclusions, View.of_theory]
  rw [Bool.eq_iff_iff]
  simp only [List.contains_iff_mem, List.mem_flatMap, List.any_eq_true]
  exact Iff.rfl

/-- **A view reads a fact without destructors after the definitions as the definitions leave
it**, over a carrier that normalizes an application of a constructor argument by argument. -/
theorem View.normFact_of_constructorOnly {v : View Sig} (hT : v.theory.NormArgwiseOnConstructors)
    {F : GFactPattern Sig} (hF : (v.resFact F).constructorOnly = true) :
    v.normFact F = v.resFact F :=
  GFactPattern.normNode_of_constructorOnly hT hF

/-- The same for an action. -/
theorem View.normAct_of_constructorOnly {v : View Sig} (hT : v.theory.NormArgwiseOnConstructors)
    {A : GActionPattern Sig} (hA : (v.resAct A).constructorOnly = true) :
    v.normAct A = v.resAct A :=
  GActionPattern.normNode_of_constructorOnly hT hA

/-- An action that passes the scope's tests applies no destructor. -/
theorem _root_.Tamalean.Core.GActionPattern.constructorOnly_of_scope {A : GActionPattern Sig}
    (h : A.passes ShapeTest.scope = true) : A.constructorOnly = true := by
  cases A with
  | ProtoAction a args =>
      simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GActionPattern.constructorOnly, List.all_eq_true]
      exact fun t ht => GTermPattern.constructorOnly_of_scope (h.2 t ht)
  | _ => exact GTermPattern.constructorOnly_of_scope h

/-- **An action a context that passes the scope's tests observes applies no destructor after its
definitions.** -/
theorem resAct_constructorOnly_of_mem {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} (hsh : Passes ShapeTest.scope X) {A : GActionPattern Sig}
    {t : TimeMetaId} (hc : Constraint.formula (.atom true (.action A t)) ∈ readCtx X) :
    ((View.of registry (readCtx X) cert).resAct A).constructorOnly = true := by
  have hA : A.constructorOnly = true := GActionPattern.constructorOnly_of_scope (hsh.expand _ hc)
  have key : ∀ {p : Sig.GTermPattern}, p.constructorOnly = true →
      (resolveN (ctxDefs registry.theory (readCtx X))
        ((ctxDefs registry.theory (readCtx X)).length + 1) p).constructorOnly = true :=
    fun hp => hsh.expand.resolveN_constructorOnly registry.theory _ hp
  show (resolveAct (ctxDefs registry.theory (readCtx X))
    ((ctxDefs registry.theory (readCtx X)).length + 1) A).constructorOnly = true
  cases A with
  | ProtoAction a args =>
      simp only [resolveAct, GActionPattern.constructorOnly, List.all_eq_true, List.mem_map] at hA ⊢
      rintro _ ⟨q, hq, rfl⟩
      exact key (hA q hq)
  | _ =>
      simp only [resolveAct, GActionPattern.constructorOnly] at hA ⊢
      exact key hA

/-- **At a leaf that passes the condition on equations, the resolution solves the equations**,
modulo the theory, for every carrier: under every valuation `θ`, resolving by the leaf's
definitions first (`View.res`) gives the two sides of every positive equation of the leaf one
normal form.  The condition equates them after the definitions, as one pattern or as open terms,
which have one normal form under every valuation (`openEq_sound`). -/
theorem unifies_resolve {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (θ : Sig.TermValuation) :
    Unifies registry.theory
      (fun m => ((View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) ctx := by
  intro a b hab
  have heq := equated_of_equationFailure h (mem_expand_of_mem_atom hab)
  have hres : ∀ p : Sig.GTermPattern,
      p.evalT registry.theory
          (fun m => ((View.of registry (readCtx ctx) cert).res (.metaVar m)).eval θ) =
        ((View.of registry (readCtx ctx) cert).res p).evalT registry.theory θ := fun p => by
    simp only [View.res, GTermPattern.evalT]
    rw [resolveN_eq_subst _ _ p, GTermPattern.eval_subst]
  rw [hres, hres]
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at heq
  rcases heq with heq | heq
  · simp only [View.res]
    rw [heq]
  · exact openEq_sound _ heq θ

/-- **At a leaf that passes the condition on equations, every edge joins two facts of one normal
form after the definitions**, under every valuation of what the definitions leave open, as the
construction reads them (`View.resFact`): the resolution solves the leaf's equations
(`unifies_resolve`), and every solution gives the two facts of an edge one normal form
(`EdgesUnified`, a conjunct of the invariant of reached contexts). -/
theorem edgesJoin_of_edgesUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig}
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (hu : EdgesUnified registry.theory ctx) :
    ∀ s k t l, Constraint.edge s k t l ∈ ctx →
      ∃ n n' F G, Constraint.node s n ∈ ctx ∧ Constraint.node t n' ∈ ctx ∧
        n.conclusion? k = some F ∧ n'.premise? l = some G ∧
        ∀ θ, ((View.of registry (readCtx ctx) cert).resFact F).evalT registry.theory θ =
          ((View.of registry (readCtx ctx) cert).resFact G).evalT registry.theory θ := by
  intro s k t l he
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hFG⟩ := hu s k t l he
  refine ⟨n, n', F, G, hn, hn', hF, hG, fun θ => ?_⟩
  simp only [View.resFact, resolveFact, GFactPattern.evalT_subst]
  exact hFG _ (unifies_resolve h θ)

/-- **At a leaf that passes the condition on equations, every node's action is observed at its
slot as an action of one normal form after the definitions**, under every valuation of what the
definitions leave open, as the construction reads them (`View.resAct`): the resolution solves the
leaf's equations (`unifies_resolve`), and every solution gives a node's action the normal form of
its observation (`ActionsUnified`, a conjunct of the invariant of reached contexts). -/
theorem actionsObserved_of_actionsUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig}
    (h : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    (hu : ActionsUnified registry.theory ctx) :
    ∀ s n, Constraint.node s n ∈ ctx → ∀ A ∈ n.actions,
      ∃ B, Constraint.observed B s ∈ ctx ∧
        ∀ θ, ((View.of registry (readCtx ctx) cert).resAct A).evalT registry.theory θ =
          ((View.of registry (readCtx ctx) cert).resAct B).evalT registry.theory θ := by
  intro s n hn A hA
  obtain ⟨B, hB, hAB⟩ := hu s n hn A hA
  refine ⟨B, hB, fun θ => ?_⟩
  simp only [View.resAct, resolveAct_eq_subst, GActionPattern.evalT_subst]
  exact hAB _ (unifies_resolve h θ)

end Tamalean.Core.Refutation.SolvedForm
