import Tamalean.Core.Search.LaidKD
import Tamalean.Core.Search.LaidRules
import Tamalean.Core.Search.GuardsObserved
import Tamalean.Core.Search.Invariant.Followed
import Tamalean.Core.Search.VariableWalk
import Tamalean.Core.Search.Invariant.KDRecorded

/-!
# The trace read off a leaf meets the built-in criteria

The solved check's last condition decides the built-in criteria on the trace read off a leaf
(`Witness.nonRedundantB`).  This file proves them from the leaf's other conditions
(`SolvedLaid.nonRedundantB_of`): each criterion reduces "two steps of the trace with one value" to
"two patterns of the leaf one after the definitions", through the construction's faithful names
(`SolvedPre.res_eq_of_eval`), and then to a condition of the check or a closer.

* **Where the steps come from** (`SolvedLaid.position_cases`): a step of the trace is an `fr` (in
  front, or a class's dummy step), the step of a node at a slot whose class is laid out there, or
  the attacker's derivation of the `KU` a class without a node observes (`kuStep`).
* **A `KU` the trace concludes is observed at a slot laid out there** (`SolvedLaid.ku_observed`):
  every rule that concludes a `KU` logs it, and the leaf observes what a node logs, and what a class
  without a node derives.
* **A `KD` the trace concludes is read by a later node** (`SolvedLaid.kd_consumed`): a step that
  concludes a `KD` is a node's that logs nothing and concludes nothing else (the requirements of
  deconstruction before construction), so an edge leaves it (`Invariant.followed`, the leaf's
  chains having ended or been unfolded), into a `KD` premise, which the leaf records in a state.

Then, criterion by criterion:
* **pairing**: a `coerce` of a transparent application is a node's, whose `KD` premise the leaf
  records: the forbidden pattern `illegalCoerce` closes the leaf;
* **fresh names**: a `KD` of a term without a fresh name is read by a node that records it, and
  a pattern whose value has no fresh name has only public variables, since every other open
  variable gets a fresh name: the forbidden pattern `kdFresh` closes the leaf;
* **the `KU` merge**: two positions that conclude one `KU` observe it at two slots, of one term
  after the definitions, which the merges put in one class, laid out at one position;
* **deconstruction before construction, its second half**: a `KU` after a `KD` of one term is a
  `coerce`, or the term is transparent.  For an application, the `KD`'s reader records it in a
  state, and no ordering move is pending, so the step that logs the `KU` is a `coerce`
  (`kdBeforeKuMoves`); for a name, the readers of the `KD` pass it on, by destructions of a
  variable carrier, to a `coerce` (`SolvedLaid.forward`), whose `KU` the merges put in the class of
  the later step.

* **the `KD` merge**: the leaf records every conclusion `KD` of its nodes (`KDRecorded`, an
  invariant where the evidence says that only `irecv` and the deconstruction rules conclude `KD`),
  so two positions that conclude one `KD` record it at two slots, which the merges put in one
  class (`SolvedLaid.kd_unique`);
* **deconstruction before construction, its first half**: a `KD` after a `KU` of its term is
  recorded, and no ordering move is pending, so the leaf orders the `KD` first
  (`SolvedLaid.kdAfterKu`).
-/

namespace Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The criteria between steps, by positions -/

/-- **The first half of deconstruction before construction**, for an ordered pair of steps: the
later step `b` concludes no `KD t` for a `KU t` the earlier step `a` concluded. -/
def kdAfterKuPairB (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KU t => !b.conclusions.contains (.KD t)
    | _ => true

theorem pairwiseOrderedB_iff_pairwise {α : Type} (rel : α → α → Bool) :
    ∀ l : List α, pairwiseOrderedB rel l = true ↔ l.Pairwise fun a b => rel a b = true
  | [] => by simp [pairwiseOrderedB]
  | a :: l => by
      simp only [pairwiseOrderedB, Bool.and_eq_true, List.all_eq_true, List.pairwise_cons,
        pairwiseOrderedB_iff_pairwise rel l]

/-- **A list is ordered pairwise by `rel`** where every two positions, the earlier first, are. -/
theorem pairwiseOrderedB_of_getElem? {α : Type} {rel : α → α → Bool} {l : List α}
    (h : ∀ (i j : Nat) (a b : α), i < j → l[i]? = some a → l[j]? = some b → rel a b = true) :
    pairwiseOrderedB rel l = true := by
  rw [pairwiseOrderedB_iff_pairwise, List.pairwise_iff_getElem]
  intro i j hi hj hij
  exact h i j _ _ hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)

/-- Two positions of a list ordered pairwise by `rel`, the earlier first, are. -/
theorem pairwiseOrderedB_getElem? {α : Type} {rel : α → α → Bool} {l : List α}
    (h : pairwiseOrderedB rel l = true) {i j : Nat} {a b : α} (hij : i < j)
    (ha : l[i]? = some a) (hb : l[j]? = some b) : rel a b = true := by
  rw [pairwiseOrderedB_iff_pairwise, List.pairwise_iff_getElem] at h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  exact h i j hi hj hij

/-- **Deconstruction before construction on a pair**, by its two halves. -/
theorem deconstructionFirstPairB_of {heads : List (Sig.FunSym × Nat)} {a b : StepView Sig}
    (h₁ : kdAfterKuPairB a b = true)
    (h₂ : ∀ t, GFact.KD t ∈ a.conclusions → GFact.KU t ∈ b.conclusions →
      b.rule = AttackerRules.coerce Sig ∨ transparentB heads t = true) :
    deconstructionFirstPairB heads a b = true := by
  simp only [kdAfterKuPairB, List.all_eq_true] at h₁
  simp only [deconstructionFirstPairB, List.all_eq_true]
  intro f hf
  have h₁f := h₁ f hf
  cases f with
  | KU t => exact h₁f
  | KD t =>
      by_cases hku : GFact.KU t ∈ b.conclusions
      · rcases h₂ t hf hku with hco | htr
        · simp [hco]
        · simp [htr]
      · simp [hku]
  | _ => rfl

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig} {X : Ctx Sig}
  {cert : Certificate Sig}

/-! ## Where the steps of the trace come from -/

/-- **The views of the trace read off a leaf are its steps'**, position by position, where every
step is of a rule of the registry. -/
theorem SolvedLaid.views_getElem? (h : SolvedLaid registry X cert) (j : Nat) :
    (views registry (laidTrace registry X cert))[j]? =
      (stepRuleAt? registry (laidTrace registry X cert) j).map
        fun p => stepView registry.theory p.1 p.2 := by
  rw [views, List.getElem?_map, getElem?_instances h.rules j, Option.map_map]
  rfl

/-- The time point of a slot that observes an action is its class's position. -/
theorem laidRealization_iv_observed {A : GActionPattern Sig} {s : TimeMetaId}
    (hs : Constraint.formula (.atom true (.action A s)) ∈ X) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs, by
    simp [Constraint.freeSlots, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
      TraceFormula.timeMetas]⟩)

/-- The time point of a node's slot is its class's position. -/
theorem laidRealization_iv_node {n : Checker.Node Sig} {s : TimeMetaId}
    (hs : Constraint.node s n ∈ X) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩)

/-- The time point of a slot with a recorded conclusion is its class's position. -/
theorem laidRealization_iv_conclusionAt {F : GFactPattern Sig} {s : TimeMetaId}
    (hs : Constraint.conclusionAt F s ∈ X) :
    (laidRealization registry X cert).iv s =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) s.val) :=
  laidRealization_iv (List.mem_flatMap.mpr ⟨_, hs, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩)

/-- **A step of the trace read off a leaf** is an `fr` (in front, or a class's dummy step); the
step of a node, at its slot's time point, with its rule, and the values of its instance; or the
attacker's derivation (`kuStep`) of the `KU` a class without a node observes, at its slot's time
point. -/
theorem SolvedLaid.position_cases (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) :
    R = AttackerRules.fr Sig ∨
      (∃ s n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = j ∧
        R = n.rule ∧ ∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
          registry.theory.normTerm ((n.σ x).eval (valuation registry (readCtx X)))) ∨
      ∃ u s₀ t, Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X ∧
        (laidRealization registry X cert).iv s₀ = j ∧
        registry.theory.normTerm (u.eval (valuation registry (readCtx X))) = t ∧
        st = kuStep registry t ∧ registry.rules[(kuStep registry t).rule]? = some R := by
  have hj₀ := hj
  unfold stepRuleAt? at hj
  obtain ⟨st', hst', hR⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨R', hR', he⟩ := Option.map_eq_some_iff.mp hR
  cases he
  rcases laidTrace_getElem?_cases hst' with ⟨-, hpre⟩ | ⟨r, hr, rfl, hcs⟩
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hpre
    exact .inl (by simpa using ruleIndex_spec hR')
  · cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e =>
        obtain ⟨s₀, m, hm₀, hiv⟩ := h.node_of_find? hf
        obtain ⟨st₂, hst₂, hag⟩ := h.stepOfNode hm₀
        rw [hiv, hj₀] at hst₂
        simp only [Option.some.injEq, Prod.mk.injEq] at hst₂
        obtain ⟨rfl, rfl⟩ := hst₂
        exact .inr (.inl ⟨s₀, m, hm₀, hiv, rfl, hag⟩)
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            rw [classStep_dummy hf hA] at hcs
            subst hcs
            exact .inl (dummyStep_rule hR')
        | some A =>
            obtain ⟨u, s₀, t, rfl, hs₀, hrep, hv, -, hk⟩ := h.stepless_kuStep hfaith hau hm hr hf hA
            rw [hk] at hcs
            subst hcs
            refine .inr (.inr ⟨u, s₀, t, hs₀, ?_, ku_evalT_term hv, rfl, hR'⟩)
            rw [laidRealization_iv_observed hs₀, hrep]

/-- **The attacker's derivation of a term is `pub`, `gen_fresh` or a construction rule**, which
concludes the `KU` it logs and nothing else, and is no `coerce`. -/
theorem kuStep_rule {t : Sig.GTerm} {R : GLawfulProtocolRule Sig}
    (hR : registry.rules[(kuStep registry t).rule]? = some R) :
    R ≠ AttackerRules.coerce Sig ∧ ∀ ρ, ∀ f ∈ conclusionsOf registry.theory R ρ,
      ∃ t', f = .KU t' ∧ GAction.KU t' ∈ R.rule.actions.map (·.evalT registry.theory ρ) := by
  cases t with
  | const c =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      subst hspec
      refine ⟨fun h => absurd (congrArg (fun r => r.rule.name) h) (by
        simp [AttackerRules.pub, AttackerRules.coerce]), fun ρ f hf => ?_⟩
      simp only [conclusionsOf, AttackerRules.pub, List.map_cons, List.map_nil,
        List.mem_singleton] at hf
      subst hf
      simp only [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
        GFact.mapTerms]
      exact ⟨_, rfl, by simp [AttackerRules.pub, GActionPattern.evalT, GActionPattern.eval,
        registry.theory.normAction_eq, GAction.mapTerms]⟩
  | fresh n =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      subst hspec
      refine ⟨fun h => absurd (congrArg (fun r => r.rule.name) h) (by
        simp [AttackerRules.genFresh, AttackerRules.coerce]), fun ρ f hf => ?_⟩
      simp only [conclusionsOf, AttackerRules.genFresh, List.map_cons, List.map_nil,
        List.mem_singleton] at hf
      subst hf
      simp only [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
        GFact.mapTerms]
      exact ⟨_, rfl, by simp [AttackerRules.genFresh, GActionPattern.evalT,
        GActionPattern.eval, registry.theory.normAction_eq, GAction.mapTerms]⟩
  | func g args =>
      have hspec := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at hspec
      refine ⟨fun h => ?_, fun ρ f hf => ?_⟩
      · have := congrArg (·.rule.premises) h
        simp only [hspec, AttackerRules.kuApplyRule, AttackerRules.coerce] at this
        cases hn : Sig.funArity g with
        | zero => rw [hn] at this; simp at this
        | succ k =>
            rw [hn] at this
            simp [List.range_succ_eq_map] at this
      · simp only [conclusionsOf, hspec, AttackerRules.kuApplyRule, List.map_cons, List.map_nil,
          List.mem_singleton] at hf
        subst hf
        simp only [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
          GFact.mapTerms]
        exact ⟨_, rfl, by simp [hspec, AttackerRules.kuApplyRule, GActionPattern.evalT,
          GActionPattern.eval, registry.theory.normAction_eq, GAction.mapTerms]⟩

/-- The labels of the trace read off a leaf are its steps', position by position, where every
step is of a rule of the registry. -/
theorem SolvedLaid.labelsD_getElem? (h : SolvedLaid registry X cert) (j : Nat) :
    (labelsD registry (laidTrace registry X cert))[j]? =
      (stepRuleAt? registry (laidTrace registry X cert) j).map
        fun p => (stepView registry.theory p.1 p.2).label := by
  rw [labelsD, List.getElem?_map, getElem?_instances h.rules j, Option.map_map]
  rfl

/-- A rule of the step at a position is a rule of the registry. -/
theorem mem_rules_of_stepRuleAt? {w : List (StepD Sig)} {j : Nat} {R : GLawfulProtocolRule Sig}
    {st : StepD Sig} (hj : stepRuleAt? registry w j = some (R, st)) : R ∈ registry.rules := by
  unfold stepRuleAt? at hj
  obtain ⟨st', -, hR⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨R', hR', he⟩ := Option.map_eq_some_iff.mp hR
  cases he
  exact List.mem_of_getElem? hR'

/-- **A rule that concludes a `KU` logs it**, under every valuation. -/
theorem ku_label_of_kuLogged (hkl : registry.kuLogged) {R : GLawfulProtocolRule Sig}
    (hR : R ∈ registry.rules) {ρ : Sig.TermValuation} {t : Sig.GTerm}
    (ht : GFact.KU t ∈ conclusionsOf registry.theory R ρ) :
    GAction.KU t ∈ R.rule.actions.map (·.evalT registry.theory ρ) := by
  obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
  cases P with
  | KU p =>
      refine List.mem_map.mpr ⟨_, hkl R hR p hP, ?_⟩
      simp only [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
        GFact.mapTerms, GFact.KU.injEq] at hPt
      simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
        GAction.mapTerms, hPt]
  | _ =>
      simp [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
        GFact.mapTerms] at hPt

/-- **A `KU` the trace read off a leaf concludes is observed at a slot laid out at its
position**, of a pattern whose value is its term: every rule that concludes a `KU` logs it; a
node's action is observed at its slot (`SolvedLaid.observed_of_node`); and the step of a class
without a node logs the `KU` the class observes, and nothing else
(`label_eq_of_attackerActionsAlone`). -/
theorem SolvedLaid.ku_observed (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KU t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ u s, Constraint.formula (.atom true (.action (.KU u) s)) ∈ X ∧
      (laidRealization registry X cert).iv s = j ∧
      registry.theory.normTerm (u.eval (valuation registry (readCtx X))) = t := by
  have hlab := ku_label_of_kuLogged hkl (mem_rules_of_stepRuleAt? hj) ht
  have hl : (labelsD registry (laidTrace registry X cert))[j]? =
      some (stepView registry.theory R st).label := by
    rw [h.labelsD_getElem?, hj]; rfl
  rcases h.position_cases hfaith hau hm hj with rfl | ⟨s, n, hn, hiv, rfl, -⟩ |
      ⟨u, s₀, t₀, hs₀, hiv, ht₀, rfl, -⟩
  · simp [conclusionsOf, AttackerRules.fr, GFactPattern.evalT, GFactPattern.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · rw [← hiv] at hl
    obtain ⟨C, hC, hCv⟩ := h.observed_of_node hau hn hl hlab
    cases C with
    | KU u =>
        refine ⟨u, s, hC, hiv, ?_⟩
        simpa [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
          GAction.mapTerms] using hCv
    | _ =>
        simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
          GAction.mapTerms] at hCv
  · -- the class's step logs the `KU` it observes, and nothing else
    obtain ⟨R', st', hst', hmem⟩ := h.action_logged hs₀
    rw [hiv, hj] at hst'
    simp only [Option.some.injEq, Prod.mk.injEq] at hst'
    obtain ⟨rfl, rfl⟩ := hst'
    have hku : (GActionPattern.KU u).evalT registry.theory (valuation registry (readCtx X)) =
        .KU t₀ := by
      rw [← ht₀]
      simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
        GAction.mapTerms]
    rw [hku] at hmem
    have h1 := label_eq_of_attackerActionsAlone halone hl hmem (.inl ⟨t₀, rfl⟩)
    have h2 : GAction.KU t ∈ (stepView registry.theory R (kuStep registry t₀)).label := hlab
    rw [h1, List.mem_singleton, GAction.KU.injEq] at h2
    exact ⟨u, s₀, hs₀, hiv, h2 ▸ ht₀⟩

/-- A view of the trace read off a leaf is the view of its step there. -/
theorem SolvedLaid.view_of_getElem? (h : SolvedLaid registry X cert) {j : Nat}
    {v : StepView Sig} (hv : (views registry (laidTrace registry X cert))[j]? = some v) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert) j = some (R, st) ∧
      v = stepView registry.theory R st := by
  rw [h.views_getElem?] at hv
  obtain ⟨⟨R, st⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact ⟨R, st, hp, rfl⟩

/-- **Two slots that observe `KU` of one value are in one class**, where the merges are done and
the construction's names are faithful: the two patterns are one after the definitions
(`SolvedPre.res_eq_of_eval`), so the merges put them in one class (`classRep_eq_of_logged`). -/
theorem SolvedPre.classRep_eq_of_ku (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X))
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    {u₁ u₂ : Sig.GTermPattern} {s₁ s₂ : TimeMetaId}
    (h₁ : Constraint.formula (.atom true (.action (.KU u₁) s₁)) ∈ X)
    (h₂ : Constraint.formula (.atom true (.action (.KU u₂) s₂)) ∈ X)
    (hv : registry.theory.normTerm (u₁.eval (valuation registry (readCtx X))) =
      registry.theory.normTerm (u₂.eval (valuation registry (readCtx X)))) :
    classRep (slotClasses (readCtx X)) s₁.val = classRep (slotClasses (readCtx X)) s₂.val := by
  obtain ⟨hw₁, hc₁⟩ := h.ku_arg h₁
  obtain ⟨hw₂, hc₂⟩ := h.ku_arg h₂
  have hres := h.res_eq_of_eval hfaith hw₁ hc₁ hw₂ hc₂ hv
  have hl₁ := mem_logged (registry := registry) (cert := cert) (Ctx.mem_expand_of_mem h₁ rfl)
  have hl₂ := mem_logged (registry := registry) (cert := cert) (Ctx.mem_expand_of_mem h₂ rfl)
  rw [hres] at hl₁
  exact classRep_eq_of_logged hm hl₁ hl₂

/-- **One position of the trace read off a leaf concludes a `KU`**: two positions that conclude
it observe it at two slots of one class (`SolvedLaid.ku_observed`,
`SolvedPre.classRep_eq_of_ku`), laid out at one position. -/
theorem SolvedLaid.ku_unique (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    {i j : Nat} {R₁ R₂ : GLawfulProtocolRule Sig} {st₁ st₂ : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (R₁, st₁))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R₂, st₂)) {t : Sig.GTerm}
    (ht₁ : GFact.KU t ∈ conclusionsOf registry.theory R₁ st₁.valuation)
    (ht₂ : GFact.KU t ∈ conclusionsOf registry.theory R₂ st₂.valuation) : i = j := by
  obtain ⟨u₁, s₁, hs₁, hiv₁, hv₁⟩ := h.ku_observed hfaith hau hm hkl halone hi ht₁
  obtain ⟨u₂, s₂, hs₂, hiv₂, hv₂⟩ := h.ku_observed hfaith hau hm hkl halone hj ht₂
  have hrep := h.classRep_eq_of_ku hfaith hm hs₁ hs₂ (hv₁.trans hv₂.symm)
  rw [← hiv₁, ← hiv₂, laidRealization_iv_observed hs₁, laidRealization_iv_observed hs₂, hrep]

/-- An unfolded or ended chain leaves its start by an edge. -/
theorem edge_of_chainUnfolded {s d : TimeMetaId} {k l : Nat}
    (h : chainUnfolded X s k d l = true) : ∃ d' l', Constraint.edge s k d' l' ∈ X := by
  unfold chainUnfolded at h
  rcases Bool.or_eq_true_iff.mp h with he | he
  · exact ⟨d, l, List.contains_iff_mem.mp he⟩
  · obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp he
    cases c <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hcd
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hcd
    exact ⟨_, _, hc⟩

/-- **A `KD` the trace read off a leaf concludes is a node's, and a later node reads it**: the
step is a node's (an `fr` and the attacker's derivation of a `KU` conclude no `KD`), whose rule
logs nothing and concludes nothing else (the requirements of deconstruction before construction,
`DeconstructionFirst.kd_silent`), so an edge leaves the node (`Followed`, the leaf's chains having
ended or been unfolded) into a premise `KD` of a node of the same value
(`SolvedLaid.edge_facts`). -/
theorem SolvedLaid.kd_consumed (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KD t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ s n, Constraint.node s n ∈ X ∧ (laidRealization registry X cert).iv s = j ∧
      R = n.rule ∧ R.rule.actions = [] ∧ R.rule.conclusions.length = 1 ∧
      ∃ d n₂ l w, Constraint.node d n₂ ∈ X ∧ n₂.premise? l = some (.KD w) ∧
        Constraint.edge s 0 d l ∈ X ∧
        registry.theory.normTerm (w.eval (valuation registry (readCtx X))) = t := by
  rcases h.position_cases hfaith hau hm hj with rfl | ⟨s, n, hn, hiv, rfl, -⟩ |
      ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
  · simp [conclusionsOf, AttackerRules.fr, GFactPattern.evalT, GFactPattern.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · -- the rule concludes a `KD`: it logs nothing and concludes nothing else
    have hkd : DeconstructionFirst.concludesKD n.rule.rule = true := by
      obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
      refine List.any_eq_true.mpr ⟨P, hP, ?_⟩
      cases P <;> simp_all [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
        GFact.mapTerms, DeconstructionFirst.kdArg?]
    obtain ⟨hact, hlen⟩ := DeconstructionFirst.kd_silent
      (hok _ (mem_rules_of_stepRuleAt? hj)) hkd
    refine ⟨s, n, hn, hiv, rfl, hact, hlen, ?_⟩
    -- an edge leaves the node
    obtain ⟨k, d, l, he⟩ : ∃ k d l, Constraint.edge s k d l ∈ X := by
      obtain ⟨k, d, l, he | hc⟩ := hfo s n hn hact
      · exact ⟨k, d, l, he⟩
      · obtain ⟨d', l', he⟩ := edge_of_chainUnfolded (hun _ _ _ _ hc)
        exact ⟨k, d', l', he⟩
    obtain ⟨-, n₂, -, G, -, hn₂, -, hG, -⟩ := hu s k d l he
    obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
    have hfacts := h.edge_facts hu he
    rw [stepB_eq h.rules (by rw [hiv]; exact hj), stepB_eq h.rules hst₂] at hfacts
    -- the conclusion is the step's one conclusion, `KD t`
    obtain ⟨C, hC⟩ : ∃ C, (conclusionsOf registry.theory n.rule st.valuation)[k]? = some C := by
      revert hfacts
      cases (conclusionsOf registry.theory n.rule st.valuation)[k]? <;> simp
    have hk : k = 0 := by
      have := (List.getElem?_eq_some_iff.mp hC).1
      simp only [conclusionsOf, List.length_map] at this
      omega
    subst hk
    have hCt : C = .KD t := by
      have hone : (conclusionsOf registry.theory n.rule st.valuation).length = 1 := by
        simp [conclusionsOf, hlen]
      obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hone
      rw [hc] at hC ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
      rw [List.mem_singleton] at ht
      rw [← hC, ht]
    subst hCt
    rw [hC] at hfacts
    -- the premise it enters, of the node at the edge's end
    obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
    have hPl : (premisesOf registry.theory n₂.rule st₂.valuation)[l]? =
        some (P.evalT registry.theory st₂.valuation) := by
      simp [premisesOf, hP]
    rw [hPl] at hfacts
    simp only [decide_eq_true_eq] at hfacts
    have hPv := evalT_of_node (registry := registry) (X := X)
      (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP)) (fun x hx => hag₂ x hx)
    rw [← hfacts] at hPv
    cases P with
    | KD w₀ =>
        refine ⟨d, n₂, l, w₀.subst n₂.σ, hn₂, by simp [Checker.Node.premise?, hP,
          GFactPattern.subst], he, ?_⟩
        simp only [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
          registry.theory.normFact_eq, GFact.mapTerms, GFact.KD.injEq] at hPv
        exact hPv.symm
    | _ =>
        simp [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
          registry.theory.normFact_eq, GFact.mapTerms] at hPv
  · obtain ⟨-, hku⟩ := kuStep_rule hR
    obtain ⟨t', ht', -⟩ := hku _ _ ht
    cases ht'

/-! ## The criteria the leaf gives -/

/-- **The `KU` merge holds on the trace read off a leaf**: no two positions conclude one `KU`
(`SolvedLaid.ku_unique`). -/
theorem SolvedLaid.kuMerged (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true) :
    pairwiseOrderedB (mergedPairB isKUFact) (views registry (laidTrace registry X cert)) =
      true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      cases hc : (stepView registry.theory R₁ st₁).conclusions.contains (.KU t)
      · simp
      · exact absurd (h.ku_unique hfaith hau hm hkl halone hi hj (List.contains_iff_mem.mp hc) hf)
          (Nat.ne_of_lt hij)
  | _ => simp [isKUFact]

/-- **A node's `KD` premise is in the state at its slot**, and a premise there, in the leaf's
expansion (`Node.recordPremise`). -/
theorem kd_premise_mem_readCtx {d : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node d n ∈ X) {l : Nat} {w : Sig.GTermPattern}
    (hl : n.premise? l = some (.KD w)) :
    Constraint.factInState (.KD w) d ∈ readCtx X ∧ Constraint.premiseAt (.KD w) d ∈ readCtx X := by
  have hmem : GFactPattern.KD w ∈ n.premises := by
    unfold Checker.Node.premise? at hl
    unfold Checker.Node.premises
    obtain ⟨P, hP, hPe⟩ := Option.map_eq_some_iff.mp hl
    exact List.mem_map.mpr ⟨P, List.mem_of_getElem? hP, hPe⟩
  rw [readCtx_eq_flatMap hn]
  constructor <;> refine List.mem_flatMap.mpr ⟨_, hn, ?_⟩ <;>
    simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append,
      List.mem_flatMap, List.mem_map] <;>
    exact .inr (.inl ⟨_, hmem, by simp [Node.recordPremise]⟩)

/-- **A value without fresh names is of a pattern without fresh names**, at values of its
variables without fresh names. -/
theorem freshFree_of_eval {TSig : GTermSignature} {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, (p.eval tv).freshFree = true →
      p.freshFree = true ∧ ∀ m ∈ p.metas, (tv m).freshFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; exact ⟨rfl, fun m' hm' => by simp at hm'; subst hm'; exact h⟩
  | fresh _ => intro h; simp [GTermPattern.eval, GTerm.freshFree] at h
  | const _ => intro _; exact ⟨rfl, by simp⟩
  | func f args ih =>
      intro h
      rw [GTermPattern.eval_func, GTerm.freshFree_func, List.all_eq_true] at h
      refine ⟨?_, fun m hm => ?_⟩
      · rw [GTermPattern.freshFree_func, List.all_eq_true]
        exact fun q hq => (ih q hq (h _ (List.mem_map_of_mem hq))).1
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h _ (List.mem_map_of_mem hq))).2 m hmq

/-- **The value of a leaf's pattern is its resolution's under the names of the open variables**,
normal, where the leaf applies no destructor. -/
theorem SolvedPre.normTerm_eval (h : SolvedPre registry X cert) {w : Sig.GTermPattern}
    (hwc : w.constructorOnly = true) :
    registry.theory.normTerm (w.eval (valuation registry (readCtx X))) =
      ((leafView registry X cert).res w).eval (openNames registry (readCtx X)) := by
  have hθ : ∀ m, registry.theory.normTerm (openNames registry (readCtx X) m) =
      openNames registry (readCtx X) m := by
    intro m
    obtain ⟨hfr, hco, -⟩ := registry.theory.constructorStructural_sound h.structural
    unfold openNames
    split
    · exact hco _
    · exact hfr _
  have hsh : Passes ShapeTest.scope (readCtx X) := h.shape.expand
  rw [eval_valuation, normTerm_eval_of_constructorOnly h.structural hθ _
    (hsh.resolveN_constructorOnly registry.theory _ hwc)]
  rfl

/-- **A variable whose name has no fresh name is one the leaf sorts public**, and the forbidden
pattern of fresh names reads it so (`constMetas`, `closeUnderDefs`). -/
theorem isPub_of_openNames {m : TermMetaId}
    (hm : (openNames registry (readCtx X) m).freshFree = true) :
    (closeUnderDefs (ctxDefs registry.theory (readCtx X))
      ((ctxDefs registry.theory (readCtx X)).length + 1)
        (ForbiddenPattern.constMetas (readCtx X))).contains m = true := by
  unfold openNames at hm
  split at hm
  · rename_i i hi
    obtain ⟨hlt, hget, -⟩ := List.idxOf?_eq_some_iff.mp hi
    have hmem := hget ▸ List.getElem_mem hlt
    simp only [publicVars] at hmem
    rw [List.mem_mergeSort] at hmem
    obtain ⟨c, hc, hcm⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp hmem)
    cases c with
    | termCondition tc =>
        cases tc with
        | isConst q =>
            simp only at hcm
            split at hcm
            · rename_i m' hm'
              simp only [Option.some.injEq] at hcm
              have hmm : m' = m := by cases m'; cases m; simp_all
              subst hmm
              obtain ⟨m₀, rfl⟩ := eq_metaVar_of_resolveN hm'
              simp only [closeUnderDefs, List.contains_iff_mem, List.mem_append,
                List.mem_filterMap]
              refine .inr ⟨m₀, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, ?_⟩
              rw [hm']
            · cases hcm
        | _ => simp at hcm
    | _ => simp at hcm
  · simp [GTerm.freshFree] at hm

/-- **Fresh names hold on the trace read off a leaf**: a `KD` a step concludes is read by a node
whose premise the leaf records in a state (`SolvedLaid.kd_consumed`); its pattern resolves to one
without fresh names whose variables the leaf sorts public, where the value has no fresh name
(every other open variable gets a fresh name, `openNames`), which the forbidden pattern of fresh
names reads (`kdFreshShape`), and that closes the leaf. -/
theorem SolvedLaid.kdFreshNamed (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    {D : CriteriaData Sig}
    (hkf : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns)
    (hpat : patternCloses D X = false) :
    (views registry (laidTrace registry X cert)).all kdHasFreshNameB = true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨R, st, hst, rfl⟩ := h.view_of_getElem? hj
  simp only [kdHasFreshNameB, List.all_eq_true]
  intro f hf
  cases f with
  | KD t =>
      cases hft : t.freshFree
      · simp [hft]
      · exfalso
        obtain ⟨-, -, -, -, -, -, -, d, n₂, l, w, hn₂, hl, -, hwt⟩ :=
          h.kd_consumed hfaith hau hm hu hfo hun hok hst hf
        have hfs := (kd_premise_mem_readCtx hn₂ hl).1
        -- the pattern applies no destructor
        have hwc : w.constructorOnly = true := by
          have := h.shape.expand _ hfs
          exact GTermPattern.constructorOnly_of_scope (by simpa [Constraint.passes] using this)
        rw [h.normTerm_eval hwc] at hwt
        subst hwt
        obtain ⟨hqf, hqm⟩ := freshFree_of_eval _ hft
        -- the forbidden pattern reads the `KD` in the state
        have hcl : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape X = true := by
          unfold ForbiddenPattern.resolvedFactCheck
          refine List.any_eq_true.mpr ⟨_, hfs, ?_⟩
          simp only [kdFreshShape]
          split
          · rename_i hmeta
            have hres : (leafView registry X cert).res w = w := by
              change resolveN _ _ w = w
              rw [resolveN_eq_subst]
              exact subst_eq_self w fun m hm => by simp_all
            rw [hres] at hqf
            simp only [Bool.and_eq_true]
            exact ⟨hqf, hwc⟩
          · simp only [Bool.and_eq_true, List.all_eq_true]
            refine ⟨⟨hqf, h.shape.expand.resolveN_constructorOnly registry.theory _ hwc⟩,
              fun m hm => isPub_of_openNames (hqm m hm)⟩
        have : patternCloses D X = true :=
          List.any_eq_true.mpr ⟨_, hkf, hcl⟩
        rw [hpat] at this
        cases this
  | _ => rfl

/-- **A pattern whose value is an application resolves to an application of its head**, with as
many arguments: an open variable's name is no application. -/
theorem res_func_of_eval {T : Sig.TermValuation} (hT : ∀ m, ∀ f args, T m ≠ .func f args)
    {q : Sig.GTermPattern} {f : Sig.FunSym} {args : List Sig.GTerm} (h : q.eval T = .func f args) :
    ∃ ps, q = .func f ps ∧ ps.length = args.length := by
  cases q with
  | metaVar m => exact absurd h (hT m f args)
  | fresh _ | const _ => simp [GTermPattern.eval] at h
  | func g ps =>
      rw [GTermPattern.eval_func, GTerm.func.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ps, rfl, by simp⟩

/-- **Pairing holds on the trace read off a leaf**: a `coerce` is a node's (`fr` and the
attacker's derivation of a `KU` are no `coerce`), whose `KD` premise the leaf records at its
slot; where its `KU` is of a transparent application, the premise's pattern resolves to one, and
the forbidden pattern of pairing (`illegalCoerceShape`) closes the leaf. -/
theorem SolvedLaid.noTransparentCoerce (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hpat : patternCloses D X = false) :
    (views registry (laidTrace registry X cert)).all (noTransparentCoerceB D.transparent) =
      true := by
  rw [List.all_eq_true]
  intro v hv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨R, st, hst, rfl⟩ := h.view_of_getElem? hj
  simp only [noTransparentCoerceB, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true]
  by_cases hco : R = AttackerRules.coerce Sig
  swap
  · exact .inl hco
  right
  intro f hf
  cases f with
  | KU t =>
      cases htt : transparentB D.transparent t
      · simp [htt]
      · exfalso
        subst hco
        rcases h.position_cases hfaith hau hm hst with hfr | ⟨s, n, hn, -, hR, hag⟩ |
            ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
        · exact absurd (congrArg (fun r => r.rule.name) hfr) (by
            simp [AttackerRules.fr, AttackerRules.coerce])
        · -- the node's `KU` is of its premise's term
          have hx : AttackerRules.x_id ∈ n.rule.rule.params := by
            rw [← hR]; simp [AttackerRules.coerce]
          have hft : GFact.KU t = (GFactPattern.KU (n.σ AttackerRules.x_id)).evalT registry.theory
              (valuation registry (readCtx X)) := by
            have hc : GFact.KU t = (GFactPattern.KU AttackerRules.x).evalT registry.theory
                st.valuation := by
              simpa [stepView, conclusionsOf, AttackerRules.coerce] using hf
            rw [hc, evalT_of_node (registry := registry) (X := X) (n := n) (P := .KU AttackerRules.x)
              (by simpa using hx) (fun y hy => hag y hy)]
            rfl
          simp only [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
            GFact.mapTerms, GFact.KU.injEq] at hft
          -- its premise, recorded at its slot
          have hl : n.premise? 0 = some (.KD (n.σ AttackerRules.x_id)) := by
            simp [Checker.Node.premise?, ← hR, AttackerRules.coerce, GFactPattern.subst]
          have hpr := (kd_premise_mem_readCtx hn hl).2
          have hq := h.shape.expand _ hpr
          have hqc : (n.σ AttackerRules.x_id).constructorOnly = true :=
            GTermPattern.constructorOnly_of_scope (by simpa [Constraint.passes] using hq)
          rw [h.normTerm_eval hqc] at hft
          -- an application of a transparent head
          cases t with
          | func f args =>
              obtain ⟨ps, hps, hlen⟩ := res_func_of_eval (fun m f args => openNames_ne_func m f args)
                hft.symm
              have hmem : (f, args.length) ∈ heads.map fun h => (h.f, h.arity) := by
                rw [← htr]; simpa [transparentB] using htt
              obtain ⟨hd, hhd, hhe⟩ := List.mem_map.mp hmem
              simp only [Prod.mk.injEq] at hhe
              have hcl : ForbiddenPattern.resolvedStepCheck registry.theory
                  (illegalCoerceShape registry heads) X = true := by
                unfold ForbiddenPattern.resolvedStepCheck
                refine List.any_eq_true.mpr ⟨_, ruleAt_mem_readCtx hn, ?_⟩
                simp only [illegalCoerceShape, ← hR, decide_true, Bool.true_and, Bool.or_eq_true,
                  List.any_eq_true]
                refine .inr ⟨.KD (n.σ AttackerRules.x_id), List.mem_filterMap.mpr ⟨_, hpr, by simp⟩, ?_⟩
                have htp : transparentPattern registry heads (.func f ps) = true :=
                  List.any_eq_true.mpr ⟨hd, hhd, by simp [hhe.1, hhe.2, hlen]⟩
                change resolvesTransparent registry heads
                  (resolveN (ctxDefs registry.theory (readCtx X))
                    ((ctxDefs registry.theory (readCtx X)).length + 1))
                  (n.σ AttackerRules.x_id) = true
                have hres : resolveN (ctxDefs registry.theory (readCtx X))
                    ((ctxDefs registry.theory (readCtx X)).length + 1) (n.σ AttackerRules.x_id) =
                      .func f ps := hps
                cases hσ : n.σ AttackerRules.x_id with
                | metaVar m =>
                    rw [hσ] at hres
                    simp only [resolvesTransparent, hres, htp]
                | func g qs =>
                    rw [hσ, resolveN_eq_subst, GTermPattern.subst_func] at hres
                    simp only [GTermPattern.func.injEq] at hres
                    obtain ⟨rfl, hqs⟩ := hres
                    have hlq : qs.length = ps.length := by rw [← hqs, List.length_map]
                    simp only [resolvesTransparent, transparentPattern, List.any_eq_true,
                      Bool.and_eq_true, beq_iff_eq]
                    exact ⟨hd, hhd, hhe.1, by rw [hlq, hlen, hhe.2]⟩
                | fresh _ | const _ =>
                    rw [hσ, resolveN_eq_subst] at hres
                    simp [GTermPattern.subst] at hres
              have : patternCloses D X = true := List.any_eq_true.mpr ⟨_, hic, hcl⟩
              rw [hpat] at this
              cases this
          | _ => simp [transparentB] at htt
        · exact (kuStep_rule hR).1 rfl
  | _ => rfl

/-! ## Deconstruction before construction: a `KU` after a `KD` -/

/-- **A node whose rule logs nothing has an edge from its slot**, where the leaf's chains have
ended or were unfolded (`Followed`). -/
theorem edge_of_followed (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    {s : TimeMetaId} {n : Checker.Node Sig} (hn : Constraint.node s n ∈ X)
    (hact : n.rule.rule.actions = []) : ∃ k d l, Constraint.edge s k d l ∈ X := by
  obtain ⟨k, d, l, he | hc⟩ := hfo s n hn hact
  · exact ⟨k, d, l, he⟩
  · obtain ⟨d', l', he⟩ := edge_of_chainUnfolded (hun _ _ _ _ hc)
    exact ⟨k, d', l', he⟩

/-- **An edge leaves a conclusion of the step at its source's time point**. -/
theorem SolvedLaid.edge_conclusion_isSome (h : SolvedLaid registry X cert) (hu : EdgesUnified X)
    {s d : TimeMetaId} {k l : Nat} (he : Constraint.edge s k d l ∈ X)
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hs : stepRuleAt? registry (laidTrace registry X cert)
      ((laidRealization registry X cert).iv s) = some (R, st)) :
    ((conclusionsOf registry.theory R st.valuation)[k]?).isSome = true := by
  obtain ⟨-, n₂, -, -, -, hn₂, -, -, -⟩ := hu s k d l he
  obtain ⟨st₂, hst₂, -⟩ := h.stepOfNode hn₂
  have hfacts := h.edge_facts hu he
  rw [stepB_eq h.rules hs, stepB_eq h.rules hst₂] at hfacts
  revert hfacts
  cases (conclusionsOf registry.theory R st.valuation)[k]? <;> simp

/-- **An edge from a conclusion `KD t` enters a node's premise `KD` of a pattern of value `t`**
(`SolvedLaid.edge_facts`). -/
theorem SolvedLaid.edge_into_kd (h : SolvedLaid registry X cert) (hu : EdgesUnified X)
    {s d : TimeMetaId} {k l : Nat} (he : Constraint.edge s k d l ∈ X)
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hs : stepRuleAt? registry (laidTrace registry X cert)
      ((laidRealization registry X cert).iv s) = some (R, st)) {t : Sig.GTerm}
    (hk : (conclusionsOf registry.theory R st.valuation)[k]? = some (.KD t)) :
    ∃ n₂ w, Constraint.node d n₂ ∈ X ∧ n₂.premise? l = some (.KD w) ∧
      registry.theory.normTerm (w.eval (valuation registry (readCtx X))) = t := by
  obtain ⟨-, n₂, -, G, -, hn₂, -, hG, -⟩ := hu s k d l he
  obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
  have hfacts := h.edge_facts hu he
  rw [stepB_eq h.rules hs, stepB_eq h.rules hst₂, hk] at hfacts
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
  have hPl : (premisesOf registry.theory n₂.rule st₂.valuation)[l]? =
      some (P.evalT registry.theory st₂.valuation) := by
    simp [premisesOf, hP]
  rw [hPl] at hfacts
  simp only [decide_eq_true_eq] at hfacts
  have hPv := evalT_of_node (registry := registry) (X := X)
    (Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP)) (fun x hx => hag₂ x hx)
  rw [← hfacts] at hPv
  cases P with
  | KD w₀ =>
      refine ⟨n₂, w₀.subst n₂.σ, hn₂, by simp [Checker.Node.premise?, hP, GFactPattern.subst], ?_⟩
      simp only [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
        registry.theory.normFact_eq, GFact.mapTerms, GFact.KD.injEq] at hPv
      exact hPv.symm
  | _ =>
      simp [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
        registry.theory.normFact_eq, GFact.mapTerms] at hPv

/-- **A rule recorded at a slot of the leaf's expansion is a node's there**, where the leaf records
no step loosely (`NoRule`). -/
theorem node_of_ruleAt (hnr : NoRule X) {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : Constraint.ruleAt R s ∈ readCtx X) : ∃ n, Constraint.node s n ∈ X ∧ n.rule = R := by
  rcases Ctx.mem_expand h with hX | ⟨s', n, hn, hc⟩ | ⟨_, _, _, _, -, hc⟩
  · have := hnr _ hX
    simp at this
  · simp only [Node.record, List.mem_cons, Constraint.ruleAt.injEq, List.mem_append,
      List.mem_flatMap, List.mem_map] at hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · exact ⟨n, hn, rfl⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · cases hc

/-- **Where no ordering is pending, a `KD` of a non-transparent application in the state of a
step comes with a `coerce` at every other slot that logs the `KU` of its term**
(`kdBeforeKuMoves`). -/
theorem coerced_of_kdBeforeKuMoves_nil {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    {w a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : Constraint.factInState (.KD w) i ∈ readCtx X)
    (hj : Constraint.observed (.KU a) j ∈ readCtx X)
    (hwa : (Resolved.of registry (readCtx X)).res a = (Resolved.of registry (readCtx X)).res w)
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx X)).res w) = true)
    (hij : i ≠ j) :
    Constraint.ruleAt (AttackerRules.coerce Sig) j ∈ readCtx X := by
  have hk : ((Resolved.of registry (readCtx X)).res w, w, i, true) ∈
      (readCtx X).filterMap fun c => match c with
        | .factInState (.KD t) i => some ((Resolved.of registry (readCtx X)).res t, t, i, true)
        | .conclusionAt (.KD t) i =>
            some ((Resolved.of registry (readCtx X)).res t, t, i, false)
        | _ => none :=
    List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  unfold kdBeforeKuMoves at h
  simp only [readCtx_idem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
  simp only [hwa, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
  have hn := List.filterMap_eq_nil_iff.mp hl _ hk
  -- the move is pending unless the slot of the `KU` has the `coerce`
  by_contra hno
  simp [hij] at hn
  exact hno hn.1

/-- **The walk closed from a pattern that is no application is the identity**: a destruction whose
`KD` premise is no application concludes it. -/
theorem walkClosed_of_not_func {rules : List (GLawfulProtocolRule Sig)} {ρ c : Sig.GTermPattern}
    {keys : List Sig.GTermPattern} (hc : ∀ g cs, c ≠ .func g cs)
    (h : DeconstructionFirst.walkClosed rules ρ DeconstructionFirst.walkFuel c keys = true) :
    ρ = c := by
  rw [show DeconstructionFirst.walkFuel = 31 + 1 from rfl] at h
  cases c with
  | func g cs => exact absurd rfl (hc g cs)
  | _ => simpa [DeconstructionFirst.walkClosed, eq_comm] using h

/-- The value of a pattern that is an application is an application. -/
theorem eval_subst_func {σ : TermMetaId → Sig.GTermPattern} {tv : Sig.TermValuation}
    {T : GTheory Sig} {g : Sig.FunSym} {cs : List Sig.GTermPattern}
    (hT : T.constructorStructural = true) (hg : Sig.isDestructor g = false) :
    ∃ f args, T.normTerm (((GTermPattern.func g cs).subst σ).eval tv) = .func f args := by
  obtain ⟨-, -, harg⟩ := T.constructorStructural_sound hT
  rw [GTermPattern.subst_func, GTermPattern.eval_func, harg g hg]
  exact ⟨_, _, rfl⟩

/-- **A `KD` of a name read by a node reaches a `coerce` that logs its `KU`**, so where the leaf
observes the `KU` of the name at a slot laid out at a position whose step is no `coerce`, no node
reads the `KD`: the node is a `coerce`, whose `KU` the merges put in the class of that slot
(`SolvedPre.classRep_eq_of_ku`), or a destruction of a variable carrier, which concludes the
`KD` (`walkClosed_of_not_func`) and logs nothing, so an edge leaves it (`Followed`) into a later
node's `KD` premise; the equality check concludes nothing, so no edge leaves it.  By induction on
the distance to the end of the trace. -/
theorem SolvedLaid.forward (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st))
    (hco : R ≠ AttackerRules.coerce Sig) {u : Sig.GTermPattern} {sj : TimeMetaId}
    (hs : Constraint.formula (.atom true (.action (.KU u) sj)) ∈ X)
    (hiv : (laidRealization registry X cert).iv sj = j) {t : Sig.GTerm}
    (hut : registry.theory.normTerm (u.eval (valuation registry (readCtx X))) = t)
    (hnf : ∀ f args, t ≠ .func f args) :
    ∀ (n : Nat) (d : TimeMetaId) (n₂ : Checker.Node Sig) (l : Nat) (w : Sig.GTermPattern),
      (laidTrace registry X cert).length - (laidRealization registry X cert).iv d ≤ n →
      Constraint.node d n₂ ∈ X → n₂.premise? l = some (.KD w) →
      registry.theory.normTerm (w.eval (valuation registry (readCtx X))) = t → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d n₂ l w hn hn₂ hl hwt
  obtain ⟨st₂, hst₂, hag₂⟩ := h.stepOfNode hn₂
  have hmem := mem_rules_of_stepRuleAt? hst₂
  unfold Checker.Node.premise? at hl
  obtain ⟨P₀, hP₀, hP₀e⟩ := Option.map_eq_some_iff.mp hl
  cases P₀ with
  | KD w₀ =>
      simp only [GFactPattern.subst, GFactPattern.KD.injEq] at hP₀e
      subst hP₀e
      have hreads : DeconstructionFirst.readsKD n₂.rule.rule = true :=
        List.any_eq_true.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
      rcases DeconstructionFirst.kd_reader (hok _ hmem) hreads with hrc | hrq |
          ⟨c, keys, ρ, hdes, hwalk⟩
      · -- a `coerce`: its `KU` is in the class of the slot, whose step is no `coerce`
        have hw₀ : w₀ = AttackerRules.x := by
          rw [hrc] at hP₀
          match l, hP₀ with
          | 0, h₀ =>
              simp only [AttackerRules.coerce, List.getElem?_cons_zero, Option.some.injEq,
                GFactPattern.KD.injEq] at h₀
              exact h₀.symm
          | _ + 1, h₀ => simp [AttackerRules.coerce] at h₀
        subst hw₀
        have hA : GActionPattern.KU AttackerRules.x ∈ n₂.rule.rule.actions := by
          rw [hrc]; simp [AttackerRules.coerce]
        obtain ⟨C, hC, hAC⟩ := hau d n₂ hn₂ _ (List.mem_map.mpr ⟨_, hA, rfl⟩)
        have hev := hAC _ h.unifies
        cases C with
        | KU c =>
            simp only [GActionPattern.subst, GActionPattern.eval, GAction.KU.injEq] at hev
            have hct : registry.theory.normTerm (c.eval (valuation registry (readCtx X))) = t := by
              rw [← hev]; exact hwt
            have hrep := h.classRep_eq_of_ku hfaith hm hC hs (hct.trans hut.symm)
            have hivd : (laidRealization registry X cert).iv d = j := by
              rw [laidRealization_iv_observed hC, hrep, ← laidRealization_iv_observed hs, hiv]
            rw [hivd, hj] at hst₂
            simp only [Option.some.injEq, Prod.mk.injEq] at hst₂
            exact hco (hst₂.1.trans hrc)
        | _ => simp [GActionPattern.subst, GActionPattern.eval] at hev
      · -- the equality check concludes nothing, so no edge leaves it
        obtain ⟨k, d', l', he⟩ := edge_of_followed hfo hun hn₂ (by rw [hrq]; rfl)
        have := h.edge_conclusion_isSome hu he hst₂
        simp [conclusionsOf, hrq, AttackerRules.iequality] at this
      · -- a destruction of a variable carrier concludes the `KD`, and an edge leaves it
        obtain ⟨hact, hconc, hkd⟩ := VariableWalk.destruction?_spec hdes
        have hc : w₀ = c := by
          have : w₀ ∈ n₂.rule.rule.premises.filterMap DeconstructionFirst.kdArg? :=
            List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hP₀, rfl⟩
          rw [hkd] at this
          exact List.mem_singleton.mp this
        subst hc
        have hnc : ∀ g cs, w₀ ≠ .func g cs := by
          rintro g cs rfl
          have hwc : ((GTermPattern.func g cs).subst n₂.σ).constructorOnly = true := by
            have := h.shape.expand _ (kd_premise_mem_readCtx hn₂ (l := l)
              (w := (GTermPattern.func g cs).subst n₂.σ)
              (by simp [Checker.Node.premise?, hP₀, GFactPattern.subst])).1
            exact GTermPattern.constructorOnly_of_scope (by simpa [Constraint.passes] using this)
          rw [GTermPattern.subst_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
            Bool.not_eq_true'] at hwc
          obtain ⟨f, args, hfa⟩ := eval_subst_func (σ := n₂.σ)
            (tv := valuation registry (readCtx X)) (cs := cs) h.structural hwc.1
          exact hnf f args (hwt ▸ hfa)
        have hρ := walkClosed_of_not_func hnc hwalk
        subst hρ
        obtain ⟨k, d', l', he⟩ := edge_of_followed hfo hun hn₂ hact
        have hks := h.edge_conclusion_isSome hu he hst₂
        have hk0 : k = 0 := by
          simp only [conclusionsOf, hconc, List.map_cons, List.map_nil] at hks
          cases k with
          | zero => rfl
          | succ k => simp at hks
        subst hk0
        have hck : (conclusionsOf registry.theory n₂.rule st₂.valuation)[0]? =
            some (.KD t) := by
          have hx := evalT_of_node (registry := registry) (X := X) (n := n₂)
            (P := .KD ρ) (fun x hx => Checker.Node.mem_params_of_premise
              (List.mem_of_getElem? hP₀) x (by simpa using hx)) (fun x hx => hag₂ x hx)
          simp only [conclusionsOf, hconc, List.map_cons, List.map_nil,
            List.getElem?_cons_zero, Option.some.injEq]
          rw [hx]
          simp only [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
            registry.theory.normFact_eq, GFact.mapTerms, hwt]
        obtain ⟨n₃, w₃, hn₃, hl₃, hwt₃⟩ := h.edge_into_kd hu he hst₂ hck
        have hlt := h.edge_lt hu he
        have hlen := lt_length_of_stepRuleAt? hst₂
        exact ih _ (by omega) d' n₃ l' w₃ le_rfl hn₃ hl₃ hwt₃
  | _ => simp [GFactPattern.subst] at hP₀e

/-- **A step of the trace read off a leaf that concludes the `KU` of a term another step concludes
the `KD` of is a `coerce`**, or the term is transparent.  The `KD` is read by a node, at a premise
the leaf records in a state (`SolvedLaid.kd_consumed`), and the `KU` is observed at a slot laid out
at the step's position (`SolvedLaid.ku_observed`).  For an application, of a head that is not
transparent, no ordering move being pending, the step there is a `coerce`
(`coerced_of_kdBeforeKuMoves_nil`), or the reader is at that slot, and reads a `KD` and concludes a
`KU`, which only a `coerce` does (`DeconstructionFirst.ku_classified`).  For a name, the readers
pass the `KD` on to a `coerce` in the class of that slot (`SolvedLaid.forward`). -/
theorem SolvedLaid.coerce_of_ku_kd (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hnr : NoRule X)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    {i j : Nat} {Ri Rj : GLawfulProtocolRule Sig} {sti stj : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (Ri, sti))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (Rj, stj)) {t : Sig.GTerm}
    (hkd : GFact.KD t ∈ conclusionsOf registry.theory Ri sti.valuation)
    (hku : GFact.KU t ∈ conclusionsOf registry.theory Rj stj.valuation)
    (htr : transparentB D.transparent t = false) :
    Rj = AttackerRules.coerce Sig := by
  by_contra hco
  obtain ⟨-, -, -, -, -, -, -, d, n₂, l, w, hn₂, hl, -, hwt⟩ :=
    h.kd_consumed hfaith hau hm hu hfo hun hok hi hkd
  obtain ⟨u, sj, hs, hivj, hut⟩ := h.ku_observed hfaith hau hm hkl halone hj hku
  -- the step at the slot of the `KU` is a node's of the rule of a node there
  have hstep : ∀ {n' : Checker.Node Sig}, Constraint.node sj n' ∈ X → Rj = n'.rule := by
    intro n' hn'
    obtain ⟨st', hst', -⟩ := h.stepOfNode hn'
    rw [hivj, hj] at hst'
    simp only [Option.some.injEq, Prod.mk.injEq] at hst'
    exact hst'.1
  cases t with
  | func f args =>
      have hfs := (kd_premise_mem_readCtx hn₂ hl).1
      have hwc : w.constructorOnly = true := by
        have := h.shape.expand _ hfs
        exact GTermPattern.constructorOnly_of_scope (by simpa [Constraint.passes] using this)
      have hwt₀ := hwt
      rw [h.normTerm_eval hwc] at hwt
      obtain ⟨ps, hps, hlen⟩ := res_func_of_eval (fun m f args => openNames_ne_func m f args) hwt
      -- the `KU` and the `KD` are of one term after the definitions
      obtain ⟨huw, huc⟩ := h.ku_arg hs
      have hww : PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) w :=
        patWithin_of_constraintArgs registry hfs (by simp [constraintArgs, factArgs])
      have hres := h.res_eq_of_eval hfaith huw huc hww hwc (hut.trans hwt₀.symm)
      have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
        rw [Resolved.of_res]; rfl
      -- of an application of a head that is not transparent
      have hfd : Sig.isDestructor f = false := by
        have := (h.shape.expand.resolveN_constructorOnly registry.theory
          ((ctxDefs registry.theory (readCtx X)).length + 1) hwc)
        change ((leafView registry X cert).res w).constructorOnly = true at this
        rw [hps, GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hnt : nonTransparentHead registry D.transparent
          ((Resolved.of registry (readCtx X)).res w) = true := by
        rw [hRes, hps]
        have htr' : (f, args.length) ∉ D.transparent := by
          simpa [transparentB] using htr
        simp [nonTransparentHead, hargwise f hfd, hlen, htr']
      by_cases hds : d = sj
      · -- the reader is at the slot: it reads a `KD` and concludes a `KU`, a `coerce`
        subst hds
        have hRj := hstep hn₂
        have hmem := mem_rules_of_stepRuleAt? hj
        have hcku : DeconstructionFirst.concludesKU Rj.rule = true := by
          obtain ⟨P, hP, hPt⟩ := List.mem_map.mp hku
          refine List.any_eq_true.mpr ⟨P, hP, ?_⟩
          cases P <;> simp_all [GFactPattern.evalT, GFactPattern.eval,
            registry.theory.normFact_eq, GFact.mapTerms, DeconstructionFirst.kuArg?]
        obtain ⟨P, hP, hPe⟩ := Option.map_eq_some_iff.mp hl
        rw [← hRj] at hP
        have hPkd : ∃ q, P = .KD q := by
          cases P <;> simp [GFactPattern.subst] at hPe
          exact ⟨_, rfl⟩
        obtain ⟨q, rfl⟩ := hPkd
        rcases DeconstructionFirst.ku_classified (hok _ hmem) hcku with hc | hc | hc |
            ⟨g, -, hg⟩
        · exact hco hc
        · rw [hc] at hP; simp [AttackerRules.pub] at hP
        · rw [hc] at hP
          match l, hP with
          | 0, h₀ => simp [AttackerRules.genFresh] at h₀
          | _ + 1, h₀ => simp [AttackerRules.genFresh] at h₀
        · rw [hg] at hP
          simp only [AttackerRules.kuApplyRule, List.map_map, List.getElem?_map] at hP
          obtain ⟨_, -, h₀⟩ := Option.map_eq_some_iff.mp hP
          simp at h₀
      · -- the slot of the `KU` has a `coerce`
        have hwa : (Resolved.of registry (readCtx X)).res u =
            (Resolved.of registry (readCtx X)).res w := by
          rw [hRes]; exact hres
        have hco' := coerced_of_kdBeforeKuMoves_nil hen hmoves hfs
          (Ctx.mem_expand_of_mem hs rfl) hwa hnt hds
        obtain ⟨n', hn', hn'r⟩ := node_of_ruleAt hnr hco'
        exact hco ((hstep hn').trans hn'r)
  | fresh _ =>
      exact h.forward hfaith hau hm hu hfo hun hok hj hco hs hivj hut (by simp) _ d n₂ l w
        le_rfl hn₂ hl hwt
  | const _ =>
      exact h.forward hfaith hau hm hu hfo hun hok hj hco hs hivj hut (by simp) _ d n₂ l w
        le_rfl hn₂ hl hwt

/-- **Deconstruction before construction on the trace read off a leaf**, where its first half
holds: its second half does (`SolvedLaid.coerce_of_ku_kd`). -/
theorem SolvedLaid.deconstructionFirst (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hnr : NoRule X)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    (hfirst : pairwiseOrderedB kdAfterKuPairB (views registry (laidTrace registry X cert)) =
      true) :
    pairwiseOrderedB (deconstructionFirstPairB D.transparent)
      (views registry (laidTrace registry X cert)) = true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  refine deconstructionFirstPairB_of (pairwiseOrderedB_getElem? hfirst hij ha hb)
    fun t hkd hku => ?_
  obtain ⟨Ri, sti, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨Rj, stj, hj, rfl⟩ := h.view_of_getElem? hb
  cases htr : transparentB D.transparent t
  · exact .inl (h.coerce_of_ku_kd hfaith hau hm hu hfo hun hok hkl halone hnr hargwise hen hmoves
      hi hj hkd hku htr)
  · exact .inr rfl

/-! ## The `KD` merge, and no `KD` after a `KU` -/

/-- **A `KD` the trace read off a leaf concludes is recorded at a slot laid out at its position**,
where the leaf records every conclusion `KD` of its nodes (`KDRecorded`): the step is a node's
(`SolvedLaid.position_cases`), whose conclusion the leaf records at its slot as a fact of one value
under every solution of its equations, the construction's valuation among them. -/
theorem SolvedLaid.kd_recorded (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkr : KDRecorded X)
    {j : Nat} {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) {t : Sig.GTerm}
    (ht : GFact.KD t ∈ conclusionsOf registry.theory R st.valuation) :
    ∃ q s, Constraint.conclusionAt (.KD q) s ∈ X ∧
      (laidRealization registry X cert).iv s = j ∧
      registry.theory.normTerm (q.eval (valuation registry (readCtx X))) = t := by
  rcases h.position_cases hfaith hau hm hj with rfl | ⟨s, n, hn, hiv, rfl, hag⟩ |
      ⟨u, s₀, t₀, -, -, -, rfl, hR⟩
  · simp [conclusionsOf, AttackerRules.fr, GFactPattern.evalT, GFactPattern.eval,
      registry.theory.normFact_eq, GFact.mapTerms] at ht
  · obtain ⟨P, hP, hPt⟩ := List.mem_map.mp ht
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hP
    have hPv := evalT_of_node (registry := registry) (X := X) (n := n)
      (Checker.Node.mem_params_of_conclusion hP) (fun x hx => hag x hx)
    cases P with
    | KD c =>
        have hck : n.conclusion? k = some (.KD (c.subst n.σ)) := by
          simp [Checker.Node.conclusion?, hk, GFactPattern.subst]
        obtain ⟨G, hG, hu⟩ := hkr s n hn k _ hck
        have hev := hu _ h.unifies
        cases G with
        | KD q =>
            refine ⟨q, s, hG, hiv, ?_⟩
            simp only [GFactPattern.eval, GFact.KD.injEq] at hev
            rw [hPv] at hPt
            simpa [GFactPattern.subst, GFactPattern.evalT, GFactPattern.eval,
              registry.theory.normFact_eq, GFact.mapTerms, hev] using hPt
        | _ => simp [GFactPattern.eval] at hev
    | _ =>
        simp [GFactPattern.evalT, GFactPattern.eval, registry.theory.normFact_eq,
          GFact.mapTerms] at hPt
  · obtain ⟨-, hku⟩ := kuStep_rule hR
    obtain ⟨t', ht', -⟩ := hku _ _ ht
    cases ht'

/-- **The conclusions `KD` the merges read**: every conclusion `KD` the leaf's expansion records,
with what its pattern resolves to, and its slot (`mergeMoves`). -/
def kdConcludedList (registry : GRuleRegistry Sig) (ctx : Ctx Sig) :
    List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .conclusionAt (.KD t) s => some ((Resolved.of registry ctx).res t, t, s)
    | _ => none

/-- **The merges of two conclusions of one `KD` are done where no merge move is pending.** -/
theorem kdMergePairs_nil {D : CriteriaData Sig} (hkd : D.kdUnique = true)
    (h : mergeMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []) :
    mergePairs (readCtx X) (kdConcludedList registry (readCtx X)) = [] := by
  unfold mergeMoves at h
  simp only [readCtx_idem, hkd, ↓reduceIte, List.append_eq_nil_iff, List.map_eq_nil_iff] at h
  exact h.2

/-- A recorded conclusion `KD` is one the merges read. -/
theorem mem_kdConcludedList {q : Sig.GTermPattern} {s : TimeMetaId}
    (h : Constraint.conclusionAt (.KD q) s ∈ readCtx X) :
    ((Resolved.of registry (readCtx X)).res q, q, s) ∈ kdConcludedList registry (readCtx X) :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- The term of a recorded conclusion `KD` of the leaf is within the construction's names, and
applies no destructor. -/
theorem SolvedPre.kd_arg (h : SolvedPre registry X cert) {q : Sig.GTermPattern} {s : TimeMetaId}
    (hX : Constraint.conclusionAt (.KD q) s ∈ X) :
    PatWithin (openBase registry (readCtx X)) (usedNames registry (readCtx X)) q ∧
      q.constructorOnly = true := by
  refine ⟨patWithin_of_constraintArgs registry (Ctx.mem_expand_of_mem hX rfl) (by
    simp [constraintArgs, factArgs]), ?_⟩
  have hp := h.shape _ hX
  exact GTermPattern.constructorOnly_of_scope (by simpa [Constraint.passes] using hp)

/-- **One position of the trace read off a leaf concludes a `KD`**, where the leaf records every
conclusion `KD` of its nodes and the merges of two conclusions of one `KD` are done: two positions
that conclude it record it at two slots (`SolvedLaid.kd_recorded`), of one term after the
definitions, which the merges put in one class, laid out at one position. -/
theorem SolvedLaid.kd_unique (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkr : KDRecorded X)
    (hkm : mergePairs (readCtx X) (kdConcludedList registry (readCtx X)) = [])
    {i j : Nat} {R₁ R₂ : GLawfulProtocolRule Sig} {st₁ st₂ : StepD Sig}
    (hi : stepRuleAt? registry (laidTrace registry X cert) i = some (R₁, st₁))
    (hj : stepRuleAt? registry (laidTrace registry X cert) j = some (R₂, st₂)) {t : Sig.GTerm}
    (ht₁ : GFact.KD t ∈ conclusionsOf registry.theory R₁ st₁.valuation)
    (ht₂ : GFact.KD t ∈ conclusionsOf registry.theory R₂ st₂.valuation) : i = j := by
  obtain ⟨q₁, s₁, hs₁, hiv₁, hv₁⟩ := h.kd_recorded hfaith hau hm hkr hi ht₁
  obtain ⟨q₂, s₂, hs₂, hiv₂, hv₂⟩ := h.kd_recorded hfaith hau hm hkr hj ht₂
  obtain ⟨hw₁, hc₁⟩ := h.kd_arg hs₁
  obtain ⟨hw₂, hc₂⟩ := h.kd_arg hs₂
  have hres := h.res_eq_of_eval hfaith hw₁ hc₁ hw₂ hc₂ (hv₁.trans hv₂.symm)
  have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
    rw [Resolved.of_res]; rfl
  have hl₁ := mem_kdConcludedList (registry := registry) (Ctx.mem_expand_of_mem hs₁ rfl)
  have hl₂ := mem_kdConcludedList (registry := registry) (Ctx.mem_expand_of_mem hs₂ rfl)
  rw [hRes, hres] at hl₁
  rw [hRes] at hl₂
  have hrep := classRep_eq_of_logged hkm hl₁ hl₂
  rw [← hiv₁, ← hiv₂, laidRealization_iv_conclusionAt hs₁, laidRealization_iv_conclusionAt hs₂,
    hrep]

/-- **The `KD` merge holds on the trace read off a leaf** (`SolvedLaid.kd_unique`). -/
theorem SolvedLaid.kdMerged (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkr : KDRecorded X)
    (hkm : mergePairs (readCtx X) (kdConcludedList registry (readCtx X)) = []) :
    pairwiseOrderedB (mergedPairB isKDFact) (views registry (laidTrace registry X cert)) =
      true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KD t =>
      cases hc : (stepView registry.theory R₁ st₁).conclusions.contains (.KD t)
      · simp
      · exact absurd (h.kd_unique hfaith hau hm hkr hkm hi hj (List.contains_iff_mem.mp hc) hf)
          (Nat.ne_of_lt hij)
  | _ => simp [isKDFact]

/-- **Where no ordering is pending, a recorded conclusion `KD` comes before every logging of the
`KU` of its term at another slot**, whatever the term: for a term that is no non-transparent
application (`ltIdx_of_kdBeforeKuMoves_nil`), and for one that is, where the move asks the
ordering with the `coerce` (`kdBeforeKuMoves`). -/
theorem ltIdx_of_kdBeforeKuMoves_nil_of_concluded {D : CriteriaData Sig}
    (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : Constraint.conclusionAt (.KD u) i ∈ readCtx X)
    (hj : Constraint.observed (.KU a) j ∈ readCtx X)
    (hua : (Resolved.of registry (readCtx X)).res a = (Resolved.of registry (readCtx X)).res u)
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx X := by
  cases hnt : nonTransparentHead registry D.transparent ((Resolved.of registry (readCtx X)).res u)
  · exact ltIdx_of_kdBeforeKuMoves_nil hen h hc hj hua hnt hij
  · have hk : ((Resolved.of registry (readCtx X)).res u, u, i, false) ∈
        (readCtx X).filterMap fun c => match c with
          | .factInState (.KD t) i => some ((Resolved.of registry (readCtx X)).res t, t, i, true)
          | .conclusionAt (.KD t) i =>
              some ((Resolved.of registry (readCtx X)).res t, t, i, false)
          | _ => none :=
      List.mem_filterMap.mpr ⟨_, hc, rfl⟩
    unfold kdBeforeKuMoves at h
    simp only [readCtx_idem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hemp
      exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
    have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
    simp only [hua, hnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl
    have hn := List.filterMap_eq_nil_iff.mp hl _ hk
    by_contra hno
    simp [hij] at hn
    exact hno hn.2

/-- **No `KD` after a `KU` of its term on the trace read off a leaf** (the first half of
deconstruction before construction), where the leaf records every conclusion `KD` of its nodes
and no ordering is pending: the `KU` is observed at a slot laid out at its position
(`SolvedLaid.ku_observed`), the `KD` recorded at one laid out at its own
(`SolvedLaid.kd_recorded`), of one term after the definitions, and the leaf orders the `KD` first
(`ltIdx_of_kdBeforeKuMoves_nil_of_concluded`). -/
theorem SolvedLaid.kdAfterKu (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hkr : KDRecorded X) {D : CriteriaData Sig} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []) :
    pairwiseOrderedB kdAfterKuPairB (views registry (laidTrace registry X cert)) = true := by
  refine pairwiseOrderedB_of_getElem? fun i j a b hij ha hb => ?_
  obtain ⟨R₁, st₁, hi, rfl⟩ := h.view_of_getElem? ha
  obtain ⟨R₂, st₂, hj, rfl⟩ := h.view_of_getElem? hb
  simp only [kdAfterKuPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      cases hc : (stepView registry.theory R₂ st₂).conclusions.contains (.KD t)
      · simpa using hc
      · exfalso
        obtain ⟨u, si, hsi, hivi, hvi⟩ := h.ku_observed hfaith hau hm hkl halone hi hf
        obtain ⟨q, sj, hsj, hivj, hvj⟩ :=
          h.kd_recorded hfaith hau hm hkr hj (List.contains_iff_mem.mp hc)
        obtain ⟨huw, huc⟩ := h.ku_arg hsi
        obtain ⟨hqw, hqc⟩ := h.kd_arg hsj
        have hres := h.res_eq_of_eval hfaith huw huc hqw hqc (hvi.trans hvj.symm)
        have hRes : (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
          rw [Resolved.of_res]; rfl
        by_cases hji : sj = si
        · subst hji
          omega
        · have hlt := h.lt_of_ltIdx (ltIdx_of_kdBeforeKuMoves_nil_of_concluded hen hmoves
            (Ctx.mem_expand_of_mem hsj rfl) (Ctx.mem_expand_of_mem hsi rfl)
            (by rw [hRes]; exact hres) hji)
          omega
  | _ => rfl

/-! ## The criteria on the trace read off a leaf -/

/-- **The trace read off a leaf meets the built-in criteria**: pairing
(`SolvedLaid.noTransparentCoerce`), fresh names (`SolvedLaid.kdFreshNamed`), the `KU` merge
(`SolvedLaid.kuMerged`), the `KD` merge (`SolvedLaid.kdMerged`) and deconstruction before
construction (`SolvedLaid.kdAfterKu`, `SolvedLaid.deconstructionFirst`), at a leaf whose merges
and orderings are done, that records every conclusion `KD` of its nodes, that no forbidden pattern
of pairing or of fresh names closes, on a model whose rules pass the requirements of
deconstruction before construction. -/
theorem SolvedLaid.nonRedundantB_of (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry (readCtx X)) (hau : ActionsUnified X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [])
    (hu : EdgesUnified X) (hfo : Followed X)
    (hun : ∀ s k t l, Constraint.chain s k t l ∈ X → chainUnfolded X s k t l = true)
    (hok : ∀ lr ∈ registry.rules, DeconstructionFirst.ruleOkB registry.rules lr = true)
    (hkl : registry.kuLogged) (halone : registry.attackerActionsAloneB = true)
    (hnr : NoRule X) (hkr : KDRecorded X)
    (hargwise : ∀ f, Sig.isDestructor f = false → registry.theory.argwise f = true)
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hic : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    (hkf : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns)
    (hpat : patternCloses D X = false) (hkdu : D.kdUnique = true)
    (hmerge : mergeMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []) :
    nonRedundantB registry D (laidTrace registry X cert) = true := by
  simp only [nonRedundantB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  exact ⟨⟨⟨⟨h.noTransparentCoerce hfaith hau hm htr hic hpat,
    .inr (h.kdFreshNamed hfaith hau hm hu hfo hun hok hkf hpat)⟩,
    .inr (h.kuMerged hfaith hau hm hkl halone)⟩,
    .inr (h.kdMerged hfaith hau hm hkr (kdMergePairs_nil hkdu hmerge))⟩,
    .inr (h.deconstructionFirst hfaith hau hm hu hfo hun hok hkl halone hnr hargwise hen hmoves
      (h.kdAfterKu hfaith hau hm hkl halone hkr hen hmoves))⟩

end Tamalean.Core.Refutation.SolvedForm
