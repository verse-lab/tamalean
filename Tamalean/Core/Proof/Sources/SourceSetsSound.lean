import Tamalean.Engine.Proof.Sources.SourceSets
import Tamalean.Core.Proof.Matching.CertCheckSound
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Normalized.NodeSound

/-!
# Source sets: the proofs

The certificates of source sets and refinements (`Sources.Sound`, `RefinedSources.Sound`,
`SourceRefinement.Sound`, the class `CertifiedSources`), and the soundness of the raw sources and of
resolving a query.  The code they are about is in `SourceSets.lean`.

A certificate is over every valid trace (`…Sound`), or over the valid traces a predicate keeps
(`…SoundOn NR`, the class `CertifiedSourcesOn`): those of a model's redundancy criteria, for a
source that only the criteria make sound.  The first is the second for the predicate that keeps
every trace, and gives it for every predicate ("Certificates over a set of traces").  The form of
a refinement's certificate that extends the valuation is `…ExtendsOn NR`.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

open Refutation.Checker

/-- A ground fact is available in some reachable prefix of `dt`.

This is the semantic witness expected by one ingredient fact in a refined
source case; the checker chooses the fresh symbolic time slot used to name that
prefix. -/
def ReachableFact (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (fact : GFact Sig) : Prop :=
  ∃ i state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- A ground fact is available in a reachable prefix strictly below `bound`.

This is the ordering-aware refinement of `ReachableFact`: the ingredient facts
of a refined source case are all established before the step consuming the
refined query, so their fresh slots receive `ltIdx` edges below the query
slot. -/
def ReachableFactBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (bound : Nat) (fact : GFact Sig) : Prop :=
  ∃ i, i < bound ∧ ∃ state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- A ground fact is concluded by a step of `dt` strictly below `bound`: the witness of a
recorded conclusion of a refined source case (`FactSourceCase.concluded`), whose fresh slot
receives an `ltIdx` edge below the query slot. -/
def ConcludedBefore (dt : GDetailedTrace Sig) (bound : Nat) (fact : GFact Sig) : Prop :=
  ∃ p, ∃ hp : p < dt.length, p < bound ∧ fact ∈ (dt[p]'hp).conclusion

/-- A fact in a reachable state was concluded by an earlier step. -/
theorem concludedBefore_of_mem {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {i : Nat} {state : GState Sig} (hpre : GSteps registry initialState (dt.take i) state)
    {fact : GFact Sig} (hmem : fact ∈ state) : ConcludedBefore dt i fact := by
  obtain ⟨p, hp, hpi, hconcl, -⟩ := fact_origin hpre hmem
  exact ⟨p, hp, hpi, hconcl⟩

/-- A fact reachable before a bound was concluded by a step before it. -/
theorem ReachableFactBefore.concludedBefore {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} {bound : Nat} {fact : GFact Sig}
    (h : ReachableFactBefore registry dt bound fact) :
    ConcludedBefore dt bound (registry.theory.normFact fact) := by
  obtain ⟨i, hi, state, hpre, hmem⟩ := h
  obtain ⟨p, hp, hpi, hconcl⟩ := concludedBefore_of_mem hpre hmem
  exact ⟨p, hp, Nat.lt_trans hpi hi, hconcl⟩

/-- A step of `dt` strictly below `bound` is an instance of the node `n` under the valuation `tv`:
it fires the node's rule, under the registry's theory, with a valuation that agrees with the
node's instance at every parameter up to the normalizer (`Constraint.node`), and meets the rule's
side conditions.  The witness of the building step a refined source case records
(`FactSourceCase.built`): the node, its side conditions and its actions hold at it
(`nodeBody_holds_of_builtBefore`). -/
def BuiltBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (bound : Nat)
    (tv : Sig.TermValuation) (n : Node Sig) : Prop :=
  ∃ p, ∃ hp : p < dt.length, p < bound ∧ (dt[p]'hp).theory = registry.theory ∧
    (dt[p]'hp).sideConditionsHold ∧ (dt[p]'hp).lawfulRule = n.rule ∧
    ∀ x ∈ n.rule.rule.params, registry.theory.normTerm ((dt[p]'hp).valuation x) =
      registry.theory.normTerm ((n.σ x).eval tv)

/-- **The node of a building step, its side conditions and its actions hold** at the step that
`BuiltBefore` names: the node by its rule and its instance, a side condition and an action by
the substitution lemma (`node_side`, `node_action`). -/
theorem nodeBody_holds_of_builtBefore {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {n : Node Sig} {s : TimeMetaId} {p : Nat}
    (hp : p < dt.length) (hs : iv s = p) (hT : (dt[p]'hp).theory = registry.theory)
    (hside : (dt[p]'hp).sideConditionsHold) (hrule : (dt[p]'hp).lawfulRule = n.rule)
    (hag : ∀ x ∈ n.rule.rule.params, registry.theory.normTerm ((dt[p]'hp).valuation x) =
      registry.theory.normTerm ((n.σ x).eval tv)) :
    ∀ c ∈ nodeBody n s, c.holds registry dt tv iv π := by
  subst hs
  intro c hc
  simp only [nodeBody, Node.sides, Node.actions, List.mem_cons, List.mem_append,
    List.map_map, List.mem_map, Function.comp_apply] at hc
  rcases hc with rfl | ⟨cond, hcond, rfl⟩ | ⟨A, hA, rfl⟩
  · exact ⟨hp, hrule, hag⟩
  · have h := hside cond (by rw [hrule]; exact hcond)
    rw [hT] at h
    exact (node_side registry.theory hag cond (Node.mem_params_of_side hcond)).mpr h
  · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    refine GDetailedTrace.actionAtIdx_intro hp
      (GStep.mem_label.mpr ⟨A, by rw [hrule]; exact hA, ?_⟩)
    rw [hT, node_action registry.theory hag A (Node.mem_params_of_action hA)]

/-- **A step of a construction `ku_f` builds the node of `ku_f` at the arguments** whose normal
forms are those of its parameters, in order. -/
theorem builtBefore_kuApply {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {bound : Nat} {tv : Sig.TermValuation} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    {p : Nat} (hp : p < dt.length) (hpb : p < bound)
    (hT : (dt[p]'hp).theory = registry.theory) (hside : (dt[p]'hp).sideConditionsHold)
    (hrule : (dt[p]'hp).lawfulRule = AttackerRules.kuApplyLawful Sig f)
    (hargs : (List.range (Sig.funArity f)).map
        (fun i => registry.theory.normTerm ((dt[p]'hp).valuation ⟨i⟩)) =
      args.map fun a => registry.theory.normTerm (a.eval tv)) :
    BuiltBefore registry dt bound tv ⟨AttackerRules.kuApplyLawful Sig f, args⟩ := by
  refine ⟨p, hp, hpb, hT, hside, hrule, fun x hx => ?_⟩
  simp only [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.mem_map,
    List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hlen : args.length = Sig.funArity f := by
    simpa using (congrArg List.length hargs).symm
  have hi' : i < args.length := hlen ▸ hi
  have h := List.getElem_of_eq hargs (i := i) (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at h
  rw [h]
  simp [Node.σ, List.getD_eq_getElem?_getD, hi']

/-- Weakening: a fact concluded before `i` is concluded before any `j ≥ i`. -/
theorem ConcludedBefore.mono {dt : GDetailedTrace Sig} {i j : Nat} {fact : GFact Sig}
    (h : ConcludedBefore dt i fact) (hij : i ≤ j) : ConcludedBefore dt j fact := by
  obtain ⟨p, hp, hpi, hconcl⟩ := h
  exact ⟨p, hp, Nat.lt_of_lt_of_le hpi hij, hconcl⟩

/-- A rule list `rules` **covers** the producers of a fact pattern `F`: in any
valid trace, a step concluding a fact matching `F` fired one of `rules`.  This is
the completeness contract a covering search relies on — and the soundness
obligation a refinement must discharge. -/
def GRuleRegistry.SourcesCovered (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[k]'hk).conclusion →
        (dt[k]'hk).lawfulRule ∈ rules

namespace FactSourceCase

private theorem slot_of_mem_materializeFrom
    {querySlot : TimeMetaId} {nextSlot : Nat}
    {ingredientFacts : List (GFactPattern Sig)}
    {c : Constraint Sig}
    (hc : c ∈ materializeFrom querySlot nextSlot ingredientFacts)
    {slot : TimeMetaId} (hslot : slot ∈ c.timeMetas) :
    nextSlot ≤ slot.val ∨ slot = querySlot := by
  induction ingredientFacts generalizing nextSlot with
  | nil => simp [materializeFrom] at hc
  | cons F rest ih =>
      simp only [materializeFrom, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [Constraint.timeMetas] at hslot
        subst slot
        exact Or.inl (Nat.le_refl _)
      · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false] at hslot
        rcases hslot with rfl | rfl
        · exact Or.inl (Nat.le_refl _)
        · exact Or.inr rfl
      · rcases ih (nextSlot := nextSlot + 1) hc with hge | hq
        · exact Or.inl (Nat.le_trans (Nat.le_succ nextSlot) hge)
        · exact Or.inr hq

private theorem materializeFrom_realized_of_reachable
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (tv : Sig.TermValuation) (iv : TimeValuation)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {querySlot : TimeMetaId} {nextSlot : Nat}
    (hnext : ctxSlotCeil ctx ≤ nextSlot) (hq : querySlot.val < nextSlot)
    (ingredientFacts : List (GFactPattern Sig))
    (hreachable : ∀ F ∈ ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv)) :
    ∃ iv', (∀ s : TimeMetaId, s.val < nextSlot → iv' s = iv s) ∧
      ∀ c ∈ materializeFrom querySlot nextSlot ingredientFacts ++ ctx,
        c.holds registry dt tv iv' π := by
  induction ingredientFacts generalizing nextSlot with
  | nil =>
      refine ⟨iv, fun _ _ => rfl, ?_⟩
      simpa [materializeFrom] using hctx
  | cons F rest ih =>
      obtain ⟨atIdx, hatlt, state, hpre, hfact⟩ :=
        hreachable F (by simp)
      obtain ⟨ivTail, hagreeTail, htail⟩ := ih
        (Nat.le_trans hnext (Nat.le_succ nextSlot))
        (Nat.lt_trans hq (Nat.lt_succ_self nextSlot))
        (fun G hG => hreachable G (by simp [hG]))
      let slot : TimeMetaId := ⟨nextSlot⟩
      let iv' : TimeValuation := ivTail.set slot atIdx
      have hquntouched : iv' querySlot = iv querySlot := by
        have hne : querySlot ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail querySlot (Nat.lt_succ_of_lt hq)
      refine ⟨iv', ?_, ?_⟩
      · intro s hs
        have hne : s ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail s (Nat.lt_trans hs (Nat.lt_succ_self nextSlot))
      intro c hc
      simp only [materializeFrom, List.cons_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · refine ⟨state, ?_, ?_⟩
        simpa [iv', slot, TimeValuation.set] using hpre
        simpa only [GFactPattern.evalT,
          registry.theory.normFact_idempotent] using hfact
      · -- the `ltIdx` edge: the ingredient's prefix ends before the query step
        simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT]
        have hslotval : iv' slot = atIdx := by
          simp [iv', TimeValuation.set]
        rw [hslotval, hquntouched]
        exact hatlt
      · rw [Constraint.holds_congr_iv registry dt tv c
            (fun old hold => by
              simp only [iv', TimeValuation.set]
              rw [ite_eq_right]
              intro heq
              have holdNe : old.val ≠ nextSlot := by
                rcases List.mem_append.mp hc with hmaterialized | hctxMem
                · rcases slot_of_mem_materializeFrom hmaterialized hold with hge | rfl
                  · omega
                  · omega
                · have hlt := slot_lt_ctxSlotCeil hctxMem hold
                  omega
              exact holdNe (congrArg TimeMetaId.val heq))]
        exact htail c hc

/-- A slot of a materialized ingredient is below the slots after the ingredients, or the query
slot. -/
private theorem slot_lt_of_mem_materializeFrom
    {querySlot : TimeMetaId} {nextSlot : Nat}
    {ingredientFacts : List (GFactPattern Sig)}
    {c : Constraint Sig}
    (hc : c ∈ materializeFrom querySlot nextSlot ingredientFacts)
    {slot : TimeMetaId} (hslot : slot ∈ c.timeMetas) :
    slot.val < nextSlot + ingredientFacts.length ∨ slot = querySlot := by
  induction ingredientFacts generalizing nextSlot with
  | nil => simp [materializeFrom] at hc
  | cons F rest ih =>
      simp only [materializeFrom, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [Constraint.timeMetas] at hslot
        subst slot
        exact Or.inl (by simp)
      · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false] at hslot
        rcases hslot with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
      · rcases ih (nextSlot := nextSlot + 1) hc with hlt | hq
        · exact Or.inl (by simp only [List.length_cons]; omega)
        · exact Or.inr hq

private theorem slot_of_mem_materializeConcluded
    {querySlot : TimeMetaId} {nextSlot : Nat}
    {concluded : List (GFactPattern Sig)}
    {c : Constraint Sig}
    (hc : c ∈ materializeConcluded querySlot nextSlot concluded)
    {slot : TimeMetaId} (hslot : slot ∈ c.timeMetas) :
    nextSlot ≤ slot.val ∨ slot = querySlot := by
  induction concluded generalizing nextSlot with
  | nil => simp [materializeConcluded] at hc
  | cons F rest ih =>
      simp only [materializeConcluded, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [Constraint.timeMetas] at hslot
        subst slot
        exact Or.inl (Nat.le_refl _)
      · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false] at hslot
        rcases hslot with rfl | rfl
        · exact Or.inl (Nat.le_refl _)
        · exact Or.inr rfl
      · rcases ih (nextSlot := nextSlot + 1) hc with hge | hq
        · exact Or.inl (Nat.le_trans (Nat.le_succ nextSlot) hge)
        · exact Or.inr hq

/-- A slot of a recorded conclusion is below the slots after the recorded conclusions, or the
query slot. -/
private theorem slot_lt_of_mem_materializeConcluded
    {querySlot : TimeMetaId} {nextSlot : Nat}
    {concluded : List (GFactPattern Sig)}
    {c : Constraint Sig}
    (hc : c ∈ materializeConcluded querySlot nextSlot concluded)
    {slot : TimeMetaId} (hslot : slot ∈ c.timeMetas) :
    slot.val < nextSlot + concluded.length ∨ slot = querySlot := by
  induction concluded generalizing nextSlot with
  | nil => simp [materializeConcluded] at hc
  | cons F rest ih =>
      simp only [materializeConcluded, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [Constraint.timeMetas] at hslot
        subst slot
        exact Or.inl (by simp)
      · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false] at hslot
        rcases hslot with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
      · rcases ih (nextSlot := nextSlot + 1) hc with hlt | hq
        · exact Or.inl (by simp only [List.length_cons]; omega)
        · exact Or.inr hq

/-- Realize the recorded conclusions of a case on top of a realized context `base` whose slots
are below `nextSlot`: each at the step that concludes it, before the query step. -/
private theorem materializeConcluded_realized
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {base : Ctx Sig} (tv : Sig.TermValuation) (iv : TimeValuation)
    (hbase : ∀ c ∈ base, c.holds registry dt tv iv π)
    {querySlot : TimeMetaId} {nextSlot : Nat}
    (hslots : ∀ c ∈ base, ∀ s ∈ c.timeMetas, s.val < nextSlot) (hq : querySlot.val < nextSlot)
    (concluded : List (GFactPattern Sig))
    (hconcluded : ∀ F ∈ concluded,
      ConcludedBefore dt (iv querySlot) (F.evalT registry.theory tv)) :
    ∃ iv', (∀ s : TimeMetaId, s.val < nextSlot → iv' s = iv s) ∧
      ∀ c ∈ materializeConcluded querySlot nextSlot concluded ++ base,
        c.holds registry dt tv iv' π := by
  induction concluded generalizing nextSlot with
  | nil =>
      refine ⟨iv, fun _ _ => rfl, ?_⟩
      simpa [materializeConcluded] using hbase
  | cons F rest ih =>
      obtain ⟨atIdx, hatLen, hatlt, hfact⟩ := hconcluded F (by simp)
      obtain ⟨ivTail, hagreeTail, htail⟩ := ih
        (fun c hc s hs => Nat.lt_succ_of_lt (hslots c hc s hs))
        (Nat.lt_trans hq (Nat.lt_succ_self nextSlot))
        (fun G hG => hconcluded G (by simp [hG]))
      let slot : TimeMetaId := ⟨nextSlot⟩
      let iv' : TimeValuation := ivTail.set slot atIdx
      have hquntouched : iv' querySlot = iv querySlot := by
        have hne : querySlot ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail querySlot (Nat.lt_succ_of_lt hq)
      have hslotval : iv' slot = atIdx := by
        simp [iv', TimeValuation.set]
      refine ⟨iv', ?_, ?_⟩
      · intro s hs
        have hne : s ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail s (Nat.lt_trans hs (Nat.lt_succ_self nextSlot))
      intro c hc
      simp only [materializeConcluded, List.cons_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp only [Constraint.holds]
        rw [hslotval]
        exact ⟨hatLen, hfact⟩
      · -- the `ltIdx` edge: the concluding step is before the query step
        simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT]
        rw [hslotval, hquntouched]
        exact hatlt
      · rw [Constraint.holds_congr_iv registry dt tv c
            (fun old hold => by
              simp only [iv', TimeValuation.set]
              rw [ite_eq_right]
              intro heq
              have holdNe : old.val ≠ nextSlot := by
                rcases List.mem_append.mp hc with hmaterialized | hbaseMem
                · rcases slot_of_mem_materializeConcluded hmaterialized hold with hge | rfl
                  · omega
                  · omega
                · have hlt := hslots c hbaseMem old hold
                  omega
              exact holdNe (congrArg TimeMetaId.val heq))]
        exact htail c hc

/-- Realize the building step of a case on top of a realized context `base` whose slots are
below `slot`: at the step that is an instance of its node, before the query step. -/
private theorem materializeBuilt_realized
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {base : Ctx Sig} (tv : Sig.TermValuation) (iv : TimeValuation)
    (hbase : ∀ c ∈ base, c.holds registry dt tv iv π)
    {querySlot : TimeMetaId} {slot : Nat}
    (hslots : ∀ c ∈ base, ∀ s ∈ c.timeMetas, s.val < slot) (hq : querySlot.val < slot)
    (built : Option (Node Sig))
    (hbuilt : ∀ n ∈ built, BuiltBefore registry dt (iv querySlot) tv n) :
    ∃ iv', ∀ c ∈ materializeBuilt querySlot slot built ++ base,
      c.holds registry dt tv iv' π := by
  cases built with
  | none => exact ⟨iv, by simpa [materializeBuilt] using hbase⟩
  | some n =>
      obtain ⟨p, hp, hpq, hT, hside, hrule, hag⟩ := hbuilt n rfl
      let s : TimeMetaId := ⟨slot⟩
      let iv' : TimeValuation := iv.set s p
      have hs : iv' s = p := by simp [iv', TimeValuation.set]
      have hother : ∀ u : TimeMetaId, u.val < slot → iv' u = iv u := by
        intro u hu
        have hne : u ≠ s := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [s] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
      refine ⟨iv', fun c hc => ?_⟩
      simp only [materializeBuilt, List.append_assoc, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      rcases hc with hc | rfl | hc
      · exact nodeBody_holds_of_builtBefore hp hs hT hside hrule hag c hc
      · simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        rw [hs, hother querySlot hq]
        exact hpq
      · rw [Constraint.holds_congr_iv registry dt tv c
            (fun old hold => hother old (hslots c hc old hold))]
        exact hbase c hc

/-- Realize an AND source case from one reachable-fact witness per ingredient, one witness of a
concluding step per recorded conclusion, and the case's equations.

`tv'` may assign case-local existential term metavariables.  `hagree` ensures
that this extension does not change the old context.  The theorem allocates and
assigns every fresh time slot introduced by `materialize`, from the next slot of a supply that
bounds the context, so protocol source
proofs only have to provide the semantic reachable facts, the steps that conclude the recorded
conclusions, and that the equations hold.  A case without recorded conclusions needs no witness
for them (`hconcluded` is then closed by itself). -/
theorem realized_of_reachable_eqs (sourceCase : FactSourceCase Sig)
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {next : Supply} (hnext : next.Bounds ctx)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (tv' : Sig.TermValuation)
    (hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas, tv' id = tv id)
    (hreachable : ∀ F ∈ sourceCase.ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv'))
    (heqs : ∀ e ∈ sourceCase.equations,
      registry.theory.TermEq (e.1.eval tv') (e.2.eval tv'))
    (hconcluded : ∀ F ∈ sourceCase.concluded,
      ConcludedBefore dt (iv querySlot) (F.evalT registry.theory tv') := by
      intro _ h; cases h)
    (hbuilt : ∀ n ∈ sourceCase.built, BuiltBefore registry dt (iv querySlot) tv' n := by
      intro _ h; cases h) :
    CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  have hctx' : ∀ c ∈ ctx, c.holds registry dt tv' iv π := by
    intro c hc
    rw [Constraint.holds_congr registry dt iv c (hagree c hc)]
    exact hctx c hc
  have hqn : querySlot.val < next.slot := Nat.lt_of_lt_of_le hq hnext.2
  obtain ⟨iv', hagree', hreal⟩ := materializeFrom_realized_of_reachable
    tv' iv hctx' hnext.2 hqn sourceCase.ingredientFacts hreachable
  -- the recorded conclusions, at the slots after the ingredients'
  have hslots : ∀ c ∈ materializeFrom querySlot next.slot sourceCase.ingredientFacts ++ ctx,
      ∀ s ∈ c.timeMetas, s.val < next.slot + sourceCase.ingredientFacts.length := by
    intro c hc s hs
    rcases List.mem_append.mp hc with hc | hc
    · rcases slot_lt_of_mem_materializeFrom hc hs with hlt | rfl
      · exact hlt
      · omega
    · have := slot_lt_ctxSlotCeil hc hs
      have := hnext.2
      omega
  obtain ⟨iv'', hagree'', hreal'⟩ := materializeConcluded_realized tv' iv' hreal hslots
    (Nat.lt_of_lt_of_le hqn (Nat.le_add_right _ _)) sourceCase.concluded
    (fun F hF => by rw [hagree' querySlot hqn]; exact hconcluded F hF)
  -- the building step, at the slot after the recorded conclusions'
  have hslots' : ∀ c ∈ materializeConcluded querySlot
      (next.slot + sourceCase.ingredientFacts.length) sourceCase.concluded
        ++ (materializeFrom querySlot next.slot sourceCase.ingredientFacts ++ ctx),
      ∀ s ∈ c.timeMetas,
        s.val < next.slot + sourceCase.ingredientFacts.length + sourceCase.concluded.length := by
    intro c hc s hs
    rcases List.mem_append.mp hc with hc | hc
    · rcases slot_lt_of_mem_materializeConcluded hc hs with hlt | rfl
      · exact hlt
      · omega
    · have := hslots c hc s hs
      omega
  have hq' : iv'' querySlot = iv querySlot := by
    rw [hagree'' querySlot (by omega), hagree' querySlot hqn]
  obtain ⟨iv''', hreal''⟩ := materializeBuilt_realized tv' iv'' hreal' hslots'
    (querySlot := querySlot)
    (slot := next.slot + sourceCase.ingredientFacts.length + sourceCase.concluded.length)
    (by have := hqn; omega) sourceCase.built (fun b hb => by rw [hq']; exact hbuilt b hb)
  refine ⟨tv', iv''', π, hπ, fun c hc => ?_⟩
  simp only [FactSourceCase.materialize, FactSourceCase.added, List.mem_append] at hc
  rcases hc with (((hc | hc) | hc) | hc) | hc
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    exact heqs e he
  · exact hreal'' c (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_left _ hc)))
  · exact hreal'' c (List.mem_append_right _ (List.mem_append_left _ hc))
  · exact hreal'' c (List.mem_append_left _ hc)
  · exact hreal'' c (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ hc)))

/-- `realized_of_reachable_eqs` for a case without equations. -/
theorem realized_of_reachable (sourceCase : FactSourceCase Sig)
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {next : Supply} (hnext : next.Bounds ctx)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (tv' : Sig.TermValuation)
    (hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas, tv' id = tv id)
    (hreachable : ∀ F ∈ sourceCase.ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv'))
    (hnone : sourceCase.equations = [])
    (hconcluded : ∀ F ∈ sourceCase.concluded,
      ConcludedBefore dt (iv querySlot) (F.evalT registry.theory tv') := by
      intro _ h; cases h)
    (hbuilt : ∀ n ∈ sourceCase.built, BuiltBefore registry dt (iv querySlot) tv' n := by
      intro _ h; cases h) :
    CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) :=
  sourceCase.realized_of_reachable_eqs tv iv hπ hctx hnext hq tv' hagree hreachable
    (by simp [hnone]) hconcluded hbuilt

/-- Specialization of `realized_of_reachable` when a source case introduces no
new term valuation. -/
theorem realized_of_reachable_sameValuation (sourceCase : FactSourceCase Sig)
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π)
    {next : Supply} (hnext : next.Bounds ctx)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (hreachable : ∀ F ∈ sourceCase.ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv))
    (hnone : sourceCase.equations = [])
    (hconcluded : ∀ F ∈ sourceCase.concluded,
      ConcludedBefore dt (iv querySlot) (F.evalT registry.theory tv) := by
      intro _ h; cases h)
    (hbuilt : ∀ n ∈ sourceCase.built, BuiltBefore registry dt (iv querySlot) tv n := by
      intro _ h; cases h) :
    CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) :=
  sourceCase.realized_of_reachable tv iv hπ hctx hnext hq tv
    (by simp) hreachable hnone hconcluded hbuilt

end FactSourceCase

/-- **The certificate of a refined source query**: on a valid trace, a realized context that
places `F` in a state, and for which `alternatives` returns `cases` from a supply that bounds the
context, is realized by one of the cases' materializations, at the supply's next slot.

It is stated by matching on the refinement, so that the certificate of a definition that builds
one unfolds to a statement about that definition's own `alternatives`.  The certificate is also
the integration point for cyclic source reasoning: one normally proves it with
`CyclicFactCover.sound`, whose strong induction collapses recursive KD producer edges to the
finite alternatives returned here. -/
def RefinedSources.Sound {registry : GRuleRegistry Sig} {F : GFactPattern Sig} :
    RefinedSources registry F → Prop
  | ⟨alternatives⟩ =>
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {next : Supply} {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)}, next.Bounds ctx →
      alternatives next ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx)

/-- **More cases keep a cover**: the cases of a sound refinement are among those of
`withCases`. -/
theorem RefinedSources.Sound.withCases {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {R : RefinedSources registry F} (hR : R.Sound)
    (extra : Ctx Sig → List (FactSourceCase Sig)) : (R.withCases extra).Sound := by
  cases R with
  | mk alternatives =>
      intro dt htr hfu next ctx cases hnext halt slot hmem hreal
      obtain ⟨own, hown, rfl⟩ := Option.map_eq_some_iff.mp halt
      obtain ⟨c, hc, hr⟩ := hR htr hfu hnext hown hmem hreal
      exact ⟨c, List.mem_append_right _ hc, hr⟩

/-- **The certificate of a source set**: its rules are registry rules that cover every producer
of an `F`-match (`SourcesCovered`), and its refinement, if any, is sound. -/
structure Sources.Sound {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop where
  /-- The rules are genuine registry rules. -/
  subset : S.rules ⊆ registry.rules
  /-- They cover every producer of an `F`-match in a valid trace. -/
  complete : registry.SourcesCovered F S.rules
  /-- The refinement is sound. -/
  refined : ∀ R ∈ S.refined, R.Sound

/-- A sound source set with a sound refinement attached is sound. -/
theorem Sources.Sound.withRefined {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {S : Sources registry F} (hS : S.Sound) {R : RefinedSources registry F} (hR : R.Sound) :
    ({ S with refined := some R } : Sources registry F).Sound :=
  ⟨hS.subset, hS.complete, fun _ h => Option.some.inj h ▸ hR⟩

/-- **The raw sources are sound.**  A step concluding an `F`-match has a non-`clash`ing
conclusion (`clash_sound`) and fires a registered rule (`rule_mem_of_mem`), so it lands in the
filter — hence `complete`. -/
theorem GRuleRegistry.rawSources_sound (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    (registry.rawSources F).Sound where
  subset := fun _ ha => (List.mem_filter.mp ha).1
  refined := fun _ h => nomatch h
  complete := by
    intro dt htr k hk qv hg
    obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp hg
    have htheory := registry.step_theory htr hk
    have hfpev' : fp.evalT registry.theory (dt[k]'hk).valuation =
        F.evalT registry.theory qv := by
      simpa [htheory] using hfpev
    have hncl : (!registry.theory.clashFact fp F) = true := by
      cases hc : registry.theory.clashFact fp F with
      | false => rfl
      | true => exact ((registry.theory.clashFact_sound hc
          (dt[k]'hk).valuation qv) hfpev').elim
    exact List.mem_filter.mpr ⟨registry.rule_mem_of_mem htr (List.getElem_mem hk),
      List.any_eq_true.mpr ⟨fp, hfpmem, hncl⟩⟩

/-- **The raw sources, refined under a condition, are sound** when the refinement is. -/
theorem GRuleRegistry.rawSources_dite_sound (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    {c : Prop} [Decidable c] {R : c → RefinedSources registry F} (hR : ∀ h, (R h).Sound) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).Sound := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact (registry.rawSources_sound F).withRefined (hR h)
  · rw [dite_eq_right h]
    exact registry.rawSources_sound F

/-! ## The argument equations of two facts

Two fact patterns that denote one ground fact have equal arguments, position by position.
The reductions that identify two facts a context records add these equations (`conclusionEq`,
`instanceEq`).  A producer's conclusion against the fact it produces is another matter: there
the rule's pattern is unified with the fact (`unifyFact`, `NodeBinding.lean`), which binds the
rule's parameters where it can and keeps an equation only where it cannot, as for an open
query `Out ?m` facing a structured conclusion `Out (senc psk body)`.
-/

theorem zip_eval_eq_of_map_eval_eq
    {as bs : List Sig.GTermPattern} {sourceVal queryVal : Sig.TermValuation}
    (heq : as.map (GTermPattern.eval · sourceVal) =
      bs.map (GTermPattern.eval · queryVal)) :
    ∀ {a b}, (a, b) ∈ as.zip bs → a.eval sourceVal = b.eval queryVal := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
      cases bs with
      | nil => simp at heq
      | cons b bs =>
          simp only [List.map_cons] at heq
          injection heq with hab htail
          intro x y hmem
          simp only [List.zip_cons_cons, List.mem_cons] at hmem
          rcases hmem with hhead | htailMem
          · injection hhead with hxa hyb
            subst x; subst y
            exact hab
          · exact ih htail htailMem

/-- Argument equations are a sound decomposition of equality between two
ground fact instances. -/
theorem sourceFactEquations_sound
    {source query : GFactPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {sourceVal queryVal : Sig.TermValuation}
    (hequations : sourceFactEquations source query = some equations)
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∀ equation ∈ equations,
      equation.1.eval sourceVal = equation.2.eval queryVal := by
  cases source <;> cases query <;>
    simp only [sourceFactEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GFactPattern.eval] at heval
    injection heval
  }
  case ProtoFact.ProtoFact s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GFactPattern.eval] at heval
        injection heval with _ hargs
        intro equation hmem
        exact zip_eval_eq_of_map_eval_eq hargs hmem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Theory-aware argument decomposition.  Fact normalization preserves the
outer fact constructor and applies `normTerm` pointwise, so equality of
normalized facts yields equality modulo the theory for every emitted equation. -/
theorem sourceFactEquations_soundT (T : GTheory Sig)
    {source query : GFactPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {sourceVal queryVal : Sig.TermValuation}
    (hequations : sourceFactEquations source query = some equations)
    (heval : source.evalT T sourceVal = query.evalT T queryVal) :
    ∀ equation ∈ equations,
      T.TermEq (equation.1.eval sourceVal) (equation.2.eval queryVal) := by
  unfold GFactPattern.evalT at heval
  rw [T.normFact_eq, T.normFact_eq] at heval
  cases source <;> cases query <;>
    simp only [sourceFactEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GFactPattern.eval, GFact.mapTerms] at heval
    injection heval
  }
  case ProtoFact.ProtoFact s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GFactPattern.eval, GFact.mapTerms, List.map_map,
          Function.comp_def] at heval
        injection heval with _ hargs
        intro equation hmem
        induction as generalizing bs with
        | nil => simp at hmem
        | cons a as ih =>
          cases bs with
          | nil => simp at hargs
          | cons b bs =>
            simp only [List.map_cons] at hargs
            injection hargs with hab htail
            simp only [List.zip_cons_cons, List.mem_cons] at hmem
            rcases hmem with hhead | htailMem
            · subst equation
              exact hab
            · exact ih bs (Nat.succ.inj hlen) htail htailMem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Equal ground fact instances always admit an argument-equation decomposition.
This is the completeness fact used by conditional producer branches. -/
theorem sourceFactEquations_complete_of_eval_eq
    {source query : GFactPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∃ equations, sourceFactEquations source query = some equations := by
  cases source <;> cases query <;>
    simp only [GFactPattern.eval] at heval
  all_goals try { exact False.elim (GFact.noConfusion rfl (heq_of_eq heval)) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoFact.ProtoFact s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [sourceFactEquations, hlen]⟩

/-- Normalized fact equality always admits the same structural list of
argument equations.  The equations themselves are interpreted via
`sourceFactEquations_soundT`, i.e. modulo the selected theory. -/
theorem sourceFactEquations_complete_of_evalT_eq (T : GTheory Sig)
    {source query : GFactPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.evalT T sourceVal = query.evalT T queryVal) :
    ∃ equations, sourceFactEquations source query = some equations := by
  unfold GFactPattern.evalT at heval
  rw [T.normFact_eq, T.normFact_eq] at heval
  cases source <;> cases query <;>
    simp only [GFactPattern.eval, GFact.mapTerms] at heval
  all_goals try { exact False.elim (GFact.noConfusion rfl (heq_of_eq heval)) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoFact.ProtoFact s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa [List.map_map] using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [sourceFactEquations, hlen]⟩

/-- **One covering step** (the atom of the covering induction).  A fact `F` present
in a reachable state was produced by an *earlier* step `p` that fired one of the
covering `rules`, `p`'s side conditions held, and `p`'s own premises were
available before it — the recursion target for the next covering step.  Combines
`fact_origin`, `Sources.Sound.complete`, and `GTransition.premise_avail`.  The side
conditions are what let an *impossible* source be ruled out (e.g. `pub`'s
`isConst` cannot hold for a fresh secret). -/
theorem Sources.producer {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₁)
    {qv : Sig.TermValuation} (hmem : F.evalT registry.theory qv ∈ s₁) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule ∈ S.rules ∧
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion ∧
      (dt[p]'hp).sideConditionsHold ∧
      ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  obtain ⟨p, hp, hpi, hconcl, _, hside⟩ := fact_origin hpre hmem
  obtain ⟨sf, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hp
  exact ⟨p, hp, hpi, hS.complete ⟨sf, hsteps⟩ hp hconcl, hconcl, hside, s₀, hpre₀,
    htrans.premise_avail⟩

/-- A fact whose covering sources are **empty** is never produced — hence never in
any reachable state.  (The base/impossible leaf of a covering search; e.g. a `KU`
goal all of whose sources `clash`.) -/
theorem Sources.unreachable_of_empty {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) (hempty : S.rules = []) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) s₁) {qv : Sig.TermValuation}
    (hmem : F.evalT registry.theory qv ∈ s₁) : False := by
  obtain ⟨_, _, _, hrule, _⟩ := S.producer hS htr hpre hmem
  simp [hempty] at hrule

/-- **The certificate of a source-refinement schema**: the source set it gives for every
matcher substitution is sound. -/
def SourceRefinement.Sound {registry : GRuleRegistry Sig} (r : SourceRefinement registry) :
    Prop :=
  ∀ σ, (r.sourcesFor σ).Sound

/-- **A sound schema with further cases in front of its own is sound.** -/
theorem SourceRefinement.Sound.withCases {registry : GRuleRegistry Sig}
    {r : SourceRefinement registry} (hr : r.Sound)
    (extra : Bindings Sig → Ctx Sig → List (FactSourceCase Sig)) : (r.withCases extra).Sound :=
  fun σ => ⟨(hr σ).subset, (hr σ).complete, fun R hR => by
    obtain ⟨R', hR', rfl⟩ := Option.map_eq_some_iff.mp hR
    exact RefinedSources.Sound.withCases ((hr σ).refined R' hR') _⟩

/-! ## Certificates over a set of traces

The certificates above are about every valid trace.  A proof over fewer traces needs less of a
source: that it covers those traces.  `…SoundOn NR` is the certificate over the valid traces a
predicate `NR` keeps, with the statement of `…Sound` and the one more hypothesis `NR dt`.  For
the traces a model's redundancy criteria `R` keep, `NR` is `R.NonRedundant`: a source certified so
may leave out the cases the criteria rule out, and the plan checker over non-redundant traces
takes it (`checkLeafPlan_sound`); over every trace it takes `…Sound` only
(`checkLeafPlan_sound_all`).

The certificate is stated for a predicate on traces and not for criteria, so that the sources
depend on no redundancy elimination: `RedundancyCriteria` (`Redundancy.lean`) is defined over the
invariance of formulas under an elimination, which nothing here needs.

`…Sound` is the case of every trace (`…soundOn_true`), it gives `…SoundOn NR` for every `NR`
(`….Sound.soundOn`), and a certificate over more traces gives one over fewer
(`….SoundOn.weaken`). -/

/-- `SourcesCovered` on the valid traces `NR` keeps: there, a step concluding a fact matching `F`
fired one of `rules`. -/
def GRuleRegistry.SourcesCoveredOn (registry : GRuleRegistry Sig)
    (NR : GDetailedTrace Sig → Prop) (F : GFactPattern Sig)
    (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → NR dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[k]'hk).conclusion →
        (dt[k]'hk).lawfulRule ∈ rules

/-- **The certificate of a refined source query over the traces `NR` keeps**:
`RefinedSources.Sound` on the valid traces that meet `NR`. -/
def RefinedSources.SoundOn {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (NR : GDetailedTrace Sig → Prop) : RefinedSources registry F → Prop
  | ⟨alternatives⟩ =>
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → NR dt →
    ∀ {next : Supply} {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)}, next.Bounds ctx →
      alternatives next ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx)

/-- **The certificate of a source set over the traces `NR` keeps**: its rules are registry rules
that cover every producer of an `F`-match there (`SourcesCoveredOn`), and its refinement, if any,
is sound there. -/
structure Sources.SoundOn {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (NR : GDetailedTrace Sig → Prop) (S : Sources registry F) : Prop where
  /-- The rules are genuine registry rules. -/
  subset : S.rules ⊆ registry.rules
  /-- They cover every producer of an `F`-match in a valid trace that meets `NR`. -/
  complete : registry.SourcesCoveredOn NR F S.rules
  /-- The refinement is sound on the traces that meet `NR`. -/
  refined : ∀ R ∈ S.refined, R.SoundOn NR

/-- **The certificate of a source-refinement schema over the traces `NR` keeps**: the source set
it gives for every matcher substitution is sound there. -/
def SourceRefinement.SoundOn {registry : GRuleRegistry Sig} (NR : GDetailedTrace Sig → Prop)
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).SoundOn NR

section SoundOn

variable {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
  {NR NR' : GDetailedTrace Sig → Prop}

/-! ### Every trace, and fewer traces -/

/-- Rules that cover the producers on every trace cover them on the traces `NR` keeps. -/
theorem GRuleRegistry.SourcesCovered.coveredOn {rules : List (GLawfulProtocolRule Sig)}
    (h : registry.SourcesCovered F rules) : registry.SourcesCoveredOn NR F rules := by
  intro dt htr _ k hk qv hg
  exact h htr hk hg

/-- Rules that cover the producers on the traces `NR` keeps cover them on fewer traces. -/
theorem GRuleRegistry.SourcesCoveredOn.weaken {rules : List (GLawfulProtocolRule Sig)}
    (h : registry.SourcesCoveredOn NR F rules) (hw : ∀ dt, NR' dt → NR dt) :
    registry.SourcesCoveredOn NR' F rules := by
  intro dt htr hn k hk qv hg
  exact h htr (hw dt hn) hk hg

/-- `SourcesCovered` is `SourcesCoveredOn` for the predicate that keeps every trace. -/
theorem GRuleRegistry.sourcesCoveredOn_true {rules : List (GLawfulProtocolRule Sig)} :
    registry.SourcesCoveredOn (fun _ => True) F rules ↔ registry.SourcesCovered F rules := by
  refine ⟨fun h => ?_, GRuleRegistry.SourcesCovered.coveredOn⟩
  intro dt htr k hk qv hg
  exact h htr trivial hk hg

/-- **A refined source query certified over every trace is certified over the traces any
predicate keeps.** -/
theorem RefinedSources.Sound.soundOn {R : RefinedSources registry F} (h : R.Sound) :
    R.SoundOn NR := by
  obtain ⟨alternatives⟩ := R
  intro dt htr hfu _
  exact h htr hfu

/-- **A refined source query certified over the traces `NR` keeps is certified over fewer
traces.** -/
theorem RefinedSources.SoundOn.weaken {R : RefinedSources registry F} (h : R.SoundOn NR)
    (hw : ∀ dt, NR' dt → NR dt) : R.SoundOn NR' := by
  obtain ⟨alternatives⟩ := R
  intro dt htr hfu hn
  exact h htr hfu (hw dt hn)

/-- **`RefinedSources.Sound` is `RefinedSources.SoundOn` for the predicate that keeps every
trace.** -/
theorem RefinedSources.soundOn_true {R : RefinedSources registry F} :
    R.SoundOn (fun _ => True) ↔ R.Sound := by
  refine ⟨fun h => ?_, RefinedSources.Sound.soundOn⟩
  obtain ⟨alternatives⟩ := R
  intro dt htr hfu
  exact h htr hfu trivial

/-- **A source set certified over every trace is certified over the traces any predicate
keeps.** -/
theorem Sources.Sound.soundOn {S : Sources registry F} (h : S.Sound) : S.SoundOn NR where
  subset := h.subset
  complete := GRuleRegistry.SourcesCovered.coveredOn h.complete
  refined := fun R hR => RefinedSources.Sound.soundOn (h.refined R hR)

/-- **A source set certified over the traces `NR` keeps is certified over fewer traces.** -/
theorem Sources.SoundOn.weaken {S : Sources registry F} (h : S.SoundOn NR)
    (hw : ∀ dt, NR' dt → NR dt) : S.SoundOn NR' where
  subset := h.subset
  complete := GRuleRegistry.SourcesCoveredOn.weaken h.complete hw
  refined := fun R hR => RefinedSources.SoundOn.weaken (h.refined R hR) hw

/-- **`Sources.Sound` is `Sources.SoundOn` for the predicate that keeps every trace.** -/
theorem Sources.soundOn_true {S : Sources registry F} : S.SoundOn (fun _ => True) ↔ S.Sound :=
  ⟨fun h => ⟨h.subset, GRuleRegistry.sourcesCoveredOn_true.mp h.complete,
      fun R hR => RefinedSources.soundOn_true.mp (h.refined R hR)⟩,
    Sources.Sound.soundOn⟩

/-- **A schema certified over every trace is certified over the traces any predicate keeps**:
under any criteria, in particular. -/
theorem SourceRefinement.Sound.soundOn {r : SourceRefinement registry} (h : r.Sound) :
    r.SoundOn NR :=
  fun σ => Sources.Sound.soundOn (h σ)

/-- **A schema certified over the traces `NR` keeps is certified over fewer traces.** -/
theorem SourceRefinement.SoundOn.weaken {r : SourceRefinement registry} (h : r.SoundOn NR)
    (hw : ∀ dt, NR' dt → NR dt) : r.SoundOn NR' :=
  fun σ => Sources.SoundOn.weaken (h σ) hw

/-- **`SourceRefinement.Sound` is `SourceRefinement.SoundOn` for the predicate that keeps every
trace.** -/
theorem SourceRefinement.soundOn_true {r : SourceRefinement registry} :
    r.SoundOn (fun _ => True) ↔ r.Sound :=
  ⟨fun h σ => Sources.soundOn_true.mp (h σ), SourceRefinement.Sound.soundOn⟩

/-! ### What the checker's soundness reads -/

/-- A source set sound on the traces `NR` keeps, with a refinement sound there attached, is sound
there. -/
theorem Sources.SoundOn.withRefined {S : Sources registry F} (hS : S.SoundOn NR)
    {R : RefinedSources registry F} (hR : R.SoundOn NR) :
    ({ S with refined := some R } : Sources registry F).SoundOn NR :=
  ⟨hS.subset, hS.complete, fun _ h => Option.some.inj h ▸ hR⟩

/-- **One covering step on a trace `NR` keeps**: `Sources.producer`, for a source set certified
over the traces `NR` keeps. -/
theorem Sources.producerOn (S : Sources registry F) (hS : S.SoundOn NR)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hn : NR dt)
    {i : Nat} {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₁)
    {qv : Sig.TermValuation} (hmem : F.evalT registry.theory qv ∈ s₁) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule ∈ S.rules ∧
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion ∧
      (dt[p]'hp).sideConditionsHold ∧
      ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧
        ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  obtain ⟨p, hp, hpi, hconcl, _, hside⟩ := fact_origin hpre hmem
  obtain ⟨sf, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hp
  exact ⟨p, hp, hpi, hS.complete ⟨sf, hsteps⟩ hn hp hconcl, hconcl, hside, s₀, hpre₀,
    htrans.premise_avail⟩

/-- The source set a schema sound on the traces `NR` keeps resolves to is sound there. -/
theorem SourceRefinement.resolve?_soundOn {r : SourceRefinement registry} (hr : r.SoundOn NR)
    {S : Sources registry F} (h : r.resolve? F = some S) : S.SoundOn NR := by
  have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G), S'.SoundOn NR →
      (heq ▸ S' : Sources registry F).SoundOn NR := by
    intro G heq S' hS'
    subst heq
    exact hS'
  unfold resolve? at h
  split at h
  · exact nomatch h
  · exact Option.some.inj h ▸ cast _ _ (hr _)

/-- **The resolved sources of refinements sound on the traces `NR` keeps are sound there**: the
raw sources are sound on every trace. -/
theorem GRuleRegistry.resolveSources_soundOn (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.SoundOn NR) →
      ∀ F, (registry.resolveSources refs F).SoundOn NR
  | [], _, F => Sources.Sound.soundOn (registry.rawSources_sound F)
  | r :: rest, hrefs, F => by
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        exact SourceRefinement.resolve?_soundOn (hrefs r (List.mem_cons_self ..)) h
      · exact registry.resolveSources_soundOn
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

/-- Two lists of refinements sound on the traces `NR` keeps make one, appended. -/
theorem SourceRefinement.soundOn_append {refs refs' : List (SourceRefinement registry)}
    (h : ∀ r ∈ refs, r.SoundOn NR) (h' : ∀ r ∈ refs', r.SoundOn NR) :
    ∀ r ∈ refs ++ refs', r.SoundOn NR :=
  fun r hr => (List.mem_append.mp hr).elim (h r) (h' r)

end SoundOn

/-! ### The certificates in the form that extends the valuation

`…SoundOn NR` says that a context realized on a trace has a case realized, by some valuation.
`…ExtendsOn NR` says more: from valuations under which the context holds, valuations that agree
with them below the context's supply under which the case, materialized on the context, holds.
The checker's `producer` reductions are in the extending form for the refinements certified so
(`producer_extendsOn`); the raw sources have no refinement, so they are
(`GRuleRegistry.resolveSources_extendsOn`). -/

/-- **The certificate of a refined source query in the extending form**, on the traces `NR`
keeps: from valuations under which a context with the query holds, with a provider assignment of
the trace, valuations that agree with them below a supply that bounds the context, under which one
of the cases the refinement gives from that supply, materialized on the context, holds with the
same provider assignment. -/
def RefinedSources.ExtendsOn {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (NR : GDetailedTrace Sig → Prop) : RefinedSources registry F → Prop
  | ⟨alternatives⟩ =>
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → NR dt →
    ∀ {next : Supply} {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)}, next.Bounds ctx →
      alternatives next ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ c ∈ ctx, c.holds registry dt tv iv π) →
        ∃ sourceCase ∈ cases, ∃ tv' iv',
          (∀ m : TermMetaId, m.val < next.term → tv' m = tv m) ∧
          (∀ x : TimeMetaId, x.val < next.slot → iv' x = iv x) ∧
          ∀ c ∈ sourceCase.materialize querySlot next.slot ctx, c.holds registry dt tv' iv' π

/-- **A source set's refinement in the extending form**, on the traces `NR` keeps. -/
def Sources.ExtendsOn {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (NR : GDetailedTrace Sig → Prop) (S : Sources registry F) : Prop :=
  ∀ R ∈ S.refined, R.ExtendsOn NR

/-- **A source-refinement schema in the extending form**, on the traces `NR` keeps: the source
set it gives for every matcher substitution. -/
def SourceRefinement.ExtendsOn {registry : GRuleRegistry Sig} (NR : GDetailedTrace Sig → Prop)
    (r : SourceRefinement registry) : Prop :=
  ∀ σ, (r.sourcesFor σ).ExtendsOn NR

section ExtendsOn

variable {registry : GRuleRegistry Sig} {F : GFactPattern Sig} {NR : GDetailedTrace Sig → Prop}

/-- The raw sources have no refinement. -/
theorem GRuleRegistry.rawSources_extendsOn (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    (registry.rawSources F).ExtendsOn NR :=
  fun _ h => nomatch h

/-- A schema whose source sets have no refinement is in the extending form. -/
theorem SourceRefinement.extendsOn_of_unrefined {r : SourceRefinement registry}
    (h : ∀ σ, (r.sourcesFor σ).refined = none) : r.ExtendsOn NR := fun σ R hR => by
  rw [h σ] at hR
  cases hR

/-- The source set a schema in the extending form resolves to is in the extending form. -/
theorem SourceRefinement.resolve?_extendsOn {r : SourceRefinement registry}
    (hr : r.ExtendsOn NR) {S : Sources registry F} (h : r.resolve? F = some S) :
    S.ExtendsOn NR := by
  have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G),
      S'.ExtendsOn NR → (heq ▸ S' : Sources registry F).ExtendsOn NR := by
    intro G heq S' hS'
    subst heq
    exact hS'
  unfold SourceRefinement.resolve? at h
  split at h
  · exact nomatch h
  · exact Option.some.inj h ▸ cast _ _ (hr _)

/-- **The resolved sources of refinements in the extending form are in the extending form.** -/
theorem GRuleRegistry.resolveSources_extendsOn (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.ExtendsOn NR) →
      ∀ F, (registry.resolveSources refs F).ExtendsOn NR
  | [], _, F => registry.rawSources_extendsOn F
  | r :: rest, hrefs, F => by
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        exact SourceRefinement.resolve?_extendsOn (hrefs r (List.mem_cons_self ..)) h
      · exact registry.resolveSources_extendsOn
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

end ExtendsOn

/-- The source set a sound schema resolves to is sound. -/
theorem SourceRefinement.resolve?_sound {registry : GRuleRegistry Sig}
    {r : SourceRefinement registry} (hr : r.Sound) {F : GFactPattern Sig}
    {S : Sources registry F} (h : r.resolve? F = some S) : S.Sound :=
  Sources.soundOn_true.mp (resolve?_soundOn (SourceRefinement.Sound.soundOn hr) h)

/-- **The resolved sources of sound refinements are sound.** -/
theorem GRuleRegistry.resolveSources_sound (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.Sound) →
      ∀ F, (registry.resolveSources refs F).Sound :=
  fun hrefs F => Sources.soundOn_true.mp
    (registry.resolveSources_soundOn
      (fun r hr => SourceRefinement.Sound.soundOn (hrefs r hr)) F)

/-- **A certificate for a list of refinements**, found by instance search: every refinement of
`refs` is sound.  The tactics close a goal with a plan only when they find one for the
refinements the plan was checked against: for those of a `using` clause, or for the
registry's `DefaultSources`.  A model registers one for each list it names
(`instance : CertifiedSources mySources := ⟨mySources_sound⟩`); the instances below cover the
empty list and appends, and the frontend registers one for the sources it derives. -/
class CertifiedSources {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry)) :
    Prop where
  sound : ∀ r ∈ refs, r.Sound

instance CertifiedSources.nil {registry : GRuleRegistry Sig} :
    CertifiedSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance CertifiedSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : CertifiedSources refs]
    [h' : CertifiedSources refs'] : CertifiedSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.sound r) (h'.sound r)⟩

/-- **A certificate for a list of refinements over the traces `NR` keeps**, found by instance
search: every refinement of `refs` is sound there.  The tactics that work over the traces a
model's redundancy criteria `R` keep (`certify` and those that take a plan or a step by hand)
close a goal with a plan when they find one for `R.NonRedundant` and the refinements the plan was
checked against; a list with a `CertifiedSources` instance has one for every `NR`
(`CertifiedSourcesOn.ofCertified`).  A model registers one for a list of sources that only its
criteria make sound
(`instance : CertifiedSourcesOn criteria.NonRedundant mySources := ⟨mySources_soundOn⟩`). -/
class CertifiedSourcesOn {registry : GRuleRegistry Sig} (NR : GDetailedTrace Sig → Prop)
    (refs : List (SourceRefinement registry)) : Prop where
  sound : ∀ r ∈ refs, r.SoundOn NR

/-- Sources certified over every trace are certified over the traces any predicate keeps. -/
theorem CertifiedSources.soundOn {registry : GRuleRegistry Sig}
    (NR : GDetailedTrace Sig → Prop) (refs : List (SourceRefinement registry))
    [h : CertifiedSources refs] : ∀ r ∈ refs, r.SoundOn NR :=
  fun r hr => SourceRefinement.Sound.soundOn (h.sound r hr)

instance CertifiedSourcesOn.ofCertified {registry : GRuleRegistry Sig}
    {NR : GDetailedTrace Sig → Prop} {refs : List (SourceRefinement registry)}
    [CertifiedSources refs] : CertifiedSourcesOn NR refs :=
  ⟨CertifiedSources.soundOn NR refs⟩

instance CertifiedSourcesOn.append {registry : GRuleRegistry Sig}
    {NR : GDetailedTrace Sig → Prop} {refs refs' : List (SourceRefinement registry)}
    [h : CertifiedSourcesOn NR refs] [h' : CertifiedSourcesOn NR refs'] :
    CertifiedSourcesOn NR (refs ++ refs') :=
  ⟨SourceRefinement.soundOn_append h.sound h'.sound⟩

-- ============================================================================
-- Recursive covering (the message-deduction backward analysis)
-- ============================================================================

/-- **Covering** a fact pattern `F` to a terminal predicate `P` on rules, within
`fuel` recursion depth.  Every covering source of `F` is either a **terminal** rule
(`P R`), **impossible** (`Imp F R` — it cannot actually produce `F` in this trace,
e.g. `pub`/`gen_fresh`/`kuApply` for a fresh secret), or **recurses** onto one of
that rule's premises.  `P` and `Imp` are left to the property side, so the engine
stays protocol-agnostic. -/
def GRuleRegistry.Covered (registry : GRuleRegistry Sig) (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry)) : Nat → GFactPattern Sig → Prop
  | 0, F => ∀ R ∈ (registry.resolveSources refs F).rules, P R ∨ Imp F R
  | n + 1, F => ∀ R ∈ (registry.resolveSources refs F).rules,
      P R ∨ Imp F R ∨ ∃ G ∈ R.rule.premises, registry.Covered P Imp refs n G

/-- **Covering soundness.**  If `F` is covered to terminal `P` / impossible `Imp`,
then in any valid trace where `F`'s instance is reachable, some step fired a
`P`-rule.  `hImp` discharges the impossible leaves using the producer's conclusion
and side conditions (where `pub_not_producer` etc. + `IsFresh` plug in).  By
induction on fuel: `Sources.producer` gives the (earlier) producer; a terminal rule
witnesses `P`, an impossible one is refuted by `hImp`, a recursing one had its
premise available so the IH applies one step down. -/
theorem GRuleRegistry.Covered_sound (registry : GRuleRegistry Sig)
    (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hImp : ∀ {F : GFactPattern Sig} {p : Nat} (hp : p < dt.length),
      Imp F (dt[p]'hp).lawfulRule → ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion →
      (dt[p]'hp).sideConditionsHold → False) :
    ∀ (n : Nat) (F : GFactPattern Sig), registry.Covered P Imp refs n F →
    ∀ {i : Nat} {s₁ : GState Sig}, GSteps registry initialState (dt.take i) s₁ →
    ∀ {qv : Sig.TermValuation}, F.evalT registry.theory qv ∈ s₁ →
    ∃ p, ∃ hp : p < dt.length, p < i ∧ P (dt[p]'hp).lawfulRule := by
  intro n
  induction n with
  | zero =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, _⟩ :=
      (registry.resolveSources refs F).producer (registry.resolveSources_sound hrefs F) htr hpre
        hmem
    rcases hcov _ hrule with hP | himp
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
  | succ n ih =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, s₀, hpre₀, hprem⟩ :=
      (registry.resolveSources refs F).producer (registry.resolveSources_sound hrefs F) htr hpre
        hmem
    rcases hcov _ hrule with hP | himp | ⟨G, hGmem, hGcov⟩
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
    · have hGs₀ : G.evalT registry.theory (dt[p]'hp).valuation ∈ s₀ := by
        have htheory := registry.step_theory htr hp
        rw [← htheory]
        exact hprem _ (GStep.mem_premise.mpr ⟨G, hGmem, rfl⟩)
      obtain ⟨p', hp', hp'i, hP'⟩ := ih G hGcov hpre₀ hGs₀
      exact ⟨p', hp', Nat.lt_trans hp'i hpi, hP'⟩

/-!
Refinements are most natural to *state* over **terms** — "the intruder can
construct an instance of `t` only via these ingredients" — even though the engine
reasons over facts. A user provides a `TermSourceRefinement` instance whose proof
is uniform over matcher substitutions; it expands to a fact-level schema for
`KU t`.
-/

/-- The certificate of a term-facing schema. -/
class TermSourceRefinementSound (registry : GRuleRegistry Sig) (t : Sig.GTermPattern)
    [inst : TermSourceRefinement registry t] : Prop where
  /-- The ingredients are genuine registry rules. -/
  subset : ∀ σ, inst.ingredients σ ⊆ registry.rules
  /-- They cover every producer of every matcher-instantiated `KU t`. -/
  sound : ∀ σ, registry.SourcesCovered (.KU (t.subst σ.toSubst)) (inst.ingredients σ)
  /-- Each refinement is sound. -/
  refined : ∀ σ, ∀ R ∈ inst.refined σ, R.Sound

/-- The expansion of a certified term refinement is sound. -/
theorem TermSourceRefinement.toRefinement_sound {registry : GRuleRegistry Sig}
    (t : Sig.GTermPattern) [inst : TermSourceRefinement registry t]
    [h : TermSourceRefinementSound registry t] : (toRefinement (registry := registry) t).Sound :=
  fun σ => ⟨h.subset σ, h.sound σ, h.refined σ⟩

end Tamalean.Core
