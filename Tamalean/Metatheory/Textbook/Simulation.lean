module

public import Tamalean.Metatheory.Textbook.Requirements

/-!
# Simulating the textbook attacker with the split attacker with destructor constructions, and back

Two simulations, each step by step, keeping the labels without `KU` actions (`kuFreeLabels`):

* **textbook → full** (`TextbookAttacker.simulate_textbook`): every step of the textbook registry
  becomes steps of the registry with destructor constructions.  A protocol step and `fr` are the
  same steps, and `send` becomes the `isend` of the registry with destructor constructions, with the
  same action; `recv` becomes `irecv` followed by `coerce`; `pub`, `fresh` and an application of a
  symbol become `pub`, `gen_fresh` and the construction rule of the symbol in the registry with
  destructor constructions (it has one for every symbol: the registry's for a constructor, its own
  for a destructor).  The textbook attacker's knowledge `K(t)` is the split attacker's `KU(t)`
  (`TextbookAttacker.toSplit`).  Over a union, taking a union apart needs more (`Unions.lean`).
* **destructor constructions → textbook** (`TextbookAttacker.simulate_full`): every step of the
  registry with destructor constructions becomes steps of the textbook registry.  A protocol step,
  `fr` and `isend` are the same; `irecv`, `pub`, `gen_fresh` and the construction rule of a
  destructor become `recv`, `pub`, `fresh` and the rule that applies the destructor; the union
  deconstruction `d_mun` becomes the rule that takes the union apart; every other rule of the split
  attacker is derived (`TextbookAttacker.derivedB`, the per-model check) and becomes a silent block
  of applications (`TextbookAttacker.derivable_reaches`).  The split attacker's `KU(t)` and `KD(t)`
  are both the textbook attacker's `K(t)` (`TextbookAttacker.ofSplit`).

In both, the run on the other side keeps the same linear facts and at least the mapped persistent
facts (`TextbookAttacker.Rel`).  The steps that one side adds or drops log nothing or only `KU`,
so the labels agree once `KU` actions and silent steps are dropped.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
  Tamalean.Metatheory.DestructorConstructions

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace TextbookAttacker

/-! ## Runs related by a map of facts -/

open Tamalean.Spec.TextbookAttacker

/-- **The run `sB` against the run `sA`, under the map of facts `g`**: the same linear facts, and
at least the mapped persistent facts. -/
def Rel (g : GFact Sig → GFact Sig) (sA sB : GState Sig) : Prop :=
  sB.linear = sA.linear ∧ ∀ f ∈ sA.persistent, g f ∈ sB.persistent

theorem Rel.init (g : GFact Sig → GFact Sig) : Rel g (initialState : GState Sig) initialState :=
  ⟨rfl, by simp⟩

/-- **A map of facts between the two attackers**: it keeps whether a fact is persistent and fixes
every linear fact. -/
structure FactMap (g : GFact Sig → GFact Sig) : Prop where
  persistent : ∀ f, (g f).isPersistent = f.isPersistent
  linear : ∀ f, f.isPersistent = false → g f = f

theorem factMap_toSplit : FactMap (toSplit Sig) :=
  ⟨toSplit_isPersistent, fun _ h => toSplit_of_notKnowledge (isKnowledge_of_linear h)⟩

theorem factMap_ofSplit : FactMap (ofSplit Sig) :=
  ⟨ofSplit_isPersistent, fun _ h => ofSplit_of_notKnowledge (isKnowledge_of_linear h)⟩

theorem filterLinear_map {g : GFact Sig → GFact Sig} (hg : FactMap g) (fs : Multiset (GFact Sig)) :
    filterLinear (fs.map g) = filterLinear fs := by
  simp only [filterLinear, Multiset.filter_map]
  have : fs.filter ((fun f => f.isPersistent = false) ∘ g) =
      fs.filter fun f => f.isPersistent = false :=
    Multiset.filter_congr fun f _ => by simp [hg.persistent]
  rw [this]
  conv_rhs => rw [← Multiset.map_id (Multiset.filter _ fs)]
  exact Multiset.map_congr rfl fun f hf => hg.linear f (Multiset.mem_filter.mp hf).2

theorem mem_filterPersistent_map {g : GFact Sig → GFact Sig} (hg : FactMap g)
    {fs : Multiset (GFact Sig)} {f : GFact Sig} (hf : f ∈ filterPersistent fs) :
    g f ∈ filterPersistent (fs.map g) := by
  rw [mem_filterPersistent] at hf ⊢
  exact ⟨Multiset.mem_map_of_mem _ hf.1, by rw [hg.persistent]; exact hf.2⟩

/-- **A step fires at the mapped facts**: when `st'` reads and concludes the facts of `st` under a
map of facts, it fires in a run related to the run of `st`, and the runs stay related. -/
theorem fire_mapped {R R' : GRuleRegistry Sig} [RegistryCarrier R] [RegistryCarrier R']
    {g : GFact Sig → GFact Sig} (hg : FactMap g)
    {sA sA' sB : GState Sig} {st st' : GStep Sig} (ht : GTransition R sA st sA')
    (hmem : st'.lawfulRule ∈ R'.rules) (hth : st'.theory = R'.theory)
    (hside : st'.sideConditionsHold) (hP : st'.premise = st.premise.map g)
    (hQ : st'.conclusion = st.conclusion.map g) (hrel : Rel g sA sB) :
    ∃ sB', GTransition R' sB st' sB' ∧ Rel g sA' sB' := by
  cases ht with
  | mk _ frame _ _ _ hpers =>
    obtain ⟨hl, hp⟩ := hrel
    refine ⟨⟨frame.linear + filterLinear st'.conclusion,
      sB.persistent ∪ filterPersistent st'.conclusion⟩, ?_, ?_, ?_⟩
    · refine GTransition.mk' st' ⟨frame.linear, sB.persistent⟩ hmem hth hside ?_ ?_ rfl
      · intro f hf
        rw [hP] at hf
        obtain ⟨hfm, hfp⟩ := mem_filterPersistent.mp hf
        obtain ⟨f₀, hf₀, rfl⟩ := Multiset.mem_map.mp hfm
        exact hp f₀ (hpers (mem_filterPersistent.mpr ⟨hf₀, by rwa [hg.persistent] at hfp⟩))
      · cases sB
        simp only at hl ⊢
        rw [hl, hP, filterLinear_map hg]
    · simp only
      rw [hQ, filterLinear_map hg]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (hp f hf)
      · refine Finset.mem_union_right _ ?_
        rw [hQ]
        exact mem_filterPersistent_map hg hf

/-! ## Facts of patterns -/

section Patterns

variable {T : GTheory Sig} {ρ : Sig.TermValuation}

/-- A pattern's fact is knowledge exactly when the pattern is `KU`, `KD` or `K`. -/
theorem isKnowledge_evalT (F : GFactPattern Sig) :
    (F.evalT T ρ).isKnowledge = (knowledgeTerm F).isSome := by
  cases F <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.isKnowledge, knowledgeTerm]

/-- **A protocol rule reads and concludes no knowledge.** -/
theorem protocol_not_knowledge {lr : GLawfulProtocolRule Sig} (hr : lr.role = .protocol) :
    ∀ F ∈ lr.rule.premises ++ lr.rule.conclusions, knowledgeTerm F = none := by
  have hv := lr.valid
  rw [hr] at hv
  have hp := GProtocolRule.premisesProtocolOnly_of_valid hv
  have hc := GProtocolRule.conclusionsProtocolOnly_of_valid hv
  simp only [GProtocolRule.premisesProtocolOnly, GProtocolRule.conclusionsProtocolOnly,
    List.all_eq_true] at hp hc
  intro F hF
  rcases List.mem_append.mp hF with hF | hF
  · have := hp F hF; cases F <;> simp_all [knowledgeTerm]
  · have := hc F hF; cases F <;> simp_all [knowledgeTerm]

/-- **A map of facts fixes a protocol step's premises and conclusions.** -/
theorem protocol_map {g : GFact Sig → GFact Sig} (hg : ∀ f, f.isKnowledge = false → g f = f)
    {st : GStep Sig} (hr : st.lawfulRule.role = .protocol) :
    st.premise.map g = st.premise ∧ st.conclusion.map g = st.conclusion := by
  have h := protocol_not_knowledge hr
  have hfix : ∀ F ∈ st.lawfulRule.rule.premises ++ st.lawfulRule.rule.conclusions,
      g (F.evalT st.theory st.valuation) = F.evalT st.theory st.valuation := fun F hF =>
    hg _ (by rw [isKnowledge_evalT, h F hF]; rfl)
  constructor
  · simp only [GStep.premise, Multiset.map_coe, List.map_map]
    congr 1
    exact List.map_congr_left fun F hF => hfix F (List.mem_append_left _ hF)
  · simp only [GStep.conclusion, Multiset.map_coe, List.map_map]
    congr 1
    exact List.map_congr_left fun F hF => hfix F (List.mem_append_right _ hF)

@[simp] theorem evalT_In' (p : Sig.GTermPattern) :
    (GFactPattern.In p).evalT T ρ = GFact.In (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_Out' (p : Sig.GTermPattern) :
    (GFactPattern.Out p).evalT T ρ = GFact.Out (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

@[simp] theorem evalT_Fr' (p : Sig.GTermPattern) :
    (GFactPattern.Fr p).evalT T ρ = GFact.Fr (T.normTerm (p.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

end Patterns

/-! ## Labels -/

/-- Two steps with the same label have the same `kuFreeLabels`. -/
theorem kuFreeLabels_singleton_congr {st st' : GStep Sig} (h : st'.label = st.label) :
    GDetailedTrace.kuFreeLabels [st'] = GDetailedTrace.kuFreeLabels [st] := by
  simp [GDetailedTrace.kuFreeLabels, h]

/-- A step whose rule logs only `KU` adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_of_logsKU {st : GStep Sig}
    (h : ∀ A ∈ st.lawfulRule.rule.actions, logsKU A = true) :
    GDetailedTrace.kuFreeLabels [st] = [] := by
  refine GDetailedTrace.kuFreeLabels_singleton_eq_nil fun a ha => ?_
  obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
  have := h A hA
  cases A <;> simp_all [logsKU, evalT_actKU']
  rfl

/-- A silent step adds nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_of_silent {st : GStep Sig} (h : st.lawfulRule.rule.actions = []) :
    GDetailedTrace.kuFreeLabels [st] = [] :=
  kuFreeLabels_of_logsKU (by simp [h])

/-- Silent steps add nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_of_reaches {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    {s s' : GState Sig} {blk : GDetailedTrace Sig} (h : Reaches registry s blk s') :
    blk.kuFreeLabels = [] :=
  GDetailedTrace.kuFreeLabels_eq_nil_of_ku fun st hst a ha => by
    rw [h.2.2.2 st hst] at ha
    simp at ha

/-! ## Textbook → full -/

section ToFull

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature}

/-- `recv` becomes `irecv` followed by `coerce`, and the split attacker with destructor
constructions has the `KD` of what he receives. -/
theorem simulate_recv (hok : Ok registry E) {sT sT' sF : GState Sig} {v : Sig.TermValuation}
    (ht : GTransition registry.textbook sT ⟨recv Sig, v, registry.theory⟩ sT')
    (hrel : Rel (toSplit Sig) sT sF) :
    ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
      Rel (toSplit Sig) sT' sF' ∧
      GFact.KD (registry.theory.normTerm (v GTermPattern.x_id)) ∈ sF'.persistent ∧
      blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [⟨recv Sig, v, registry.theory⟩] := by
  set T := registry.theory
  set t := T.normTerm (v GTermPattern.x_id)
  have hfull : ∀ lr ∈ registry.rules, lr ∈ registry.withDestructorConstructions.rules :=
    fun _ h => registry.mem_withDestructorConstructions h
  have hprem : (⟨recv Sig, v, T⟩ : GStep Sig).premise = {GFact.Out t} := by
    simp [GStep.premise, recv, t]
  have hconc : (⟨recv Sig, v, T⟩ : GStep Sig).conclusion = {knowFact Sig t} := by
    simp [GStep.conclusion, recv, t]
  cases ht with
  | mk _ frame _ _ _ hpers =>
    obtain ⟨hl, hp⟩ := hrel
    -- `irecv`
    let st₁ : GStep Sig := ⟨AttackerRules.irecv Sig, v, T⟩
    have hprem₁ : st₁.premise = {GFact.Out t} := by
      simp [st₁, GStep.premise, AttackerRules.irecv, t]
    have hconc₁ : st₁.conclusion = {GFact.KD t} := by
      simp [st₁, GStep.conclusion, AttackerRules.irecv, evalT_KD', t]
    have ht₁ : GTransition registry.withDestructorConstructions sF st₁
        ⟨frame.linear, sF.persistent ∪ {GFact.KD t}⟩ := by
      refine GTransition.mk' st₁ ⟨frame.linear, sF.persistent⟩ (hfull _ hok.irecv) rfl
        (by intro c hc; simp [st₁, AttackerRules.irecv] at hc) ?_ ?_ ?_
      · intro f hf
        rw [hprem₁] at hf
        simp only [filterPersistent, Multiset.toFinset_filter, Finset.mem_filter,
          Multiset.mem_toFinset, Multiset.mem_singleton] at hf
        obtain ⟨rfl, h⟩ := hf
        simp at h
      · cases sF
        simp only at hl ⊢
        rw [hl, hprem, hprem₁]
      · rw [hconc₁]
        simp [filterLinear, filterPersistent, Multiset.filter_singleton]
    -- `coerce`
    let st₂ : GStep Sig := ⟨AttackerRules.coerce Sig, fun _ => t, T⟩
    have htt : T.normTerm t = t := T.normTerm_idempotent _
    have hprem₂ : st₂.premise = {GFact.KD t} := by
      simp [st₂, GStep.premise, AttackerRules.coerce, evalT_KD', htt]
    have hconc₂ : st₂.conclusion = {GFact.KU t} := by
      simp [st₂, GStep.conclusion, AttackerRules.coerce, evalT_KU', htt]
    have ht₂ := fire_persistent (registry := registry.withDestructorConstructions)
      (t := ⟨frame.linear, sF.persistent ∪ {GFact.KD t}⟩) (st := st₂) (hfull _ hok.coerce) rfl
      (by intro c hc; simp [st₂, AttackerRules.coerce] at hc)
      (by rw [hprem₂]; exact filterLinear_eq_zero (by simp))
      (by
        rw [hprem₂]
        intro f hf
        rw [mem_filterPersistent, Multiset.mem_singleton] at hf
        rw [hf.1]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
      (by rw [hconc₂]; exact filterLinear_eq_zero (by simp))
    refine ⟨[st₁, st₂], _, (GSteps.single ht₁).append (GSteps.single ht₂), ⟨?_, ?_⟩,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)), ?_⟩
    · simp only
      rw [hconc]
      simp [filterLinear, Multiset.filter_singleton]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hp f hf))
      · rw [hconc] at hf
        obtain ⟨hfm, -⟩ := mem_filterPersistent.mp hf
        rw [Multiset.mem_singleton] at hfm
        subst hfm
        refine Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨?_, rfl⟩)
        rw [hconc₂, toSplit_knowFact]
        exact Multiset.mem_singleton_self _
    · rw [show [st₁, st₂] = [st₁] ++ [st₂] from rfl, GDetailedTrace.kuFreeLabels_append,
        kuFreeLabels_of_silent (st := st₁) rfl, kuFreeLabels_of_silent (st := ⟨recv Sig, v, T⟩) rfl,
        kuFreeLabels_of_logsKU (st := st₂) (by simp [st₂, AttackerRules.coerce, logsKU])]
      rfl

/-- **A step of the textbook registry that takes no union apart is simulated by steps of the
registry with destructor constructions.** -/
theorem simulate_textbook_step_of (hok : Ok registry E) {sT sT' sF : GState Sig} {st : GStep Sig}
    (hcase : st.lawfulRule ∈ baseRules Sig ∨
      (st.lawfulRule ∈ registry.rules ∧ st.lawfulRule.role = .protocol))
    (ht : GTransition registry.textbook sT st sT') (hrel : Rel (toSplit Sig) sT sF) :
    ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
      Rel (toSplit Sig) sT' sF' ∧ blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  have hth : st.theory = registry.theory := ht.theory_eq
  have hside := ht.side
  have hfull : ∀ lr ∈ registry.rules, lr ∈ registry.withDestructorConstructions.rules :=
    fun _ h => registry.mem_withDestructorConstructions h
  obtain ⟨lr, v, th⟩ := st
  simp only at hth
  subst hth
  -- one step of the registry with destructor constructions at the mapped facts
  have one : ∀ (st' : GStep Sig), st'.lawfulRule ∈ registry.withDestructorConstructions.rules →
      st'.theory = registry.theory → st'.sideConditionsHold →
      st'.premise = (GStep.premise ⟨lr, v, registry.theory⟩).map (toSplit Sig) →
      st'.conclusion = (GStep.conclusion ⟨lr, v, registry.theory⟩).map (toSplit Sig) →
      GDetailedTrace.kuFreeLabels [st'] =
        GDetailedTrace.kuFreeLabels [⟨lr, v, registry.theory⟩] →
      ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
        Rel (toSplit Sig) sT' sF' ∧
        blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [⟨lr, v, registry.theory⟩] := by
    intro st' hmem hth' hside' hP hQ hlab
    obtain ⟨sF', ht', hrel'⟩ := fire_mapped factMap_toSplit ht hmem hth' hside' hP hQ hrel
    exact ⟨[st'], sF', GSteps.single ht', hrel', hlab⟩
  rcases hcase with hA | ⟨hmem, hr⟩
  · rcases (mem_baseRules Sig).mp hA with rfl | rfl | rfl | rfl | rfl | ⟨f, rfl⟩
    · -- `fr`: the same step
      exact one _ (hfull _ hok.fr) rfl hside (by simp [GStep.premise, TextbookAttacker.fr])
        (by simp [GStep.conclusion, TextbookAttacker.fr]) rfl
    · obtain ⟨blk, sF', h, hrel', -, hlab⟩ := simulate_recv hok ht hrel
      exact ⟨blk, sF', h, hrel', hlab⟩
    · -- `send`: the `isend` of the registry with destructor constructions
      exact one ⟨AttackerRules.isend Sig, v, registry.theory⟩ (hfull _ hok.isend) rfl
        (by intro c hc; simp [AttackerRules.isend] at hc)
        (by simp [GStep.premise, send, AttackerRules.isend, evalT_KU'])
        (by simp [GStep.conclusion, send, AttackerRules.isend])
        (kuFreeLabels_singleton_congr rfl)
    · -- `pub`
      exact one ⟨AttackerRules.pub Sig, v, registry.theory⟩ (hfull _ hok.pub) rfl hside
        (by simp [GStep.premise, pub, AttackerRules.pub])
        (by simp [GStep.conclusion, pub, AttackerRules.pub, evalT_KU'])
        ((kuFreeLabels_of_logsKU (by simp [AttackerRules.pub, logsKU])).trans
          (kuFreeLabels_of_silent rfl).symm)
    · -- `fresh`: `gen_fresh`
      exact one ⟨AttackerRules.genFresh Sig, v, registry.theory⟩ (hfull _ hok.genFresh) rfl
        (by intro c hc; simp [AttackerRules.genFresh] at hc)
        (by simp [GStep.premise, fresh, AttackerRules.genFresh])
        (by simp [GStep.conclusion, fresh, AttackerRules.genFresh, evalT_KU'])
        ((kuFreeLabels_of_logsKU (by simp [AttackerRules.genFresh, logsKU])).trans
          (kuFreeLabels_of_silent rfl).symm)
    · -- an application: the construction rule of the symbol in the registry with destructor
      -- constructions
      obtain ⟨lr', hmem', hrule⟩ : ∃ lr' ∈ registry.withDestructorConstructions.rules,
          lr'.rule = AttackerRules.kuApplyRule Sig f := by
        cases hf : Sig.isDestructor f with
        | true => exact ⟨_, registry.destructorConstruction_mem_withDestructorConstructions hf, rfl⟩
        | false => exact ⟨_, hfull _ (hok.construction f hf), rfl⟩
      exact one ⟨lr', v, registry.theory⟩ hmem' rfl
        (by intro c hc; simp [hrule, AttackerRules.kuApplyRule] at hc)
        (by
          simp only [GStep.premise, hrule, AttackerRules.kuApplyRule, apply, applyRule,
            argPatterns, Multiset.map_coe, List.map_map]
          congr 1
          exact List.map_congr_left fun i _ => by
            simp only [Function.comp_apply, evalT_know, toSplit_knowFact, evalT_KU'])
        (by
          simp only [GStep.conclusion, hrule, AttackerRules.kuApplyRule, apply, applyRule,
            argPatterns, Multiset.map_coe, List.map_map, List.map_cons, List.map_nil,
            evalT_know, toSplit_knowFact, evalT_KU'])
        ((kuFreeLabels_of_logsKU (by simp [hrule, AttackerRules.kuApplyRule, logsKU])).trans
          (kuFreeLabels_of_silent rfl).symm)
  · -- a protocol rule: the same step
    obtain ⟨hP, hQ⟩ := protocol_map (g := toSplit Sig) (fun _ h => toSplit_of_notKnowledge h)
      (st := ⟨lr, v, registry.theory⟩) hr
    exact one _ (hfull _ hmem) rfl hside hP.symm hQ.symm rfl

/-- **A step of the textbook registry of a registry whose theories bring no attacker rule is
simulated by steps of the registry with destructor constructions.** -/
theorem simulate_textbook_step (hok : Ok registry E)
    (hnu : ModuloTheory.attackerRules registry = [])
    {sT sT' sF : GState Sig} {st : GStep Sig}
    (ht : GTransition registry.textbook sT st sT') (hrel : Rel (toSplit Sig) sT sF) :
    ∃ blk sF', GSteps registry.withDestructorConstructions sF blk sF' ∧
      Rel (toSplit Sig) sT' sF' ∧ blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  refine simulate_textbook_step_of hok ?_ ht hrel
  rcases registry.mem_textbook.mp ht.rule_mem with h | h | h
  · exact .inl h
  · rw [hnu] at h
    cases h
  · exact .inr h

/-- **The simulation of a run of the textbook registry by a run of the registry with destructor
constructions**, for a registry whose theories bring no attacker rule, with the same labels once
`KU` actions and silent steps are dropped. -/
theorem simulate_textbook_run (hok : Ok registry E) (hnu : ModuloTheory.attackerRules registry = [])
    {dt : GDetailedTrace Sig} {sT : GState Sig}
    (h : GSteps registry.textbook initialState dt sT) :
    ∃ dt' sF, GSteps registry.withDestructorConstructions initialState dt' sF ∧
      Rel (toSplit Sig) sT sF ∧ dt'.kuFreeLabels = dt.kuFreeLabels := by
  induction h with
  | refl => exact ⟨[], initialState, .refl _, Rel.init _, rfl⟩
  | @ext s' s'' dt st _ hlast ih =>
      obtain ⟨dt', sF, h', hrel, hlab⟩ := ih
      obtain ⟨blk, sF', hblk, hrel', hlab'⟩ := simulate_textbook_step hok hnu hlast hrel
      refine ⟨dt' ++ blk, sF', h'.append hblk, hrel', ?_⟩
      rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_append, hlab, hlab']

/-- **Every trace of the textbook registry of a registry whose theories bring no attacker rule is
simulated by a trace of the registry with destructor constructions**, with the same labels once
`KU` actions and silent steps are dropped. -/
theorem simulate_textbook (hok : Ok registry E) (hnu : ModuloTheory.attackerRules registry = [])
    {dt : GDetailedTrace Sig} (h : registry.textbook.DetailedTraces dt) :
    ∃ dt', registry.withDestructorConstructions.DetailedTraces dt' ∧
      dt'.kuFreeLabels = dt.kuFreeLabels := by
  obtain ⟨sT, h⟩ := h
  obtain ⟨dt', sF, h', -, hlab⟩ := simulate_textbook_run hok hnu h
  exact ⟨dt', ⟨sF, h'⟩, hlab⟩

end ToFull

/-! ## Full → textbook -/

section ToTextbook

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry]
  {E : Equations Sig.toGTermSignature}

/-- **A step of a derived rule is simulated by a silent block of applications**
(`derivable_reaches`): the attacker of the textbook registry knows what the step reads, and the
block gives him what it concludes. -/
theorem simulate_derived (hE : IsNormalizingFor E registry.theory.normTerm)
    {sF sF' sT : GState Sig} {st : GStep Sig}
    (ht : GTransition registry.withDestructorConstructions sF st sF')
    (hd : Derived E st.lawfulRule) (hrel : Rel (ofSplit Sig) sF sT) :
    ∃ blk sT', GSteps registry.textbook sT blk sT' ∧ Rel (ofSplit Sig) sF' sT' ∧
      blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  have hth : st.theory = registry.theory := ht.theory_eq
  set T := registry.theory
  set prems := st.lawfulRule.rule.premises.filterMap knowledgeTerm
  -- the facts of a knowledge pattern
  have hfact : ∀ (F : GFactPattern Sig) (p : Sig.GTermPattern), knowledgeTerm F = some p →
      (F.evalT st.theory st.valuation).isPersistent = true ∧
        ofSplit Sig (F.evalT st.theory st.valuation) =
          knowFact Sig (T.normTerm (p.eval st.valuation)) := by
    intro F p hp
    rw [hth]
    rcases knowledgeTerm_eq_some hp with rfl | rfl | rfl
    · rw [evalT_KU']; exact ⟨rfl, rfl⟩
    · rw [evalT_KD']; exact ⟨rfl, rfl⟩
    · rw [evalT_know]; exact ⟨rfl, rfl⟩
  have hlinP : filterLinear st.premise = 0 :=
    filterLinear_eq_zero fun F hF => by
      obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
      obtain ⟨p, hp⟩ := hd.premises P hP
      exact (hfact P p hp).1
  have hlinQ : filterLinear st.conclusion = 0 :=
    filterLinear_eq_zero fun F hF => by
      obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hF
      obtain ⟨c, hc, -⟩ := hd.conclusions C hC
      exact (hfact C c hc).1
  cases ht with
  | mk _ frame _ _ _ hpers =>
    obtain ⟨hl, hp⟩ := hrel
    have hknown : ∀ q ∈ prems, Knows T st.valuation sT q := by
      intro q hq
      obtain ⟨P, hP, hpq⟩ := List.mem_filterMap.mp hq
      obtain ⟨hpers', hof⟩ := hfact P q hpq
      have hin : P.evalT st.theory st.valuation ∈ frame.persistent :=
        hpers (mem_filterPersistent.mpr ⟨GStep.mem_premise.mpr ⟨P, hP, rfl⟩, hpers'⟩)
      have := hp _ hin
      rwa [hof] at this
    obtain ⟨blk, sT', hR, hk⟩ := reaches_all (registry := registry) (ρ := st.valuation)
      (prems := prems) (P := fun c => derivable E prems c = true)
      (fun c hc s hs => derivable_reaches hE hc hs)
      (st.lawfulRule.rule.conclusions.filterMap knowledgeTerm)
      (fun c hc => by
        obtain ⟨C, hC, hCc⟩ := List.mem_filterMap.mp hc
        obtain ⟨c', hc', hder⟩ := hd.conclusions C hC
        rw [hCc] at hc'
        cases hc'
        exact hder) sT hknown
    refine ⟨blk, sT', hR.1, ⟨?_, ?_⟩, ?_⟩
    · simp only at hl ⊢
      rw [hR.2.1, hl, hlinP, hlinQ]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact hR.2.2.1 (hp f hf)
      · obtain ⟨hfm, -⟩ := mem_filterPersistent.mp hf
        obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hfm
        obtain ⟨c, hc, -⟩ := hd.conclusions C hC
        rw [(hfact C c hc).2]
        exact hk c (List.mem_filterMap.mpr ⟨C, hC, hc⟩)
    · rw [kuFreeLabels_of_reaches hR, kuFreeLabels_of_logsKU hd.actions]

/-- **A step of the registry with destructor constructions is simulated by steps of the textbook
registry.** -/
theorem simulate_full_step (hok : Ok registry E) (hE : IsNormalizingFor E registry.theory.normTerm)
    {sF sF' sT : GState Sig} {st : GStep Sig}
    (ht : GTransition registry.withDestructorConstructions sF st sF')
    (hrel : Rel (ofSplit Sig) sF sT) :
    ∃ blk sT', GSteps registry.textbook sT blk sT' ∧ Rel (ofSplit Sig) sF' sT' ∧
      blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  have hth : st.theory = registry.theory := ht.theory_eq
  have hside := ht.side
  have hmemst := ht.rule_mem
  obtain ⟨lr, v, th⟩ := st
  simp only at hth
  subst hth
  -- one step of the textbook registry at the mapped facts
  have one : ∀ (st' : GStep Sig), st'.lawfulRule ∈ registry.textbook.rules →
      st'.theory = registry.theory → st'.sideConditionsHold →
      st'.premise = (GStep.premise ⟨lr, v, registry.theory⟩).map (ofSplit Sig) →
      st'.conclusion = (GStep.conclusion ⟨lr, v, registry.theory⟩).map (ofSplit Sig) →
      GDetailedTrace.kuFreeLabels [st'] =
        GDetailedTrace.kuFreeLabels [⟨lr, v, registry.theory⟩] →
      ∃ blk sT', GSteps registry.textbook sT blk sT' ∧ Rel (ofSplit Sig) sF' sT' ∧
        blk.kuFreeLabels = GDetailedTrace.kuFreeLabels [⟨lr, v, registry.theory⟩] := by
    intro st' hmem hth' hside' hP hQ hlab
    obtain ⟨sT', ht', hrel'⟩ := fire_mapped factMap_ofSplit ht hmem hth' hside' hP hQ hrel
    exact ⟨[st'], sT', GSteps.single ht', hrel', hlab⟩
  rcases List.mem_append.mp hmemst with hmem | hdc
  · rcases ruleOkB_cases (hok.rule _ hmem) with hr | rfl | rfl | rfl | rfl | rfl | hder | hun
    · -- a protocol rule: the same step
      obtain ⟨hP, hQ⟩ := protocol_map (g := ofSplit Sig) (fun _ h => ofSplit_of_notKnowledge h)
        (st := ⟨lr, v, registry.theory⟩) hr
      exact one _ (registry.protocol_mem_textbook hmem hr) rfl hside hP.symm hQ.symm rfl
    · -- `fr`: the same step
      exact one _ (registry.attacker_mem_textbook (.inl rfl)) rfl hside
        (by simp [GStep.premise, TextbookAttacker.fr])
        (by simp [GStep.conclusion, TextbookAttacker.fr]) rfl
    · -- `isend`: the textbook attacker's `send`
      exact one ⟨send Sig, v, registry.theory⟩
        (registry.attacker_mem_textbook (.inr (.inr (.inl rfl)))) rfl
        (by intro c hc; simp [send] at hc)
        (by simp [GStep.premise, send, AttackerRules.isend, evalT_KU'])
        (by simp [GStep.conclusion, send, AttackerRules.isend])
        (kuFreeLabels_singleton_congr rfl)
    · -- `irecv`: `recv`
      exact one ⟨recv Sig, v, registry.theory⟩
        (registry.attacker_mem_textbook (.inr (.inl rfl))) rfl
        (by intro c hc; simp [recv] at hc)
        (by simp [GStep.premise, recv, AttackerRules.irecv])
        (by simp [GStep.conclusion, recv, AttackerRules.irecv, evalT_KD'])
        ((kuFreeLabels_of_silent rfl).trans (kuFreeLabels_of_silent rfl).symm)
    · -- `pub`
      exact one ⟨pub Sig, v, registry.theory⟩
        (registry.attacker_mem_textbook (.inr (.inr (.inr (.inl rfl))))) rfl hside
        (by simp [GStep.premise, pub, AttackerRules.pub])
        (by simp [GStep.conclusion, pub, AttackerRules.pub, evalT_KU'])
        ((kuFreeLabels_of_silent rfl).trans
          (kuFreeLabels_of_logsKU (by simp [AttackerRules.pub, logsKU])).symm)
    · -- `gen_fresh`: `fresh`
      exact one ⟨fresh Sig, v, registry.theory⟩
        (registry.attacker_mem_textbook (.inr (.inr (.inr (.inr rfl))))) rfl
        (by intro c hc; simp [fresh] at hc)
        (by simp [GStep.premise, fresh, AttackerRules.genFresh])
        (by simp [GStep.conclusion, fresh, AttackerRules.genFresh, evalT_KU'])
        ((kuFreeLabels_of_silent rfl).trans
          (kuFreeLabels_of_logsKU (by simp [AttackerRules.genFresh, logsKU])).symm)
    · exact simulate_derived hE ht (derived_of_derivedB hder) hrel
    · -- the union deconstruction: the theory's rule that takes the union apart
      obtain ⟨u, hu, hr⟩ := unionRuleB_spec hun
      replace hr : lr.rule = AttackerRules.kdUnionRule Sig u := hr
      obtain ⟨r, hmem', hru⟩ := ModuloTheory.mem_unionSymbols.mp hu
      obtain ⟨x, y, hxy, hp, ha, hc, hs⟩ := takeApart_shape hru
      have hyx : y ≠ x := Ne.symm hxy
      exact one ⟨r, fun m => if m = x then v ⟨0⟩ else v ⟨1⟩, registry.theory⟩
        (registry.attackerRule_mem_textbook hmem') rfl
        (by intro c hc'; simp [hs] at hc')
        (by simp [GStep.premise, hp, hr, hyx, AttackerRules.kdUnionRule, evalT_KD'])
        (by simp [GStep.conclusion, hc, hr, AttackerRules.kdUnionRule, evalT_KD'])
        ((kuFreeLabels_of_silent ha).trans
          (kuFreeLabels_of_silent (by simp [hr, AttackerRules.kdUnionRule])).symm)
  · -- the construction rule of a destructor: the rule that applies the destructor
    obtain ⟨d, -, rfl⟩ := (AttackerRules.mem_destructorConstructions Sig).mp hdc
    exact one ⟨apply Sig d, v, registry.theory⟩ (registry.apply_mem_textbook d) rfl
      (by intro c hc; simp [apply, applyRule] at hc)
      (by
        simp only [GStep.premise, AttackerRules.destructorConstruction,
          AttackerRules.kuApplyRule, apply, applyRule, argPatterns, Multiset.map_coe,
          List.map_map]
        congr 1
        exact List.map_congr_left fun i _ => by
          simp only [Function.comp_apply, evalT_know, evalT_KU', ofSplit_KU])
      (by
        simp only [GStep.conclusion, AttackerRules.destructorConstruction,
          AttackerRules.kuApplyRule, apply, applyRule, argPatterns, Multiset.map_coe,
          List.map_map, List.map_cons, List.map_nil, evalT_know, ofSplit_KU, evalT_KU'])
      ((kuFreeLabels_of_silent rfl).trans
        (kuFreeLabels_of_logsKU (by
          simp [AttackerRules.destructorConstruction, AttackerRules.kuApplyRule, logsKU])).symm)

/-- **The simulation of a run of the registry with destructor constructions by a run of the textbook
registry**, with the same labels once `KU` actions and silent steps are dropped. -/
theorem simulate_full_run (hok : Ok registry E) (hE : IsNormalizingFor E registry.theory.normTerm)
    {dt : GDetailedTrace Sig} {sF : GState Sig}
    (h : GSteps registry.withDestructorConstructions initialState dt sF) :
    ∃ dt' sT, GSteps registry.textbook initialState dt' sT ∧ Rel (ofSplit Sig) sF sT ∧
      dt'.kuFreeLabels = dt.kuFreeLabels := by
  induction h with
  | refl => exact ⟨[], initialState, .refl _, Rel.init _, rfl⟩
  | @ext s' s'' dt st _ hlast ih =>
      obtain ⟨dt', sT, h', hrel, hlab⟩ := ih
      obtain ⟨blk, sT', hblk, hrel', hlab'⟩ := simulate_full_step hok hE hlast hrel
      refine ⟨dt' ++ blk, sT', h'.append hblk, hrel', ?_⟩
      rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_append, hlab, hlab']

/-- **Every trace of the registry with destructor constructions is simulated by a trace of the
textbook registry**, with the same labels once `KU` actions and silent steps are dropped. -/
theorem simulate_full (hok : Ok registry E) (hE : IsNormalizingFor E registry.theory.normTerm)
    {dt : GDetailedTrace Sig} (h : registry.withDestructorConstructions.DetailedTraces dt) :
    ∃ dt', registry.textbook.DetailedTraces dt' ∧ dt'.kuFreeLabels = dt.kuFreeLabels := by
  obtain ⟨sF, h⟩ := h
  obtain ⟨dt', sT, h', -, hlab⟩ := simulate_full_run hok hE h
  exact ⟨dt', ⟨sT, h'⟩, hlab⟩

end ToTextbook

end TextbookAttacker

end Tamalean.Metatheory
