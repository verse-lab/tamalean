module

public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Normalized.Constructible
import Tamalean.Metatheory.Search.SteplessSupplied
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.Search.Invariant.SidesRecorded
import Tamalean.Metatheory.Search.GoalReader
import Tamalean.Metatheory.Search.SolvedFormSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# The trace read off a solved leaf generates each fresh name once

Only `fr` logs the built-in `Fresh` (`GRuleRegistry.frFromFresh`, `GRuleRegistry.frOnlyFromFr`),
so the trace read off a leaf generates names at three kinds of positions
(`SolvedLaid.fresh_cases`): the steps in front, one for each name of the attacker's own
(`ownNamesOf`); the classes whose node is an `fr`; and the classes with neither a node nor an
observed action, whose dummy `fr` takes a name above every name of the leaf (`dummyBase`).  A
class without a node that observes a `KU` has the attacker's derivation of it, which logs no
`Fresh`.  Two positions take two names (`SolvedLaid.freshUnique`):

* the names in front are distinct, and none is a node's (`SolvedLaid.stepless_kuStep`: the class
  that derives it with `gen_fresh` takes a name no node's step generates);
* two classes whose nodes are `fr` steps generate two names, where the check finds no fresh name
  that steps of two classes generate (`freshGoals`) and the construction's names are faithful;
* the dummies' names are above every name of the leaf's values, and two classes have two.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Fresh names, position by position -/

section Fresh

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- `pairwiseB` holds where two entries with one name have one position. -/
theorem pairwiseB_of :
    ∀ (L : List (Sig.GTerm × Nat)), (∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a.2 = b.2) →
      pairwiseB L = true
  | [], _ => rfl
  | a :: L, h => by
      simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      refine ⟨fun b hb => ?_, pairwiseB_of L fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy)⟩
      by_cases hab : a.1 = b.1
      · exact .inr (h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hab)
      · exact .inl hab

/-- **An entry of `freshOccs`** is a `Fresh` of the labels at its position. -/
theorem mem_freshOccs {L : TraceEval.Labels Sig} {x : Sig.GTerm} {j : Nat}
    (h : (x, j) ∈ freshOccs L) : ∃ lab, L[j]? = some lab ∧ GAction.Fresh x ∈ lab := by
  unfold freshOccs at h
  obtain ⟨⟨lab, j'⟩, hj, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, hae⟩ := List.mem_filterMap.mp hx
  cases a with
  | Fresh t =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hae
      obtain ⟨rfl, rfl⟩ := hae
      exact ⟨lab, List.mk_mem_zipIdx_iff_getElem?.mp hj, ha⟩
  | _ => cases hae

/-- **A rule that logs `Fresh` is `fr`**, on a registry where only copies of `fr` log it and only
`fr` concludes `Fr`. -/
theorem rule_eq_fr (hfF : registry.frFromFresh) (hfo : registry.frOnlyFromFr)
    {R : GLawfulProtocolRule Sig} (hR : R ∈ registry.rules) {p : Sig.GTermPattern}
    (hp : GActionPattern.Fresh p ∈ R.rule.actions) : R = TextbookAttacker.fr Sig := by
  obtain ⟨-, -, hc, -⟩ := hfF R hR p (.inr hp)
  exact hfo R hR p (by rw [hc]; exact List.mem_singleton_self _)

/-- **The `Fresh` an `fr` step logs** is the normal form of its value. -/
theorem fresh_label_fr {T : GTheory Sig} {st : StepD Sig} {x : Sig.GTerm}
    (h : GAction.Fresh x ∈ (stepView T (TextbookAttacker.fr Sig) st).label) :
    x = T.normTerm (st.valuation GTermPattern.x_id) := by
  simp only [stepView, TextbookAttacker.fr, List.map_cons, List.map_nil, List.mem_singleton,
    GActionPattern.evalT, GAction.eval, T.normAction_eq, GAction.mapTerms,
    GAction.Fresh.injEq] at h
  exact h

/-- The labels of the trace at a position are its step's, where the trace's steps are of rules of
the registry. -/
theorem SolvedLaid.labels_getElem? (h : SolvedLaid registry X cert) {j : Nat}
    {R : GLawfulProtocolRule Sig} {st : StepD Sig}
    (hst : stepRuleAt? registry (laidTrace registry X cert) j = some (R, st)) :
    (labelsD registry (laidTrace registry X cert))[j]? =
      some (stepView registry.theory R st).label := by
  simp [labelsD, List.getElem?_map, getElem?_instances h.rules, hst, stepView]

/-- **Where the trace read off a laid leaf generates a name**: in front, at a name of the
attacker's own; at a class whose node is an `fr`, its value; at a class with neither a node nor
an observed action, its dummy name.  A class without a node that observes an action has a step
that logs it, a `KU` where the check's condition on observed actions holds, which no `fr`
logs. -/
theorem SolvedLaid.fresh_cases (h : SolvedLaid registry X cert)
    (hfF : registry.frFromFresh) (hfo : registry.frOnlyFromFr) {j : Nat}
    {lab : List (GAction Sig)} {x : Sig.GTerm}
    (hlab : (labelsD registry (laidTrace registry X cert))[j]? = some lab)
    (hx : GAction.Fresh x ∈ lab) :
    (∃ n, (ownNamesOf registry (layoutData registry X cert))[j]? = some n ∧ x = .fresh n) ∨
      ∃ r ∈ laidOrder X, j = laidPos registry X cert r ∧
        ((∃ e, (leafView registry X cert).steps.find? (·.1 == r) = some e ∧
            e.2.1 = TextbookAttacker.fr Sig ∧
            x = registry.theory.normTerm
              ((e.2.2.2.inst GTermPattern.x_id).eval (valuation registry X))) ∨
         ((leafView registry X cert).steps.find? (·.1 == r) = none ∧
            classAction? (readCtx X) (leafView registry X cert).cls r = none ∧
            x = .fresh (dummyBase registry X + r))) := by
  obtain ⟨hfr, -⟩ := registry.theory.atomsFixed
  -- the step at the position, of `fr`
  have hI := getElem?_instances h.rules (registry := registry) (w := laidTrace registry X cert) j
  simp only [labelsD, List.getElem?_map, hI] at hlab
  obtain ⟨⟨R, st⟩, hst, hlab'⟩ := Option.map_eq_some_iff.mp
    (Option.map_map _ _ _ ▸ hlab)
  simp only [Function.comp_apply] at hlab'
  subst hlab'
  have hRreg : R ∈ registry.rules := by
    unfold stepRuleAt? at hst
    obtain ⟨st', -, hR⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨R', hR', h'⟩ := Option.map_eq_some_iff.mp hR
    cases h'
    exact List.mem_of_getElem? hR'
  have hRfr : R = TextbookAttacker.fr Sig := by
    obtain ⟨A, hA, hAx⟩ := List.mem_map.mp hx
    cases A with
    | Fresh p => exact rule_eq_fr hfF hfo hRreg hA
    | _ =>
        simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
          GAction.mapTerms] at hAx
  subst hRfr
  have hxv : x = registry.theory.normTerm (st.valuation GTermPattern.x_id) :=
    fresh_label_fr (T := registry.theory) (by simpa [stepView] using hx)
  have hj : (laidTrace registry X cert)[j]? = some st := by
    unfold stepRuleAt? at hst
    obtain ⟨st', hst', hR⟩ := Option.bind_eq_some_iff.mp hst
    obtain ⟨R', -, h'⟩ := Option.map_eq_some_iff.mp hR
    cases h'
    exact hst'
  rcases laidTrace_getElem?_cases hj with ⟨hlt, -⟩ | ⟨r, hr, rfl, rfl⟩
  · -- in front
    left
    rw [laidTrace_eq, List.getElem?_append_left hlt] at hj
    simp only [prefixSteps, prefixOf, List.getElem?_map] at hj
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hj
    refine ⟨n, hn, ?_⟩
    rw [hxv]
    simp [StepD.valuation, hfr]
  · right
    refine ⟨r, hr, rfl, ?_⟩
    -- the rule of the class's step is `fr`
    obtain ⟨R', hR', hst''⟩ := h.stepAt (cert := cert) hr
    rw [hst] at hst''
    simp only [Option.some.injEq, Prod.mk.injEq, and_true] at hst''
    subst hst''
    cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e =>
        left
        rw [classStep_node hf] at hR' hxv
        have hR := ruleIndex_spec hR'
        simp only [decide_eq_true_eq] at hR
        refine ⟨e, rfl, hR.symm, ?_⟩
        rw [hxv]
        obtain ⟨ha, -, -, -⟩ := View.mem_nodes_of_mem_steps (List.mem_of_find?_eq_some hf)
        obtain ⟨m, -, hm⟩ := h.node_of_mem ha
        have hRm : e.2.1 = m.rule := by
          have := (View.mem_nodes_of_mem_steps (List.mem_of_find?_eq_some hf)).2.1
          rw [this, hm]
        rw [nodeStep_valuation hm (by rw [← hRm, ← hR]; simp [TextbookAttacker.fr])]
    | none =>
        right
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            refine ⟨rfl, rfl, ?_⟩
            rw [classStep_dummy hf hA] at hxv
            rw [hxv]
            simp [dummyStep, StepD.valuation, hfr]
        | some A =>
            -- the step logs the class's `KU`, which no `fr` logs
            exfalso
            obtain ⟨u, s₀, rfl, -, -⟩ := h.stepless_action hf hA
            have hcs := classStep_action hf hA
            have hlog := logsB_loggingStep (Option.isSome_iff_exists.mpr ⟨_, hcs ▸ hR'⟩)
            unfold logsB at hlog
            rw [← hcs, hR'] at hlog
            simp [stepView, TextbookAttacker.fr, GActionPattern.evalT, GAction.eval,
              registry.theory.normAction_eq, GAction.mapTerms] at hlog

/-- An `eraseDups` has each element once. -/
theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => List.nodup_nil
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, a :: l, h => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun hm => ?_, nodup_eraseDups n _ ?_⟩
      · rw [List.mem_eraseDups] at hm
        simp at hm
      · have := List.length_filter_le (fun b => !b == a) l
        simp only [List.length_cons] at h
        omega

/-- **The names of the attacker's own the construction generates in front are distinct.** -/
theorem ownNamesOf_nodup (d : LayoutData Sig) : (ownNamesOf registry d).Nodup := by
  unfold ownNamesOf
  exact (nodup_eraseDups _ _ le_rfl).perm (perm_sortLE _).symm

/-- **A pattern of the leaf takes no name above the dummies' base.** -/
theorem lt_dummyBase {p : Sig.GTermPattern} (hp : p ∈ X.flatMap constraintArgs) {n : Nat}
    (hn : registry.theory.normTerm (p.eval (valuation registry X)) = .fresh n) :
    n < dummyBase registry X := by
  have := le_foldl_max (fun p => (registry.theory.normTerm
    (p.eval (valuation registry X))).freshCeil) _ 0 hp
  simp only [hn, GTerm.freshCeil] at this
  unfold dummyBase dummyBaseOf
  omega

/-- **A name of the attacker's own is the name a class without a node derives with `gen_fresh`**:
the class observes a `KU` of it, of a pattern of the leaf, and no node's step generates it. -/
theorem SolvedLaid.ownName (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = []) {n : Nat}
    (hn : n ∈ ownNamesOf registry (layoutData registry X cert)) :
    (GTerm.fresh n) ∉ nodeNames registry X cert ∧
      ∃ p ∈ X.flatMap constraintArgs,
        registry.theory.normTerm (p.eval (valuation registry X)) = .fresh n := by
  unfold ownNamesOf at hn
  rw [mem_sortLE, List.mem_eraseDups] at hn
  obtain ⟨r, hr, hrn⟩ := List.mem_filterMap.mp hn
  obtain ⟨hr, hnone⟩ := List.mem_filter.mp hr
  simp only [Option.isNone_iff_eq_none] at hnone
  change r ∈ laidOrder X at hr
  change (leafView registry X cert).steps.find? (·.1 == r) = none at hnone
  change (let st := SolvedForm.classStep registry X cert r
    if st.rule == ruleIndex registry (decide <| · = AttackerRules.genFresh Sig) then
      match st.vals with
      | [.fresh n] => some n
      | _ => none
    else none) = some n at hrn
  dsimp only at hrn
  split at hrn
  · rename_i hgen
    -- the step is of `gen_fresh`
    obtain ⟨R, hR, -⟩ := h.stepAt (cert := cert) hr
    have hgen' : (SolvedForm.classStep registry X cert r).rule =
        ruleIndex registry (decide <| · = AttackerRules.genFresh Sig) := by simpa using hgen
    have hRg : R = AttackerRules.genFresh Sig := by
      rw [hgen'] at hR
      simpa using ruleIndex_spec hR
    cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
    | none =>
        exfalso
        rw [classStep_dummy hnone hA] at hR
        have := ruleIndex_spec hR
        simp only [decide_eq_true_eq] at this
        rw [hRg] at this
        exact absurd (congrArg (·.rule.name) this) (by simp [AttackerRules.genFresh,
          TextbookAttacker.fr])
    | some A =>
        obtain ⟨u, s₀, t, -, hs₀, -, hv, ht, hk⟩ := h.stepless_kuStep hfaith hK hL hau hm hr
          hnone hA
        rw [hk] at hR hrn
        -- the derivation is `gen_fresh` of the name
        have htn : t = .fresh n := by
          cases t with
          | metaVar e => exact e.elim
          | const c =>
              have := ruleIndex_spec hR
              simp only [decide_eq_true_eq] at this
              rw [hRg] at this
              exact absurd (congrArg (·.rule.name) this) (by simp [AttackerRules.genFresh,
                AttackerRules.pub])
          | fresh n' => simpa [SolvedForm.kuStep] using hrn
          | func f args =>
              have := ruleIndex_spec hR
              simp only [decide_eq_true_eq] at this
              rw [hRg] at this
              have ha := congrArg (·.actions) this
              simp only [AttackerRules.genFresh, AttackerRules.kuApplyRule] at ha
              simp at ha
        subst htn
        refine ⟨fun hmem => ?_, u, List.mem_flatMap.mpr ⟨_, hs₀, by
          simp [constraintArgs, formulaArgs, actionArgs]⟩, ku_evalT_term hv⟩
        rw [List.contains_iff_mem.mpr hmem] at ht
        cases ht
  · cases hrn

/-- **A name a node's `fr` generates is the value of a pattern of the leaf.** -/
theorem SolvedLaid.node_name (h : SolvedLaid registry X cert) {r : Nat}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig}
    (hf : (leafView registry X cert).steps.find? (·.1 == r) = some e)
    (hR : e.2.1 = TextbookAttacker.fr Sig) :
    e.2.2.2.inst GTermPattern.x_id ∈ X.flatMap constraintArgs := by
  obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps (List.mem_of_find?_eq_some hf)
  obtain ⟨m, hmX, hm⟩ := h.node_of_mem ha
  have hRm : m.rule = TextbookAttacker.fr Sig := by rw [← hR, hRa, hm]
  refine List.mem_flatMap.mpr ⟨_, hmX, ?_⟩
  rw [hm, inst_of_paramPatterns (by rw [hRm]; simp [TextbookAttacker.fr])]
  simp only [constraintArgs, List.mem_map]
  exact ⟨GTermPattern.x_id, by rw [hRm]; simp [TextbookAttacker.fr], rfl⟩

/-- **A name the class's step generates at a class whose node is an `fr` is one no node's step
avoids**: it is a name of `nodeNames`. -/
theorem SolvedLaid.mem_nodeNames (h : SolvedLaid registry X cert) {r : Nat}
    (hr : r ∈ laidOrder X) {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig}
    (hf : (leafView registry X cert).steps.find? (·.1 == r) = some e) {lab : List (GAction Sig)}
    (hlab : (labelsD registry (laidTrace registry X cert))[laidPos registry X cert r]? =
      some lab) {x : Sig.GTerm} (hx : GAction.Fresh x ∈ lab) :
    x ∈ nodeNames registry X cert := by
  obtain ⟨R, hR, hst⟩ := h.stepAt (cert := cert) hr
  rw [h.labels_getElem? hst] at hlab
  cases hlab
  refine List.mem_flatMap.mpr ⟨SolvedForm.classStep registry X cert r, ?_, ?_⟩
  · rw [classStep_node hf]
    exact List.mem_map.mpr ⟨e, List.mem_of_find?_eq_some hf, rfl⟩
  · rw [hR]
    exact List.mem_filterMap.mpr ⟨_, hx, rfl⟩

/-- **Two classes whose nodes are `fr` steps generate two names**, where the check finds no fresh
name that steps of two classes generate (`freshGoals`) and the construction's names are
faithful: their first steps are `fr` steps of the check's view, one instance each with the
class's step up to the normalizer (`SolvedPre.evalInst`), whose `Fr` would be of one term after
the definitions: equal as open terms (`SolvedPre.res_openEq_of_evalT`), and two metavariables or
fresh names, as the check sorts them (`SolvedPre.isFreshAtom_of_isFresh`). -/
theorem SolvedLaid.node_node (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X)
    (hfg : freshGoals (leafView registry X cert) = []) (hsides : SidesRecorded registry.theory X)
    {r r' : Nat}
    {e e' : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig}
    (hf : (leafView registry X cert).steps.find? (·.1 == r) = some e)
    (hf' : (leafView registry X cert).steps.find? (·.1 == r') = some e')
    (hR : e.2.1 = TextbookAttacker.fr Sig) (hR' : e'.2.1 = TextbookAttacker.fr Sig)
    (hv : registry.theory.normTerm ((e.2.2.2.inst GTermPattern.x_id).eval
        (valuation registry X)) =
      registry.theory.normTerm ((e'.2.2.2.inst GTermPattern.x_id).eval
        (valuation registry X))) : r = r' := by
  refine Classical.byContradiction fun hne => ?_
  have he := List.mem_of_find?_eq_some hf
  have he' := List.mem_of_find?_eq_some hf'
  have her : e.1 = r := by simpa using List.find?_some hf
  have her' : e'.1 = r' := by simpa using List.find?_some hf'
  have hxid : GTermPattern.x_id ∈ (TextbookAttacker.fr Sig).rule.params := by
    simp [TextbookAttacker.fr]
  -- the first steps of the two classes, among the check's distinct steps
  obtain ⟨x, hx, hxs⟩ := View.exists_distinctSteps_of_mem_steps he
  obtain ⟨x', hx', hxs'⟩ := View.exists_distinctSteps_of_mem_steps he'
  obtain ⟨hRx, hix⟩ := h.evalInst he hxs rfl
  obtain ⟨hRx', hix'⟩ := h.evalInst he' hxs' rfl
  simp only at hRx hRx' hix hix'
  rw [hR] at hRx hix
  rw [hR'] at hRx' hix'
  -- their `Fr` are of one term after the definitions
  have hpat : ∀ {y : TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig} {c : Nat},
      (c, y.2.1, y.1, y.2.2) ∈ (leafView registry X cert).steps →
      y.2.1 = TextbookAttacker.fr Sig →
      PatWithin (openBase registry X) (usedNames registry X)
        (y.2.2.inst GTermPattern.x_id) ∧
      (y.2.2.inst GTermPattern.x_id).constructorOnly = true ∧
      isFreshAtom ((leafView registry X cert).res (y.2.2.inst GTermPattern.x_id)) = true := by
    intro y c hy hy1
    obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps hy
    obtain ⟨m, hmX, hm⟩ := h.node_of_mem ha
    have hmr : m.rule = TextbookAttacker.fr Sig :=
      (congrArg SolvedForm.Node.rule hm).symm.trans (hRa.symm.trans hy1)
    have hxm : GTermPattern.x_id ∈ m.rule.rule.params := by rw [hmr]; exact hxid
    -- the node's pattern of the name, a pattern of the leaf
    have hpw : PatWithin (openBase registry X) (usedNames registry X) (m.σ GTermPattern.x_id) :=
      patWithin_of_constraintArgs registry hmX (List.mem_map_of_mem hxm)
    -- the leaf sorts fresh a pattern that is the name's after the definitions
    obtain ⟨q, hqX, hqres⟩ := hsides _ m hmX (.isFresh (m.σ GTermPattern.x_id)) (by
      simp only [Checker.Node.sides, List.mem_map]
      exact ⟨.isFresh GTermPattern.x, by rw [hmr]; simp [TextbookAttacker.fr], rfl⟩)
    simp only [sortOn, condPattern] at hqX hqres
    have hinst : y.2.2.inst GTermPattern.x_id = m.σ GTermPattern.x_id := by
      rw [hm, inst_of_paramPatterns hxm]
    refine ⟨?_, GTermPattern.constructorOnly_of_scope (h.inst_passes ha _), ?_⟩
    · rw [hinst]
      exact hpw
    · rw [hinst]
      have hq : (leafView registry X cert).res q =
          (leafView registry X cert).res (m.σ GTermPattern.x_id) := hqres
      rw [← hq]
      exact h.isFreshAtom_of_isFresh hqX
  obtain ⟨hw, hc, hat⟩ := hpat hxs hRx.symm
  obtain ⟨hw', hc', hat'⟩ := hpat hxs' hRx'.symm
  -- equal as open terms, two metavariables or fresh names are one
  have hres := eq_of_openEq_of_isFreshAtom registry.theory hat hat'
    (h.res_openEq_of_evalT hfaith hw hc hw' hc' (by
      rw [← hix _ hxid, ← hix' _ hxid]; exact hv))
  -- their slots are of the two classes
  have hcls : ∀ {y : TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig} {c : Nat},
      (c, y.2.1, y.1, y.2.2) ∈ (leafView registry X cert).steps →
      classRep (slotClasses (readCtx X)) y.1.val = c := by
    intro y c hy
    obtain ⟨-, -, h1, h2⟩ := View.mem_nodes_of_mem_steps hy
    simp only at h1 h2
    rw [h1, ← h2]
  have hslot : x.1 ≠ x'.1 := fun heq => hne (by rw [← her, ← her', ← hcls hxs, ← hcls hxs', heq])
  -- both are generated, so the check finds a fresh name generated twice
  unfold freshGoals at hfg
  dsimp only at hfg
  generalize hG : List.flatMap _ (leafView registry X cert).distinctSteps = G at hfg
  have hgen : ∀ {y : TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig},
      y ∈ (leafView registry X cert).distinctSteps → y.2.1 = TextbookAttacker.fr Sig →
      ((leafView registry X cert).res (y.2.2.inst GTermPattern.x_id), y.1) ∈ G := by
    intro y hy hy1
    rw [← hG]
    refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
    obtain ⟨y1, y2, y3⟩ := y
    simp only at hy1 ⊢
    subst hy1
    -- the name is a fresh name or a variable after the definitions, its own normal form, so it
    -- is read as it stands, over every carrier (`normNodeTerm_of_evalNormal`)
    have hnf : (leafView registry X cert).normFact (.Fr (y3.inst GTermPattern.x_id)) =
        (leafView registry X cert).resFact (.Fr (y3.inst GTermPattern.x_id)) := by
      obtain ⟨rr, hys⟩ := View.mem_steps_of_mem_distinctSteps hy
      have hat := (hpat hys rfl).2.2
      have hev : evalNormal registry.theory
          ((leafView registry X cert).res (y3.inst GTermPattern.x_id)) = true := by
        revert hat
        cases (leafView registry X cert).res (y3.inst GTermPattern.x_id) <;>
          simp [isFreshAtom, evalNormal]
      have hrf : (leafView registry X cert).resFact (.Fr (y3.inst GTermPattern.x_id)) =
          .Fr ((leafView registry X cert).res (y3.inst GTermPattern.x_id)) := by
        simp only [View.resFact, resolveFact, GFact.subst]
        rw [← resolveN_eq_subst]
        rfl
      unfold View.normFact
      rw [hrf]
      exact congrArg GFactPattern.Fr (normNodeTerm_of_evalNormal _ hev)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, View.conclusions, TextbookAttacker.fr,
      List.map_cons, List.map_nil, GFact.subst, GTermPattern.subst_metaVar]
    rw [hnf]
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton,
      View.resFact, resolveFact, GFact.subst, Prod.mk.injEq, and_true]
    rw [View.res, resolveN_eq_subst]
  have hg := hgen hx hRx.symm
  have hg' := hgen hx' hRx'.symm
  rw [hres] at hg
  have hne' : ((leafView registry X cert).res (x'.2.2.inst GTermPattern.x_id), x.1) ≠
      ((leafView registry X cert).res (x'.2.2.inst GTermPattern.x_id), x'.1) := by
    simp [hslot]
  rcases mem_unorderedPairs_of_ne hg hg' hne' with hp | hp <;>
  · have := List.filterMap_eq_nil_iff.mp hfg _ (List.mem_append_right _ hp)
    simp only at this
    split at this
    · cases this
    · rename_i hno
      apply hno
      simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq]
      first | exact hslot | exact fun h' => hslot h'.symm

/-- **The trace read off a solved leaf generates each fresh name once** (`freshUniqueB`), on a
registry where only `fr` logs `Fresh` and concludes `Fr`, at a leaf whose merges are done, with
faithful names and its nodes' side conditions recorded, where the check finds no fresh name that
steps of two classes generate (`freshGoals`): a name in front is no node's and below the dummies'
base (`SolvedLaid.ownName`), two classes whose nodes are `fr` steps generate two names
(`SolvedLaid.node_node`), a node's name is below the dummies' base, and two dummies have two. -/
theorem SolvedLaid.freshUnique (h : SolvedLaid registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfF : registry.frFromFresh) (hfo : registry.frOnlyFromFr)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hfg : freshGoals (leafView registry X cert) = []) (hsides : SidesRecorded registry.theory X) :
    freshUniqueB (labelsD registry (laidTrace registry X cert)) = true := by
  refine pairwiseB_of _ fun a ha b hb hab => ?_
  obtain ⟨x, j⟩ := a
  obtain ⟨y, j'⟩ := b
  simp only at hab ⊢
  subst hab
  obtain ⟨lab, hlab, hx⟩ := mem_freshOccs ha
  obtain ⟨lab', hlab', hx'⟩ := mem_freshOccs hb
  have hown := ownNamesOf_nodup (registry := registry) (layoutData registry X cert)
  -- a name of the attacker's own, against a node's and a dummy's
  have own_node : ∀ (i n r : Nat) (e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig)
      (lb : List (GAction Sig)), (ownNamesOf registry (layoutData registry X cert))[i]? = some n →
      r ∈ laidOrder X → (leafView registry X cert).steps.find? (·.1 == r) = some e →
      (labelsD registry (laidTrace registry X cert))[laidPos registry X cert r]? = some lb →
      GAction.Fresh (.fresh n) ∈ lb → False := by
    intro i n r e lb hn hr hf hlb hxn
    exact (h.ownName hK hL hfaith hau hm (List.mem_of_getElem? hn)).1
      (h.mem_nodeNames hr hf hlb hxn)
  have own_dummy : ∀ (i n r : Nat),
      (ownNamesOf registry (layoutData registry X cert))[i]? = some n →
      n = dummyBase registry X + r → False := by
    intro i n r hn hnr'
    obtain ⟨-, p, hp, hpn⟩ := h.ownName hK hL hfaith hau hm (List.mem_of_getElem? hn)
    have := lt_dummyBase hp hpn
    omega
  -- a node's name against a dummy's
  have node_dummy : ∀ (r : Nat) (e : Nat × GLawfulProtocolRule Sig × TimeMetaId × SolvedForm.Node Sig)
      (r' : Nat), (leafView registry X cert).steps.find? (·.1 == r) = some e →
      e.2.1 = TextbookAttacker.fr Sig →
      registry.theory.normTerm ((e.2.2.2.inst GTermPattern.x_id).eval
        (valuation registry X)) = .fresh (dummyBase registry X + r') → False := by
    intro r e r' hf hR hv
    have := lt_dummyBase (h.node_name hf hR) hv
    omega
  -- two positions in front with one name
  have own_own : ∀ (i i' n : Nat), (ownNamesOf registry (layoutData registry X cert))[i]? = some n →
      (ownNamesOf registry (layoutData registry X cert))[i']? = some n → i = i' := by
    intro i i' n hi hi'
    obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hlt', hi'⟩ := List.getElem?_eq_some_iff.mp hi'
    have h1 := List.Nodup.idxOf_getElem hown i hlt
    have h2 := List.Nodup.idxOf_getElem hown i' hlt'
    rw [hi] at h1
    rw [hi'] at h2
    exact h1.symm.trans h2
  rcases h.fresh_cases hfF hfo hlab hx with ⟨n, hn, rfl⟩ | ⟨r, hr, rfl, ⟨e, hf, hR, hxv⟩ |
      ⟨hf, hA, hxv⟩⟩ <;>
    rcases h.fresh_cases hfF hfo hlab' hx' with ⟨n', hn', hxn'⟩ |
      ⟨r', hr', rfl, ⟨e', hf', hR', hxv'⟩ | ⟨hf', hA', hxv'⟩⟩
  · simp only [GTerm.fresh.injEq] at hxn'
    subst hxn'
    exact own_own _ _ _ hn hn'
  · exact (own_node _ _ _ _ _ hn hr' hf' hlab' hx').elim
  · simp only [GTerm.fresh.injEq] at hxv'
    exact (own_dummy _ _ _ hn hxv').elim
  · rw [hxn'] at hx
    exact (own_node _ _ _ _ _ hn' hr hf hlab hx).elim
  · rw [h.node_node hfaith hfg hsides hf hf' hR hR' (hxv.symm.trans hxv')]
  · exact (node_dummy _ _ _ hf hR (hxv.symm.trans hxv')).elim
  · rw [hxv] at hxn'
    simp only [GTerm.fresh.injEq] at hxn'
    exact (own_dummy _ _ _ hn' hxn'.symm).elim
  · exact (node_dummy _ _ _ hf' hR' (hxv'.symm.trans hxv)).elim
  · rw [hxv] at hxv'
    simp only [GTerm.fresh.injEq, Nat.add_left_cancel_iff] at hxv'
    rw [hxv']

end Fresh

end Tamalean.Metatheory.Refutation.SolvedForm
