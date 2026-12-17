module

public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Search.RealizationSound
import Tamalean.Metatheory.Search.LaidFresh
public import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.Search.Invariant.SidesRecorded
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Search.GoalReader
import Tamalean.Metatheory.Search.GuardsMatch
import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Search.LaidReplay
import Tamalean.Metatheory.Search.SteplessSupplied

/-!
# The steps of the trace read off a leaf are of rules of the registry

The realization lemmas read the rule of every step of the trace read off a leaf
(`SolvedLaid.rules`).  At a solved leaf the replay gives it, which the check decides.  At a leaf
that fails only the check's last condition, it follows from the other conditions, the invariant
and the model's intruder (`SolvedPre.rules_of`):

* a step in front, and the dummy step of a class with neither a node nor an observed action, is
  an `fr`, a rule of the registry;
* the step of a class with a node is its node's, of a rule of the registry (`NodesOfRegistry`);
* the step of a class without a node is the first step that logs the `KU` the class observes
  (`loggingStep`, `SolvedPre.stepless_action`).  The attacker's derivation of the term logs it
  (`kuStep`: `pub`, `gen_fresh`, or the construction rule of a constructor, `logsB_kuStep`), where
  no node's step generates the term; and none does (`SolvedPre.not_taken`): a node whose step
  generates a name is an `fr`, whose side condition sorts the name fresh, so the check reads the
  class's `KU` by the steps that conclude it, and none does (`SolvedPre.not_concluded`).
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
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
  {cert : Certificate Sig}

/-! ## Rules and steps -/

/-- The index `ruleIndex` finds is a rule's, where the registry has a rule `p` accepts. -/
theorem ruleIndex_isSome {p : GLawfulProtocolRule Sig → Bool} {R : GLawfulProtocolRule Sig}
    (hR : R ∈ registry.rules) (hp : p R = true) :
    (registry.rules[ruleIndex registry p]?).isSome = true := by
  unfold ruleIndex
  cases hf : registry.rules.findIdx? p with
  | none =>
      exfalso
      have := List.findIdx?_eq_none_iff.mp hf R hR
      rw [hp] at this
      exact absurd this (by simp)
  | some i =>
      obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      simp [List.getElem?_eq_getElem hlt]

/-- A step that logs an action is of a rule of the registry. -/
theorem isSome_of_logsB {st : StepD Sig} {a : GAction Sig} (h : logsB registry st a = true) :
    (registry.rules[st.rule]?).isSome = true := by
  unfold logsB at h
  cases hr : registry.rules[st.rule]? with
  | none => rw [hr] at h; cases h
  | some _ => rfl

/-- The first element `find?` takes, with a default, meets the test where some element does. -/
theorem getD_find?_of_mem {α : Type} {L : List α} {p : α → Bool} {d x : α} (hx : x ∈ L)
    (hp : p x = true) : p ((L.find? p).getD d) = true := by
  cases hf : L.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.mp hf x hx)
  | some y => simpa using List.find?_some hf

/-- **The step `loggingStep` finds logs the `KU`** where the attacker's derivation of the term does
and no copy's step generates it. -/
theorem logsB_loggingStep_kuStep {copies : List (StepD Sig)} {taken : List Sig.GTerm}
    {t : Sig.GTerm} (ht : taken.contains t = false)
    (hlog : logsB registry (SolvedForm.kuStep registry t) (.KU t) = true) :
    logsB registry (loggingStep registry copies taken (.KU t)) (.KU t) = true := by
  unfold loggingStep
  refine getD_find?_of_mem (p := (logsB registry · (.KU t))) (x := SolvedForm.kuStep registry t) ?_ hlog
  have ht' : t ∉ taken := by simpa using ht
  simp [ht']

/-- **The attacker's derivation of a term logs its `KU`**: `pub` of a public name, `gen_fresh` of a
fresh name, the construction rule of a constructor of an application at its arity that is its own
normal form, on a registry with these rules.  The construction rule logs the normal form of the
application of the constructor to the arguments, which is the application. -/
theorem logsB_kuStep (hatt : AttackerRulesIn registry) (hnames : registry.nameRulesB = true)
    {t : Sig.GTerm}
    (ht : (∃ c, t = .const c) ∨ (∃ n, t = .fresh n) ∨
      ∃ f args, t = .func f args ∧ Sig.isDestructor f = false ∧
        args.length = Sig.funArity f ∧ registry.theory.normTerm (.func f args) = .func f args) :
    logsB registry (SolvedForm.kuStep registry t) (.KU t) = true := by
  obtain ⟨hpub, hgen⟩ : AttackerRules.pub Sig ∈ registry.rules ∧
      AttackerRules.genFresh Sig ∈ registry.rules := by
    simpa [GRuleRegistry.nameRulesB] using hnames
  obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
  rcases ht with ⟨c, rfl⟩ | ⟨n, rfl⟩ | ⟨f, args, rfl, hf, hlen, hnorm⟩
  · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
      (show (registry.rules[(SolvedForm.kuStep registry (.const c)).rule]?).isSome = true from
        ruleIndex_isSome hpub (by simp))
    have hRp : R = AttackerRules.pub Sig := by simpa using ruleIndex_spec hR
    subst hRp
    unfold logsB
    rw [hR]
    have hact : (AttackerRules.pub Sig).rule.actions = [.KU GTermPattern.x] := rfl
    simp [stepView, hact, SolvedForm.kuStep, GActionPattern.evalT, GAction.eval,
      registry.theory.normAction_eq, GAction.mapTerms, StepD.valuation, hco]
  · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
      (show (registry.rules[(SolvedForm.kuStep registry (.fresh n)).rule]?).isSome = true from
        ruleIndex_isSome hgen (by simp))
    have hRg : R = AttackerRules.genFresh Sig := by simpa using ruleIndex_spec hR
    subst hRg
    unfold logsB
    rw [hR]
    have hact : (AttackerRules.genFresh Sig).rule.actions = [.KU GTermPattern.x] := rfl
    simp [stepView, hact, SolvedForm.kuStep, GActionPattern.evalT, GAction.eval,
      registry.theory.normAction_eq, GAction.mapTerms, StepD.valuation, hfr]
  · obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp
      (show (registry.rules[(SolvedForm.kuStep registry (.func f args)).rule]?).isSome = true from
        ruleIndex_isSome (hatt.kuApply f hf) (by simp [AttackerRules.kuApplyLawful]))
    have hRf : R.rule = AttackerRules.kuApplyRule Sig f := by simpa using ruleIndex_spec hR
    unfold logsB
    rw [hR]
    -- the rule's arguments, read off the step's values, are the application's
    have hargs : (List.range (Sig.funArity f)).map (fun x => args[x]?.getD (GTerm.const "")) =
        args := by
      apply List.ext_getElem (by simp [hlen])
      intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getElem?_eq_getElem h₂, Option.getD_some]
    simp [stepView, hRf, AttackerRules.kuApplyRule, GActionPattern.evalT, GAction.eval,
      registry.theory.normAction_eq, GAction.mapTerms, SolvedForm.kuStep, StepD.valuation,
      Function.comp_def]
    rw [hargs, hnorm]

/-- A pattern that resolves to a metavariable is one. -/
theorem eq_metaVar_of_resolveN {defs : List (TermMetaId × Sig.GTermPattern)} :
    ∀ {n : Nat} {p : Sig.GTermPattern} {m : TermMetaId}, resolveN defs n p = .metaVar m →
      ∃ k, p = .metaVar k
  | 0, _, m, h => ⟨m, h⟩
  | n + 1, p, m, h => by
      simp only [resolveN] at h
      split at h
      · exact ⟨m, h⟩
      · obtain ⟨k, hk⟩ := eq_metaVar_of_resolveN h
        cases p with
        | metaVar k' => exact ⟨k', rfl⟩
        | _ => simp [GTerm.subst] at hk

/-! ## The class without a node -/

/-- **No node's step generates the term of the `KU` a class without a node observes**, where the
check finds the class's `KU` explained, the merges are done and the construction's names are
faithful.  A node's step that generates a name is an `fr` (`rule_eq_fr`: only `fr` logs `Fresh`),
whose side condition sorts its parameter fresh (`SidesRecorded`: the leaf sorts fresh a pattern
that is the parameter's after the definitions), and the check finds its value a
fresh name (the condition on instances, `SolvedPre.nodeStep_sides`).  The class's `KU` is of the
same term after the definitions: the two are equal as open terms (`SolvedPre.res_openEq_of_evalT`),
and both are metavariables or fresh names (`eq_of_openEq_of_isFreshAtom`), the parameter by its
sort and the `KU` as the check reads it.  So it is a metavariable the leaf sorts fresh or a fresh
name, which the check reads as settled only by a step that concludes it, and none does
(`SolvedPre.not_concluded`). -/
theorem SolvedPre.not_taken (h : SolvedPre registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (hnodes : NodesOfRegistry registry X)
    (hsides : SidesRecorded registry.theory X)
    (hfF : registry.frFromFresh) (hfo : registry.frOnlyFromFr)
    (hinst : instanceFailure (leafView registry X cert) = none) {D : CriteriaData Sig}
    (hsplit : SplitArgwise registry D)
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none) {r : Nat}
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none)
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hr : classRep (slotClasses (readCtx X)) s₀.val = r) {t : Sig.GTerm}
    (hv : (GActionPattern.KU u).evalT registry.theory (valuation registry X) = .KU t) :
    (nodeNames registry X cert).contains t = false := by
  refine Bool.eq_false_iff.mpr fun htk => ?_
  obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
  -- a node's step generates the term
  have htk' : t ∈ nodeNamesOf registry (nodeSteps registry X cert) :=
    List.contains_iff_mem.mp htk
  unfold nodeNamesOf at htk'
  obtain ⟨st, hst, hst'⟩ := List.mem_flatMap.mp htk'
  unfold nodeSteps nodeStepsOf at hst
  obtain ⟨⟨e₁, eR, es, en⟩, he, rfl⟩ := List.mem_map.mp hst
  dsimp only at hst'
  split at hst'
  swap
  · cases hst'
  rename_i R hR
  obtain ⟨A, hA, hAt⟩ := List.mem_filterMap.mp hst'
  cases A with
  | Fresh t' =>
      simp only [Option.some.injEq] at hAt
      subst hAt
      -- the step is of the node's rule, an `fr`
      have hRmem : R ∈ registry.rules := List.mem_of_getElem? hR
      have hRe : R = eR := by simpa [SolvedForm.nodeStep] using ruleIndex_spec hR
      have hA' := hA
      simp only [stepView, List.mem_map] at hA'
      obtain ⟨B, hB, hBe⟩ := hA'
      have hRfr : R = TextbookAttacker.fr Sig := by
        cases B with
        | Fresh q => exact rule_eq_fr hfF hfo hRmem hB
        | _ =>
            simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
              GAction.mapTerms] at hBe
      subst hRfr
      subst hRe
      have ht0 := fresh_label_fr hA
      -- the name is fresh: the check finds the instance's side condition met
      have hsd := h.nodeStep_sides hinst he
      simp only at hsd
      have hsc : (TextbookAttacker.fr Sig).rule.sideConditions = [.isFresh GTermPattern.x] := rfl
      rw [hsc] at hsd
      simp only [List.all_cons, List.all_nil, Bool.and_true, condB,
        GTermPattern.eval_metaVar] at hsd
      rw [← ht0] at hsd
      obtain ⟨n, rfl⟩ : ∃ n, t' = .fresh n := by
        cases t' with
        | fresh n => exact ⟨n, rfl⟩
        | _ => simp at hsd
      -- the node, of `fr`, its parameter's pattern sorted fresh
      obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps he
      simp only at ha hRa
      obtain ⟨m, hmX, hm'⟩ := h.node_of_mem ha
      have hmr : m.rule = TextbookAttacker.fr Sig := by
        have h1 : en.rule = m.rule := by rw [hm']
        rw [← h1, ← hRa]
      have hx : GTermPattern.x_id ∈ m.rule.rule.params := by rw [hmr]; simp [TextbookAttacker.fr]
      rw [SolvedLaid.nodeStep_valuation hm' hx, hm', inst_of_paramPatterns hx] at ht0
      -- the leaf sorts fresh a pattern that is the parameter's after the definitions
      obtain ⟨q, hqX, hqres⟩ := hsides _ _ hmX (.isFresh (m.σ GTermPattern.x_id)) (by
          simp [Checker.Node.sides, hmr, TextbookAttacker.fr, GTermCondition.subst,
            GTerm.subst])
      simp only [sortOn, condPattern] at hqX hqres
      -- the class's `KU` is of the parameter's pattern, after the definitions
      have hpw := patWithin_of_constraintArgs registry hmX
        (p := m.σ GTermPattern.x_id) (List.mem_map_of_mem hx)
      have hpc : (m.σ GTermPattern.x_id).constructorOnly = true :=
        GTermPattern.constructorOnly_of_scope (Node.σ_passes (h.shape _ hmX) _)
      obtain ⟨huw, huc⟩ := h.ku_arg hs₀
      have hopen := h.res_openEq_of_evalT hfaith hpw hpc huw huc (by rw [← ht0, ku_evalT_term hv])
      -- the parameter's sort is met: its pattern resolves to a metavariable or a fresh name
      have hatp : isFreshAtom ((leafView registry X cert).res (m.σ GTermPattern.x_id)) = true := by
        have hq : (leafView registry X cert).res q =
            (leafView registry X cert).res (m.σ GTermPattern.x_id) := hqres
        rw [← hq]
        exact h.isFreshAtom_of_isFresh hqX
      -- the check reads the class's `KU` as settled
      have hsa : (leafView registry X cert).stepAt s₀ = none := by
        unfold View.stepAt
        rw [Option.map_eq_none_iff]
        have : (leafView registry X cert).rep s₀ = r := hr
        rw [this]
        exact hnone
      have hnc := h.not_concluded hfaith hK hL hau hm hkl
        hnodes hnone hs₀ hr
      rw [explainedFailure_eq, Option.map_eq_none_iff] at hexpl
      have h1 := orElse_eq_none_left hexpl
      have h2 := List.findSome?_eq_none_iff.mp h1 _ hs₀
      simp only [hsa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
      have hset : kuStanding registry
          (fun f n => D.transparent.contains (f, n) || D.unions.contains f)
          (leafView registry X cert) (readCtx X) (cert.withNodes X) ensureFuel
          ((leafView registry X cert).res u) = .settled := by
        revert h2
        cases kuStanding registry (fun f n => D.transparent.contains (f, n) || D.unions.contains f)
          (leafView registry X cert) (readCtx X) (cert.withNodes X) ensureFuel
          ((leafView registry X cert).res u) <;> simp
      -- its value, under the construction's names
      have hres' := h.shape.expand.resolveN_constructorOnly registry.theory
        ((ctxDefs registry.theory (readCtx X)).length + 1) huc
      change ((leafView registry X cert).res u).constructorOnly = true at hres'
      have hv' := ku_evalT_term hv
      rw [eval_valuation_leaf] at hv'
      change registry.theory.normTerm (((leafView registry X cert).res u).eval _) = _ at hv'
      -- the class's `KU` resolves to a metavariable or a fresh name: the check reads an
      -- application as settled only at a head the criteria split, whose value is an application
      have hatu : isFreshAtom ((leafView registry X cert).res u) = true := by
        have hset' := hset
        have hnc' := hnc
        have hv'' := hv'
        have hres'' := hres'
        generalize (leafView registry X cert).res u = q at hset' hnc' hv'' hres'' ⊢
        cases q with
        | metaVar _ => simp [isFreshAtom]
        | fresh _ => simp [isFreshAtom]
        | const c => simp [hco] at hv''
        | func f us =>
            exfalso
            rw [show ensureFuel = 63 + 1 from rfl, kuStanding] at hset'
            simp only [recordedStanding, hnc', Bool.false_eq_true, ↓reduceIte] at hset'
            split at hset'
            · rename_i hsp
              rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hres''
              have hf : Sig.isDestructor f = false := by simpa using hres''.1
              -- a head the criteria split, at which the carrier is argument-wise
              simp only [Bool.and_eq_true] at hsp
              rw [GTermPattern.eval_func,
                registry.theory.argwise_sound f (hsplit f _ hsp.1.1 hf)] at hv''
              cases hv''
            · cases hset'
      have hres := eq_of_openEq_of_isFreshAtom registry.theory hatp hatu hopen
      rw [show ensureFuel = 63 + 1 from rfl, kuStanding] at hset
      simp only [recordedStanding, hnc, Bool.false_eq_true, ↓reduceIte] at hset
      rw [← hres] at hset hv'
      -- the pattern is a metavariable the leaf sorts fresh
      obtain ⟨k, hk⟩ : ∃ k, (leafView registry X cert).res (m.σ GTermPattern.x_id) =
          .metaVar k ∨ ∃ j, (leafView registry X cert).res (m.σ GTermPattern.x_id) =
            .fresh j := by
        cases hq : (leafView registry X cert).res (m.σ GTermPattern.x_id) with
        | metaVar k => exact ⟨k, .inl rfl⟩
        | fresh j => exact ⟨⟨0⟩, .inr ⟨j, rfl⟩⟩
        | const c => simp [hq, isFreshAtom] at hatp
        | func f args => simp [hq, isFreshAtom] at hatp
      rcases hk with hk | ⟨j, hj⟩
      · rw [hk] at hset hv'
        -- not public: a public variable's name is a public name
        have hpub : (leafView registry X cert).pub.contains k.val = false := by
          refine Bool.eq_false_iff.mpr fun hp => ?_
          simp only [GTermPattern.eval_metaVar, openNames] at hv'
          split at hv'
          · simp [hco] at hv'
          · rename_i hn
            simp only [List.idxOf?_eq_none_iff] at hn
            exact hn (by simpa [View.of, ctxDefs_readCtx, publicVars_readCtx] using hp)
        -- sorted fresh: the pattern is a metavariable sorted fresh, which resolves to it
        have hfk : (leafView registry X cert).fresh.contains k = true := by
          have hkres : resolveN (ctxDefs registry.theory (readCtx X))
              ((ctxDefs registry.theory (readCtx X)).length + 1) q = .metaVar k := hqres.trans hk
          obtain ⟨k₀, hk₀⟩ := eq_metaVar_of_resolveN hkres
          rw [hk₀] at hkres hqX
          have hm₀ : k₀ ∈ freshMetas (readCtx X) :=
            List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hqX rfl, rfl⟩
          simp only [View.of, freshMetasR, closeUnderDefs, List.contains_iff_mem,
            List.mem_append, List.mem_filterMap]
          exact .inr ⟨k₀, hm₀, by rw [hkres]⟩
        simp only [hpub, hfk, Bool.false_eq_true, ↓reduceIte, Bool.true_or] at hset
        cases hset
      · rw [hj] at hset
        simp at hset
  | _ => simp at hAt

/-! ## The rules of the steps -/

/-- **Every step of the trace read off a leaf is of a rule of the registry**, at a leaf that passes
the check's conditions before its last, on a model with Tamarin's intruder: see the module's
introduction. -/
theorem SolvedPre.rules_of (h : SolvedPre registry X cert) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hatt : AttackerRulesIn registry)
    (hnames : registry.nameRulesB = true)
    (hfaith : OpenNamesFaithful registry X) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (hnodes : NodesOfRegistry registry X)
    (hsides : SidesRecorded registry.theory X)
    (hfF : registry.frFromFresh) (hfo : registry.frOnlyFromFr)
    (hinst : instanceFailure (leafView registry X cert) = none) {D : CriteriaData Sig}
    (hsplit : SplitArgwise registry D)
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none) :
    ∀ st ∈ laidTrace registry X cert, (registry.rules[st.rule]?).isSome = true := by
  intro st hst
  rw [laidTrace_eq] at hst
  rcases List.mem_append.mp hst with hp | hc
  · obtain ⟨n, -, rfl⟩ := mem_prefixSteps hp
    exact ruleIndex_isSome hatt.fr (by simp)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | some e =>
        rw [classStep_node hf]
        obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps (List.mem_of_find?_eq_some hf)
        obtain ⟨m, hmX, hm'⟩ := h.node_of_mem ha
        have hR : e.2.1 = m.rule := by rw [hRa, hm']
        exact ruleIndex_isSome (R := e.2.1) (by rw [hR]; exact hnodes _ _ hmX) (by simp)
    | none =>
        cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
        | none =>
            rw [classStep_dummy hf hA]
            exact ruleIndex_isSome hatt.fr (by simp)
        | some A =>
            rw [classStep_action hf hA]
            obtain ⟨u, s₀, rfl, hs₀, hrep⟩ := h.stepless_action hf hA
            have hv : (GActionPattern.KU u).evalT registry.theory
                (valuation registry X) =
                .KU (registry.theory.normTerm (u.eval (valuation registry X))) := by
              simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
                GAction.mapTerms]
            rw [hv]
            refine isSome_of_logsB (logsB_loggingStep_kuStep
              (h.not_taken hK hL hfaith hau hm hkl hnodes hsides hfF hfo hinst hsplit hexpl hf hs₀
                hrep hv)
              (logsB_kuStep hatt hnames ?_))
            -- the term: a name, or an application of a constructor at its arity
            generalize ht : registry.theory.normTerm (u.eval (valuation registry X)) =
              t at hv
            cases t with
            | metaVar e => exact e.elim
            | const c => exact .inl ⟨c, rfl⟩
            | fresh n => exact .inr (.inl ⟨n, rfl⟩)
            | func g args =>
                obtain ⟨us, hres, -, rfl⟩ := h.stepless_func hfaith hK hL hau hm hkl
                  hnodes hexpl hsplit hf
                  hs₀ hrep hv
                have hp : (GActionPattern.KU u).passes ShapeTest.scope = true := h.shape _ hs₀
                have huw : u.wellFormed = true :=
                  GTermPattern.wellFormed_of_scope (by simpa using hp)
                have huc : u.constructorOnly = true :=
                  GTermPattern.constructorOnly_of_scope (by simpa using hp)
                have hwf := h.shape.expand.resolveN_wellFormed registry.theory
                  ((ctxDefs registry.theory (readCtx X)).length + 1) huw
                have hco := h.shape.expand.resolveN_constructorOnly registry.theory
                  ((ctxDefs registry.theory (readCtx X)).length + 1) huc
                change ((leafView registry X cert).res u).wellFormed = true at hwf
                change ((leafView registry X cert).res u).constructorOnly = true at hco
                rw [hres] at hwf hco
                simp only [GTerm.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
                rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
                have hg : Sig.isDestructor g = false := by simpa using hco.1
                refine .inr (.inr ⟨g, _, rfl, hg, by simp [hwf.1], ?_⟩)
                -- the term is a normal form
                rw [← ht]
                exact registry.theory.normTerm_idempotent _

end Tamalean.Metatheory.Refutation.SolvedForm
