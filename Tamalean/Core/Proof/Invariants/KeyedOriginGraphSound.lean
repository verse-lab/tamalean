import Tamalean.Core.Proof.Invariants.KeyedOriginSound
import Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import Tamalean.Core.Proof.Sources.GraphSourceSplitSound

/-!
# The keyed origin as a graph source: the proof

The certificate of `KeyedOrigin.graphSource` over every trace (`graphSource_extendsOn`), by
covering on the goal's names (`graphSource_goalCoversOn`), from the same invariant as the
fact-state source's (`origin`, by its steps: `source_steps`).

Where the step at the goal's slot logs `KU(sym(m, k))`:

* that step is a rule's with an action `KU p` (`kuStep_origin`).  Where it is the construction of
  `sym`, its node at the goal is the case (`constructedCase`), its agreement the construction's
  arguments.  Otherwise `keyedStep` keeps it (`keyedStep_of_logs`): a name, a public name and an
  application of another symbol at which the carrier is argument-wise are no keyed term;
* the step concludes `KU(sym(m, k))` (`RegistryEvidence.kuConcluded`), so the keyed term is
  attacker knowledge after it, and the invariant finds, before the step, the receipt of an
  honest output of the keyed term, a step of `irecv` (the step itself logs a `KU`, which `irecv`
  does not), or its construction, a step of `sym`'s construction rule (which the step itself is
  not);
* the case of that step and that witness holds (`goalStepCase_holds`, `witnessCase_holds`).  The
  case in front where the witness's receipt supplies the `coerce`'s `KD` premise by an edge
  (`directCase`) is not needed: the witness's case covers it.

**For the traces normal construction keeps** the source without the builtin's symbols at the goal
(`collapse := false`) is certified (`graphSource_optimized_extendsOn`), from the certificate above
(`GraphSource.ExtendsOn.of_union`): every case they add has a construction at the goal
(`keyedCollapseStep`), which the model's check makes one at a symbol of the theory
(`stepsAreTheoryConstructions`), and which would conclude the keyed term, off the theory's layer
(`onLayer_of_constructionAtGoal`).

The code is in `KeyedOrigin.lean`.
-/

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.InvariantCover
open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature} {V : View Sig}

section Graph

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {P : PosTable Sig SF}

/-- **A step at the goal other than the construction of `sym` is one `keyedStep` keeps**: a step
whose action `KU p` logs the keyed term. -/
theorem keyedStep_of_logs (hk : Checked V registry thys axioms ps P) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length)
    (hT : (dt[i]'hi).theory = registry.theory) (hside : (dt[i]'hi).sideConditionsHold)
    (hne : (dt[i]'hi).lawfulRule ≠ AttackerRules.kuApplyLawful Sig V.sym)
    {p : Sig.GTermPattern} {m k : Sig.GTerm}
    (hv : registry.theory.normTerm (p.eval (dt[i]'hi).valuation) = .func V.sym [m, k]) :
    keyedStep V true (dt[i]'hi).lawfulRule p = true := by
  have hcar := hk.carrier
  cases p with
  | metaVar x =>
      rw [GTermPattern.eval_metaVar] at hv
      -- a public name is no keyed term
      have hc : GTermCondition.isConst (.metaVar x) ∉ (dt[i]'hi).lawfulRule.rule.sideConditions :=
        fun hc => by
          have h := hside _ hc
          rw [hT] at h
          simp [GTermCondition.evalT, GTermPattern.eval_metaVar, hv, GTerm.IsConst] at h
      -- a name the step took is no keyed term
      have hFr : GFactPattern.Fr (.metaVar x) ∉ (dt[i]'hi).lawfulRule.rule.premises := fun hFr => by
        obtain ⟨_, hsteps⟩ := htr
        obtain ⟨s0, _, hpre0, htrans⟩ := hsteps.decompose hi
        have hprem : GFact.Fr (registry.theory.normTerm ((dt[i]'hi).valuation x)) ∈
            (dt[i]'hi).premise := by
          have := GStep.mem_premise.mpr ⟨_, hFr, rfl⟩
          rw [hT, evalT_Fr] at this
          simpa using this
        have hfresh : (registry.theory.normTerm ((dt[i]'hi).valuation x)).IsFresh :=
          reachable_Fr_isFresh registry hk.std.1 hpre0 (htrans.premise_avail _ hprem)
        rw [hv] at hfresh
        simp [GTerm.IsFresh] at hfresh
      simp [keyedStep, hc, hFr]
  | func f qs =>
      -- an application of another argument-wise symbol keeps its head
      have h1 : (decide (f = V.sym) || !V.argw f) = true := by
        by_cases hf : f = V.sym
        · simp [hf]
        · cases hw : V.argw f
          · simp
          · exfalso
            rw [GTermPattern.eval_func, hcar.argw f hw] at hv
            simp only [GTerm.func.injEq] at hv
            exact hf hv.1
      -- an application of a builtin's symbol to no argument has no keyed term in it
      have h2 : (qs.isEmpty && V.thy f) = false := by
        cases qs with
        | cons _ _ => rfl
        | nil =>
            cases ht : V.thy f
            · rfl
            · exfalso
              rw [GTermPattern.eval_func, List.map_nil] at hv
              obtain ⟨a, ha, -⟩ := hcar.alien f ht [] _ (by rw [hv]; exact .refl _)
              simp at ha
      simp only [keyedStep, Bool.true_and]
      rw [h1, h2]
      simp [hne]
  | fresh n =>
      exfalso
      rw [GTermPattern.eval_fresh, hcar.fresh] at hv
      cases hv
  | const c =>
      exfalso
      rw [GTermPattern.eval_const, hcar.const] at hv
      cases hv

/-- The step at the goal is among the steps `keyedGraphCases` takes. -/
theorem mem_goalSteps_keyed {R : GLawfulProtocolRule Sig} {p : Sig.GTermPattern}
    (hR : R ∈ registry.rules) (hp : GActionPattern.KU p ∈ R.rule.actions)
    (hkeep : keyedStep V true R p = true) : (R, p) ∈ goalSteps registry (keyedStep V true) := by
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap]
  exact ⟨R, hR, .KU p, hp, by simp [hkeep]⟩

/-- **The arguments of a construction of `sym` at `m` and `k`**: its arity is two, and its
parameters `⟨0⟩` and `⟨1⟩` have the normal forms `m` and `k`.  So a valuation whose `?0` and `?1`
have those normal forms agrees with its node at the identity instance. -/
theorem kuSym_agree {T : GTheory Sig} {ρ : Sig.TermValuation} {m k : Sig.GTerm}
    (hargs : (List.range (Sig.funArity V.sym)).map (fun i => T.normTerm (ρ ⟨i⟩)) = [m, k])
    {tv : Sig.TermValuation} (h0 : T.normTerm (tv ⟨0⟩) = m) (h1 : T.normTerm (tv ⟨1⟩) = k) :
    ∀ x ∈ (AttackerRules.kuApplyLawful Sig V.sym).rule.params,
      T.normTerm (ρ x) = T.normTerm ((GTermPattern.metaVar x : Sig.GTermPattern).eval tv) := by
  have hlen : Sig.funArity V.sym = 2 := by simpa using congrArg List.length hargs
  intro x hx
  simp only [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.mem_map,
    List.mem_range, hlen] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [hlen] at hargs
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq] at hargs
  simp only [GTermPattern.eval_metaVar]
  match i, hi with
  | 0, _ => rw [hargs.1, h0]
  | 1, _ => rw [hargs.2.1, h1]
  | _ + 2, h => exact absurd h (by omega)

/-- The arity of `sym` at a construction of it at `m` and `k` is two. -/
theorem kuSym_arity {T : GTheory Sig} {ρ : Sig.TermValuation} {m k : Sig.GTerm}
    (hargs : (List.range (Sig.funArity V.sym)).map (fun i => T.normTerm (ρ ⟨i⟩)) = [m, k]) :
    (AttackerRules.kuApplyLawful Sig V.sym).rule.premises.length = 2 := by
  have hlen : Sig.funArity V.sym = 2 := by simpa using congrArg List.length hargs
  simp [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, hlen]

/-- A case `directCase` gives is the step at the goal, the witness's receipt, and the edges. -/
theorem eq_of_mem_directCase [RegistryEvidence registry]
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} {c : Ctx Sig}
    (hc : c ∈ directCase registry V st) :
    c = goalStepCase registry (keyedTerm V) st.2 st.1 2 6 ++
      (irecvWitness registry V ++ directEdges st.1) := by
  unfold directCase at hc
  generalize hd : directEdges st.1 = cs at hc
  cases cs with
  | nil => cases hc
  | cons _ _ =>
      simp only [List.mem_singleton] at hc
      rw [hc, List.append_assoc]

/-- **The keyed origin as a graph source covers its goal on the goal's names**, over every
trace.  See the module's introduction for the argument. -/
theorem graphSource_goalCoversOn [E : RegistryEvidence registry]
    (hk : Checked V registry thys axioms ps P) (NR : GDetailedTrace Sig → Prop) :
    (graphSource registry V).GoalCoversOn registry NR := by
  intro dt hv _ π hπ ctx u cs hcs tv iv henv hgoal
  have htr := hv.1
  have hfu := hv.2
  simp only [graphSource] at hcs
  split at hcs
  swap
  · cases hcs
  rename_i hkc
  simp only [Option.some.injEq] at hcs
  subst hcs
  have hcar := hk.carrier
  -- the goal: the keyed term at the use's values, logged at the use's slot
  set tvU : Sig.TermValuation := fun m => (u.termOf m).eval tv with htvU
  set mU := registry.theory.normTerm (tvU ⟨0⟩) with hmU
  set kU := registry.theory.normTerm (tvU ⟨1⟩) with hkU
  have hkey : ∀ tv' : Sig.TermValuation, tv' ⟨0⟩ = tvU ⟨0⟩ → tv' ⟨1⟩ = tvU ⟨1⟩ →
      registry.theory.normTerm ((keyedTerm V).eval tv') = .func V.sym [mU, kU] := by
    intro tv' h0 h1
    rw [eval_keyed hk]
    simp [h0, h1, hmU, hkU]
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  rw [hkey tvU rfl rfl] at hobs
  obtain ⟨hi₀, hrule₀, hside₀, hT₀, p₀, hp₀, hv₀⟩ := kuStep_origin htr hobs
  set i₀ := iv (u.slotOf ⟨0⟩) with hi₀def
  set ρ₀ := (dt[i₀]'hi₀).valuation with hρ₀
  -- the slot of the goal, and the goal's names, at the use
  have hgoalT : ∀ x : TermMetaId, x.val < ctxTermCeil (kuGoal (keyedTerm V)) → x.val < 2 :=
    fun x hx => lt_of_lt_ctxTermCeil_kuGoal (fun m hm => by
      simp [keyedTerm, mv] at hm
      rcases hm with rfl | rfl <;> decide) hx
  have hgoalS : ∀ x : TimeMetaId, x.val < ctxSlotCeil (kuGoal (keyedTerm V)) → x = ⟨0⟩ :=
    fun _ hx => eq_of_lt_ctxSlotCeil_kuGoal hx
  by_cases hsym : (dt[i₀]'hi₀).lawfulRule = AttackerRules.kuApplyLawful Sig V.sym
  · -- the keyed term built at the goal: its node at `#0`, its premises exploited from `#1`
    have hargs : (List.range (Sig.funArity V.sym)).map
        (fun i => registry.theory.normTerm (ρ₀ ⟨i⟩)) = [mU, kU] := by
      rw [hsym] at hp₀
      simp only [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule,
        List.mem_singleton, GActionPattern.KU.injEq] at hp₀
      subst hp₀
      rw [GTermPattern.eval_func, hcar.argw _ hcar.sym_argw] at hv₀
      injection hv₀ with _ hv₀
      simpa [List.map_map, Function.comp_def] using hv₀
    have hag : ∀ x ∈ (Node.ofSubst (AttackerRules.kuApplyLawful Sig V.sym)
        fun x => .metaVar x).rule.rule.params,
        registry.theory.normTerm (ρ₀ x) =
          registry.theory.normTerm (((Node.ofSubst (AttackerRules.kuApplyLawful Sig V.sym)
            fun x => .metaVar x).σ x).eval tvU) := by
      intro x hx
      rw [Node.ofSubst_σ (lr := AttackerRules.kuApplyLawful Sig V.sym) hx]
      exact kuSym_agree hargs rfl rfl x hx
    have hbody := nodeBody_holds_of_builtBefore (π := π)
      (iv := fun x => iv (u.slotOf x)) (s := ⟨0⟩) hi₀ rfl hT₀ hside₀ hsym hag
    obtain ⟨iv', hbelow, hex⟩ := withExploit_extends (base := 1) registry htr hπ hbody
      (fun c hc x hx => by rw [nodeBody_slot hc hx]; decide)
    refine ⟨constructedCase registry V, by simp [keyedGraphCases], tvU, iv',
      fun _ _ => rfl, fun x hx => ?_, hex⟩
    rw [hgoalS x hx]
    exact hbelow ⟨0⟩ (by decide)
  -- another step at the goal: one `keyedStep` keeps, and a witness before it
  have hkeep := keyedStep_of_logs hk htr hi₀ hT₀ hside₀ hsym hv₀
  have hstep := mem_goalSteps_keyed hrule₀ hp₀ hkeep
  -- the step concludes the keyed term's `KU`: it is attacker knowledge after the step
  have hconcl : GFact.KU (.func V.sym [mU, kU]) ∈ (dt[i₀]'hi₀).conclusion := by
    have hc := E.kuConcluded_sound (by simpa using hkc) _ hrule₀ p₀ hp₀
    refine GStep.mem_conclusion.mpr ⟨.KU p₀, hc, ?_⟩
    rw [hT₀, evalT_KU, hv₀]
  obtain ⟨sA, hpreA, hmemA⟩ := avail_after htr hi₀ hconcl
  -- the valuation: the use's terms for `?0` and `?1`, the step's values from `?2`
  let tv' : Sig.TermValuation := fun x => if x.val < 2 then tvU x else ρ₀ ⟨x.val - 2⟩
  have htv' : ∀ x : TermMetaId, x.val < 2 → tv' x = tvU x := fun x hx => by simp [tv', hx]
  have hloc : ∀ x ∈ (dt[i₀]'hi₀).lawfulRule.rule.params, tv' ⟨2 + x.val⟩ = ρ₀ x := by
    intro x _
    have h : ¬ (2 + x.val < 2) := by omega
    simp only [tv', h, ↓reduceIte, Nat.add_sub_cancel_left]
  have hq : registry.theory.normTerm (p₀.eval ρ₀) =
      registry.theory.normTerm ((keyedTerm V).eval tv') := by
    rw [hv₀, hkey tv' (htv' ⟨0⟩ (by decide)) (htv' ⟨1⟩ (by decide))]
  -- the case of the step and a witness at `#1`, the step's premises exploited from `#6`
  have hcase : ∀ (w : Ctx Sig) (j : Nat), j < i₀ →
      (∃ iv₁ : TimeValuation, iv₁ ⟨0⟩ = i₀ ∧ ∀ c ∈ w, c.holds registry dt tv' iv₁ π ∧
        ∀ x ∈ c.timeMetas, x.val < 6) →
      ∃ iv₂ : TimeValuation, iv₂ ⟨0⟩ = i₀ ∧
        ∀ c ∈ goalStepCase registry (keyedTerm V) p₀ (dt[i₀]'hi₀).lawfulRule 2 6 ++ w,
          c.holds registry dt tv' iv₂ π := by
    intro w j _ ⟨iv₁, hiv₁0, hw⟩
    obtain ⟨iv₂, hiv₂, hgs⟩ := goalStepCase_holds (q := keyedTerm V) (p := p₀)
      (R := (dt[i₀]'hi₀).lawfulRule) (off := 2) (base := 6) registry htr hπ (by decide) hi₀
      hiv₁0 rfl hT₀ hside₀ hp₀ hq hloc
    refine ⟨iv₂, by rw [hiv₂ ⟨0⟩ (by decide)]; exact hiv₁0, fun c hc => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact hgs c hc
    · exact (Constraint.holds_congr_iv registry dt tv' c fun x hx =>
        hiv₂ x ((hw c hc).2 x hx)).mpr (hw c hc).1
  have hK : KnownAt registry dt (i₀ + 1) (.func V.sym [mU, kU]) := .inl ⟨sA, hpreA, hmemA⟩
  rcases source_steps hk htr hfu mU kU hK with
    ⟨r, hr, hrq, hirecv, hrv⟩ | ⟨b, hb, hbq, hbT, hbside, hbrule, hbargs⟩
  · -- the receipt of an honest output of the keyed term, before the step
    have hri : r < i₀ := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hrq with h | h
      · exact h
      · exfalso
        subst h
        rw [hirecv] at hp₀
        simp [AttackerRules.irecv] at hp₀
    have hrT := registry.step_theory htr hr
    have hrside : (dt[r]'hr).sideConditionsHold := by
      obtain ⟨_, hsteps⟩ := htr
      obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hr
      cases htrans
      assumption
    let iv₀ : TimeValuation := fun x => if x.val = 0 then i₀ else r
    obtain ⟨iv₁, hiv₁, hwit⟩ := witnessCase_holds (R := AttackerRules.irecv Sig)
      (θ := fun _ => keyedTerm V) (s := ⟨1⟩) (base := 2) (tv := tv') (iv := iv₀) registry htr hπ
      (by decide) (by decide) hr (by simp [iv₀]) (by simp [iv₀]; exact hri) hirecv hrT hrside
      (by
        intro x hx
        simp only [AttackerRules.irecv, List.mem_singleton] at hx
        subst hx
        rw [hkey tv' (htv' ⟨0⟩ (by decide)) (htv' ⟨1⟩ (by decide))]
        exact hrv)
    obtain ⟨iv₂, hiv₂0, hall⟩ := hcase (irecvWitness registry V) r hri ⟨iv₁, by
      rw [hiv₁ ⟨0⟩ (by decide)]; simp [iv₀], fun c hc => by
        simp only [irecvWitness] at hc
        rcases List.mem_append.mp hc with hc | hc
        · refine ⟨hwit c hc, fun x hx => ?_⟩
          rcases witnessCase_slot registry hc hx with rfl | rfl | ⟨-, h⟩
          · decide
          · decide
          · simp [AttackerRules.irecv] at h
            omega
        · simp only [List.mem_singleton] at hc
          subst hc
          refine ⟨⟨by rw [hiv₁ ⟨1⟩ (by decide)]; simpa [iv₀] using hr, ?_⟩, fun x hx => ?_⟩
          · -- the receipt concludes the keyed term's `KD`
            have h1 : iv₁ ⟨1⟩ = r := by rw [hiv₁ ⟨1⟩ (by decide)]; simp [iv₀]
            simp only [h1]
            refine GStep.mem_conclusion.mpr ⟨.KD AttackerRules.x, by
              rw [hirecv]; simp [AttackerRules.irecv], ?_⟩
            rw [hrT, evalT_KD, evalT_KD, hkey tv' (htv' ⟨0⟩ (by decide))
              (htv' ⟨1⟩ (by decide))]
            simpa [AttackerRules.x, AttackerRules.x_id] using hrv
          · simp only [Constraint.timeMetas, List.mem_singleton] at hx
            subst hx
            decide⟩
    refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hstep,
      List.mem_append_right _ (List.mem_cons_self ..)⟩), tv', iv₂,
      fun x hx => htv' x (hgoalT x hx), fun x hx => ?_, hall⟩
    rw [hgoalS x hx, hiv₂0]
  · -- the construction of the keyed term, before the step
    have hbi : b < i₀ := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hbq with h | h
      · exact h
      · exfalso
        subst h
        exact hsym hbrule
    let iv₀ : TimeValuation := fun x => if x.val = 0 then i₀ else b
    obtain ⟨iv₁, hiv₁, hwit⟩ := witnessCase_holds
      (R := AttackerRules.kuApplyLawful Sig V.sym) (θ := fun x => .metaVar x) (s := ⟨1⟩)
      (base := 2) (tv := tv') (iv := iv₀) registry htr hπ (by decide) (by decide) hb
      (by simp [iv₀]) (by simp [iv₀]; exact hbi) hbrule hbT hbside
      (kuSym_agree hbargs (by rw [htv' ⟨0⟩ (by decide)]) (by rw [htv' ⟨1⟩ (by decide)]))
    obtain ⟨iv₂, hiv₂0, hall⟩ := hcase (builtWitness registry V) b hbi ⟨iv₁, by
      rw [hiv₁ ⟨0⟩ (by decide)]; simp [iv₀], fun c hc => by
        refine ⟨hwit c hc, fun x hx => ?_⟩
        rcases witnessCase_slot registry hc hx with rfl | rfl | ⟨-, h⟩
        · decide
        · decide
        · rw [kuSym_arity hbargs] at h
          omega⟩
    refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hstep,
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩), tv', iv₂,
      fun x hx => htv' x (hgoalT x hx), fun x hx => ?_, hall⟩
    rw [hgoalS x hx, hiv₂0]

/-- **The certificate of the keyed origin as a graph source**, over every trace
(`GraphSource.ExtendsOn`), from its covering on the goal's names. -/
theorem graphSource_extendsOn [RegistryEvidence registry]
    (hk : Checked V registry thys axioms ps P) (NR : GDetailedTrace Sig → Prop) :
    (graphSource registry V).ExtendsOn registry NR :=
  GraphSource.extendsOn_of_goalCoversOn (graphSource_goalCoversOn hk NR)

/-! ## The part for the traces normal construction keeps -/

/-- **A step the collapsing symbols add** is one `keyedCollapseStep` keeps: `keyedStep` with
them keeps it, without them not. -/
theorem keyedCollapseStep_of_keyedStep {R : GLawfulProtocolRule Sig} {p : Sig.GTermPattern}
    (h : keyedStep V true R p = true) (h' : keyedStep V false R p = false) :
    keyedCollapseStep V R p = true := by
  cases p with
  | func f ps =>
      simp only [keyedStep, keyedCollapseStep] at h h' ⊢
      revert h h'
      cases decide (R = AttackerRules.kuApplyLawful Sig V.sym) <;> cases decide (f = V.sym) <;>
        cases V.argw f <;> cases (ps.isEmpty && V.thy f) <;> simp
  | metaVar x => simp only [keyedStep] at h h'; rw [h] at h'; cases h'
  | fresh _ => simp [keyedStep] at h
  | const _ => simp [keyedStep] at h

/-- **The keyed origin without the builtin's symbols at the goal is certified over the traces
normal construction keeps**, for the theory symbols `inT`, which do not have `sym`, where the
steps those symbols add at the goal are constructions at symbols of `inT`
(`stepsAreTheoryConstructions`, which a model decides): from the certificate over every trace
(`GraphSource.ExtendsOn.of_union`), since such a construction would conclude the keyed term, an
application of `sym`, off the theory's layer (`onLayer_of_constructionAtGoal`). -/
theorem graphSource_optimized_extendsOn [E : RegistryEvidence registry]
    (hk : Checked V registry thys axioms ps P) {inT : Sig.FunSym → Bool}
    (hsteps : stepsAreTheoryConstructions registry (keyedCollapseStep V) inT = true)
    (hsym : inT V.sym = false) (NR : GDetailedTrace Sig → Prop)
    (hNR : ∀ dt, NR dt → normalConstructionCriterion inT dt) :
    (graphSource registry V false).ExtendsOn registry NR := by
  -- the extra cases: those of a construction at the goal
  let extra : EntryUse Sig → Ctx Sig → Ctx Sig → Prop := fun _ _ c =>
    ConstructionAtGoal inT c ∧ ∀ x ∈ c, x.binderFree = true
  -- the cases: the source's, or those of a construction at the goal
  have hcases : ∀ e ctx cs, (graphSource registry V false).cases e ctx = some cs →
      ∃ cs', (graphSource registry V).cases e ctx = some cs' ∧
        ∀ c ∈ cs', c ∈ cs ∨ extra e ctx c := by
    intro e ctx cs hcs
    simp only [graphSource] at hcs ⊢
    split at hcs
    · rename_i hkc
      simp only [Option.some.injEq] at hcs
      subst hcs
      refine ⟨keyedGraphCases registry V true, by simp only [hkc, ↓reduceIte], fun c hc => ?_⟩
      simp only [keyedGraphCases, List.mem_append, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false] at hc ⊢
      rcases hc with ⟨st, hst, hc⟩ | rfl
      · by_cases hk' : keyedStep V false st.1 st.2 = true
        · exact .inl (.inl ⟨st, mem_goalSteps_of_keep hst hk', hc⟩)
        · have hst' : st ∈ goalSteps registry (keyedCollapseStep V) :=
            mem_goalSteps_of_keep hst
              (keyedCollapseStep_of_keyedStep (keep_of_mem_goalSteps hst) (by simpa using hk'))
          refine .inr ⟨?_, fun x hx => ?_⟩
          · rcases hc with hc | rfl | rfl
            · rw [eq_of_mem_directCase hc]
              exact constructionAtGoal_of_goalStep hsteps hst'
            · exact constructionAtGoal_of_goalStep hsteps hst'
            · exact constructionAtGoal_of_goalStep hsteps hst'
          · rcases hc with hc | rfl | rfl
            · rw [eq_of_mem_directCase hc] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact goalStepCase_binderFree registry x hx
              · rcases List.mem_append.mp hx with hx | hx
                · simp only [irecvWitness] at hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact witnessCase_binderFree registry x hx
                  · simp only [List.mem_singleton] at hx
                    subst hx
                    rfl
                · simp only [directEdges, List.mem_filterMap] at hx
                  obtain ⟨⟨P, l⟩, -, hP⟩ := hx
                  cases P <;> simp at hP
                  subst hP
                  rfl
            · rcases List.mem_append.mp hx with hx | hx
              · exact goalStepCase_binderFree registry x hx
              · simp only [irecvWitness] at hx
                rcases List.mem_append.mp hx with hx | hx
                · exact witnessCase_binderFree registry x hx
                · simp only [List.mem_singleton] at hx
                  subst hx
                  rfl
            · rcases List.mem_append.mp hx with hx | hx
              · exact goalStepCase_binderFree registry x hx
              · exact witnessCase_binderFree registry x hx
      · exact .inl (.inr rfl)
    · cases hcs
  -- such a construction would conclude the keyed term, which is off the layer
  have hX : ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
      ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
      ∀ {next : Supply} {ctx : Ctx Sig} {e : EntryUse Sig} {c : Ctx Sig}, extra e ctx c →
      (graphSource registry V false).goalAt registry ctx e = true →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ((graphSource registry V false).caseAt next ctx e c).2,
          x.holds registry dt tv iv π) → False := by
    intro dt hv hn π _ next ctx e c hc hgoalAt tv iv hall
    have hlayer := onLayer_of_constructionAtGoal (q := keyedTerm V) rfl hv.1 (hNR dt hn) hc.1
      hgoalAt hall
    rw [eval_keyed hk] at hlayer
    simp [onLayer, hsym] at hlayer
  intro dt hv hn
  exact GraphSource.ExtendsOn.of_union (g := graphSource registry V false)
    (u := graphSource registry V) extra (graphSource_extendsOn hk fun _ => True) rfl hcases
    (fun _ _ _ hc => hc.2) hX hv hn

end Graph

end Tamalean.Core.KeyedOrigin
