module

import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import Tamalean.Core.Proof.Sources.GraphSourceSplitSound
import Tamalean.Core.Proof.Sources.FreshSafeOnConstructorsSound
public import Tamalean.Core.Proof.Checker.RedundancyNormal
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Proof.Sources.FreshSafeOnConstructors
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Sources.AtomicSourcesSound

/-!
# The exposure analysis as a graph source: the proof

The certificate of `Exposure.graphSource` over every trace (`graphSource_extendsOn`), by covering
on the goal's names (`graphSource_goalCoversOn`), from the same backward analysis as the
fact-state source's (`exposure_origin`).

Where the context pins `t` as a name `~n` that an honest rule `Rs` consumed, and the step at the
goal's slot logs `KU(~n)`:

* that step is a rule's with an action `KU p` (`kuStep_origin`), which `nameStep` keeps: a public
  name, an application of a symbol the collapse law leaves out (`CollapseLaw`) or of no argument
  (`ExposureLaw`) is no fresh name, and a step that takes `Fr(~n)` is the honest one
  (`fresh_consumed_unique`);
* the step concludes `KU(~n)` (`RegistryEvidence.kuConcluded`), which is then in the state after
  it, so the analysis finds a terminal site's step before it (`exposure_origin`; a terminal
  site's rule concludes no attacker knowledge, and a step that took the name at another rule's
  `Fr` premise is ruled out by fresh-name uniqueness);
* the case of that step and that site holds: the site's step is the witness, its agreement the
  site's renaming, with the name at the site where the rule pins it fresh (`witnessCase_holds`);
  the step at the goal is the node of its rule (`goalStepCase_holds`).

The collapse law holds of every symbol at which the carrier is argument-wise
(`collapseLaw_of_argwise`), and of every constructor of a carrier without a collapsing law
(`collapseLaw_of_freshSafeOnConstructors`).

**For the traces normal construction keeps** the source without collapsing symbols is certified
(`graphSource_optimized_extendsOn`), from the certificate above (`GraphSource.ExtendsOn.of_union`):
every case the collapsing symbols add has a construction at the goal (`collapseStep`), which the
model's check makes one at a symbol of the theory (`stepsAreTheoryConstructions`), and which
would conclude the goal's term, a name, off the theory's layer (`onLayer_of_constructionAtGoal`).
The code is in `ExposureCover.lean`.
-/

public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## The collapse law -/

/-- **A symbol at which the carrier is argument-wise keeps its head**, so the collapse law holds
of every collapse table that names each symbol at which the carrier is not. -/
theorem collapseLaw_of_argwise (T : GTheory Sig) {collapse : Sig.FunSym → Bool}
    (h : ∀ f, collapse f = false → T.argwise f = true) : CollapseLaw T collapse := by
  intro f hf args hfr
  rw [T.argwise_sound f (h f hf)] at hfr
  exact hfr

/-- **A carrier without a collapsing constructor law** (`GTheory.FreshSafeOnConstructors`) has the
collapse law for the table of the destructors. -/
theorem collapseLaw_of_freshSafeOnConstructors {T : GTheory Sig}
    (h : T.FreshSafeOnConstructors) : CollapseLaw T fun f => Sig.isDestructor f :=
  fun f hf args => h f hf args

/-! ## The step at the goal -/

/-- A fresh name exposes itself. -/
private theorem exposes_fresh_self (opn : OpenTable Sig) (n : Nat) :
    exposes opn n (.fresh n : Sig.GTerm) = true := by
  simp [exposes]

/-- **The step at the goal is one `nameStep` keeps**: a step whose action `KU p` logs the name
`~n` that the step at `j`, of the rule `Rs`, consumed. -/
theorem nameStep_of_logs (registry : GRuleRegistry Sig) (opn : OpenTable Sig)
    (hlaw : ExposureLaw registry.theory opn) (hconst : ConstsFixed registry.theory)
    (hwf : registry.frFromFresh) {collapse : Sig.FunSym → Bool}
    (hcol : CollapseLaw registry.theory collapse) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {n : Nat}
    {Rs : GLawfulProtocolRule Sig} {j : Nat} (hj : j < dt.length)
    (hjrule : (dt[j]'hj).lawfulRule = Rs)
    (hjfr : GFact.Fr (.fresh n) ∈ filterLinear (dt[j]'hj).premise) {i : Nat}
    (hi : i < dt.length) (hT : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold) {p : Sig.GTermPattern}
    (hv : registry.theory.normTerm (p.eval (dt[i]'hi).valuation) = .fresh n) :
    nameStep collapse Rs (dt[i]'hi).lawfulRule p = true := by
  cases p with
  | metaVar x =>
      rw [GTermPattern.eval_metaVar] at hv
      -- a public name is no fresh name
      have hc : GTermCondition.isConst (.metaVar x) ∉ (dt[i]'hi).lawfulRule.rule.sideConditions :=
        fun hc => by
          have h := hside _ hc
          rw [hT] at h
          simp only [GTermCondition.evalT, GTermPattern.eval_metaVar, hv] at h
          simp [GTerm.IsConst] at h
      -- a step that takes the name's `Fr` is the honest one
      have hb : GFactPattern.Fr (.metaVar x) ∈ (dt[i]'hi).lawfulRule.rule.premises →
          (dt[i]'hi).lawfulRule = Rs := fun hFr => by
        have hprem : GFact.Fr (.fresh n) ∈ filterLinear (dt[i]'hi).premise := by
          refine Multiset.mem_filter.mpr ⟨?_, by simp [GFact.isPersistent]⟩
          refine GStep.mem_premise.mpr ⟨_, hFr, ?_⟩
          rw [hT, evalT_Fr, GTermPattern.eval_metaVar, hv]
        have hij := fresh_consumed_unique hwf htr hfu hi hj hprem hjfr
        subst hij
        exact hjrule
      by_cases hFr : GFactPattern.Fr (.metaVar x) ∈ (dt[i]'hi).lawfulRule.rule.premises
      · have hR := hb hFr
        rw [hR] at hc hFr ⊢
        simp [nameStep, hc, hFr]
      · simp [nameStep, hc, hFr]
  | func f ps =>
      simp only [nameStep, Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · -- an application of a symbol the collapse law leaves out is no fresh name
        cases hc : collapse f
        · exfalso
          rw [GTermPattern.eval_func] at hv
          exact hcol f hc _ (by rw [hv]; trivial)
        · rfl
      · -- an application of no argument exposes no name
        cases ps with
        | nil =>
            exfalso
            rw [GTermPattern.eval_func] at hv
            obtain ⟨t, ht, -⟩ := hlaw n f _ (by rw [hv]; exact exposes_fresh_self opn n)
            simp at ht
        | cons _ _ => rfl
  | fresh _ => rfl
  | const c =>
      exfalso
      rw [GTermPattern.eval_const, hconst] at hv
      cases hv

/-- **The step at the goal is among the steps `graphCases` takes**. -/
theorem mem_goalSteps_name {registry : GRuleRegistry Sig} {collapse : Sig.FunSym → Bool}
    {Rs R : GLawfulProtocolRule Sig} {p : Sig.GTermPattern} (hR : R ∈ registry.rules)
    (hp : GActionPattern.KU p ∈ R.rule.actions) (hkeep : nameStep collapse Rs R p = true) :
    (R, p) ∈ goalSteps registry (nameStep collapse Rs) := by
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap]
  exact ⟨R, hR, .KU p, hp, by simp [hkeep]⟩

/-! ## The certificate -/

/-- **The exposure analysis as a graph source covers its goal on the goal's names**, over every
trace.  See the module's introduction for the argument. -/
theorem graphSource_goalCoversOn (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (opn : OpenTable Sig) {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {collapse : Sig.FunSym → Bool} (hcol : CollapseLaw registry.theory collapse)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    (NR : GDetailedTrace Sig → Prop) :
    (graphSource registry collapse table).GoalCoversOn registry NR := by
  intro dt hv _ π hπ ctx u cs hcs tv iv henv hgoal
  have htr := hv.1
  have hfu := hv.2
  -- the cases: the registry concludes every `KU` it logs, the context pins `t` as a name an
  -- honest rule `Rs` consumed, and the table has `Rs`'s entry
  simp only [graphSource, graphCases] at hcs
  split at hcs
  · cases hcs
  rename_i hkc
  have hkc' : E.kuConcluded = true := by simpa using hkc
  split at hcs
  · cases hcs
  rename_i s hslot
  split at hcs
  · cases hcs
  rename_i Rs hRs
  split at hcs
  · cases hcs
  rename_i e he
  simp only [Option.some.injEq] at hcs
  subst hcs
  have hemem := List.mem_of_find?_eq_some he
  have herule : e.rule = Rs := by
    have := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2
  have hvalid := List.all_eq_true.mp htable e hemem
  simp only [entryValid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  rw [herule] at hcheck hsites
  -- the name, and the honest step that consumed it
  have hview := Ctx.sourceView_holds henv
  have huse := AtomicSources.honestFreshUse_of_slot htr hview hslot
  have hfresh := HonestFreshUse.isFresh hpayload htr huse
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm ((u.termOf ⟨0⟩).eval tv) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm ((u.termOf ⟨0⟩).eval tv) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  obtain ⟨hslen, hsfr⟩ := AtomicSources.honestFreshSlot_fr htr hview hslot
  have hsfr' : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[iv s]'hslen).premise := by
    have := hsfr
    rw [evalT_Fr, hn] at this
    exact this
  obtain ⟨nRs, hnRs, hnRsR⟩ := ruleAtSlot?_mem hRs
  obtain ⟨_, hsrule, -⟩ := hview _ hnRs
  rw [hnRsR] at hsrule
  -- the goal: the name logged as `KU` at the use's slot, by a step of a rule `nameStep` keeps
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU, GTermPattern.eval_metaVar, hn] at hobs
  obtain ⟨hi₀, hrule₀, hside₀, hT₀, p₀, hp₀, hv₀⟩ := kuStep_origin htr hobs
  set i₀ := iv (u.slotOf ⟨0⟩) with hi₀def
  have hkeep := nameStep_of_logs registry opn hlaw hconst hwf hcol htr hfu hslen hsrule hsfr'
    hi₀ hT₀ hside₀ hv₀
  have hstep := mem_goalSteps_name hrule₀ hp₀ hkeep
  -- the step concludes the name's `KU`, which is in the state after it
  have hconcl : GFact.KU (.fresh n) ∈ (dt[i₀]'hi₀).conclusion := by
    have hk := E.kuConcluded_sound hkc' _ hrule₀ p₀ hp₀
    refine GStep.mem_conclusion.mpr ⟨.KU p₀, hk, ?_⟩
    rw [hT₀, evalT_KU, hv₀]
  obtain ⟨sAfter, hpre, hmem⟩ := avail_after htr hi₀ hconcl
  -- the backward analysis: a terminal site's step before the step at the goal
  have hfocus : Focused opn (cleanPositions registry.theory.argwise opn unions Rs registry.rules)
      n (GFact.KU (.fresh n)) := ⟨.fresh n, by simp [focusTerms], exposes_fresh_self opn n⟩
  obtain ⟨pt, hpt, hptlt, hterm, hstrict⟩ :=
    exposure_origin registry opn hlaw hunion hconst _ Rs hcheck n htr (i₀ + 1) hpre hmem hfocus
  have hthy := registry.step_theory htr hpt
  have hsidept : (dt[pt]'hpt).sideConditionsHold := by
    obtain ⟨_, hsteps⟩ := htr
    obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hpt
    cases htrans
    assumption
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, hrule, hme⟩
  · -- another rule consumed the name: fresh-name uniqueness
    exfalso
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[pt]'hpt).valuation m)) ∈
        (dt[pt]'hpt).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      rw [hthy, evalT_Fr] at this
      simpa using this
    obtain ⟨_, hsteps⟩ := htr
    obtain ⟨sBefore, _, hbefore, htrans⟩ := hsteps.decompose hpt
    have hfresh' := reachable_Fr_isFresh registry hpayload hbefore (htrans.premise_avail _ hprem)
    have hval : registry.theory.normTerm ((dt[pt]'hpt).valuation m) = .fresh n := by
      have hfr' : (registry.theory.normTerm ((dt[pt]'hpt).valuation m)).IsFresh := hfresh'
      have hme' : exposes opn n (registry.theory.normTerm ((dt[pt]'hpt).valuation m)) = true :=
        hme
      cases hX : registry.theory.normTerm ((dt[pt]'hpt).valuation m) with
      | fresh j =>
          rw [hX] at hme'
          simp only [exposes, decide_eq_true_eq] at hme'
          rw [hme']
      | const _ => rw [hX] at hfr'; simp [GTerm.IsFresh] at hfr'
      | func _ _ => rw [hX] at hfr'; simp [GTerm.IsFresh] at hfr'
    rw [hval] at hprem
    have hlin : GFact.Fr (GTerm.fresh n) ∈ filterLinear (dt[pt]'hpt).premise :=
      Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩
    have hps := fresh_consumed_unique hwf ⟨_, hsteps⟩ hfu hpt hslen hlin hsfr'
    subst hps
    exact hne hsrule
  -- a terminal site: its rule concludes no attacker knowledge, so its step is before the goal's
  obtain ⟨R, q0, m⟩ := site
  simp only at hrule hme
  have hsite' := hsite
  simp only [terminalSites, List.mem_flatMap] at hsite'
  obtain ⟨R', hR', F, hF, hmemF⟩ := hsite'
  cases F with
  | In _ | Fr _ | KD _ | KU _ | ProtoFact _ _ => simp at hmemF
  | Out q1 =>
  simp only [List.mem_filterMap] at hmemF
  obtain ⟨m', hm', hsm⟩ := hmemF
  split at hsm
  rotate_left
  · simp at hsm
  rename_i hkind
  simp only [Option.some.injEq, Prod.mk.injEq] at hsm
  obtain ⟨h₁, h₂, h₃⟩ := hsm
  subst R' q1 m'
  have hRcheck := List.all_eq_true.mp hcheck R hR'
  have hFcheck := List.all_eq_true.mp hRcheck (.Out q0) hF
  have hqcheck := List.all_eq_true.mp hFcheck q0 (by simp [focusArgs])
  simp only [Bool.and_eq_true, List.all_eq_true] at hqcheck
  have hmcheck := hqcheck.2 m hm'
  rw [hkind] at hmcheck
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hmcheck
  obtain ⟨-, hnok⟩ := hmcheck
  have hptlt' : pt < i₀ := by
    rcases hstrict with h | h
    · omega
    · exfalso
      obtain ⟨F', hF', hF'eq⟩ := GStep.mem_conclusion.mp h
      rw [hrule] at hF'
      have := List.all_eq_true.mp hnok F' hF'
      cases F' with
      | KU _ => simp at this
      | KD _ | In _ | Out _ | Fr _ | ProtoFact _ _ =>
          rw [hthy] at hF'eq
          simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
            GFactPattern.eval] at hF'eq
  -- the case of the step at the goal and the site
  set pinned := decide (GTermCondition.isFresh (.metaVar m) ∈ R.rule.sideConditions)
    with hpinned
  set c0 := 1 + Node.paramCeil R with hc0
  set ρ := (dt[pt]'hpt).valuation with hρ
  set ρ₀ := (dt[i₀]'hi₀).valuation with hρ₀
  -- the valuation: the use's term for `?0`, the site's values from `?1`, the step's from `?c0`
  let tv' : Sig.TermValuation := fun x =>
    if x.val = 0 then (u.termOf ⟨0⟩).eval tv
    else if x.val < c0 then ρ ⟨x.val - 1⟩ else ρ₀ ⟨x.val - c0⟩
  have htv0 : tv' ⟨0⟩ = (u.termOf ⟨0⟩).eval tv := by simp [tv']
  have hsiteval : registry.theory.normTerm (ρ m) = .fresh n ∨ pinned = false := by
    by_cases hpin : pinned = true
    · left
      have hsc := hsidept _ (by
        rw [hrule]
        simpa [hpinned] using hpin)
      rw [hthy] at hsc
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hsc
      revert hsc hme
      cases registry.theory.normTerm (ρ m) with
      | fresh j => intro h _; simp [exposes] at h; rw [h]
      | const _ => intro _ h; simp [GTerm.IsFresh] at h
      | func _ _ => intro _ h; simp [GTerm.IsFresh] at h
    · right
      simpa using hpin
  -- the witness at `#1`: the site's step, its premises exploited from `#2`
  let iv₀ : TimeValuation := fun x => if x.val = 0 then i₀ else pt
  obtain ⟨iv₁, hiv₁, hwit⟩ := witnessCase_holds (θ := siteWitnessSubst pinned m) (s := ⟨1⟩)
    (base := 2) (tv := tv') (iv := iv₀) registry htr hπ (by decide) (by decide) hpt
    (by simp [iv₀]) (by simp [iv₀]; exact hptlt') hrule hthy hsidept (by
      intro x hx
      have hxc : x.val < Node.paramCeil R := Node.lt_paramCeil hx
      by_cases hxm : pinned = true ∧ x = m
      · obtain ⟨hpin, rfl⟩ := hxm
        simp only [siteWitnessSubst, hpin, decide_true, Bool.and_self, ↓reduceIte,
          GTermPattern.eval_metaVar, htv0, hn]
        rcases hsiteval with h | h
        · exact h
        · rw [h] at hpin; cases hpin
      · have hne : (pinned && decide (x = m)) = false := by
          cases hp : pinned <;> simp_all
        simp only [siteWitnessSubst, hne, Bool.false_eq_true, ↓reduceIte,
          GTermPattern.eval_metaVar, tv']
        have h1 : (1 + x.val) ≠ 0 := by omega
        have h2 : 1 + x.val < c0 := by omega
        simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
        rfl)
  -- the step at the goal, `#0`: its parameters from `?c0`, its premises exploited above the
  -- witness's
  obtain ⟨iv₂, hiv₂, hgs⟩ := goalStepCase_holds (q := .metaVar ⟨0⟩) (p := p₀)
    (R := (dt[i₀]'hi₀).lawfulRule) (off := c0) (base := 2 + 2 * R.rule.premises.length)
    (tv := tv') (iv := iv₁) registry htr hπ (by omega) hi₀
    (by rw [hiv₁ ⟨0⟩ (by decide)]; simp [iv₀]) rfl hT₀ hside₀ hp₀
    (by rw [hv₀, GTermPattern.eval_metaVar, htv0, hn])
    (by
      intro x _
      simp only [tv']
      have h1 : c0 + x.val ≠ 0 := by omega
      have h2 : ¬ (c0 + x.val < c0) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl)
  refine ⟨siteGraphCase registry ((dt[i₀]'hi₀).lawfulRule, p₀) (R, q0, m),
    List.mem_flatMap.mpr ⟨_, hstep, List.mem_map.mpr ⟨_, by rw [hsites]; exact hsite, rfl⟩⟩,
    tv', iv₂, ?_, ?_, ?_⟩
  · -- the goal's metavariable, `?0`, has the use's value
    intro x hx
    have : x = ⟨0⟩ := by
      have hx' : x.val < 1 := lt_of_lt_ctxTermCeil_kuGoal (fun m hm => by
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
        subst hm
        decide) hx
      obtain ⟨v⟩ := x
      have hv : v = 0 := by simp only at hx'; omega
      subst hv
      rfl
    subst this
    exact htv0
  · -- the goal's slot, `#0`, is the use's
    intro x hx
    have : x = ⟨0⟩ := eq_of_lt_ctxSlotCeil_kuGoal hx
    subst this
    rw [hiv₂ ⟨0⟩ (by dsimp only; omega), hiv₁ ⟨0⟩ (by decide)]
    simp [iv₀, hi₀def]
  · intro d hd
    simp only [siteGraphCase] at hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hgs d hd
    · -- the witness's constraints are below the step's exploitation
      refine (Constraint.holds_congr_iv registry dt tv' d fun x hx => ?_).mpr (hwit d hd)
      apply hiv₂
      rcases witnessCase_slot registry hd hx with rfl | rfl | ⟨-, h⟩
      · dsimp only; omega
      · dsimp only; omega
      · exact h

/-- **The certificate of the exposure analysis as a graph source**, over every trace
(`GraphSource.ExtendsOn`), from its covering on the goal's names. -/
theorem graphSource_extendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (opn : OpenTable Sig) {unions : List Sig.FunSym} (hlaw : ExposureLaw registry.theory opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {collapse : Sig.FunSym → Bool} (hcol : CollapseLaw registry.theory collapse)
    {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    (NR : GDetailedTrace Sig → Prop) :
    (graphSource registry collapse table).ExtendsOn registry NR :=
  GraphSource.extendsOn_of_goalCoversOn
    (graphSource_goalCoversOn registry opn hlaw hunion hconst hpayload hwf hcol htable NR)

/-! ## The part for the traces normal construction keeps -/

/-- **A step the collapsing symbols add** is one `collapseStep` keeps: `nameStep` differs only at
an application. -/
theorem collapseStep_of_nameStep {collapse : Sig.FunSym → Bool} {Rs R : GLawfulProtocolRule Sig}
    {p : Sig.GTermPattern} (h : nameStep collapse Rs R p = true)
    (h' : nameStep (fun _ => false) Rs R p = false) : collapseStep collapse R p = true := by
  cases p with
  | func f ps => simpa [nameStep, collapseStep] using h
  | metaVar x => simp only [nameStep] at h h'; rw [h] at h'; cases h'
  | fresh _ => simp [nameStep] at h'
  | const _ => simp [nameStep] at h

/-- **The analysis's cases without collapsing symbols, and with them**: where the first are
given, at the use's term `t`, so are the second, each one of the first or the case of a step that
`collapseStep` keeps and a site, where the context pins `t` as an honest name. -/
theorem graphCases_split (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {collapse : Sig.FunSym → Bool} {table : List (ExposureEntry Sig)} {t : Sig.GTermPattern}
    {ctx : Ctx Sig} {cs : List (Ctx Sig)}
    (h : graphCases registry (fun _ => false) table t ctx = some cs) :
    ∃ cs', graphCases registry collapse table t ctx = some cs' ∧ ∀ c ∈ cs', c ∈ cs ∨
      ((∃ s, AtomicSources.honestFreshSlot? t ctx.sourceView = some s) ∧
        ∃ st ∈ goalSteps registry (collapseStep collapse), ∃ site,
          c = siteGraphCase registry st site) := by
  simp only [graphCases] at h
  split at h
  · cases h
  rename_i hkc
  have hkc' : E.kuConcluded = true := by simpa using hkc
  split at h
  · cases h
  rename_i s hslot
  split at h
  · cases h
  rename_i Rs hRs
  split at h
  · cases h
  rename_i e he
  simp only [Option.some.injEq] at h
  subst h
  have hu : graphCases registry collapse table t ctx =
      some ((goalSteps registry (nameStep collapse Rs)).flatMap fun st =>
        e.sites.map (siteGraphCase registry st)) := by
    simp only [graphCases, hkc', hslot, hRs, he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, hu, fun c hc => ?_⟩
  obtain ⟨st, hst, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨site, hsite, rfl⟩ := List.mem_map.mp hc
  by_cases hk : nameStep (fun _ => false) Rs st.1 st.2 = true
  · exact .inl (List.mem_flatMap.mpr ⟨st, mem_goalSteps_of_keep hst hk,
      List.mem_map.mpr ⟨site, hsite, rfl⟩⟩)
  · refine .inr ⟨⟨s, hslot⟩, st, mem_goalSteps_of_keep hst ?_, site, rfl⟩
    exact collapseStep_of_nameStep (keep_of_mem_goalSteps hst) (by simpa using hk)

/-- **The exposure analysis without collapsing symbols is certified over the traces normal
construction keeps**, for the theory symbols `inT`, where the steps the collapsing symbols add at
the goal are constructions at symbols of `inT` (`stepsAreTheoryConstructions`, which a model
decides): from the analysis's certificate over every trace (`GraphSource.ExtendsOn.of_union`),
since such a construction would conclude the goal's term, a name, which is off the theory's
layer (`onLayer_of_constructionAtGoal`). -/
theorem graphSource_optimized_extendsOn (registry : GRuleRegistry Sig)
    [E : RegistryEvidence registry] (opn : OpenTable Sig) {unions : List Sig.FunSym}
    (hlaw : ExposureLaw registry.theory opn) (hunion : UnionExposure registry.theory opn unions)
    (hconst : ConstsFixed registry.theory) (hpayload : registry.freshPayloadCheck = true)
    (hwf : registry.frFromFresh) {collapse : Sig.FunSym → Bool}
    (hcol : CollapseLaw registry.theory collapse) {table : List (ExposureEntry Sig)}
    (htable : table.all (entryValid registry.theory.argwise opn unions registry.rules) = true)
    {inT : Sig.FunSym → Bool}
    (hsteps : stepsAreTheoryConstructions registry (collapseStep collapse) inT = true)
    (NR : GDetailedTrace Sig → Prop) (hNR : ∀ dt, NR dt → normalConstructionCriterion inT dt) :
    (graphSource registry (fun _ => false) table).ExtendsOn registry NR := by
  -- the extra cases: those of a construction at the goal, at a use whose term is an honest name
  let extra : EntryUse Sig → Ctx Sig → Ctx Sig → Prop := fun e ctx c =>
    (∃ s, AtomicSources.honestFreshSlot? (e.termOf ⟨0⟩) ctx.sourceView = some s) ∧
      ConstructionAtGoal inT c ∧ ∀ x ∈ c, x.binderFree = true
  -- the cases: the analysis's, or those of a construction at the goal
  have hcases : ∀ e ctx cs, (graphSource registry (fun _ => false) table).cases e ctx = some cs →
      ∃ cs', (graphSource registry collapse table).cases e ctx = some cs' ∧
        ∀ c ∈ cs', c ∈ cs ∨ extra e ctx c := by
    intro e ctx cs hcs
    obtain ⟨cs', hcs', hsplit⟩ := graphCases_split registry hcs
    refine ⟨cs', hcs', fun c hc => ?_⟩
    rcases hsplit c hc with hc | ⟨hslot, st, hst, site, rfl⟩
    · exact .inl hc
    · refine .inr ⟨hslot, ?_, fun x hx => ?_⟩
      · exact constructionAtGoal_of_goalStep hsteps hst
      · simp only [siteGraphCase] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact goalStepCase_binderFree registry x hx
        · exact witnessCase_binderFree registry x hx
  -- such a construction would conclude the name, which is off the layer
  have hX : ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt →
      ∀ {π : Nat → Nat → Option (Nat × Nat)}, Providers dt π →
      ∀ {next : Supply} {ctx : Ctx Sig} {e : EntryUse Sig} {c : Ctx Sig}, extra e ctx c →
      (graphSource registry (fun _ => false) table).goalAt registry ctx e = true →
      ∀ {tv : Sig.TermValuation} {iv : TimeValuation},
        (∀ x ∈ ((graphSource registry (fun _ => false) table).caseAt registry.theory next ctx e
            c).2,
          x.holds registry dt tv iv π) → False := by
    intro dt hv hn π _ next ctx e c hc hgoalAt tv iv hall
    obtain ⟨⟨s, hslot⟩, hcon, -⟩ := hc
    have hlayer := onLayer_of_constructionAtGoal (q := .metaVar ⟨0⟩) rfl (hNR dt hn) hcon
      hgoalAt hall
    simp only [GTermPattern.eval_metaVar] at hlayer
    have henv : ∀ x ∈ ctx, x.holds registry dt tv iv π := fun x hx =>
      hall x (by
        simp only [GraphSource.caseAt, Supply.case]
        exact List.mem_append_right _ hx)
    have hview := Ctx.sourceView_holds henv
    have huse := AtomicSources.honestFreshUse_of_slot hv.1 hview hslot
    have hfresh : (registry.theory.normTerm ((e.termOf ⟨0⟩).eval tv)).IsFresh :=
      HonestFreshUse.isFresh hpayload hv.1 huse
    cases hT : registry.theory.normTerm ((e.termOf ⟨0⟩).eval tv) with
    | fresh _ => rw [hT] at hlayer; simp [onLayer] at hlayer
    | const _ => rw [hT] at hfresh; simp [GTerm.IsFresh] at hfresh
    | func _ _ => rw [hT] at hfresh; simp [GTerm.IsFresh] at hfresh
  intro dt hv hn
  exact GraphSource.ExtendsOn.of_union (g := graphSource registry (fun _ => false) table)
    (u := graphSource registry collapse table) extra
    (graphSource_extendsOn registry opn hlaw hunion hconst hpayload hwf hcol htable
      fun _ => True) rfl hcases (fun _ _ _ hc => hc.2.2) hX hv hn

end Tamalean.Core.Exposure
