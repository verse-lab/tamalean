module

import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Constraints.Extending
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import Tamalean.Core.Proof.Sources.FreshSafeOnConstructorsSound
public import Tamalean.Core.Proof.Checker.RedundancyNormal
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Proof.Sources.FreshSafeOnConstructors
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Proof.Invariants.TheoryExposureSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Core.Theory.LayerAtomsSound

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

The collapse law holds of every constructor of a carrier without a collapsing law
(`collapseLaw_of_freshSafeOnConstructors`), and of every symbol at which a carrier is argument-wise
(`collapseLaw_argwise`), whatever it collapses elsewhere.  The code is in `ExposureCover.lean`.

## Over a carrier that collapses applications to names

A carrier made of a certified theory and a model's equations
(`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)`) needs one law for the source: the
theory's layer-atom law (`LayerAtomsClosed`), which gives the exposure law for the open table
`theoryOpen R D` (`exposureLaw_theoryOpen`).  The law at the heads the analysis reads as
argument-wise holds for every such carrier (`argwiseExposure_groundArgwise`), and so does the
collapse law at the other heads (`collapseLaw_groundArgwise`): the theory's symbols and the heads
of the destructor equations.  So over Diffie–Hellman, whose `inv(inv(~n)) = ~n` breaks
`GTheory.FreshSafeOnConstructors`, and over xor, the source (`theoryGraphSource`) is certified over
every trace with no law of the model's carrier of its own (`graphSource_extendsOn_theoryOpen`); a
long-term key behind `pk(·)` has one terminal site, the rule that outputs it.  The table opens
every argument of a symbol of the theory, so a name a rule outputs as an exponent, `'g'^~x`, has
that output as a terminal site.  The certificate reads of the carrier only its normal forms and the
heads at which it is argument-wise (`graphSource_extendsOn_theoryNorm`), so it also covers the
carrier of a model without an equational builtin (`GTheory.ofRTheoryCS` over the empty theory),
which records besides that it is structural.  The frontend registers the source for every model
over such a theory (`Frontend.emitTheoryExposureSource`).
-/

public section

namespace Tamalean.Core.Exposure

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## The collapse law -/

/-- **A carrier without a collapsing constructor law** (`GTheory.FreshSafeOnConstructors`) has the
collapse law for the table of the destructors. -/
theorem collapseLaw_of_freshSafeOnConstructors {T : GTheory Sig}
    (h : T.FreshSafeOnConstructors) : CollapseLaw T fun f => Sig.isDestructor f :=
  fun f hf args => h f hf args

/-- **Every carrier has the collapse law for the symbols it is not argument-wise at**
(`GTheory.argwise`): at an argument-wise symbol an application normalizes to an application of
that symbol, which is no fresh name.  This needs no law beyond a field every carrier has
(`GTheory.argwise_sound`), so a carrier that collapses applications to names has it too
(Diffie–Hellman's `inv(inv(~n)) = ~n` and `exp(~n, one) = ~n`, xor's `~n ⊕ x ⊕ x = ~n`): its
table names the theory's symbols and the heads of the model's equations. -/
theorem collapseLaw_argwise (T : GTheory Sig) : CollapseLaw T fun f => !T.argwise f := by
  intro f hf args
  rw [T.argwise_sound f (by simpa using hf) args]
  simp [GTerm.IsFresh]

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
    (opn : OpenTable Sig) {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym}
    (hlaw : ExposureLaw registry.theory opn) (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {collapse : Sig.FunSym → Bool} (hcol : CollapseLaw registry.theory collapse)
    {table : List (ExposureEntry Sig)} (htable : TableValid argw opn unions registry.rules table)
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
  obtain ⟨P, hvalid⟩ := htable e hemem
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hvalid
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
  have hfocus : Focused opn P n (GFact.KU (.fresh n)) :=
    ⟨.fresh n, by simp [focusTerms], exposes_fresh_self opn n⟩
  obtain ⟨pt, hpt, hptlt, hterm, hstrict⟩ :=
    exposure_origin registry opn hlaw hargw hunion hconst _ Rs hcheck n htr (i₀ + 1) hpre hmem
      hfocus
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
  | In _ | Fr _ | KD _ | KU _ | K _ | ProtoFact _ _ => simp at hmemF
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
      | KD _ | K _ | In _ | Out _ | Fr _ | ProtoFact _ _ =>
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
    (opn : OpenTable Sig) {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym}
    (hlaw : ExposureLaw registry.theory opn) (hargw : ArgwiseExposure registry.theory argw opn)
    (hunion : UnionExposure registry.theory opn unions) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {collapse : Sig.FunSym → Bool} (hcol : CollapseLaw registry.theory collapse)
    {table : List (ExposureEntry Sig)} (htable : TableValid argw opn unions registry.rules table)
    (NR : GDetailedTrace Sig → Prop) :
    (graphSource registry collapse table).ExtendsOn registry NR :=
  GraphSource.extendsOn_of_goalCoversOn
    (graphSource_goalCoversOn registry opn hlaw hargw hunion hconst hpayload hwf hcol htable NR)

/-! ## Over a carrier of a certified theory with a layer of equations -/

/-- **The collapse law for the heads the analysis does not read as argument-wise**, over a carrier
of a certified theory `R` with a layer of equations `D`: at an argument-wise head by
`collapseLaw_argwise`, and at the head of a ground equation that `theoryOpen R D` closes at every
position (`verify`) because its normal form exposes no name (`argwiseExposure_groundArgwise`),
while a fresh name exposes itself.  So the table names the symbols of `R` and the heads of the
destructor equations, and no head of a ground equation. -/
theorem collapseLaw_groundArgwise (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R) :
    CollapseLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) fun f =>
      !groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f := by
  intro f hf args hfr
  have hg : groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f =
      true := by simpa using hf
  obtain ⟨n, hn⟩ : ∃ n, (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm
      (.func f args) = .fresh n := by
    revert hfr
    cases (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func f args) with
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  have hexp := argwiseExposure_groundArgwise R D hc hd f hg n args
  rw [hn, exposes_fresh_self] at hexp
  simp only [groundArgwise, Bool.or_eq_true, Bool.and_eq_true] at hg
  rcases hg with ha | ⟨-, hcl⟩
  · exact collapseLaw_argwise (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) f
      (by simp [ha]) args (by rw [hn]; trivial)
  · rw [exposes_func_closed (theoryOpen_of_theoryClosed R D hcl)] at hexp
    cases hexp

/-- **The exposure analysis as a graph source over every trace, for a carrier with the normal forms
of a certified theory `R` with a layer of equations `D`** (`theoryGraphSource`): the theory's
layer-atom law (`LayerAtomsClosed`) is the one law of the carrier it reads.  The carrier is
`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)` in what the source and its laws read of it,
its normal forms (`hN`) and the heads at which it is argument-wise (`hA`), so a carrier that differs
in another field has the source too, such as the one of a model without an equational builtin
(`GTheory.ofRTheoryCS`, which also records that it is structural).  The open table is
`theoryOpen R D`, the heads read as argument-wise are `groundArgwise`'s, the model has no union
symbol, and the steps that can log a name at the goal are the `coerce`s and the constructions of
the symbols at which a normal form can be a name (`collapseLaw_groundArgwise`), so the carrier may
collapse applications to names, as Diffie–Hellman's and xor's do.  The table is the analysis's at
some positions (`TableValid`), which a model checks with the positions computed
(`TableValid.of_entryValid`) or given (`TableValid.of_tableValidAt`). -/
theorem graphSource_extendsOn_theoryNorm (registry : GRuleRegistry Sig)
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hN : registry.theory.normTerm =
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm)
    (hA : registry.theory.argwise =
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : TableValid (groundArgwise R D registry.theory.argwise) (theoryOpen R D) []
      registry.rules table)
    (NR : GDetailedTrace Sig → Prop) :
    (theoryGraphSource registry R D table).ExtendsOn registry NR := by
  have hlaw : ExposureLaw registry.theory (theoryOpen R D) := by
    intro n f ts h
    rw [hN] at h ⊢
    exact exposureLaw_theoryOpen R D hc hd hR n f ts h
  have hargw : ArgwiseExposure registry.theory (groundArgwise R D registry.theory.argwise)
      (theoryOpen R D) := by
    intro f hf n args
    rw [hA] at hf
    rw [hN]
    exact argwiseExposure_groundArgwise R D hc hd f hf n args
  have hcol : CollapseLaw registry.theory
      fun f => !groundArgwise R D registry.theory.argwise f := by
    intro f hf args
    rw [hA] at hf
    rw [hN]
    exact collapseLaw_groundArgwise R D hc hd f hf args
  intro _ hv hn
  exact graphSource_extendsOn registry (theoryOpen R D) hlaw hargw (unionExposure_nil _ _)
    (fun c => registry.theory.atomsFixed.2 c) hpayload hwf hcol htable NR hv hn

/-- **The exposure analysis as a graph source over every trace, for a carrier of a certified
theory `R` with a layer of equations `D`** (`theoryGraphSource`), from the theory's layer-atom law
alone: `graphSource_extendsOn_theoryNorm` for the carrier
`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)` itself. -/
theorem graphSource_extendsOn_theoryOpen (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    (hpayload : registry.freshPayloadCheck = true) (hwf : registry.frFromFresh)
    {table : List (ExposureEntry Sig)}
    (htable : TableValid (groundArgwise R D registry.theory.argwise) (theoryOpen R D) []
      registry.rules table)
    (NR : GDetailedTrace Sig → Prop) :
    (theoryGraphSource registry R D table).ExtendsOn registry NR :=
  graphSource_extendsOn_theoryNorm registry R D hc hd (by rw [hT]) (by rw [hT]) hR hpayload hwf
    htable NR

end Tamalean.Core.Exposure
