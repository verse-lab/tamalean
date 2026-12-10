module

public import Tamalean.Core.Proof.Invariants.HeadExposureSound
public import Tamalean.Core.Proof.Sources.GraphSourceCasesSound
import Tamalean.Core.Proof.Invariants.ExposureCoverSound
import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Normalized.ConstraintLanguageSound

/-!
# Where a term headed by a protocol symbol can reach the attacker: the graph source

The certificate of `headGraphSource` over every trace (`headGraphSource_extendsOn`), by covering on
the goal's names, from the backward analysis (`head_origin`).  At a use, the goal's value is a
term `V = hd(us)`, since the carrier is argument-wise at `hd`, and the step at the goal's slot
logs `KU(V)`:

* that step is a rule's with an action `KU p` (`kuStep_origin`), which `headStep` keeps: a public
  or a fresh name, an application of another argument-wise symbol, or an application of no
  argument of another symbol (`HeadLaw`), is not `V` (`headStep_of_logs`);
* where the entry lists a construction by that rule, the case is that step alone
  (`goalStepCase_holds`);
* otherwise the step concludes `KU(V)` (`RegistryEvidence.kuConcluded`), which is then in the state
  after it, so the analysis finds the step of a site before it: a site of an output is of a rule
  that concludes no attacker knowledge, so its step is not the step at the goal; a site of a `KU`
  conclusion is a construction, whose rule is not the step's.  The case of the step and the site
  holds: the site's step is the witness, its parameters from `?k` up, and the equation says that
  `V` is the site's application (`witnessCase_holds`).

Over a carrier of a certified theory with a model's equations the law the analysis takes holds
from the theory's layer-atom law (`headLaw_withDestructors`), so the source is certified from it
alone (`headGraphSource_extendsOn_theoryOpen`).
-/

public section

namespace Tamalean.Core.HeadExposure

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker
open Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-- The goal's metavariables are below its arity. -/
theorem lt_of_mem_metas_headGoalTerm {hd : Sig.FunSym} {k : Nat} {x : TermMetaId}
    (hx : x ∈ (headGoalTerm hd k).metas) : x.val < k := by
  simp only [headGoalTerm, GTermPattern.metas_func, List.mem_flatMap, List.mem_map,
    List.mem_range] at hx
  obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
  simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hx
  subst hx
  exact hi

/-- The goal's value reads only the values of its metavariables. -/
theorem normTerm_headGoalTerm_congr (T : GTheory Sig) {hd : Sig.FunSym} {k : Nat}
    {tv₁ tv₂ : Sig.TermValuation} (h : ∀ x : TermMetaId, x.val < k → tv₁ x = tv₂ x) :
    T.normTerm ((headGoalTerm hd k).eval tv₁) = T.normTerm ((headGoalTerm hd k).eval tv₂) :=
  normTerm_eval_congr T _ fun x hx => by rw [h x (lt_of_mem_metas_headGoalTerm hx)]

/-- **The step at the goal is one `headStep` keeps**: a step whose action `KU p` logs `hd(us)`. -/
theorem headStep_of_logs (registry : GRuleRegistry Sig) (hconst : ConstsFixed registry.theory)
    {opn : OpenTable Sig} {hd : Sig.FunSym}
    (hlaw : HeadLaw registry.theory registry.theory.argwise opn hd)
    (hpayload : registry.freshPayloadCheck = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length)
    (hT : (dt[i]'hi).theory = registry.theory) (hside : (dt[i]'hi).sideConditionsHold)
    {us : List Sig.GTerm} {p : Sig.GTermPattern}
    (hv : registry.theory.normTerm (p.eval (dt[i]'hi).valuation) = .func hd us) :
    headStep registry.theory.argwise hd (dt[i]'hi).lawfulRule p = true := by
  cases p with
  | metaVar x =>
      rw [GTermPattern.eval_metaVar] at hv
      have hsc : ∀ c, c ∈ (dt[i]'hi).lawfulRule.rule.sideConditions →
          c = GTermCondition.isConst (.metaVar x) ∨ c = GTermCondition.isFresh (.metaVar x) →
            False := by
        intro c hc hcx
        have h := hside _ hc
        rw [hT] at h
        rcases hcx with rfl | rfl <;>
          simp [GTermCondition.evalT, GTermPattern.eval_metaVar, hv, GTerm.IsConst,
            GTerm.IsFresh] at h
      have hfr : GFactPattern.Fr (.metaVar x) ∉ (dt[i]'hi).lawfulRule.rule.premises := by
        intro hFr
        obtain ⟨_, hsteps⟩ := htr
        obtain ⟨sBefore, _, hbefore, htrans⟩ := hsteps.decompose hi
        have hprem : GFact.Fr (GTerm.func hd us) ∈ (dt[i]'hi).premise := by
          refine GStep.mem_premise.mpr ⟨_, hFr, ?_⟩
          rw [hT, evalT_Fr, GTermPattern.eval_metaVar, hv]
        have := reachable_Fr_isFresh registry hpayload hbefore (htrans.premise_avail _ hprem)
        simp [GTerm.IsFresh] at this
      simp only [headStep, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨⟨fun hc => hsc _ hc (.inl rfl), fun hc => hsc _ hc (.inr rfl)⟩, hfr⟩
  | func g ps =>
      simp only [headStep, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      by_cases hg : g = hd
      · exact .inl hg
      right
      refine ⟨?_, ?_⟩
      · cases ha : registry.theory.argwise g with
        | false => rfl
        | true =>
            rw [GTermPattern.eval_func, registry.theory.argwise_sound g ha] at hv
            exact absurd (by injection hv) hg
      · -- an application of no argument exposes nothing but itself (`HeadLaw`)
        intro hnil
        subst hnil
        rw [GTermPattern.eval_func] at hv
        rcases hlaw us g [] (by rw [List.map_nil] at hv; rw [hv]; exact hexposes_self _ _ _)
          with ⟨hg', -⟩ | ⟨j, t, ht, -⟩
        · exact hg hg'
        · simp at ht
  | fresh n =>
      exfalso
      rw [GTermPattern.eval_fresh, registry.theory.atomsFixed.1 n] at hv
      cases hv
  | const c =>
      exfalso
      rw [GTermPattern.eval_const, hconst] at hv
      cases hv

/-- **A site of an output is of a rule that concludes no attacker knowledge**, by the cover
check. -/
theorem noKnowledge_of_site {argw : Sig.FunSym → Bool} {opn : OpenTable Sig} {hd : Sig.FunSym}
    {P : List (Sig.FactSym × Nat)} {rules : List (GLawfulProtocolRule Sig)}
    (hcheck : hcoverCheck argw opn hd P rules = true) {R : GLawfulProtocolRule Sig}
    {s : HeadSite Sig} (hs : (R, s) ∈ hterminalSites argw opn hd P rules)
    (hku : ∀ q, s ≠ .ku q) : noKnowledge R = true := by
  simp only [hterminalSites, List.mem_flatMap] at hs
  obtain ⟨R', hR', F, hF, hmem⟩ := hs
  have hRF := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck R' hR') F hF)
  cases F with
  | In _ | Fr _ | KD _ | ProtoFact _ _ => simp at hmem
  | KU q =>
      simp only [List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨q', -, -, rfl⟩ := hmem
      exact absurd rfl (hku q')
  | Out q =>
      have hq := hRF q (by simp [focusArgs])
      simp only [Bool.and_eq_true, List.all_eq_true] at hq
      rcases List.mem_append.mp hmem with hmem | hmem
      · simp only [List.mem_filterMap] at hmem
        obtain ⟨m, hm, hsm⟩ := hmem
        split at hsm
        · rename_i hk
          simp only [Option.some.injEq, Prod.mk.injEq] at hsm
          obtain ⟨rfl, -⟩ := hsm
          have := hq.1.2 m hm
          simp [hk, isOut] at this
          exact this
        · cases hsm
      · simp only [List.mem_map, Prod.mk.injEq] at hmem
        obtain ⟨q', hq', rfl, -⟩ := hmem
        have hne : (headSites argw opn hd q).isEmpty = false := by
          cases h : headSites argw opn hd q with
          | nil => rw [h] at hq'; cases hq'
          | cons _ _ => rfl
        have := hq.2
        simp [hne, isOut, isKU] at this
        exact this

/-- **The analysis as a graph source covers its goal on the goal's names**, over every trace.
See the module's introduction for the argument. -/
theorem headGraphSource_goalCoversOn (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (opn : OpenTable Sig) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) {e : HeadEntry Sig}
    (hlaw : HeadLaw registry.theory registry.theory.argwise opn e.head)
    (hvalid : headEntryValid registry.theory.argwise opn registry.rules e = true)
    (NR : GDetailedTrace Sig → Prop) :
    (headGraphSource registry e).GoalCoversOn registry NR := by
  intro dt hv _ π hπ ctx u cs hcs tv iv henv hgoal
  have htr := hv.1
  simp only [headGraphSource, headGraphCases] at hcs
  split at hcs
  · cases hcs
  rename_i hkc
  have hkc' : E.kuConcluded = true := by simpa using hkc
  simp only [Option.some.injEq] at hcs
  subst hcs
  simp only [headEntryValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  obtain ⟨⟨⟨hhd, hcheck⟩, hsites⟩, hscoped⟩ := hvalid
  set k := e.arity with hk
  set goal := headGoalTerm e.head k with hgoaldef
  set tvU : Sig.TermValuation := fun m => (u.termOf m).eval tv with htvU
  -- the goal's value, an application of `hd`
  obtain ⟨us, hV⟩ : ∃ us, registry.theory.normTerm (goal.eval tvU) = .func e.head us := by
    rw [hgoaldef, headGoalTerm, GTermPattern.eval_func, registry.theory.argwise_sound _ hhd]
    exact ⟨_, rfl⟩
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  change dt.actionAtIdx (GAction.KU (registry.theory.normTerm (goal.eval tvU)))
    (iv (u.slotOf ⟨0⟩)) at hobs
  rw [hV] at hobs
  obtain ⟨hi₀, hrule₀, hside₀, hT₀, p₀, hp₀, hv₀⟩ := kuStep_origin htr hobs
  set i₀ := iv (u.slotOf ⟨0⟩) with hi₀def
  set R₀ := (dt[i₀]'hi₀).lawfulRule with hR₀
  set ρ₀ := (dt[i₀]'hi₀).valuation with hρ₀
  have hkeep : headStep registry.theory.argwise e.head R₀ p₀ = true :=
    headStep_of_logs registry hconst hlaw hpayload htr hi₀ hT₀ hside₀ hv₀
  have hstep : (R₀, p₀) ∈ goalSteps registry (headStep registry.theory.argwise e.head) := by
    simp only [goalSteps, List.mem_flatMap, List.mem_filterMap]
    exact ⟨R₀, hrule₀, .KU p₀, hp₀, by simp [hkeep]⟩
  -- the goal's names and slot, in any case
  have hmetas : ∀ x : TermMetaId, x.val < ctxTermCeil (kuGoal goal) → x.val < k :=
    fun x hx => lt_of_lt_ctxTermCeil_kuGoal (fun m hm => lt_of_mem_metas_headGoalTerm hm) hx
  cases hcon : e.constructs R₀ with
  | true =>
      -- the step at the goal is a construction the entry lists: the step alone
      let tv' : Sig.TermValuation := fun x => if x.val < k then tvU x else ρ₀ ⟨x.val - k⟩
      obtain ⟨iv', hiv', hgs⟩ := goalStepCase_holds (q := goal) (p := p₀) (R := R₀) (off := k)
        (base := 1) (tv := tv') (iv := fun x => iv (u.slotOf x)) registry htr hπ (by decide) hi₀
        rfl rfl hT₀ hside₀ hp₀
        (by
          rw [hv₀, ← hV]
          exact normTerm_headGoalTerm_congr _ fun x hx => by simp [tv', hx])
        (by
          intro x _
          simp only [tv']
          have h1 : ¬ (k + x.val < k) := by omega
          simp only [h1, ↓reduceIte, Nat.add_sub_cancel_left]
          rfl)
      refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hstep, by simp [hcon]⟩), tv',
        iv', ?_, ?_, hgs⟩
      · intro x hx
        simp [tv', hmetas x hx, tvU]
      · intro x hx
        have : x = ⟨0⟩ := eq_of_lt_ctxSlotCeil_kuGoal hx
        subst this
        exact hiv' ⟨0⟩ (by decide)
  | false =>
  -- the step concludes `KU(V)`, which is in the state after it
  have hconcl : GFact.KU (.func e.head us) ∈ (dt[i₀]'hi₀).conclusion := by
    have hk' := E.kuConcluded_sound hkc' _ hrule₀ p₀ hp₀
    refine GStep.mem_conclusion.mpr ⟨.KU p₀, hk', ?_⟩
    rw [hT₀, evalT_KU, hv₀]
  obtain ⟨sAfter, hpre, hmem⟩ := avail_after htr hi₀ hconcl
  -- the backward analysis: the step of a site before the step at the goal
  have hfocus : HFocused opn (e.clean)
      (.func e.head us) (GFact.KU (.func e.head us)) :=
    ⟨.func e.head us, by simp [focusTerms], hexposes_self opn _ _⟩
  obtain ⟨pt, hpt, hptlt, ⟨⟨R, s⟩, hsite, hrule, hval⟩, hstrict⟩ :=
    head_origin registry opn hlaw hconst hpayload _ hcheck us htr (i₀ + 1) hpre hmem hfocus
  simp only at hrule hval
  have hthy := registry.step_theory htr hpt
  have hsidept : (dt[pt]'hpt).sideConditionsHold := by
    obtain ⟨_, hsteps⟩ := htr
    obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hpt
    cases htrans
    assumption
  have hsiteE : (R, s) ∈ e.sites := by rw [hsites]; exact hsite
  have hptlt' : pt < i₀ := by
    rcases hstrict with h | h
    · omega
    · by_contra hge
      have hpteq : pt = i₀ := by omega
      subst hpteq
      cases s with
      | ku q =>
          -- a construction the entry lists, by the step's own rule
          have : e.constructs R₀ = true := by
            simp only [HeadEntry.constructs, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨(R, .ku q), hsiteE, hrule.symm, rfl⟩
          rw [hcon] at this
          cases this
      | mvar _ | out _ =>
          have hnok := noKnowledge_of_site hcheck hsite (by intro q h; cases h)
          obtain ⟨F', hF', hF'eq⟩ := GStep.mem_conclusion.mp h
          rw [hrule] at hF'
          have := List.all_eq_true.mp hnok F' hF'
          cases F' with
          | KU _ => simp at this
          | KD _ | In _ | Out _ | Fr _ | ProtoFact _ _ =>
              rw [hthy] at hF'eq
              simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
                GFactPattern.eval] at hF'eq
  -- the valuation: the use's terms below `k`, the site's values from `?k`, the step's from `?c0`
  set c0 := k + Node.paramCeil R with hc0
  set ρ := (dt[pt]'hpt).valuation with hρ
  let tv' : Sig.TermValuation := fun x =>
    if x.val < k then tvU x else if x.val < c0 then ρ ⟨x.val - k⟩ else ρ₀ ⟨x.val - c0⟩
  have htvw : ∀ x : TermMetaId, x.val < Node.paramCeil R → tv' ⟨k + x.val⟩ = ρ x := by
    intro x hx
    simp only [tv']
    have h1 : ¬ (k + x.val < k) := by omega
    have h2 : k + x.val < c0 := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  have hgoalV : registry.theory.normTerm (goal.eval tv') = .func e.head us := by
    rw [← hV]
    exact normTerm_headGoalTerm_congr _ fun x hx => by simp [tv', hx]
  have hnames : ∀ x : TermMetaId, x.val < ctxTermCeil (kuGoal goal) → tv' x = tvU x := by
    intro x hx
    simp [tv', hmetas x hx]
  -- the witness at `#1`: the site's step, its premises exploited from `#2`
  let iv₀ : TimeValuation := fun x => if x.val = 0 then i₀ else pt
  obtain ⟨iv₁, hiv₁, hwit⟩ := witnessCase_holds (θ := headWitnessSubst k) (s := ⟨1⟩)
    (base := 2) (tv := tv') (iv := iv₀) registry htr hπ (by decide) (by decide) hpt
    (by simp [iv₀]) (by simp [iv₀]; exact hptlt') hrule hthy hsidept (by
      intro x hx
      simp only [headWitnessSubst, GTermPattern.eval_metaVar]
      rw [htvw x (Node.lt_paramCeil hx)])
  -- the equation: the goal's value is the site's application
  have heqs : ∀ (iv' : TimeValuation), ∀ d ∈ headSiteEquations k goal s,
      d.holds registry dt tv' iv' π := by
    intro iv' d hd
    have hsc := hscoped (R, s) hsiteE
    cases s with
    | mvar _ => simp [headSiteEquations] at hd
    | out q | ku q =>
        simp only [headSiteEquations, List.mem_singleton] at hd
        subst hd
        rw [eqTerm_holds_iff, hgoalV, GTermPattern.eval_subst, ← hval]
        refine (normTerm_eval_congr _ q fun x hx => ?_).symm
        have hxp : x ∈ R.rule.params := by simpa [HeadSite.metas] using hsc x hx
        simp only [headWitnessSubst, GTermPattern.eval_metaVar]
        rw [htvw x (Node.lt_paramCeil hxp)]
  have hwitness : ∀ d ∈ headWitness registry e (R, s), d.holds registry dt tv' iv₁ π := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hwit d hd
    · exact heqs iv₁ d hd
  cases hku : s.isKU with
  | true =>
      -- a construction before the goal: its witness alone
      refine ⟨headWitness registry e (R, s), List.mem_append_right _ (List.mem_map.mpr
        ⟨(R, s), List.mem_filter.mpr ⟨hsiteE, hku⟩, rfl⟩), tv', iv₁, hnames, ?_, hwitness⟩
      intro x hx
      have : x = ⟨0⟩ := eq_of_lt_ctxSlotCeil_kuGoal hx
      subst this
      rw [hiv₁ ⟨0⟩ (by decide)]
      simp [iv₀, hi₀def]
  | false =>
  -- the step at the goal, `#0`: its parameters from `?c0`, its premises exploited above the
  -- witness's
  obtain ⟨iv₂, hiv₂, hgs⟩ := goalStepCase_holds (q := goal) (p := p₀) (R := R₀) (off := c0)
    (base := 2 + 2 * R.rule.premises.length) (tv := tv') (iv := iv₁) registry htr hπ (by omega)
    hi₀ (by rw [hiv₁ ⟨0⟩ (by decide)]; simp [iv₀]) rfl hT₀ hside₀ hp₀
    (by rw [hv₀, hgoalV])
    (by
      intro x _
      simp only [tv']
      have h1 : ¬ (c0 + x.val < k) := by omega
      have h2 : ¬ (c0 + x.val < c0) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl)
  refine ⟨headSiteCase registry e (R₀, p₀) (R, s), List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_, hstep, by
      simp only [hcon]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hsiteE, by simp [hku]⟩)⟩),
    tv', iv₂, hnames, ?_, ?_⟩
  · intro x hx
    have : x = ⟨0⟩ := eq_of_lt_ctxSlotCeil_kuGoal hx
    subst this
    rw [hiv₂ ⟨0⟩ (by dsimp only; omega), hiv₁ ⟨0⟩ (by decide)]
    simp [iv₀, hi₀def]
  · intro d hd
    simp only [headSiteCase, headWitness, List.mem_append] at hd
    rcases hd with hd | hd | hd
    · exact hgs d hd
    · -- the witness's constraints are below the step's exploitation
      refine (Constraint.holds_congr_iv registry dt tv' d fun x hx => ?_).mpr (hwit d hd)
      apply hiv₂
      rcases witnessCase_slot registry hd hx with rfl | rfl | ⟨-, h⟩
      · dsimp only; omega
      · dsimp only; omega
      · exact h
    · exact heqs iv₂ d hd

/-- **The certificate of the analysis as a graph source**, over every trace
(`GraphSource.ExtendsOn`), from its covering on the goal's names. -/
theorem headGraphSource_extendsOn (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (opn : OpenTable Sig) (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) {e : HeadEntry Sig}
    (hlaw : HeadLaw registry.theory registry.theory.argwise opn e.head)
    (hvalid : headEntryValid registry.theory.argwise opn registry.rules e = true)
    (NR : GDetailedTrace Sig → Prop) :
    (headGraphSource registry e).ExtendsOn registry NR :=
  GraphSource.extendsOn_of_goalCoversOn
    (headGraphSource_goalCoversOn registry opn hconst hpayload hlaw hvalid NR)

/-- **The analysis as a graph source over every trace, for a carrier of a certified theory `R`
with a layer of equations `D`**: the theory's layer-atom law (`LayerAtomsClosed`) is the one law
of the carrier it reads (`headLaw_withDestructors`), with the open table `theoryOpen R D`.  The
entry is the analysis's, which `hvalid` checks; it says in particular that the carrier is
argument-wise at the entry's symbol. -/
theorem headGraphSource_extendsOn_theoryOpen (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    (hpayload : registry.freshPayloadCheck = true) {e : HeadEntry Sig}
    (hvalid : headEntryValid registry.theory.argwise (theoryOpen R D) registry.rules e = true)
    (NR : GDetailedTrace Sig → Prop) :
    (headGraphSource registry e).ExtendsOn registry NR := by
  have hhd : registry.theory.argwise e.head = true := by
    simp only [headEntryValid, Bool.and_eq_true] at hvalid
    exact hvalid.1.1.1
  have hlaw : HeadLaw registry.theory registry.theory.argwise (theoryOpen R D) e.head := by
    rw [hT] at hhd ⊢
    exact headLaw_withDestructors R D hc hd hR hhd
  intro _ hv hn
  exact headGraphSource_extendsOn registry (theoryOpen R D)
    (fun c => registry.theory.atomsFixed.2 c) hpayload hlaw hvalid NR hv hn

end Tamalean.Core.HeadExposure
