module

public import Tamalean.Metatheory.Proof.Invariants.ExposureCoverSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Metatheory.Proof.Sources.GraphSourceCasesSound
import Tamalean.Metatheory.Proof.Sources.FreshSafeOnConstructorsSound
public import Tamalean.Metatheory.Proof.Checker.RedundancyNormal
public import Tamalean.Engine.Proof.Invariants.ExposureCover
public import Tamalean.Engine.Proof.Sources.FreshSafeOnConstructors
import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Proof.Sources.AtomicSourcesSound
public import Tamalean.Metatheory.Proof.Invariants.TheoryExposureSound
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Metatheory.Theory.LayerAtomsSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Normalized.ConstraintLanguageSound

/-!
# The exposure analysis as graph sources: the proof

The certificates over every trace of the analysis as a graph source of names (`graphSource`,
`graphSource_extendsOn`) and of the terms headed by a protocol symbol (`headGraphSource`,
`headGraphSource_extendsOn`), from one covering lemma for an entry (`entryCases_cover`) over the
backward analysis (`exposure_origin`).  Where the goal's value `V` is a value of the entry's target
and the step at the goal's slot logs `KU(V)`:

* that step is a rule's with an action `KU p` (`kuStep_origin`), which `targetStep` keeps
  (`targetStep_of_logs`): a public name is no target's value, a fresh name other than the target's
  exposes nothing, an application of a symbol the collapse law leaves out is an application of the
  target's head (`CollapseAt`), and one of no argument exposes nothing but itself (`Law`);
* where the entry lists a construction by that rule, the case is that step alone
  (`goalStepCase_holds`);
* otherwise the step concludes `KU(V)` (`RegistryEvidence.kuConcluded`), which is then in the
  state after it, so the analysis finds the step of a site before it: a site of an output is of a
  rule that concludes no attacker knowledge, so its step is not the step at the goal; a site of a
  `KU` conclusion is a construction, whose rule is not the step's.  The case of the step and the
  site holds: the site's step is the witness, its parameters from `?k` up, the goal's value at the
  site where the rule pins it fresh, and the equation that `V` is the site's application, for an
  application site (`witnessCase_holds`).

What each source adds is how it finds `V` and that the fresh names other than the target's expose
nothing.  The source of names reads `V` off the context, which pins `?0` as a name `~n` that an
honest rule `Rs` consumed, and fresh-name uniqueness hides the names of the other rules' `Fr`
premises (`freshOthersHidden_name`).  The source of a symbol `f` at which the carrier is
argument-wise reads `V = f(us)` off the goal `f(?0, …, ?k-1)`, and a fresh name is no application
(`freshOthersHidden_head`).

The collapse law holds of every constructor of a carrier without a collapsing law
(`collapseLaw_of_freshSafeOnConstructors`), and of every symbol at which a carrier is argument-wise
(`collapseLaw_argwise`), whatever it collapses elsewhere.  The code is in `ExposureCover.lean`.

## Over a carrier that collapses applications to names

A carrier made of a certified theory and a model's equations
(`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)`) needs one law for the sources: the
theory's layer-atom law (`LayerAtomsClosed`), which gives the law at every name and every
application of a symbol at which the carrier is argument-wise for the open table `theoryOpen R D`
(`law_withDestructors`), and the collapse law at them (`collapseAt_groundArgwise`).  So over
Diffie–Hellman, whose `inv(inv(~n)) = ~n` breaks `GTheory.FreshSafeOnConstructors`, and over xor,
the sources (`theoryGraphSource`, `theoryHeadSources`) are certified over every trace with no law
of the model's carrier of its own (`graphSource_extendsOn_theoryNorm`,
`headGraphSources_extendsOn_theoryNorm`); a long-term key behind `pk(·)` has one terminal site, the
rule that outputs it, and a signature `sign(m, k)` the rules that output one and the attacker's
construction.  The certificates read of the carrier only its normal forms and the heads at which it
is argument-wise, so they also cover the carrier of a model without an equational builtin
(`GTheory.ofRTheoryCS` over the empty theory), which records besides that it is structural.  The
frontend registers the sources for every model over such a theory
(`Frontend.emitTheoryExposureSource`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-! ## The goal -/

/-- The goal's metavariables are below the target's arity. -/
theorem lt_of_mem_metas_goalTerm {tgt : Target Sig} {x : TermMetaId}
    (hx : x ∈ tgt.goalTerm.metas) : x.val < tgt.arity := by
  cases tgt with
  | name _ =>
      simp only [Target.goalTerm, GTermPattern.metas_metaVar, List.mem_singleton] at hx
      subst hx
      simp [Target.arity]
  | head f =>
      simp only [Target.goalTerm, headGoalTerm, GTermPattern.metas_func, List.mem_flatMap,
        List.mem_map, List.mem_range] at hx
      obtain ⟨_, ⟨i, hi, rfl⟩, hx⟩ := hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hx
      subst hx
      exact hi

/-- The goal's value reads only the values of its metavariables. -/
theorem normTerm_goalTerm_congr (T : GTheory Sig) {tgt : Target Sig}
    {tv₁ tv₂ : Sig.TermValuation} (h : ∀ x : TermMetaId, x.val < tgt.arity → tv₁ x = tv₂ x) :
    T.normTerm (tgt.goalTerm.eval tv₁) = T.normTerm (tgt.goalTerm.eval tv₂) :=
  normTerm_eval_congr T _ fun x hx => by rw [h x (lt_of_mem_metas_goalTerm hx)]

/-! ## The step at the goal -/

/-- **The step at the goal is one `targetStep` keeps**: a step whose action `KU p` logs a value
`V` of the target. -/
theorem targetStep_of_logs (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (opn : OpenTable Sig)
    {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym} {V : Sig.GTerm}
    (hlaw : Law registry.theory argw opn unions V) (hconst : ConstsFixed registry.theory)
    {collapse : Sig.FunSym → Bool} (hcol : CollapseAt registry.theory collapse V)
    {tgt : Target Sig} (hV : tgt.Valued V) {dt : GDetailedTrace Sig} {i : Nat}
    (hi : i < dt.length) (hT : (dt[i]'hi).theory = registry.theory)
    (hside : (dt[i]'hi).sideConditionsHold)
    (hhide : ∀ m, tgt.freshOther (dt[i]'hi).lawfulRule m = true →
      exposes opn V (registry.theory.normTerm ((dt[i]'hi).valuation m)) = false)
    {p : Sig.GTermPattern} (hv : registry.theory.normTerm (p.eval (dt[i]'hi).valuation) = V) :
    targetStep collapse tgt (dt[i]'hi).lawfulRule p = true := by
  cases p with
  | metaVar x =>
      rw [GTermPattern.eval_metaVar] at hv
      -- a public name is no target's value
      have hc : GTermCondition.isConst (.metaVar x) ∉ (dt[i]'hi).lawfulRule.rule.sideConditions :=
        fun hc => by
          have h := hside _ hc
          rw [hT] at h
          simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at h
          exact hV.ne_of_isConst h hv
      -- a fresh name other than the target's exposes nothing
      have hfr : tgt.freshOther (dt[i]'hi).lawfulRule x = false := by
        cases h : tgt.freshOther (dt[i]'hi).lawfulRule x with
        | false => rfl
        | true =>
            have := hhide x h
            rw [hv, exposes_self] at this
            cases this
      simp [targetStep, hc, hfr]
  | func f ps =>
      simp only [targetStep, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      rw [GTermPattern.eval_func] at hv
      cases hc : collapse f with
      | false =>
          -- an application of a symbol the collapse law leaves out: of the target's head
          obtain ⟨us, hus⟩ := hcol f hc _ hv
          exact .inl (hV.head hus)
      | true =>
          by_cases hps : ps = []
          · -- an application of no argument exposes nothing but itself
            subst hps
            rcases hlaw.exposure f [] (by rw [List.map_nil] at hv; rw [hv]; exact exposes_self _ _)
              with ⟨us, hus, -⟩ | ⟨j, t, ht, -⟩
            · exact .inl (hV.head hus)
            · simp at ht
          · exact .inr ⟨rfl, hps⟩
  | fresh n =>
      rw [GTermPattern.eval_fresh, registry.theory.atomsFixed.1 n] at hv
      cases tgt with
      | name _ => rfl
      | head _ => obtain ⟨us, rfl⟩ := hV; cases hv
  | const c =>
      exfalso
      rw [GTermPattern.eval_const, hconst] at hv
      exact hV.ne_of_isConst (u := .const c) trivial hv

/-- **The step at the goal is among the steps the cases take**. -/
theorem mem_goalSteps_target {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {collapse : Sig.FunSym → Bool}
    {tgt : Target Sig} {R : GLawfulProtocolRule Sig} {p : Sig.GTermPattern}
    (hR : R ∈ registry.rules) (hp : GActionPattern.KU p ∈ R.rule.actions)
    (hkeep : targetStep collapse tgt R p = true) :
    (R, p) ∈ goalSteps registry (targetStep collapse tgt) := by
  simp only [goalSteps, List.mem_flatMap, List.mem_filterMap]
  exact ⟨R, hR, .KU p, hp, by simp [hkeep]⟩

/-! ## The sites of an entry -/

/-- **A site of an output is of a rule that concludes no attacker knowledge**, by the cover
check. -/
theorem noKnowledge_of_site {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {P : List (Sig.FactSym × Nat)} {tgt : Target Sig}
    {rules : List (GLawfulProtocolRule Sig)}
    (hcheck : coverCheck argw opn unions P tgt rules = true) {R : GLawfulProtocolRule Sig}
    {s : Site Sig} (hs : (R, s) ∈ terminalSites argw opn unions P tgt rules)
    (hku : s.isKU = false) : noKnowledge R = true := by
  simp only [terminalSites, List.mem_flatMap] at hs
  obtain ⟨R', hR', F, hF, hmem⟩ := hs
  have hRF := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcheck R' hR') F hF)
  cases F with
  | In _ | Fr _ | KD _ | K _ | ProtoFact _ _ => simp at hmem
  | KU q =>
      simp only [List.mem_map, Prod.mk.injEq] at hmem
      obtain ⟨q', -, -, rfl⟩ := hmem
      simp [Site.isKU] at hku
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
        have hne : (appSites argw opn tgt q).isEmpty = false := by
          cases h : appSites argw opn tgt q with
          | nil => rw [h] at hq'; cases hq'
          | cons _ _ => rfl
        have := hq.2
        simp [hne, isOut, isKU] at this
        exact this

/-- **The metavariables of an application site are its rule's parameters.** -/
theorem metas_params_of_site {argw : Sig.FunSym → Bool} {opn : OpenTable Sig}
    {unions : List Sig.FunSym} {P : List (Sig.FactSym × Nat)} {tgt : Target Sig}
    {rules : List (GLawfulProtocolRule Sig)} {R : GLawfulProtocolRule Sig}
    {q : Sig.GTermPattern} {x : TermMetaId}
    (hs : (R, Site.out q) ∈ terminalSites argw opn unions P tgt rules ∨
      (R, Site.ku q) ∈ terminalSites argw opn unions P tgt rules)
    (hx : x ∈ q.metas) : x ∈ R.rule.params := by
  have key : ∀ F ∈ R.rule.conclusions, ∀ q0, F.metas = q0.metas →
      q ∈ appSites argw opn tgt q0 → x ∈ R.rule.params := by
    intro F hF q0 hmeta hq
    obtain ⟨hd, -, hq⟩ := mem_appSites.mp hq
    refine Node.mem_params_of_conclusion (n := ⟨R, []⟩) hF x ?_
    rw [hmeta]
    exact metas_subset_of_mem_headSites q0 hq x hx
  rcases hs with hs | hs
  · simp only [terminalSites, List.mem_flatMap] at hs
    obtain ⟨R', -, F, hF, hmem⟩ := hs
    cases F with
    | In _ | Fr _ | KD _ | K _ | KU _ | ProtoFact _ _ => simp at hmem
    | Out q0 =>
        simp only [List.mem_append, List.mem_filterMap, List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨m, -, hsm⟩ | ⟨q', hq', rfl, h⟩
        · split at hsm <;> simp at hsm
        · cases h
          exact key _ hF q0 rfl hq'
  · simp only [terminalSites, List.mem_flatMap] at hs
    obtain ⟨R', -, F, hF, hmem⟩ := hs
    cases F with
    | In _ | Fr _ | KD _ | K _ | ProtoFact _ _ => simp at hmem
    | KU q0 =>
        simp only [List.mem_map, Prod.mk.injEq] at hmem
        obtain ⟨q', hq', rfl, h⟩ := hmem
        cases h
        exact key _ hF q0 rfl hq'
    | Out q0 =>
        simp only [List.mem_append, List.mem_filterMap, List.mem_map, Prod.mk.injEq] at hmem
        rcases hmem with ⟨m, -, hsm⟩ | ⟨q', -, -, h⟩
        · split at hsm <;> simp at hsm
        · cases h

/-! ## The cases of an entry -/

/-- **The cases of an entry cover a use**: where the goal's value `V` is a value of the entry's
target, the law and the collapse law hold at it, the fresh names other than the target's expose
nothing, and some step logs `KU(V)` at `i₀`, a case of the entry holds under valuations that agree
with the goal's below the target's arity and put `#0` at `i₀`.  See the module's introduction for
the argument. -/
theorem entryCases_cover (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (opn : OpenTable Sig) {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym}
    {collapse : Sig.FunSym → Bool} (hkc : E.kuConcluded = true)
    (hconst : ConstsFixed registry.theory) {e : ExposureEntry Sig}
    {P : List (Sig.FactSym × Nat)}
    (hcheck : coverCheck argw opn unions P e.target registry.rules = true)
    (hsites : e.sites = terminalSites argw opn unions P e.target registry.rules)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π) {V : Sig.GTerm}
    (hV : e.target.Valued V)
    (hlaw : Law registry.theory argw opn unions V) (hcol : CollapseAt registry.theory collapse V)
    (hhide : FreshOthersHidden registry.theory opn e.target V dt) {tvU : Sig.TermValuation}
    (hgoalV : registry.theory.normTerm (e.target.goalTerm.eval tvU) = V) {i₀ : Nat}
    (hobs : dt.actionAtIdx (GAction.KU V) i₀) :
    ∃ c ∈ entryCases registry collapse e, ∃ (tv' : Sig.TermValuation) (iv' : TimeValuation),
      (∀ x : TermMetaId, x.val < e.target.arity → tv' x = tvU x) ∧ iv' ⟨0⟩ = i₀ ∧
        ∀ d ∈ c, d.holds registry dt tv' iv' π := by
  obtain ⟨hi₀, hrule₀, hside₀, hT₀, p₀, hp₀, hv₀⟩ := kuStep_origin htr hobs
  set k := e.target.arity with hk
  set goal := e.target.goalTerm with hgoaldef
  set R₀ := (dt[i₀]'hi₀).lawfulRule with hR₀
  set ρ₀ := (dt[i₀]'hi₀).valuation with hρ₀
  have hkeep : targetStep collapse e.target R₀ p₀ = true :=
    targetStep_of_logs registry opn hlaw hconst hcol hV hi₀ hT₀ hside₀ (hhide i₀ hi₀) hv₀
  have hstep := mem_goalSteps_target hrule₀ hp₀ hkeep
  have hcongr : ∀ tv' : Sig.TermValuation, (∀ x : TermMetaId, x.val < k → tv' x = tvU x) →
      registry.theory.normTerm (goal.eval tv') = V := fun tv' h => by
    rw [← hgoalV]
    exact normTerm_goalTerm_congr _ h
  cases hcon : e.constructs R₀ with
  | true =>
      -- the step at the goal is a construction the entry lists: the step alone
      let tv' : Sig.TermValuation := fun x => if x.val < k then tvU x else ρ₀ ⟨x.val - k⟩
      obtain ⟨iv', hiv', hgs⟩ := goalStepCase_holds (q := goal) (p := p₀) (R := R₀) (off := k)
        (base := 1) (tv := tv') (iv := fun _ => i₀) registry htr hπ (by decide) hi₀
        rfl rfl hT₀ hside₀ hp₀
        (by rw [hv₀, hcongr tv' fun x hx => by simp [tv', hx]])
        (by
          intro x _
          simp only [tv']
          have h1 : ¬ (k + x.val < k) := by omega
          simp only [h1, ↓reduceIte, Nat.add_sub_cancel_left]
          rfl)
      refine ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hstep, by
        simp only [hcon, ↓reduceIte]
        exact List.mem_singleton_self _⟩), tv', iv', fun x hx => by simp [tv', hx],
        hiv' ⟨0⟩ (by decide), hgs⟩
  | false =>
  -- the step concludes `KU(V)`, which is in the state after it
  have hconcl : GFact.KU V ∈ (dt[i₀]'hi₀).conclusion := by
    have hk' := E.kuConcluded_sound hkc _ hrule₀ p₀ hp₀
    refine GStep.mem_conclusion.mpr ⟨.KU p₀, hk', ?_⟩
    rw [hT₀, evalT_KU, hv₀]
  obtain ⟨sAfter, hpre, hmem⟩ := avail_after htr hi₀ hconcl
  -- the backward analysis: the step of a site before the step at the goal
  have hfocus : Focused opn P V (GFact.KU V) := ⟨V, by simp [focusTerms], exposes_self opn V⟩
  obtain ⟨pt, hpt, hptlt, ⟨⟨R, s⟩, hsite, hrule, hval⟩, hstrict⟩ :=
    exposure_origin registry opn hlaw hconst P hV hcheck htr hhide (i₀ + 1) hpre hmem hfocus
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
      cases hku : s.isKU with
      | true =>
          -- a construction the entry lists, by the step's own rule
          have : e.constructs R₀ = true := by
            simp only [ExposureEntry.constructs, List.any_eq_true, Bool.and_eq_true,
              decide_eq_true_eq]
            exact ⟨(R, s), hsiteE, hku, hrule.symm⟩
          rw [hcon] at this
          cases this
      | false =>
          have hnok := noKnowledge_of_site hcheck hsite hku
          obtain ⟨F', hF', hF'eq⟩ := GStep.mem_conclusion.mp h
          rw [hrule] at hF'
          have := List.all_eq_true.mp hnok F' hF'
          cases F' with
          | KU _ => simp at this
          | KD _ | K _ | In _ | Out _ | Fr _ | ProtoFact _ _ =>
              rw [hthy] at hF'eq
              simp [GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
                GFact.eval] at hF'eq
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
  have hgoalV' : registry.theory.normTerm (goal.eval tv') = V :=
    hcongr tv' fun x hx => by simp [tv', hx]
  have hnames : ∀ x : TermMetaId, x.val < k → tv' x = tvU x := fun x hx => by simp [tv', hx]
  -- the witness at `#1`: the site's step, its premises exploited from `#2`
  let iv₀ : TimeValuation := fun x => if x.val = 0 then i₀ else pt
  obtain ⟨iv₁, hiv₁, hwit⟩ := witnessCase_holds (θ := witnessSubst e.target (s.pin R))
    (s := ⟨1⟩) (base := 2) (tv := tv') (iv := iv₀) registry htr hπ (by decide) (by decide) hpt
    (by simp [iv₀]) (by simp [iv₀]; exact hptlt') hrule hthy hsidept (by
      intro x hx
      simp only [witnessSubst]
      split
      · -- the pinned site: a fresh name that exposes `V` is `V`, the goal's value
        rename_i hpin
        rw [← hgoaldef, hgoalV']
        cases s with
        | out _ | ku _ => simp [Site.pin] at hpin
        | mvar m =>
            simp only [Site.pin] at hpin
            split at hpin
            · rename_i hfr
              obtain rfl := Option.some.inj hpin
              have hsc := hsidept _ (by rw [hrule]; exact hfr)
              rw [hthy] at hsc
              simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hsc
              exact eq_of_exposes_atom (.inl hsc) hval
            · cases hpin
      · simp only [GTermPattern.eval_metaVar]
        rw [htvw x (Node.lt_paramCeil hx)])
  -- the equation: the goal's value is the site's application
  have heqs : ∀ (iv' : TimeValuation), ∀ d ∈ s.equations e.target,
      d.holds registry dt tv' iv' π := by
    intro iv' d hd
    cases s with
    | mvar _ => simp [Site.equations] at hd
    | out q | ku q =>
        have hs : (R, Site.out q) ∈ terminalSites argw opn unions P e.target registry.rules ∨
            (R, Site.ku q) ∈ terminalSites argw opn unions P e.target registry.rules := by
          first | exact .inl hsite | exact .inr hsite
        simp only [Site.equations, List.mem_singleton] at hd
        subst hd
        rw [eqTerm_holds_iff, ← hgoaldef, hgoalV', GTermPattern.eval_subst, ← hval]
        refine (normTerm_eval_congr _ q fun x hx => ?_).symm
        have hxp : x ∈ R.rule.params := metas_params_of_site hs hx
        simp only [witnessSubst, reduceCtorEq, ↓reduceIte, GTermPattern.eval_metaVar]
        rw [htvw x (Node.lt_paramCeil hxp)]
  have hwitness : ∀ d ∈ siteWitness registry e.target (R, s), d.holds registry dt tv' iv₁ π := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hwit d hd
    · exact heqs iv₁ d hd
  cases hku : s.isKU with
  | true =>
      -- a construction before the goal: its witness alone
      refine ⟨siteWitness registry e.target (R, s), List.mem_append_right _ (List.mem_map.mpr
        ⟨(R, s), List.mem_filter.mpr ⟨hsiteE, hku⟩, rfl⟩), tv', iv₁, hnames, ?_, hwitness⟩
      rw [hiv₁ ⟨0⟩ (by decide)]
      simp [iv₀]
  | false =>
  -- the step at the goal, `#0`: its parameters from `?c0`, its premises exploited above the
  -- witness's
  obtain ⟨iv₂, hiv₂, hgs⟩ := goalStepCase_holds (q := goal) (p := p₀) (R := R₀) (off := c0)
    (base := 2 + 2 * R.rule.premises.length) (tv := tv') (iv := iv₁) registry htr hπ (by omega)
    hi₀ (by rw [hiv₁ ⟨0⟩ (by decide)]; simp [iv₀]) rfl hT₀ hside₀ hp₀
    (by rw [hv₀, hgoalV'])
    (by
      intro x _
      simp only [tv']
      have h1 : ¬ (c0 + x.val < k) := by omega
      have h2 : ¬ (c0 + x.val < c0) := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl)
  refine ⟨siteGraphCase registry e.target (R₀, p₀) (R, s), List.mem_append_left _
    (List.mem_flatMap.mpr ⟨_, hstep, by
      simp only [hcon]
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hsiteE, by simp [hku]⟩)⟩),
    tv', iv₂, hnames, ?_, ?_⟩
  · rw [hiv₂ ⟨0⟩ (by dsimp only; omega), hiv₁ ⟨0⟩ (by decide)]
    simp [iv₀]
  · intro d hd
    simp only [siteGraphCase, siteWitness, List.mem_append] at hd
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

/-- The goal's names and slot, from a case that agrees with the goal's value below the target's
arity and puts `#0` at the goal's slot. -/
private theorem goal_agree {tgt : Target Sig} {u : EntryUse Sig} {tv tv' : Sig.TermValuation}
    {iv iv' : TimeValuation}
    (hnames : ∀ x : TermMetaId, x.val < tgt.arity → tv' x = (u.termOf x).eval tv)
    (hslot : iv' ⟨0⟩ = iv (u.slotOf ⟨0⟩)) :
    (∀ m : TermMetaId, m.val < ctxTermCeil (kuGoal tgt.goalTerm) → tv' m = (u.termOf m).eval tv) ∧
      ∀ x : TimeMetaId, x.val < ctxSlotCeil (kuGoal tgt.goalTerm) → iv' x = iv (u.slotOf x) :=
  ⟨fun m hm => hnames m (lt_of_lt_ctxTermCeil_kuGoal (fun _ h => lt_of_mem_metas_goalTerm h) hm),
    fun x hx => by
      have : x = ⟨0⟩ := eq_of_lt_ctxSlotCeil_kuGoal hx
      subst this
      exact hslot⟩

/-! ## The certificate of the source of names -/

/-- **The exposure analysis as a graph source of names covers its goal on the goal's names**,
over every trace: the context pins `?0` as a name `~n` that an honest rule `Rs` consumed, and the
cases of `Rs`'s entry cover the use (`entryCases_cover`), with the name laws at `~n` and the
other rules' fresh names hidden by fresh-name uniqueness. -/
theorem graphSource_goalCoversOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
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
  have htgt : e.target = .name Rs := by
    have hfind := List.find?_some he
    cases h : e.target with
    | name R =>
        rw [h] at hfind
        simp only [Target.isName, Bool.and_eq_true, decide_eq_true_eq] at hfind
        rw [hfind.2]
    | head _ => rw [h] at hfind; simp [Target.isName] at hfind
  obtain ⟨P, hvalid⟩ := htable e hemem
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  -- the name, and the honest step that consumed it
  have hview := Ctx.sourceView_holds henv
  have huse := AtomicSources.honestFreshUse_of_slot htr hview hslot
  have hfresh := HonestFreshUse.isFresh hpayload htr huse
  obtain ⟨n, hn⟩ : ∃ n, registry.theory.normTerm ((u.termOf ⟨0⟩).eval tv) = .fresh n := by
    revert hfresh
    cases registry.theory.normTerm ((u.termOf ⟨0⟩).eval tv) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  obtain ⟨hslen, hsfr⟩ := AtomicSources.honestFreshSlot_fr htr hview hslot
  have hsfr' : GFact.Fr (GTerm.fresh n) ∈ (dt[iv s]'hslen).premise := by
    have := Multiset.mem_of_mem_filter hsfr
    rw [evalT_Fr, hn] at this
    exact this
  obtain ⟨nRs, hnRs, hnRsR⟩ := ruleAtSlot?_mem hRs
  obtain ⟨_, hsrule, -⟩ := hview _ hnRs
  rw [hnRsR] at hsrule
  -- the goal: the name logged as `KU` at the use's slot
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU, GTermPattern.eval_metaVar, hn] at hobs
  obtain ⟨c, hc, tv', iv', hnames, hslot0, hholds⟩ :=
    entryCases_cover registry opn (V := .fresh n) (tvU := fun m => (u.termOf m).eval tv) hkc'
      hconst hcheck hsites htr hπ (by rw [htgt]; exact ⟨n, rfl⟩) (law_fresh hlaw hargw hunion n)
      (collapseAt_fresh hcol n)
      (by
        rw [htgt]
        exact freshOthersHidden_name registry opn hpayload hwf htr hfu hslen hsrule hsfr')
      (by rw [htgt]; simpa [Target.goalTerm] using hn) hobs
  obtain ⟨hn', hs'⟩ := goal_agree (tgt := .name Rs) (u := u) (tv := tv) (iv := iv)
    (by rw [← htgt]; exact hnames) hslot0
  exact ⟨c, hc, tv', iv', hn', hs', hholds⟩

/-- **The certificate of the exposure analysis as a graph source of names**, over every trace
(`GraphSource.ExtendsOn`), from its covering on the goal's names. -/
theorem graphSource_extendsOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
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

/-! ## The certificate of the source of a symbol -/

/-- **The exposure analysis as a graph source of the terms headed by `f` covers its goal on the
goal's names**, over every trace, where the carrier is argument-wise at `f`: the goal's value is an
application `f(us)`, and the cases of `f`'s entry cover the use (`entryCases_cover`), with the law
and the collapse law at every application of `f`. -/
theorem headGraphSource_goalCoversOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (opn : OpenTable Sig) {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym}
    {collapse : Sig.FunSym → Bool} (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) {e : ExposureEntry Sig} {f : Sig.FunSym}
    (htgt : e.target = .head f) (hf : registry.theory.argwise f = true)
    (hlaw : ∀ us, Law registry.theory argw opn unions (.func f us))
    (hcol : ∀ us, CollapseAt registry.theory collapse (.func f us))
    {P : List (Sig.FactSym × Nat)} (hvalid : entryValidAt argw opn unions registry.rules P e = true)
    (NR : GDetailedTrace Sig → Prop) :
    (headGraphSource registry collapse e).GoalCoversOn registry NR := by
  intro dt hv _ π hπ ctx u cs hcs tv iv henv hgoal
  have htr := hv.1
  simp only [headGraphSource] at hcs
  split at hcs
  · cases hcs
  rename_i hkc
  have hkc' : E.kuConcluded = true := by simpa using hkc
  simp only [Option.some.injEq] at hcs
  subst hcs
  simp only [entryValidAt, Bool.and_eq_true, decide_eq_true_eq] at hvalid
  obtain ⟨hcheck, hsites⟩ := hvalid
  set tvU : Sig.TermValuation := fun m => (u.termOf m).eval tv with htvU
  -- the goal's value, an application of `f`
  obtain ⟨us, hV⟩ : ∃ us, registry.theory.normTerm (e.target.goalTerm.eval tvU) = .func f us := by
    rw [htgt, Target.goalTerm, headGoalTerm, GTermPattern.eval_func,
      registry.theory.argwise_sound _ hf]
    exact ⟨_, rfl⟩
  have hobs := hgoal _ (List.mem_singleton_self _)
  simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
    evalT_actKU] at hobs
  change dt.actionAtIdx (GAction.KU (registry.theory.normTerm (e.target.goalTerm.eval tvU)))
    (iv (u.slotOf ⟨0⟩)) at hobs
  rw [hV] at hobs
  obtain ⟨c, hc, tv', iv', hnames, hslot0, hholds⟩ :=
    entryCases_cover registry opn hkc' hconst hcheck hsites htr hπ (by rw [htgt]; exact ⟨us, rfl⟩)
      (hlaw us) (hcol us)
      (by rw [htgt]; exact freshOthersHidden_head registry opn hpayload htr f us) hV hobs
  obtain ⟨hn', hs'⟩ := goal_agree (u := u) (tv := tv) (iv := iv) hnames hslot0
  exact ⟨c, hc, tv', iv', hn', hs', hholds⟩

/-- **The certificate of the exposure analysis as a graph source of the terms headed by `f`**,
over every trace (`GraphSource.ExtendsOn`), from its covering on the goal's names. -/
theorem headGraphSource_extendsOn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (opn : OpenTable Sig) {argw : Sig.FunSym → Bool} {unions : List Sig.FunSym}
    {collapse : Sig.FunSym → Bool} (hconst : ConstsFixed registry.theory)
    (hpayload : registry.freshPayloadCheck = true) {e : ExposureEntry Sig} {f : Sig.FunSym}
    (htgt : e.target = .head f) (hf : registry.theory.argwise f = true)
    (hlaw : ∀ us, Law registry.theory argw opn unions (.func f us))
    (hcol : ∀ us, CollapseAt registry.theory collapse (.func f us))
    {P : List (Sig.FactSym × Nat)} (hvalid : entryValidAt argw opn unions registry.rules P e = true)
    (NR : GDetailedTrace Sig → Prop) :
    (headGraphSource registry collapse e).ExtendsOn registry NR :=
  GraphSource.extendsOn_of_goalCoversOn
    (headGraphSource_goalCoversOn registry opn hconst hpayload htgt hf hlaw hcol hvalid NR)

/-! ## Over a carrier of a certified theory with a layer of equations -/

end Tamalean.Metatheory.Exposure

namespace Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The law transfers between carriers with the same normal forms.** -/
theorem Law.congr {T T' : GTheory Sig} (h : T.normTerm = T'.normTerm) {argw : Sig.FunSym → Bool}
    {opn : OpenTable Sig} {unions : List Sig.FunSym} {V : Sig.GTerm}
    (hl : Law T argw opn unions V) : Law T' argw opn unions V where
  exposure f ts := by rw [← h]; exact hl.exposure f ts
  argwise f hf ts j t ht hopn := by rw [← h]; exact hl.argwise f hf ts j t ht hopn
  union u hu x y := by rw [← h]; exact hl.union u hu x y

end Tamalean.Engine.Exposure

namespace Tamalean.Metatheory.Exposure
open Tamalean.Engine Tamalean.Engine.Exposure
open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The collapse law at a value of `TheoryValue` for the heads `groundArgwise` does not name**,
over a carrier of a certified theory `R` with a layer of equations `D`: at an argument-wise head
an application normalizes to an application of that head, and at the head of a ground equation
that `theoryOpen R D` closes at every position the normal form exposes no such value
(`exposes_norm_groundHead`), while the value exposes itself. -/
theorem collapseAt_groundArgwise (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    {V : Sig.GTerm} (hV : TheoryValue R D V) :
    CollapseAt (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) (fun f =>
      !groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f) V := by
  intro f hf args hv
  have hg : groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f =
      true := by simpa using hf
  simp only [groundArgwise, Bool.or_eq_true, Bool.and_eq_true] at hg
  rcases hg with ha | ⟨hg, hcl⟩
  · rw [(GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise_sound f ha] at hv
    exact ⟨_, hv.symm⟩
  · have := exposes_norm_groundHead R D hc hd hV hg hcl args
    rw [hv, exposes_self] at this
    cases this

/-- **The collapse law for the heads the analysis does not read as argument-wise**, over a carrier
of a certified theory `R` with a layer of equations `D`: the collapse law at every name
(`collapseAt_groundArgwise`).  So the table names the symbols of `R` and the heads of the
destructor equations, and no head of a ground equation. -/
theorem collapseLaw_groundArgwise (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R) :
    CollapseLaw (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)) fun f =>
      !groundArgwise R D (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise f := by
  intro f hf args hfr
  obtain ⟨n, hn⟩ : ∃ n, (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm
      (.func f args) = .fresh n := by
    revert hfr
    cases (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func f args) with
    | metaVar e => exact e.elim
    | fresh n => intro _; exact ⟨n, rfl⟩
    | const _ => intro h; simp [GTerm.IsFresh] at h
    | func _ _ => intro h; simp [GTerm.IsFresh] at h
  obtain ⟨us, hus⟩ := collapseAt_groundArgwise R D hc hd (.fresh n) f hf args hn
  cases hus

/-- **The exposure analysis as a graph source of names over every trace, for a carrier with the
normal forms of a certified theory `R` with a layer of equations `D`** (`theoryGraphSource`): the
theory's layer-atom law (`LayerAtomsClosed`) is the one law of the carrier it reads.  The carrier
is `GTheory.ofRTheory (RTheory.withDestructors R D hc hd)` in what the source and its laws read of
it, its normal forms (`hN`) and the heads at which it is argument-wise (`hA`), so a carrier that
differs in another field has the source too, such as the one of a model without an equational
builtin (`GTheory.ofRTheoryCS`, which also records that it is structural).  The open table is
`theoryOpen R D`, the heads read as argument-wise are `groundArgwise`'s, the model has no union
symbol, and the steps that can log a name at the goal are the `coerce`s and the constructions of
the symbols at which a normal form can be a name (`collapseLaw_groundArgwise`), so the carrier may
collapse applications to names, as Diffie–Hellman's and xor's do.  The table is the analysis's at
some positions (`TableValid`), which a model checks with the positions computed
(`TableValid.of_entryValid`) or given (`TableValid.of_tableValidAt`). -/
theorem graphSource_extendsOn_theoryNorm (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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

/-- **The exposure analysis as a graph source of names over every trace, for a carrier of a
certified theory `R` with a layer of equations `D`** (`theoryGraphSource`), from the theory's
layer-atom law alone: `graphSource_extendsOn_theoryNorm` for the carrier
`GTheory.ofRTheory (RTheory.withDestructors R D hc hd)` itself. -/
theorem graphSource_extendsOn_theoryOpen (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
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

/-- **The exposure analysis as graph sources of the terms headed by protocol symbols over every
trace, for a carrier with the normal forms of a certified theory `R` with a layer of equations
`D`** (`theoryHeadSources`): the theory's layer-atom law is the one law of the carrier they read
(`law_withDestructors`, `collapseAt_groundArgwise`), as for the source of names.  Every entry of
the table is of a symbol at which the carrier is argument-wise (`headsArgwiseB`, checked by
`decide`), and is the analysis's at some positions (`TableValid`). -/
theorem headGraphSources_extendsOn_theoryNorm (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hN : registry.theory.normTerm =
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm)
    (hA : registry.theory.argwise =
      (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).argwise)
    (hR : LayerAtomsClosed (fun f => !R.isOpaque f) R.top)
    (hpayload : registry.freshPayloadCheck = true) {table : List (ExposureEntry Sig)}
    (hheads : headsArgwiseB (destrOpaque R D) table = true)
    (htable : TableValid (groundArgwise R D registry.theory.argwise) (theoryOpen R D) []
      registry.rules table)
    (NR : GDetailedTrace Sig → Prop) :
    ∀ g ∈ theoryHeadSources registry R D table, g.ExtendsOn registry NR := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  have hhe := List.all_eq_true.mp hheads e he
  obtain ⟨f, htgt, hf⟩ : ∃ f, e.target = .head f ∧ destrOpaque R D f = true := by
    revert hhe
    cases e.target with
    | head f => intro h; exact ⟨f, rfl, h⟩
    | name _ => intro h; cases h
  obtain ⟨P, hvalid⟩ := htable e he
  have hf' : registry.theory.argwise f = true := by rw [hA]; exact hf
  have hlaw : ∀ us, Law registry.theory (groundArgwise R D registry.theory.argwise)
      (theoryOpen R D) [] (.func f us) := fun us => by
    rw [hA]
    exact (law_withDestructors R D hc hd hR (.app us hf)).congr hN.symm
  have hcol : ∀ us, CollapseAt registry.theory
      (fun f => !groundArgwise R D registry.theory.argwise f) (.func f us) := fun us => by
    rw [hA]
    intro g hg args hv
    rw [hN] at hv
    exact collapseAt_groundArgwise R D hc hd (.app us hf) g hg args hv
  intro _ hv hn
  exact headGraphSource_extendsOn registry (theoryOpen R D)
    (fun c => registry.theory.atomsFixed.2 c) hpayload htgt hf' hlaw hcol hvalid NR hv hn

end Tamalean.Metatheory.Exposure
