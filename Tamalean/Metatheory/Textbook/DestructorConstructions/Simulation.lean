module

public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Registry

/-!
# Simulating the split attacker with destructor constructions with the registry's

A trace of the registry with destructor constructions (`GRuleRegistry.withDestructorConstructions`),
whose attacker applies destructors too, becomes a trace of the registry once every stuck term it
builds is swapped with a stand-in (`GTerm.swapStuck`, `Swap.lean`).  The simulation goes step by
step (`DestructorConstructions.simulate_run`), keeping the run of the registry in relation to the
original one (`SwapRel`): the same linear facts, swapped, and at least the persistent ones, swapped.

* **A step of a rule of the registry** is fired at the swapped normal valuation
  (`GStep.swapped`): its premises, label and conclusions are the swapped ones
  (`GStep.swapped_premise`, …), and its side conditions still hold
  (`DestructorConstructions.simulate_rule`).
* **A destructor construction** (`c_sdec`, `c_fst`, …) at normal arguments
  (`DestructorConstructions.simulate_destructorConstruction`):
  - when the application is stuck, it is one of the trace's stuck terms, and the block is one `pub`
    step building its stand-in;
  - when it reduces by an equation of the model, the block is the walk down the equation
    (`DestructorConstructions.walk`), which ends with the attacker knowing the swapped result.

  Either way the block logs only `KU` actions, as the construction does.

So the labels of the two traces agree once `KU` actions and silent steps are dropped, up to the swap
(`kuFreeLabels`), and the simulated trace is fresh-unique when the original is
(`DestructorConstructions.simulate`).  The stand-ins avoid every constant of the normal forms of
the registry's rules' concrete terms, of the ground equations, of the terms the trace's side
conditions read, and of a given list of terms (the formula's concrete terms), whose
constructor-only members the swap therefore fixes.

Nothing here is particular to structural carriers: a rule step, the construction of a ground
equation's head (`c_verify`) included, is fired at the swapped valuation, and the swap commutes
with its normalization (`NormalRenaming.func`), whether the check collapses to `true` or not, and
so does a construction at a symbol of a builtin theory, whose normal form is rearranged.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Facts, actions and labels under a map of terms -/

@[simp] theorem GFact.isPersistent_mapTerms (g : Sig.GTerm → Sig.GTerm) (f : GFact Sig) :
    (f.mapTerms g).isPersistent = f.isPersistent := by
  cases f <;> rfl

@[simp] theorem GAction.isKU_mapTerms (g : Sig.GTerm → Sig.GTerm) (a : GAction Sig) :
    (a.mapTerms g).isKU = a.isKU := by
  cases a <;> rfl

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.DeconstructionFirst Tamalean.Engine.DeconstructionFirst
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem filterLinear_map_mapTerms (g : Sig.GTerm → Sig.GTerm) (fs : Multiset (GFact Sig)) :
    filterLinear (fs.map (GFact.mapTerms g)) = (filterLinear fs).map (GFact.mapTerms g) := by
  simp only [filterLinear, Multiset.filter_map]
  congr 1
  exact Multiset.filter_congr fun f _ => by simp

theorem mapTerms_mem_filterPersistent_map {g : Sig.GTerm → Sig.GTerm} {fs : Multiset (GFact Sig)}
    {f : GFact Sig} (hf : f ∈ filterPersistent fs) :
    f.mapTerms g ∈ filterPersistent (fs.map (GFact.mapTerms g)) := by
  rw [DestructorConstructions.mem_filterPersistent] at hf ⊢
  exact ⟨Multiset.mem_map_of_mem _ hf.1, by simpa using hf.2⟩

/-- **A step whose label is another's under a map that keeps `KU` actions apart** has its
`kuFreeLabels` under that map. -/
theorem GDetailedTrace.kuFreeLabels_singleton_map {st st' : GStep Sig}
    {g : GAction Sig → GAction Sig} (hg : ∀ a, (g a).isKU = a.isKU)
    (h : st'.label = st.label.map g) :
    GDetailedTrace.kuFreeLabels [st'] =
      (GDetailedTrace.kuFreeLabels [st]).map (Multiset.map g) := by
  have hf : st'.label.filter (fun a => a.isKU = false) =
      (st.label.filter fun a => a.isKU = false).map g := by
    rw [h, Multiset.filter_map]
    congr 1
    exact Multiset.filter_congr fun a _ => by simp [hg]
  simp only [GDetailedTrace.kuFreeLabels, List.map_cons, List.map_nil, hf]
  by_cases h0 : (st.label.filter fun a => a.isKU = false) = 0
  · simp [h0]
  · have h0' : (st.label.filter fun a => a.isKU = false).map g ≠ 0 := by
      simpa using h0
    simp [h0, h0']

/-- A step that logs only `KU` actions adds nothing to `kuFreeLabels`, and neither does its
image. -/
theorem GDetailedTrace.kuFreeLabels_singleton_of_ku {st : GStep Sig}
    (h : ∀ a ∈ st.label, a.isKU = true) (F : ActionLabel Sig → ActionLabel Sig) :
    GDetailedTrace.kuFreeLabels [st] = (GDetailedTrace.kuFreeLabels [st]).map F := by
  rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil h]
  rfl

/-- **Fresh-name uniqueness survives renaming the labels with an injective map of terms.** -/
theorem GDetailedTrace.freshUnique_of_kuFreeLabels_map {dt dt' : GDetailedTrace Sig}
    {β : Sig.GTerm → Sig.GTerm} (hinj : Function.Injective β)
    (h : dt'.kuFreeLabels = dt.kuFreeLabels.map (Multiset.map (GAction.mapTerms β)))
    (hfu : dt.FreshUnique) : dt'.FreshUnique := by
  rw [GDetailedTrace.freshUnique_iff_kuFreeLabels, h, List.pairwise_map]
  refine List.Pairwise.imp ?_ ((GDetailedTrace.freshUnique_iff_kuFreeLabels dt).mp hfu)
  intro l r hlr t hl hr
  obtain ⟨a, ha, hae⟩ := Multiset.mem_map.mp hl
  obtain ⟨b, hb, hbe⟩ := Multiset.mem_map.mp hr
  cases a <;> simp only [GAction.mapTerms, reduceCtorEq, GAction.Fresh.injEq] at hae
  cases b <;> simp only [GAction.mapTerms, reduceCtorEq, GAction.Fresh.injEq] at hbe
  rename_i u u'
  have huu : u = u' := hinj (hae.trans hbe.symm)
  subst huu
  exact hlr u ha hb

/-! ## The relation between the two runs -/

/-- **The run of the registry against that of the registry with destructor constructions, under
the swap `β`**: the swapped linear facts exactly, and at least the swapped persistent facts. -/
def SwapRel (β : Sig.GTerm → Sig.GTerm) (s₀ s₁ : GState Sig) : Prop :=
  s₁.linear = s₀.linear.map (GFact.mapTerms β) ∧
    ∀ f ∈ s₀.persistent, f.mapTerms β ∈ s₁.persistent

theorem SwapRel.init (β : Sig.GTerm → Sig.GTerm) :
    SwapRel β (initialState : GState Sig) initialState :=
  ⟨by simp, by simp⟩

/-! ## A rule step at the swapped valuation -/

/-- **The step `st` fired at the swapped normal valuation**, in the theory `T`. -/
def GStep.swapped (T : GTheory Sig) (β : Sig.GTerm → Sig.GTerm) (st : GStep Sig) : GStep Sig :=
  { lawfulRule := st.lawfulRule, valuation := fun x => β (T.normTerm (st.valuation x)),
    theory := T }

section Swapped

variable {T : GTheory Sig} (β : NormalRenaming T) {st : GStep Sig} (hth : st.theory = T)
  (hco : st.lawfulRule.rule.constructorOnly = true)
  (hfix : ∀ t ∈ st.lawfulRule.rule.concretes, β.ren (T.normTerm t) = T.normTerm t)
include hth hco hfix

theorem GStep.swapped_premise :
    (st.swapped T β.ren).premise = st.premise.map (GFact.mapTerms β.ren) := by
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  simp only [GStep.swapped, GStep.premise, hth, Multiset.map_coe, List.map_map]
  congr 1
  refine List.map_congr_left fun F hF => ?_
  exact GFactPattern.evalT_rename β F (hco.1.1 F hF)
    (fun t ht => hfix t (GProtocolRule.mem_concretes_premise hF ht)) st.valuation

theorem GStep.swapped_conclusion :
    (st.swapped T β.ren).conclusion = st.conclusion.map (GFact.mapTerms β.ren) := by
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  simp only [GStep.swapped, GStep.conclusion, hth, Multiset.map_coe, List.map_map]
  congr 1
  refine List.map_congr_left fun F hF => ?_
  exact GFactPattern.evalT_rename β F (hco.2 F hF)
    (fun t ht => hfix t (GProtocolRule.mem_concretes_conclusion hF ht)) st.valuation

theorem GStep.swapped_label :
    (st.swapped T β.ren).label = st.label.map (GAction.mapTerms β.ren) := by
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
  simp only [GStep.swapped, GStep.label, hth, Multiset.map_coe, List.map_map]
  congr 1
  refine List.map_congr_left fun A hA => ?_
  exact GActionPattern.evalT_rename β A (hco.1.2 A hA)
    (fun t ht => hfix t (GProtocolRule.mem_concretes_action hA ht)) st.valuation

end Swapped

namespace DestructorConstructions

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {Th : Sig.FunSym → Bool}
  {G : List (GRewriteRule Sig.toGTermSignature)} {L : List Sig.GTerm} {N : Nat}

/-- **What the swap must meet on one step of the trace**: the constants of the terms its side
conditions read are shorter than `N`, and every destructor application the step concludes `KU` of
is one of the stuck terms `L`. -/
structure StepFits (T : GTheory Sig) (L : List Sig.GTerm) (N : Nat) (st : GStep Sig) : Prop where
  sides : ∀ c ∈ st.lawfulRule.rule.sideConditions,
    (T.normTerm (c.pattern.eval st.valuation)).constBound ≤ N
  stuck : ∀ u, GFact.KU u ∈ st.conclusion →
    (∃ d args, u = .func d args ∧ Sig.isDestructor d = true) → u ∈ L

/-- **A step of a rule of the registry is simulated by the same rule at the swapped normal
valuation.** -/
theorem simulate_rule (hr : Requirements registry) (hc : registry.theory.SwapLaw Th G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {s₀ s₀' s₁ : GState Sig}
    {st : GStep Sig} (ht : GTransition registry.withDestructorConstructions s₀ st s₀')
    (hmem : st.lawfulRule ∈ registry.rules) (hfit : StepFits registry.theory L N st)
    (hrel : SwapRel (GTerm.swapNorm registry.theory L N) s₀ s₁) :
    ∃ s₁', GTransition registry s₁ (st.swapped registry.theory (GTerm.swapNorm registry.theory L N)) s₁' ∧
      SwapRel (GTerm.swapNorm registry.theory L N) s₀' s₁' := by
  have hco := hr.rule_constructorOnly hmem
  let R := hc.renaming hL N hb
  set β := GTerm.swapNorm registry.theory L N
  cases ht with
  | mk _ frame _ hth hside hpers =>
    have hth' : st.theory = registry.theory := hth
    have hP : (st.swapped registry.theory β).premise = st.premise.map (GFact.mapTerms β) :=
      GStep.swapped_premise R hth' hco (hfixR _ hmem)
    have hQ : (st.swapped registry.theory β).conclusion =
        st.conclusion.map (GFact.mapTerms β) :=
      GStep.swapped_conclusion R hth' hco (hfixR _ hmem)
    set st' := st.swapped registry.theory β
    have hside' : st'.sideConditionsHold := by
      intro c hsc
      have hc0 := hside c hsc
      rw [hth'] at hc0
      exact GTermCondition.evalT_rename R c (hr.sideCondition_constructorOnly hmem hsc)
        (fun t ht => hfixR _ hmem t (GProtocolRule.mem_concretes_sideCondition hsc ht))
        (fun k hk => GTerm.swapNorm_const_of_length_lt hc (by
          have := hfit.sides c hsc
          rw [hk] at this
          simp at this
          omega)) hc0
    refine ⟨⟨frame.linear.map (GFact.mapTerms β) + filterLinear st'.conclusion,
      s₁.persistent ∪ filterPersistent st'.conclusion⟩, ?_, ?_, ?_⟩
    · refine GTransition.mk' st' ⟨frame.linear.map (GFact.mapTerms β), s₁.persistent⟩ hmem rfl
        hside' ?_ ?_ rfl
      · intro f hf
        obtain ⟨hfm, hfp⟩ := mem_filterPersistent.mp hf
        rw [hP] at hfm
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hfm
        exact hrel.2 g (hpers (mem_filterPersistent.mpr ⟨hg, by simpa using hfp⟩))
      · obtain ⟨hl, -⟩ := hrel
        cases s₁
        simp only at hl ⊢
        rw [hl, hP, filterLinear_map_mapTerms, Multiset.map_add]
    · simp only
      rw [hQ, filterLinear_map_mapTerms, Multiset.map_add]
    · intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (hrel.2 f hf)
      · refine Finset.mem_union_right _ ?_
        rw [hQ]
        exact mapTerms_mem_filterPersistent_map hf

/-- The construction rule of a destructor logs only `KU`. -/
theorem destructorConstruction_label {st : GStep Sig}
    (hd : st.lawfulRule ∈ AttackerRules.destructorConstructions Sig) :
    ∀ a ∈ st.label, a.isKU = true := by
  obtain ⟨d, -, hlr⟩ := (AttackerRules.mem_destructorConstructions Sig).mp hd
  intro a ha
  obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
  rw [hlr] at hA
  simp only [AttackerRules.destructorConstruction, AttackerRules.kuApplyRule,
    List.mem_singleton] at hA
  subst hA
  rw [evalT_actKU']
  rfl

/-- **A destructor construction is simulated by steps of the registry's attacker that log only
`KU`**: one `pub` step building the stand-in of a stuck application, or the walk down the equation
the application reduces by. -/
theorem simulate_destructorConstruction (hr : Requirements registry)
    (hc : registry.theory.SwapLaw Th G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {pre₁ : GDetailedTrace Sig} {s₀ s₀' s₁ : GState Sig} {st : GStep Sig}
    (hpre₁ : GSteps registry initialState pre₁ s₁)
    (ht : GTransition registry.withDestructorConstructions s₀ st s₀')
    (hd : st.lawfulRule ∈ AttackerRules.destructorConstructions Sig)
    (hfit : StepFits registry.theory L N st) (hrel : SwapRel (GTerm.swapNorm registry.theory L N) s₀ s₁) :
    ∃ blk s₁', GSteps registry s₁ blk s₁' ∧ SwapRel (GTerm.swapNorm registry.theory L N) s₀' s₁' ∧
      ∀ st' ∈ blk, ∀ a ∈ st'.label, a.isKU = true := by
  set T := registry.theory
  set β := GTerm.swapNorm registry.theory L N
  obtain ⟨d, hdes, hlr⟩ := (AttackerRules.mem_destructorConstructions Sig).mp hd
  have hrule : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig d := by rw [hlr]; rfl
  set args : List Sig.GTermPattern :=
    (List.range (Sig.funArity d)).map fun i => GTermPattern.metaVar ⟨i⟩ with hargs
  set v := st.valuation
  set as : List Sig.GTerm := args.map fun p => T.normTerm (p.eval v)
  set m : Sig.GTerm := T.normTerm ((GTermPattern.func d args).eval v)
  have has : ∀ a ∈ as, T.normTerm a = a := by
    intro a ha
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
    exact T.normTerm_idempotent _
  have hm : m = T.normTerm (.func d as) := by
    simp only [m, GTermPattern.eval_func]
    refine T.normFunc_congr d _ _ ?_
    simp only [as, List.map_map]
    exact List.map_congr_left fun p _ => (T.normTerm_idempotent _).symm
  cases ht with
  | mk _ frame _ hth hside hpers =>
    have hth' : st.theory = T := hth
    have hprem : st.premise = ↑(args.map fun p => GFact.KU (T.normTerm (p.eval v))) := by
      rw [GStep.premise, hrule, hth']
      show (↑((args.map GFactPattern.KU).map (·.evalT T v)) : Multiset (GFact Sig)) = _
      rw [List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => evalT_KU' p
    have hconc : st.conclusion = {GFact.KU m} := by
      simp only [GStep.conclusion, hrule, AttackerRules.kuApplyRule, hth', List.map_cons,
        List.map_nil, evalT_KU']
      rfl
    have hlinP : filterLinear st.premise = 0 := by
      rw [hprem]
      exact filterLinear_eq_zero fun f hf => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
        rfl
    have hlinQ : filterLinear st.conclusion = 0 := by
      rw [hconc]
      exact filterLinear_eq_zero (by simp)
    -- the arguments are known, swapped, in the simulated run
    have hknown : ∀ a ∈ as, GFact.KU (β a) ∈ s₁.persistent := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have hin : GFact.KU (T.normTerm (p.eval v)) ∈ st.premise := by
        rw [hprem]
        exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have : GFact.KU (T.normTerm (p.eval v)) ∈ frame.persistent :=
        hpers (mem_filterPersistent.mpr ⟨hin, rfl⟩)
      exact hrel.2 _ this
    -- a block that leaves the linear facts and adds `KU` of the swapped result simulates the step
    suffices hblk : ∃ blk s₁', GSteps registry s₁ blk s₁' ∧ s₁'.linear = s₁.linear ∧
        s₁.persistent ⊆ s₁'.persistent ∧ GFact.KU (β m) ∈ s₁'.persistent ∧
        ∀ st' ∈ blk, ∀ a ∈ st'.label, a.isKU = true by
      obtain ⟨blk, s₁', hsteps, hlin, hsub, hku, hlab⟩ := hblk
      refine ⟨blk, s₁', hsteps, ⟨?_, ?_⟩, hlab⟩
      · rw [hlin, hrel.1]
        simp [hlinP, hlinQ]
      · intro f hf
        rcases Finset.mem_union.mp hf with hf | hf
        · exact hsub (hrel.2 f hf)
        · obtain ⟨hfm, -⟩ := mem_filterPersistent.mp hf
          rw [hconc, Multiset.mem_singleton] at hfm
          subst hfm
          exact hku
    -- the normal form is the application itself, or a rule's result that is not it
    have hcase : T.normTerm (.func d as) = .func d as ∨
        ∃ r ∈ hr.destructors.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
          as = r.args.map (·.eval σ) ∧ T.normTerm (.func d as) = r.rhs.eval σ ∧
            GTermPattern.func r.head r.args ≠ r.rhs := by
      rcases hr.normal.dest d hdes as has with h | ⟨r, hrm, hhead, σ, hσ, hred⟩
      · exact .inl h
      · by_cases hne : GTermPattern.func r.head r.args = r.rhs
        · left
          rw [hred, ← hne, GTermPattern.eval_func, ← hσ, hhead]
        · exact .inr ⟨r, hrm, hhead, σ, hσ, hred, hne⟩
    rcases hcase with hstuck | ⟨r, hrm, hhead, σ, hσ, hred, hne⟩
    · -- a stuck application: `pub` builds its stand-in
      have hmL : m ∈ L := hfit.stuck m (by rw [hconc]; simp) ⟨d, as, hm.trans hstuck, hdes⟩
      obtain ⟨κ, hκ⟩ : ∃ κ, β m = .const κ :=
        ⟨_, GTerm.swapNorm_of_mem hc hL hmL⟩
      let stp : GStep Sig := ⟨AttackerRules.pub Sig, fun _ => .const κ, T⟩
      have hpconc : stp.conclusion = {GFact.KU (.const κ)} := by
        simp [stp, GStep.conclusion, AttackerRules.pub, evalT_KU', hc.const]
      have htp := fire_persistent (registry := registry) (t := s₁) (st := stp) hr.pub_mem rfl
        (by
          intro c hc
          simp only [stp, AttackerRules.pub, List.mem_singleton] at hc
          subst hc
          show (T.normTerm (GTerm.const κ)).IsConst
          rw [hc.const]
          trivial)
        (by simp [stp, GStep.premise, AttackerRules.pub, filterLinear])
        (by simp [stp, GStep.premise, AttackerRules.pub, filterPersistent])
        (by rw [hpconc]; exact filterLinear_eq_zero (by simp))
      refine ⟨[stp], _, GSteps.single htp, rfl, fun _ hf => Finset.mem_union_left _ hf,
        Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hpconc, hκ]; simp, rfl⟩),
        ?_⟩
      intro st' hst' a ha
      rw [List.mem_singleton] at hst'
      subst hst'
      obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
      simp only [stp, AttackerRules.pub, List.mem_singleton] at hA
      subst hA
      rw [evalT_actKU']
      rfl
    · -- a reducing application: the walk down its equation
      obtain ⟨hargsco, hw⟩ := hr.topWalk hrm
      have hcs : ∀ c ∈ r.args,
          GFact.KU (β (T.normTerm (c.eval σ))) ∈ s₁.persistent := by
        intro c hc
        have hca : c.eval σ ∈ as := by rw [hσ]; exact List.mem_map_of_mem hc
        rw [has _ hca]
        exact hknown _ hca
      obtain ⟨blk, s₁', hsteps, hlin, hsub, hku, hlab⟩ :=
        walk hr hc hL hb hfixR hpre₁ σ r.rhs (walkFuel + 1) r.head r.args []
          hw hne hargsco (hr.argsArgwise hrm) hcs (by simp)
      have hres : T.normTerm (r.rhs.eval σ) = m := by
        rw [← hred, T.normTerm_idempotent, ← hm]
      rw [hres] at hku
      exact ⟨blk, s₁', hsteps, hlin, hsub, hku, hlab⟩

/-! ## The run -/

/-- **The simulation of a run of the registry with destructor constructions by a run of the
registry**: every step of a rule of the registry is fired at the swapped normal valuation, every
destructor construction is replaced by steps that log only `KU`.  The runs stay related (`SwapRel`),
and the labels agree, once `KU` actions and silent steps are dropped, up to the swap. -/
theorem simulate_run (hr : Requirements registry) (hc : registry.theory.SwapLaw Th G)
    (hL : registry.theory.StuckList L) (hb : GroundBounded G N)
    (hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory L N (registry.theory.normTerm t) = registry.theory.normTerm t)
    {dt₀ : GDetailedTrace Sig}
    {s₀ : GState Sig} (h : GSteps registry.withDestructorConstructions initialState dt₀ s₀)
    (hfit : ∀ st ∈ dt₀, StepFits registry.theory L N st) :
    ∃ dt₁ s₁, GSteps registry initialState dt₁ s₁ ∧ SwapRel (GTerm.swapNorm registry.theory L N) s₀ s₁ ∧
      dt₁.kuFreeLabels =
        dt₀.kuFreeLabels.map (Multiset.map (GAction.mapTerms (GTerm.swapNorm registry.theory L N))) := by
  induction h with
  | refl => exact ⟨[], initialState, .refl _, SwapRel.init _, rfl⟩
  | @ext s' s'' dt st hpre hlast ih =>
      obtain ⟨dt₁, s₁, h₁, hrel, hlab⟩ := ih (fun st' hst' => hfit st' (by simp [hst']))
      have hfit' := hfit st (by simp)
      have hth : st.theory = registry.theory := hlast.theory_eq
      rcases List.mem_append.mp hlast.rule_mem with hmem | hd
      · obtain ⟨s₁', ht', hrel'⟩ := simulate_rule hr hc hL hb hfixR hlast hmem hfit' hrel
        refine ⟨dt₁ ++ [st.swapped registry.theory (GTerm.swapNorm registry.theory L N)], s₁', .ext h₁ ht',
          hrel', ?_⟩
        rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_append, hlab,
          List.map_append,
          GDetailedTrace.kuFreeLabels_singleton_map (GAction.isKU_mapTerms _)
            (show (st.swapped registry.theory (GTerm.swapNorm registry.theory L N)).label =
                st.label.map (GAction.mapTerms (GTerm.swapNorm registry.theory L N)) from
              GStep.swapped_label (hc.renaming hL N hb) hth (hr.rule_constructorOnly hmem)
                (hfixR _ hmem))]
      · obtain ⟨blk, s₁', hsteps, hrel', hku⟩ :=
          simulate_destructorConstruction hr hc hL hb hfixR h₁ hlast hd hfit' hrel
        refine ⟨dt₁ ++ blk, s₁', h₁.append hsteps, hrel', ?_⟩
        rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_append, hlab,
          List.map_append, GDetailedTrace.kuFreeLabels_eq_nil_of_ku hku,
          GDetailedTrace.kuFreeLabels_singleton_eq_nil (destructorConstruction_label hd)]
        rfl

/-! ## The stand-ins of a trace -/

/-- An application of a destructor. -/
def _root_.Tamalean.Spec.GTerm.isDestructorApp {TSig : GTermSignature} [Destructors TSig]
    : GTerm TSig → Bool
  | .func f _ => TSig.isDestructor f
  | _ => false

theorem _root_.Tamalean.Spec.GTerm.isDestructorApp_iff {TSig : GTermSignature} [Destructors TSig]
    {u : GTerm TSig} :
    u.isDestructorApp = true ↔ ∃ d args, u = .func d args ∧ TSig.isDestructor d = true := by
  cases u <;> simp [GTerm.isDestructorApp]

/-- **The stuck terms of a trace**: the destructor applications its steps conclude `KU` of, without
duplicates. -/
def stuckTerms (T : GTheory Sig) (dt : GDetailedTrace Sig) : List Sig.GTerm :=
  ((dt.flatMap fun st => st.lawfulRule.rule.conclusions.filterMap fun C =>
      match C with
      | .KU p => some (T.normTerm (p.eval st.valuation))
      | _ => none).filter GTerm.isDestructorApp).dedup

theorem stuckTerms_stuckList (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    T.StuckList (stuckTerms T dt) where
  nodup := List.nodup_dedup _
  heads u hu := by
    rw [stuckTerms, List.mem_dedup, List.mem_filter] at hu
    exact GTerm.isDestructorApp_iff.mp hu.2
  normal u hu := by
    rw [stuckTerms, List.mem_dedup, List.mem_filter, List.mem_flatMap] at hu
    obtain ⟨⟨st, -, hu⟩, -⟩ := hu
    obtain ⟨C, -, hC⟩ := List.mem_filterMap.mp hu
    cases C <;> simp only [reduceCtorEq, Option.some.injEq] at hC
    rw [← hC]
    exact T.normTerm_idempotent _

theorem mem_stuckTerms {T : GTheory Sig} {dt : GDetailedTrace Sig} {st : GStep Sig}
    (hst : st ∈ dt) (hth : st.theory = T) {u : Sig.GTerm} (hu : GFact.KU u ∈ st.conclusion)
    (hd : ∃ d args, u = .func d args ∧ Sig.isDestructor d = true) : u ∈ stuckTerms T dt := by
  rw [stuckTerms, List.mem_dedup, List.mem_filter, List.mem_flatMap]
  refine ⟨⟨st, hst, ?_⟩, GTerm.isDestructorApp_iff.mpr hd⟩
  obtain ⟨p, hp, hpu⟩ := mem_conclusion_KU.mp hu
  rw [hth] at hpu
  exact List.mem_filterMap.mpr ⟨_, hp, by
    show some (T.normTerm (p.eval st.valuation)) = some u
    rw [hpu]⟩

/-- **The bound above which the stand-ins are taken**: longer than every constant of the normal
forms of the registry's rules' concrete terms, of the terms `avoid`, and of the terms the side
conditions of the steps of `dt` read. -/
def standInBound (registry : GRuleRegistry Sig) [RegistryCarrier registry] (avoid : List Sig.GTerm)
    (dt : GDetailedTrace Sig) : Nat :=
  (registry.rules.map fun lr =>
      (lr.rule.concretes.map GTerm.constBound).sum).sum +
    (avoid.map GTerm.constBound).sum +
    (dt.map fun st => (st.lawfulRule.rule.sideConditions.map fun c =>
      (registry.theory.normTerm (c.pattern.eval st.valuation)).constBound).sum).sum

theorem constBound_le_standInBound_rule {avoid : List Sig.GTerm} {dt : GDetailedTrace Sig}
    {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) {t : Sig.GTerm}
    (ht : t ∈ lr.rule.concretes) :
    t.constBound ≤ standInBound registry avoid dt := by
  have h1 := le_sum_of_mem_nat (List.mem_map_of_mem (f := GTerm.constBound) ht)
  have h2 := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun lr : GLawfulProtocolRule Sig =>
    (lr.rule.concretes.map GTerm.constBound).sum) h)
  unfold standInBound
  omega

theorem constBound_le_standInBound_avoid {avoid : List Sig.GTerm} {dt : GDetailedTrace Sig}
    {t : Sig.GTerm} (h : t ∈ avoid) : t.constBound ≤ standInBound registry avoid dt := by
  have := le_sum_of_mem_nat (List.mem_map_of_mem (f := GTerm.constBound) h)
  unfold standInBound
  omega

theorem constBound_le_standInBound_side {avoid : List Sig.GTerm} {dt : GDetailedTrace Sig}
    {st : GStep Sig} (hst : st ∈ dt) {c : GTermCondition Sig.toGTermSignature}
    (hc : c ∈ st.lawfulRule.rule.sideConditions) :
    (registry.theory.normTerm (c.pattern.eval st.valuation)).constBound ≤
      standInBound registry avoid dt := by
  have h1 := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun c : GTermCondition _ =>
    (registry.theory.normTerm (c.pattern.eval st.valuation)).constBound) hc)
  have h2 := le_sum_of_mem_nat (List.mem_map_of_mem (f := fun st : GStep Sig =>
    (st.lawfulRule.rule.sideConditions.map fun c =>
      (registry.theory.normTerm (c.pattern.eval st.valuation)).constBound).sum) hst)
  unfold standInBound
  omega

/-! ## The simulation -/

/-- **Every trace of the registry with destructor constructions is simulated by a trace of the
registry, up to swapping its stuck terms with stand-ins.**  For a registry meeting the bridge's
requirements and a valid (fresh-unique) trace of its registry with destructor constructions, there
is a renaming of normal forms, the swap of the trace's stuck terms with stand-ins followed by
normalization (`GTheory.SwapLaw.renaming`), that fixes the normal form of every constructor-only
term of `avoid`, and a valid trace of the registry whose labels without `KU` actions are the
original's, renamed. -/
theorem simulate (hr : Requirements registry) (avoid : List Sig.GTerm)
    (havoid : ∀ t ∈ avoid, t.constructorOnly = true) {dt₀ : GDetailedTrace Sig}
    (htr : registry.withDestructorConstructions.DetailedTraces dt₀) (hfu : dt₀.FreshUnique) :
    ∃ β : NormalRenaming registry.theory,
      (∀ t ∈ avoid, β.ren (registry.theory.normTerm t) = registry.theory.normTerm t) ∧
      ∃ dt₁, registry.DetailedTraces dt₁ ∧ dt₁.FreshUnique ∧
        dt₁.kuFreeLabels = dt₀.kuFreeLabels.map (Multiset.map (GAction.mapTerms β.ren)) := by
  obtain ⟨s₀, h⟩ := htr
  obtain ⟨Th, G, hc⟩ := hr.normal.ground
  have hL := stuckTerms_stuckList registry.theory dt₀
  set N := standInBound registry avoid dt₀ + groundBound G
  have hb : GroundBounded G N := groundBounded_of_le (by omega)
  have hfixR : ∀ lr ∈ registry.rules, ∀ t ∈ lr.rule.concretes,
      GTerm.swapNorm registry.theory (stuckTerms registry.theory dt₀) N
        (registry.theory.normTerm t) = registry.theory.normTerm t := fun lr hlr t ht =>
    GTerm.swapNorm_normTerm_id hc hb (hr.concretes_constructorOnly hlr t ht)
      (le_trans (constBound_le_standInBound_rule (avoid := avoid) (dt := dt₀) hlr ht)
        (by omega))
  have hfit : ∀ st ∈ dt₀, StepFits registry.theory (stuckTerms registry.theory dt₀) N st :=
    fun st hst =>
      { sides := fun c hsc => le_trans
          (constBound_le_standInBound_side (registry := registry) (avoid := avoid) hst hsc)
          (by omega)
        stuck := fun u hu hd => mem_stuckTerms hst (h.step_theory st hst) hu hd }
  obtain ⟨dt₁, s₁, h₁, -, hlab⟩ := simulate_run hr hc hL hb hfixR h hfit
  refine ⟨hc.renaming hL N hb, fun t ht => GTerm.swapNorm_normTerm_id hc hb (havoid t ht)
    (le_trans (constBound_le_standInBound_avoid (registry := registry) (dt := dt₀) ht)
      (by omega)), dt₁, ⟨s₁, h₁⟩, ?_, hlab⟩
  exact GDetailedTrace.freshUnique_of_kuFreeLabels_map
    (hc.renaming hL N hb).injective hlab hfu

end DestructorConstructions

end Tamalean.Metatheory
