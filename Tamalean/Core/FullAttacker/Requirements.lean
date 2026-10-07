import Tamalean.Core.FullAttacker.Swap
import Tamalean.Core.FullAttacker.Registry
import Tamalean.Core.NonRedundant.DeconstructionFirst
import Tamalean.Core.Theory.DestructorLayerSound

/-!
# What the bridge to the full attacker needs of a model

The bridge turns a trace of the full registry, whose attacker also applies destructors, into one
of the registry.  It replaces each destructor construction by steps of the registry's attacker, and
for that it needs to know three things of the model, collected in
`DestructorConstructions.Requirements` and decided once per model:

* **what a destructor application normalizes to** (`GTheory.DestructorNormal`): at normal arguments,
  either the application itself (a stuck term, swapped with a stand-in that `pub` builds), or the
  instance of the right-hand side of one of the model's destructor equations, whose left-hand side
  the arguments match.  The carrier the frontend builds for a model without an equational builtin
  has this property (`GTheory.destructorNormal_withDestructors`);
* **where the attacker's knowledge comes from**, as deconstruction before construction needs it
  (`DeconstructionFirst.Requirements`): a structural normalizer, the attacker's rules the only ones
  concluding knowledge, `coerce` among them.  So a `KU` of an application without its `KD` was
  built by the construction at its head, whose arguments the attacker knows
  (`DestructorConstructions.ku_args_of_not_kd`);
* **that the deconstruction rules reach every equation's result** (`topWalkB`): from the top of each
  equation `d(p₁, …, pₙ) = y`, the walk down the argument containing `y` finds, at every level the
  attacker did not build himself, a deconstruction rule of the registry
  (`DeconstructionFirst.walkClosed`).  Tamarin's deconstruction rules are exactly those
  (`AttackerRules.kdRulesOf`).

Besides, `pub` is a rule (it builds the stand-ins) and the side conditions' patterns are
constructor-only (so that a step fired at swapped values keeps them).

**The walk** (`DestructorConstructions.walk`) is the simulation of a destructor construction that
reduces: from the arguments, which the attacker knows by construction, it descends the equation;
at the first level whose term the attacker has received (its `KD` is there) it fires the covering
deconstruction rule and `coerce`, and where he built the term himself it descends into its
arguments, which he then knows.  The decisions read the simulated state, not the original trace.
-/

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

/-! ## The normalizer at destructor applications -/

/-- **The normalizer at a destructor application, read through the destructor equations `D`**:
at normal arguments it either leaves the application alone (a stuck term), or the arguments are an
instance of the left-hand side of an equation of `D` for that destructor, and the normal form is
the instance of its right-hand side. -/
structure GTheory.DestructorNormal (T : GTheory Sig) (D : DestructorRules Sig.toGTermSignature) :
    Prop where
  dest : ∀ d, Sig.isDestructor d = true → ∀ args : List Sig.GTerm,
    (∀ a ∈ args, T.normTerm a = a) →
      T.normTerm (.func d args) = .func d args ∨
        ∃ r ∈ D.rules, r.head = d ∧ ∃ σ : Sig.TermValuation,
          args = r.args.map (·.eval σ) ∧ T.normTerm (.func d args) = r.rhs.eval σ

/-- **The carrier of a base theory with the destructor equations layered on it reads them**, when
every destructor symbol is opaque to the base (as every symbol is to the empty theory). -/
theorem GTheory.destructorNormal_withDestructors (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hop : ∀ f, Sig.isDestructor f = true → R.isOpaque f = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).DestructorNormal D := by
  constructor
  intro d hdes args hargs
  have hn : ∀ t, (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm t =
      norm (destrTop R D) t := fun _ => rfl
  simp only [hn] at hargs ⊢
  have hmap : args.map (norm (destrTop R D)) = args := by
    conv_rhs => rw [← List.map_id args]
    exact List.map_congr_left hargs
  rw [norm_func, hmap]
  have hcanon : ∀ a ∈ args, Canon R.top a := fun a ha =>
    canon_c_to_r R D (hargs a ha ▸ canon_norm (destrTop_topCanon R D hc hd) a)
  cases hr : D.ruleFor d with
  | none =>
      left
      rw [destrTop_of_none R D hr, top_opaque_id R (hop d hdes) hcanon]
  | some r =>
      obtain ⟨hrm, hhead⟩ := D.ruleFor_some hr
      cases hm : dmatchList r.args args [] with
      | none =>
          left
          rw [destrTop_of_nomatch R D hr hm, top_opaque_id R (hop d hdes) hcanon]
      | some σ =>
          right
          exact ⟨r, hrm, hhead, DBind.toVal σ,
            (dmatchList_sound hm σ (DBind.Extends.refl σ)).symm, destrTop_of_match R D hr hm⟩

/-- **The carrier the frontend builds for a model without an equational builtin** reads its
destructor equations. -/
theorem GTheory.destructorNormal_ofRTheoryCS (D : DestructorRules Sig.toGTermSignature)
    (hc : (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature)).Composable)
    (hd : D.DisjointFrom (RTheory.ofAC (AC.ACSpec.empty Sig.toGTermSignature))) (hop) :
    (GTheory.ofRTheoryCS (RTheory.withDestructors (RTheory.ofAC (AC.ACSpec.empty _)) D hc hd)
      hop).DestructorNormal D :=
  ⟨(GTheory.destructorNormal_withDestructors _ D hc hd (fun _ _ => rfl)).dest⟩

namespace DestructorConstructions

open DeconstructionFirst

/-! ## The requirements -/

/-- **The walk from the top of a destructor equation `d(p₁, …, pₙ) = y` is closed**: its argument
patterns are constructor-only, and the walk down the argument containing `y` finds a covering
deconstruction rule of `rules` wherever the attacker may have received the term
(`DeconstructionFirst.walkClosed`, from the application `d(p₁, …, pₙ)` with no keys). -/
def topWalkB (rules : List (GLawfulProtocolRule Sig)) (r : GRewriteRule Sig.toGTermSignature) :
    Bool :=
  r.args.all GTermPattern.constructorOnly &&
    walkClosed rules r.rhs (walkFuel + 1) (.func r.head r.args) []

/-- The side conditions of the rule have constructor-only patterns. -/
def sideConditionsConstructorOnly (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.sideConditions.all (·.pattern.constructorOnly)

/-- **What the bridge to the full attacker needs of a registry**, for its destructor equations
`D`: the requirements of deconstruction before construction (a structural normalizer, the
attacker's rules the only ones concluding knowledge, `coerce`, constructor-only rules); `pub`;
constructor-only side conditions; and a closed walk from the top of every equation (`topWalkB`). -/
def okB (registry : GRuleRegistry Sig) (D : DestructorRules Sig.toGTermSignature) : Bool :=
  DeconstructionFirst.okB registry && decide (AttackerRules.pub Sig ∈ registry.rules) &&
    registry.rules.all sideConditionsConstructorOnly && D.rules.all (topWalkB registry.rules)

/-- **A registry's evidence that the bridge to its full attacker applies**: its destructor
equations, the decided check (`okB`), and that its normalizer reads them at destructor
applications (`GTheory.DestructorNormal`; for a generated model without an equational builtin,
`GTheory.destructorNormal_ofRTheoryCS`). -/
structure Requirements (registry : GRuleRegistry Sig) : Type where
  destructors : DestructorRules Sig.toGTermSignature
  ok : okB registry destructors = true
  normal : registry.theory.DestructorNormal destructors

namespace Requirements

variable {registry : GRuleRegistry Sig} (hr : Requirements registry)
include hr

private theorem parts : DeconstructionFirst.okB registry = true ∧
    AttackerRules.pub Sig ∈ registry.rules ∧
    (∀ lr ∈ registry.rules, sideConditionsConstructorOnly lr = true) ∧
    ∀ r ∈ hr.destructors.rules, topWalkB registry.rules r = true := by
  have h := hr.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

/-- The requirements of deconstruction before construction. -/
def deconstructionFirst : DeconstructionFirst.Requirements registry := ⟨hr.parts.1⟩

theorem structural : registry.theory.ConstructorStructural := hr.deconstructionFirst.structural

theorem pub_mem : AttackerRules.pub Sig ∈ registry.rules := hr.parts.2.1

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := hr.deconstructionFirst.coerce_mem

theorem rule_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules) :
    lr.rule.constructorOnly = true :=
  hr.deconstructionFirst.constructorOnly lr h

theorem sideCondition_constructorOnly {lr : GLawfulProtocolRule Sig} (h : lr ∈ registry.rules)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ lr.rule.sideConditions) :
    c.pattern.constructorOnly = true :=
  List.all_eq_true.mp (hr.parts.2.2.1 lr h) c hc

theorem topWalk {r : GRewriteRule Sig.toGTermSignature} (h : r ∈ hr.destructors.rules) :
    (∀ p ∈ r.args, p.constructorOnly = true) ∧
      walkClosed registry.rules r.rhs (walkFuel + 1) (.func r.head r.args) [] = true := by
  have := hr.parts.2.2.2 r h
  simp only [topWalkB, Bool.and_eq_true, List.all_eq_true] at this
  exact this

end Requirements

/-! ## Where the knowledge of an application comes from -/

variable {registry : GRuleRegistry Sig}

/-- **The `KU` of an application without its `KD` came from the construction at its head**: on a
reachable state of a registry meeting the requirements of deconstruction before construction, the
head is no destructor and the attacker knows every argument.  `coerce` would need the `KD`, which
is persistent; `pub` and `gen_fresh` conclude atoms. -/
theorem ku_args_of_not_kd (hr : DeconstructionFirst.Requirements registry)
    {pre : GDetailedTrace Sig} {s : GState Sig} (hpre : GSteps registry initialState pre s)
    {f : Sig.FunSym} {bs : List Sig.GTerm} (hku : GFact.KU (.func f bs) ∈ s.persistent)
    (hkd : GFact.KD (.func f bs) ∉ s.persistent) :
    Sig.isDestructor f = false ∧ ∀ b ∈ bs, GFact.KU b ∈ s.persistent := by
  obtain ⟨st, hst, hcj⟩ := concluded_of_mem hpre (GState.mem_def.mpr (.inr hku))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hst
  obtain ⟨s₁, s₂, htake, htrans⟩ := hpre.decompose hj
  have hth := htrans.theory_eq
  have hs : (pre[j]'hj).theory.ConstructorStructural := hth ▸ hr.structural
  -- a persistent premise of the step at `j` is in `s`
  have early : ∀ F ∈ (pre[j]'hj).premise, F.isPersistent = true → F ∈ s.persistent :=
    fun F hF hp => by
      obtain ⟨m, hm, -, hc, -, -⟩ := fact_origin htake (htrans.premise_avail F hF)
      exact hpre.concluded_mem (List.getElem_mem hm) hc hp
  rcases ku_classified (hr.ruleOk htrans.rule_mem) (concludesKU_of_mem hcj) with
    hco | hpub | hgf | ⟨g, hg, hrule⟩
  · -- `coerce`: its `KD` premise is persistent, so it is in `s`
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.coerce Sig).rule := by rw [hco]
    have hcj' := hcj
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU', GFact.KU.injEq] at hcj'
    have hkdp : GFact.KD (.func f bs) ∈ (pre[j]'hj).premise := by
      rw [hcj', GStep.premise, hcr]
      simp [AttackerRules.coerce, evalT_KD']
    exact hkd (early _ hkdp rfl)
  · -- `pub` concludes a public name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.pub Sig).rule := by rw [hpub]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hc := htrans.side (.isConst AttackerRules.x) (by rw [hcr]; simp [AttackerRules.pub])
    simp only [GTermCondition.evalT] at hc
    rw [GFact.KU.injEq] at hcj
    rw [← hcj] at hc
    exact hc
  · -- `gen_fresh` concludes a fresh name
    exfalso
    have hcr : (pre[j]'hj).lawfulRule.rule = (AttackerRules.genFresh Sig).rule := by rw [hgf]
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    have hfr : GFact.Fr (.func f bs) ∈ (pre[j]'hj).premise := by
      rw [GStep.premise, hcr]
      rw [GFact.KU.injEq] at hcj
      simp [AttackerRules.genFresh, GFactPattern.evalT, (pre[j]'hj).theory.normFact_eq,
        GFactPattern.eval, GFact.mapTerms, hcj]
    exact reachable_Fr_isFresh registry hr.freshPayload htake (htrans.premise_avail _ hfr)
  · -- `ku_g`: the arguments are its premises
    have hcr : (pre[j]'hj).lawfulRule.rule = AttackerRules.kuApplyRule Sig g := hrule
    rw [mem_conclusion_of_eq (by rw [hcr]; rfl), evalT_KU'] at hcj
    rw [GFact.KU.injEq, GTermPattern.eval_func, hs.argwise g hg, GTerm.func.injEq] at hcj
    obtain ⟨rfl, hargs⟩ := hcj
    refine ⟨hg, fun b hb => ?_⟩
    rw [hargs, List.map_map, List.mem_map] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    have hpq : GFactPattern.KU q ∈ (pre[j]'hj).lawfulRule.rule.premises := by
      rw [hcr]
      simp only [AttackerRules.kuApplyRule]
      exact List.mem_map.mpr ⟨q, hq, rfl⟩
    have hprem : GFact.KU ((pre[j]'hj).theory.normTerm (q.eval (pre[j]'hj).valuation)) ∈
        (pre[j]'hj).premise :=
      GStep.mem_premise.mpr ⟨_, hpq, evalT_KU' q⟩
    simpa [Function.comp_def] using early _ hprem rfl

/-! ## Firing a step without linear facts -/

/-- **A step without linear premises or conclusions fires where its persistent premises are**,
and adds its conclusions. -/
theorem fire_persistent {t : GState Sig} {st : GStep Sig} (hmem : st.lawfulRule ∈ registry.rules)
    (htheory : st.theory = registry.theory) (hside : st.sideConditionsHold)
    (hl : filterLinear st.premise = 0) (hpers : filterPersistent st.premise ⊆ t.persistent)
    (hcl : filterLinear st.conclusion = 0) :
    GTransition registry t st ⟨t.linear, t.persistent ∪ filterPersistent st.conclusion⟩ :=
  GTransition.mk' st t hmem htheory hside hpers (by cases t; simp [hl]) (by simp [hcl])

theorem mem_filterPersistent {fs : Multiset (GFact Sig)} {f : GFact Sig} :
    f ∈ filterPersistent fs ↔ f ∈ fs ∧ f.isPersistent = true := by
  simp [filterPersistent]

theorem filterLinear_eq_zero {fs : Multiset (GFact Sig)}
    (h : ∀ f ∈ fs, f.isPersistent = true) : filterLinear fs = 0 :=
  Multiset.filter_eq_nil.mpr fun f hf => by simp [h f hf]

/-- Steps that log only `KU` add nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_eq_nil_of_ku :
    ∀ {blk : GDetailedTrace Sig}, (∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true) →
      blk.kuFreeLabels = []
  | [], _ => rfl
  | st :: blk, h => by
      rw [show st :: blk = [st] ++ blk from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        kuFreeLabels_eq_nil_of_ku (fun st' hst' => h st' (List.mem_cons_of_mem _ hst')),
        List.nil_append]

/-! ## The walk down an equation -/

/-- A closed walk from a term that is not the result starts at an application. -/
theorem walkClosed_func {rules : List (GLawfulProtocolRule Sig)} {ρ p : Sig.GTermPattern}
    {n : Nat} {keys : List Sig.GTermPattern} (h : walkClosed rules ρ n p keys = true)
    (hne : p ≠ ρ) : ∃ f cs, p = .func f cs := by
  cases n with
  | zero => simp [walkClosed] at h
  | succ n =>
      obtain ⟨f, cs, -, -, hp, -⟩ := walkClosed_succ h hne
      exact ⟨f, cs, hp⟩

variable {L : List Sig.GTerm} {N : Nat}

/-- **The walk down an equation, read off the simulated state** (the simulation of a destructor
construction that reduces).  At the application `f(c₁, …, cₙ)` with the keys `keys`, all of whose
arguments and keys the attacker knows (swapped, in the run `s` of the registry), and from which the
walk to the result `ρ` is closed: some steps of the registry's attacker, without linear facts and
logging only `KU`, lead to a state with the `KU` of the swapped result.  At the argument `q` on the
path, the result is known, or the attacker received `q` (its `KD` is there) and the covering
deconstruction rule fires, followed by `coerce`, or he built `q`, and the walk descends into its
arguments, which he then knows (`ku_args_of_not_kd`). -/
theorem walk (hr : DeconstructionFirst.Requirements registry) (hL : registry.theory.StuckList L)
    (hN : ∀ lr ∈ registry.rules, lr.rule.constBound ≤ N)
    {pre : GDetailedTrace Sig} {s : GState Sig} (hpre : GSteps registry initialState pre s)
    (σ : Sig.TermValuation) (ρ : Sig.GTermPattern) :
    ∀ (n : Nat) (f : Sig.FunSym) (cs keys : List Sig.GTermPattern),
      walkClosed registry.rules ρ n (.func f cs) keys = true →
      GTermPattern.func f cs ≠ ρ →
      (∀ c ∈ cs, c.constructorOnly = true) →
      (∀ c ∈ cs, GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (c.eval σ))) ∈
        s.persistent) →
      (∀ k ∈ keys, GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (k.eval σ))) ∈
        s.persistent) →
      ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
        s.persistent ⊆ s'.persistent ∧
        GFact.KU (GTerm.swapStuck L N (registry.theory.normTerm (ρ.eval σ))) ∈ s'.persistent ∧
        ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true := by
  have hs := hr.structural
  set T := registry.theory with hT
  set β := GTerm.swapStuck L N with hβ
  intro n
  induction n with
  | zero => intro f cs keys hw; simp [walkClosed] at hw
  | succ n ih =>
    intro f cs keys hw hne hco hcs hkeys
    -- the result is already known: no step
    have done : GFact.KU (β (T.normTerm (ρ.eval σ))) ∈ s.persistent →
        ∃ blk s', GSteps registry s blk s' ∧ s'.linear = s.linear ∧
          s.persistent ⊆ s'.persistent ∧
          GFact.KU (β (T.normTerm (ρ.eval σ))) ∈ s'.persistent ∧
          ∀ st ∈ blk, ∀ a ∈ st.label, a.isKU = true :=
      fun h => ⟨[], s, .refl s, rfl, fun _ hf => hf, h, by simp⟩
    obtain ⟨f', cs', i, q, hp, -, hq, hw⟩ := walkClosed_succ hw hne
    simp only [GTermPattern.func.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hqcs : q ∈ cs := List.mem_of_getElem? hq
    have hkeys' : ∀ k ∈ keys ++ cs.eraseIdx i,
        GFact.KU (β (T.normTerm (k.eval σ))) ∈ s.persistent := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hkeys k hk
      · exact hcs k (List.mem_of_mem_eraseIdx hk)
    rcases hw with hqρ | hρk | ⟨hcov, hw⟩
    · subst hqρ
      exact done (hcs _ hqcs)
    · exact done (hkeys' ρ (List.contains_iff_mem.mp hρk))
    · by_cases hqρ : q = ρ
      · subst hqρ
        exact done (hcs _ hqcs)
      obtain ⟨lr, hlr⟩ := Option.isSome_iff_exists.mp hcov
      obtain ⟨hmem, hcv⟩ := coverRule?_spec hlr
      obtain ⟨hact, hsc, hcc, hprem⟩ := covers_spec hcv
      have hlrco := hr.constructorOnly lr hmem
      simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hlrco
      by_cases hkd : GFact.KD (β (T.normTerm (q.eval σ))) ∈ s.persistent
      · -- the attacker received `q`: the covering rule, then `coerce`
        let v : Sig.TermValuation := fun x => β (T.normTerm (σ x))
        let st₁ : GStep Sig := ⟨lr, v, T⟩
        have hpat : ∀ P ∈ lr.rule.premises, P.evalT T v = (P.evalT T σ).mapTerms β :=
          fun P hP => GFactPattern.evalT_swapStuck hs hL P (hlrco.1.1 P hP)
            (le_trans (GProtocolRule.constBound_premise hP) (hN lr hmem)) σ
        have hprem₁ : ∀ F ∈ st₁.premise, F.isPersistent = true ∧ F ∈ s.persistent := by
          intro F hF
          obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hF
          show (P.evalT T v).isPersistent = true ∧ P.evalT T v ∈ s.persistent
          rw [hpat P hP]
          rcases hprem P hP with rfl | ⟨k, hk, rfl⟩
          · simp only [evalT_KD', GFact.mapTerms, GFact.KD_isPersistent, true_and]
            exact hkd
          · simp only [evalT_KU', GFact.mapTerms, GFact.KU_isPersistent, true_and]
            exact hkeys' k hk
        have hconc₁ : st₁.conclusion = {GFact.KD (β (T.normTerm (ρ.eval σ)))} := by
          have hρco : ρ.constructorOnly = true := by
            have := hlrco.2 (.KD ρ) (by rw [hcc]; exact List.mem_singleton_self _)
            simpa using this
          have hρb : ρ.constBound ≤ N := le_trans
            (GProtocolRule.constBound_conclusion (r := lr.rule) (F := .KD ρ)
              (by rw [hcc]; exact List.mem_singleton_self _)) (hN lr hmem)
          show (↑(lr.rule.conclusions.map (·.evalT T v)) : Multiset (GFact Sig)) = _
          rw [hcc]
          simp only [List.map_cons, List.map_nil, evalT_KD']
          rw [GTermPattern.normTerm_eval_swapStuck hs hL ρ hρco hρb σ]
          rfl
        have ht₁ := fire_persistent (registry := registry) (t := s) (st := st₁) hmem rfl
          (by intro c hc; simp [st₁, hsc] at hc)
          (filterLinear_eq_zero fun F hF => (hprem₁ F hF).1)
          (fun F hF => (hprem₁ F (mem_filterPersistent.mp hF).1).2)
          (by rw [hconc₁]; exact filterLinear_eq_zero (by simp))
        set s₁ : GState Sig := ⟨s.linear, s.persistent ∪ filterPersistent st₁.conclusion⟩
        have hkd₁ : GFact.KD (β (T.normTerm (ρ.eval σ))) ∈ s₁.persistent :=
          Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hconc₁]; simp, rfl⟩)
        -- `coerce` at the swapped result
        have hnorm : T.normTerm (β (T.normTerm (ρ.eval σ))) = β (T.normTerm (ρ.eval σ)) :=
          GTerm.swapStuck_normal hs hL _ (T.normTerm_idempotent _)
        let st₂ : GStep Sig :=
          ⟨AttackerRules.coerce Sig, fun _ => β (T.normTerm (ρ.eval σ)), T⟩
        have hprem₂ : st₂.premise = {GFact.KD (β (T.normTerm (ρ.eval σ)))} := by
          simp [st₂, GStep.premise, AttackerRules.coerce, evalT_KD', hnorm]
        have hconc₂ : st₂.conclusion = {GFact.KU (β (T.normTerm (ρ.eval σ)))} := by
          simp [st₂, GStep.conclusion, AttackerRules.coerce, evalT_KU', hnorm]
        have ht₂ := fire_persistent (registry := registry) (t := s₁) (st := st₂) hr.coerce_mem rfl
          (by intro c hc; simp [st₂, AttackerRules.coerce] at hc)
          (by rw [hprem₂]; exact filterLinear_eq_zero (by simp))
          (by
            rw [hprem₂]
            intro F hF
            rw [mem_filterPersistent, Multiset.mem_singleton] at hF
            rw [hF.1]
            exact hkd₁)
          (by rw [hconc₂]; exact filterLinear_eq_zero (by simp))
        refine ⟨[st₁, st₂], _, ((GSteps.single ht₁).append (GSteps.single ht₂)), rfl,
          fun F hF => Finset.mem_union_left _ (Finset.mem_union_left _ hF),
          Finset.mem_union_right _ (mem_filterPersistent.mpr ⟨by rw [hconc₂]; simp, rfl⟩), ?_⟩
        intro st hst a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha
          simp [st₁, hact] at hA
        · obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
          simp only [st₂, AttackerRules.coerce, List.mem_singleton] at hA
          subst hA
          rw [evalT_actKU']
          rfl
      · -- the attacker built `q`: descend into its arguments
        obtain ⟨g, cs'', rfl⟩ := walkClosed_func hw hqρ
        have hqco := hco _ hqcs
        rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hqco
        have hg : Sig.isDestructor g = false := by simpa using hqco.1
        have hform : β (T.normTerm ((GTermPattern.func g cs'').eval σ)) =
            .func g (cs''.map fun c => β (T.normTerm (c.eval σ))) := by
          rw [GTermPattern.eval_func, hs.argwise g hg, hβ, GTerm.swapStuck_ctor hg, List.map_map,
            List.map_map]
          rfl
        have hku := hcs _ hqcs
        rw [hform] at hku hkd
        obtain ⟨-, hargs⟩ := ku_args_of_not_kd hr hpre hku hkd
        exact ih g cs'' (keys ++ cs.eraseIdx i) hw hqρ hqco.2
          (fun c hc => hargs _ (List.mem_map.mpr ⟨c, hc, rfl⟩)) hkeys'

end DestructorConstructions

end Tamalean.Core
