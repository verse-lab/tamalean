module

public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Theory.NamesKept
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.DestructorFreeSound

/-!
# A fresh name of a reachable fact was drawn before

On a registry whose rules build every term of their conclusions from what their premises keep
(`GRuleRegistry.argwiseBoundB`, Tamarin's check of a rule's variables on its abstraction of the
premises), a fresh name passes from the facts a step consumes or reads to the facts it concludes,
and from nowhere else: every fresh name of a reachable fact but its own `Fr` was drawn by an
earlier step, which consumed its `Fr` (`fresh_drawn`).

* **The walk** (`GTermPattern.boundBy_fresh`): a fresh name of the normal form of an instance of a
  pattern built from admitted patterns is one of the normal form of an admitted pattern, where the
  carrier puts the fresh names of an application's normal form into its arguments' normal forms.
  Every carrier with the law of fresh subterms does (`NormFreshSubterm`), and every carrier that
  keeps the names (`GTheory.NamesKept`) does at the applications without destructors that a
  constructor-only rule's instances are, whose arguments have constructible normal forms
  (`GTermPattern.coveredBy_constructible`).
* **A step** (`GTransition.fresh_of_conclusion`): a subterm a premise keeps below argument-wise
  symbols normalizes to a subterm of the premise's term, and one below the carrier's union to the
  comb of elements of it (`GTermPattern.argwiseSubterms_transfer`), so its fresh names are the
  premise's; a public variable normalizes to a public name; `fr` concludes the resource of the name it draws.  So a
  fresh name of a conclusion of a step is one of a premise of it, but in the `Fr` that `fr`
  concludes (`NamesFromPremises`).
* **The trace** (`fresh_drawn`): by strong induction along the trace, the fact was concluded by an
  earlier step (`fact_origin`), whose premise with the name is its `Fr`, consumed there, or a fact
  reachable before it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-! ## The walk -/

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

@[simp] theorem boundByList_eq (keep : GTermPattern TSig → Bool) (ps : List (GTermPattern TSig)) :
    boundByList keep ps = ps.all (boundBy keep) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [boundByList, ih]

theorem boundBy_func (keep : GTermPattern TSig → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (GTermPattern.func f args).boundBy keep = (keep (.func f args) || args.all (boundBy keep)) := by
  rw [show (GTermPattern.func f args).boundBy keep =
      (keep (.func f args) || boundByList keep args) from rfl, boundByList_eq]

/-- A pattern built from admitted patterns is covered by them. -/
theorem coveredBy_of_boundBy (keep : GTermPattern TSig → Bool) :
    ∀ p : GTermPattern TSig, p.boundBy keep = true → p.coveredBy keep = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => exact id
  | fresh _ => intro _; rfl
  | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [boundBy_func, Bool.or_eq_true, List.all_eq_true] at h
      rw [coveredBy_func, Bool.or_eq_true, List.all_eq_true]
      exact h.imp id fun h a ha => ih a ha (h a ha)

/-- **A fresh name of an instance of a pattern built from admitted patterns is one of an admitted
pattern's instance**, after normalization, where normalization puts the fresh names of an
application at which the walk descends into its arguments (`hfun`), at the patterns of a class
`Q` closed under arguments. -/
theorem boundBy_fresh {T : GTheory Sig} (tv : Sig.TermValuation)
    {keep : Sig.GTermPattern → Bool} {n : Nat} {Q : Sig.GTermPattern → Prop}
    (hQ : ∀ f args, Q (.func f args) → ∀ a ∈ args, Q a)
    (hfun : ∀ f (args : List Sig.GTermPattern), Q (.func f args) →
      args.all (boundBy keep) = true →
      (GTerm.fresh n).IsSubterm (T.normTerm ((GTermPattern.func f args).eval tv)) →
      ∃ a ∈ args, (GTerm.fresh n).IsSubterm (T.normTerm (a.eval tv))) :
    ∀ p : Sig.GTermPattern, Q p → p.boundBy keep = true →
      (GTerm.fresh n).IsSubterm (T.normTerm (p.eval tv)) →
      ∃ q, keep q = true ∧ (GTerm.fresh n).IsSubterm (T.normTerm (q.eval tv)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _ hb hs; exact ⟨_, hb, hs⟩
  | fresh _ => intro _ hb hs; exact ⟨_, hb, hs⟩
  | const c =>
      intro _ _ hs
      change (GTerm.fresh n).IsSubterm (T.normTerm (.const c)) at hs
      rw [T.atomsFixed.2] at hs
      cases hs
  | func f args ih =>
      intro hq hb hs
      rw [boundBy_func, Bool.or_eq_true] at hb
      rcases hb with hb | hb
      · exact ⟨_, hb, hs⟩
      obtain ⟨a, ha, hsa⟩ := hfun f args hq hb hs
      exact ih a ha (hQ f args hq a ha) (List.all_eq_true.mp hb a ha) hsa

end GTermPattern

/-! ## A step -/

namespace GProtocolRule

theorem mem_publicMetas {r : GProtocolRule Sig} {m : TermMetaId} (h : m ∈ r.publicMetas) :
    GTermCondition.isConst (.metaVar m) ∈ r.sideConditions := by
  rw [publicMetas, List.mem_filterMap] at h
  obtain ⟨c, hc, hsome⟩ := h
  match c with
  | .isConst (.metaVar m') => simp only [Option.some.injEq] at hsome; subst hsome; exact hc
  | .isFresh _ | .isConst (.fresh _) | .isConst (.const _) | .isConst (.func _ _) =>
      simp at hsome

end GProtocolRule

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **What a step keeps**: the normal form of a subterm its premises keep below argument-wise
symbols, or below the carrier's union, has every property of a premise's term that is closed under
subterms and under the union (`GTermPattern.argwiseSubterms_transfer`), and that of a public
variable is a public name. -/
theorem GTransition.boundKept_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {union : Option Sig.FunSym}
    (hgate : ∀ u ∈ union, registry.theory.UnionGate u) {s s' : GState Sig}
    {st : GStep Sig} (h : GTransition registry s st s') {q : Sig.GTermPattern}
    (hq : st.lawfulRule.rule.boundKept (registry.theory.keptAt union) q = true) :
    (∃ F ∈ st.premise, ∃ t ∈ F.terms, ∀ {P : Sig.GTerm → Prop},
      (∀ {a b : Sig.GTerm}, a.IsSubterm b → P b → P a) →
      (∀ u ∈ union, ∀ a b : Sig.GTerm, P a → P b → P (.func u [a, b])) →
      P t → P (registry.theory.normTerm (q.eval st.valuation))) ∨
      (registry.theory.normTerm (q.eval st.valuation)).IsConst := by
  have hT := h.theory_eq
  rw [GProtocolRule.boundKept, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
  rcases hq with hq | hq
  · left
    obtain ⟨P, hP, hqP⟩ := List.mem_flatMap.mp hq
    obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hqP
    have hwfr := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
    simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwfr
    refine ⟨P.evalT st.theory st.valuation, GStep.mem_premise.mpr ⟨P, hP, rfl⟩,
      registry.theory.normTerm (p.eval st.valuation), ?_, fun hsub hcomb hp' =>
        GTermPattern.argwiseSubterms_transfer registry.theory hgate hsub hcomb st.valuation p
          (P.wellFormed_eq_termArgs (hwfr.1.1.1 P hP) p hp) hqp hp'⟩
    rw [GFactPattern.terms_evalT, hT]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · right
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hq
    have hs := h.side _ (GProtocolRule.mem_publicMetas hm)
    rw [hT] at hs
    exact hs

/-- A fresh name of an application of two terms is one of theirs. -/
private theorem fresh_subterm_pair {u : Sig.FunSym} {a b : Sig.GTerm} {n : Nat}
    (h : (GTerm.fresh n).IsSubterm (.func u [a, b])) :
    (GTerm.fresh n).IsSubterm a ∨ (GTerm.fresh n).IsSubterm b := by
  cases h with
  | func hm hs =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact .inl hs
      · exact .inr hs

/-- **A fresh name of a conclusion of a step is one of a premise of it**, but in the `Fr` that
`fr` concludes, on a registry whose rules but `fr` build their conclusions from what their premises
keep, where normalization puts the fresh names of an application at which the walk descends into
its arguments (`hfun`), at the patterns of a class `Q` closed under arguments that has the terms
of the rule's conclusions. -/
theorem GTransition.fresh_of_conclusion {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {union : Option Sig.FunSym} (hgate : ∀ u ∈ union, registry.theory.UnionGate u)
    (hb : registry.argwiseBoundB union = true) {s s' : GState Sig} {st : GStep Sig}
    (h : GTransition registry s st s') {n : Nat} {Q : Sig.GTermPattern → Prop}
    (hQ : ∀ f args, Q (.func f args) → ∀ a ∈ args, Q a)
    (hQc : ∀ C ∈ st.lawfulRule.rule.conclusions, ∀ q ∈ C.termArgs, Q q)
    (hfun : ∀ f (args : List Sig.GTermPattern), Q (.func f args) →
      args.all (GTermPattern.boundBy
        (st.lawfulRule.rule.boundKept (registry.theory.keptAt union))) = true →
      (GTerm.fresh n).IsSubterm
        (registry.theory.normTerm ((GTermPattern.func f args).eval st.valuation)) →
      ∃ a ∈ args, (GTerm.fresh n).IsSubterm (registry.theory.normTerm (a.eval st.valuation)))
    {f : GFact Sig} (hf : f ∈ st.conclusion) (hne : f ≠ .Fr (.fresh n)) {t : Sig.GTerm}
    (ht : t ∈ f.terms) (hs : (GTerm.fresh n).IsSubterm t) :
    ∃ P ∈ st.premise, ∃ t' ∈ P.terms, (GTerm.fresh n).IsSubterm t' := by
  have hT := h.theory_eq
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  rw [GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  rw [hT] at hs hne
  have hrule := List.all_eq_true.mp hb _ h.rule_mem
  rw [Bool.or_eq_true, decide_eq_true_eq] at hrule
  rcases hrule with hrule | hfr
  · -- the walk to a kept subterm, then to a premise
    have hqb := List.all_eq_true.mp (List.all_eq_true.mp hrule C hC) q hq
    obtain ⟨k, hk, hsk⟩ :=
      GTermPattern.boundBy_fresh st.valuation hQ hfun q (hQc C hC q hq) hqb hs
    rcases h.boundKept_cases hgate hk with ⟨P, hP, t', ht', htr⟩ | hc
    · refine ⟨P, hP, t', ht', Classical.byContradiction fun hn => ?_⟩
      exact htr (P := fun t => ¬ (GTerm.fresh n).IsSubterm t)
        (fun hab hb hna => hb (hna.trans hab))
        (fun _ _ _ _ ha hb hs' => (fresh_subterm_pair hs').elim ha hb) hn hsk
    · obtain ⟨c, hc'⟩ : ∃ c, registry.theory.normTerm (k.eval st.valuation) = .const c := by
        revert hc
        cases registry.theory.normTerm (k.eval st.valuation) <;> simp [GTerm.IsConst]
      rw [hc'] at hsk
      cases hsk
  · -- `fr` concludes the resource of the name it draws
    exfalso
    have hside := h.side (.isFresh GTermPattern.x) (by rw [hfr]; simp [TextbookAttacker.fr])
    rw [hfr] at hC
    simp only [TextbookAttacker.fr, List.mem_singleton] at hC
    subst hC
    simp only [GFactPattern.termArgs, List.mem_singleton] at hq
    subst hq
    change (st.theory.normTerm (GTermPattern.x.eval st.valuation)).IsFresh at hside
    rw [hT] at hside
    obtain ⟨m, hm⟩ : ∃ m, registry.theory.normTerm (GTermPattern.x.eval st.valuation) =
        .fresh m := by
      revert hside
      cases registry.theory.normTerm (GTermPattern.x.eval st.valuation) <;>
        simp [GTerm.IsFresh]
    rw [hm] at hs
    cases hs
    apply hne
    rw [GFactPattern.evalT, registry.theory.normFact_eq]
    simp only [GFact.eval, GFact.mapTerms]
    exact congrArg GFact.Fr hm

/-! ## The trace -/

/-- **Every fresh name of a fact a step concludes, but of its own `Fr`, is one of a fact the step
consumes or reads**, at every step a reachable state makes. -/
def NamesFromPremises (registry : GRuleRegistry Sig) [RegistryCarrier registry] (n : Nat) : Prop :=
  ∀ ⦃pre : GDetailedTrace Sig⦄ ⦃s s' : GState Sig⦄ ⦃st : GStep Sig⦄,
    GSteps registry initialState pre s → GTransition registry s st s' →
    ∀ f ∈ st.conclusion, f ≠ .Fr (.fresh n) → ∀ t ∈ f.terms, (GTerm.fresh n).IsSubterm t →
      ∃ P ∈ st.premise, ∃ t' ∈ P.terms, (GTerm.fresh n).IsSubterm t'

/-- **The names come from the premises over a carrier with the law of fresh subterms**: its
normal form of an application has the fresh names of its arguments' normal forms only, and
through its union `union` if it has one. -/
theorem NamesFromPremises.of_normFreshSubterm {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {union : Option Sig.FunSym} (hgate : ∀ u ∈ union, registry.theory.UnionGate u)
    (hb : registry.argwiseBoundB union = true) (hnfs : NormFreshSubterm registry.theory.normTerm)
    (n : Nat) : NamesFromPremises registry n := by
  intro _ _ _ _ _ h f hf hne t ht hs
  refine h.fresh_of_conclusion hgate hb (Q := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial) (fun g args _ _ hsa => ?_) hf hne ht hs
  rw [GTermPattern.eval_func] at hsa
  obtain ⟨b, hbm, hsb⟩ := hnfs g _ n hsa
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
  exact ⟨a, ha, hsb⟩

/-- **The names come from the premises over a carrier that keeps the names**, on a registry
without destructors whose reachable states are constructible (`reachable_constructible`): a
step's instances apply no destructor to normal forms the construction laws keep constructible,
and the carrier puts their fresh names into the arguments; through its union `union` if it has
one, where a part's normal form is the comb of elements of the union's. -/
theorem NamesFromPremises.of_namesKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {union : Option Sig.FunSym} (hgate : ∀ u ∈ union, registry.theory.UnionGate u)
    (hb : registry.argwiseBoundB union = true) (hK : registry.theory.NamesKept)
    (hlaws : registry.theory.ConstructionLaws) (hco : registry.ConstructorOnly)
    (hreach : ∀ {pre : GDetailedTrace Sig} {s : GState Sig},
      GSteps registry initialState pre s → s.Constructible)
    (n : Nat) : NamesFromPremises registry n := by
  intro _ s _ st hpre h f hf hne t ht hs
  have hrco := hco st.lawfulRule h.rule_mem
  simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hrco
  have hwfr := GProtocolRule.wellFormed_of_valid st.lawfulRule.valid
  simp only [GProtocolRule.wellFormed, Bool.and_eq_true, List.all_eq_true] at hwfr
  -- the normal forms of what the step keeps are constructible
  have hkeep : ∀ q, st.lawfulRule.rule.boundKept (registry.theory.keptAt union) q = true →
      (registry.theory.normTerm (q.eval st.valuation)).Constructible := by
    intro q hq
    rcases h.boundKept_cases hgate hq with ⟨P, hP, t', ht', htr⟩ | hc
    · exact htr (fun hab hb => GTerm.Constructible.of_subterm hab hb)
        (fun u hu _ _ ha hb => (hgate u hu).constructible_func ha hb)
        (hreach hpre P (h.premise_mem hP) t' ht')
    · exact ⟨GTerm.DestructorFree.of_isConst hc, GTerm.wellFormed_of_isConst hc⟩
  refine h.fresh_of_conclusion hgate hb
    (Q := fun p => p.constructorOnly = true ∧ p.wellFormed = true) ?_ ?_ ?_ hf hne ht hs
  · intro g args hq a ha
    obtain ⟨hco', hwf'⟩ := hq
    rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco'
    rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf'
    exact ⟨hco'.2 a ha, hwf'.2 a ha⟩
  · intro C hC q hq
    refine ⟨?_, C.wellFormed_eq_termArgs (hwfr.1.2 C hC) q hq⟩
    have := hrco.2 C hC
    rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at this
    exact this q hq
  · intro g args hq hargs hsa
    obtain ⟨hco', hwf'⟩ := hq
    rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco'
    rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true] at hwf'
    have hcons : ∀ a ∈ args, (registry.theory.normTerm (a.eval st.valuation)).Constructible :=
      fun a ha => GTermPattern.coveredBy_constructible hlaws st.valuation hkeep a (hco'.2 a ha)
        (hwf'.2 a ha) (GTermPattern.coveredBy_of_boundBy _ a (List.all_eq_true.mp hargs a ha))
    -- the instance normalizes as the application to its arguments' normal forms
    have hcongr : registry.theory.normTerm ((GTermPattern.func g args).eval st.valuation) =
        registry.theory.normTerm
          (.func g (args.map fun a => registry.theory.normTerm (a.eval st.valuation))) := by
      rw [GTermPattern.eval_func]
      refine registry.theory.normFunc_congr g _ _ ?_
      simp only [List.map_map]
      exact List.map_congr_left fun a _ => (registry.theory.normTerm_idempotent _).symm
    rw [hcongr] at hsa
    have happ : (GTerm.func g
        (args.map fun a => registry.theory.normTerm (a.eval st.valuation))).constructorOnly =
          true := by
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨hco'.1, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact (hcons a ha).1
    obtain ⟨b, hbm, hsb⟩ := hK.fresh g _ happ n hsa
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
    exact ⟨a, ha, by rwa [registry.theory.normTerm_idempotent] at hsb⟩

/-- **Every fresh name of a reachable fact, but of its own `Fr`, was drawn before**: some step
before consumed its `Fr`.  By strong induction along the trace: the fact was concluded by an
earlier step (`fact_origin`), whose premise with the name is its `Fr`, consumed there, or a fact
reachable before the step. -/
theorem fresh_drawn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {n : Nat} (hnp : NamesFromPremises registry n)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ i s, GSteps registry initialState (dt.take i) s → ∀ f ∈ s, f ≠ .Fr (.fresh n) →
      ∀ t ∈ f.terms, (GTerm.fresh n).IsSubterm t →
        ∃ j < i, ∃ hj : j < dt.length, GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise := by
  obtain ⟨_, hsteps⟩ := htr
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro s hpre f hf hne t ht hs
  obtain ⟨q, hq, hqi, hconcl, -, -⟩ := fact_origin hpre hf
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hq
  obtain ⟨P, hP, t', ht', hs'⟩ := hnp hpre₀ htrans f hconcl hne t ht hs
  by_cases hPe : P = .Fr (.fresh n)
  · subst hPe
    exact ⟨q, hqi, hq, hP⟩
  · obtain ⟨j, hjq, hj, hFr⟩ := ih q hqi s₀ hpre₀ P (htrans.premise_avail P hP) hPe t' ht' hs'
    exact ⟨j, Nat.lt_trans hjq hqi, hj, hFr⟩

/-- **Every fresh name of a fact a step concludes, but of its own `Fr`, was drawn by the step or
before it** (`fresh_drawn`). -/
theorem fresh_drawn_conclusion {registry : GRuleRegistry Sig} [RegistryCarrier registry] {n : Nat}
    (hnp : NamesFromPremises registry n) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} (hi : i < dt.length) {f : GFact Sig}
    (hf : f ∈ (dt[i]'hi).conclusion) (hne : f ≠ .Fr (.fresh n)) {t : Sig.GTerm}
    (ht : t ∈ f.terms) (hs : (GTerm.fresh n).IsSubterm t) :
    ∃ j ≤ i, ∃ hj : j < dt.length, GFact.Fr (.fresh n) ∈ (dt[j]'hj).premise := by
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hi
  obtain ⟨P, hP, t', ht', hs'⟩ := hnp hpre₀ htrans f hf hne t ht hs
  by_cases hPe : P = .Fr (.fresh n)
  · subst hPe
    exact ⟨i, Nat.le_refl i, hi, hP⟩
  · obtain ⟨j, hji, hj, hFr⟩ := fresh_drawn hnp ⟨_, hsteps⟩ i s₀ hpre₀ P
      (htrans.premise_avail P hP) hPe t' ht' hs'
    exact ⟨j, Nat.le_of_lt hji, hj, hFr⟩

end Tamalean.Metatheory
