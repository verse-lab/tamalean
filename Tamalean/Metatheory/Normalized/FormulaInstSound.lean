module

public import Tamalean.Engine.Normalized.FormulaInst
public import Tamalean.Metatheory.Normalized.TraceFormula
import Tamalean.Metatheory.Normalized.DestructorFreeSound

/-!
# Instantiating formulas: the proofs

That renaming by an injective map, substitution and guarded instantiation preserve a formula's value
on a trace, as the reuse of lemmas needs.  The code they are about is in `FormulaInst.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normalizing the valuation changes no formula -/

theorem normTerm_set_comm (T : GTheory Sig) (tv : Sig.TermValuation)
    (x : TermMetaId) (t : Sig.GTerm) :
    (fun id => T.normTerm (TermValuation.set tv x (T.normTerm t) id))
      = TermValuation.set (fun id => T.normTerm (tv id)) x (T.normTerm t) := by
  funext id
  simp only [TermValuation.set]
  split
  · exact T.normTerm_idempotent t
  · rfl

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem FormulaAtom.evalT_normalizeTv (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a : FormulaAtom Sig) :
    a.evalT T dt tv iv ↔ a.evalT T dt (fun id => T.normTerm (tv id)) iv := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.evalT, GActionPattern.evalT_normalize_valuation T A tv]
  | tLt i j => exact Iff.rfl
  | tEq i j => exact Iff.rfl
  | mEq p q =>
      simp only [FormulaAtom.evalT, GTheory.TermEq,
        GTermPattern.evalT_normalize_valuation T p tv,
        GTermPattern.evalT_normalize_valuation T q tv]

theorem NNFFormula.evalT_normalizeTv (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (phi : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      phi.evalT T dt tv iv ↔ phi.evalT T dt (fun id => T.normTerm (tv id)) iv := by
  intro phi
  induction phi with
  | tt => intro tv iv; exact Iff.rfl
  | ff => intro tv iv; exact Iff.rfl
  | atom b a =>
      intro tv iv
      cases b with
      | true =>
          simp only [NNFFormula.evalT]
          exact FormulaAtom.evalT_normalizeTv T dt tv iv a
      | false =>
          simp only [NNFFormula.evalT]
          exact not_congr (FormulaAtom.evalT_normalizeTv T dt tv iv a)
  | and l r ihl ihr =>
      intro tv iv
      simp only [NNFFormula.evalT]
      exact and_congr (ihl tv iv) (ihr tv iv)
  | or l r ihl ihr =>
      intro tv iv
      simp only [NNFFormula.evalT]
      exact or_congr (ihl tv iv) (ihr tv iv)
  | allM s x body ih =>
      intro tv iv
      simp only [NNFFormula.evalT]
      refine forall_congr' fun t => imp_congr Iff.rfl ?_
      rw [ih (TermValuation.set tv x (T.normTerm t)) iv, normTerm_set_comm T tv x t]
  | exM s x body ih =>
      intro tv iv
      simp only [NNFFormula.evalT]
      refine exists_congr fun t => and_congr Iff.rfl ?_
      rw [ih (TermValuation.set tv x (T.normTerm t)) iv, normTerm_set_comm T tv x t]
  | allT i body ih =>
      intro tv iv
      simp only [NNFFormula.evalT]
      exact forall_congr' fun k => ih tv (TimeValuation.set iv i k)
  | exT i body ih =>
      intro tv iv
      simp only [NNFFormula.evalT]
      exact exists_congr fun k => ih tv (TimeValuation.set iv i k)

/-! ## Free variables -/

/-- A free term metavariable occurs in the formula. -/
theorem NNFFormula.mem_termMetas_of_free {y : TermMetaId} :
    ∀ φ : NNFFormula Sig, y ∈ φ.freeTermMetas → y ∈ φ.termMetas := by
  intro φ
  induction φ with
  | tt | ff => simp [freeTermMetas]
  | atom b a =>
      cases b <;>
        simp [freeTermMetas, NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
  | and l r ihl ihr | or l r ihl ihr =>
      simp only [freeTermMetas, List.mem_append, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] at *
      rintro (h | h)
      · exact .inl (ihl h)
      · exact .inr (ihr h)
  | allM s x b ih | exM s x b ih =>
      simp only [freeTermMetas, List.mem_filter, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] at *
      exact fun h => ih h.1
  | allT i b ih | exT i b ih =>
      simp only [freeTermMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] at *
      exact ih

/-- A free time metavariable occurs in the formula. -/
theorem NNFFormula.mem_timeMetas_of_free {j : TimeMetaId} :
    ∀ φ : NNFFormula Sig, j ∈ φ.freeTimeMetas → j ∈ φ.timeMetas := by
  intro φ
  induction φ with
  | tt | ff => simp [freeTimeMetas]
  | atom b a =>
      cases b <;>
        simp [freeTimeMetas, NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]
  | and l r ihl ihr | or l r ihl ihr =>
      simp only [freeTimeMetas, List.mem_append, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] at *
      rintro (h | h)
      · exact .inl (ihl h)
      · exact .inr (ihr h)
  | allM s x b ih | exM s x b ih =>
      simp only [freeTimeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] at *
      exact ih
  | allT i b ih | exT i b ih =>
      simp only [freeTimeMetas, List.mem_filter, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] at *
      exact fun h => ih h.1

theorem FormulaAtom.evalT_congr (T : GTheory Sig) (dt : GDetailedTrace Sig)
    {tv₁ tv₂ : Sig.TermValuation} {iv₁ iv₂ : TimeValuation} (a : FormulaAtom Sig)
    (htv : ∀ id ∈ a.toTrace.termMetas, tv₁ id = tv₂ id)
    (hiv : ∀ s ∈ a.toTrace.timeMetas, iv₁ s = iv₂ s) :
    a.evalT T dt tv₁ iv₁ ↔ a.evalT T dt tv₂ iv₂ := by
  have h1 := a.toTrace.evalT_congr_tv T dt iv₁ htv
  have h2 := a.toTrace.evalT_congr_iv T dt tv₂ hiv
  cases a <;> simpa [FormulaAtom.toTrace, TraceFormula.evalT, FormulaAtom.evalT] using h1.trans h2

theorem NNFFormula.evalT_congr_free (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (phi : NNFFormula Sig) {tv₁ tv₂ : Sig.TermValuation} {iv₁ iv₂ : TimeValuation},
      (∀ id ∈ phi.freeTermMetas, tv₁ id = tv₂ id) →
      (∀ s ∈ phi.freeTimeMetas, iv₁ s = iv₂ s) →
      (phi.evalT T dt tv₁ iv₁ ↔ phi.evalT T dt tv₂ iv₂) := by
  intro phi
  induction phi with
  | tt => intros; exact Iff.rfl
  | ff => intros; exact Iff.rfl
  | atom b a =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      cases b <;> simp only [NNFFormula.evalT]
      · exact not_congr (a.evalT_congr T dt htv hiv)
      · exact a.evalT_congr T dt htv hiv
  | and l r ihl ihr =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      exact and_congr
        (ihl (fun id h => htv id (by simp [freeTermMetas, h]))
          (fun s h => hiv s (by simp [freeTimeMetas, h])))
        (ihr (fun id h => htv id (by simp [freeTermMetas, h]))
          (fun s h => hiv s (by simp [freeTimeMetas, h])))
  | or l r ihl ihr =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      exact or_congr
        (ihl (fun id h => htv id (by simp [freeTermMetas, h]))
          (fun s h => hiv s (by simp [freeTimeMetas, h])))
        (ihr (fun id h => htv id (by simp [freeTermMetas, h]))
          (fun s h => hiv s (by simp [freeTimeMetas, h])))
  | allM s x b ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      refine forall_congr' fun t =>
        imp_congr Iff.rfl (ih ?_ (fun s' h => hiv s' (by simpa [freeTimeMetas] using h)))
      intro id h
      simp only [TermValuation.set]
      split
      · rfl
      · exact htv id (by simp [freeTermMetas, *])
  | exM s x b ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      refine exists_congr fun t =>
        and_congr Iff.rfl (ih ?_ (fun s' h => hiv s' (by simpa [freeTimeMetas] using h)))
      intro id h
      simp only [TermValuation.set]
      split
      · rfl
      · exact htv id (by simp [freeTermMetas, *])
  | allT i b ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      refine forall_congr' fun k => ih (fun id h => htv id (by simpa [freeTermMetas] using h)) ?_
      intro s h
      simp only [TimeValuation.set]
      split
      · rfl
      · exact hiv s (by simp [freeTimeMetas, *])
  | exT i b ih =>
      intro tv₁ tv₂ iv₁ iv₂ htv hiv
      simp only [NNFFormula.evalT]
      refine exists_congr fun k => ih (fun id h => htv id (by simpa [freeTermMetas] using h)) ?_
      intro s h
      simp only [TimeValuation.set]
      split
      · rfl
      · exact hiv s (by simp [freeTimeMetas, *])

/-- A proved closed lemma realizes its positive NNF under *any* valuation: what the seed
builder needs to add it to a context. -/
theorem NNFFormula.realize_closed_lemma {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ψ : TraceFormula Sig}
    (hψ : ψ.Holds registry) (hcT : (ψ.toNNF true).freeTermMetas = [])
    (hcI : (ψ.toNNF true).freeTimeMetas = [])
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (ψ.toNNF true).evalT registry.theory dt tv iv := by
  have h0 := hψ dt htr hfu
  have h1 :
      (ψ.toNNF true).evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
    (TraceFormula.toNNF_evalT registry.theory ψ true dt _ _).mpr (by simpa using h0)
  exact (NNFFormula.evalT_congr_free registry.theory dt (ψ.toNNF true)
    (by simp [hcT]) (by simp [hcI])).mp h1

/-! ## Capture-checked simultaneous substitution -/

theorem FormulaAtom.evalT_subst (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a : FormulaAtom Sig) :
    (a.subst σ ρ).evalT T dt tv iv ↔
      a.evalT T dt (fun y => T.normTerm ((σ y).eval tv)) (fun j => iv (ρ j)) := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.subst, FormulaAtom.evalT]
      have : (A.subst σ).evalT T tv = A.evalT T (fun y => T.normTerm ((σ y).eval tv)) := by
        rw [← GActionPattern.evalT_normalize_valuation T A]
        unfold GActionPattern.evalT
        rw [GActionPattern.eval_subst]
      rw [this]
  | tLt i j => exact Iff.rfl
  | tEq i j => exact Iff.rfl
  | mEq p q =>
      simp only [FormulaAtom.subst, FormulaAtom.evalT, GTheory.TermEq, GTermPattern.eval_subst]
      rw [GTermPattern.evalT_normalize_valuation T p (fun y => (σ y).eval tv),
        GTermPattern.evalT_normalize_valuation T q (fun y => (σ y).eval tv)]

theorem NNFFormula.evalT_subst (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
      (tv : Sig.TermValuation) (iv : TimeValuation),
      φ.captureFree σ ρ = true →
      ((φ.subst σ ρ).evalT T dt tv iv ↔
        φ.evalT T dt (fun y => T.normTerm ((σ y).eval tv)) (fun j => iv (ρ j))) := by
  intro φ
  induction φ with
  | tt => intros; exact Iff.rfl
  | ff => intros; exact Iff.rfl
  | atom b a =>
      intro σ ρ tv iv _
      cases b <;> simp only [NNFFormula.subst, NNFFormula.evalT]
      · exact not_congr (a.evalT_subst T dt σ ρ tv iv)
      · exact a.evalT_subst T dt σ ρ tv iv
  | and l r ihl ihr =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true] at h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      exact and_congr (ihl σ ρ tv iv h.1) (ihr σ ρ tv iv h.2)
  | or l r ihl ihr =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true] at h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      exact or_congr (ihl σ ρ tv iv h.1) (ihr σ ρ tv iv h.2)
  | allM s x b ih =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hfree, hb⟩ := h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      refine forall_congr' fun t => imp_congr Iff.rfl ?_
      rw [ih _ ρ _ iv hb]
      apply NNFFormula.evalT_congr_free T dt b _ (fun _ _ => rfl)
      intro y hy
      simp only [shadowT, TermValuation.set]
      by_cases hyx : y = x
      · subst hyx; simp [TermValuation.set, T.normTerm_idempotent]
      · simp only [hyx, ite_false]
        have hx : (σ y).metas.contains x = false := by
          have := hfree y hy
          simpa [hyx] using this
        congr 1
        apply GTermPattern.eval_congr
        intro id hid
        have : id ≠ x := by
          intro h; subst h; simp at hx; exact hx hid
        simp [TermValuation.set, this]
  | exM s x b ih =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hfree, hb⟩ := h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      refine exists_congr fun t => and_congr Iff.rfl ?_
      rw [ih _ ρ _ iv hb]
      apply NNFFormula.evalT_congr_free T dt b _ (fun _ _ => rfl)
      intro y hy
      simp only [shadowT, TermValuation.set]
      by_cases hyx : y = x
      · subst hyx; simp [TermValuation.set, T.normTerm_idempotent]
      · simp only [hyx, ite_false]
        have hx : (σ y).metas.contains x = false := by
          have := hfree y hy
          simpa [hyx] using this
        congr 1
        apply GTermPattern.eval_congr
        intro id hid
        have : id ≠ x := by
          intro h; subst h; simp at hx; exact hx hid
        simp [TermValuation.set, this]
  | allT i b ih =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hfree, hb⟩ := h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      refine forall_congr' fun k => ?_
      rw [ih σ _ tv _ hb]
      apply NNFFormula.evalT_congr_free T dt b (fun _ _ => rfl)
      intro j hj
      simp only [shadowI, TimeValuation.set]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : ρ j ≠ i := by
          have := hfree j hj
          simpa [hji] using this
        simp [hji, hne]
  | exT i b ih =>
      intro σ ρ tv iv h
      simp only [captureFree, Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨hfree, hb⟩ := h
      simp only [NNFFormula.subst, NNFFormula.evalT]
      refine exists_congr fun k => ?_
      rw [ih σ _ tv _ hb]
      apply NNFFormula.evalT_congr_free T dt b (fun _ _ => rfl)
      intro j hj
      simp only [shadowI, TimeValuation.set]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : ρ j ≠ i := by
          have := hfree j hj
          simpa [hji] using this
        simp [hji, hne]

/-! ## Peeling a mixed prefix -/

theorem NNFFormula.peelAllAux_inst (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat) (tv : Sig.TermValuation)
    (iv : TimeValuation) :
    ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId),
      φ.evalT T dt (overM xs (fun x => T.normTerm (v x)) tv) (overT is w iv) →
      (φ.peelAllAux xs is).2.2.evalT T dt
        (overM (φ.peelAllAux xs is).1 (fun x => T.normTerm (v x)) tv)
        (overT (φ.peelAllAux xs is).2.1 w iv) := by
  intro φ
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg =>
          simp only [peelAllAux]
          apply ih
          have hb := h (v x) trivial
          have e : TermValuation.set (overM xs (fun x => T.normTerm (v x)) tv) x
              (T.normTerm (v x)) = overM (x :: xs) (fun x => T.normTerm (v x)) tv := by
            funext y
            simp only [TermValuation.set, overM, List.mem_cons]
            by_cases hy : y = x
            · subst hy; simp
            · simp [hy]
          rwa [e] at hb
      | fresh => simpa [peelAllAux] using h
      | pub => simpa [peelAllAux] using h
  | allT i b ih =>
      intro xs is h
      simp only [peelAllAux]
      apply ih
      have hb := h (w i)
      have e : TimeValuation.set (overT is w iv) i (w i) = overT (i :: is) w iv := by
        funext j
        simp only [TimeValuation.set, overT, List.mem_cons]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rwa [e] at hb
  | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | exT _ _ =>
      intro xs is h; simpa [peelAllAux] using h

/-! ## Disjuncts -/

theorem NNFFormula.exists_disjunct (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ φ : NNFFormula Sig, φ.evalT T dt tv iv → ∃ d ∈ φ.disjuncts, d.evalT T dt tv iv := by
  intro φ
  induction φ with
  | or a b iha ihb =>
      intro h
      rcases h with h | h
      · obtain ⟨d, hd, hdv⟩ := iha h
        exact ⟨d, by simp [disjuncts, hd], hdv⟩
      · obtain ⟨d, hd, hdv⟩ := ihb h
        exact ⟨d, by simp [disjuncts, hd], hdv⟩
  | tt | ff | atom _ _ | and _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
      intro h; exact ⟨_, by simp [disjuncts], h⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem orList_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ ds : List (NNFFormula Sig), (∃ d ∈ ds, d.evalT T dt tv iv) → (orList ds).evalT T dt tv iv
  | [], ⟨_, hd, _⟩ => by simp at hd
  | [d], ⟨d', hd, h⟩ => by simp at hd; subst hd; exact h
  | d :: e :: ds, ⟨d', hd, h⟩ => by
      simp only [orList, NNFFormula.evalT]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl h
      · exact .inr (orList_evalT T dt tv iv (e :: ds) ⟨d', hd, h⟩)

/-! ## Renaming by injective maps -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem FormulaAtom.evalT_mapVars (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a : FormulaAtom Sig) :
    (a.mapVars f g).evalT T dt tv iv ↔ a.evalT T dt (tv ∘ f) (iv ∘ g) := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.mapVars, FormulaAtom.evalT, GActionPattern.evalT,
        GActionPattern.eval_subst, GTermPattern.eval_metaVar, Function.comp_apply]
      rfl
  | tLt i j => simp [FormulaAtom.mapVars, FormulaAtom.evalT]
  | tEq i j => simp [FormulaAtom.mapVars, FormulaAtom.evalT]
  | mEq a b =>
      simp only [FormulaAtom.mapVars, FormulaAtom.evalT, GTermPattern.eval_subst,
        GTermPattern.eval_metaVar]
      rfl

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem TermValuation.set_comp {f : TermMetaId → TermMetaId} (hf : Function.Injective f)
    (tv : Sig.TermValuation) (x : TermMetaId) (t : Sig.GTerm) :
    (tv.set (f x) t) ∘ f = TermValuation.set (Sig := Sig) (tv ∘ f) x t := by
  funext y
  simp only [Function.comp_apply, TermValuation.set]
  by_cases h : y = x
  · subst h; simp
  · have : f y ≠ f x := fun e => h (hf e)
    simp [h, this]

theorem TimeValuation.set_comp {g : TimeMetaId → TimeMetaId} (hg : Function.Injective g)
    (iv : TimeValuation) (i : TimeMetaId) (k : Nat) :
    (iv.set (g i) k) ∘ g = TimeValuation.set (iv ∘ g) i k := by
  funext j
  simp only [Function.comp_apply, TimeValuation.set]
  by_cases h : j = i
  · subst h; simp
  · have : g j ≠ g i := fun e => h (hg e)
    simp [h, this]

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Renaming by injective maps** changes a formula's meaning only through the valuations. -/
theorem NNFFormula.evalT_mapVars (T : GTheory Sig) (dt : GDetailedTrace Sig)
    {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      (φ.mapVars f g).evalT T dt tv iv ↔ φ.evalT T dt (tv ∘ f) (iv ∘ g)
  | .tt, _, _ => Iff.rfl
  | .ff, _, _ => Iff.rfl
  | .atom true a, tv, iv => FormulaAtom.evalT_mapVars T dt f g tv iv a
  | .atom false a, tv, iv => not_congr (FormulaAtom.evalT_mapVars T dt f g tv iv a)
  | .and a b, tv, iv =>
      and_congr (evalT_mapVars T dt hf hg a tv iv) (evalT_mapVars T dt hf hg b tv iv)
  | .or a b, tv, iv =>
      or_congr (evalT_mapVars T dt hf hg a tv iv) (evalT_mapVars T dt hf hg b tv iv)
  | .allM s x body, tv, iv => by
      simp only [NNFFormula.mapVars, NNFFormula.evalT]
      refine forall_congr' fun t => imp_congr_right fun _ => ?_
      rw [evalT_mapVars T dt hf hg body, TermValuation.set_comp hf]
  | .exM s x body, tv, iv => by
      simp only [NNFFormula.mapVars, NNFFormula.evalT]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      rw [evalT_mapVars T dt hf hg body, TermValuation.set_comp hf]
  | .allT i body, tv, iv => by
      simp only [NNFFormula.mapVars, NNFFormula.evalT]
      refine forall_congr' fun k => ?_
      rw [evalT_mapVars T dt hf hg body, TimeValuation.set_comp hg]
  | .exT i body, tv, iv => by
      simp only [NNFFormula.mapVars, NNFFormula.evalT]
      refine exists_congr fun k => ?_
      rw [evalT_mapVars T dt hf hg body, TimeValuation.set_comp hg]

end Tamalean.Engine
