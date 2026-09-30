import TamaleanCore.Normalized.TraceFormula
import TamaleanCore.Normalized.DestructorFree

/-!
# Instantiating formulas: renaming, substitution, guarded instantiation

The tools a proved lemma needs to be reused inside a refutation: a closed lemma holds under
any valuation (`realize_closed_lemma`); renaming a formula's variables by injective maps
changes its meaning only through the valuations (`evalT_mapVars`), which is how a lemma's
binders are moved above a context's variables; capture-checked simultaneous substitution
(`evalT_subst`); and instantiating a leading block of universals, in any order, at any values
(`peelAllAux_inst`), with the body's disjuncts (`disjuncts`, `orList`).

The normalization lemmas at the top moved here from `RefutationChecker`, which uses them to
realize a branch at a normalized valuation.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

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

/-- Free term metas: occurrences not under a binder of the same id. -/
def NNFFormula.freeTermMetas : NNFFormula Sig → List TermMetaId
  | .tt | .ff => []
  | .atom _ a => a.toTrace.termMetas
  | .and a b | .or a b => a.freeTermMetas ++ b.freeTermMetas
  | .allM _ x b | .exM _ x b => b.freeTermMetas.filter (· ≠ x)
  | .allT _ b | .exT _ b => b.freeTermMetas

def NNFFormula.freeTimeMetas : NNFFormula Sig → List TimeMetaId
  | .tt | .ff => []
  | .atom _ a => a.toTrace.timeMetas
  | .and a b | .or a b => a.freeTimeMetas ++ b.freeTimeMetas
  | .allM _ _ b | .exM _ _ b => b.freeTimeMetas
  | .allT i b | .exT i b => b.freeTimeMetas.filter (· ≠ i)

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

/-- A formula with no free variable. -/
def NNFFormula.closed (φ : NNFFormula Sig) : Bool :=
  φ.freeTermMetas.isEmpty && φ.freeTimeMetas.isEmpty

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
theorem NNFFormula.realize_closed_lemma {registry : GRuleRegistry Sig} {ψ : TraceFormula Sig}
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

def FormulaAtom.subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig
  | .action A i => .action (A.subst σ) (ρ i)
  | .tLt i j => .tLt (ρ i) (ρ j)
  | .tEq i j => .tEq (ρ i) (ρ j)
  | .mEq a b => .mEq (a.subst σ) (b.subst σ)

def shadowT (σ : TermMetaId → Sig.GTermPattern) (x : TermMetaId) :
    TermMetaId → Sig.GTermPattern :=
  fun y => if y = x then .metaVar x else σ y

def shadowI (ρ : TimeMetaId → TimeMetaId) (i : TimeMetaId) : TimeMetaId → TimeMetaId :=
  fun j => if j = i then i else ρ j

def NNFFormula.subst (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b a => .atom b (a.subst σ ρ)
  | .and l r => .and (l.subst σ ρ) (r.subst σ ρ)
  | .or l r => .or (l.subst σ ρ) (r.subst σ ρ)
  | .allM s x b => .allM s x (b.subst (shadowT σ x) ρ)
  | .exM s x b => .exM s x (b.subst (shadowT σ x) ρ)
  | .allT i b => .allT i (b.subst σ (shadowI ρ i))
  | .exT i b => .exT i (b.subst σ (shadowI ρ i))

/-- No binder of `φ` captures a free variable of what is substituted under it. -/
def NNFFormula.captureFree (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and l r | .or l r => l.captureFree σ ρ && r.captureFree σ ρ
  | .allM _ x b | .exM _ x b =>
      (b.freeTermMetas.all fun y => decide (y = x) || !((σ y).metas.contains x))
        && b.captureFree (shadowT σ x) ρ
  | .allT i b | .exT i b =>
      (b.freeTimeMetas.all fun j => decide (j = i) || decide (ρ j ≠ i))
        && b.captureFree σ (shadowI ρ i)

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

/-- Peel every leading message (`.msg`-sorted) and time universal, in any interleaving, and stop
at a fresh- or public-sorted binder; the binder lists come out reversed, which no use depends
on. -/
def NNFFormula.peelAllAux :
    NNFFormula Sig → List TermMetaId → List TimeMetaId →
      List TermMetaId × List TimeMetaId × NNFFormula Sig
  | .allM .msg x b, xs, is => b.peelAllAux (x :: xs) is
  | .allT i b, xs, is => b.peelAllAux xs (i :: is)
  | φ, xs, is => (xs, is, φ)

def NNFFormula.peelAll (φ : NNFFormula Sig) : List TermMetaId × List TimeMetaId × NNFFormula Sig :=
  φ.peelAllAux [] []

/-- The valuation `tv` overridden by `v` on `xs`. -/
def overM (xs : List TermMetaId) (v : TermMetaId → Sig.GTerm) (tv : Sig.TermValuation) :
    Sig.TermValuation := fun y => if y ∈ xs then v y else tv y

def overT (is : List TimeMetaId) (w : TimeMetaId → Nat) (iv : TimeValuation) : TimeValuation :=
  fun j => if j ∈ is then w j else iv j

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

def NNFFormula.disjuncts : NNFFormula Sig → List (NNFFormula Sig)
  | .or a b => a.disjuncts ++ b.disjuncts
  | φ => [φ]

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

/-- A right-nested disjunction; `ff` when empty. -/
def orList : List (NNFFormula Sig) → NNFFormula Sig
  | [] => .ff
  | [d] => d
  | d :: e :: ds => .or d (orList (e :: ds))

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

/-- Rename the metavariables of an atom. -/
def FormulaAtom.mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig
  | .action A i => .action (A.subst fun m => .metaVar (f m)) (g i)
  | .tLt i j => .tLt (g i) (g j)
  | .tEq i j => .tEq (g i) (g j)
  | .mEq a b => .mEq (a.subst fun m => .metaVar (f m)) (b.subst fun m => .metaVar (f m))

/-- Rename every variable of a formula, bound ones included. -/
def NNFFormula.mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b a => .atom b (a.mapVars f g)
  | .and a b => .and (a.mapVars f g) (b.mapVars f g)
  | .or a b => .or (a.mapVars f g) (b.mapVars f g)
  | .allM s x body => .allM s (f x) (body.mapVars f g)
  | .exM s x body => .exM s (f x) (body.mapVars f g)
  | .allT i body => .allT (g i) (body.mapVars f g)
  | .exT i body => .exT (g i) (body.mapVars f g)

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

end TamaleanCore
