module

public import Tamalean.Core.Search.Invariant.GuardSim
public import Tamalean.Core.Normalized.TraceFormula
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Instances and rewritings keep what the check reads of a universal

A substitution of a formula's free variables that no binder captures (`NNFFormula.captureFree`)
gives a formula of the same skeleton whose atoms mention the same bound variables
(`sim_subst`); so does the canonical orientation of time equalities (`sim_canonTEqAll`), and a
rewriting of a pattern into one with the same metavariables (`sim_replaceFormula`).  With
`Sim.universalsDecided_eq`, these keep the universals of a formula ones the check decides.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem ListAgree.refl {α : Type} (E L : List α) : ListAgree E L L := fun _ _ => Iff.rfl

theorem TAgree.refl (T : List TimeMetaId) (i : TimeMetaId) : TAgree T i i := fun _ _ => Iff.rfl

theorem AtomAgree.refl (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ a : FormulaAtom Sig, AtomAgree E T a a
  | .action _ _ => ⟨rfl, ListAgree.refl _ _, TAgree.refl _ _⟩
  | .mEq _ _ => ⟨ListAgree.refl _ _, ListAgree.refl _ _⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

/-! ## Substitution -/

theorem GTermPattern.mem_metas_subst_of_mem (σ : TermMetaId → Sig.GTermPattern)
    {x m : TermMetaId} (hx : x ∈ (σ m).metas) :
    ∀ p : Sig.GTermPattern, m ∈ p.metas → x ∈ (p.subst σ).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      exact hx
  | fresh _ | const _ => intro hm; simp at hm
  | func f args ih =>
      intro hm
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨a, ha, hma⟩ := hm
      simp only [GTermPattern.subst_func, GTermPattern.metas_func, List.mem_flatMap,
        List.mem_map]
      exact ⟨_, ⟨a, ha, rfl⟩, ih a ha hma⟩

/-- **A substitution that fixes the variables of `E` and brings none of them in keeps which of
them a pattern mentions.** -/
theorem listAgree_subst {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern}
    (hE : ∀ x ∈ E, σ x = .metaVar x) {L : List TermMetaId} (P : Sig.GTermPattern)
    (hL : ∀ y ∈ P.metas, y ∈ L)
    (hfree : ∀ y ∈ L, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    ListAgree E P.metas (P.subst σ).metas := by
  intro x hx
  constructor
  · intro hm
    exact GTermPattern.mem_metas_subst_of_mem σ (by rw [hE x hx]; simp) P hm
  · intro hm
    obtain ⟨m, hm, hxm⟩ := GTermPattern.mem_metas_subst_of σ P hm
    by_cases hmE : m ∈ E
    · rw [hE m hmE] at hxm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hxm
      subst hxm
      exact hm
    · exact absurd hxm (hfree m (hL m hm) hmE x hx)

theorem listAgree_flatMap {α : Type} {E : List TermMetaId} {L : List α}
    {f g : α → List TermMetaId} (h : ∀ a ∈ L, ListAgree E (f a) (g a)) :
    ListAgree E (L.flatMap f) (L.flatMap g) := by
  intro x hx
  simp only [List.mem_flatMap]
  exact ⟨fun ⟨a, ha, hm⟩ => ⟨a, ha, (h a ha x hx).mp hm⟩,
    fun ⟨a, ha, hm⟩ => ⟨a, ha, (h a ha x hx).mpr hm⟩⟩

theorem listAgree_action_subst {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern}
    (hE : ∀ x ∈ E, σ x = .metaVar x) (A : GActionPattern Sig)
    (hfree : ∀ y ∈ A.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    ListAgree E A.metas (A.subst σ).metas := by
  cases A with
  | Fresh p | K p | KU p => exact listAgree_subst hE p (fun _ h => h) hfree
  | ProtoAction s args =>
      simp only [GActionPattern.subst, GActionPattern.metas_ProtoAction, List.flatMap_map]
      exact listAgree_flatMap fun a ha => listAgree_subst hE a
        (fun y hy => by simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
                        exact ⟨a, ha, hy⟩) hfree

theorem guardKind_subst (σ : TermMetaId → Sig.GTermPattern) (A : GActionPattern Sig) :
    guardKind (A.subst σ) = guardKind A := by
  cases A <;> rfl

theorem tAgree_rename {T : List TimeMetaId} {ρ : TimeMetaId → TimeMetaId}
    (hT : ∀ u ∈ T, ρ u = u) {i : TimeMetaId} (hi : i ∉ T → ρ i ∉ T) : TAgree T i (ρ i) := by
  intro u hu
  by_cases hiT : i ∈ T
  · rw [hT i hiT]
  · constructor
    · rintro rfl; exact absurd hu hiT
    · rintro rfl; exact absurd hu (hi hiT)

theorem shadowT_fix {σ : TermMetaId → Sig.GTermPattern} {E : List TermMetaId}
    (hE : ∀ x ∈ E, σ x = .metaVar x) (x : TermMetaId) :
    ∀ y ∈ x :: E, shadowT σ x y = .metaVar y := by
  intro y hy
  unfold shadowT
  split
  · rename_i h; rw [h]
  · rename_i h
    exact hE y ((List.mem_cons.mp hy).resolve_left h)

theorem shadowI_fix {ρ : TimeMetaId → TimeMetaId} {T : List TimeMetaId}
    (hT : ∀ u ∈ T, ρ u = u) (i : TimeMetaId) : ∀ u ∈ i :: T, shadowI ρ i u = u := by
  intro u hu
  unfold shadowI
  split
  · rename_i h; rw [h]
  · rename_i h
    exact hT u ((List.mem_cons.mp hu).resolve_left h)

/-- **A capture-free substitution gives a formula of the same skeleton whose atoms mention the
same bound variables**, where it fixes the bound variables of `E` and `T` and brings none of them
in. -/
theorem sim_subst : ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {E : List TermMetaId} {T : List TimeMetaId},
    (∀ x ∈ E, σ x = .metaVar x) → (∀ u ∈ T, ρ u = u) →
    (∀ y ∈ φ.freeTermMetas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) →
    (∀ j ∈ φ.freeTimeMetas, j ∉ T → ρ j ∉ T) → φ.captureFree σ ρ = true →
    Sim E T φ (φ.subst σ ρ)
  | .tt, _, _, _, _, _, _, _, _, _ => .tt _ _
  | .ff, _, _, _, _, _, _, _, _, _ => .ff _ _
  | .atom b a, σ, ρ, E, T, hE, hT, hM, hI, _ => by
      refine .atom b ?_
      cases a with
      | action A i =>
          exact ⟨(guardKind_subst σ A).symm,
            listAgree_action_subst hE A fun y hy => hM y hy,
            tAgree_rename hT fun h => hI i (by simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
              TraceFormula.timeMetas]) h⟩
      | mEq s t =>
          have hM' : ∀ y ∈ s.metas ++ t.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas := hM
          exact ⟨listAgree_subst hE s (fun y hy => List.mem_append_left _ hy) hM',
            listAgree_subst hE t (fun y hy => List.mem_append_right _ hy) hM'⟩
      | tEq i j =>
          refine .inl ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
      | tLt i j =>
          refine ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .and
        (sim_subst l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (sim_subst r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .or l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .or
        (sim_subst l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (sim_subst r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .allM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .allM s x (sim_subst b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .exM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .exM s x (sim_subst b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .allT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .allT i (sim_subst b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h
  | .exT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .exT i (sim_subst b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h

/-- **A capture-free substitution keeps the universals of a formula ones the check decides.** -/
theorem universalsDecided_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) (f : Bool) :
    universalsDecided f (φ.subst σ ρ) = universalsDecided f φ :=
  ((sim_subst φ (E := []) (T := []) nofun nofun (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) hc).universalsDecided_eq f).symm

/-! ## Time equalities turned round -/

theorem sim_canonTEqAll (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ φ : NNFFormula Sig, Sim E T φ (canonTEqAll φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b a => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq]
          split
          · exact .atom b (.inr ⟨TAgree.refl _ _, TAgree.refl _ _⟩)
          · exact .atom b (AtomAgree.refl _ _ _)
      | _ => exact .atom b (AtomAgree.refl _ _ _)
  | .and l r => .and (sim_canonTEqAll E T l) (sim_canonTEqAll E T r)
  | .or l r => .or (sim_canonTEqAll E T l) (sim_canonTEqAll E T r)
  | .allM s x b => .allM s x (sim_canonTEqAll (x :: E) T b)
  | .exM s x b => .exM s x (sim_canonTEqAll (x :: E) T b)
  | .allT i b => .allT i (sim_canonTEqAll E (i :: T) b)
  | .exT i b => .exT i (sim_canonTEqAll E (i :: T) b)

/-! ## Rewriting a pattern into one with the same metavariables -/

theorem mem_metas_replaceP {p q : Sig.GTermPattern} (hpq : ∀ x, x ∈ p.metas ↔ x ∈ q.metas) :
    ∀ (P : Sig.GTermPattern) (x : TermMetaId), x ∈ (P.replaceP p q).metas ↔ x ∈ P.metas := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar id =>
      intro x
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; rw [h]; exact (hpq x).symm
      · exact Iff.rfl
  | fresh _ | const _ =>
      intro x
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; rw [h]; exact (hpq x).symm
      · exact Iff.rfl
  | func f args ih =>
      intro x
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i h; rw [h]; exact (hpq x).symm
      · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ => ⟨a, ha, (ih a ha x).mp hx⟩,
          fun ⟨a, ha, hx⟩ => ⟨_, ⟨a, ha, rfl⟩, (ih a ha x).mpr hx⟩⟩

theorem sim_replaceFormula {p q : Sig.GTermPattern} (hpq : ∀ x, x ∈ p.metas ↔ x ∈ q.metas)
    (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ φ : NNFFormula Sig, Sim E T φ (replaceFormula p q φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b (.action A i) => by
      refine .atom b ⟨by cases A <;> rfl, fun x _ => ?_, TAgree.refl _ _⟩
      cases A with
      | Fresh t | K t | KU t => exact (mem_metas_replaceP hpq t x).symm
      | ProtoAction s args =>
          simp only [GActionPattern.replaceP, GActionPattern.metas_ProtoAction, List.mem_flatMap,
            List.mem_map]
          exact ⟨fun ⟨a, ha, hx⟩ => ⟨_, ⟨a, ha, rfl⟩, (mem_metas_replaceP hpq a x).mpr hx⟩,
            fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ => ⟨a, ha, (mem_metas_replaceP hpq a x).mp hx⟩⟩
  | .atom b (.mEq l r) => .atom b ⟨fun x _ => (mem_metas_replaceP hpq l x).symm,
      fun x _ => (mem_metas_replaceP hpq r x).symm⟩
  | .atom b (.tLt i j) => .atom b (AtomAgree.refl _ _ _)
  | .atom b (.tEq i j) => .atom b (AtomAgree.refl _ _ _)
  | .and l r => .and (sim_replaceFormula hpq E T l) (sim_replaceFormula hpq E T r)
  | .or l r => .or (sim_replaceFormula hpq E T l) (sim_replaceFormula hpq E T r)
  | .allM s x b => .allM s x (sim_replaceFormula hpq (x :: E) T b)
  | .exM s x b => .exM s x (sim_replaceFormula hpq (x :: E) T b)
  | .allT i b => .allT i (sim_replaceFormula hpq E (i :: T) b)
  | .exT i b => .exT i (sim_replaceFormula hpq E (i :: T) b)

end Tamalean.Core.Refutation.Search
