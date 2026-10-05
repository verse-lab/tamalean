import TamaleanCore.Theory.DestructorLayerSound
import TamaleanCore.Theory.SpineSubterm

/-!
# The AC engine is composable

`RTheory.ofAC A` satisfies the destructor layer's `Composable` obligations, for every AC
specification `A`: so every builtin the AC engine provides (the empty theory, the
exponent-commutation fragment, multiset) combines with a model's destructor equations.
-/

namespace TamaleanCore.AC

open Normalization Spine Sorted

variable {TSig : GTermSignature}

/-- The engine's own `Canon` is the generic one at `acTop A`. -/
theorem canon_iff (A : ACSpec TSig) : ∀ t : GTerm TSig, AC.Canon A t ↔ Normalization.Canon (acTop A) t
  | .fresh _ => Iff.rfl
  | .const _ => Iff.rfl
  | .func f args => by
      rw [Normalization.canon_func]
      simp only [AC.Canon]
      constructor
      · rintro ⟨hl, hfix⟩
        refine ⟨?_, hfix⟩
        intro a ha
        exact (canon_iff A a).mp (canonList_mem hl a ha)
      · rintro ⟨hl, hfix⟩
        refine ⟨?_, hfix⟩
        exact canonList_of_forall fun a ha => (canon_iff A a).mpr (hl a ha)
where
  canonList_mem : ∀ {l : List (GTerm TSig)}, AC.CanonList A l → ∀ a ∈ l, AC.Canon A a
    | [], _, a, ha => by simp at ha
    | _ :: _, ⟨h1, h2⟩, a, ha => by
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact h1
        · exact canonList_mem h2 a ha
  canonList_of_forall : ∀ {l : List (GTerm TSig)}, (∀ a ∈ l, AC.Canon A a) → AC.CanonList A l
    | [], _ => trivial
    | _ :: _, h => ⟨h _ (by simp), canonList_of_forall fun a ha => h a (by simp [ha])⟩

theorem acTop_topCanon (A : ACSpec TSig) : TopCanon (acTop A) := by
  intro f args hargs
  rw [← canon_iff]
  exact canon_acTop A f args fun a ha => (canon_iff A a).mpr (Normalization.canonList_iff.mp hargs a ha)

/-- Every element of a bag is a subterm of the term. -/
theorem bag_subterm (f : TSig.FunSym) (t : GTerm TSig) : ∀ v ∈ bag f t, v.IsSubterm t := by
  intro v hv
  simp only [bag, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact (spineOf_subterm f t).1
  · exact (spineOf_subterm f t).2 v hv

/-- A subterm of `acTop A f args` at a declared head is an `f`-application or a subterm of
an argument. -/
theorem subterm_acTop (A : ACSpec TSig) {f : TSig.FunSym} {d : SpineDecl TSig}
    (hd : A.declFor f = some d) (args : List (GTerm TSig)) (u : GTerm TSig)
    (h : u.IsSubterm (acTop A f args)) :
    (∃ bs, u = .func f bs) ∨ ∃ a ∈ args, u.IsSubterm a := by
  by_cases hlen : args.length = 2
  · match args, hlen with
    | [b, e], _ =>
        cases hbag : d.baseInBag with
        | false =>
            rw [acTop_dh A hd hbag] at h
            rcases subterm_canonTop f _ u h with h' | h'
            · exact Or.inl h'
            · cases h' with
              | refl => exact Or.inl ⟨_, rfl⟩
              | func ha hsub => exact Or.inr ⟨_, ha, hsub⟩
        | true =>
            obtain ⟨c, x, cs, hm, htop⟩ := acTop_ac A hd hbag b e
            rw [htop] at h
            rcases subterm_rebuild f _ _ u h with h' | h' | ⟨y, hy, huy⟩
            · exact Or.inl h'
            · have hc : c ∈ bag f b ++ bag f e := by
                have := (mem_insertAll (a := c) (xs := bag f b ++ bag f e) (ys := [])).mp (by rw [hm]; simp)
                simpa using this
              rcases List.mem_append.mp hc with hc | hc
              · exact Or.inr ⟨b, by simp, h'.trans (bag_subterm f b c hc)⟩
              · exact Or.inr ⟨e, by simp, h'.trans (bag_subterm f e c hc)⟩
            · have hy' : y ∈ bag f b ++ bag f e := by
                have := (mem_insertAll (a := y) (xs := bag f b ++ bag f e) (ys := [])).mp
                  (by rw [hm]; simp [hy])
                simpa using this
              rcases List.mem_append.mp hy' with hy' | hy'
              · exact Or.inr ⟨b, by simp, huy.trans (bag_subterm f b y hy')⟩
              · exact Or.inr ⟨e, by simp, huy.trans (bag_subterm f e y hy')⟩
  · rw [acTop_len A f args hlen] at h
    cases h with
    | refl => exact Or.inl ⟨_, rfl⟩
    | func ha hsub => exact Or.inr ⟨_, ha, hsub⟩

theorem ofAC_alien_subterm (A : ACSpec TSig) :
    ∀ f, (RTheory.ofAC A).isOpaque f = false → ∀ (args : List (GTerm TSig)) (u : GTerm TSig),
      u.IsSubterm ((RTheory.ofAC A).top f args) →
      (∀ g bs, u = .func g bs → (RTheory.ofAC A).isOpaque g = true) →
      ∃ a ∈ args, u.IsSubterm a := by
  intro f hf args u hu halien
  simp only [RTheory.ofAC, Option.isNone_eq_false_iff, Option.isSome_iff_exists] at hf
  obtain ⟨d, hd⟩ := hf
  rcases subterm_acTop A hd args u hu with ⟨bs, rfl⟩ | h
  · have := halien f bs rfl
    simp [RTheory.ofAC, hd] at this
  · exact h

theorem ofAC_equations_inTheory (A : ACSpec TSig) :
    ∀ e ∈ (RTheory.ofAC A).equations,
      patInTheory (RTheory.ofAC A).isOpaque e.1 = true ∧
        patInTheory (RTheory.ofAC A).isOpaque e.2 = true := by
  intro e he
  simp only [RTheory.equations, RTheory.ofAC, List.append_nil, ACSpec.equations,
    List.mem_flatMap] at he
  obtain ⟨d, hd, he⟩ := he
  have hdecl : A.declFor d.head = some d := declFor_of_mem A hd
  have hin : (RTheory.ofAC A).isOpaque d.head = false := by simp [RTheory.ofAC, hdecl]
  simp only [SpineDecl.equations, Spine.towerEq, List.mem_append, List.mem_singleton] at he
  rcases he with rfl | he
  · simp [patInTheory, patInTheoryList, hin]
  · split at he
    · simp only [List.mem_singleton] at he
      subst he
      simp [patInTheory, patInTheoryList, hin]
    · simp at he

/-- **Every AC theory is composable.** -/
theorem ofAC_composable (A : ACSpec TSig) : (RTheory.ofAC A).Composable where
  topCanon := acTop_topCanon A
  alien_subterm := ofAC_alien_subterm A
  equations_inTheory := ofAC_equations_inTheory A

end TamaleanCore.AC
