module

public import Tamalean.Engine.Search.Reachable
public import Mathlib.Data.List.Forall2
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Normalized.TraceFormula

/-!
# Formulas of one skeleton whose atoms agree on the bound variables

What the check reads of a universal (`universalDecided`), what the witness evaluator reads of a
quantifier (`TraceEval.decidesB`), the scope's test of guards (`guardsArgwiseIn`) and whether
binders occur (`NNFFormula.bindersOccur`) read, of each atom, only what it says of the variables
and slots bound around it.  Two formulas of one skeleton whose atoms agree on that (`FSim`) are
read alike.  What two atoms are asked is given by a relation on actions (`act`) and one on terms
(`pat`), at the bound variables; their slots agree on the bound slots, and a time equality may be
turned round (`AtomSim`).

Three operations give such formulas, each from what it does to a pattern: a capture-free
substitution (`fsim_subst`), the canonical orientation of time equalities (`fsim_canonTEqAll`),
and the normal form, which keeps a bound variable where it stands (`fsim_toNormal`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The lists agree on the elements of `E`: each is in both or in neither. -/
@[expose] def ListAgree {α : Type} (E L L' : List α) : Prop := ∀ u ∈ E, u ∈ L ↔ u ∈ L'

/-- The slots agree on the bound slots `T`: one of them is a bound slot exactly when the other
is, and then they are equal. -/
@[expose] def TAgree (T : List TimeMetaId) (i i' : TimeMetaId) : Prop := ∀ u ∈ T, u = i ↔ u = i'

theorem ListAgree.refl {α : Type} (E L : List α) : ListAgree E L L := fun _ _ => Iff.rfl

theorem TAgree.refl (T : List TimeMetaId) (i : TimeMetaId) : TAgree T i i := fun _ _ => Iff.rfl

theorem TAgree.eq_of_mem {T : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hi : i ∈ T) : i' = i :=
  ((h i hi).mp rfl).symm

theorem TAgree.eq_of_mem' {T : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hi : i' ∈ T) : i = i' :=
  ((h i' hi).mpr rfl).symm

theorem TAgree.eq_iff {T : List TimeMetaId} {i i' u : TimeMetaId} (h : TAgree T i i')
    (hu : u ∈ T) : i = u ↔ i' = u :=
  ⟨fun e => ((h u hu).mp e.symm).symm, fun e => ((h u hu).mpr e.symm).symm⟩

theorem TAgree.mem_iff {T I : List TimeMetaId} {i i' : TimeMetaId} (h : TAgree T i i')
    (hI : ∀ u ∈ I, u ∈ T) : i ∈ I ↔ i' ∈ I := by
  constructor
  · intro hi; rwa [h.eq_of_mem (hI i hi)]
  · intro hi; rwa [h.eq_of_mem' (hI i' hi)]

/-! ## The relation -/

section Rel

variable (act : List TermMetaId → GActionPattern Sig → GActionPattern Sig → Prop)
  (pat : List TermMetaId → Sig.GTermPattern → Sig.GTermPattern → Prop)

/-- **Two atoms that agree at the bound variables `E` and slots `T`**: of one constructor, actions
related by `act` and terms by `pat` at `E`, slots agreeing on `T`, a time equality possibly turned
round. -/
@[expose] def AtomSim (E : List TermMetaId) (T : List TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig → Prop
  | .action G i, .action G' i' => act E G G' ∧ TAgree T i i'
  | .mEq s t, .mEq s' t' => pat E s s' ∧ pat E t t'
  | .tEq i j, .tEq i' j' =>
      (TAgree T i i' ∧ TAgree T j j') ∨ (TAgree T i j' ∧ TAgree T j i')
  | .tLt i j, .tLt i' j' => TAgree T i i' ∧ TAgree T j j'
  | _, _ => False

/-- **Two formulas of one skeleton whose atoms agree** (`AtomSim`) at the variables and slots of
`E` and `T` and those bound on the way to the atom. -/
inductive FSim : List TermMetaId → List TimeMetaId → NNFFormula Sig → NNFFormula Sig → Prop
  | tt (E T) : FSim E T .tt .tt
  | ff (E T) : FSim E T .ff .ff
  | atom {E T} (b : Bool) {a a' : FormulaAtom Sig} : AtomSim act pat E T a a' →
      FSim E T (.atom b a) (.atom b a')
  | and {E T} {l l' r r' : NNFFormula Sig} : FSim E T l l' → FSim E T r r' →
      FSim E T (.and l r) (.and l' r')
  | or {E T} {l l' r r' : NNFFormula Sig} : FSim E T l l' → FSim E T r r' →
      FSim E T (.or l r) (.or l' r')
  | allM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : FSim (x :: E) T b b' →
      FSim E T (.allM s x b) (.allM s x b')
  | exM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : FSim (x :: E) T b b' →
      FSim E T (.exM s x b) (.exM s x b')
  | allT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : FSim E (i :: T) b b' →
      FSim E T (.allT i b) (.allT i b')
  | exT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : FSim E (i :: T) b b' →
      FSim E T (.exT i b) (.exT i b')

end Rel

variable {act : List TermMetaId → GActionPattern Sig → GActionPattern Sig → Prop}
  {pat : List TermMetaId → Sig.GTermPattern → Sig.GTermPattern → Prop}
  {E : List TermMetaId} {T : List TimeMetaId}

theorem AtomSim.refl (hA : ∀ E G, act E G G) (hP : ∀ E p, pat E p p) (E : List TermMetaId)
    (T : List TimeMetaId) : ∀ a : FormulaAtom Sig, AtomSim act pat E T a a
  | .action G _ => ⟨hA E G, TAgree.refl _ _⟩
  | .mEq s t => ⟨hP E s, hP E t⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

theorem FSim.disjuncts {B B' : NNFFormula Sig} (h : FSim act pat E T B B') :
    List.Forall₂ (FSim act pat E T) B.disjuncts B'.disjuncts := by
  induction h with
  | or _ _ ihl ihr => exact List.rel_append ihl ihr
  | tt => exact .cons (.tt _ _) .nil
  | ff => exact .cons (.ff _ _) .nil
  | atom b ha => exact .cons (.atom b ha) .nil
  | and hl hr => exact .cons (.and hl hr) .nil
  | allM s x hb => exact .cons (.allM s x hb) .nil
  | exM s x hb => exact .cons (.exM s x hb) .nil
  | allT i hb => exact .cons (.allT i hb) .nil
  | exT i hb => exact .cons (.exT i hb) .nil

theorem FSim.peelAllAux : ∀ (φ : NNFFormula Sig) {ψ : NNFFormula Sig} (X0 : List TermMetaId)
    (I0 : List TimeMetaId) {E : List TermMetaId} {T : List TimeMetaId},
    FSim act pat (X0 ++ E) (I0 ++ T) φ ψ →
      (ψ.peelAllAux X0 I0).1 = (φ.peelAllAux X0 I0).1 ∧
      (ψ.peelAllAux X0 I0).2.1 = (φ.peelAllAux X0 I0).2.1 ∧
      FSim act pat ((φ.peelAllAux X0 I0).1 ++ E) ((φ.peelAllAux X0 I0).2.1 ++ T)
        (φ.peelAllAux X0 I0).2.2 (ψ.peelAllAux X0 I0).2.2
  | .allM s x b, _, X0, I0, E, T, h => by
      cases h with
      | allM _ _ hb =>
          cases s with
          | msg => exact FSim.peelAllAux b (x :: X0) I0 hb
          | fresh => exact ⟨rfl, rfl, .allM _ _ hb⟩
          | pub => exact ⟨rfl, rfl, .allM _ _ hb⟩
  | .allT i b, _, X0, I0, E, T, h => by
      cases h with
      | allT _ hb => exact FSim.peelAllAux b X0 (i :: I0) hb
  | .tt, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .tt _ _⟩
  | .ff, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, .ff _ _⟩
  | .atom b a, _, _, _, _, _, h => by cases h with | atom _ ha => exact ⟨rfl, rfl, .atom b ha⟩
  | .and l r, _, _, _, _, _, h => by cases h with | and hl hr => exact ⟨rfl, rfl, .and hl hr⟩
  | .or l r, _, _, _, _, _, h => by cases h with | or hl hr => exact ⟨rfl, rfl, .or hl hr⟩
  | .exM s x b, _, _, _, _, _, h => by
      cases h with | exM _ _ hb => exact ⟨rfl, rfl, .exM _ _ hb⟩
  | .exT i b, _, _, _, _, _, h => by cases h with | exT _ hb => exact ⟨rfl, rfl, .exT _ hb⟩

/-! ## Capture-free substitution -/

/-- **A substitution that fixes the variables of `E` and brings none of them in keeps which of
them a pattern mentions.** -/
theorem listAgree_subst {σ : TermMetaId → Sig.GTermPattern} (hE : ∀ x ∈ E, σ x = .metaVar x)
    (P : Sig.GTermPattern) (hfree : ∀ y ∈ P.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    ListAgree E P.metas (P.subst σ).metas := by
  intro x hx
  constructor
  · intro hm
    exact GTermPattern.mem_metas_subst_of_mem σ P hm (by rw [hE x hx]; simp)
  · intro hm
    obtain ⟨m, hm, hxm⟩ := GTermPattern.mem_metas_subst_of σ P hm
    by_cases hmE : m ∈ E
    · rw [hE m hmE] at hxm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hxm
      subst hxm
      exact hm
    · exact absurd hxm (hfree m hm hmE x hx)

theorem tAgree_rename {ρ : TimeMetaId → TimeMetaId} (hT : ∀ u ∈ T, ρ u = u) {i : TimeMetaId}
    (hi : i ∉ T → ρ i ∉ T) : TAgree T i (ρ i) := by
  intro u hu
  by_cases hiT : i ∈ T
  · rw [hT i hiT]
  · constructor
    · rintro rfl; exact absurd hu hiT
    · rintro rfl; exact absurd hu (hi hiT)

theorem shadowT_fix {σ : TermMetaId → Sig.GTermPattern} (hE : ∀ x ∈ E, σ x = .metaVar x)
    (x : TermMetaId) : ∀ y ∈ x :: E, shadowT σ x y = .metaVar y := by
  intro y hy
  unfold shadowT
  split
  · rename_i h; rw [h]
  · rename_i h
    exact hE y ((List.mem_cons.mp hy).resolve_left h)

theorem shadowI_fix {ρ : TimeMetaId → TimeMetaId} (hT : ∀ u ∈ T, ρ u = u) (i : TimeMetaId) :
    ∀ u ∈ i :: T, shadowI ρ i u = u := by
  intro u hu
  unfold shadowI
  split
  · rename_i h; rw [h]
  · rename_i h
    exact hT u ((List.mem_cons.mp hu).resolve_left h)

/-- **A capture-free substitution gives a formula of the same skeleton whose atoms agree**, where
it fixes the bound variables of `E` and `T` and brings none of them in, and where such a
substitution relates an action and a term to their instances. -/
theorem fsim_subst
    (hA : ∀ {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern},
      (∀ x ∈ E, σ x = .metaVar x) → ∀ G : GActionPattern Sig,
      (∀ y ∈ G.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) → act E G (G.subst σ))
    (hP : ∀ {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern},
      (∀ x ∈ E, σ x = .metaVar x) → ∀ p : Sig.GTermPattern,
      (∀ y ∈ p.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) → pat E p (p.subst σ)) :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {E : List TermMetaId} {T : List TimeMetaId},
    (∀ x ∈ E, σ x = .metaVar x) → (∀ u ∈ T, ρ u = u) →
    (∀ y ∈ φ.freeTermMetas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) →
    (∀ j ∈ φ.freeTimeMetas, j ∉ T → ρ j ∉ T) → φ.captureFree σ ρ = true →
    FSim act pat E T φ (φ.subst σ ρ)
  | .tt, _, _, _, _, _, _, _, _, _ => .tt _ _
  | .ff, _, _, _, _, _, _, _, _, _ => .ff _ _
  | .atom b a, σ, ρ, E, T, hE, hT, hM, hI, _ => by
      refine .atom b ?_
      cases a with
      | action G i =>
          exact ⟨hA hE G fun y hy => hM y hy,
            tAgree_rename hT fun h => hI i (by simp [NNFFormula.freeTimeMetas,
              FormulaAtom.toTrace, TraceFormula.timeMetas]) h⟩
      | mEq s t =>
          have hM' : ∀ y ∈ s.metas ++ t.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas := hM
          exact ⟨hP hE s fun y hy => hM' y (List.mem_append_left _ hy),
            hP hE t fun y hy => hM' y (List.mem_append_right _ hy)⟩
      | tEq i j =>
          refine .inl
            ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
      | tLt i j =>
          refine ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .and
        (fsim_subst hA hP l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (fsim_subst hA hP r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .or l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .or
        (fsim_subst hA hP l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (fsim_subst hA hP r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .allM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc
  | .exM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      have hb := fsim_subst hA hP b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => by
        have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
        have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
        unfold shadowT
        simp only [hyx, ↓reduceIte]
        rcases List.mem_cons.mp hx' with rfl | hx'
        · simpa using (hc.1 y hy).resolve_left hyx
        · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx')
        (fun j hj => hI j hj) hc.2
      first | exact .allM s x hb | exact .exM s x hb
  | .allT i b, σ, ρ, E, T, hE, hT, hM, hI, hc
  | .exT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      have hb := fsim_subst hA hP b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => by
          have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
          have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
          unfold shadowI
          simp only [hji, ↓reduceIte]
          have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
          have h2 := (hc.1 j hj).resolve_left hji
          intro hm
          rcases List.mem_cons.mp hm with h | h
          · exact h2 h
          · exact h1 h) hc.2
      first | exact .allT i hb | exact .exT i hb

/-- A capture-free substitution, of a formula with no bound variable around it. -/
theorem fsim_subst_nil
    (hA : ∀ {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern},
      (∀ x ∈ E, σ x = .metaVar x) → ∀ G : GActionPattern Sig,
      (∀ y ∈ G.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) → act E G (G.subst σ))
    (hP : ∀ {E : List TermMetaId} {σ : TermMetaId → Sig.GTermPattern},
      (∀ x ∈ E, σ x = .metaVar x) → ∀ p : Sig.GTermPattern,
      (∀ y ∈ p.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) → pat E p (p.subst σ))
    {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern} {ρ : TimeMetaId → TimeMetaId}
    (hc : φ.captureFree σ ρ = true) : FSim act pat [] [] φ (φ.subst σ ρ) :=
  fsim_subst hA hP φ nofun nofun (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) hc

/-! ## Time equalities turned round -/

theorem fsim_canonTEqAll (hA : ∀ E G, act E G G) (hP : ∀ E p, pat E p p) (E : List TermMetaId)
    (T : List TimeMetaId) : ∀ φ : NNFFormula Sig, FSim act pat E T φ (canonTEqAll φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b a => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq]
          split
          · exact .atom b (.inr ⟨TAgree.refl _ _, TAgree.refl _ _⟩)
          · exact .atom b (AtomSim.refl hA hP _ _ _)
      | _ => exact .atom b (AtomSim.refl hA hP _ _ _)
  | .and l r => .and (fsim_canonTEqAll hA hP E T l) (fsim_canonTEqAll hA hP E T r)
  | .or l r => .or (fsim_canonTEqAll hA hP E T l) (fsim_canonTEqAll hA hP E T r)
  | .allM s x b => .allM s x (fsim_canonTEqAll hA hP (x :: E) T b)
  | .exM s x b => .exM s x (fsim_canonTEqAll hA hP (x :: E) T b)
  | .allT i b => .allT i (fsim_canonTEqAll hA hP E (i :: T) b)
  | .exT i b => .exT i (fsim_canonTEqAll hA hP E (i :: T) b)

/-! ## The normal form -/

/-- **A formula in normal form agrees with the formula**, where the normal form of an action and
of a term, at the variables bound around it, agree with them. -/
theorem fsim_toNormal [Destructors Sig.toGTermSignature] (Th : GTheory Sig)
    (hA : ∀ bound (G : GActionPattern Sig), act bound G (G.normFree Th bound))
    (hP : ∀ bound (p : Sig.GTermPattern), pat bound p (p.normFree Th bound)) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (Tm : List TimeMetaId),
      FSim act pat bound Tm φ (φ.toNormal Th bound)
  | .tt, _, _ => .tt _ _
  | .ff, _, _ => .ff _ _
  | .atom b a, bound, Tm => .atom b (by
      cases a with
      | action G _ => exact ⟨hA bound G, TAgree.refl _ _⟩
      | mEq l r => exact ⟨hP bound l, hP bound r⟩
      | tEq _ _ => exact .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
      | tLt _ _ => exact ⟨TAgree.refl _ _, TAgree.refl _ _⟩)
  | .and l r, bound, Tm =>
      .and (fsim_toNormal Th hA hP l bound Tm) (fsim_toNormal Th hA hP r bound Tm)
  | .or l r, bound, Tm =>
      .or (fsim_toNormal Th hA hP l bound Tm) (fsim_toNormal Th hA hP r bound Tm)
  | .allM s x f, bound, Tm => .allM s x (fsim_toNormal Th hA hP f (x :: bound) Tm)
  | .exM s x f, bound, Tm => .exM s x (fsim_toNormal Th hA hP f (x :: bound) Tm)
  | .allT i f, bound, Tm => .allT i (fsim_toNormal Th hA hP f bound (i :: Tm))
  | .exT i f, bound, Tm => .exT i (fsim_toNormal Th hA hP f bound (i :: Tm))

end Tamalean.Metatheory.Refutation.Search
