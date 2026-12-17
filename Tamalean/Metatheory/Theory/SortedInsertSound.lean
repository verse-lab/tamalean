module

public import Tamalean.Engine.Theory.SortedInsert
import Tamalean.Metatheory.Theory.TermOrderSound
public import Mathlib.Data.List.Basic

/-!
# Sorted insertion: the proofs

That insertion keeps a list sorted (`Sorted`) and permutes it, and the lemmas about it.  The code
they are about is in `SortedInsert.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Sorted
open Tamalean.Engine Tamalean.Engine.Sorted

open Tamalean.Metatheory Tamalean.Metatheory.TermOrder Tamalean.Engine.TermOrder

variable {TSig : GTermSignature}

/-! ## Basic structural facts about `sortedInsert` -/

@[simp] theorem sortedInsert_nil (x : GTerm TSig) :
    sortedInsert x ([] : List (GTerm TSig)) = [x] := rfl

theorem sortedInsert_cons (x c : GTerm TSig) (cs : List (GTerm TSig)) :
    sortedInsert x (c :: cs) =
      if le x c then x :: c :: cs else c :: sortedInsert x cs := rfl

theorem sortedInsert_length (x : GTerm TSig) (l : List (GTerm TSig)) :
    (sortedInsert x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
      by_cases h : le x c <;> simp [sortedInsert_cons, h, ih]

/-! ## Sorted lists -/

-- The predicate is named after its namespace; Mathlib's linter for repeated namespace
-- components would ask for another name.
set_option linter.dupNamespace false in
/-- `l` is sorted for the structural order `TermOrder.le`. -/
def Sorted (l : List (GTerm TSig)) : Prop := l.Pairwise (fun a b => le a b = true)

theorem sorted_nil : Sorted ([] : List (GTerm TSig)) := List.Pairwise.nil

theorem sorted_cons {y : GTerm TSig} {ys : List (GTerm TSig)} :
    Sorted (y :: ys) ↔ ((∀ z ∈ ys, le y z = true) ∧ Sorted ys) := by
  simp [Sorted, List.pairwise_cons]

theorem sorted_append_one {l : List (GTerm TSig)} {a : GTerm TSig} :
    Sorted (l ++ [a]) ↔ (Sorted l ∧ ∀ y ∈ l, le y a = true) := by
  simp [Sorted, List.pairwise_append]

theorem sortedInsert_mem {x : GTerm TSig} {l : List (GTerm TSig)} {z : GTerm TSig}
    (hz : z ∈ sortedInsert x l) : z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [sortedInsert] at hz; exact Or.inl hz
  | cons y ys ih =>
      rw [sortedInsert] at hz
      split at hz
      · rcases List.mem_cons.mp hz with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rcases List.mem_cons.mp hz with h | h
        · exact Or.inr (by simp [h])
        · rcases ih h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (by simp [h'])

/-- Insertion keeps a sorted list sorted.  Uses totality and transitivity of `le`. -/
theorem sortedInsert_sorted
    (htot : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c : GTerm TSig, le a b = true → le b c = true → le a c = true)
    (x : GTerm TSig) : ∀ {l : List (GTerm TSig)}, Sorted l → Sorted (sortedInsert x l)
  | [], _ => by simp [sortedInsert, Sorted]
  | y :: ys, hs => by
      rw [sorted_cons] at hs
      rw [sortedInsert]
      split
      · rename_i hxy
        rw [sorted_cons]
        refine ⟨?_, by rw [sorted_cons]; exact hs⟩
        intro z hz
        rcases List.mem_cons.mp hz with h | h
        · exact h ▸ hxy
        · exact htrans _ _ _ hxy (hs.1 z h)
      · rename_i hxy
        have hyx : le y x = true := by
          rcases htot x y with h | h
          · exact absurd h hxy
          · exact h
        rw [sorted_cons]
        refine ⟨?_, sortedInsert_sorted htot htrans x hs.2⟩
        intro z hz
        rcases sortedInsert_mem hz with h | h
        · exact h ▸ hyx
        · exact hs.1 z h

/-! ## Inserting a whole list: sorted lists as canonical multisets -/

/-- Insertion is a permutation of consing. -/
theorem perm_sortedInsert (x : GTerm TSig) :
    ∀ l : List (GTerm TSig), (sortedInsert x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
      rw [sortedInsert_cons]
      split
      · exact List.Perm.refl _
      · exact ((perm_sortedInsert x ys).cons y).trans (List.Perm.swap x y ys)

/-- `insertAll` is a permutation of appending. -/
theorem insertAll_perm : ∀ (xs ys : List (GTerm TSig)), (insertAll xs ys).Perm (xs ++ ys)
  | [], _ => List.Perm.refl _
  | x :: xs, ys =>
      ((insertAll_perm xs _).trans ((perm_sortedInsert x ys).append_left xs)).trans
        List.perm_middle

/-- Inserting into a sorted list keeps it sorted, for every element inserted. -/
theorem insertAll_sorted (xs : List (GTerm TSig)) {ys : List (GTerm TSig)} (h : Sorted ys) :
    Sorted (insertAll xs ys) := by
  induction xs generalizing ys with
  | nil => exact h
  | cons x xs ih => exact ih (sortedInsert_sorted le_total le_trans' x h)

theorem insertAll_length (xs ys : List (GTerm TSig)) :
    (insertAll xs ys).length = xs.length + ys.length := by
  rw [(insertAll_perm xs ys).length_eq, List.length_append]

theorem mem_insertAll {a : GTerm TSig} {xs ys : List (GTerm TSig)} :
    a ∈ insertAll xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  rw [(insertAll_perm xs ys).mem_iff, List.mem_append]

/-- Two sorted lists that are permutations of each other are equal: a sorted list is
the canonical representative of its multiset. -/
theorem sorted_eq_of_perm {l₁ l₂ : List (GTerm TSig)} (h₁ : Sorted l₁) (h₂ : Sorted l₂)
    (hp : l₁.Perm l₂) : l₁ = l₂ :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hab hba) h₁ h₂ hp

/-- `insertAll … []` is a function of the multiset of its input. -/
theorem insertAll_canon {l₁ l₂ : List (GTerm TSig)} (hp : l₁.Perm l₂) :
    insertAll l₁ [] = insertAll l₂ [] :=
  sorted_eq_of_perm (insertAll_sorted l₁ sorted_nil) (insertAll_sorted l₂ sorted_nil)
    (((insertAll_perm l₁ []).trans (by simpa using hp)).trans (insertAll_perm l₂ []).symm)

/-- A sorted list is already canonical. -/
theorem insertAll_of_sorted {l : List (GTerm TSig)} (h : Sorted l) : insertAll l [] = l :=
  sorted_eq_of_perm (insertAll_sorted l sorted_nil) h (by simpa using insertAll_perm l [])

end Tamalean.Metatheory.Sorted
