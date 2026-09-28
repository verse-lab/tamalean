import TamaleanCore.TermOrder

/-!
# Sorted insertion for the term order

`sortedInsert` and its algebra: length, membership, commutation of two insertions
(`sortedInsert_comm`), preservation of sortedness (`sortedInsert_sorted`), and the
"insert at the end" characterization (`sortedInsert_eq_append`).  On top of it,
`insertAll` inserts a whole list, and `insertAll_canon` says the result depends on the
input only up to permutation — a *sorted* list is the canonical representative of a
multiset of terms, which is what an AC symbol's argument bag will be.

This was the DH normalizer's spec §2 (`DH.Insert`) and §4.3 (`DH.Fix`), where it served
the DH exponent list; nothing in it mentions a designated symbol.  The commutation
theorem `sortedInsert_comm_of` keeps its abstract order hypotheses; `sortedInsert_comm`
discharges them with `TermOrder`.  The DH instance (in the separate theory
library) re-exports every name, so `DH.sortedInsert`, `DH.Fix.Sorted`, … are these very constants.

Structural recursion only — the kernel has to evaluate these under `decide`.
-/

namespace TamaleanCore.Sorted

open TamaleanCore TamaleanCore.TermOrder

variable {TSig : GTermSignature}

/-- Insert into a `le`-sorted list, keeping it sorted. -/
def sortedInsert (x : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: sortedInsert x ys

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

theorem mem_sortedInsert {a x : GTerm TSig} {l : List (GTerm TSig)} :
    a ∈ sortedInsert x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp
  | cons c cs ih =>
      by_cases h : le x c
      · simp [sortedInsert_cons, h]
      · simp only [sortedInsert_cons, if_neg h, List.mem_cons, ih]
        exact or_left_comm

/-! ## Commutativity of insertion -/

section Order

variable (hTotal : ∀ a b : GTerm TSig, le a b = true ∨ le b a = true)
variable (hAnti : ∀ {a b : GTerm TSig}, le a b = true → le b a = true → a = b)
variable (hTrans : ∀ {a b c : GTerm TSig}, le a b = true → le b c = true → le a c = true)

include hTotal hAnti hTrans in
theorem sortedInsert_comm_of (x y : GTerm TSig) (l : List (GTerm TSig)) :
    sortedInsert y (sortedInsert x l) = sortedInsert x (sortedInsert y l) := by
  induction l with
  | nil =>
      by_cases hxy : le x y = true
      · by_cases hyx : le y x = true
        · have : x = y := hAnti hxy hyx
          subst this; rfl
        · simp [sortedInsert_cons, hxy, hyx]
      · have hyx : le y x = true := by
          rcases hTotal x y with h | h
          · exact absurd h hxy
          · exact h
        simp [sortedInsert_cons, hxy, hyx]
  | cons c cs ih =>
      by_cases hxc : le x c = true
      · by_cases hyc : le y c = true
        · -- both go in front of `c`
          by_cases hxy : le x y = true
          · by_cases hyx : le y x = true
            · have : x = y := hAnti hxy hyx
              subst this; rfl
            · simp [sortedInsert_cons, hxc, hyc, hxy, hyx]
          · have hyx : le y x = true := by
              rcases hTotal x y with h | h
              · exact absurd h hxy
              · exact h
            simp [sortedInsert_cons, hxc, hyc, hxy, hyx]
        · -- `x` in front of `c`, `y` behind it; transitivity forces `¬ le y x`
          have hyx : le y x ≠ true := fun h => hyc (hTrans h hxc)
          simp [sortedInsert_cons, hxc, hyc, hyx]
      · by_cases hyc : le y c = true
        · -- symmetric
          have hxy : le x y ≠ true := fun h => hxc (hTrans h hyc)
          simp [sortedInsert_cons, hxc, hyc, hxy]
        · -- both behind `c`
          simp [sortedInsert_cons, hxc, hyc, ih]

end Order

/-! ## Sorted lists -/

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

private theorem cons_eq_append_of_all_eq {y : GTerm TSig} :
    ∀ {ys : List (GTerm TSig)}, (∀ z ∈ ys, z = y) → y :: ys = ys ++ [y]
  | [], _ => rfl
  | z :: zs, h => by
      have hz : z = y := h z (by simp)
      subst hz
      have ih := cons_eq_append_of_all_eq (ys := zs) (fun w hw => h w (by simp [hw]))
      simpa using congrArg (List.cons z) ih

/-- Inserting an element that is at least everything in a sorted list appends it.
Uses antisymmetry of `le` (for the ties). -/
theorem sortedInsert_eq_append
    (hanti : ∀ a b : GTerm TSig, le a b = true → le b a = true → a = b)
    {a : GTerm TSig} : ∀ {l : List (GTerm TSig)}, Sorted l → (∀ y ∈ l, le y a = true) →
      sortedInsert a l = l ++ [a]
  | [], _, _ => rfl
  | y :: ys, hs, hle => by
      rw [sorted_cons] at hs
      rw [sortedInsert]
      split
      · rename_i hay
        have hya : le y a = true := hle y (by simp)
        have hEq : a = y := hanti _ _ hay hya
        subst hEq
        have hall : ∀ z ∈ ys, z = a := fun z hz => hanti _ _ (hle z (by simp [hz])) (hs.1 z hz)
        simpa using congrArg (List.cons a) (cons_eq_append_of_all_eq hall)
      · have ih := sortedInsert_eq_append hanti hs.2 (fun z hz => hle z (by simp [hz]))
        simpa using congrArg (List.cons y) ih

/-! ## The concrete order -/

/-- `sortedInsert` commutes — `sortedInsert_comm_of` with `TermOrder`'s facts supplied. -/
theorem sortedInsert_comm (x y : GTerm TSig) (l : List (GTerm TSig)) :
    sortedInsert y (sortedInsert x l) = sortedInsert x (sortedInsert y l) :=
  sortedInsert_comm_of le_total le_antisymm le_trans x y l

/-! ## Inserting a whole list: sorted lists as canonical multisets -/

/-- Insert every element of `xs` into `ys`.  Structural in `xs`. -/
def insertAll : List (GTerm TSig) → List (GTerm TSig) → List (GTerm TSig)
  | [], ys => ys
  | x :: xs, ys => insertAll xs (sortedInsert x ys)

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

end TamaleanCore.Sorted
