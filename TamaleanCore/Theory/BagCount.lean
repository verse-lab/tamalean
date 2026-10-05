import TamaleanCore.Theory.SortedInsert

/-!
# Bags as sorted lists: parity cancellation

A sorted list is the canonical representative of a multiset (`Sorted.sorted_eq_of_perm`).
This module adds the one operation a *nilpotent* AC symbol needs on top of that:
`cancelPairs` deletes equal adjacent pairs.  On a sorted list equal elements are
adjacent, so what survives is exactly the elements of odd multiplicity, each once
(`count_cancelPairs`): the list's **parity vector**.  `cancel_canon` is the payoff —
two sorted lists with the same parities cancel to the same list — and it is what
makes xor's normal form (in the separate theory library) a function of the parity vector.

Structural recursion only: the kernel evaluates `cancelPairs` under `decide`.
-/

namespace TamaleanCore.Sorted

open TamaleanCore TamaleanCore.TermOrder

variable {TSig : GTermSignature}

/-- Delete equal adjacent pairs, left to right.  On a sorted list this keeps exactly
the elements of odd multiplicity, once each. -/
def cancelPairs : List (GTerm TSig) → List (GTerm TSig)
  | x :: y :: rest => if x = y then cancelPairs rest else x :: cancelPairs (y :: rest)
  | l => l

@[simp] theorem cancelPairs_nil : cancelPairs ([] : List (GTerm TSig)) = [] := rfl

@[simp] theorem cancelPairs_single (x : GTerm TSig) : cancelPairs [x] = [x] := rfl

theorem cancelPairs_cons_cons (x y : GTerm TSig) (rest : List (GTerm TSig)) :
    cancelPairs (x :: y :: rest) =
      if x = y then cancelPairs rest else x :: cancelPairs (y :: rest) := rfl

/-- An induction principle following `cancelPairs`' own recursion. -/
theorem cancelPairs_induction {motive : List (GTerm TSig) → Prop}
    (nil : motive []) (single : ∀ x, motive [x])
    (step : ∀ x y rest, motive rest → motive (y :: rest) → motive (x :: y :: rest)) :
    ∀ l, motive l
  | [] => nil
  | [x] => single x
  | x :: y :: rest =>
      step x y rest (cancelPairs_induction nil single step rest)
        (cancelPairs_induction nil single step (y :: rest))

/-- `cancelPairs` only deletes. -/
theorem cancelPairs_sublist : ∀ l : List (GTerm TSig), (cancelPairs l).Sublist l := by
  intro l
  induction l using cancelPairs_induction with
  | nil => exact List.Sublist.slnil
  | single x => exact List.Sublist.refl _
  | step x y rest ih₁ ih₂ =>
      rw [cancelPairs_cons_cons]
      split
      · exact (ih₁.cons y).cons x
      · exact ih₂.cons_cons x

theorem mem_of_mem_cancelPairs {x : GTerm TSig} {l : List (GTerm TSig)}
    (h : x ∈ cancelPairs l) : x ∈ l :=
  (cancelPairs_sublist l).subset h

/-- Cancelling keeps a sorted list sorted. -/
theorem cancelPairs_sorted {l : List (GTerm TSig)} (h : Sorted l) : Sorted (cancelPairs l) :=
  List.Pairwise.sublist (cancelPairs_sublist l) h

/-- On a sorted list, the head's strict successors are all strictly above it: if the
head differs from the next element, it occurs nowhere after. -/
private theorem count_tail_zero {x y : GTerm TSig} {rest : List (GTerm TSig)}
    (hs : Sorted (x :: y :: rest)) (hxy : x ≠ y) : List.count x (y :: rest) = 0 := by
  rw [List.count_eq_zero]
  intro hx
  rw [sorted_cons] at hs
  obtain ⟨hx₁, hs'⟩ := hs
  rw [sorted_cons] at hs'
  rcases List.mem_cons.mp hx with h | h
  · exact hxy h
  · exact hxy (le_antisymm (hx₁ y (by simp)) (hs'.1 x h))

/-- **The parity law.**  On a sorted list, `cancelPairs` keeps each element with
multiplicity equal to its original multiplicity mod 2. -/
theorem count_cancelPairs (x : GTerm TSig) :
    ∀ {l : List (GTerm TSig)}, Sorted l →
      List.count x (cancelPairs l) = List.count x l % 2 := by
  intro l
  induction l using cancelPairs_induction with
  | nil => intro _; simp
  | single y =>
      intro _
      simp only [cancelPairs_single, List.count_singleton]
      split <;> simp
  | step a b rest ih₁ ih₂ =>
      intro hs
      have hs₂ : Sorted (b :: rest) := (sorted_cons.mp hs).2
      have hs₁ : Sorted rest := (sorted_cons.mp hs₂).2
      rw [cancelPairs_cons_cons]
      split
      · rename_i hab
        subst hab
        rw [ih₁ hs₁, List.count_cons, List.count_cons]
        split <;> omega
      · rename_i hab
        have hr : List.count x (a :: b :: rest) =
            List.count x (b :: rest) + if a == x then 1 else 0 := List.count_cons
        rw [List.count_cons, ih₂ hs₂, hr]
        by_cases hxa : a = x
        · subst hxa
          rw [count_tail_zero hs hab]
          simp
        · simp [beq_iff_eq, hxa]

/-- Every element survives at most once. -/
theorem cancelPairs_nodup {l : List (GTerm TSig)} (h : Sorted l) : (cancelPairs l).Nodup := by
  rw [List.nodup_iff_count]
  intro x
  rw [count_cancelPairs x h]
  omega

/-- A list without duplicates has no equal pair to cancel. -/
theorem cancelPairs_of_nodup : ∀ {l : List (GTerm TSig)}, l.Nodup → cancelPairs l = l := by
  intro l
  induction l using cancelPairs_induction with
  | nil => intro _; rfl
  | single x => intro _; rfl
  | step x y rest _ ih₂ =>
      intro hn
      rw [cancelPairs_cons_cons]
      have hxy : x ≠ y := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
      rw [ite_eq_right hxy, ih₂ (List.nodup_cons.mp hn).2]

/-- **Canonicity.**  Two sorted lists with the same parity for every element cancel to
the same list. -/
theorem cancel_canon {l₁ l₂ : List (GTerm TSig)} (h₁ : Sorted l₁) (h₂ : Sorted l₂)
    (hc : ∀ x, List.count x l₁ % 2 = List.count x l₂ % 2) :
    cancelPairs l₁ = cancelPairs l₂ := by
  refine sorted_eq_of_perm (cancelPairs_sorted h₁) (cancelPairs_sorted h₂) ?_
  rw [List.perm_iff_count]
  intro x
  rw [count_cancelPairs x h₁, count_cancelPairs x h₂, hc]

/-! ## The parity normal form of an arbitrary list -/

theorem perm_insertAll_nil (l : List (GTerm TSig)) : (insertAll l []).Perm l := by
  simpa using insertAll_perm l []

/-- Sort, then cancel pairs: the canonical list of the elements of odd multiplicity. -/
def parity (l : List (GTerm TSig)) : List (GTerm TSig) := cancelPairs (insertAll l [])

theorem parity_sorted (l : List (GTerm TSig)) : Sorted (parity l) :=
  cancelPairs_sorted (insertAll_sorted l sorted_nil)

theorem parity_nodup (l : List (GTerm TSig)) : (parity l).Nodup :=
  cancelPairs_nodup (insertAll_sorted l sorted_nil)

theorem count_parity (x : GTerm TSig) (l : List (GTerm TSig)) :
    List.count x (parity l) = List.count x l % 2 := by
  rw [parity, count_cancelPairs x (insertAll_sorted l sorted_nil),
    (perm_insertAll_nil l).count_eq]

theorem mem_of_mem_parity {x : GTerm TSig} {l : List (GTerm TSig)} (h : x ∈ parity l) :
    x ∈ l := by
  have := mem_insertAll.mp (mem_of_mem_cancelPairs h)
  simpa using this

/-- `parity` depends only on the parity vector of its input. -/
theorem parity_eq {l₁ l₂ : List (GTerm TSig)}
    (hc : ∀ x, List.count x l₁ % 2 = List.count x l₂ % 2) : parity l₁ = parity l₂ := by
  refine cancel_canon (insertAll_sorted l₁ sorted_nil) (insertAll_sorted l₂ sorted_nil) ?_
  intro x
  rw [(perm_insertAll_nil l₁).count_eq,
    (perm_insertAll_nil l₂).count_eq, hc]

/-- A sorted duplicate-free list is its own parity normal form. -/
theorem parity_of_sorted_nodup {l : List (GTerm TSig)} (hs : Sorted l) (hn : l.Nodup) :
    parity l = l := by
  rw [parity, insertAll_of_sorted hs, cancelPairs_of_nodup hn]

end TamaleanCore.Sorted
