/-!
# List lemmas Lean core does not have

`TamaleanCore` imports no Mathlib; these are the few list lemmas of Mathlib's
(`Mathlib/Data/List/Basic.lean`, `GetD.lean`, `Induction.lean`) its proofs use, with the same
statements.  They live in `TamaleanCore.List`, so inside `namespace TamaleanCore` they are found
under Mathlib's names, and a file that imports Mathlib too sees no clash.
-/

namespace TamaleanCore.List

universe u v

variable {α : Type u} {β : Type v}

theorem filterMap_congr {f g : α → Option β} {l : List α} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem getD_eq_getElem (l : List α) (d : α) {n : Nat} (hn : n < l.length) :
    l.getD n d = l[n] := by
  simp [List.getD, hn]

theorem mem_of_mem_filter {p : α → Bool} {a : α} {l : List α} (h : a ∈ l.filter p) : a ∈ l :=
  (List.mem_filter.mp h).1

theorem idxOf_inj [BEq α] [LawfulBEq α] {l : List α} {x y : α} (hx : x ∈ l) :
    l.idxOf x = l.idxOf y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.idxOf_cons, beq_iff_eq] at h
    by_cases hax : a = x <;> by_cases hay : a = y
    · exact hax ▸ hay
    · subst hax; simp [hay] at h
    · subst hay; simp [hax] at h
    · simp [hax, hay] at h
      have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with e | e
        · exact absurd e.symm hax
        · exact e
      exact ih hx' h

/-- Induction on a list from the right: the empty list, then appending one element. -/
@[elab_as_elim] theorem reverseRecOn {motive : List α → Prop} (l : List α) (nil : motive [])
    (append_singleton : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) : motive l := by
  have h : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a t ih => rw [List.reverse_cons]; exact append_singleton _ a ih
  simpa using h l.reverse

end TamaleanCore.List
