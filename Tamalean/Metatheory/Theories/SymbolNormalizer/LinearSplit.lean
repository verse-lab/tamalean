module

public import Tamalean.Engine.Theory.SymbolNormalizer

/-!
# The key and the value of an atom of a linear merge

The arguments of `g` around its `i`-th (`argSplit`, `argPut`), and the key and the value of an atom
of a merge linear in that argument (`gSplit`, `linSplit`): an atom is `g` at its value put into its
key, and `g` at a value put into a key of the right length splits back into the two.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

/-! ## A list around one position -/

section Args

variable {α : Type}

theorem argPut_of_argSplit : ∀ {i : Nat} {l k : List α} {v : α}, argSplit i l = some (k, v) →
    argPut i v k = l ∧ k.length + 1 = l.length
  | 0, [], _, _, h | _ + 1, [], _, _, h => by simp [argSplit] at h
  | 0, a :: as, k, v, h => by
      simp only [argSplit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | i + 1, a :: as, k, v, h => by
      cases hs : argSplit i as with
      | none => simp [argSplit, hs] at h
      | some p =>
          simp only [argSplit, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₁, h₂⟩ := argPut_of_argSplit hs
          exact ⟨by simp [argPut, h₁], by simp [h₂]⟩

theorem le_of_argSplit : ∀ {i : Nat} {l k : List α} {v : α}, argSplit i l = some (k, v) →
    i ≤ k.length
  | 0, _, _, _, _ => Nat.zero_le _
  | _ + 1, [], _, _, h => by simp [argSplit] at h
  | i + 1, _ :: as, k, v, h => by
      cases hs : argSplit i as with
      | none => simp [argSplit, hs] at h
      | some p =>
          simp only [argSplit, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simpa using le_of_argSplit hs

theorem getElem?_argPut_self (v : α) :
    ∀ {i : Nat} {k : List α}, i ≤ k.length → (argPut i v k)[i]? = some v
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (by simp)
  | i + 1, _ :: k, h => getElem?_argPut_self v (i := i) (k := k) (by simpa using h)

theorem argSplit_argPut : ∀ {i : Nat} {k : List α} (v : α), i ≤ k.length →
    argSplit i (argPut i v k) = some (k, v)
  | 0, k, v, _ => by cases k <;> rfl
  | _ + 1, [], _, h => by simp at h
  | i + 1, a :: as, v, h => by
      simp only [argPut, argSplit, argSplit_argPut v (Nat.le_of_succ_le_succ h), Option.map_some]

theorem mem_argPut : ∀ {i : Nat} {v w : α} {k : List α}, w ∈ argPut i v k ↔ w = v ∨ w ∈ k
  | 0, _, _, _ => by simp [argPut]
  | _ + 1, _, _, [] => by simp [argPut]
  | i + 1, v, w, a :: as => by
      simp only [argPut, List.mem_cons, mem_argPut (i := i)]
      exact or_left_comm

theorem argPut_map {β : Type} (f : α → β) : ∀ {i : Nat} {v : α} {k : List α},
    (argPut i v k).map f = argPut i (f v) (k.map f)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, v, a :: as => by simp [argPut, argPut_map f (i := i)]

theorem argPut_ne_nil : ∀ {i : Nat} {v : α} {k : List α}, argPut i v k ≠ []
  | 0, _, _ => by simp [argPut]
  | _ + 1, _, [] => by simp [argPut]
  | _ + 1, _, _ :: _ => by simp [argPut]

theorem length_argPut : ∀ {i : Nat} {v : α} {k : List α}, (argPut i v k).length = k.length + 1
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, v, _ :: as => by simp [argPut, length_argPut (i := i) (v := v) (k := as)]

end Args

/-! ## Keys and values -/

section Split

variable {TSig : GTermSignature} {g : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}

theorem gSplit_some {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (h : gSplit g n i t = some (k, v)) : t = .func g (argPut i v k) ∧ k.length + 1 = n := by
  match t with
  | .fresh _ | .const _ => simp [gSplit] at h
  | .func g' args =>
      simp only [gSplit] at h
      split at h
      · next hg =>
          obtain ⟨rfl, rfl⟩ := hg
          obtain ⟨h₁, h₂⟩ := argPut_of_argSplit h
          exact ⟨by rw [h₁], h₂⟩
      · cases h

theorem gSplit_func {k : List (GTerm TSig)} {s : GTerm TSig} (hi : i < n) (hk : k.length + 1 = n) :
    gSplit g n i (.func g (argPut i s k)) = some (k, s) := by
  have hlen : (argPut i s k).length = n := by
    rw [← hk]
    exact (argPut_of_argSplit (argSplit_argPut (k := k) s (by omega))).2.symm
  simp only [gSplit, hlen, and_self, ite_true]
  exact argSplit_argPut s (by omega)

/-- What `linSplit` returns: the arguments of a `g`-application without its `i`-th and that one,
or, with `one` and `n = 2`, the atom itself and `one`. -/
theorem linSplit_cases {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (h : linSplit g n i one t = some (k, v)) :
    (t = .func g (argPut i v k) ∧ k.length + 1 = n) ∨
      (n = 2 ∧ k = [t] ∧ ∃ o, one = some o ∧ v = .func o []) := by
  unfold linSplit at h
  cases hs : gSplit g n i t with
  | some p =>
      rw [hs] at h
      cases h
      exact Or.inl (gSplit_some hs)
  | none =>
      rw [hs] at h
      simp only at h
      split at h
      · next hn =>
          obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          exact Or.inr ⟨hn, he.1.symm, o, ho, he.2.symm⟩
      · cases h

/-- Without `one`, an atom with a key is a `g`-application whose value is at the position. -/
theorem linSplit_none {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (h : linSplit g n i none t = some (k, v)) : t = .func g (argPut i v k) ∧ i ≤ k.length := by
  unfold linSplit at h
  cases hs : gSplit g n i t with
  | none => rw [hs] at h; simp at h
  | some p =>
      rw [hs] at h
      cases h
      refine ⟨(gSplit_some hs).1, ?_⟩
      match t, hs with
      | .func g' args, hs =>
          simp only [gSplit] at hs
          split at hs
          · exact le_of_argSplit hs
          · cases hs

theorem linSplit_func {k : List (GTerm TSig)} {s : GTerm TSig} (hi : i < n)
    (hk : k.length + 1 = n) : linSplit g n i one (.func g (argPut i s k)) = some (k, s) := by
  unfold linSplit
  rw [gSplit_func hi hk]

end Split

end Tamalean.Metatheory.Theories.SymbolNormalizer
