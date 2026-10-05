/-
SPDX-License-Identifier: Apache-2.0

This file, including our modifications and additions, is licensed under the Apache License,
Version 2.0; a copy of the licence is in `LICENSES/Apache-2.0.txt` at the root of this
repository. (The rest of the repository is licensed under the Mozilla Public License 2.0, see
`LICENSE`.)

Parts of this file are adapted from Mathlib (https://github.com/leanprover-community/mathlib4,
tag v4.34.1), which is released under the Apache License, Version 2.0; the file LICENSE the
headers below refer to is that licence, in Mathlib's repository. The definitions of `Multiset`
and of its operations follow
Mathlib's closely, and `Set`, `setOf` and `Set.image` follow Mathlib's definitions. The headers of
the Mathlib files they come from, verbatim:

`Mathlib/Data/Multiset/Defs.lean`, `ZeroCons.lean`, `AddSub.lean`, `MapFold.lean`, `Count.lean`:
  Copyright (c) 2015 Microsoft Corporation. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Mario Carneiro

`Mathlib/Data/Multiset/Filter.lean`:
  Copyright (c) 2015 Microsoft Corporation. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Mario Carneiro, Rudy Peterson

`Mathlib/Data/Set/Defs.lean`:
  Copyright (c) 2016 Microsoft Corporation. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Leonardo de Moura

This is a modified version of that code. The modifications: everything is in the namespace
`TamaleanCore` and built on Lean core's `List.Perm` library instead of Mathlib's and Batteries'
list libraries; only the part of the API the trace semantics uses is kept; `s ≤ t` is defined as
`∃ u, t = s + u` rather than as sub-permutation; subtraction removes elements with a fold of
`List.erase` rather than with `List.diff`; the proofs are rewritten against Lean core's lemmas.
`Finset` (lists up to having the same members) and everything about it is not Mathlib's.
-/

/-!
# Finite multisets, finite sets and predicate sets, on Lean core alone

The trace semantics stores linear facts in a multiset and persistent facts in a finite set.
Those types used to come from Mathlib; this file defines them on Lean core's `List.Perm`
library instead, so that `TamaleanCore` imports neither Mathlib nor Batteries and can be
compiled to native code on its own.

* `Multiset α` has Mathlib's definition body, `Quotient (List.isSetoid α)`, so it is the same
  type as Mathlib's `Multiset α`, and `+`, `filter`, `map`, `∈`, `0` and the coercion from lists
  agree with Mathlib's by `rfl`.
* `Finset α` is lists up to having the same members.  That is all the persistent-fact store
  observes (`∈`, `∪`, `⊆`, `∅`); it is in bijection with Mathlib's `Finset α`.
* `Set α` is `α → Prop`, as in Mathlib; it is used only by the modulo-`E` specification.

`TamaleanTheories.MathlibBridge` proves the agreement with Mathlib's types and operations.
-/

namespace TamaleanCore

universe u v w

/-! ## Multisets -/

/-- Lists up to permutation: the same definition body as Mathlib's `Multiset`. -/
def Multiset (α : Type u) : Type u := Quotient (List.isSetoid α)

namespace Multiset

variable {α : Type u} {β : Type v} {γ : Type w}

/-- The multiset of a list's elements. -/
@[coe] def ofList : List α → Multiset α := Quot.mk _

instance : Coe (List α) (Multiset α) := ⟨ofList⟩

@[simp] theorem quot_mk_to_coe' (l : List α) : @Eq (Multiset α) (Quot.mk _ l) l := rfl

@[simp] theorem quot_mk_to_coe'' (l : List α) : @Eq (Multiset α) (Quot.mk List.Perm l) l := rfl

@[elab_as_elim] protected theorem ind {p : Multiset α → Prop}
    (h : ∀ l : List α, p (l : Multiset α)) (s : Multiset α) : p s :=
  Quot.ind h s

theorem coe_eq_coe {l₁ l₂ : List α} : (l₁ : Multiset α) = l₂ ↔ l₁.Perm l₂ :=
  ⟨Quotient.exact, Quot.sound⟩

instance decidableEq [DecidableEq α] : DecidableEq (Multiset α)
  | s₁, s₂ => Quotient.recOnSubsingleton₂ s₁ s₂ fun _ _ => decidable_of_iff' _ coe_eq_coe

/-! ### Membership -/

/-- Membership: `a` occurs in some (every) list representing `s`. -/
def Mem (s : Multiset α) (a : α) : Prop :=
  Quot.liftOn s (fun l => a ∈ l) fun _ _ e => propext e.mem_iff

instance : Membership α (Multiset α) := ⟨Mem⟩

@[simp] theorem mem_coe {a : α} {l : List α} : a ∈ (l : Multiset α) ↔ a ∈ l := Iff.rfl

instance decidableMem [DecidableEq α] (a : α) (s : Multiset α) : Decidable (a ∈ s) :=
  Quot.recOnSubsingleton s fun l => inferInstanceAs (Decidable (a ∈ l))

instance decidableForallMultiset {p : α → Prop} [DecidablePred p] (s : Multiset α) :
    Decidable (∀ a ∈ s, p a) :=
  Quot.recOnSubsingleton s fun l => inferInstanceAs (Decidable (∀ a ∈ l, p a))

instance decidableExistsMultiset {p : α → Prop} [DecidablePred p] (s : Multiset α) :
    Decidable (∃ a ∈ s, p a) :=
  Quot.recOnSubsingleton s fun l => inferInstanceAs (Decidable (∃ a ∈ l, p a))

/-! ### Zero, cons, literals -/

instance : Zero (Multiset α) := ⟨(([] : List α) : Multiset α)⟩

instance : EmptyCollection (Multiset α) := ⟨0⟩

@[simp] theorem coe_nil : (([] : List α) : Multiset α) = 0 := rfl

@[simp] theorem empty_eq_zero : (∅ : Multiset α) = 0 := rfl

@[simp] theorem notMem_zero (a : α) : a ∉ (0 : Multiset α) := List.not_mem_nil

/-- Add one copy of an element. -/
def cons (a : α) (s : Multiset α) : Multiset α :=
  Quot.liftOn s (fun l => ((a :: l : List α) : Multiset α)) fun _ _ p => Quot.sound (p.cons a)

instance : Insert α (Multiset α) := ⟨cons⟩

instance : Singleton α (Multiset α) := ⟨fun a => cons a 0⟩

@[simp] theorem cons_coe (a : α) (l : List α) :
    cons a (l : Multiset α) = ((a :: l : List α) : Multiset α) := rfl

@[simp] theorem insert_eq_cons (a : α) (s : Multiset α) : insert a s = cons a s := rfl

@[simp] theorem singleton_eq (a : α) : ({a} : Multiset α) = (([a] : List α) : Multiset α) :=
  rfl

@[simp] theorem mem_cons {a b : α} {s : Multiset α} : a ∈ cons b s ↔ a = b ∨ a ∈ s :=
  Quot.inductionOn s fun _ => List.mem_cons

@[simp] theorem mem_singleton {a b : α} : a ∈ ({b} : Multiset α) ↔ a = b := by
  simp [singleton_eq]

/-! ### Addition -/

/-- Multiset sum: concatenate representatives. -/
protected def add (s₁ s₂ : Multiset α) : Multiset α :=
  (Quotient.liftOn₂ s₁ s₂ fun l₁ l₂ => ((l₁ ++ l₂ : List α) : Multiset α)) fun _ _ _ _ p₁ p₂ =>
    Quot.sound <| p₁.append p₂

instance : Add (Multiset α) := ⟨Multiset.add⟩

@[simp] theorem coe_add (l₁ l₂ : List α) :
    (l₁ + l₂ : Multiset α) = ((l₁ ++ l₂ : List α) : Multiset α) := rfl

@[simp] theorem zero_add (s : Multiset α) : 0 + s = s := Quot.inductionOn s fun _ => rfl

@[simp] theorem add_zero (s : Multiset α) : s + 0 = s :=
  Quot.inductionOn s fun l => congrArg ofList (List.append_nil l)

theorem add_comm (s t : Multiset α) : s + t = t + s :=
  Quotient.inductionOn₂ s t fun _ _ => Quot.sound List.perm_append_comm

theorem add_assoc (s t u : Multiset α) : s + t + u = s + (t + u) :=
  Quotient.inductionOn₃ s t u fun a b c => congrArg ofList (List.append_assoc a b c)

@[simp] theorem mem_add {a : α} {s t : Multiset α} : a ∈ s + t ↔ a ∈ s ∨ a ∈ t :=
  Quotient.inductionOn₂ s t fun _ _ => List.mem_append

theorem add_left_inj {s t u : Multiset α} : s + u = t + u ↔ s = t := by
  induction s using Multiset.ind with | _ l₁ =>
  induction t using Multiset.ind with | _ l₂ =>
  induction u using Multiset.ind with | _ l =>
  simp only [coe_add, coe_eq_coe]
  exact List.perm_append_right_iff l

/-! ### Filter -/

/-- The elements satisfying `p`, with their multiplicities. -/
def filter (p : α → Prop) [DecidablePred p] (s : Multiset α) : Multiset α :=
  Quot.liftOn s (fun l => (List.filter p l : Multiset α)) fun _ _ h => Quot.sound <| h.filter _

@[simp] theorem filter_coe (p : α → Prop) [DecidablePred p] (l : List α) :
    filter p (l : Multiset α) = ((l.filter p : List α) : Multiset α) := rfl

@[simp] theorem mem_filter {p : α → Prop} [DecidablePred p] {a : α} {s : Multiset α} :
    a ∈ filter p s ↔ a ∈ s ∧ p a :=
  Quot.inductionOn s fun l => show a ∈ l.filter (fun x => decide (p x)) ↔ a ∈ l ∧ p a by
    rw [List.mem_filter, decide_eq_true_iff]

theorem mem_of_mem_filter {p : α → Prop} [DecidablePred p] {a : α} {s : Multiset α}
    (h : a ∈ filter p s) : a ∈ s := (mem_filter.mp h).1

@[simp] theorem filter_zero (p : α → Prop) [DecidablePred p] :
    filter p (0 : Multiset α) = 0 := rfl

@[simp] theorem filter_add (p : α → Prop) [DecidablePred p] (s t : Multiset α) :
    filter p (s + t) = filter p s + filter p t :=
  Quotient.inductionOn₂ s t fun _ _ => congrArg ofList (List.filter_append ..)

theorem filter_singleton {a : α} (p : α → Prop) [DecidablePred p] :
    filter p {a} = if p a then {a} else ∅ := by
  by_cases h : p a <;> simp [singleton_eq, h]

theorem filter_eq_nil {p : α → Prop} [DecidablePred p] {s : Multiset α} :
    filter p s = 0 ↔ ∀ a ∈ s, ¬p a := by
  induction s using Multiset.ind with | _ l =>
  show ((l.filter p : List α) : Multiset α) = (([] : List α) : Multiset α) ↔ _
  rw [coe_eq_coe, List.perm_nil, List.filter_eq_nil_iff]
  simp

/-! ### Map -/

/-- The image of a multiset under a function, with multiplicities. -/
def map (f : α → β) (s : Multiset α) : Multiset β :=
  Quot.liftOn s (fun l => (l.map f : Multiset β)) fun _ _ p => Quot.sound (p.map f)

@[simp] theorem map_coe (f : α → β) (l : List α) :
    map f (l : Multiset α) = ((l.map f : List β) : Multiset β) := rfl

@[simp] theorem map_zero (f : α → β) : map f (0 : Multiset α) = 0 := rfl

@[simp] theorem map_add (f : α → β) (s t : Multiset α) : map f (s + t) = map f s + map f t :=
  Quotient.inductionOn₂ s t fun _ _ => congrArg ofList (List.map_append ..)

@[simp] theorem mem_map {f : α → β} {b : β} {s : Multiset α} :
    b ∈ map f s ↔ ∃ a, a ∈ s ∧ f a = b :=
  Quot.inductionOn s fun _ => List.mem_map

theorem mem_map_of_mem (f : α → β) {a : α} {s : Multiset α} (h : a ∈ s) : f a ∈ map f s :=
  mem_map.mpr ⟨_, h, rfl⟩

theorem map_map (g : β → γ) (f : α → β) (s : Multiset α) : map g (map f s) = map (g ∘ f) s :=
  Quot.inductionOn s fun _ => congrArg ofList (List.map_map ..)

theorem map_congr {f g : α → β} {s t : Multiset α} (h : s = t) (h' : ∀ a ∈ t, f a = g a) :
    map f s = map g t := by
  subst h
  induction s using Multiset.ind with | _ l =>
  exact congrArg ofList (List.map_congr_left h')

theorem map_id' (s : Multiset α) : map (fun x => x) s = s :=
  Quot.inductionOn s fun _ => congrArg ofList (List.map_id' _)

theorem filter_map (p : β → Prop) [DecidablePred p] (f : α → β) (s : Multiset α) :
    filter p (map f s) = map f (filter (p ∘ f) s) :=
  Quot.inductionOn s fun _ => congrArg ofList (by simp [List.filter_map, Function.comp_def])

/-! ### Order

`s ≤ t` when `t = s + u` for some `u`.  Mathlib defines it as sub-permutation; the two agree
(`TamaleanTheories.MathlibBridge.le_iff`). -/

/-- `s` is contained in `t`, multiplicities included. -/
protected def Le (s t : Multiset α) : Prop := ∃ u, t = s + u

instance : LE (Multiset α) := ⟨Multiset.Le⟩

theorem le_iff_exists_add {s t : Multiset α} : s ≤ t ↔ ∃ u, t = s + u := Iff.rfl

theorem le_add_left (s t : Multiset α) : s ≤ t + s := ⟨t, add_comm t s⟩

theorem le_add_right (s t : Multiset α) : s ≤ s + t := ⟨t, rfl⟩

@[simp] theorem zero_le (s : Multiset α) : (0 : Multiset α) ≤ s := ⟨s, (zero_add s).symm⟩

theorem map_le_map {f : α → β} {s t : Multiset α} (h : s ≤ t) : map f s ≤ map f t := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨map f u, map_add f s u⟩

theorem Le.subset {s t : Multiset α} (h : s ≤ t) {a : α} (ha : a ∈ s) : a ∈ t := by
  obtain ⟨u, rfl⟩ := h
  exact mem_add.mpr (Or.inl ha)

theorem mem_of_le {s t : Multiset α} (h : s ≤ t) {a : α} (ha : a ∈ s) : a ∈ t := h.subset ha

theorem filter_le (p : α → Prop) [DecidablePred p] (s : Multiset α) : filter p s ≤ s := by
  induction s using Multiset.ind with | _ l =>
  refine ⟨((l.filter (fun a => !decide (p a)) : List α) : Multiset α), ?_⟩
  show (l : Multiset α) =
    ((l.filter (fun a => decide (p a)) ++ l.filter (fun a => !decide (p a)) : List α) :
      Multiset α)
  exact Quot.sound (List.filter_append_perm _ l).symm

/-! ### Subtraction -/

/-- Remove one occurrence of each element of `l₂` from `l₁` (Batteries' `List.diff`, as a fold:
`List.diff_eq_foldl`). -/
def listDiff [DecidableEq α] (l₁ l₂ : List α) : List α := l₂.foldl List.erase l₁

theorem listDiff_perm_left [DecidableEq α] {l₁ l₁' : List α} (l₂ : List α) (h : l₁.Perm l₁') :
    (listDiff l₁ l₂).Perm (listDiff l₁' l₂) := by
  induction l₂ generalizing l₁ l₁' with
  | nil => exact h
  | cons a l₂ ih => exact ih (h.erase a)

theorem listDiff_perm_right [DecidableEq α] (l₁ : List α) {l₂ l₂' : List α}
    (h : l₂.Perm l₂') : listDiff l₁ l₂ = listDiff l₁ l₂' := by
  induction h generalizing l₁ with
  | nil => rfl
  | cons a _ ih => exact ih (l₁.erase a)
  | swap a b l => simp only [listDiff, List.foldl_cons, List.erase_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ l₁).trans (ih₂ l₁)

theorem listDiff_append_left [DecidableEq α] (l₁ l₂ : List α) : listDiff (l₁ ++ l₂) l₁ = l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simpa [listDiff] using ih

/-- Multiset difference: remove one occurrence of each element of `t` from `s`. -/
protected def sub [DecidableEq α] (s t : Multiset α) : Multiset α :=
  (Quotient.liftOn₂ s t fun l₁ l₂ => ((listDiff l₁ l₂ : List α) : Multiset α))
    fun _ b₁ a₂ _ p₁ p₂ => Quot.sound <| show List.Perm _ _ by
      rw [← listDiff_perm_right a₂ p₂]; exact listDiff_perm_left b₁ p₁

instance [DecidableEq α] : Sub (Multiset α) := ⟨Multiset.sub⟩

@[simp] theorem coe_sub [DecidableEq α] (l₁ l₂ : List α) :
    (l₁ - l₂ : Multiset α) = ((listDiff l₁ l₂ : List α) : Multiset α) := rfl

theorem add_sub_cancel_left [DecidableEq α] (s u : Multiset α) : s + u - s = u := by
  induction s using Multiset.ind with | _ l₁ =>
  induction u using Multiset.ind with | _ l₂ =>
  exact congrArg ofList (listDiff_append_left l₁ l₂)

theorem sub_add_cancel [DecidableEq α] {s t : Multiset α} (h : t ≤ s) : s - t + t = s := by
  obtain ⟨u, rfl⟩ := h
  rw [add_sub_cancel_left, add_comm]

instance decidableLE [DecidableEq α] (s t : Multiset α) : Decidable (s ≤ t) :=
  decidable_of_iff (t - s + s = t)
    ⟨fun h => ⟨t - s, by rw [add_comm]; exact h.symm⟩, fun h => sub_add_cancel h⟩

/-! ### Count -/

/-- The multiplicity of `a` in `s`. -/
def count [DecidableEq α] (a : α) (s : Multiset α) : Nat :=
  Quot.liftOn s (List.count a) fun _ _ h => h.count_eq a

@[simp] theorem coe_count [DecidableEq α] (a : α) (l : List α) :
    count a (l : Multiset α) = l.count a := rfl

@[simp] theorem count_zero [DecidableEq α] (a : α) : count a (0 : Multiset α) = 0 := rfl

@[simp] theorem count_add [DecidableEq α] (a : α) (s t : Multiset α) :
    count a (s + t) = count a s + count a t :=
  Quotient.inductionOn₂ s t fun _ _ => List.count_append

theorem count_pos [DecidableEq α] {a : α} {s : Multiset α} : 0 < count a s ↔ a ∈ s :=
  Quot.inductionOn s fun _ => List.count_pos_iff

theorem count_eq_zero [DecidableEq α] {a : α} {s : Multiset α} : count a s = 0 ↔ a ∉ s :=
  Quot.inductionOn s fun _ => List.count_eq_zero

theorem count_le_of_le [DecidableEq α] (a : α) {s t : Multiset α} (h : s ≤ t) :
    count a s ≤ count a t := by
  obtain ⟨u, rfl⟩ := h
  rw [count_add]; exact Nat.le_add_right _ _

@[simp] theorem count_singleton_self [DecidableEq α] (a : α) :
    count a ({a} : Multiset α) = 1 := by
  simp [singleton_eq]

theorem count_filter [DecidableEq α] {p : α → Prop} [DecidablePred p] {a : α}
    {s : Multiset α} (h : p a) : count a (filter p s) = count a s :=
  Quot.inductionOn s fun _ => List.count_filter (by simpa using h)

end Multiset

/-! ## Finite sets: lists up to having the same members -/

/-- Lists with the same members are related. -/
def ListExt (α : Type u) : Setoid (List α) where
  r l₁ l₂ := ∀ a, a ∈ l₁ ↔ a ∈ l₂
  iseqv := ⟨fun _ _ => Iff.rfl, fun h a => (h a).symm, fun h₁ h₂ a => (h₁ a).trans (h₂ a)⟩

/-- Finite sets: lists up to having the same members. -/
def Finset (α : Type u) : Type u := Quotient (ListExt α)

namespace Finset

variable {α : Type u} {β : Type v}

/-- The finite set of a list's elements. -/
def ofList (l : List α) : Finset α := Quotient.mk (ListExt α) l

/-- Membership: `a` occurs in some (every) list representing `s`. -/
def Mem (s : Finset α) (a : α) : Prop :=
  Quot.liftOn s (fun l => a ∈ l) fun _ _ e => propext (e a)

instance : Membership α (Finset α) := ⟨Mem⟩

@[simp] theorem mem_ofList {a : α} {l : List α} : a ∈ ofList l ↔ a ∈ l := Iff.rfl

@[elab_as_elim] protected theorem ind {p : Finset α → Prop} (h : ∀ l : List α, p (ofList l))
    (s : Finset α) : p s :=
  Quot.ind h s

theorem ext {s t : Finset α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t := by
  induction s using Finset.ind with | _ l₁ =>
  induction t using Finset.ind with | _ l₂ =>
  exact Quot.sound h

instance decidableMem [DecidableEq α] (a : α) (s : Finset α) : Decidable (a ∈ s) :=
  Quot.recOnSubsingleton s fun l => inferInstanceAs (Decidable (a ∈ l))

instance decidableEq [DecidableEq α] : DecidableEq (Finset α)
  | s₁, s₂ => Quotient.recOnSubsingleton₂ s₁ s₂ fun l₁ l₂ =>
      decidable_of_iff ((∀ a ∈ l₁, a ∈ l₂) ∧ (∀ a ∈ l₂, a ∈ l₁)) (by
        constructor
        · intro ⟨h₁, h₂⟩; exact Quot.sound fun a => ⟨h₁ a, h₂ a⟩
        · intro h
          have := Quotient.exact h
          exact ⟨fun a ha => (this a).mp ha, fun a ha => (this a).mpr ha⟩)

instance : EmptyCollection (Finset α) := ⟨ofList []⟩

@[simp] theorem notMem_empty (a : α) : a ∉ (∅ : Finset α) := List.not_mem_nil

instance : Insert α (Finset α) :=
  ⟨fun a s => Quot.liftOn s (fun l => ofList (a :: l)) fun _ _ e => Quot.sound fun b => by
    simp only [List.mem_cons]; exact or_congr Iff.rfl (e b)⟩

instance : Singleton α (Finset α) := ⟨fun a => ofList [a]⟩

@[simp] theorem mem_insert {a b : α} {s : Finset α} :
    a ∈ (insert b s : Finset α) ↔ a = b ∨ a ∈ s :=
  Quot.inductionOn s fun _ => List.mem_cons

@[simp] theorem mem_singleton {a b : α} : a ∈ ({b} : Finset α) ↔ a = b := List.mem_singleton

instance : Union (Finset α) :=
  ⟨fun s t => Quotient.liftOn₂ s t (fun l₁ l₂ => ofList (l₁ ++ l₂)) fun _ _ _ _ e₁ e₂ =>
    Quot.sound fun a => by simp only [List.mem_append]; exact or_congr (e₁ a) (e₂ a)⟩

@[simp] theorem mem_union {a : α} {s t : Finset α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t :=
  Quotient.inductionOn₂ s t fun _ _ => List.mem_append

theorem mem_union_left {a : α} {s : Finset α} (t : Finset α) (h : a ∈ s) : a ∈ s ∪ t :=
  mem_union.mpr (Or.inl h)

theorem mem_union_right {a : α} {t : Finset α} (s : Finset α) (h : a ∈ t) : a ∈ s ∪ t :=
  mem_union.mpr (Or.inr h)

instance : HasSubset (Finset α) := ⟨fun s t => ∀ ⦃a⦄, a ∈ s → a ∈ t⟩

theorem subset_iff {s t : Finset α} : s ⊆ t ↔ ∀ ⦃a⦄, a ∈ s → a ∈ t := Iff.rfl

instance decidableSubset [DecidableEq α] (s t : Finset α) : Decidable (s ⊆ t) :=
  Quotient.recOnSubsingleton₂ s t fun l₁ l₂ =>
    decidable_of_iff (∀ a ∈ l₁, a ∈ l₂) Iff.rfl

@[simp] theorem empty_subset (s : Finset α) : (∅ : Finset α) ⊆ s :=
  fun _ h => absurd h (notMem_empty _)

@[simp] theorem singleton_subset_iff {a : α} {s : Finset α} : ({a} : Finset α) ⊆ s ↔ a ∈ s :=
  ⟨fun h => h (mem_singleton.mpr rfl), fun h _ hb => (mem_singleton.mp hb) ▸ h⟩

end Finset

namespace Multiset

variable {α : Type u}

/-- The members of a multiset, as a finite set. -/
def toFinset (s : Multiset α) : Finset α :=
  Quot.liftOn s Finset.ofList fun _ _ p => Quot.sound fun _ => p.mem_iff

@[simp] theorem mem_toFinset {a : α} {s : Multiset α} : a ∈ s.toFinset ↔ a ∈ s :=
  Quot.inductionOn s fun _ => Iff.rfl

@[simp] theorem toFinset_zero : (0 : Multiset α).toFinset = ∅ := rfl

@[simp] theorem toFinset_singleton (a : α) : ({a} : Multiset α).toFinset = {a} := rfl

end Multiset

/-! ## Predicate sets (specification only) -/

/-- Sets as predicates, as in Mathlib. -/
def Set (α : Type u) : Type u := α → Prop

/-- The set of elements satisfying `p` (Mathlib writes it `{x | p x}`). -/
def setOf {α : Type u} (p : α → Prop) : Set α := p

namespace Set

variable {α : Type u} {β : Type v}

instance : Membership α (Set α) := ⟨fun s a => s a⟩

theorem mem_def {a : α} {s : Set α} : a ∈ s ↔ s a := Iff.rfl

@[ext] theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  funext fun a => propext (h a)

instance : HasSubset (Set α) := ⟨fun s t => ∀ ⦃a⦄, a ∈ s → a ∈ t⟩

instance : Union (Set α) := ⟨fun s t a => a ∈ s ∨ a ∈ t⟩

instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

@[simp] theorem mem_union {a : α} {s t : Set α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl

@[simp] theorem mem_setOf_eq {a : α} {p : α → Prop} : (a ∈ setOf p) = p a := rfl

@[simp] theorem notMem_empty (a : α) : a ∉ (∅ : Set α) := id

/-- The image of a set under a function (Mathlib writes it `f '' s`). -/
def image (f : α → β) (s : Set α) : Set β := fun b => ∃ a, a ∈ s ∧ f a = b

@[simp] theorem mem_image {f : α → β} {s : Set α} {b : β} :
    b ∈ image f s ↔ ∃ a, a ∈ s ∧ f a = b :=
  Iff.rfl

theorem image_union (f : α → β) (s t : Set α) : image f (s ∪ t) = image f s ∪ image f t :=
  ext fun _ =>
    ⟨fun ⟨a, ha, h⟩ => ha.elim (fun h' => Or.inl ⟨a, h', h⟩) (fun h' => Or.inr ⟨a, h', h⟩),
      fun h => h.elim (fun ⟨a, ha, h⟩ => ⟨a, Or.inl ha, h⟩) (fun ⟨a, ha, h⟩ => ⟨a, Or.inr ha, h⟩)⟩

@[simp] theorem image_empty (f : α → β) : image f (∅ : Set α) = ∅ :=
  ext fun _ => ⟨fun ⟨_, h, _⟩ => h.elim, False.elim⟩

theorem image_mono {f : α → β} {s t : Set α} (h : s ⊆ t) : image f s ⊆ image f t :=
  fun _ ⟨a, ha, hb⟩ => ⟨a, h ha, hb⟩

end Set

namespace Finset

variable {α : Type u}

/-- A finite set, as a predicate set. -/
def toSet (s : Finset α) : Set α := fun a => a ∈ s

instance : CoeTC (Finset α) (Set α) := ⟨toSet⟩

@[simp] theorem mem_coe {a : α} {s : Finset α} : a ∈ (s : Set α) ↔ a ∈ s := Iff.rfl

theorem coe_union (s t : Finset α) :
    ((s ∪ t : Finset α) : Set α) = (s : Set α) ∪ (t : Set α) :=
  Set.ext fun _ => mem_union

@[simp] theorem coe_empty : ((∅ : Finset α) : Set α) = ∅ :=
  Set.ext fun a => ⟨fun h => absurd h (notMem_empty a), False.elim⟩

theorem coe_subset {s t : Finset α} : (s : Set α) ⊆ (t : Set α) ↔ s ⊆ t := Iff.rfl

end Finset

end TamaleanCore
