import TamaleanCore.Prelude.Collections
import TamaleanCore.Tactics.RefutationVisualize
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linter.UnusedTactic

/-!
# `TamaleanCore`'s collections agree with Mathlib's

`TamaleanCore` states its trace semantics over its own `Multiset`, `Finset` and `Set`
(`TamaleanCore/Prelude/Collections.lean`), so that it needs no Mathlib.  This file, which imports both,
shows that nothing a theorem states changes by that:

* `Multiset α` is Mathlib's `Multiset α` (the identity `toMathlib` is a bijection), and `0`,
  `+`, `filter`, `map`, `∈`, `insert`, `{a}` and the coercion from lists agree by `rfl`; `count`,
  `-` and `≤` agree.
* `Finset α` is in bijection with Mathlib's (`toMathlibFinset`), and the bijection preserves
  `∈`, `∪`, `⊆`, `∅`, `insert`, `{a}` and `Multiset.toFinset`.
* `Set α` is Mathlib's `Set α`, and `∈`, `∪`, `⊆`, `∅`, `setOf` and `image` agree by `rfl`.

These are all the operations `GState`, `GTransition` and `QState` use.

The file also registers `TamaleanCore`'s display-only tactics with Mathlib's unused-tactic
linter, which `TamaleanCore` itself cannot do without importing Mathlib.
-/

namespace TamaleanTheories.MathlibBridge

variable {α β : Type}

/-! ## Multisets: the same type, with the same operations -/

/-- A `TamaleanCore` multiset is a Mathlib multiset. -/
def toMathlib (s : TamaleanCore.Multiset α) : _root_.Multiset α := s

example : TamaleanCore.Multiset α = _root_.Multiset α := rfl

theorem toMathlib_bijective : Function.Bijective (toMathlib (α := α)) := Function.bijective_id

theorem coe (l : List α) : toMathlib (l : TamaleanCore.Multiset α) = (l : _root_.Multiset α) :=
  rfl

theorem zero : toMathlib (0 : TamaleanCore.Multiset α) = 0 := rfl

theorem add (s t : TamaleanCore.Multiset α) : toMathlib (s + t) = toMathlib s + toMathlib t :=
  rfl

theorem filter (p : α → Prop) [DecidablePred p] (s : TamaleanCore.Multiset α) :
    toMathlib (s.filter p) = (toMathlib s).filter p := rfl

theorem map (f : α → β) (s : TamaleanCore.Multiset α) :
    toMathlib (s.map f) = (toMathlib s).map f := rfl

theorem mem (a : α) (s : TamaleanCore.Multiset α) : a ∈ s ↔ a ∈ toMathlib s := Iff.rfl

theorem insert (a : α) (s : TamaleanCore.Multiset α) :
    toMathlib (Insert.insert a s) = Insert.insert a (toMathlib s) := rfl

theorem singleton (a : α) : toMathlib ({a} : TamaleanCore.Multiset α) = {a} := rfl

theorem count [DecidableEq α] (a : α) (s : TamaleanCore.Multiset α) :
    s.count a = (toMathlib s).count a :=
  Quot.inductionOn s fun l => (_root_.Multiset.coe_count a l).symm

theorem le_iff (s t : TamaleanCore.Multiset α) : s ≤ t ↔ toMathlib s ≤ toMathlib t := by
  rw [_root_.Multiset.le_iff_exists_add]; rfl

theorem sub [DecidableEq α] (s t : TamaleanCore.Multiset α) :
    toMathlib (s - t) = toMathlib s - toMathlib t :=
  Quotient.inductionOn₂ s t fun l₁ l₂ => by
    show ((TamaleanCore.Multiset.listDiff l₁ l₂ : List α) : _root_.Multiset α) =
      (l₁ : _root_.Multiset α) - l₂
    rw [_root_.Multiset.coe_sub, List.diff_eq_foldl]; rfl

/-! ## Finite sets: a different representation, in bijection -/

section Finset

variable [DecidableEq α]

/-- The Mathlib finite set with the same members. -/
def toMathlibFinset (s : TamaleanCore.Finset α) : _root_.Finset α :=
  Quot.liftOn s List.toFinset fun _ _ h => _root_.Finset.ext fun a => by simpa using h a

theorem memF (a : α) (s : TamaleanCore.Finset α) : a ∈ s ↔ a ∈ toMathlibFinset s :=
  Quot.inductionOn s fun l => by simp [toMathlibFinset, Quot.liftOn]; rfl

theorem toMathlibFinset_injective : Function.Injective (toMathlibFinset (α := α)) :=
  fun s t h => TamaleanCore.Finset.ext fun a => by rw [memF, memF, h]

theorem toMathlibFinset_surjective : Function.Surjective (toMathlibFinset (α := α)) := fun s =>
  ⟨TamaleanCore.Finset.ofList s.toList, _root_.Finset.ext fun a => by rw [← memF]; simp⟩

theorem emptyF : toMathlibFinset (∅ : TamaleanCore.Finset α) = ∅ := rfl

theorem unionF (s t : TamaleanCore.Finset α) :
    toMathlibFinset (s ∪ t) = toMathlibFinset s ∪ toMathlibFinset t :=
  _root_.Finset.ext fun a => by rw [← memF, _root_.Finset.mem_union, ← memF, ← memF]; simp

theorem subsetF (s t : TamaleanCore.Finset α) :
    s ⊆ t ↔ toMathlibFinset s ⊆ toMathlibFinset t := by
  constructor
  · intro h a ha; rw [← memF] at ha ⊢; exact h ha
  · intro h a ha; rw [memF] at ha ⊢; exact h ha

theorem insertF (a : α) (s : TamaleanCore.Finset α) :
    toMathlibFinset (Insert.insert a s) = Insert.insert a (toMathlibFinset s) :=
  _root_.Finset.ext fun b => by rw [← memF, _root_.Finset.mem_insert, ← memF]; simp

theorem singletonF (a : α) : toMathlibFinset ({a} : TamaleanCore.Finset α) = {a} :=
  _root_.Finset.ext fun b => by rw [← memF]; simp

theorem toFinsetF (m : TamaleanCore.Multiset α) :
    toMathlibFinset (TamaleanCore.Multiset.toFinset m) =
      _root_.Multiset.toFinset (toMathlib m) :=
  _root_.Finset.ext fun a => by
    rw [← memF, TamaleanCore.Multiset.mem_toFinset, _root_.Multiset.mem_toFinset]; rfl

end Finset

/-! ## Sets: the same type, with the same operations -/

example : TamaleanCore.Set α = _root_.Set α := rfl

theorem memS (a : α) (s : TamaleanCore.Set α) : a ∈ s ↔ a ∈ (s : _root_.Set α) := Iff.rfl

theorem unionS (s t : TamaleanCore.Set α) :
    (s ∪ t : TamaleanCore.Set α) = ((s : _root_.Set α) ∪ (t : _root_.Set α) : _root_.Set α) :=
  rfl

theorem subsetS (s t : TamaleanCore.Set α) :
    s ⊆ t ↔ (s : _root_.Set α) ⊆ (t : _root_.Set α) := Iff.rfl

theorem emptyS : (∅ : TamaleanCore.Set α) = ((∅ : _root_.Set α) : TamaleanCore.Set α) := rfl

theorem setOfS (p : α → Prop) :
    (TamaleanCore.setOf p : TamaleanCore.Set α) = ({a | p a} : _root_.Set α) := rfl

theorem imageS (f : α → β) (s : TamaleanCore.Set α) :
    (TamaleanCore.Set.image f s : TamaleanCore.Set β) =
      (f '' (s : _root_.Set α) : _root_.Set β) :=
  rfl

theorem toSetF [DecidableEq α] (s : TamaleanCore.Finset α) :
    ((s : TamaleanCore.Set α) : _root_.Set α) =
      ((toMathlibFinset s : _root_.Finset α) : _root_.Set α) :=
  _root_.Set.ext fun a => memF a s

end TamaleanTheories.MathlibBridge

/-! ## Mathlib's unused-tactic linter

`steps?` and `visualize` only display the goal, so they never change it.  Registered here, the
linter does not report them in files that import Mathlib's linter and this module (the
`TamaleanTheories` library imports it). -/

#allow_unused_tactic! TamaleanCore.Refutation.Interactive.stepsStx
  TamaleanCore.Refutation.Interactive.visualizeStx
