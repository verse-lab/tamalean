module

/-!
# Twins of core functions, written for the kernel

The functions of the core library the checker calls most, each written with the recursor of its
argument, with the original's arguments and universe parameters, and the theorem that it is the
original, as an equation of the two constants (`K.map_eq : @K.map = @List.map`).  The kernel
evaluates a loop by the recursor in a third of the steps of the same loop compiled from structural
recursion (`bench/tracks/prims/REPORT.md`).  `kernel_form … using …` (`KernelFormUsing.lean`)
takes the theorems and makes the kernel form of the checker call the twins.

Compiled code cannot run a recursor: the twins are for the kernel only.
-/

@[expose] public section

namespace Tamalean.Engine.K

universe u v

noncomputable def append {α : Type u} (xs ys : List α) : List α :=
  List.rec (motive := fun _ => List α) ys (fun a _ ih => a :: ih) xs
theorem append_eq : @append.{u} = @List.append.{u} := by
  funext α xs ys
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (a :: ·) ih

noncomputable def map {α : Type u} {β : Type v} (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => f a :: ih) l
theorem map_eq : @map.{u, v} = @List.map.{u, v} := by
  funext α β f l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a :: ·) ih

noncomputable def elem {α : Type u} [BEq α] (a : α) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun b _ ih => Bool.rec (motive := fun _ => Bool) ih true (a == b)) l
theorem elem_eq : @elem.{u} = @List.elem.{u} := by
  funext α inst a l
  induction l with
  | nil => rfl
  | cons b l ih =>
      show Bool.rec (motive := fun _ => Bool) (elem a l) true (a == b) = List.elem a (b :: l)
      rw [ih]; simp only [List.elem]; cases (a == b) <;> rfl

noncomputable def contains {α : Type u} [BEq α] (as : List α) (a : α) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun b _ ih => Bool.rec (motive := fun _ => Bool) ih true (a == b)) as
theorem contains_eq : @contains.{u} = @List.contains.{u} := by
  funext α inst l a
  induction l with
  | nil => rfl
  | cons b l ih =>
      show Bool.rec (motive := fun _ => Bool) (contains l a) true (a == b) = List.contains (b :: l) a
      rw [ih]; simp only [List.contains, List.elem]; cases (a == b) <;> rfl

noncomputable def any {α : Type u} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true (p a)) l
theorem any_eq : @any.{u} = @List.any.{u} := by
  funext α l p
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun r => Bool.rec (motive := fun _ => Bool) r true (p a)) ih

noncomputable def all {α : Type u} (l : List α) (p : α → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun a _ ih => Bool.rec (motive := fun _ => Bool) false ih (p a)) l
theorem all_eq : @all.{u} = @List.all.{u} := by
  funext α l p
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (fun r => Bool.rec (motive := fun _ => Bool) false r (p a)) ih

noncomputable def filter {α : Type u} (p : α → Bool) (l : List α) : List α :=
  List.rec (motive := fun _ => List α) []
    (fun a _ ih => Bool.rec (motive := fun _ => List α) ih (a :: ih) (p a)) l
theorem filter_eq : @filter.{u} = @List.filter.{u} := by
  funext α p l
  induction l with
  | nil => rfl
  | cons a l ih =>
      show Bool.rec (motive := fun _ => List α) (filter p l) (a :: filter p l) (p a)
        = List.filter p (a :: l)
      rw [ih]; simp only [List.filter]; cases (p a) <;> rfl

noncomputable def filterMap {α : Type u} {β : Type v} (f : α → Option β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) []
    (fun a _ ih => Option.rec (motive := fun _ => List β) ih (fun b => b :: ih) (f a)) l
theorem filterMap_eq : @filterMap.{u, v} = @List.filterMap.{u, v} := by
  funext α β f l
  induction l with
  | nil => rfl
  | cons a l ih =>
      show Option.rec (motive := fun _ => List β) (filterMap f l) (fun b => b :: filterMap f l) (f a)
        = List.filterMap f (a :: l)
      rw [ih]; simp only [List.filterMap]; cases (f a) <;> rfl

noncomputable def foldr {α : Type u} {β : Type v} (f : α → β → β) (init : β) (l : List α) : β :=
  List.rec (motive := fun _ => β) init (fun a _ ih => f a ih) l
theorem foldr_eq : @foldr.{u, v} = @List.foldr.{u, v} := by
  funext α β f init l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a) ih

noncomputable def flatten {α : Type u} (l : List (List α)) : List α :=
  List.rec (motive := fun _ => List α) [] (fun a _ ih => append a ih) l
theorem flatten_eq : @flatten.{u} = @List.flatten.{u} := by
  funext α l
  induction l with
  | nil => rfl
  | cons a l ih =>
      show append a (flatten l) = List.append a (List.flatten l)
      rw [ih, append_eq]

noncomputable def flatMap {α : Type u} {β : Type v} (f : α → List β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ ih => append (f a) ih) l
theorem flatMap_eq : @flatMap.{u, v} = @List.flatMap.{u, v} := by
  funext α β f l
  induction l with
  | nil => rfl
  | cons a l ih =>
      show append (f a) (flatMap f l) = List.append (f a) (List.flatMap f l)
      rw [ih, append_eq]

noncomputable def find? {α : Type u} (p : α → Bool) (l : List α) : Option α :=
  List.rec (motive := fun _ => Option α) none
    (fun a _ ih => Bool.rec (motive := fun _ => Option α) ih (some a) (p a)) l
theorem find?_eq : @find?.{u} = @List.find?.{u} := by
  funext α p l
  induction l with
  | nil => rfl
  | cons a l ih =>
      show Bool.rec (motive := fun _ => Option α) (find? p l) (some a) (p a) = List.find? p (a :: l)
      rw [ih]; simp only [List.find?]; cases (p a) <;> rfl

noncomputable def length {α : Type u} (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
theorem length_eq : @length.{u} = @List.length.{u} := by
  funext α l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

noncomputable def get? {α : Type u} (l : List α) (i : Nat) : Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun a _ ih k => Nat.rec (motive := fun _ => Option α) (some a) (fun k' _ => ih k') k) l i
theorem get?_eq : @get?.{u} = @List.get?Internal.{u} := by
  funext α l i
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

noncomputable def cond {α : Sort u} (c : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x c
theorem cond_eq : @cond.{u} = @_root_.cond.{u} := by
  funext α c x y
  cases c <;> rfl

noncomputable def ite {α : Sort u} (c : Prop) [h : Decidable c] (t e : α) : α :=
  Decidable.rec (motive := fun _ => α) (fun b _ => Bool.rec (motive := fun _ => α) e t b) h
theorem ite_eq : @ite.{u} = @_root_.ite.{u} := by
  funext α c h t e
  cases h with
  | isFalse hn => rfl
  | isTrue hp => rfl

noncomputable def optGetD {α : Type u} (o : Option α) (d : α) : α :=
  Option.rec (motive := fun _ => α) d (fun a => a) o
theorem optGetD_eq : @optGetD.{u} = @Option.getD.{u} := by
  funext α o d
  cases o <;> rfl

/-- The larger of two numbers, by `Nat.ble`. -/
@[instance_reducible] noncomputable def natMax : Max Nat :=
  ⟨fun a b => Bool.rec (motive := fun _ => Nat) a b (Nat.ble a b)⟩
theorem natMax_eq : @natMax = @Nat.instMax := by
  show natMax = (⟨fun a b => if a ≤ b then b else a⟩ : Max Nat)
  unfold natMax
  congr
  funext a b
  by_cases h : a ≤ b
  · rw [ite_eq_left h, Nat.ble_eq_true_of_le h]
  · rw [ite_eq_right h, Bool.eq_false_iff.mpr fun hb => h (Nat.le_of_ble_eq_true hb)]

end Tamalean.Engine.K
