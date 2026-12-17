module

/-!
# A sort, numerals and a string order that the kernel evaluates

The kernel evaluates the checker when it checks a plan, and a few of Lean's own functions are on
its way: a sort of slots and of names, the order of public names; and, in the tests that state
what a term or a rule prints, the decimal numeral of a name and the joining of arguments.  Lean's
core library is written for the module system, and does not export the bodies of
`List.mergeSort`, `String.compare`, `Nat.repr` and `String.intercalate` to modules, so a module
could not evaluate them.  These are the engine's own, defined where the kernel can unfold them, with the same
results:

* `sortBy le l`: a stable insertion sort.  On a total order its output is `l.mergeSort le`'s
  (a stable sort's output is unique), with the permutation and membership lemmas the proofs read
  (`perm_sortBy`, `mem_sortBy`); `sortLE` sorts by `≤`.
* `natNumeral n`: the decimal numeral of `n`, as `toString n` writes it.
* `joinSep sep l`: the strings of `l` with `sep` between them, as `String.intercalate`.
* `strCmp`: the lexicographic order of strings, `compare` on `String`, read off their lists of
  characters.
-/


@[expose] public section

namespace Tamalean.Engine

/-! ## Sorting -/

section Sorting

variable {α : Type _}

/-- Insert `a` before the first element `b` with `le a b`. -/
def insertBy (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: insertBy le a l

/-- **A stable insertion sort**: each element goes before the first later one it is `le` to, so
elements equal under `le` keep their order.  Irreducible after its lemmas, as `List.mergeSort`
is (it recurses well-founded): the kernel evaluates it, the elaborator does not unfold it while
it unifies. -/
def sortBy (le : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => insertBy le a (sortBy le l)

/-- `sortBy` by `≤`. -/
abbrev sortLE [LE α] [DecidableRel (α := α) (· ≤ ·)] (l : List α) : List α :=
  sortBy (fun a b => a ≤ b) l

theorem perm_insertBy (le : α → α → Bool) (a : α) : ∀ l : List α, (insertBy le a l).Perm (a :: l)
  | [] => by unfold insertBy; exact .refl _
  | b :: l => by
    unfold insertBy
    split
    · exact .refl _
    · exact ((perm_insertBy le a l).cons b).trans (.swap a b l)

theorem perm_sortBy (le : α → α → Bool) : ∀ l : List α, (sortBy le l).Perm l
  | [] => by unfold sortBy; exact .nil
  | a :: l => by
    unfold sortBy
    exact (perm_insertBy le a _).trans ((perm_sortBy le l).cons a)

@[simp] theorem mem_sortBy {le : α → α → Bool} {l : List α} {x : α} :
    x ∈ sortBy le l ↔ x ∈ l :=
  (perm_sortBy le l).mem_iff

attribute [irreducible] insertBy sortBy

theorem perm_sortLE [LE α] [DecidableRel (α := α) (· ≤ ·)] (l : List α) : (sortLE l).Perm l :=
  perm_sortBy _ l

@[simp] theorem mem_sortLE [LE α] [DecidableRel (α := α) (· ≤ ·)] {l : List α} {x : α} :
    x ∈ sortLE l ↔ x ∈ l :=
  mem_sortBy

end Sorting

/-! ## Numerals -/

/-- The decimal digits of `n`, most significant first, after `acc`; `fuel` is the number of
digits left, of which `n + 1` is enough. -/
def natDigits : (fuel n : Nat) → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let acc := Char.ofNat (48 + n % 10) :: acc
      if n < 10 then acc else natDigits fuel (n / 10) acc

/-- **The decimal numeral of `n`**, as `toString n` writes it. -/
def natNumeral (n : Nat) : String :=
  String.ofList (natDigits (n + 1) n [])

/-! ## Joining strings -/

/-- **The strings of `l` with `sep` between them**, as `String.intercalate sep l` gives. -/
def joinSep (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: l => s ++ sep ++ joinSep sep l

/-! ## The order of strings -/

/-- **The lexicographic order of strings**, `compare` on `String`: the order of their lists of
characters, which the kernel evaluates.  Lean's own order on `String` is the same order, read off
the strings' UTF-8 bytes through a body it does not export to modules (`strCmp_eq`). -/
def strCmp (s t : String) : Ordering :=
  compareOfLessAndEq s.toList t.toList

/-- `strCmp` is `compare` on `String`: two strings are in the order of their lists of characters. -/
theorem strCmp_eq (s t : String) : strCmp s t = compareOfLessAndEq s t := by
  simp only [strCmp, compareOfLessAndEq, String.toList_lt_toList_iff, String.toList_inj]

/-- `strCmp` is a total order, as `compare` on `String` is (the same construction). -/
instance : Std.TransCmp strCmp := by
  rw [show strCmp = fun s t => compareOfLessAndEq s t from funext fun s => funext (strCmp_eq s)]
  exact Std.TransOrd.compareOfLessAndEq_of_antisymm_of_trans_of_total_of_not_le
    Std.le_antisymm Std.le_trans (fun _ _ => Std.le_total) Std.not_le

instance : Std.LawfulEqCmp strCmp where
  eq_of_compare h :=
    compareOfLessAndEq_eq_eq Std.le_refl Std.not_le |>.mp (strCmp_eq _ _ ▸ h)

end Tamalean.Engine
