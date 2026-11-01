module

public import Tamalean.Engine.Syntax.Evaluated
meta import Tamalean.Engine.Syntax.Evaluated

/-!
# The engine's own sort, string order, numerals and join agree with Lean's

The kernel evaluates the checker's sort of slots and names, the order of public names, and, where
a test states what a term prints, numerals and joined strings, in the engine's own definitions
(`Engine/Syntax/Evaluated.lean`), since a module cannot see the bodies of `List.mergeSort`,
`String.compare`, `Nat.repr` and `String.intercalate`.  These tests pin that they give what
Lean's give, so that no plan and no printed term changes; and that the kernel evaluates them.
-/

@[expose] public section

namespace Tamalean.Test.Checker.Evaluated

open Tamalean.Core

/-! ## The sort: `List.mergeSort`'s output, on the orders the engine sorts by -/

/-- Lists with repetitions, in every order of a few elements, and longer ones. -/
def lists : List (List Nat) :=
  [[], [0], [1, 0], [2, 2, 1], [3, 1, 2, 1, 0, 3], [5, 4, 3, 2, 1, 0], [0, 1, 2, 3, 4, 5],
    (List.range 30).map (fun k => (k * 17) % 11), (List.range 40).reverse] ++
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

#guard lists.all fun l => sortLE l == l.mergeSort
#guard lists.all fun l => sortBy (fun a b => b ≤ a) l == l.mergeSort (fun a b => b ≤ a)

/-- Stability: pairs sorted by their first component keep the order of equal ones. -/
def pairs : List (Nat × Nat) := [(2, 0), (1, 1), (2, 2), (0, 3), (1, 4), (2, 5)]

#guard sortBy (fun a b => a.1 ≤ b.1) pairs == pairs.mergeSort (fun a b => a.1 ≤ b.1)

/-- The kernel evaluates the sort. -/
example : sortLE [3, 1, 2, 1, 0] = [0, 1, 1, 2, 3] := by decide +kernel

/-! ## The order of strings: `compare` on `String` -/

/-- Names with common prefixes, case, digits, primes and a character beyond ASCII. -/
def names : List String :=
  ["", "a", "A", "ab", "aB", "b", "A'", "B'", "AA'", "k1", "k10", "k2", "~n", "'g'", "é", "e"]

#guard names.all fun s => names.all fun t => strCmp s t == compare s t

/-- The kernel evaluates the order. -/
example : strCmp "AB'" "B'" = .lt := by decide

/-! ## Numerals and joined strings: `toString` and `String.intercalate` -/

#guard ((List.range 1200) ++ [9999, 10000, 123456789]).all fun n => natNumeral n == toString n

#guard [[], ["a"], ["a", "b"], ["", ""], ["x", "", "yz"]].all fun l =>
  joinSep ", " l == String.intercalate ", " l

/-- The kernel evaluates both. -/
example : joinSep ", " [natNumeral 0, natNumeral 42] = "0, 42" := by decide

end Tamalean.Test.Checker.Evaluated
