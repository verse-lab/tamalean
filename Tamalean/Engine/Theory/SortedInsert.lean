module

public import Tamalean.Engine.Theory.TermOrder

/-!
# Sorted insertion for the term order

`sortedInsert` and its algebra: length, membership and preservation of sortedness
(`sortedInsert_sorted`).  On top of it,
`insertAll` inserts a whole list, and `insertAll_canon` says the result depends on the
input only up to permutation — a *sorted* list is the canonical representative of a
multiset of terms, which is what an AC symbol's argument bag will be.

This was an earlier DH normalizer's spec, where it served the DH exponent list; nothing in it
mentions a designated symbol.

Structural recursion only — the kernel has to evaluate these under `decide`.

The proofs about these definitions are in `SortedInsertSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Sorted

open Tamalean.Engine Tamalean.Engine.TermOrder

variable {TSig : GTermSignature}

/-- Insert into a `le`-sorted list, keeping it sorted. -/
def sortedInsert (x : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: sortedInsert x ys

/-! ## Inserting a whole list: sorted lists as canonical multisets -/

/-- Insert every element of `xs` into `ys`.  Structural in `xs`. -/
def insertAll : List (GTerm TSig) → List (GTerm TSig) → List (GTerm TSig)
  | [], ys => ys
  | x :: xs, ys => insertAll xs (sortedInsert x ys)

end Tamalean.Engine.Sorted
