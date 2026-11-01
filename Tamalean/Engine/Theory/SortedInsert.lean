module

public import Tamalean.Engine.Theory.TermOrder

/-!
# Sorted insertion for the term order

`sortedInsert` and its algebra: length, membership, commutation of two insertions
(`sortedInsert_comm`), preservation of sortedness (`sortedInsert_sorted`), and the
"insert at the end" characterization (`sortedInsert_eq_append`).  On top of it,
`insertAll` inserts a whole list, and `insertAll_canon` says the result depends on the
input only up to permutation — a *sorted* list is the canonical representative of a
multiset of terms, which is what an AC symbol's argument bag will be.

This was an earlier DH normalizer's spec, where it served the DH exponent list; nothing in it mentions a designated symbol.  The commutation
theorem `sortedInsert_comm_of` keeps its abstract order hypotheses; `sortedInsert_comm`
discharges them with `TermOrder`.

Structural recursion only — the kernel has to evaluate these under `decide`.

The proofs about these definitions are in `SortedInsertSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Sorted

open Tamalean.Core Tamalean.Core.TermOrder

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

end Tamalean.Core.Sorted
