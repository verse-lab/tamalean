import TamaleanEngine.Theory.TermOrder

/-!
# Sorted insertion for the term order

`sortedInsert` and its algebra: length, membership, commutation of two insertions
(`sortedInsert_comm`), preservation of sortedness (`sortedInsert_sorted`), and the
"insert at the end" characterization (`sortedInsert_eq_append`).  On top of it,
`insertAll` inserts a whole list, and `insertAll_canon` says the result depends on the
input only up to permutation — a *sorted* list is the canonical representative of a
multiset of terms, which is what an AC symbol's argument bag will be.

This was the DH normalizer's spec §2 (`DH.Insert`) and §4.3 (`DH.Fix`), where it served
the DH exponent list; nothing in it mentions a designated symbol.  The commutation
theorem `sortedInsert_comm_of` keeps its abstract order hypotheses; `sortedInsert_comm`
discharges them with `TermOrder`.  The DH instance (in the separate theory
library) re-exports every name, so `DH.sortedInsert`, `DH.Fix.Sorted`, … are these very constants.

Structural recursion only — the kernel has to evaluate these under `decide`.

The proofs about these definitions are in `SortedInsertSound.lean`.
-/

namespace TamaleanCore.Sorted

open TamaleanCore TamaleanCore.TermOrder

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

end TamaleanCore.Sorted
