module

public import Tamalean.Engine.Theory.SortedInsert

/-!
# Bags as sorted lists: parity cancellation

`cancelPairs` deletes equal adjacent pairs, and `parity` sorts then cancels: the canonical list of
the elements of odd multiplicity.  The proofs about these definitions are in `BagCountSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Sorted

open Tamalean.Engine Tamalean.Engine.TermOrder

variable {TSig : GTermSignature}

/-- Delete equal adjacent pairs, left to right.  On a sorted list this keeps exactly
the elements of odd multiplicity, once each. -/
def cancelPairs : List (GTerm TSig) → List (GTerm TSig)
  | x :: y :: rest => if x = y then cancelPairs rest else x :: cancelPairs (y :: rest)
  | l => l

/-! ## The parity normal form of an arbitrary list -/

/-- Sort, then cancel pairs: the canonical list of the elements of odd multiplicity. -/
def parity (l : List (GTerm TSig)) : List (GTerm TSig) := cancelPairs (insertAll l [])

end Tamalean.Engine.Sorted
