import TamaleanEngine.Syntax.Term

/-!
# A total order on ground terms

The structural term order `cmp`/`le`, proved to be a genuine decidable linear order
(`cmp_eq_iff`, `cmp_swap`, `cmp_lt_trans`; `le_refl`/`le_total`/`le_antisymm`/`le_trans`).

This is the order every *canonical* argument list is sorted by — the exponent list of
a DH tower today, the element bag of an AC symbol next.  It was born inside the DH
normalizer (now in the separate theory library) but has no
DH content at all: nothing here mentions a designated symbol.  It lives here so the
generic engine (`SortedInsert`, `Spine`, `SpineSpec`) can import it without importing
DH; the DH instance (in the separate theory library) re-exports
every name, so `DH.cmp`, `DH.le`, `DH.le_antisymm`, … are these very constants.

Any total order works; we use a structural one, comparing function heads by their
position in the signature's own enumeration, so no `Ord` instance on `FunSym` is
required.  Not by `funName`: nothing requires display names to be injective, and two
symbols sharing one would compare `.eq` while being distinct — which is not a total
order, and would give E-equal towers *different* normal forms depending on insertion
order.  `funSymbols_complete` is what makes `funIdx` injective (`funIdx_inj`), and
`funIdx_inj` is what makes `cmp_eq_iff`'s forward direction go through in the
`func`/`func` case, hence `le_antisymm` — the part a `funName` comparison could not
supply.

The proofs about these definitions are in `TermOrderSound.lean`.
-/

namespace TamaleanCore.TermOrder

open TamaleanCore

variable {TSig : GTermSignature}

/-! ## A total order on ground terms (to canonicalize exponent order)

Any total order works; we use a structural one, comparing function heads by their
position in the signature's own enumeration, so no `Ord` instance on `FunSym` is
required.

Not by `funName`: nothing requires display names to be injective, and two symbols
sharing one would compare `.eq` while being distinct — which is not a total order, and
would give E-equal towers *different* normal forms depending on insertion order.
`funSymbols_complete` is what makes `funIdx` injective. -/

/-- A symbol's position in `TSig.funSymbols`.  Injective, because the enumeration is
complete (`funIdx_inj`, proved in the DH theory library). -/
def funIdx (TSig : GTermSignature) (f : TSig.FunSym) : Nat := TSig.funSymbols.idxOf f

mutual
def cmp : GTerm TSig → GTerm TSig → Ordering
  | .fresh n, .fresh m => compare n m
  | .const s, .const s' => compare s s'
  | .func f as, .func g bs => (compare (funIdx TSig f) (funIdx TSig g)).then (cmpList as bs)
  | .fresh _, _ => .lt
  | _, .fresh _ => .gt
  | .const _, _ => .lt
  | _, .const _ => .gt
def cmpList : List (GTerm TSig) → List (GTerm TSig) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (cmpList as bs)
end

/-- `a ≤ b` for the structural order. -/
def le (a b : GTerm TSig) : Bool := cmp a b != .gt

end TamaleanCore.TermOrder
