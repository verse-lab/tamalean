import TamaleanCore.Term

/-!
# Targeted Diffie–Hellman normalization: canonical exponent towers

The DH key agreement needs `(g^x)^y = (g^y)^x` to be recognized.  With `^` a free
binary function symbol (`exp`), those are distinct `GTerm`s, so agreement is
*unprovable* (not unsound — the free algebra is a faithful under-approximation).

This module provides the decision procedure for the narrow theory the model needs.
Because the translated model never introduces the exponent product `*`, the only DH
identity in play is **exponent commutativity**

    exp(exp(b, a), c) = exp(exp(b, c), a)

so a term's canonical form is `base ^ [exponents sorted]`: flatten the `exp`-spine,
recursively normalize the base and each exponent, and keep the exponents in a fixed
order.  `dhNorm` computes it; `(g^x)^y` and `(g^y)^x` share a normal form.

This is the reusable core.  Wiring it into the checker's matcher/closers (so the
refutation engine reasons modulo this theory) — and the accompanying semantics
obligation — is the separate integration step.

Parameterized by the designated exponentiation symbol `exp : TSig.FunSym`.
-/

namespace TamaleanCore.DH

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
complete (`funIdx_inj` in `DHNormalizeSpec.lean`). -/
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

/-- Insert into a `le`-sorted list, keeping it sorted. -/
def sortedInsert (x : GTerm TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: sortedInsert x ys

/-- Peel a left-nested `exp`-spine: `exp(exp(…exp(base,e₁)…,eₙ₋₁),eₙ)` becomes
`(base, [e₁,…,eₙ])`, where `base`'s head is not `exp`. -/
def spineOf (exp : TSig.FunSym) : GTerm TSig → GTerm TSig × List (GTerm TSig)
  | .func f [b, e] =>
      if f = exp then
        let (base, es) := spineOf exp b
        (base, es ++ [e])
      else (.func f [b, e], [])
  | t => (t, [])

/-- Rebuild a left-nested `exp`-spine from a base and an exponent list. -/
def rebuild (exp : TSig.FunSym) (base : GTerm TSig) (es : List (GTerm TSig)) : GTerm TSig :=
  es.foldl (fun acc e => .func exp [acc, e]) base

/-- Canonicalize the *top* `exp`-spine of a term whose immediate children are already
normalized: flatten the base's spine and insert the exponent in sorted position. -/
def canonTop (exp : TSig.FunSym) : GTerm TSig → GTerm TSig
  | .func f [nb, ne] =>
      if f = exp then
        let (base, es) := spineOf exp nb
        rebuild exp base (sortedInsert ne es)
      else .func f [nb, ne]
  | t => t

/-! **Canonicalize** a term for exponent commutativity: recursively normalize every
subterm, then sort the top `exp`-spine.  `(g^x)^y` and `(g^y)^x` share a normal form. -/
mutual
def dhNorm (exp : TSig.FunSym) : GTerm TSig → GTerm TSig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => canonTop exp (.func f (dhNormList exp args))
def dhNormList (exp : TSig.FunSym) : List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => dhNorm exp t :: dhNormList exp ts
end

end TamaleanCore.DH
