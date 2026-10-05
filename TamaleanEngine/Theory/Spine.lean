import TamaleanEngine.Theory.SortedInsert
import TamaleanEngine.Theory.NormalizationSpec

/-!
# Spines: flattened left-nested applications of one binary symbol

A left-nested tower `f(f(…f(base, e₁)…, eₙ₋₁), eₙ)` is read as `(base, [e₁, …, eₙ])`
(`spineOf`), written back (`rebuild`), and canonicalized at the top by sorting the
list (`canonTop`).  `topShape` reads off a term's head symbol and arity — all that a
head/arity clash test looks at.

This is the representation both spine theories share: DH exponent towers today
(`DH.dhNorm exp` sorts the exponent list of every `exp`-spine), an AC symbol's argument
bag next (the base rejoins the list).  The definitions were born in the DH normalizer and its clash
test, are generic in the symbol, and live here so the engine never imports DH; the DH
instance (in the theory library) re-exports them, so
`DH.spineOf`, `DH.rebuild`, `DH.canonTop`, `DH.topShape` are these very constants.
The symbol parameter keeps its historical name `exp` — it is any binary symbol.

Structural recursion only, and the recursion position is the literal first argument:
a computed position would be rejected by the structural-recursion checker, and
well-founded recursion does not reduce in the kernel.
-/

namespace TamaleanCore.Spine

open TamaleanCore TamaleanCore.Sorted

variable {TSig : GTermSignature}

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

/-- The top constructor and its arity — all that `clash`'s head and arity disjuncts
look at. -/
def topShape (t : GTerm TSig) : Option (TSig.FunSym × Nat) :=
  match t with
  | .func f args => some (f, args.length)
  | _ => none

end TamaleanCore.Spine

namespace TamaleanCore.Spine

open TamaleanCore TamaleanCore.TermOrder TamaleanCore.Sorted TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-! ## The equation set and the normalizing constructor -/

/-- The spine-reordering theory of `exp`: `exp(exp(b,x),y) = exp(exp(b,y),x)`.  For
DH this is exponent commutativity; it is the equation every spine symbol satisfies. -/
def towerEq (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

/-- The normalizing constructor: build with `func`, then canonicalize the top spine. -/
def towerTop (exp : TSig.FunSym) : NormConstructor TSig :=
  fun f args => canonTop exp (.func f args)

end TamaleanCore.Spine
