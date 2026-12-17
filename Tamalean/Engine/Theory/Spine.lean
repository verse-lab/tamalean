module

import Tamalean.Engine.Theory.SortedInsert
import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.ModuloE.Equations
public import Tamalean.Spec.Model.Theories.AC

/-!
# Spines: flattened left-nested applications of one binary symbol

A left-nested comb `f(f(…f(base, e₁)…, eₙ₋₁), eₙ)` is read as `(base, [e₁, …, eₙ])`
(`spineOf`) and written back (`rebuild`).  `topShape` reads off a term's head symbol and
arity — all that a head/arity clash test looks at.

This is the representation of an AC symbol's argument bag: the base followed by the list
(`AC.bag`).  The definitions were born in an earlier DH normalizer and its clash test, and are
generic in the symbol.
The symbol parameter keeps its historical name `exp` — it is any binary symbol.

Structural recursion only, and the recursion position is the literal first argument:
a computed position would be rejected by the structural-recursion checker, and
well-founded recursion does not reduce in the kernel.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Spine

open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-- The reordering equation of `exp`, `exp(exp(b, x), y) = exp(exp(b, y), x)`, which swaps the
last two elements of a spine: the first of `AC.equations exp`
(`AC.equations = Spine.swapEq ++ [commutativity]` by `rfl`). -/
def swapEq (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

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

/-- The top constructor and its arity — all that `clash`'s head and arity disjuncts
look at. -/
def topShape (t : GTerm TSig) : Option (TSig.FunSym × Nat) :=
  match t with
  | .func f args => some (f, args.length)
  | _ => none

end Tamalean.Engine.Spine
