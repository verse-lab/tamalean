module

public import Tamalean.Engine.Theory.XorNormalize

/-!
# Sums that never cancel

An associative and commutative symbol with a unit and no inverse, whose atoms merge, if at all,
linearly into a kept symbol, never loses a name: a name among the atoms of a part's normal form is
among those of the sum's.  Where two atoms merge, `f(g(…x…), g(…y…)) = g(…h(x, y)…)`, a name among
the atoms of `x` at `h` is among those of `h(x, y)`.  A chain of levels (`SumLevel`) says where to
read: the atoms of the first level's sum and, inside an atom of its kept symbol, the atoms of the
value at the next level (`SumLevel.kept`).  The carrier records chains whose names never go away
(`SumLevel.Law`, `GTheory.sums`), and the checker refutes an equation one side of which keeps a
name that the other side's normal form does not read (`Refutation.Checker.sumAtomClash`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Theories.Xor (xflat)

variable {TSig : GTermSignature}

/-- **A level of a sum that never cancels**: the AC symbol `sum` with the unit `unit`, and, where
its atoms merge linearly into a kept symbol, that symbol and the position of the value
(`inner`). -/
structure SumLevel (TSig : GTermSignature) where
  /-- the AC symbol -/
  sum : TSig.FunSym
  /-- its unit -/
  unit : TSig.FunSym
  /-- the kept symbol its atoms merge into, and the position of the value -/
  inner : Option (TSig.FunSym × Nat)

namespace SumLevel

/-- A fresh or a public name. -/
def isName : GTerm TSig → Bool
  | .fresh _ | .const _ => true
  | .metaVar _ | .func _ _ => false

/-- What `k` reads in the value of an atom at the level's kept symbol. -/
def inside (L : SumLevel TSig) (k : GTerm TSig → List (GTerm TSig)) : GTerm TSig → List (GTerm TSig)
  | .func g' args =>
      match L.inner with
      | some (g, i) => if g' = g then (args[i]?.map k).getD [] else []
      | none => []
  | _ => []

/-- **The atoms a chain reads in a term**: the atoms of the first level's sum and, inside each
atom at its kept symbol, those the rest of the chain reads in the value. -/
def kept : List (SumLevel TSig) → GTerm TSig → List (GTerm TSig)
  | [], _ => []
  | L :: Ls, t => (xflat L.sum L.unit t).flatMap fun s => s :: L.inside (kept Ls) s

/-- **The law of a chain** at the normalizer `nf`: at every level, a name the chain reads in the
normal form of a part it reads in the sum's, the part on either side. -/
def Law (nf : GTerm TSig → GTerm TSig) : List (SumLevel TSig) → Prop
  | [] => True
  | L :: Ls =>
      (∀ x y a, isName a = true → a ∈ kept (L :: Ls) (nf x) →
        a ∈ kept (L :: Ls) (nf (.func L.sum [x, y])) ∧
          a ∈ kept (L :: Ls) (nf (.func L.sum [y, x]))) ∧ Law nf Ls

end SumLevel

end Tamalean.Engine
