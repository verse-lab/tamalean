module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The open normal form of a term

The search and the checker normalize an open term, one with names `~k` and metavariables `?n`, in
three steps (`Search.normPat`): each atom is encoded as a normalizer's atom by one map
(`OpenAtom.toNat`: the name `~k` as `~(2k)`, the metavariable `?n` as `~(2n+1)`), the carrier
normalizes the ground term this gives, and the inverse map reads the result back
(`GTermPattern.encode`, `GTermPattern.decode`).  The map does not depend on the term.  Here, on
`Keys`, a model over Diffie–Hellman, and `Pads`, one over xor:

1. **the encoding**: each atom has its own normalizer's atom, and reading an encoding back gives
   the term; every normalizer's atom reads back as a name or a metavariable;
2. **over Diffie–Hellman**: a product with inverses cancels, a tower is one exponentiation, and so
   is a product below `exp`; a normal term is its own normal form;
3. **over xor**: a repeated summand cancels, a sum can be the unit, and summands are ordered;
4. **a normal form that loses the term's largest name**: `(?0 ⊕ ~3) ⊕ ~3` is `?0`, and below a
   hash, at which the carrier normalizes argument-wise, the subterm has the normal form it has by
   itself;
5. **names and metavariables under one AC symbol**: the normal form orders them by their
   normalizer's atoms, so they interleave;
6. **the normal form is its own normal form** (`normPat_idem`), on every term above;
7. **the engine's reading of a term** (`normNodeTerm`) over Diffie–Hellman, which is not
   structural at constructors: the open normal form where the reading takes it, else the term's
   head over its arguments read so in turn; the reading is its own reading; and a head whose
   normal form keeps a destructor stays reducible, `fst(<fst(?0), ?1>)`, which the reading keeps
   as written.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.OpenNormalForm

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend Tamalean.Metatheory.Refutation
  Tamalean.Engine.Refutation

tamarin_theory Keys

builtins: diffie-hellman, hashing

rule Init:
  [ Fr(~x), In(Y) ] --[ IKey(h(Y^~x)) ]-> [ Out('g'^~x) ]

end

tamarin_theory Pads

builtins: xor, hashing

rule Init:
  [ Fr(~x), In(y) ] --[ Masked(y ⊕ ~x) ]-> [ Out(h(~x)) ]

end

/-! ## Over Diffie–Hellman -/

section DH

open Keys

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def nm (k : Nat) : Pat := .fresh k
def g : Pat := .const "g"
def expP (b e : Pat) : Pat := .func Fun.exp [b, e]
def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
def invP (a : Pat) : Pat := .func Fun.inv [a]

/-- The open normal form over Diffie–Hellman. -/
def nf (t : Pat) : Pat := Search.normPat registry.theory t

/-- `?1·((?2·?3)·?1⁻¹)·?2⁻¹`, which is `?3`. -/
def product : Pat :=
  multP (multP (mv 1) (multP (multP (mv 2) (mv 3)) (invP (mv 1)))) (invP (mv 2))

/-- `('g'^?1)^?2`, which is `'g'^(?1·?2)`. -/
def tower : Pat := expP (expP g (mv 1)) (mv 2)

/-! ### 1. The encoding -/

-- a name to an even atom, a metavariable to an odd one, and back
#guard (OpenAtom.name 3).toNat == 6 && (OpenAtom.metaVar 3).toNat == 7
#guard OpenAtom.ofNat 6 == .name 3 && OpenAtom.ofNat 7 == .metaVar 3
#guard (multP (mv 3) (nm 1)).encode == .func Fun.mult [.fresh 7, .fresh 2]
-- reading an encoding back gives the term
#guard GTermPattern.decode product.encode == product
#guard GTermPattern.decode (multP (mv 3) (nm 1)).encode == multP (mv 3) (nm 1)

/-! ### 2. Normal forms -/

#guard nf product == mv 3
#guard nf tower == expP g (multP (mv 1) (mv 2))
#guard nf (expP g product) == expP g (mv 3)
-- `?0^?2` is normal; the tower and the product are not
#guard nf (expP (mv 0) (mv 2)) == expP (mv 0) (mv 2)
#guard nf tower != tower
#guard nf product != product

/-- The kernel computes the same normal form as the evaluator. -/
example : nf (expP g product) = expP g (mv 3) := by decide +kernel

/-! ### 4. A normal form that loses the term's largest name -/

-- `?1·~3·(~3)⁻¹` is `?1`
#guard nf (multP (multP (mv 1) (nm 3)) (invP (nm 3))) == mv 1

/-! ### 5. Names and metavariables under one AC symbol -/

-- `~2·(?1·(~0·?0))`: the atoms are `~4`, `~3`, `~0` and `~1`, so the product is ordered
-- `~0`, `?0`, `?1`, `~2`
#guard nf (multP (nm 2) (multP (mv 1) (multP (nm 0) (mv 0)))) ==
  multP (multP (multP (nm 0) (mv 0)) (mv 1)) (nm 2)

/-! ### 6. The normal form is its own normal form -/

#guard [product, tower, expP g product, expP (mv 0) (mv 2),
    multP (multP (mv 1) (nm 3)) (invP (nm 3)),
    multP (nm 2) (multP (mv 1) (multP (nm 0) (mv 0)))].all fun t => nf (nf t) == nf t

end DH

/-! ## Over xor -/

section Xor

open Pads

abbrev SX := protocolSig
abbrev PatX := SX.GTermPattern

def mx (k : Nat) : PatX := .metaVar ⟨k⟩
def nx (k : Nat) : PatX := .fresh k
def xorP (a b : PatX) : PatX := .func Fun.xor [a, b]
def zeroP : PatX := .func Fun.zero []
def hX (a : PatX) : PatX := .func Fun.h [a]

/-- The open normal form over xor. -/
def nfX (t : PatX) : PatX := Search.normPat registry.theory t

/-! ### 1. The encoding -/

-- the readback is total: every normalizer's atom reads back as a name or a metavariable, whether
-- or not it encodes an atom of the term at hand
#guard (GTermPattern.decode (.func Fun.xor [.fresh 3, .fresh 9]) : PatX) == xorP (mx 1) (mx 4)
#guard (GTermPattern.decode (.func Fun.xor [.fresh 2, .fresh 9]) : PatX) == xorP (nx 1) (mx 4)

/-! ### 3. Normal forms -/

#guard nfX (xorP (xorP (mx 0) (mx 1)) (mx 1)) == mx 0
#guard nfX (xorP (mx 1) (mx 1)) == zeroP
-- `?1 ⊕ ?0` is not normal, `?0 ⊕ ?1` is
#guard nfX (xorP (mx 1) (mx 0)) == xorP (mx 0) (mx 1)
#guard nfX (xorP (mx 0) (mx 1)) == xorP (mx 0) (mx 1)

/-! ### 4. A normal form that loses the term's largest name -/

/-- `(?0 ⊕ ~3) ⊕ ~3`: its largest name cancels. -/
def lossy : PatX := xorP (xorP (mx 0) (nx 3)) (nx 3)

#guard nfX lossy == mx 0
-- below a hash the subterm has the normal form it has by itself: its encoding inside the whole
-- term is its encoding by itself
#guard (hX lossy).encode == .func Fun.h [lossy.encode]
#guard nfX (hX lossy) == hX (nfX lossy)

/-- The kernel computes the same normal form as the evaluator. -/
example : nfX (hX lossy) = hX (mx 0) := by decide +kernel

/-! ### 5. Names and metavariables under one AC symbol -/

-- `~2 ⊕ (?1 ⊕ (~0 ⊕ ?0))`: the summands are ordered `~0`, `?0`, `?1`, `~2`
#guard nfX (xorP (nx 2) (xorP (mx 1) (xorP (nx 0) (mx 0)))) ==
  xorP (xorP (xorP (nx 0) (mx 0)) (mx 1)) (nx 2)
-- with a name and a metavariable that cancel among them
#guard nfX (xorP (xorP (nx 2) (mx 1)) (xorP (mx 1) (xorP (nx 0) (nx 2)))) == nx 0

/-! ### 6. The normal form is its own normal form -/

#guard [xorP (xorP (mx 0) (mx 1)) (mx 1), xorP (mx 1) (mx 1), xorP (mx 1) (mx 0), lossy,
    hX lossy, xorP (nx 2) (xorP (mx 1) (xorP (nx 0) (mx 0)))].all fun t => nfX (nfX t) == nfX t

end Xor

/-! ## 7. The engine's reading of a term

Over a carrier that is not structural at constructors, the engine reads a term as its open normal
form where that applies no destructor, has every symbol at its arity, and names nothing the term
does not (`normAccepts`); else it keeps the term's head and reads its arguments so in turn
(`normNodeTerm`, `normBelow`). -/

section Reading

open Keys Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
def fstP (a : Pat) : Pat := .func Fun.fst [a]

/-- The engine's reading of a term over Diffie–Hellman. -/
def rd (t : Pat) : Pat := normNodeTerm registry.theory t

/-- `<fst(?0), ('g'^?1)^?2>`: its normal form keeps `fst`, so the reading does not take it. -/
def pairWithTower : Pat := pairP (fstP (mv 0)) tower

#guard !registry.theory.constructorStructural
#guard nf pairWithTower == pairP (fstP (mv 0)) (expP g (multP (mv 1) (mv 2)))
-- the pair keeps its head, and the tower beside `fst(?0)` is read in normal form
#guard rd pairWithTower == pairP (fstP (mv 0)) (expP g (multP (mv 1) (mv 2)))
-- the reading is its own reading
#guard rd (rd pairWithTower) == rd pairWithTower
-- a term whose normal form the reading takes is read as it
#guard rd tower == nf tower

/-- The kernel computes the same reading. -/
example : rd pairWithTower = pairP (fstP (mv 0)) (expP g (multP (mv 1) (mv 2))) := by
  decide +kernel

/-- `fst(<fst(?0), ?1>)`: what the reading leaves reducible.  Its normal form `fst(?0)` keeps a
destructor, and so does that of the pair below the head, so the reading keeps both heads and
returns the term as written, though the term is not its own normal form. -/
def declinedRoot : Pat := fstP (pairP (fstP (mv 0)) (mv 1))

#guard nf declinedRoot == fstP (mv 0)
#guard rd declinedRoot == declinedRoot

end Reading

end Tamalean.Test.Checker.OpenNormalForm
