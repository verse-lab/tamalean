module

public import Tamalean.Engine.Theory.ACNormalize
public import Tamalean.Engine.Theory.BagCount
public import Tamalean.Spec.Syntax.Theories.Xor

@[expose] public section

open Tamalean.Core
open Tamalean.Spec.Syntax

/-!
# xor: an AC symbol with a unit and nilpotence

Tamarin's `builtins: xor` is the theory

    AC(⊕),   x ⊕ 0 = x,   x ⊕ x = 0

(Tamarin also lists `x ⊕ x ⊕ y = y`, which is derivable from these and omitted).  Here
`xr` is the binary symbol and `zr` a **0-ary function symbol** (`.func zr []`), not a
`.const`.

Plan decision D4: one bottom-up normalizing constructor suffices.  At an `xr` node whose
two arguments are already normal, `xorTop`

1. flattens *both* arguments' `xr`-spines into their atoms (`xflat`), dropping `zero`;
2. sorts the combined list and deletes equal pairs (`Sorted.parity`) — what remains is
   the canonical list of the atoms of odd multiplicity;
3. rebuilds it as a left comb (`encode`), the empty list as `zero`.

The comb is `Spine.rebuild`, the very shape `AC.acTop` produces for an AC symbol, so
xor normal forms are AC-normal (`xorTop_acNormal` in `Theories/Xor/NormalizeSpec.lean`).

Structural recursion only: `xflat` recurses on the literal argument positions,
`cancelPairs`/`insertAll` are structural — so the kernel evaluates `xorNorm` under
`decide`.
-/

namespace Tamalean.Theories.Xor

open Tamalean.Spec.Syntax.Theories.Xor
open Tamalean.Core Tamalean.Core.Sorted Tamalean.Core.Normalization

variable {TSig : GTermSignature}

/-- The xor equations over the symbols `xr` and `zr`, as the engine writes them: the theory's
equations (`Theories.Xor.eqs`). -/
abbrev xorEqs (xr zr : TSig.FunSym) : Equations TSig := eqs ⟨xr, zr⟩

/-- The xor equations besides AC over the symbols `xr` and `zr`, as the engine writes them. -/
abbrev xorRules (xr zr : TSig.FunSym) : Equations TSig := eqsWithoutAC ⟨xr, zr⟩

/-- The xor equations in the form of the engine's AC declarations. -/
theorem xorEqs_eq (xr zr : TSig.FunSym) :
    xorEqs xr zr = (AC.acSpec₁ xr).equations ++ xorRules xr zr := rfl

/-- The `zero` of xor: the 0-ary application of `zr`. -/
def zeroT (zr : TSig.FunSym) : GTerm TSig := .func zr []

/-- The atoms of an xor-sum: flatten the `xr`-spine on **both** sides, dropping
`zero`. -/
def xflat (xr zr : TSig.FunSym) : GTerm TSig → List (GTerm TSig)
  | .func f [a, b] => if f = xr then xflat xr zr a ++ xflat xr zr b else [.func f [a, b]]
  | .func f [] => if f = zr then [] else [.func f []]
  | t => [t]

/-- Rebuild an xor-sum from its atom list: `zero` for the empty list, else the left
comb `Spine.rebuild`. -/
def encode (xr zr : TSig.FunSym) : List (GTerm TSig) → GTerm TSig
  | [] => zeroT zr
  | c :: cs => Spine.rebuild xr c cs

/-- **The normalizing constructor.**  Only a binary `xr` node does anything. -/
@[noinline] def xorTop (xr zr : TSig.FunSym) : NormConstructor TSig := fun f args =>
  match args with
  | [a, b] =>
      if f = xr then encode xr zr (parity (xflat xr zr a ++ xflat xr zr b))
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def xorNorm (xr zr : TSig.FunSym) : GTerm TSig → GTerm TSig := norm (xorTop xr zr)

/-- Argument-wise heads: everything but `xr` and `zr`. -/
@[simp, noinline] def opaqueGate (xr zr : TSig.FunSym) (f : TSig.FunSym) : Bool :=
  !decide (f = xr) && !decide (f = zr)

/-- Shape-preserving heads: everything but `xr`. -/
@[simp, noinline] def shapeGate (xr : TSig.FunSym) (f : TSig.FunSym) : Bool := !decide (f = xr)

end Tamalean.Theories.Xor
