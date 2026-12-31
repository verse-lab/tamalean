module

public import Tamalean.Engine.Theory.GroupShapes
public import Tamalean.Engine.Theory.SymbolNormalizer

/-!
# What the built-in criteria test at an abelian group whose atoms merge

An abelian group `op`, `i`, `u` whose atoms `C(…v…)` with one key merge into `C` at the sum of
their values `v` by another group `h`, `hi`, `e`: the ciphertexts of additively homomorphic
encryption, `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`.  The key of such an atom is its
arguments but the `j`-th (`keyOf`), its value the `j`-th (`valOf`).

Its coefficients (`coefM`) are indexed by an atom without a key, with the group's integer
coefficient, or by a key and an atom of the values' group, with that atom's coefficient in the
value of the term's atom with the key.  The tests read them as the plain group's do, with one
difference: two atoms with one key may cancel in part, but not to `e` (`noCancelM`).  The search
runs them; what they say is in `Metatheory/Theories/Group/Merged.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Theories.Group

open Tamalean.Engine Tamalean.Engine.Theories.DHGroup

variable {TSig : GTermSignature}

/-- An index of a merged group's coefficients: an atom without a key, or a key and an atom of the
values' group. -/
abbrev MIdx (TSig : GTermSignature) := GTerm TSig ⊕ (List (GTerm TSig) × GTerm TSig)

section Merged

variable (op i u C : TSig.FunSym) (n j : Nat) (h hi e : TSig.FunSym)

/-- The key of an atom `C(…v…)` of arity `n`: its arguments but the `j`-th. -/
def keyOf (t : GTerm TSig) : Option (List (GTerm TSig)) := (gSplit C n j t).map (·.1)

/-- The value of an atom `C(…v…)` of arity `n`: its `j`-th argument. -/
def valOf (t : GTerm TSig) : GTerm TSig := ((gSplit C n j t).map (·.2)).getD t

/-- The term's first atom with the key `k`. -/
def atomAt (k : List (GTerm TSig)) (t : GTerm TSig) : Option (GTerm TSig) :=
  (gflat op i u t).1.find? fun w => keyOf C n j w == some k

/-- **The coefficient at an index**: the group's at an atom without a key; at a key and an atom of
the values' group, that atom's in the value of the term's atom with the key. -/
def coefM : MIdx TSig → GTerm TSig → Int
  | .inl x, t => if (keyOf C n j x).isNone then gcoefT op i u x t else 0
  | .inr (k, y), t =>
      match atomAt op i u C n j k t with
      | some w => gcoefT h hi e y (valOf C n j w)
      | none => 0

/-- The indices where a term may have a coefficient. -/
def suppM (t : GTerm TSig) : List (MIdx TSig) :=
  ((gatoms op i u t).filter fun x => (keyOf C n j x).isNone).map .inl ++
    ((gflat op i u t).1.filterMap fun w => (keyOf C n j w).map fun k => (k, w)).flatMap
      fun p => (gatoms h hi e (valOf C n j p.2)).map fun y => .inr (p.1, y)

/-- Some coefficient at the key `k` of a product of `a` and `b` is not zero. -/
def blockNZ (k : List (GTerm TSig)) (a b : GTerm TSig) : Bool :=
  (suppM op i u C n j h hi e a ++ suppM op i u C n j h hi e b).any fun σ =>
    match σ with
    | .inr (k', _) => decide (k' = k) &&
        decide (coefM op i u C n j h hi e σ a + coefM op i u C n j h hi e σ b ≠ 0)
    | .inl _ => false

/-- **Nothing cancels in a product of `a` and `b`**: an atom without a key has coefficients of one
sign, and the atoms of `a` with a key do not cancel to `e` against `b`'s. -/
def noCancelM (a b : GTerm TSig) : Bool :=
  (suppM op i u C n j h hi e a).all fun σ =>
    match σ with
    | .inl _ => decide (0 ≤ coefM op i u C n j h hi e σ a * coefM op i u C n j h hi e σ b)
    | .inr (k, _) => blockNZ op i u C n j h hi e k a b

/-- A coefficient of `t` survives in the product with `k`. -/
def keepsM (t k : GTerm TSig) : Bool :=
  (suppM op i u C n j h hi e t).any fun σ =>
    decide (coefM op i u C n j h hi e σ t ≠ 0) &&
      decide (coefM op i u C n j h hi e σ t + coefM op i u C n j h hi e σ k ≠ 0)

/-- **A normal application**: a product of two terms other than the unit in which nothing cancels;
an inverse of a product of atoms without an inverse; an atom `C(…v…)` of arity `n` whose value is
not `e`. -/
@[noinline] def normalAppM (g : TSig.FunSym) (args : List (GTerm TSig)) : Bool :=
  if g = op then
    match args with
    | [a, b] => !decide (a = .func u []) && !decide (b = .func u []) &&
        noCancelM op i u C n j h hi e a b
    | _ => true
  else if g = i then
    match args with
    | [a] => positive op i u a
    | _ => true
  else if g = C then !(decide (args.length = n) && decide (args[j]? = some (.func e [])))
  else true

/-- **The admitted deconstructions**: at the first argument of the product with a key that
cancels and keeps, and at the inverse of a term that is no atom. -/
@[noinline] def admitsM (g : TSig.FunSym) (idx : Nat) (t : GTerm TSig) (keys : List (GTerm TSig)) :
    Bool :=
  if g = op then
    idx == 0 &&
      match keys with
      | [k] => !noCancelM op i u C n j h hi e t k && keepsM op i u C n j h hi e t k
      | _ => false
  else if g = i then idx == 0 && !isAtom op i u t
  else false

/-- **The symbols where an admitted deconstruction rewrites**: the product, whose admitted keys
cancel, and `C`, which admits none. -/
@[noinline] def mergedRewrites (g : TSig.FunSym) : Bool := decide (g = op) || decide (g = C)

/-- **The deconstruction rules without an admitted instance**: at the product's second argument
(`neverAdmits`), and at `C`, which admits none. -/
@[noinline] def neverAdmitsM (g : TSig.FunSym) (idx : Nat) : Bool :=
  neverAdmits op g idx || decide (g = C)

/-- The three symbols of the group and `C`. -/
@[noinline] def mergedSymbols (g : TSig.FunSym) : Bool := groupSymbols op i u g || decide (g = C)

end Merged

/-- **The tests of normal deduction at a group whose atoms merge**, and at `C`: every symbol
follows every other. -/
def deductionM {Sig : GProtocolSignature} (op i u C : Sig.FunSym) (n j : Nat)
    (h hi e : Sig.FunSym) : TheoryDeduction Sig where
  inT := mergedSymbols op i u C
  normalApp := normalAppM op i u C n j h hi e
  admits := admitsM op i u C n j h hi e
  notFollows := []

end Tamalean.Engine.Theories.Group
