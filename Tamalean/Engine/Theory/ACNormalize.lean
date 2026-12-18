module

public import Tamalean.Engine.Theory.Spine
public import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Theory.SortedInsert
public import Tamalean.Spec.Model.Theories.AC
public import Tamalean.Spec.Model.Theories.Multiset

/-!
# The AC engine's data layer: many symbols, one normalizer

An AC normalizer needs binary symbols whose nested occurrences are flattened, sorted and
rebuilt.  Nothing in that construction is about there being only one such symbol.  This
module makes the declaration data:

* a **`SpineDecl`** names one associative-commutative function symbol: `f(f(a,b),c)` has the
  argument bag `{a,b,c}`;
* an **`ACSpec`** is a list of them, at most one per symbol (`decls_nodup`);
* **`acTop`** is the resulting normalizing constructor and `acNorm = norm (acTop A)`
  the normalizer, structural throughout so the kernel can evaluate it under `decide`;
* **`ACSpec.equations`** is the theory it decides — for each declaration the reordering
  equation `Spine.swapEq` and commutativity (`ACNormalizeSpec.lean` carries the
  `NormalizerCert` proof).

Two deliberate choices:

* `SpineDecl` carries **no** `funArity head = 2` field.  `acTop` matches the argument
  list against `[b, e]` literally, so a declaration for a non-binary head is simply
  inert and every law below holds regardless; arity is a *frontend* check.  A protocol
  supplies a symbol, not a symbol plus an arity proof.
* the flattening is written with `bag` on *both* arguments (`f(a, f(b,c))` is as much a
  spine as `f(f(a,b),c)`).

Structural recursion only, and the recursion position is a literal: a computed
recursion argument is rejected by the structural-recursion checker, and well-founded
recursion does not reduce in the kernel.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.AC

open Tamalean.Engine Tamalean.Engine.Sorted Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## Declarations -/

/-- One **spine declaration**: an associative-commutative function symbol, whose nested
occurrences are flattened into an ordered bag. -/
structure SpineDecl (TSig : GTermSignature) where
  /-- the declared symbol -/
  head : TSig.FunSym

/-- A **spine theory**: finitely many declarations, at most one per symbol. -/
structure ACSpec (TSig : GTermSignature) where
  /-- the declarations -/
  decls : List (SpineDecl TSig)
  /-- at most one declaration per symbol -/
  decls_nodup : decls.Pairwise (fun a b => a.head ≠ b.head)

/-- The equations one declaration denotes: the reordering equation of `Spine`
(`f(f(x,y),z) = f(f(x,z),y)`) and commutativity, which are the specification's `AC.equations`
(`acSpec₁_equations`). -/
def SpineDecl.equations (d : SpineDecl TSig) : Equations TSig :=
  Spine.swapEq d.head ++
    [((.func d.head [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
      (.func d.head [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))]

/-- The theory a specification denotes. -/
def ACSpec.equations (A : ACSpec TSig) : Equations TSig :=
  A.decls.flatMap SpineDecl.equations

/-- One AC symbol. -/
def acSpec₁ (f : TSig.FunSym) : ACSpec TSig where
  decls := [⟨f⟩]
  decls_nodup := by simp

/-- One AC symbol's specification denotes `AC.equations`. -/
theorem acSpec₁_equations (f : TSig.FunSym) :
    (acSpec₁ f).equations = Theories.AC.equations f := rfl

/-- `AC.equations` is the reordering equation, then commutativity. -/
theorem equations_eq_swapEq (f : TSig.FunSym) :
    Theories.AC.equations f = Spine.swapEq f ++
      [((.func f [.metaVar ⟨0⟩, .metaVar ⟨1⟩] : GTermPattern TSig),
        (.func f [.metaVar ⟨1⟩, .metaVar ⟨0⟩] : GTermPattern TSig))] := rfl

/-- The declaration governing `f`, if any. -/
def ACSpec.declFor (A : ACSpec TSig) (f : TSig.FunSym) : Option (SpineDecl TSig) :=
  A.decls.find? (fun d => d.head = f)

/-- `f` is no symbol the spec declares associative-commutative. -/
@[simp, noinline] def ACSpec.undeclared (A : ACSpec TSig) (f : TSig.FunSym) : Bool := (A.declFor f).isNone

/-! ## The normalizer -/

/-- The whole argument bag of `t` at `f`: the spine's base followed by its list.  For
a declared symbol this is the multiset `f` is associative-commutative over. -/
def bag (f : TSig.FunSym) (t : GTerm TSig) : List (GTerm TSig) :=
  (Spine.spineOf f t).1 :: (Spine.spineOf f t).2

/-- **`u` is a union for the normalizer `nrm`**, an associative-commutative symbol without a
further equation, as multiset union is: the elements of the normal form of `u(x, y)`, with their
multiplicities, are those of the normal forms of `x` and `y`, and a normal form is the multiset of
its elements. -/
structure UnionLaw (nrm : GTerm TSig → GTerm TSig) (u : TSig.FunSym) : Prop where
  bag_perm : ∀ x y, (bag u (nrm (.func u [x, y]))).Perm (bag u (nrm x) ++ bag u (nrm y))
  eq_of_perm : ∀ t t', nrm t = t → nrm t' = t' → (bag u t).Perm (bag u t') → t = t'

/-- **The normalizing constructor.**  Applied to already-normalized arguments:

* undeclared head, or any arity but two — `GTerm.func`, untouched;
* a declared head — flatten *both* arguments into one bag, insertion-sort it, and
  let the `le`-least element be the canonical base.

The empty-bag branch is unreachable (`bag` is never empty, so the sorted bag has at
least two elements — `insertAll_bag_length`); it is written out rather than eliminated
because eliminating it would need a proof inside a definition the kernel must reduce. -/
def acTop (A : ACSpec TSig) : NormConstructor TSig := fun f args =>
  match A.declFor f, args with
  | some _, [b, e] =>
      match insertAll (bag f b ++ bag f e) [] with
      | [] => .func f args
      | c :: cs => Spine.rebuild f c cs
  | _, _ => .func f args

/-- **The normalizer**: `acTop` applied bottom-up.  Structural, hence reducible in the
kernel, which is what `decide`-checked plans need. -/
def acNorm (A : ACSpec TSig) : GTerm TSig → GTerm TSig := norm (acTop A)

/-! ## The two specifications that matter -/

/-- No declarations: the free algebra. -/
def ACSpec.empty (TSig : GTermSignature) : ACSpec TSig where
  decls := []
  decls_nodup := List.Pairwise.nil

end Tamalean.Engine.AC

namespace Tamalean.Engine.Theories.Multiset

open Tamalean.Spec.Theories.Multiset
open Tamalean.Engine

/-- Two records are equal when their symbols are. -/
instance {TSig : GTermSignature} : DecidableEq (Symbols TSig) := fun a b =>
  if h : a.mun = b.mun then
    isTrue (by cases a; cases b; cases h; rfl)
  else
    isFalse fun e => h (e ▸ rfl)

end Tamalean.Engine.Theories.Multiset

namespace Tamalean.Engine.AC

open Tamalean.Engine Tamalean.Engine.TermOrder Tamalean.Engine.Sorted Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## §B′  What one declaration proves

A declaration contributes *both* of its symbol's equations: the reordering equation
`f(f(x,y),z) = f(f(x,z),y)` (`Spine.swapEq`) and commutativity `f(x,y) = f(y,x)`.  Between
them they generate associativity — `eq_assoc` — and hence "the value of a left comb depends
only on the multiset of its elements" (`eq_comb_perm`), which is exactly the identification
`acTop` performs.

Nothing in this section mentions normalization; it is pure equational reasoning at one
declared head, and it is what `NormalizerCert.stays_equal` is discharged with. -/

/-- The left comb over a list, with a junk value at `[]` (`acTop` never
produces an empty bag — `insertAll_bag_length`).  It is only a device for stating
`eq_comb_perm` by induction on a permutation. -/
def comb (f : TSig.FunSym) : List (GTerm TSig) → GTerm TSig
  | [] => .func f []
  | c :: cs => Spine.rebuild f c cs

end Tamalean.Engine.AC
