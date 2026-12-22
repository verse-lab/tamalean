module

import Tamalean.Engine.Theory.Clash
public import Tamalean.Engine.Theory.Spine
public import Tamalean.Engine.Theory.ACNormalize

/-!
# `clash`, gated by what a normalizer preserves

`clash` is the checker's "these two patterns cannot denote the same term" test, and
`rawSources_sound` is proved *from* its soundness — so modulo an equational theory,
where the semantics compare *normal forms*, a wrong `clash` costs soundness.

This file states the test once, for any normalizer `N`, parameterised by two per-symbol
flags that say which of `clash`'s disjuncts survive normalization at a head:

* `shapeSafe f` — normalizing an `f`-application keeps head `f` and its arity, so the
  **head** and **arity** disjuncts (and a name vs `func`) are sound there;
* `isOpaque f` — normalization is **argument-wise** at `f`, so descending into the
  arguments is sound there.

Two names clash where they differ: `N` fixes names.
`GatedShape` packages exactly the facts `clashGated_sound` needs about `N`.

A third flag, `tower f`, adds what a theory knows of a symbol that is neither: a **tower** of `f`
over an atom `a`, `f(…f(f(a, e₁), e₂)…, eₙ)`, normalizes to `a` or to `f(a, w)` (`TowerLaw`).
Diffie–Hellman's `exp` is one: `'g'^x` is `'g'` (where `x` is `1`) or an exponentiation of
`'g'`, never a signature, a pair or another name.  So a tower clashes with a name other than its
atom, with an application of a shape-safe head other than `f`, and with a tower over another atom
(`towerApart`), as Tamarin's unification modulo the theory finds no unifier there.

Pure AC (`AC.acNorm`) preserves the top shape at every head (`AC.topShape_acNorm`) but
is argument-wise only away from its declared heads (`AC.acNorm_func_id`): that is
`AC.acClash`.

The proofs about these definitions are in `ClashGatedSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine
variable {TSig : GTermSignature}

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

/-- What `clashGated_sound` needs of a normalizer `N` and the two gates. -/
structure GatedShape (N : GTerm TSig → GTerm TSig)
    (isOpaque shapeSafe : TSig.FunSym → Bool) : Prop where
  fresh : ∀ n, N (.fresh n) = .fresh n
  const : ∀ s, N (.const s) = .const s
  shape : ∀ f, shapeSafe f = true → ∀ args,
    Spine.topShape (N (.func f args)) = some (f, args.length)
  argwise : ∀ f, isOpaque f = true → ∀ args, N (.func f args) = .func f (args.map N)
  opaque_shape : ∀ f, isOpaque f = true → shapeSafe f = true

/-- `t` is in the tower of `f` over `a`: `a` itself, or `f(a, w)`. -/
def InTower (f : TSig.FunSym) (a t : GTerm TSig) : Prop := t = a ∨ ∃ w, t = .func f [a, w]

/-- `t` is in the tower of `f` over `a` with the sinks `sinks`: in the tower, or a sink applied to
no argument. -/
def InTowerS (sinks : List TSig.FunSym) (f : TSig.FunSym) (a t : GTerm TSig) : Prop :=
  InTower f a t ∨ ∃ s ∈ sinks, t = .func s []

/-- **The tower law of `f`** for `N`, with the sinks `sinks`: an application of `f` whose first
argument normalizes into the tower over an atom, or into a sink, normalizes there too, whatever
the second argument. -/
def TowerLaw (N : GTerm TSig → GTerm TSig) (f : TSig.FunSym) (sinks : List TSig.FunSym) : Prop :=
  ∀ a : GTerm TSig, (match a with | .func _ _ => false | _ => true) = true →
    ∀ b e, InTowerS sinks f a (N b) → InTowerS sinks f a (N (.func f [b, e]))

/-- **The tower law of `f`, for a normalizing constructor**: `f` applied to an atom `a`, or to
`f(a, w)`, gives a term in the tower over `a`, whatever `w` and the second argument.  A layer of
equations whose heads are not `f` keeps it (the constructor is the same at `f`), and it gives the
`TowerLaw` of `norm top` (`towerLaw_of_top`). -/
def TowerTop (top : Normalization.NormConstructor TSig) (f : TSig.FunSym) : Prop :=
  ∀ a : GTerm TSig, (match a with | .func _ _ => false | _ => true) = true → ∀ w e,
    InTower f a (top f [a, e]) ∧ InTower f a (top f [.func f [a, w], e])

/-- **The tower law of `f` with the sinks `sinks`, for a normalizing constructor**: as `TowerTop`,
where the result may also be a sink, and `f` applied to a sink gives a sink or a term of the
tower.  The module's `exp` has the sink `DH_neutral`: `exp(a, DH_zero)` is `DH_neutral`. -/
def TowerTopS (top : Normalization.NormConstructor TSig) (f : TSig.FunSym)
    (sinks : List TSig.FunSym) : Prop :=
  ∀ a : GTerm TSig, (match a with | .func _ _ => false | _ => true) = true → ∀ w e,
    InTowerS sinks f a (top f [a, e]) ∧ InTowerS sinks f a (top f [.func f [a, w], e]) ∧
      ∀ s ∈ sinks, InTowerS sinks f a (top f [.func s [], e])

/-- A tower law without sinks is one with no sinks. -/
theorem TowerTop.withoutSinks {top : Normalization.NormConstructor TSig} {f : TSig.FunSym}
    (h : TowerTop top f) : TowerTopS top f [] := fun a ha w e =>
  ⟨.inl (h a ha w e).1, .inl (h a ha w e).2, fun _ hs => by cases hs⟩

/-- The atom at the bottom of a tower of `f`: a name is its own, and `f(b, e)` has `b`'s. -/
def towerAtom (f : TSig.FunSym) : GTermPattern TSig → Option (GTerm TSig)
  | .fresh n => some (.fresh n)
  | .const c => some (.const c)
  | .func g [b, _] => if g = f then towerAtom f b else none
  | _ => none

/-- **`p`, a tower of a `tower` symbol `f`, is apart from `q`**: `q` is a name other than the
tower's atom; a tower of `f` over another atom, where `f` has no sinks (two towers may both end in
a sink); or an application of a shape-safe head other than `f` and its sinks. -/
def towerApart (shapeSafe tower : TSig.FunSym → Bool) (sinks : TSig.FunSym → List TSig.FunSym)
    (p q : GTermPattern TSig) : Bool :=
  match p with
  | .func f _ =>
      tower f &&
        match towerAtom f p with
        | some a =>
            (match towerAtom f q with
              | some a' =>
                  decide (a ≠ a') &&
                    (match q with
                      | .func _ _ => (sinks f).isEmpty
                      | _ => true)
              | none => false)
            || (match q with
              | .func g _ => shapeSafe g && decide (g ≠ f) && decide (g ∉ sinks f)
              | _ => false)
        | none => false
  | _ => false

mutual
/-- **`clash`, gated.**  Head/arity disjuncts fire only at `shapeSafe` heads; the
argument-wise disjunct only at `isOpaque` heads; two names clash where they differ; a tower of a
`tower` head clashes where `towerApart` says so, either way round. -/
def clashGated (N : GTerm TSig → GTerm TSig) (isOpaque shapeSafe tower : TSig.FunSym → Bool)
    (sinks : TSig.FunSym → List TSig.FunSym) :
    GTermPattern TSig → GTermPattern TSig → Bool
  | .fresh n, .fresh m => decide (n ≠ m)
  | .const s, .const s' => decide (s ≠ s')
  | .fresh _, .const _ | .const _, .fresh _ => true
  | .func f xs, .func g ys =>
      (shapeSafe f && shapeSafe g && (decide (f ≠ g) || decide (xs.length ≠ ys.length)))
        || (isOpaque f && decide (f = g) && clashGatedList N isOpaque shapeSafe tower sinks xs ys)
        || towerApart shapeSafe tower sinks (.func f xs) (.func g ys)
        || towerApart shapeSafe tower sinks (.func g ys) (.func f xs)
  | .fresh n, .func g ys =>
      shapeSafe g || towerApart shapeSafe tower sinks (.func g ys) (.fresh n)
  | .const c, .func g ys =>
      shapeSafe g || towerApart shapeSafe tower sinks (.func g ys) (.const c)
  | .func g ys, .fresh n =>
      shapeSafe g || towerApart shapeSafe tower sinks (.func g ys) (.fresh n)
  | .func g ys, .const c =>
      shapeSafe g || towerApart shapeSafe tower sinks (.func g ys) (.const c)
  | _, _ => false

def clashGatedList (N : GTerm TSig → GTerm TSig)
    (isOpaque shapeSafe tower : TSig.FunSym → Bool) (sinks : TSig.FunSym → List TSig.FunSym) :
    List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys =>
      clashGated N isOpaque shapeSafe tower sinks x y ||
        clashGatedList N isOpaque shapeSafe tower sinks xs ys
  | _, _ => false
end

section

variable {N : GTerm TSig → GTerm TSig} {isOpaque shapeSafe : TSig.FunSym → Bool}

/-- An atom normalizes to itself, so its top shape is `none`. -/
theorem topShape_atom (hN : GatedShape N isOpaque shapeSafe) {t : GTerm TSig}
    (ht : (match t with | .func _ _ => false | _ => true) = true) :
    Spine.topShape (N t) = none := by
  cases t with
  | metaVar e => exact e.elim
  | fresh n => rw [hN.fresh]; rfl
  | const s => rw [hN.const]; rfl
  | func _ _ => simp at ht

end

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (InTower InTowerS TowerLaw TowerTop TowerTopS towerAtom
  towerApart clashGated clashGatedList)
end GTerm

end Tamalean.Spec

namespace Tamalean.Engine

variable {TSig : GTermSignature}

namespace AC

/-- **The AC clash**: shape-safe everywhere (`topShape_acNorm`), argument-wise away
from the declared heads (`acNorm_func_id`), no towers. -/
def acClash (A : ACSpec TSig) : GTermPattern TSig → GTermPattern TSig → Bool :=
  GTermPattern.clashGated (acNorm A) (fun f => (A.declFor f).isNone) (fun _ => true)
    (fun _ => false) (fun _ => [])

end AC

end Tamalean.Engine
