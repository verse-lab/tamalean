import Tamalean.Engine.Theory.Clash
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.ACNormalize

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

Pure AC (`AC.acNorm`) preserves the top shape at every head (`AC.topShape_acNorm`) but
is argument-wise only away from its declared heads (`AC.acNorm_func_id`): that is
`AC.acClash`.

The proofs about these definitions are in `ClashGatedSound.lean`.
-/

namespace Tamalean.Core

variable {TSig : GTermSignature}

namespace GTermPattern

/-- What `clashGated_sound` needs of a normalizer `N` and the two gates. -/
structure GatedShape (N : GTerm TSig → GTerm TSig)
    (isOpaque shapeSafe : TSig.FunSym → Bool) : Prop where
  fresh : ∀ n, N (.fresh n) = .fresh n
  const : ∀ s, N (.const s) = .const s
  shape : ∀ f, shapeSafe f = true → ∀ args,
    Spine.topShape (N (.func f args)) = some (f, args.length)
  argwise : ∀ f, isOpaque f = true → ∀ args, N (.func f args) = .func f (args.map N)
  opaque_shape : ∀ f, isOpaque f = true → shapeSafe f = true

mutual
/-- **`clash`, gated.**  Head/arity disjuncts fire only at `shapeSafe` heads; the
argument-wise disjunct only at `isOpaque` heads; two names clash where they differ. -/
def clashGated (N : GTerm TSig → GTerm TSig) (isOpaque shapeSafe : TSig.FunSym → Bool) :
    GTermPattern TSig → GTermPattern TSig → Bool
  | .fresh n, .fresh m => decide (n ≠ m)
  | .const s, .const s' => decide (s ≠ s')
  | .fresh _, .const _ | .const _, .fresh _ => true
  | .func f xs, .func g ys =>
      (shapeSafe f && shapeSafe g && (decide (f ≠ g) || decide (xs.length ≠ ys.length)))
        || (isOpaque f && decide (f = g) && clashGatedList N isOpaque shapeSafe xs ys)
  | .fresh _, .func g _ | .const _, .func g _ | .func g _, .fresh _ | .func g _, .const _ =>
      shapeSafe g
  | _, _ => false

def clashGatedList (N : GTerm TSig → GTerm TSig) (isOpaque shapeSafe : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys => clashGated N isOpaque shapeSafe x y || clashGatedList N isOpaque shapeSafe xs ys
  | _, _ => false
end

section

variable {N : GTerm TSig → GTerm TSig} {isOpaque shapeSafe : TSig.FunSym → Bool}

/-- An atom normalizes to itself, so its top shape is `none`. -/
theorem topShape_atom (hN : GatedShape N isOpaque shapeSafe) {t : GTerm TSig}
    (ht : (match t with | .func _ _ => false | _ => true) = true) :
    Spine.topShape (N t) = none := by
  cases t with
  | fresh n => rw [hN.fresh]; rfl
  | const s => rw [hN.const]; rfl
  | func _ _ => simp at ht

end

end GTermPattern

namespace AC

/-- **The AC clash**: shape-safe everywhere (`topShape_acNorm`), argument-wise away
from the declared heads (`acNorm_func_id`). -/
def acClash (A : ACSpec TSig) : GTermPattern TSig → GTermPattern TSig → Bool :=
  GTermPattern.clashGated (acNorm A) (fun f => (A.declFor f).isNone) (fun _ => true)

end AC

end Tamalean.Core
