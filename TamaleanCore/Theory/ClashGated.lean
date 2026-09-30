import TamaleanCore.Theory.Clash
import TamaleanCore.Theory.Spine
import TamaleanCore.Theory.ACNormalizeSpec

/-!
# `clash`, gated by what a normalizer preserves

`clash` is the checker's "these two patterns cannot denote the same term" test, and
`rawSources.complete` is proved *from* its soundness — so modulo an equational theory,
where the semantics compare *normal forms*, a wrong `clash` costs soundness.

This file states the test once, for any normalizer `N`, parameterised by two per-symbol
flags that say which of `clash`'s disjuncts survive normalization at a head:

* `shapeSafe f` — normalizing an `f`-application keeps head `f` and its arity, so the
  **head** and **arity** disjuncts (and `concrete` atom vs `func`) are sound there;
* `isOpaque f` — normalization is **argument-wise** at `f`, so descending into the
  arguments is sound there.

The `concrete`/`concrete` disjunct compares normal forms, which is decidable.
`GatedShape` packages exactly the facts `clashGated_sound` needs about `N`.

Pure AC (`AC.acNorm`) preserves the top shape at every head (`AC.topShape_acNorm`) but
is argument-wise only away from its declared heads (`AC.acNorm_func_id`): that is
`AC.acClash`.  DH is its instance at `AC.towerSpec₁ exp` (`DH.clashDH`, in the separate
theory library — not imported here: the engine never imports a concrete theory).
-/

namespace TamaleanCore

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
argument-wise disjunct only at `isOpaque` heads; `concrete`/`concrete` compares normal
forms. -/
def clashGated (N : GTerm TSig → GTerm TSig) (isOpaque shapeSafe : TSig.FunSym → Bool) :
    GTermPattern TSig → GTermPattern TSig → Bool
  | .concrete t, .concrete t' => decide (N t ≠ N t')
  | .func f xs, .func g ys =>
      (shapeSafe f && shapeSafe g && (decide (f ≠ g) || decide (xs.length ≠ ys.length)))
        || (isOpaque f && decide (f = g) && clashGatedList N isOpaque shapeSafe xs ys)
  | .concrete t, .func g _ | .func g _, .concrete t =>
      shapeSafe g && (match t with | .func _ _ => false | _ => true)
  | _, _ => false

def clashGatedList (N : GTerm TSig → GTerm TSig) (isOpaque shapeSafe : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys => clashGated N isOpaque shapeSafe x y || clashGatedList N isOpaque shapeSafe xs ys
  | _, _ => false
end

section
variable {N : GTerm TSig → GTerm TSig} {isOpaque shapeSafe : TSig.FunSym → Bool}

private theorem ne_of_topShape_ne {A B : GTerm TSig}
    (h : Spine.topShape (N A) ≠ Spine.topShape (N B)) : N A ≠ N B :=
  fun he => h (by rw [he])

/-- An atom normalizes to itself, so its top shape is `none`. -/
private theorem topShape_atom (hN : GatedShape N isOpaque shapeSafe) {t : GTerm TSig}
    (ht : (match t with | .func _ _ => false | _ => true) = true) :
    Spine.topShape (N t) = none := by
  cases t with
  | fresh n => rw [hN.fresh]; rfl
  | const s => rw [hN.const]; rfl
  | func _ _ => simp at ht

mutual
/-- **Soundness of the gated clash**, in the two-valuation form of `clash_sound`. -/
theorem clashGated_sound (hN : GatedShape N isOpaque shapeSafe) : ∀ {p q : GTermPattern TSig},
    clashGated N isOpaque shapeSafe p q = true →
    ∀ tv tv', N (p.eval tv) ≠ N (q.eval tv')
  | .concrete t, .concrete t', h, tv, tv' => by
      simp only [clashGated, decide_eq_true_eq] at h
      simpa using h
  | .func f xs, .func g ys, h, tv, tv' => by
      simp only [clashGated, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [eval_func]
      rcases h with ⟨⟨hf, hg⟩, hfg | hlen⟩ | ⟨⟨hop, hfg⟩, hargs⟩
      · refine ne_of_topShape_ne (fun he => hfg ?_)
        rw [hN.shape f hf, hN.shape g hg] at he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        exact he.1
      · refine ne_of_topShape_ne (fun he => hlen ?_)
        rw [hN.shape f hf, hN.shape g hg] at he
        simp only [Option.some.injEq, Prod.mk.injEq, List.length_map] at he
        exact he.2
      · subst hfg
        rw [hN.argwise f hop, hN.argwise f hop]
        intro he
        injection he with _ he
        exact clashGatedList_sound hN hargs tv tv' he
  | .metaVar _, _, h, _, _ => by simp [clashGated] at h
  | .concrete _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .concrete t, .func g ys, h, tv, tv' => by
      simp only [clashGated, Bool.and_eq_true] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_concrete, eval_func]
      rw [topShape_atom hN h.2, hN.shape g h.1]
      simp
  | .func g xs, .concrete t, h, tv, tv' => by
      simp only [clashGated, Bool.and_eq_true] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_concrete, eval_func]
      rw [topShape_atom hN h.2, hN.shape g h.1]
      simp

theorem clashGatedList_sound (hN : GatedShape N isOpaque shapeSafe) :
    ∀ {xs ys : List (GTermPattern TSig)}, clashGatedList N isOpaque shapeSafe xs ys = true →
    ∀ tv tv', (xs.map (eval · tv)).map N ≠ (ys.map (eval · tv')).map N
  | x :: xs, y :: ys, h, tv, tv' => by
      simp only [clashGatedList, Bool.or_eq_true] at h
      simp only [List.map_cons]
      rcases h with hxy | hxs
      · exact fun he => clashGated_sound hN hxy tv tv' (by injection he)
      · exact fun he => clashGatedList_sound hN hxs tv tv' (by injection he)
  | [], _, h, _, _ => by simp [clashGatedList] at h
  | _ :: _, [], h, _, _ => by simp [clashGatedList] at h
end

end

end GTermPattern

namespace AC

/-- **The AC clash**: shape-safe everywhere (`topShape_acNorm`), argument-wise away
from the declared heads (`acNorm_func_id`). -/
def acClash (A : ACSpec TSig) : GTermPattern TSig → GTermPattern TSig → Bool :=
  GTermPattern.clashGated (acNorm A) (fun f => (A.declFor f).isNone) (fun _ => true)

theorem acGatedShape (A : ACSpec TSig) :
    GTermPattern.GatedShape (acNorm A) (fun f => (A.declFor f).isNone) (fun _ => true) where
  fresh _ := rfl
  const _ := rfl
  shape f _ args := by
    rw [topShape_acNorm]; rfl
  argwise f h args :=
    acNorm_func_id A f args (Or.inl (Option.isNone_iff_eq_none.mp h))
  opaque_shape _ _ := rfl

theorem acClash_sound (A : ACSpec TSig) {p q : GTermPattern TSig} :
    acClash A p q = true → ∀ tv tv', acNorm A (p.eval tv) ≠ acNorm A (q.eval tv') :=
  GTermPattern.clashGated_sound (acGatedShape A)

end AC

end TamaleanCore
