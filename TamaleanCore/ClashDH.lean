import TamaleanCore.DeterminateMatch
import TamaleanCore.Clash

/-!
# `clash`, modulo the DH theory

`clash` is the checker's "these two patterns cannot denote the same term" test, and
`rawSources.complete` is proved *from* `clash_sound`.  So when the semantics move to
normalized terms, `clash` going wrong costs **soundness** — a missed producer makes a
refutation conclude `False` from an incomplete case split — not merely completeness.
That makes this the lemma to have before any of the wiring, and it is what this file is.

Of `clash`'s four disjuncts, two survive normalization untouched and two do not:

* **head differs**, **arity differs** — survive, because normalization cannot change
  either (`topShape_dhNorm`).  No gate needed.
* **`concrete` vs `concrete`** — does *not* survive: two syntactically distinct terms can
  be `E`-equal.  Repaired by comparing normal forms, which is decidable.
* **argument-wise** — does *not* survive at `exp`: equal towers need not have equal parts
  (`EqTheoryObstacles.decompose_unsound`).  Gated on `f ≠ exp`.

`clashDH_sound` is the result, in the same two-valuation form as `clash_sound` (in a
refutation the rule's action and the query are evaluated under different valuations, and
every surviving disjunct is valuation-independent).

The gate is conservative in the safe direction: `clashDH` returns `true` strictly less
often than `clash`, so it can only cause a plan to be rejected, never accepted.
-/

namespace TamaleanCore.DH

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

/-- The top constructor and its arity — all that `clash`'s head and arity disjuncts
look at. -/
def topShape (t : GTerm TSig) : Option (TSig.FunSym × Nat) :=
  match t with
  | .func f args => some (f, args.length)
  | _ => none

private theorem sortedInsert_cons (x : GTerm TSig) :
    ∀ (l : List (GTerm TSig)), ∃ y ys, sortedInsert x l = y :: ys
  | [] => ⟨x, [], rfl⟩
  | c :: cs => by
      rw [Insert.sortedInsert_cons]
      by_cases h : le x c
      · exact ⟨x, c :: cs, by rw [if_pos h]⟩
      · exact ⟨c, sortedInsert x cs, by rw [if_neg h]⟩

private theorem rebuild_cons_isFunc (exp : TSig.FunSym) :
    ∀ (l : List (GTerm TSig)) (base x : GTerm TSig),
      ∃ a b, rebuild exp base (x :: l) = GTerm.func exp [a, b]
  | [], base, x => ⟨base, x, rfl⟩
  | y :: ys, base, x => by
      rw [Spine.rebuild_cons]
      exact rebuild_cons_isFunc exp ys _ y

/-- **Normalization preserves the top shape.**  This is what keeps `clash`'s head and
arity disjuncts sound modulo the theory — and it is the reason the `f ≠ g` case needs no
gate, unlike the argument-wise case. -/
theorem topShape_dhNorm (exp : TSig.FunSym) (t : GTerm TSig) :
    topShape (dhNorm exp t) = topShape t := by
  cases t with
  | fresh n => rfl
  | const s => rfl
  | func f args =>
      by_cases hshape : f = exp ∧ args.length = 2
      · obtain ⟨hf, hlen⟩ := hshape
        match args, hlen with
        | [a, b], _ =>
            rw [dhNorm, Fix.dhNormList_eq]
            simp only [List.map_cons, List.map_nil]
            rw [hf, Fix.canonTop_exp]
            obtain ⟨y, ys, hy⟩ :=
              sortedInsert_cons (dhNorm exp b) (spineOf exp (dhNorm exp a)).2
            rw [hy]
            obtain ⟨u, v, huv⟩ :=
              rebuild_cons_isFunc exp ys (spineOf exp (dhNorm exp a)).1 y
            rw [huv]
            rfl
      · rw [dhNorm_func_id exp f args hshape]
        simp [topShape]


open GTermPattern in
mutual
/-- **`clash`, gated for the DH theory.**  Two of the four disjuncts do not survive
normalization and are repaired here:

* `concrete`/`concrete` compares **normal forms** — two syntactically distinct terms can
  be `E`-equal, so `t ≠ t'` is not enough;
* the **argument-wise** disjunct is dropped at `exp` — equal towers need not have equal
  parts (`EqTheoryObstacles.decompose_unsound`).

The head and arity disjuncts need no gate at all: `topShape_dhNorm` says normalization
cannot change either. -/
def clashDH (exp : TSig.FunSym) : GTermPattern TSig → GTermPattern TSig → Bool
  | .concrete t, .concrete t' => decide (dhNorm exp t ≠ dhNorm exp t')
  | .func f xs, .func g ys =>
      decide (f ≠ g) || decide (xs.length ≠ ys.length)
        || (decide (f ≠ exp) && clashDHList exp xs ys)
  | .concrete t, .func _ _ | .func _ _, .concrete t =>
      match t with | .func _ _ => false | _ => true
  | _, _ => false

def clashDHList (exp : TSig.FunSym) :
    List (GTermPattern TSig) → List (GTermPattern TSig) → Bool
  | x :: xs, y :: ys => clashDH exp x y || clashDHList exp xs ys
  | _, _ => false
end

private theorem topShape_ne_of_shape {exp : TSig.FunSym} {A B : GTerm TSig}
    (h : topShape A ≠ topShape B) : dhNorm exp A ≠ dhNorm exp B := by
  intro he
  exact h (by rw [← topShape_dhNorm exp A, ← topShape_dhNorm exp B, he])

open GTermPattern in
mutual
/-- **Soundness of the gated clash**, modulo the DH theory: as with `clash_sound`, the
two valuations may differ, because every surviving disjunct is valuation-independent. -/
theorem clashDH_sound (exp : TSig.FunSym) : ∀ {p q : GTermPattern TSig},
    clashDH exp p q = true →
    ∀ tv tv', dhNorm exp (p.eval tv) ≠ dhNorm exp (q.eval tv')
  | .concrete t, .concrete t', h, tv, tv' => by
      simp only [clashDH, decide_eq_true_eq] at h
      simpa using h
  | .func f xs, .func g ys, h, tv, tv' => by
      simp only [clashDH, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [eval_func]
      rcases h with (hfg | hlen) | ⟨hfe, hargs⟩
      · refine topShape_ne_of_shape (fun he => hfg ?_)
        simp only [topShape, Option.some.injEq, Prod.mk.injEq] at he
        exact he.1
      · refine topShape_ne_of_shape (fun he => hlen ?_)
        simp only [topShape, Option.some.injEq, Prod.mk.injEq, List.length_map] at he
        exact he.2
      · by_cases hfg : f = g
        · subst hfg
          have hshape : ¬ (f = exp ∧ (xs.map (eval · tv)).length = 2) := fun hc => hfe hc.1
          have hshape' : ¬ (f = exp ∧ (ys.map (eval · tv')).length = 2) := fun hc => hfe hc.1
          rw [dhNorm_func_id exp f _ hshape, dhNorm_func_id exp f _ hshape']
          intro he
          injection he with _ he
          exact clashDHList_sound exp hargs tv tv' he
        · refine topShape_ne_of_shape (fun he => hfg ?_)
          simp only [topShape, Option.some.injEq, Prod.mk.injEq] at he
          exact he.1
  | .metaVar _, _, h, _, _ => by simp [clashDH] at h
  | .concrete _, .metaVar _, h, _, _ => by simp [clashDH] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clashDH] at h
  | .concrete t, .func g ys, h, tv, tv' => by
      refine topShape_ne_of_shape ?_
      simp only [eval_concrete, eval_func]
      cases t with
      | fresh n => simp [topShape]
      | const s => simp [topShape]
      | func _ _ => simp [clashDH] at h
  | .func f xs, .concrete t, h, tv, tv' => by
      refine topShape_ne_of_shape ?_
      simp only [eval_concrete, eval_func]
      cases t with
      | fresh n => simp [topShape]
      | const s => simp [topShape]
      | func _ _ => simp [clashDH] at h

theorem clashDHList_sound (exp : TSig.FunSym) :
    ∀ {xs ys : List (GTermPattern TSig)}, clashDHList exp xs ys = true →
    ∀ tv tv', (xs.map (eval · tv)).map (dhNorm exp) ≠ (ys.map (eval · tv')).map (dhNorm exp)
  | x :: xs, y :: ys, h, tv, tv' => by
      simp only [clashDHList, Bool.or_eq_true] at h
      simp only [List.map_cons]
      rcases h with hxy | hxs
      · exact fun he => clashDH_sound exp hxy tv tv' (by injection he)
      · exact fun he => clashDHList_sound exp hxs tv tv' (by injection he)
  | [], _, h, _, _ => by simp [clashDHList] at h
  | _ :: _, [], h, _, _ => by simp [clashDHList] at h
end

end TamaleanCore.DH
