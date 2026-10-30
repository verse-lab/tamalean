module

public import Tamalean.Engine.Theory.Spine
public import Tamalean.Core.Theory.NormalizationSpecSound
public import Tamalean.Core.Theory.SortedInsertSound

/-!
# The spine algebra

Everything one binary symbol's spine needs, generic in the symbol:

* the `spineOf`/`rebuild` algebra (`rebuild_spineOf`, `spineOf_rebuild`, `rebuild_inj`,
  the `not_expApp_*` shape facts);
* `eq_swap_last`, the reordering equation `swapEq f` — `f(f(b,x),y) = f(f(b,y),x)` — at
  arbitrary terms.

This was an earlier DH normalizer's spec, plus two shape lemmas from its determinate
matching: the development never used anything about DH beyond the name of its symbol, which
keeps its historical binder name `exp` here.
-/

@[expose] public section

namespace Tamalean.Core.Spine

open Tamalean.Core Tamalean.Core.Sorted

variable {TSig : GTermSignature}

/-- `t` is a two-argument application of `f` — exactly the shape `spineOf` looks
through. -/
def IsApp (f : TSig.FunSym) (t : GTerm TSig) : Prop := ∃ a b, t = .func f [a, b]

end Tamalean.Core.Spine

namespace Tamalean.Core.Spine

open Tamalean.Core Tamalean.Core.TermOrder Tamalean.Core.Sorted Tamalean.Core.Normalization

variable {TSig : GTermSignature}

/-! ## `rebuild` -/

@[simp] theorem rebuild_nil (exp : TSig.FunSym) (base : GTerm TSig) :
    rebuild exp base [] = base := rfl

theorem rebuild_append_one (exp : TSig.FunSym) (base a : GTerm TSig)
    (l : List (GTerm TSig)) :
    rebuild exp base (l ++ [a]) = .func exp [rebuild exp base l, a] := by
  simp [rebuild, List.foldl_append]

theorem rebuild_cons (exp : TSig.FunSym) (base e : GTerm TSig) (es : List (GTerm TSig)) :
    rebuild exp base (e :: es) = rebuild exp (.func exp [base, e]) es := rfl

/-! ## `spineOf` -/

theorem spineOf_exp (exp : TSig.FunSym) (b e : GTerm TSig) :
    spineOf exp (.func exp [b, e]) = ((spineOf exp b).1, (spineOf exp b).2 ++ [e]) := by
  simp [spineOf]

@[simp] theorem spineOf_fresh (exp : TSig.FunSym) (n : Nat) :
    spineOf exp (.fresh n) = (.fresh n, []) := rfl

@[simp] theorem spineOf_const (exp : TSig.FunSym) (s : String) :
    spineOf exp (.const s) = (.const s, []) := rfl

@[simp] theorem spineOf_nil (exp : TSig.FunSym) (f : TSig.FunSym) :
    spineOf exp (.func f []) = (.func f [], []) := rfl

@[simp] theorem spineOf_one (exp : TSig.FunSym) (f : TSig.FunSym) (x : GTerm TSig) :
    spineOf exp (.func f [x]) = (.func f [x], []) := rfl

@[simp] theorem spineOf_many (exp : TSig.FunSym) (f : TSig.FunSym)
    (x y z : GTerm TSig) (rest : List (GTerm TSig)) :
    spineOf exp (.func f (x :: y :: z :: rest)) = (.func f (x :: y :: z :: rest), []) := rfl

theorem spineOf_of_not_expApp (exp : TSig.FunSym) {t : GTerm TSig}
    (h : ¬ IsApp exp t) : spineOf exp t = (t, []) := by
  match t with
  | .fresh n => rfl
  | .const s => rfl
  | .func f [] => rfl
  | .func f [x] => rfl
  | .func f [b, e] =>
      by_cases hf : f = exp
      · exact absurd ⟨b, e, by rw [hf]⟩ h
      · simp [spineOf, hf]
  | .func f (x :: y :: z :: rest) => rfl

theorem spineOf_fst_not_expApp (exp : TSig.FunSym) (t : GTerm TSig) :
    ¬ IsApp exp (spineOf exp t).1 := by
  induction t using GTerm.inductionOn with
  | fresh n => rintro ⟨a, b, h⟩; simp at h
  | const s => rintro ⟨a, b, h⟩; simp at h
  | func f args ih =>
      rcases args with _ | ⟨b0, _ | ⟨e0, _ | ⟨x, rest⟩⟩⟩
      · rintro ⟨a, b, h⟩; simp at h
      · rintro ⟨a, b, h⟩; simp at h
      · by_cases hf : f = exp
        · subst hf
          have hb := ih b0 (by simp)
          rw [spineOf_exp]
          exact hb
        · rw [spineOf, ite_eq_right hf]
          rintro ⟨a, b, h⟩
          simp at h
          exact hf h.1
      · rintro ⟨a, b, h⟩; simp at h

theorem rebuild_spineOf (exp : TSig.FunSym) (t : GTerm TSig) :
    rebuild exp (spineOf exp t).1 (spineOf exp t).2 = t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      rcases args with _ | ⟨b0, _ | ⟨e0, _ | ⟨x, rest⟩⟩⟩
      · rfl
      · rfl
      · by_cases hf : f = exp
        · subst hf
          rw [spineOf_exp, rebuild_append_one, ih b0 (by simp)]
        · rw [spineOf, ite_eq_right hf]
          rfl
      · rfl

private theorem spineOf_rebuild_aux (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsApp exp base) :
    ∀ (r : List (GTerm TSig)), spineOf exp (rebuild exp base r.reverse) = (base, r.reverse) := by
  intro r
  induction r with
  | nil => simpa using spineOf_of_not_expApp exp h
  | cons a rs ih =>
      rw [List.reverse_cons, rebuild_append_one, spineOf_exp, ih]

theorem spineOf_rebuild (exp : TSig.FunSym) {base : GTerm TSig}
    (h : ¬ IsApp exp base) (l : List (GTerm TSig)) :
    spineOf exp (rebuild exp base l) = (base, l) := by
  have := spineOf_rebuild_aux exp h l.reverse
  rwa [List.reverse_reverse] at this

/-! ## Equational consequences -/

theorem eq_swap_last (exp : TSig.FunSym) (base a b : GTerm TSig) :
    EquationalEq (swapEq exp) (.func exp [.func exp [base, a], b])
      (.func exp [.func exp [base, b], a]) := by
  have hmem :
      ((GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩] : GTermPattern TSig),
       (GTermPattern.func exp
          [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩] : GTermPattern TSig))
        ∈ swapEq exp := by
    simp [swapEq]
  have h := EquationalEq.equation hmem
    (fun id => if id.val = 0 then base else if id.val = 1 then a else b)
  simpa using h

/-! ## Plumbing: the shapes that are not spine applications -/

theorem not_expApp_of_len {exp f : TSig.FunSym} {args : List (GTerm TSig)} (h : args.length ≠ 2) :
    ¬ IsApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact h (by rw [h2]; rfl)

theorem not_expApp_of_ne {exp f : TSig.FunSym} (hf : f ≠ exp) {args : List (GTerm TSig)} :
    ¬ IsApp exp (.func f args) := by
  rintro ⟨b, e, hb⟩
  injection hb with h1 h2
  exact hf h1

theorem not_expApp_fresh {exp : TSig.FunSym} (n : Nat) :
    ¬ IsApp exp (.fresh (TSig := TSig) n) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion rfl (heq_of_eq hb)

theorem not_expApp_const {exp : TSig.FunSym} (s : String) :
    ¬ IsApp exp (.const (TSig := TSig) s) := by
  rintro ⟨b, e, hb⟩; exact GTerm.noConfusion rfl (heq_of_eq hb)

/-- Right-to-left list recursor (`List.reverseRecOn` is not available at these imports). -/
theorem snocRec {α : Type _} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) : ∀ l, motive l := by
  intro l
  have key : ∀ r : List α, motive r.reverse := by
    intro r
    induction r with
    | nil => exact nil
    | cons a r ih => simpa [List.reverse_cons] using snoc r.reverse a ih
  simpa using key l.reverse

/-- Consequently `rebuild` is injective in its exponent list. -/
theorem rebuild_inj (exp : TSig.FunSym) {base : GTerm TSig} (h : ¬ IsApp exp base)
    {l m : List (GTerm TSig)} (heq : rebuild exp base l = rebuild exp base m) : l = m := by
  have h1 := congrArg (fun p => Prod.snd p) (heq ▸ (spineOf_rebuild exp h l))
  exact (by simpa [spineOf_rebuild exp h m] using h1 : m = l).symm

/-- The head shape that is not a spine application. -/
theorem not_expApp_func (exp f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = exp ∧ args.length = 2)) : ¬ IsApp exp (GTerm.func f args) := by
  by_cases hlen : args.length = 2
  · exact not_expApp_of_ne (fun hfe => h ⟨hfe, hlen⟩)
  · exact not_expApp_of_len hlen

end Tamalean.Core.Spine
