import Tamalean.Engine.Theory.ClashGated
import Tamalean.Core.Theory.ClashSound
import Tamalean.Core.Theory.ACNormalizeSpec

/-!
# The gated clash: the proofs

The soundness of `clash` gated by what a normalizer preserves.  The code they are about is in
`ClashGated.lean`.
-/

namespace Tamalean.Core

variable {TSig : GTermSignature}

namespace GTermPattern

section

variable {N : GTerm TSig → GTerm TSig} {isOpaque shapeSafe : TSig.FunSym → Bool}

private theorem ne_of_topShape_ne {A B : GTerm TSig}
    (h : Spine.topShape (N A) ≠ Spine.topShape (N B)) : N A ≠ N B :=
  fun he => h (by rw [he])

mutual
/-- **Soundness of the gated clash**, in the two-valuation form of `clash_sound`. -/
theorem clashGated_sound (hN : GatedShape N isOpaque shapeSafe) : ∀ {p q : GTermPattern TSig},
    clashGated N isOpaque shapeSafe p q = true →
    ∀ tv tv', N (p.eval tv) ≠ N (q.eval tv')
  | .fresh n, .fresh m, h, tv, tv' => by
      simp only [clashGated, decide_eq_true_eq] at h
      simpa [hN.fresh] using h
  | .const s, .const s', h, tv, tv' => by
      simp only [clashGated, decide_eq_true_eq] at h
      simpa [hN.const] using h
  | .fresh _, .const _, _, _, _ | .const _, .fresh _, _, _, _ => by simp [hN.fresh, hN.const]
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
  | .fresh _, .metaVar _, h, _, _ | .const _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .func _ _, .metaVar _, h, _, _ => by simp [clashGated] at h
  | .fresh n, .func g ys, h, tv, tv' => by
      simp only [clashGated] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_fresh, eval_func]
      rw [topShape_atom hN (t := .fresh n) rfl, hN.shape g h]
      simp
  | .const c, .func g ys, h, tv, tv' => by
      simp only [clashGated] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_const, eval_func]
      rw [topShape_atom hN (t := .const c) rfl, hN.shape g h]
      simp
  | .func g xs, .fresh n, h, tv, tv' => by
      simp only [clashGated] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_fresh, eval_func]
      rw [topShape_atom hN (t := .fresh n) rfl, hN.shape g h]
      simp
  | .func g xs, .const c, h, tv, tv' => by
      simp only [clashGated] at h
      refine ne_of_topShape_ne ?_
      simp only [eval_const, eval_func]
      rw [topShape_atom hN (t := .const c) rfl, hN.shape g h]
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

end Tamalean.Core
