module

public import Tamalean.Examples.HEncMonoid.Laws

/-!
# No ballot cancels a vote

The leaf of `vote_counted` (`Proofs.lean`) is an equation the search has no move for: a tally of
the ballot `henc(~v, pk(~s))` and any normal ciphertext `c`, `hdec(hadd(c, henc(~v, pk(~s))), ~s)`,
is `pzero`.  It has no solution: adding ciphertexts adds their plaintexts, and a sum of plaintexts
keeps every summand (`PerSymbol.xflat_nil_of_top_mulN`), `~v` among them.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine.Theories.Xor (xflat)
open GTermPattern (x y)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **No ballot cancels a vote**: a sum of a ciphertext `c` and a ballot of a fresh vote `v` under
`pk(s)` never decrypts under `s` to `pzero`. -/
theorem hdec_sum_ne_pzero {c v s : GTerm TSig} (hv : v.IsFresh) :
    (perSymbol S).top S.hdec [(perSymbol S).top S.hadd [c, .func S.henc [v, .func S.pk [s]]], s] ≠
      .func S.pzero [] := by
  have hg : (perSymbol S).lookup S.henc = some .kept := lookup_of_mem (by simp [perSymbol])
  have hh : (perSymbol S).lookup S.padd = some (.ac S.pzero none) :=
    lookup_of_mem (by simp [perSymbol])
  have hop : (perSymbol S).lookup S.hadd = some (.ac S.hunit (some (.hom S.henc S.padd))) :=
    lookup_of_mem (by simp [perSymbol])
  have hdec : (perSymbol S).lookup S.hdec =
      some (.root (.rules [(.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x)])) :=
    lookup_of_mem (by simp [perSymbol])
  -- `hadd` adds by the homomorphic merge, whose laws are the table's (`laws`)
  have htop : ∀ a b, (perSymbol S).top S.hadd [a, b] =
      (Merge.hom (perSymbol S).baseTop S.hunit S.henc S.padd).sum S.hadd S.hunit a b := top_ac hop
  have hM : MergeLaws (Merge.hom (perSymbol S).baseTop S.hunit S.henc S.padd) _ S.hadd S.hunit _ :=
    ((laws S).symbols _ _ hop).2.2.1
  have hd : S.hdec ≠ S.pzero := by
    intro h; have := S.distinct; simp [h] at this
  have hvx : xflat S.padd S.pzero v = [v] := by
    rcases v with e | n | _ | _
    · exact e.elim
    · exact ACU.xflat_atom (ACU.isAtom_fresh n)
    · exact hv.elim
    · exact hv.elim
  have hat : ∀ m k : GTerm TSig, ACU.IsAtom S.hadd S.hunit (.func S.henc [m, k]) :=
    fun _ _ => isAtom_of_lookup hop hg rfl (by simp)
  intro h
  rw [top_root hdec] at h
  rcases Option.getD_eq_iff.mp h with hr | ⟨-, h⟩
  · -- decrypted: the sum is a ciphertext of `pzero`
    obtain ⟨e, he, b, hb, hm⟩ := rewriteBy_some hr
    rw [List.mem_singleton] at he
    subst he
    have hev := (matchPat_sound _ _ [] b hb).2.2
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      GTerm.func.injEq, List.cons.injEq, true_and, and_true] at hev hm
    obtain ⟨hsum, hs⟩ := hev
    rw [← hm, hs] at hsum
    -- the sum's atoms are one ciphertext of `pzero`
    have hx := congrArg (xflat S.hadd S.hunit) hsum.symm
    rw [htop, xflat_sum hM, ACU.xflat_atom (hat _ _), ACU.xflat_atom (hat _ _), List.foldr_cons,
      List.foldr_nil] at hx
    have hp := List.perm_singleton.mp (hx ▸ Sorted.perm_insertAll_nil _).symm
    rcases ins_cases (.func S.henc [v, .func S.pk [s]]) (xflat S.hadd S.hunit c) with
      ⟨l₁, g, l₂, -, -, hm, hi⟩ | ⟨-, hi⟩
    · -- merged with a ciphertext `henc(m', k)` of `c`: its plaintext adds `v`
      obtain ⟨m', w, k, rfl, hf⟩ := hom_mergeable.mp hm
      rw [hi, hom_combine hg hh, Option.toList_some] at hp
      have hl := congrArg List.length hp
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      obtain rfl : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [List.nil_append, List.append_nil, List.cons.injEq, GTerm.func.injEq, true_and,
        and_true] at hp hf
      obtain ⟨rfl, -⟩ := hf
      have := (xflat_nil_of_top_mulN hh ((top_mulN hh _ _).trans hp.1)).2
      rw [hvx] at this
      cases this
    · -- appended: the ballot itself is the ciphertext of `pzero`
      rw [hi] at hp
      have hl := congrArg List.length hp
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      obtain hc : xflat S.hadd S.hunit c = [] := List.length_eq_zero_iff.mp (by omega)
      simp only [hc, List.nil_append, List.cons.injEq, GTerm.func.injEq, true_and, and_true] at hp
      subst hp
      exact hv
  · -- not decrypted: an application of `hdec`
    exact hd (GTerm.func.inj h).1

end Tamalean.Examples.HEncMonoid.HEnc
