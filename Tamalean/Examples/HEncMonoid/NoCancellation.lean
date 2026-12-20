module

public import Tamalean.Examples.HEncMonoid.Laws

/-!
# No ballot cancels a vote

The leaf of `vote_counted` (`Proofs.lean`) is an equation the search has no move for: a tally of
the ballot `henc(~v, pk(~s))` and any normal ciphertext `c`, `hdec(hadd(c, henc(~v, pk(~s))), ~s)`,
is `pzero`.  It has no solution: adding ciphertexts adds their plaintexts, and a sum of plaintexts
keeps every summand (`DHMonoid.xflat_mulN`), `~v` among them.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Sorted (insertAll)
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHMonoid (mulN)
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
  have hop : (perSymbol S).lookup S.hadd =
      some (.ac S.hunit (some (.linear S.henc 2 0 S.padd none))) :=
    lookup_of_mem (by simp [perSymbol])
  have hdec : (perSymbol S).lookup S.hdec =
      some (.root (.rules [(.func S.hdec [.func S.henc [x, .func S.pk [y]], y], x)])) :=
    lookup_of_mem (by simp [perSymbol])
  have hbg : ∀ args, (perSymbol S).baseTop S.henc args = .func S.henc args := fun args => by
    rw [baseTop_of_lookup hg]; rfl
  have hbh : ∀ a b, (perSymbol S).baseTop S.padd [a, b] = mulN S.padd S.pzero a b := fun a b => by
    rw [baseTop_of_lookup hh]; rfl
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
  -- `hadd` adds by the linear merge
  set M := Merge.linear (perSymbol S).baseTop S.hunit S.henc 2 0 S.padd none
  have htop : ∀ a b, (perSymbol S).top S.hadd [a, b] = M.sum S.hadd S.hunit a b := top_ac hop
  -- inserting an atom keeps a ciphertext under `pk(s)` whose plaintext has the atom `v`
  have hins : ∀ f L,
      (∃ m, .func S.henc [m, .func S.pk [s]] ∈ L ∧ v ∈ xflat S.padd S.pzero m) →
      ∃ m, .func S.henc [m, .func S.pk [s]] ∈ M.ins f L ∧ v ∈ xflat S.padd S.pzero m := by
    rintro f L ⟨m, hm, hvm⟩
    rcases ins_cases f L with ⟨l₁, g, l₂, rfl, -, hgf, hi⟩ | ⟨-, hi⟩
    · rw [hi]
      rcases List.mem_append.mp hm with hm | hm
      · exact ⟨m, by simp [hm], hvm⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · -- merged into it: its plaintext adds the other's
        obtain ⟨k, va, vb, ha, hb⟩ := linear_mergeable.mp hgf
        have hs : linSplit S.henc 2 0 none (.func S.henc [m, .func S.pk [s]]) =
            some ([.func S.pk [s]], m) := linSplit_func (k := [.func S.pk [s]]) (by decide) rfl
        rw [hs] at ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ha)
        have hr : linBuild (perSymbol S).baseTop S.hunit S.henc 0 [.func S.pk [s]]
            ((perSymbol S).baseTop S.padd [m, vb]) =
              some (.func S.henc [mulN S.padd S.pzero m vb, .func S.pk [s]]) :=
          linBuild_some.mpr ⟨by rw [hbg, hbh]; rfl, fun h => by cases (GTerm.func.inj h).2⟩
        rw [linear_combine hs hb, hr]
        refine ⟨mulN S.padd S.pzero m vb, by simp, ?_⟩
        rw [DHMonoid.xflat_mulN]
        exact (Sorted.perm_insertAll_nil _).mem_iff.mpr (List.mem_append_left _ hvm)
      · exact ⟨m, by simp [hm], hvm⟩
    · rw [hi]
      exact ⟨m, List.mem_append_left _ hm, hvm⟩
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
    -- the sum's atoms are that ciphertext alone, yet one of them has the plaintext atom `v`
    have hatoms : ∀ w ∈ insertAll
        ((xflat S.hadd S.hunit c ++ [GTerm.func S.henc [v, .func S.pk [s]]]).foldr M.ins []) [],
        ACU.IsAtom S.hadd S.hunit w := by
      intro w hw
      rcases Sorted.mem_insertAll.mp hw with hw | hw
      · refine forall_foldr_ins (M := M) (fun g f r _ _ hgf hr => ?_) (by simp) (fun t ht => ?_)
          w hw
        · obtain ⟨k, va, vb, ha, hb⟩ := linear_mergeable.mp hgf
          rw [linear_combine ha hb, linBuild_some, hbg] at hr
          exact hr.1 ▸ isAtom_of_lookup hop hg rfl argPut_ne_nil
        · rcases List.mem_append.mp ht with ht | ht
          · exact ACU.isAtom_of_mem_xflat ht
          · exact List.mem_singleton.mp ht ▸ hat _ _
      · simp at hw
    have hx := congrArg (xflat S.hadd S.hunit) hsum
    rw [htop, ACU.xflat_atom (hat _ _), Merge.sum, ACU.xflat_atom (hat _ _),
      ACU.xflat_encode hatoms] at hx
    have hfold : ∀ R : List (GTerm TSig), ∃ m, .func S.henc [m, .func S.pk [s]] ∈
        R.foldr M.ins [.func S.henc [v, .func S.pk [s]]] ∧ v ∈ xflat S.padd S.pzero m := by
      intro R
      induction R with
      | nil => exact ⟨v, by simp, by simp [hvx]⟩
      | cons f R ih => exact hins f _ ih
    obtain ⟨m, hm, hvm⟩ := hfold (xflat S.hadd S.hunit c)
    have hm' : .func S.henc [m, .func S.pk [s]] ∈
        insertAll ((xflat S.hadd S.hunit c ++ [GTerm.func S.henc [v, .func S.pk [s]]]).foldr
          M.ins []) [] := by
      rw [List.foldr_append]
      exact Sorted.mem_insertAll.mpr (Or.inl hm)
    rw [← hx, List.mem_singleton] at hm'
    obtain ⟨rfl, -⟩ := List.cons.inj (GTerm.func.inj hm').2
    rw [ACU.xflat_unit] at hvm
    cases hvm
  · -- not decrypted: an application of `hdec`
    exact hd (GTerm.func.inj h).1

end Tamalean.Examples.HEncMonoid.HEnc
