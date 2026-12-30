module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.SumVariants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.GroupMerge

/-!
# The laws of the table of a group with a merge

The table of a group with a linear merge into `g` (`SymbolNormalizer.groupTable?`) has the laws a
rewrite theory records it with, for every table with its laws (`LawfulSymbolNormalizer`):

* it covers every application: its last case keeps it, at its own arguments;
* a case that neither keeps the application nor may keep it rewrites it.  A normal sum is
  AC-canonical, so its last part is no sum (`group_last`), and its signed bag is good, so two
  atoms of one key are not its parts (`canon_gflatM`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.SymbolNormalizer (keyMetas linAtom mergeCases rootRewritable pv sumRight
  sumLeft linearCase groupKeep groupTable?)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig}

/-- What a table of a group with a merge is. -/
theorem groupTable?_spec {f i u : TSig.FunSym} {m : Option (MergeForm TSig)}
    {V : SymbolVariants TSig} (hV : groupTable? P f i u m = some V) :
    ∃ g n j h' ms, m = some (.linear g n j h' none) ∧ g ≠ i ∧
      mergeCases P f u m = some ms ∧
      V = { sym := f, arity := 2, cases := ms ++ [sumRight f, sumLeft f, groupKeep f] } ∧
      V.inTheory P.isOpaque = true := by
  unfold groupTable? at hV
  match m, hV with
  | some (.linear g n j h' none), hV =>
      simp only at hV
      split at hV
      · cases hV
      · next hgi =>
          cases hms : mergeCases P f u (some (.linear g n j h' none)) with
          | none => rw [hms] at hV; cases hV
          | some ms =>
              rw [hms] at hV
              simp only [Option.bind_some] at hV
              split at hV
              · next hin => cases hV; exact ⟨g, n, j, h', ms, rfl, by simpa using hgi, rfl, rfl, hin⟩
              · cases hV

/-- **The covering law** of the table of a group with a merge, in every closed set of normal
forms: the case that keeps the application covers it. -/
theorem groupTable_coverIn (inTh : TSig.FunSym → Bool) {f i u : TSig.FunSym}
    {m : Option (MergeForm TSig)} {V : SymbolVariants TSig} (hV : groupTable? P f i u m = some V) :
    V.CoverIn (norm P.top) inTh := by
  obtain ⟨-, -, -, -, ms, -, -, -, rfl, -⟩ := groupTable?_spec hV
  intro Q hQ args hlen hargs
  match args, hlen with
  | [a, b], _ =>
  have qa : Q a := hargs a (by simp)
  have qb : Q b := hargs b (by simp)
  refine ⟨groupKeep f, by simp, caseVals [a, b] a, fun x _ => caseVals_mem (by simp [qa, qb]) qa x,
    ?_, by simp [groupKeep], by simp [groupKeep], ?_⟩
  · simp [groupKeep, caseVals, hQ.normal a qa, hQ.normal b qb]
  · simp [groupKeep, caseVals]

variable {E rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules) (ht : TopCanon P.top)
  {f i u : TSig.FunSym} {m : Option (MergeForm TSig)} (hl : P.lookup f = some (.group i u m))

include h hl in
/-- **The last part of a normal sum at a group is no sum**: normal forms are AC-canonical. -/
theorem group_last {a b : GTerm TSig} (hc : Canon P.top (.func f [a, b])) : ¬ Spine.IsApp f b := by
  obtain ⟨hli, -, -, hM, hN⟩ := h.symbols f _ hl
  have hac := acCanon_mulM _ _ (top_groupM hl) (top_inverseM hli hl) hM hN _ hc
  have hd : (AC.acSpec₁ f).declFor f = some ⟨f⟩ := by simp [AC.declFor_acSpec₁]
  refine ((AC.canon_bag_ac _ hd _ hac).2 b ?_).2
  simp [AC.bag, Spine.spineOf]

include h ht hl in
/-- **The rewriting law** of the table of a group with a merge: a sum is not the last part of a
normal sum (`group_last`), and two atoms of one key are not two of its parts. -/
theorem groupTable_rewrites {V : SymbolVariants TSig} (hV : groupTable? P f i u m = some V) :
    V.Rewrites (norm P.top) := by
  obtain ⟨g, n, j, h', ms, rfl, hgi, hms, rfl, -⟩ := groupTable?_spec hV
  obtain ⟨hgf, -, hin, -, -, ms', hone, rfl⟩ := mergeCases_linear hms
  simp only [Engine.SymbolNormalizer.oneCases, Option.some.injEq] at hone
  subst hone
  have cn : ∀ t, Canon P.top (norm P.top t) := canon_norm ht
  intro c hc hk hmk σ hroot
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · -- two atoms of one key
    obtain ⟨hli, -, -, hM, hN⟩ := h.symbols f _ hl
    have hnorm : ∀ v, v = 0 ∨ v = 1 → norm P.top ((linAtom g n j (pv v)).eval σ) =
        .func g (argPut j (norm P.top (σ ⟨v⟩))
          ((keyMetas n).map fun p => norm P.top (p.eval σ))) := by
      intro v hv
      have hmem : linAtom g n j (pv v) ∈ (P.linearCase g n j h').args := by
        rcases hv with rfl | rfl <;> simp [linearCase]
      cases hg : rootRewritable P (linAtom g n j (pv v)) with
      | true =>
          have hr := hroot _ hmem (List.mem_filter.mpr ⟨hmem, hg⟩)
          simp only [Variant.RootNormal, linAtom] at hr
          rw [linAtom, hr, argPut_map]
          rfl
      | false =>
          simp only [rootRewritable, linAtom, Bool.not_eq_false'] at hg
          rw [linAtom, GTermPattern.eval_func, norm_func, top_of_kept_or_opaque hg, argPut_map]
          simp only [argPut_map, List.map_map]
          rfl
    have hK :
        ((keyMetas (TSig := TSig) n).map fun p => norm P.top (p.eval σ)).length + 1 = n := by
      simp [keyMetas]; omega
    have hs : ∀ v, v = 0 ∨ v = 1 → linSplit g n j none (norm P.top ((linAtom g n j (pv v)).eval σ))
        = some ((keyMetas n).map fun p => norm P.top (p.eval σ), norm P.top (σ ⟨v⟩)) := by
      intro v hv
      rw [hnorm v hv]
      exact linSplit_func hin hK
    have hA := isGAtom_of_linSplit (u := u) hgf hgi (hs 0 (.inl rfl))
    have hB := isGAtom_of_linSplit (u := u) hgf hgi (hs 1 (.inr rfl))
    simp only [linearCase, List.map_cons, List.map_nil]
    intro he
    have hcf := he ▸ cn (.func f [norm P.top ((linAtom g n j (pv 0)).eval σ),
      norm P.top ((linAtom g n j (pv 1)).eval σ)])
    obtain ⟨-, -, hgood, -⟩ :=
      canon_gflatM _ _ (top_groupM hl) (top_inverseM hli hl) hM hN _ hcf
    rw [DHGroup.gflat_mult, DHGroup.gflat_atom hA, DHGroup.gflat_atom hB] at hgood
    refine List.pairwise_pair.mp hgood.1 ⟨(keyMetas n).map fun p => norm P.top (p.eval σ), ?_, ?_⟩
      <;> simp only [hnorm 0 (.inl rfl), hnorm 1 (.inr rfl), acMerge, Option.map_some,
        Option.getD_some, MergeForm.toMerge, Merge.linear, linSplit_func hin hK]
  · -- a sum on the right
    have hr := hroot (.func f [pv 1, pv 2]) (by simp [sumRight]) (by simp [sumRight])
    simp only [Variant.RootNormal] at hr
    simp only [sumRight, List.map_cons, List.map_nil]
    rw [hr]
    intro he
    exact group_last h hl (he ▸ cn _) ⟨_, _, rfl⟩
  · simp [sumLeft] at hmk
  · simp [groupKeep] at hmk

end Tamalean.Metatheory.Theories.SymbolNormalizer
