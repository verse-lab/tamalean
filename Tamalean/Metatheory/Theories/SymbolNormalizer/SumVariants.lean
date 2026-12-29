module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Variants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Sum
public import Tamalean.Metatheory.Theories.SymbolNormalizer.LinearSplit

/-!
# The laws of the tables of a table's sums

The table of a sum at an associative and commutative symbol `f` with unit `u`
(`SymbolNormalizer.acTable?`) has the laws a rewrite theory records it with, for every table with
its laws (`LawfulSymbolNormalizer`).  A normal sum is its atoms, sorted and nested to the left, so
on normal arguments `x`, `y` one case holds:

* the unit on either side, where the sum is the other side (`sum_unit`);
* `y` a sum `f(y₁, y₂)`, where `f(x, y)` and `f(f(x, y₁), y₂)` have one normal form (`sum_comm`,
  `sum_swap`), and likewise `x` a sum, its last part moved out;
* two atoms that merge, whose sum is their merge (`sum_pair`): the unit where equal atoms cancel,
  `g` at the key and `h` of the two values for a linear merge;
* two atoms that do not merge, whose sum is the two in one order or the other (`sum_atoms`).

The rewriting law holds of the cases that neither keep the application nor may keep it
(`Variant.mayKeep`): the unit is never a part of a normal sum, its last part is an atom
(`canon_last`), and two of its atoms never merge.

A sum that never cancels has a second table, for sort conditions (`SymbolNormalizer.sortTable?`):
without a merge, or with a linear merge into a kept symbol `g`, every merge yields an application of
`g`, so past the unit on either side the sum is an irreducible sum or an application of `g`
(`sortTable_coverIn`), never a name.

With the tables of rules at the root (`Variants.lean`), every table of `SymbolNormalizer.variants`
has the laws (`variants_sound`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode zeroT)
open Tamalean.Engine.SymbolNormalizer (rootRewritable keyMetas linAtom baseAgrees mergeCases
  sumCases acTable? pv unitRight unitLeft sumRight sumLeft inOrder swapped cancelCase linearCase
  rootTable? sortTable? sumNormal sumMerged mergedMetas)

variable {TSig : GTermSignature}

/-! ## Two atoms, and the last part of a sum -/

/-- **Two atoms that do not merge add up to the two**, in one order or the other. -/
theorem sum_atoms {M : Merge TSig} {op u : TSig.FunSym} {a b : GTerm TSig}
    (ha : ACU.IsAtom op u a) (hb : ACU.IsAtom op u b) (hm : M.mergeable b a = false) :
    M.sum op u a b = .func op [a, b] ∨ M.sum op u a b = .func op [b, a] := by
  unfold Merge.sum
  rw [ACU.xflat_atom ha, ACU.xflat_atom hb]
  simp only [List.singleton_append, List.foldr_cons, List.foldr_nil, Merge.ins, hm,
    Bool.false_eq_true, ite_false, insertAll, sortedInsert]
  split <;> simp [encode, Spine.rebuild]

section Canonical

variable {nm : NormConstructor TSig} {M : Merge TSig} {E : Equations TSig} {op u : TSig.FunSym}
  {inT : TSig.FunSym → Bool} (hop : ∀ a b, nm op [a, b] = M.sum op u a b)
  (hM : MergeLaws M E op u inT (CanonAtom nm op u))

include hop hM in
/-- **The last part of a normal sum is an atom.** -/
theorem canon_last {a b : GTerm TSig} (h : Canon nm (.func op [a, b])) : ACU.IsAtom op u b := by
  have he := encode_xflat hop hM _ h
  have hat : ∀ v ∈ xflat op u (.func op [a, b]), ACU.IsAtom op u v :=
    fun v hv => ACU.isAtom_of_mem_xflat hv
  generalize hL : xflat op u (.func op [a, b]) = L at he hat
  match L, List.eq_nil_or_concat L with
  | _, .inl rfl => simp [encode, zeroT] at he
  | _, .inr ⟨cs, z, rfl⟩ =>
      rw [List.concat_eq_append] at he hat
      cases cs with
      | nil =>
          have hz := hat z (by simp)
          simp only [List.nil_append, encode, Spine.rebuild] at he
          exact absurd ⟨a, b, he⟩ hz.1
      | cons c cs =>
          simp only [List.cons_append, encode] at he
          rw [Spine.rebuild_append_one] at he
          obtain ⟨-, hargs⟩ := GTerm.func.inj he
          simp only [List.cons.injEq, and_true] at hargs
          rw [← hargs.2]
          exact hat z (by simp)

include hop hM in
/-- **Two atoms of a normal sum do not merge.** -/
theorem canon_not_mergeable {a b : GTerm TSig} (h : Canon nm (.func op [a, b]))
    (ha : ACU.IsAtom op u a) (hb : ACU.IsAtom op u b) : ¬ Mergeable M a b := by
  have hn := (canon_xflat hop hM _ h).2.2
  rw [ACU.xflat_app, ACU.xflat_atom ha, ACU.xflat_atom hb] at hn
  simpa [NoMerge] using hn

end Canonical

/-! ## The table's laws -/

/-- The values of a case's metavariables `?0, ?1, …` from a list, `d` past its end. -/
def caseVals (l : List (GTerm TSig)) (d : GTerm TSig) : TermValuation TSig :=
  fun x => l.getD x.val d

theorem caseVals_mem {Q : GTerm TSig → Prop} {l : List (GTerm TSig)} {d : GTerm TSig}
    (hl : ∀ v ∈ l, Q v) (hd : Q d) (x : TermMetaId) : Q (caseVals l d x) := by
  unfold caseVals
  by_cases hx : x.val < l.length
  · rw [getD_of_lt _ hx]; exact hl _ (List.getElem_mem hx)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hd

/-- The key metavariables at the values of a key after two values. -/
theorem keyMetas_eval (x y d : GTerm TSig) (k : List (GTerm TSig)) :
    (keyMetas (TSig := TSig) (k.length + 1)).map (GTerm.eval · (caseVals (x :: y :: k) d)) = k := by
  apply List.ext_getElem (by simp [keyMetas])
  intro j h₁ h₂
  simp [keyMetas, caseVals, List.getElem?_eq_getElem h₂]

/-- The metavariables of an atom of the merge's symbol at the values of its arguments. -/
theorem mergedMetas_eval (x y d : GTerm TSig) (xs : List (GTerm TSig)) :
    (mergedMetas (TSig := TSig) xs.length).map (GTerm.eval · (caseVals (x :: y :: xs) d)) = xs := by
  apply List.ext_getElem (by simp [mergedMetas])
  intro j h₁ h₂
  simp [mergedMetas, caseVals, List.getElem?_eq_getElem h₂]

/-- A comb over an application of its symbol is one. -/
theorem rebuild_binApp {op : TSig.FunSym} : ∀ (zs : List (GTerm TSig)) (x y : GTerm TSig),
    ∃ c d, Spine.rebuild op (.func op [x, y]) zs = .func op [c, d]
  | [], x, y => ⟨x, y, rfl⟩
  | z :: zs, x, y => rebuild_binApp zs (.func op [x, y]) z

variable {P : SymbolNormalizer TSig}

/-- A kept symbol's entry. -/
theorem lookup_of_keepsArgs {g : TSig.FunSym} (hg : P.keepsArgs g = true) :
    P.lookup g = some .kept := by
  obtain ⟨⟨g', k⟩, hm, he⟩ := List.any_eq_true.mp hg
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨rfl, hk⟩ := he
  cases k <;> simp at hk
  exact lookup_of_mem hm

/-- **A linear merge into a kept symbol never cancels**: it yields an application of the symbol,
at its number of arguments. -/
theorem linear_kept_combine {u g h' : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}
    (hg : P.keepsArgs g = true) {x y : GTerm TSig}
    (hm : Mergeable (acMerge P u (some (.linear g n i h' one))) x y) :
    ∃ r, (acMerge P u (some (.linear g n i h' one))).combine x y = some r ∧
      ∃ xs, r = .func g xs ∧ xs.length = n := by
  obtain ⟨k, hkx, hky⟩ := hm
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
    Merge.linear] at hkx hky ⊢
  obtain ⟨⟨kx, vx⟩, hsx, rfl⟩ := Option.map_eq_some_iff.mp hkx
  obtain ⟨⟨ky, vy⟩, hsy, -⟩ := Option.map_eq_some_iff.mp hky
  have hlen : kx.length + 1 = n := by
    rcases linSplit_cases hsx with ⟨-, h⟩ | ⟨rfl, rfl, -⟩
    · exact h
    · rfl
  have hb : ∀ args, P.baseTop g args = .func g args := fun args => by
    rw [baseTop_of_lookup (lookup_of_keepsArgs hg)]; rfl
  simp only [hsx, hsy, linBuild, hb]
  rw [ite_eq_right fun he => argPut_ne_nil (GTerm.func.inj he).2]
  exact ⟨_, rfl, _, rfl, by rw [length_argPut, hlen]⟩

/-- `top` and `baseTop` agree where `baseAgrees` says so. -/
theorem top_eq_baseTop {g : TSig.FunSym} (hg : baseAgrees P g = true) (args : List (GTerm TSig)) :
    P.top g args = P.baseTop g args := by
  unfold baseAgrees at hg
  cases hl : P.lookup g with
  | none =>
      unfold SymbolNormalizer.top SymbolNormalizer.baseTop
      rw [hl]
  | some k =>
      rw [hl] at hg
      rw [top_of_lookup hl, baseTop_of_lookup hl]
      cases k with
      | ac u' m' =>
          cases m' with
          | none => rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl
          | some _ => simp at hg
      | group i' u' m' =>
          cases m' with
          | none => rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl
          | some _ => simp at hg
      | inverse => simp at hg
      | _ => rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

variable {E rules : Equations TSig} (h : LawfulSymbolNormalizer P E rules) (ht : TopCanon P.top)
  {f u : TSig.FunSym} {m : Option (MergeForm TSig)} (hl : P.lookup f = some (.ac u m))

include h hl in
theorem ac_unit : P.top u [] = .func u [] := (h.symbols f _ hl).1.1

include h hl in
theorem ac_mergeLaws : MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u) :=
  (h.symbols f _ hl).2.2

include h hl in
theorem norm_unit : norm P.top (.func u [] : GTerm TSig) = .func u [] := by
  rw [norm_func]; exact ac_unit h hl

include hl in
/-- On normal arguments, the application normalizes to the sum. -/
theorem norm_sum {a b : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b) :
    norm P.top (.func f [a, b]) = (acMerge P u m).sum f u a b := by
  rw [norm_func]
  simp only [List.map_cons, List.map_nil, canon_norm_eq ha, canon_norm_eq hb]
  exact top_ac hl a b

include h hl in
/-- The sum is associative on normal terms. -/
theorem sum_assoc {a b c : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b)
    (hc : Canon P.top c) :
    (acMerge P u m).sum f u a ((acMerge P u m).sum f u b c) =
      (acMerge P u m).sum f u ((acMerge P u m).sum f u a b) c := by
  have hop := top_ac hl (P := P)
  have hM := ac_mergeLaws h hl
  have qa := canonAtom_xflat hop hM ha
  have qb := canonAtom_xflat hop hM hb
  have qc := canonAtom_xflat hop hM hc
  have qbc := canonAtom_xflat hop hM (canon_sum hop (ac_unit h hl) hM hb hc)
  rw [sum_comm hM qa qbc, sum_swap hM qb qc qa, sum_comm hM qb qa]

/-- What a table of a sum is. -/
theorem acTable?_spec {V : SymbolVariants TSig} (hV : acTable? P f u m = some V) :
    ∃ ms, mergeCases P f u m = some ms ∧
      V = { sym := f, arity := 2, cases := sumCases f u ++ ms } ∧ V.inTheory P.isOpaque = true := by
  unfold acTable? at hV
  cases hms : mergeCases P f u m with
  | none => rw [hms] at hV; cases hV
  | some ms =>
      rw [hms] at hV
      simp only [Option.bind_some] at hV
      split at hV
      · next hin => cases hV; exact ⟨ms, rfl, rfl, hin⟩
      · cases hV

theorem mergeCases_linear {g h' : TSig.FunSym} {n i : Nat} {ms : List (Variant TSig)}
    (hms : mergeCases P f u (some (.linear g n i h' none)) = some ms) :
    g ≠ f ∧ g ≠ u ∧ i < n ∧ baseAgrees P g = true ∧ baseAgrees P h' = true ∧
      ms = [linearCase P g n i h'] := by
  simp only [mergeCases] at hms
  split at hms
  · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hc
      cases hms
      exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, rfl⟩
  · cases hms

theorem ne_binApp_left {g : TSig.FunSym} {x y : GTerm TSig} : x ≠ .func g [x, y] := by
  intro he
  have := congrArg sizeOf he
  simp at this
  omega

theorem ne_binApp_right {g : TSig.FunSym} {x y : GTerm TSig} : y ≠ .func g [x, y] := by
  intro he
  have := congrArg sizeOf he
  simp at this
  omega

theorem subterm_arg {g : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (ha : a ∈ args) : a.IsSubterm (.func g args) :=
  .func ha (.refl _)

include h ht hl in
/-- **The covering law** of the table of a sum, in every closed set of normal forms. -/
theorem acTable_coverIn (inTh : TSig.FunSym → Bool) {V : SymbolVariants TSig}
    (hV : acTable? P f u m = some V) : V.CoverIn (norm P.top) inTh := by
  obtain ⟨ms, hms, rfl, -⟩ := acTable?_spec hV
  intro Q hQ args hlen hargs
  have hop := top_ac hl (P := P)
  have hM := ac_mergeLaws h hl
  have hcanon : ∀ t, Q t → Canon P.top t := fun t ht' =>
    (isNormalized_iff_canon ht t).mp (hQ.normal t ht')
  match args, hlen with
  | [a, b], _ =>
  have qa : Q a := hargs a (by simp)
  have qb : Q b := hargs b (by simp)
  have ca := hcanon a qa
  have cb := hcanon b qb
  have hsum : norm P.top (.func f [a, b]) = (acMerge P u m).sum f u a b := norm_sum hl ca cb
  have pick : ∀ c ∈ sumCases f u ++ ms, ∀ l : List (GTerm TSig), (∀ v ∈ l, Q v) →
      c.Matches (norm P.top) f [a, b] (caseVals l a) →
      ∃ c ∈ sumCases f u ++ ms, ∃ σ, (∀ x ∈ c.metas, Q (σ x)) ∧
        c.Matches (norm P.top) f [a, b] σ :=
    fun c hc l hl' hmt => ⟨c, hc, caseVals l a, fun x _ => caseVals_mem hl' qa x, hmt⟩
  show ∃ c ∈ sumCases f u ++ ms, ∃ σ, (∀ x ∈ c.metas, Q (σ x)) ∧
    c.Matches (norm P.top) f [a, b] σ
  by_cases hbu : b = .func u []
  · -- the unit on the right
    subst hbu
    refine pick (unitRight u) (List.mem_append_left _ (by simp [sumCases])) [a] (by simpa using qa)
      ⟨?_, by simp [unitRight], by simp [unitRight], ?_⟩
    · simp [unitRight, caseVals, canon_norm_eq ca, norm_unit h hl]
    · rw [hsum, sum_unit hop hM ca]
      simp [unitRight, caseVals, canon_norm_eq ca]
  by_cases hau : a = .func u []
  · -- the unit on the left
    subst hau
    refine pick (unitLeft u) (List.mem_append_left _ (by simp [sumCases])) [b] (by simpa using qb)
      ⟨?_, by simp [unitLeft], by simp [unitLeft], ?_⟩
    · simp [unitLeft, caseVals, canon_norm_eq cb, norm_unit h hl]
    · rw [hsum, sum_comm hM (by simp [ACU.xflat_unit]) (canonAtom_xflat hop hM cb),
        sum_unit hop hM cb]
      simp [unitLeft, caseVals, canon_norm_eq cb]
  by_cases hbs : Spine.IsApp f b
  · -- a sum on the right
    obtain ⟨b₁, b₂, rfl⟩ := hbs
    have cb₁ := canon_args cb b₁ (by simp)
    have cb₂ := canon_args cb b₂ (by simp)
    have qb₁ := hQ.sub _ b₁ qb (subterm_arg (by simp))
    have qb₂ := hQ.sub _ b₂ qb (subterm_arg (by simp))
    refine pick (sumRight f) (List.mem_append_left _ (by simp [sumCases])) [a, b₁, b₂]
      (by simp [qa, qb₁, qb₂]) ⟨?_, by simp [sumRight], ?_, ?_⟩
    · simp [sumRight, caseVals, canon_norm_eq ca, canon_norm_eq cb]
    · intro p hp
      simp only [sumRight, List.mem_singleton] at hp
      subst hp
      simp [caseVals, canon_norm_eq cb]
    · rw [hsum]
      conv_lhs => rw [eq_sum_of_canon hop cb]
      rw [sum_assoc h hl ca cb₁ cb₂]
      simp only [sumRight, GTermPattern.eval_func, caseVals, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar, List.getD_cons_zero, List.getD_cons_succ]
      rw [norm_func]
      simp only [List.map_cons, List.map_nil, norm_sum hl ca cb₁, canon_norm_eq cb₂]
      exact (hop _ _).symm
  by_cases has : Spine.IsApp f a
  · -- a sum on the left
    obtain ⟨a₁, a₂, rfl⟩ := has
    have ca₁ := canon_args ca a₁ (by simp)
    have ca₂ := canon_args ca a₂ (by simp)
    have qa₁ := hQ.sub _ a₁ qa (subterm_arg (by simp))
    have qa₂ := hQ.sub _ a₂ qa (subterm_arg (by simp))
    refine pick (sumLeft f) (List.mem_append_left _ (by simp [sumCases])) [a₁, a₂, b]
      (by simp [qa₁, qa₂, qb]) ⟨?_, by simp [sumLeft], ?_, ?_⟩
    · simp [sumLeft, caseVals, canon_norm_eq ca, canon_norm_eq cb]
    · intro p hp
      simp only [sumLeft, List.mem_singleton] at hp
      subst hp
      simp [caseVals, canon_norm_eq ca]
    · rw [hsum]
      conv_lhs => rw [eq_sum_of_canon hop ca]
      have qa₁' := canonAtom_xflat hop hM ca₁
      have qa₂' := canonAtom_xflat hop hM ca₂
      have qb' := canonAtom_xflat hop hM cb
      rw [sum_swap hM qa₁' qa₂' qb']
      simp only [sumLeft, GTermPattern.eval_func, caseVals, List.map_cons, List.map_nil,
        GTermPattern.eval_metaVar, List.getD_cons_zero, List.getD_cons_succ]
      rw [norm_func]
      simp only [List.map_cons, List.map_nil, norm_sum hl ca₁ cb, canon_norm_eq ca₂]
      exact (hop _ _).symm
  -- two atoms
  have haA : ACU.IsAtom f u a := ⟨has, hau⟩
  have hbA : ACU.IsAtom f u b := ⟨hbs, hbu⟩
  have qa' := canonAtom_xflat hop hM ca
  have qb' := canonAtom_xflat hop hM cb
  cases hmg : (acMerge P u m).mergeable b a with
  | false =>
      rcases sum_atoms haA hbA hmg with hs | hs
      · refine pick (inOrder f) (List.mem_append_left _ (by simp [sumCases])) [a, b]
          (by simp [qa, qb]) ⟨?_, by simp [inOrder], ?_, rfl⟩
        · simp [inOrder, caseVals, canon_norm_eq ca, canon_norm_eq cb]
        · intro p hp
          simp only [inOrder, List.mem_singleton] at hp
          subst hp
          simpa [caseVals] using hsum.trans hs
      · have hsw : norm P.top (.func f [b, a]) = .func f [b, a] := by
          rw [norm_sum hl cb ca, sum_comm hM qb' qa', hs]
        refine pick (swapped f) (List.mem_append_left _ (by simp [sumCases])) [a, b]
          (by simp [qa, qb]) ⟨?_, by simp [swapped], ?_, ?_⟩
        · simp [swapped, caseVals, canon_norm_eq ca, canon_norm_eq cb]
        · intro p hp
          simp only [swapped, List.mem_singleton] at hp
          subst hp
          simpa [caseVals] using hsw
        · simpa [swapped, caseVals, hsw] using hsum.trans hs
  | true =>
      have hmg' : Mergeable (acMerge P u m) b a := mergeable_iff.mp hmg
      have hpair := sum_pair haA hbA hmg'
      match m, hms, hmg', hpair, hsum with
      | none, _, hmg', _, _ => exact absurd hmg' (not_mergeable_noKeys b a)
      | some .cancel, hms, hmg', hpair, hsum =>
          have hab : b = a := by
            obtain ⟨k, h₁, h₂⟩ := hmg'
            simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
              Merge.cancel, Option.some.injEq] at h₁ h₂
            exact List.singleton_injective (h₁.trans h₂.symm)
          subst hab
          simp only [mergeCases, Option.some.injEq] at hms
          subst hms
          refine pick (cancelCase u) (List.mem_append_right _ (by simp)) [b] (by simpa using qb)
            ⟨?_, by simp [cancelCase], by simp [cancelCase], ?_⟩
          · simp [cancelCase, caseVals, canon_norm_eq cb]
          · rw [hsum, hpair]
            simp [cancelCase, acMerge, MergeForm.toMerge, Merge.cancel, norm_unit h hl]
      | some (.linear g n i h' none), hms, hmg', hpair, hsum =>
          obtain ⟨hgf, hgu, hin, hbg, hbh, rfl⟩ := mergeCases_linear hms
          obtain ⟨k, hkb, hka⟩ := hmg'
          simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
            Merge.linear] at hkb hka
          obtain ⟨⟨kb, vb⟩, hsb, hkb'⟩ := Option.map_eq_some_iff.mp hkb
          obtain ⟨⟨ka, va⟩, hsa, hka'⟩ := Option.map_eq_some_iff.mp hka
          simp only at hkb' hka'
          subst hkb'
          obtain rfl := hka'.symm
          obtain ⟨rfl, hlen⟩ := (linSplit_cases hsa).resolve_right (by simp)
          obtain ⟨rfl, -⟩ := (linSplit_cases hsb).resolve_right (by simp)
          have hsub : ∀ w, w = va ∨ w ∈ kb → Q w := by
            intro w hw
            exact hQ.sub _ _ qa (subterm_arg (mem_argPut.mpr hw))
          have hsubb : Q vb := hQ.sub _ _ qb (subterm_arg (mem_argPut.mpr (.inl rfl)))
          have cva := hcanon va (hsub va (.inl rfl))
          have cvb := hcanon vb hsubb
          have ck : ∀ w ∈ kb, Canon P.top w := fun w hw => hcanon w (hsub w (.inr hw))
          have hkn : kb.map (norm P.top) = kb :=
            (List.map_congr_left fun w hw => canon_norm_eq (ck w hw)).trans (List.map_id _)
          have hev : ∀ v : GTermPattern TSig,
              (linAtom g n i v).eval (caseVals (va :: vb :: kb) (.func g (argPut i va kb))) =
              .func g
                (argPut i (v.eval (caseVals (va :: vb :: kb) (.func g (argPut i va kb)))) kb) := by
            intro v
            rw [linAtom, GTermPattern.eval_func, argPut_map, ← hlen, keyMetas_eval]
          refine pick (linearCase P g n i h') (List.mem_append_right _ (by simp))
            (va :: vb :: kb)
            (by simp [hsub va (.inl rfl), hsubb]; exact fun w hw => hsub w (.inr hw))
            ⟨?_, by simp [linearCase], ?_, ?_⟩
          · simp only [linearCase, List.map_cons, List.map_nil, hev]
            simp [caseVals, canon_norm_eq ca, canon_norm_eq cb]
          · intro p hp
            simp only [linearCase, List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hp
            rcases hp.1 with rfl | rfl
            · rw [hev]; simpa [caseVals] using canon_norm_eq ca
            · rw [hev]; simpa [caseVals] using canon_norm_eq cb
          · rw [hsum, hpair]
            simp only [linearCase, hev, acMerge, Option.map_some, Option.getD_some,
              MergeForm.toMerge, Merge.linear]
            rw [hsb, hsa]
            simp only [caseVals, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
              List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
            rw [norm_func, argPut_map, norm_func]
            simp only [List.map_cons, List.map_nil, canon_norm_eq cva, canon_norm_eq cvb, hkn]
            rw [top_eq_baseTop hbg, top_eq_baseTop hbh]
            unfold linBuild
            by_cases hr : P.baseTop g (argPut i (P.baseTop h' [vb, va]) kb) = .func u [] <;>
              simp [hr]
      | some (.linear _ _ _ _ (some _)), hms, _, _, _ => simp [mergeCases] at hms
      | some (.rule _), hms, _, _, _ => simp [mergeCases] at hms
      | some (.fn _), hms, _, _, _ => simp [mergeCases] at hms

include h ht hl in
/-- **The cases of the unit rewrite the application**: the unit is no part of a normal sum. -/
theorem unit_rewrites (σ : TermValuation TSig) :
    norm P.top (.func f ((unitRight u).args.map fun p => norm P.top (p.eval σ))) ≠
        .func f ((unitRight u).args.map fun p => norm P.top (p.eval σ)) ∧
      norm P.top (.func f ((unitLeft u).args.map fun p => norm P.top (p.eval σ))) ≠
        .func f ((unitLeft u).args.map fun p => norm P.top (p.eval σ)) := by
  have hop := top_ac hl (P := P)
  have hM := ac_mergeLaws h hl
  have cn : ∀ t, Canon P.top (norm P.top t) := canon_norm ht
  constructor
  · simp only [unitRight, List.map_cons, List.map_nil, GTermPattern.eval_func, List.map_nil,
      norm_unit h hl]
    rw [norm_sum hl (cn _) (canon_unit (ac_unit h hl)), sum_unit hop hM (cn _)]
    exact ne_binApp_left
  · simp only [unitLeft, List.map_cons, List.map_nil, GTermPattern.eval_func, List.map_nil,
      norm_unit h hl]
    rw [norm_sum hl (canon_unit (ac_unit h hl)) (cn _),
      sum_comm hM (by simp [ACU.xflat_unit]) (canonAtom_xflat hop hM (cn _)),
      sum_unit hop hM (cn _)]
    exact ne_binApp_right

include h ht hl in
/-- **The rewriting law** of the table of a sum: the unit is no part of a normal sum, a sum is
not its last part (`canon_last`), and two atoms that merge are not two of its parts
(`canon_not_mergeable`). -/
theorem acTable_rewrites {V : SymbolVariants TSig} (hV : acTable? P f u m = some V) :
    V.Rewrites (norm P.top) := by
  obtain ⟨ms, hms, rfl, -⟩ := acTable?_spec hV
  have hop := top_ac hl (P := P)
  have hM := ac_mergeLaws h hl
  have cn : ∀ t, Canon P.top (norm P.top t) := canon_norm ht
  -- a normal form that is the application is canonical
  have hcanon : ∀ a b : GTerm TSig, Canon P.top a → Canon P.top b →
      norm P.top (.func f [a, b]) = .func f [a, b] → Canon P.top (.func f [a, b]) := by
    intro a b _ _ he
    rw [← he]; exact cn _
  intro c hc hk hmk σ hroot
  simp only [List.mem_append, sumCases, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl) | hc
  · exact (unit_rewrites h ht hl σ).1
  · exact (unit_rewrites h ht hl σ).2
  · -- a sum on the right
    have hr := hroot (.func f [pv 1, pv 2]) (by simp [sumRight]) (by simp [sumRight])
    simp only [Variant.RootNormal] at hr
    simp only [sumRight, List.map_cons, List.map_nil]
    rw [hr]
    intro he
    have hlast := canon_last hop hM (hcanon _ _ (cn _) (hr ▸ cn _) he)
    exact hlast.1 ⟨_, _, rfl⟩
  · simp [sumLeft] at hmk
  · simp [Variant.keepsApplication, inOrder] at hk
  · simp [swapped] at hmk
  · -- two atoms that merge
    match m, hms with
    | none, hms =>
        simp only [mergeCases, Option.some.injEq] at hms
        subst hms; cases hc
    | some .cancel, hms =>
        simp only [mergeCases, Option.some.injEq] at hms
        subst hms
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [cancelCase, List.map_cons, List.map_nil]
        intro he
        have hcf := hcanon _ _ (cn _) (cn _) he
        have hat := canon_last hop hM hcf
        refine canon_not_mergeable hop hM hcf hat hat ?_
        exact ⟨_, rfl, rfl⟩
    | some (.linear g n i h' none), hms =>
        obtain ⟨hgf, hgu, hin, -, -, rfl⟩ := mergeCases_linear hms
        simp only [List.mem_singleton] at hc
        subst hc
        -- the arguments, normalized, are `g` at the normal values
        have hnorm : ∀ v, v = 0 ∨ v = 1 → norm P.top ((linAtom g n i (pv v)).eval σ) =
            .func g (argPut i (norm P.top (σ ⟨v⟩))
              ((keyMetas n).map fun p => norm P.top (p.eval σ))) := by
          intro v hv
          have hmem : linAtom g n i (pv v) ∈ (P.linearCase g n i h').args := by
            rcases hv with rfl | rfl <;> simp [linearCase]
          cases hg : rootRewritable P (linAtom g n i (pv v)) with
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
        have hatom : ∀ v, v = 0 ∨ v = 1 →
            ACU.IsAtom f u (norm P.top ((linAtom g n i (pv v)).eval σ)) := by
          intro v hv
          rw [hnorm v hv]
          refine ⟨fun ⟨_, _, he⟩ => hgf (GTerm.func.inj he).1, fun he => hgu (GTerm.func.inj he).1⟩
        simp only [linearCase, List.map_cons, List.map_nil]
        intro he
        have hcf := hcanon _ _ (cn _) (cn _) he
        refine canon_not_mergeable hop hM hcf (hatom 0 (.inl rfl)) (hatom 1 (.inr rfl))
          ⟨(keyMetas n).map fun p => norm P.top (p.eval σ), ?_, ?_⟩ <;>
          simp only [hnorm 0 (.inl rfl), hnorm 1 (.inr rfl), acMerge, Option.map_some,
            Option.getD_some, MergeForm.toMerge, Merge.linear, linSplit_func hin hK]
    | some (.linear _ _ _ _ (some _)), hms => simp [mergeCases] at hms
    | some (.rule _), hms => simp [mergeCases] at hms
    | some (.fn _), hms => simp [mergeCases] at hms

/-! ## The table of a sum that never cancels, for sort conditions -/

/-- What a table of a sum for sort conditions is. -/
theorem sortTable?_spec {V : SymbolVariants TSig} (hV : sortTable? P f u m = some V) :
    ∃ ms, (m = none ∧ ms = [] ∨ ∃ g n i h' one, m = some (.linear g n i h' one) ∧
        P.keepsArgs g = true ∧ ms = [sumMerged f g n]) ∧
      V = { sym := f, arity := 2, cases := [unitRight u, unitLeft u, sumNormal f] ++ ms,
            forSorts := true } ∧ V.inTheory P.isOpaque = true := by
  unfold sortTable? at hV
  rcases m with _ | (⟨g, n, i, h', one⟩ | _ | R | M)
  · simp only [Option.bind_some] at hV
    split at hV
    · next hin => cases hV; exact ⟨[], .inl ⟨rfl, rfl⟩, rfl, hin⟩
    · cases hV
  · cases hg : P.keepsArgs g with
    | false => simp [hg] at hV
    | true =>
        simp only [hg, ite_true, Option.bind_some] at hV
        split at hV
        · next hin => cases hV; exact ⟨_, .inr ⟨g, n, i, h', one, rfl, hg, rfl⟩, rfl, hin⟩
        · cases hV
  all_goals simp at hV

include h ht hl in
/-- **The covering law** of the table of a sum that never cancels, for sort conditions, in every
closed set of normal forms of the theory: past the unit on either side, every merge yields an
application of the merge's symbol and the parts have two atoms or more, so the sum is an
irreducible sum or such an application. -/
theorem sortTable_coverIn {V : SymbolVariants TSig} (hV : sortTable? P f u m = some V) :
    V.CoverIn (norm P.top) (fun f => !P.isOpaque f) := by
  obtain ⟨ms, hms, rfl, -⟩ := sortTable?_spec hV
  intro Q hQ args hlen hargs
  have hop := top_ac hl (P := P)
  have hM := ac_mergeLaws h hl
  have hcanon : ∀ t, Q t → Canon P.top t := fun t ht' =>
    (isNormalized_iff_canon ht t).mp (hQ.normal t ht')
  match args, hlen with
  | [a, b], _ =>
  have qa : Q a := hargs a (by simp)
  have qb : Q b := hargs b (by simp)
  have ca := hcanon a qa
  have cb := hcanon b qb
  have hsum : norm P.top (.func f [a, b]) = (acMerge P u m).sum f u a b := norm_sum hl ca cb
  have pick : ∀ c ∈ [unitRight u, unitLeft u, sumNormal f] ++ ms, ∀ l : List (GTerm TSig),
      (∀ v ∈ l, Q v) → c.Matches (norm P.top) f [a, b] (caseVals l a) →
      ∃ c ∈ [unitRight u, unitLeft u, sumNormal f] ++ ms, ∃ σ, (∀ x ∈ c.metas, Q (σ x)) ∧
        c.Matches (norm P.top) f [a, b] σ :=
    fun c hc l hl' hmt => ⟨c, hc, caseVals l a, fun x _ => caseVals_mem hl' qa x, hmt⟩
  show ∃ c ∈ [unitRight u, unitLeft u, sumNormal f] ++ ms, ∃ σ, (∀ x ∈ c.metas, Q (σ x)) ∧
    c.Matches (norm P.top) f [a, b] σ
  by_cases hbu : b = .func u []
  · -- the unit on the right
    subst hbu
    refine pick (unitRight u) (by simp) [a] (by simpa using qa)
      ⟨?_, by simp [unitRight], by simp [unitRight], ?_⟩
    · simp [unitRight, caseVals, canon_norm_eq ca, norm_unit h hl]
    · rw [hsum, sum_unit hop hM ca]
      simp [unitRight, caseVals, canon_norm_eq ca]
  by_cases hau : a = .func u []
  · -- the unit on the left
    subst hau
    refine pick (unitLeft u) (by simp) [b] (by simpa using qb)
      ⟨?_, by simp [unitLeft], by simp [unitLeft], ?_⟩
    · simp [unitLeft, caseVals, canon_norm_eq cb, norm_unit h hl]
    · rw [hsum, sum_comm hM (by simp [ACU.xflat_unit]) (canonAtom_xflat hop hM cb),
        sum_unit hop hM cb]
      simp [unitLeft, caseVals, canon_norm_eq cb]
  -- the sum is in the set, and each part has an atom
  have qs : Q (norm P.top (.func f [a, b])) :=
    hQ.app f [a, b] (by simp [isOpaque_of_lookup hl]) (by simp [qa, qb])
  have hns := hQ.normal _ qs
  have hxa : xflat f u a ≠ [] := fun he => hau (by rw [← encode_xflat hop hM a ca, he]; rfl)
  have hxb : xflat f u b ≠ [] := fun he => hbu (by rw [← encode_xflat hop hM b cb, he]; rfl)
  have htwo : 2 ≤ (xflat f u a ++ xflat f u b).length := by
    rw [List.length_append]
    have := List.length_pos_of_ne_nil hxa
    have := List.length_pos_of_ne_nil hxb
    omega
  -- an application of the merge's symbol, which is what every merge yields
  let Mk : GTerm TSig → Prop := fun v =>
    ∃ g n, sumMerged f g n ∈ ms ∧ ∃ xs, v = .func g xs ∧ xs.length = n
  have hmk : ∀ x y, True → True → Mergeable (acMerge P u m) x y →
      ∃ r, (acMerge P u m).combine x y = some r ∧ Mk r := by
    intro x y _ _ hxy
    rcases hms with ⟨rfl, -⟩ | ⟨g, n, i, h', one, rfl, hg, rfl⟩
    · exact absurd hxy (not_mergeable_noKeys x y)
    · obtain ⟨r, hr, xs, rfl, hxs⟩ := linear_kept_combine hg hxy
      exact ⟨_, hr, g, n, by simp, xs, rfl, hxs⟩
  have hcount := fun hoff => length_foldr_ins_of_marked (M := acMerge P u m)
    (P := fun _ => True) (Mk := Mk) hmk (fun _ _ _ _ _ _ _ => trivial) (R := []) (by simp)
    (L := xflat f u a ++ xflat f u b) (by simp) hoff
  generalize hL : (xflat f u a ++ xflat f u b).foldr (acMerge P u m).ins [] = L at hcount
  have hperm := perm_insertAll_nil L
  have hs : norm P.top (.func f [a, b]) = encode f u (insertAll L []) := by
    rw [hsum, ← hL]; rfl
  generalize insertAll L [] = I at hperm hs
  match I, hperm, hs with
  | [], hperm, _ =>
      -- no atom: the parts' atoms all merged away, which no merge does
      exfalso
      have hnil : L = [] := List.nil_perm.mp hperm
      have := hcount (by simp [hnil])
      simp only [hnil, List.length_nil, Nat.zero_add] at this
      omega
  | [x], hperm, hs =>
      have hone : L = [x] := List.perm_singleton.mp hperm.symm
      have hsx : norm P.top (.func f [a, b]) = x := hs
      by_cases hx : Mk x
      · -- an application of the merge's symbol
        obtain ⟨g, n, hgm, xs, rfl, hxs⟩ := hx
        have qx : Q (.func g xs) := hsx ▸ qs
        have hnx : norm P.top (.func g xs) = .func g xs := by rw [← hsx]; exact hns
        have hev : (GTermPattern.func g (mergedMetas n)).eval (caseVals (a :: b :: xs) a) =
            .func g xs := by
          rw [GTermPattern.eval_func, ← hxs, mergedMetas_eval]
        refine pick (sumMerged f g n) (List.mem_append_right _ hgm) (a :: b :: xs)
          (fun w hw => ?_) ⟨?_, ?_, by simp [sumMerged], ?_⟩
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · exact qa
          · exact qb
          · exact hQ.sub _ w qx (subterm_arg hw)
        · simp [sumMerged, caseVals, canon_norm_eq ca, canon_norm_eq cb]
        · intro e he
          simp only [sumMerged, List.mem_singleton] at he
          subst he
          rw [hev]
          simpa [caseVals] using hsx.trans hnx.symm
        · show norm P.top (.func f [a, b]) = norm P.top
            ((GTermPattern.func g (mergedMetas n)).eval (caseVals (a :: b :: xs) a))
          rw [hev, hsx, hnx]
      · -- an atom of a part, which no part is alone
        exfalso
        have := hcount (by rw [hone]; simpa using hx)
        simp only [hone, List.length_singleton, List.length_nil, Nat.zero_add] at this
        omega
  | x :: y :: ys, _, hs =>
      -- an irreducible sum
      obtain ⟨c, d, hcd⟩ := rebuild_binApp (op := f) ys x y
      have hsum' : norm P.top (.func f [a, b]) = .func f [c, d] := hs.trans hcd
      have qcd : Q (.func f [c, d]) := hsum' ▸ qs
      have hn : norm P.top (.func f [c, d]) = .func f [c, d] := by rw [← hsum']; exact hns
      refine pick (sumNormal f) (by simp) [a, b, c, d]
        (by simp [qa, qb, hQ.sub _ c qcd (subterm_arg (by simp)),
          hQ.sub _ d qcd (subterm_arg (by simp))]) ⟨?_, ?_, ?_, ?_⟩
      · simp [sumNormal, caseVals, canon_norm_eq ca, canon_norm_eq cb]
      · intro e he
        simp only [sumNormal, List.mem_singleton] at he
        subst he
        simp [caseVals, hsum', hn]
      · intro p hp
        simp only [sumNormal, List.mem_singleton] at hp
        subst hp
        simpa [caseVals] using hn
      · simp [sumNormal, caseVals, hsum', hn]

include h ht hl in
/-- **The rewriting law** of the table of a sum for sort conditions: its cases but those of the
unit may keep the application. -/
theorem sortTable_rewrites {V : SymbolVariants TSig} (hV : sortTable? P f u m = some V) :
    V.Rewrites (norm P.top) := by
  obtain ⟨ms, hms, rfl, -⟩ := sortTable?_spec hV
  intro c hc _ hmk σ _
  simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hc
  rcases hc with (rfl | rfl | rfl) | hc
  · exact (unit_rewrites h ht hl σ).1
  · exact (unit_rewrites h ht hl σ).2
  · simp [sumNormal] at hmk
  · rcases hms with ⟨-, rfl⟩ | ⟨g, n, -, -, -, -, -, rfl⟩
    · cases hc
    · simp only [List.mem_singleton] at hc
      subst hc
      simp [sumMerged] at hmk

/-! ## Every table of a table -/

/-- What a table of `SymbolNormalizer.variants` is: the table of a symbol's rules at the root, or of
a sum, or a sum's for sort conditions. -/
theorem mem_variants {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    (∃ f rs, P.lookup f = some (.root (.rules rs)) ∧ rootTable? P f rs = some V) ∨
      (∃ f u m, P.lookup f = some (.ac u m) ∧ acTable? P f u m = some V) ∨
      ∃ f u m, P.lookup f = some (.ac u m) ∧ sortTable? P f u m = some V := by
  obtain ⟨⟨f, k⟩, hm, hk⟩ := List.mem_flatMap.mp hV
  have hl := lookup_of_mem hm
  cases k with
  | root r =>
      cases r with
      | rules rs => exact .inl ⟨f, rs, hl, Option.mem_toList.mp hk⟩
      | fn _ => simp at hk
      | action _ _ _ => simp at hk
  | ac u m =>
      dsimp only at hk
      split at hk
      · simp at hk
      cases ha : acTable? P f u m with
      | none => simp [ha] at hk
      | some W =>
          rw [ha, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact .inr (.inl ⟨f, u, m, hl, ha⟩)
          · exact .inr (.inr ⟨f, u, m, hl, Option.mem_toList.mp hk⟩)
  | _ => simp at hk

include h ht in
/-- **The laws a rewrite theory records its tables with** (`RTheory.variants`), for the tables of
`SymbolNormalizer.variants`. -/
theorem variants_sound {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    V.Cover (norm P.top) ∧ V.CoverIn (norm P.top) (fun f => !P.isOpaque f) ∧
      V.inTheory P.isOpaque = true ∧ V.Rewrites (norm P.top) := by
  rcases mem_variants hV with ⟨f, rs, hl, hV⟩ | ⟨f, u, m, hl, hV⟩ | ⟨f, u, m, hl, hV⟩
  · obtain ⟨-, -, -, hin⟩ := rootTable?_spec hV
    exact ⟨(rootTable_coverIn h ht hl (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), rootTable_coverIn h ht hl _ hV, hin,
      rootTable_rewrites h ht hl hV⟩
  · obtain ⟨-, -, -, hin⟩ := acTable?_spec hV
    exact ⟨(acTable_coverIn h ht hl (fun f => !P.isOpaque f) hV).cover
        (SymbolVariants.normalClosed_of_topCanon ht _), acTable_coverIn h ht hl _ hV, hin,
      acTable_rewrites h ht hl hV⟩
  · obtain ⟨-, -, -, hin⟩ := sortTable?_spec hV
    exact ⟨(sortTable_coverIn h ht hl hV).cover (SymbolVariants.normalClosed_of_topCanon ht _),
      sortTable_coverIn h ht hl hV, hin, sortTable_rewrites h ht hl hV⟩

end Tamalean.Metatheory.Theories.SymbolNormalizer
