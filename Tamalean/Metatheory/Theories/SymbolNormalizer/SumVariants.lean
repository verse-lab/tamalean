module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Variants
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Sum
public import Tamalean.Metatheory.Theories.SymbolNormalizer.LinearSplit
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Action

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
  `g` at the key and `h` of the two values for a linear merge (with `one`, an atom `t` of another
  shape being `g(t, one)`), and a rule's result at the values that match the second atom to its
  `left` and the first to its `right`, which matches as `right` is `left` renamed
  (`ruleCase_cover`);
* two atoms that do not merge, whose sum is the two in one order or the other (`sum_atoms`).

The rewriting law holds of the cases that neither keep the application nor may keep it
(`Variant.mayKeep`): the unit is never a part of a normal sum, its last part is an atom
(`canon_last`), and two of its atoms never merge.  With `one`, `g` acts over `f`, so a normal
`g(t, e)` has an atom `t` as its base (`canon_act_iff`), and the two merge; a rule's two atoms
have one key (`ruleCase_rewrites`).

A sum that never cancels has a second table, for sort conditions (`SymbolNormalizer.sortTable?`):
without a merge, or with a linear merge or a rule into a kept symbol `g`, every merge yields an
application of `g`, so past the unit on either side the sum is an irreducible sum or an application
of `g` (`sortTable_coverIn`), never a name.

With the tables of rules at the root (`Variants.lean`), of groups with a merge
(`GroupVariants.lean`) and of a ring's product (`RingVariants.lean`), every table of
`SymbolNormalizer.variants` has the laws (`variants_sound`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode zeroT)
open Tamalean.Engine.SymbolNormalizer (rootRewritable keyMetas linAtom baseAgrees mergeCases
  sumCases acTable? pv unitRight unitLeft sumRight sumLeft inOrder swapped cancelCase linearCase
  rootTable? sortTable? sumNormal sumMerged mergedMetas oneCases oneLeft oneRight oneBoth
  actionOver keptBelow renamesLeft ruleCase ruleMergeOk)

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

/-- A kept symbol's application is its own normal form. -/
theorem top_of_keepsArgs {g : TSig.FunSym} (hg : P.keepsArgs g = true) (args : List (GTerm TSig)) :
    P.top g args = .func g args :=
  top_kept (lookup_of_keepsArgs hg) args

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

theorem evalWithList_eq (nm : NormConstructor TSig) (b : Binding TSig) :
    ∀ ps : List (GTermPattern TSig), evalWithList nm b ps = ps.map (evalWith nm b)
  | [] => rfl
  | p :: ps => by rw [evalWithList, evalWithList_eq nm b ps, List.map_cons]

/-- **A merge rule's result, evaluated by the merges' normalizer, is the normal form of its
instance** at canonical values, where normalization agrees with the merges' at its symbols. -/
theorem evalWith_baseTop (b : Binding TSig) :
    ∀ p : GTermPattern TSig, patInTheory (fun g => !baseAgrees P g) p = true →
      (∀ x ∈ p.metas, Canon P.top (b.val x)) → evalWith P.baseTop b p = norm P.top (p.eval b.val) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _ hb; exact (canon_norm_eq (hb x (by simp))).symm
  | fresh n => intro hp; simp [patInTheory] at hp
  | const s => intro hp; simp [patInTheory] at hp
  | func g ps ih =>
      intro hp hb
      simp only [patInTheory, Bool.not_not, Bool.and_eq_true] at hp
      rw [evalWith, evalWithList_eq, GTermPattern.eval_func, norm_func, List.map_map,
        ← top_eq_baseTop hp.1]
      congr 1
      refine List.map_congr_left fun q hq => ih q hq (patInTheoryList_iff.mp hp.2 q hq)
        fun x hx => hb x ?_
      rw [GTermPattern.metas_func]
      exact List.mem_flatMap.mpr ⟨q, hq, hx⟩

/-- What the checks of a rule's case say (`ruleMergeOk`). -/
theorem ruleMergeOk_spec {f u : TSig.FunSym} {R : MergeRule TSig}
    (hok : ruleMergeOk P f u R = true) :
    (∃ g ps, R.left = .func g ps ∧ g ≠ f ∧ g ≠ u) ∧ keptBelow P R.left = true ∧
      keptBelow P R.right = true ∧ renamesLeft R = true ∧
      (∀ x ∈ R.result.metas, x ∈ R.left.metas ++ R.right.metas) ∧
      patInTheory (fun g => !baseAgrees P g) R.result = true := by
  simp only [ruleMergeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hroot, hkl⟩, hkr⟩, hren⟩, hres⟩, hag⟩ := hok
  refine ⟨?_, hkl, hkr, hren, hres, hag⟩
  match hl : R.left, hroot with
  | .func g ps, hroot =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hroot
      exact ⟨g, ps, rfl, hroot⟩
  | .metaVar _, hroot | .fresh _, hroot | .const _, hroot => simp at hroot

/-- What `renamesLeft` says: `right` is `left` renamed by `ρ`, which keeps the shared variables,
takes the others off `left`'s, and is one to one on `left`'s. -/
theorem renamesLeft_spec {R : MergeRule TSig} (h : renamesLeft R = true) :
    ∃ ρ : TermMetaId → TermMetaId, R.right = R.left.subst (fun x => .metaVar (ρ x)) ∧
      (∀ x ∈ R.shared, ρ x = x) ∧ (∀ x ∈ R.left.metas, x ∉ R.shared → ρ x ∉ R.left.metas) ∧
      ∀ x ∈ R.left.metas, ∀ y ∈ R.left.metas, ρ x = ρ y → x = y := by
  simp only [renamesLeft, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hR, hfix⟩, hout⟩, hinj⟩ := h
  refine ⟨_, hR, hfix, fun x hx hs => (hout x hx).resolve_left hs, fun x hx y hy he => ?_⟩
  exact ((hinj x hx y hy).resolve_left (not_not.mpr he))

/-- What the cases of a merge by a rule are. -/
theorem mergeCases_rule {f u : TSig.FunSym} {R : MergeRule TSig} {ms : List (Variant TSig)}
    (hms : mergeCases P f u (some (.rule R)) = some ms) :
    ruleMergeOk P f u R = true ∧ ms = [ruleCase P R] := by
  simp only [mergeCases] at hms
  split at hms
  · next hc => cases hms; exact ⟨hc, rfl⟩
  · cases hms

/-- **An atom with the key of one that matches `left` matches `right`**, from that one's match,
where `right` is `left` renamed (`renamesLeft`): `right` at `βb` on `left`'s variables and at `βa`
through the renaming elsewhere is `a`. -/
theorem rule_match {R : MergeRule TSig} (hren : renamesLeft R = true) {a b : GTerm TSig}
    {βa βb : Binding TSig} (hβa : matchPat R.left a [] = some βa)
    (hβb : matchPat R.left b [] = some βb) (hk : R.shared.map βa.val = R.shared.map βb.val) :
    ∃ β', matchPat R.right a βb = some β' := by
  obtain ⟨ρ, hR, hfix, hout, hinj⟩ := renamesLeft_spec hren
  obtain ⟨-, -, heva⟩ := matchPat_sound _ _ [] βa hβa
  let τ : TermValuation TSig := fun y => if y ∈ R.left.metas then βb.val y else
    match R.left.metas.find? (fun x => decide (ρ x = y)) with
    | some x => βa.val x
    | none => .const ""
  have hτ : R.right.eval τ = a := by
    rw [hR, GTerm.subst, GTermPattern.eval_eval, ← heva]
    refine GTermPattern.eval_congr _ fun x hx => ?_
    simp only [GTermPattern.eval_metaVar]
    by_cases hs : x ∈ R.shared
    · rw [hfix x hs]
      simp only [τ, hx, ↓reduceIte]
      exact (List.map_inj_left.mp hk x hs).symm
    · simp only [τ, hout x hx hs, ↓reduceIte]
      cases hf : R.left.metas.find? (fun y => decide (ρ y = ρ x)) with
      | none => exact absurd (List.find?_eq_none.mp hf x hx) (by simp)
      | some y =>
          have hy := List.find?_some hf
          simp only [decide_eq_true_eq] at hy
          rw [hinj y (List.mem_of_find?_eq_some hf) x hx hy]
  have hagr : Agrees βb τ := by
    intro x s hx
    have hxm : x ∈ R.left.metas := by
      by_contra hn
      rw [matchPat_lookup _ _ [] βb hβb x hn] at hx
      cases hx
    simp only [τ, hxm, ↓reduceIte, val_of_lookup hx]
  obtain ⟨β', hβ', -⟩ := matchPat_complete R.right τ βb hagr
  exact ⟨β', hτ ▸ hβ'⟩

/-- **A merge by a rule into a kept symbol never cancels**: two atoms with one key become an
application of the symbol, at the number of the result's arguments. -/
theorem rule_kept_combine {u : TSig.FunSym} {R : MergeRule TSig} (hren : renamesLeft R = true)
    {g : TSig.FunSym} {ps : List (GTermPattern TSig)} (hres : R.result = .func g ps)
    (hg : P.keepsArgs g = true) (hgu : g ≠ u) {x y : GTerm TSig}
    (hm : Mergeable (acMerge P u (some (.rule R))) x y) :
    ∃ r, (acMerge P u (some (.rule R))).combine x y = some r ∧
      ∃ xs, r = .func g xs ∧ xs.length = ps.length := by
  obtain ⟨k, hkx, hky⟩ := hm
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, MergeRule.toMerge,
    MergeRule.key] at hkx hky ⊢
  obtain ⟨βx, hβx, rfl⟩ := Option.map_eq_some_iff.mp hkx
  obtain ⟨βy, hβy, hk⟩ := Option.map_eq_some_iff.mp hky
  obtain ⟨β', hβ'⟩ := rule_match hren hβy hβx hk
  have hb : ∀ args, P.baseTop g args = .func g args := fun args => by
    rw [baseTop_of_lookup (lookup_of_keepsArgs hg)]; rfl
  simp only [MergeRule.combine, hβx, hβ', hres, evalWith, hb]
  rw [ite_eq_right fun he => hgu (GTerm.func.inj he).1]
  exact ⟨_, rfl, _, rfl, by rw [evalWithList_eq, List.length_map]⟩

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

theorem mergeCases_linear {g h' : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}
    {ms : List (Variant TSig)} (hms : mergeCases P f u (some (.linear g n i h' one)) = some ms) :
    g ≠ f ∧ g ≠ u ∧ i < n ∧ baseAgrees P g = true ∧ baseAgrees P h' = true ∧
      ∃ ms', oneCases P f u g n i h' one = some ms' ∧ ms = linearCase P g n i h' :: ms' := by
  simp only [mergeCases] at hms
  split at hms
  · next hc =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hc
      obtain ⟨ms', hone, rfl⟩ := Option.map_eq_some_iff.mp hms
      exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, ms', hone, rfl⟩
  · cases hms

/-- What the cases of a linear merge's `one` are. -/
theorem oneCases_some {g h' o : TSig.FunSym} {n i : Nat} {ms : List (Variant TSig)}
    (hms : oneCases P f u g n i h' (some o) = some ms) :
    n = 2 ∧ i = 1 ∧ P.keepsArgs o = true ∧ P.actionOver g f u = true ∧
      ms = [oneLeft g h' o, oneRight g h' o, oneBoth g h' o] := by
  simp only [oneCases] at hms
  split at hms
  · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hms
      exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl⟩
  · cases hms

/-- An action that distributes over `f`, from the check (`actionOver`). -/
theorem actionOver_spec {g : TSig.FunSym} (hg : P.actionOver g f u = true) :
    ∃ X, P.lookup g = some (.root (.action X u (some f))) := by
  simp only [actionOver] at hg
  split at hg
  · next hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨rfl, rfl⟩ := hg
      exact ⟨_, hl⟩
  · cases hg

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

include ht in
/-- **Two atoms that merge by a rule are an instance of its case**, at the values that match the
second to `left` and then the first to `right`: as `right` is `left` renamed, the first matches
wherever its key is the second's, and the sum is the rule's result. -/
theorem ruleCase_cover {inTh : TSig.FunSym → Bool} {R : MergeRule TSig}
    (hok : ruleMergeOk P f u R = true) {Q : GTerm TSig → Prop}
    (hQ : NormalClosed (norm P.top) inTh Q) {a b : GTerm TSig} (qa : Q a) (qb : Q b)
    (hmg : Mergeable (acMerge P u (some (.rule R))) b a)
    (hsum : norm P.top (.func f [a, b]) =
      ((acMerge P u (some (.rule R))).combine b a).getD (.func u [])) :
    ∃ σ, (∀ x ∈ (ruleCase P R).metas, Q (σ x)) ∧ (ruleCase P R).Matches (norm P.top) f [a, b] σ := by
  have hcanon : ∀ t, Q t → Canon P.top t := fun t ht' =>
    (isNormalized_iff_canon ht t).mp (hQ.normal t ht')
  obtain ⟨-, -, -, hren, hres, hag⟩ := ruleMergeOk_spec hok
  obtain ⟨k, hkb, hka⟩ := hmg
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, MergeRule.toMerge,
    MergeRule.key] at hkb hka
  obtain ⟨βb, hβb, rfl⟩ := Option.map_eq_some_iff.mp hkb
  obtain ⟨βa, hβa, hk⟩ := Option.map_eq_some_iff.mp hka
  obtain ⟨-, hbound, hevb⟩ := matchPat_sound _ _ [] βb hβb
  obtain ⟨β', hβ'⟩ := rule_match hren hβa hβb hk
  obtain ⟨hext, -, heva'⟩ := matchPat_sound _ _ βb β' hβ'
  have hevb' : R.left.eval β'.val = b := by
    rw [← hevb]
    refine GTermPattern.eval_congr _ fun x hx => ?_
    obtain ⟨s, hs⟩ := hbound x hx
    rw [val_of_lookup hs, val_of_lookup (hext x s hs)]
  -- the values are subterms of the two atoms
  have hsub : ∀ x ∈ R.left.metas ++ R.right.metas, Q (β'.val x) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ.sub _ _ qb (hevb' ▸ isSubterm_eval β'.val R.left x hx)
    · exact hQ.sub _ _ qa (heva' ▸ isSubterm_eval β'.val R.right x hx)
  have hmerge : norm P.top (.func f [a, b]) = evalWith P.baseTop β' R.result := by
    rw [hsum]
    simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, MergeRule.toMerge,
      MergeRule.combine, hβb, hβ']
    split <;> simp_all
  refine ⟨β'.val, fun x hx => ?_, ?_, by simp [ruleCase], fun p hp => ?_, ?_⟩
  · obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
    have hp' : p = R.right ∨ p = R.left ∨ p = R.result := by
      simp only [ruleCase, Variant.patterns, List.flatMap_nil, List.append_nil, List.mem_append,
        List.mem_cons, List.mem_nil_iff, or_false, List.mem_filter] at hp
      tauto
    refine hsub x ?_
    rcases hp' with rfl | rfl | rfl
    · exact List.mem_append_right _ hxp
    · exact List.mem_append_left _ hxp
    · exact hres x hxp
  · simp [ruleCase, heva', hevb', canon_norm_eq (hcanon a qa), canon_norm_eq (hcanon b qb)]
  · simp only [ruleCase, List.mem_filter, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp.1 with rfl | rfl
    · rw [heva']; exact canon_norm_eq (hcanon a qa)
    · rw [hevb']; exact canon_norm_eq (hcanon b qb)
  · show norm P.top (.func f [a, b]) = norm P.top (R.result.eval β'.val)
    rw [hmerge]
    exact evalWith_baseTop β' R.result hag fun x hx => hcanon _ (hsub x (hres x hx))

include h ht in
/-- **The case of a rule rewrites the application**: at normal values its two atoms are `right`
and `left` at those values, which have one key, and two atoms of a normal sum never merge. -/
theorem ruleCase_rewrites {R : MergeRule TSig} (hl : P.lookup f = some (.ac u (some (.rule R))))
    (hok : ruleMergeOk P f u R = true) (σ : TermValuation TSig)
    (hroot : ∀ p ∈ (ruleCase P R).args, p ∈ (ruleCase P R).normal →
      Variant.RootNormal (norm P.top) σ p) :
    norm P.top (.func f ((ruleCase P R).args.map fun p => norm P.top (p.eval σ))) ≠
      .func f ((ruleCase P R).args.map fun p => norm P.top (p.eval σ)) := by
  obtain ⟨⟨g, ps, hlg, hgf, hgu⟩, hkl, hkr, hren, -, -⟩ := ruleMergeOk_spec hok
  obtain ⟨ρ, hR, hfix, -, -⟩ := renamesLeft_spec hren
  let σ' : TermValuation TSig := fun m => norm P.top (σ m)
  have hA : norm P.top (R.right.eval σ) = R.right.eval σ' := norm_eval_keptBelow σ hkr fun hg =>
    hroot _ (by simp [ruleCase]) (List.mem_filter.mpr ⟨by simp, hg⟩)
  have hB : norm P.top (R.left.eval σ) = R.left.eval σ' := norm_eval_keptBelow σ hkl fun hg =>
    hroot _ (by simp [ruleCase]) (List.mem_filter.mpr ⟨by simp, hg⟩)
  have hevR : R.right.eval σ' = R.left.eval fun x => σ' (ρ x) := by
    rw [hR, GTerm.subst, GTermPattern.eval_eval]; rfl
  -- instances of `left` are atoms of the sum, with the values of the shared variables as key
  have hatom : ∀ τ : TermValuation TSig, ACU.IsAtom f u (R.left.eval τ) := fun τ => by
    rw [hlg, GTermPattern.eval_func]
    exact ⟨fun ⟨_, _, he⟩ => hgf (GTerm.func.inj he).1, fun he => hgu (GTerm.func.inj he).1⟩
  have hkey : ∀ τ : TermValuation TSig,
      (acMerge P u (some (.rule R))).key (R.left.eval τ) = some (R.shared.map τ) := by
    intro τ
    obtain ⟨β, hβ, -⟩ := matchPat_complete R.left τ [] (agrees_nil τ)
    simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, MergeRule.toMerge,
      MergeRule.key, hβ, Option.map_some, Option.some.injEq]
    exact List.map_congr_left fun x hx => val_of_match hβ x (List.mem_filter.mp hx).1
  have hmg : Mergeable (acMerge P u (some (.rule R))) (R.right.eval σ') (R.left.eval σ') := by
    refine ⟨R.shared.map σ', ?_, hkey σ'⟩
    rw [hevR, hkey]
    exact congrArg some (List.map_congr_left fun x hx => by rw [hfix x hx])
  simp only [ruleCase, List.map_cons, List.map_nil, hA, hB]
  intro he
  have hcf : Canon P.top (.func f [R.right.eval σ', R.left.eval σ']) := by
    rw [← he]; exact canon_norm ht _
  exact canon_not_mergeable (top_ac hl (P := P)) (ac_mergeLaws h hl) hcf (hevR ▸ hatom _)
    (hatom _) hmg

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
      | some (.linear g n i h' one), hms, hmg', hpair, hsum =>
          obtain ⟨hgf, hgu, hin, hbg, hbh, ms', hone, rfl⟩ := mergeCases_linear hms
          obtain ⟨k, hkb, hka⟩ := hmg'
          simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
            Merge.linear] at hkb hka
          obtain ⟨⟨kb, vb⟩, hsb, hkb'⟩ := Option.map_eq_some_iff.mp hkb
          obtain ⟨⟨ka, va⟩, hsa, hka'⟩ := Option.map_eq_some_iff.mp hka
          simp only at hkb' hka'
          subst hkb'
          obtain rfl := hka'.symm
          -- the merged sum: `g` at the key and the values' sum, by the merges' normalizer
          have hmerged : norm P.top (.func f [a, b]) =
              P.baseTop g (argPut i (P.baseTop h' [vb, va]) kb) := by
            rw [hsum, hpair]
            simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
              Merge.linear]
            rw [hsb, hsa]
            unfold linBuild
            by_cases hr : P.baseTop g (argPut i (P.baseTop h' [vb, va]) kb) = .func u [] <;>
              simp [hr]
          -- with `one`, an atom `t` of another shape stands for `g(t, one)`
          have hones : ∀ {o}, one = some o → n = 2 ∧ i = 1 ∧ Canon P.top (.func o []) ∧
              ms' = [oneLeft g h' o, oneRight g h' o, oneBoth g h' o] := by
            rintro o rfl
            obtain ⟨hn2, hi1, ho, -, rfl⟩ := oneCases_some hone
            exact ⟨hn2, hi1, canon_func.mpr ⟨by simp, top_of_keepsArgs ho []⟩, rfl⟩
          have hres : ∀ {x y t : GTerm TSig}, Canon P.top x → Canon P.top y → Canon P.top t →
              i = 1 → norm P.top (.func g [t, .func h' [x, y]]) =
                P.baseTop g (argPut i (P.baseTop h' [x, y]) [t]) := by
            intro x y t cx cy ct hi1
            subst hi1
            rw [norm_func]
            simp only [List.map_cons, List.map_nil, norm_func, canon_norm_eq cx, canon_norm_eq cy,
              canon_norm_eq ct]
            rw [top_eq_baseTop hbg, top_eq_baseTop hbh]; rfl
          rcases linSplit_cases hsa with ⟨rfl, hlen⟩ | ⟨-, rfl, o, rfl, rfl⟩
          · rcases linSplit_cases hsb with ⟨hb', -⟩ | ⟨-, rfl, o, rfl, rfl⟩
            · -- two applications of `g` at one key
              subst hb'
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
                  .func g (argPut i
                    (v.eval (caseVals (va :: vb :: kb) (.func g (argPut i va kb)))) kb) := by
                intro v
                rw [linAtom, GTermPattern.eval_func, argPut_map, ← hlen, keyMetas_eval]
              refine pick (linearCase P g n i h') (List.mem_append_right _ (by simp))
                (va :: vb :: kb)
                (by simp [hsub va (.inl rfl), hsubb]; exact fun w hw => hsub w (.inr hw))
                ⟨?_, by simp [linearCase], ?_, ?_⟩
              · simp only [linearCase, List.map_cons, List.map_nil, hev]
                simp [caseVals, canon_norm_eq ca, canon_norm_eq cb]
              · intro p hp
                simp only [linearCase, List.mem_filter, List.mem_cons, List.mem_nil_iff,
                  or_false] at hp
                rcases hp.1 with rfl | rfl
                · rw [hev]; simpa [caseVals] using canon_norm_eq ca
                · rw [hev]; simpa [caseVals] using canon_norm_eq cb
              · rw [hsum, hpair]
                simp only [linearCase, hev, acMerge, Option.map_some, Option.getD_some,
                  MergeForm.toMerge, Merge.linear]
                rw [hsb, hsa]
                simp only [caseVals, GTermPattern.eval_func, GTermPattern.eval_metaVar,
                  List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
                rw [norm_func, argPut_map, norm_func]
                simp only [List.map_cons, List.map_nil, canon_norm_eq cva, canon_norm_eq cvb, hkn]
                rw [top_eq_baseTop hbg, top_eq_baseTop hbh]
                unfold linBuild
                by_cases hr : P.baseTop g (argPut i (P.baseTop h' [vb, va]) kb) = .func u [] <;>
                  simp [hr]
            · -- `a` is `g` at the atom `b`
              obtain ⟨rfl, rfl, co, rfl⟩ := hones rfl
              have qva : Q va := hQ.sub _ _ qa (subterm_arg (by simp [argPut]))
              have cva := hcanon va qva
              refine pick (oneRight g h' o) (List.mem_append_right _ (by simp)) [va, b, b]
                (by simp [qva, qb]) ⟨?_, by simp [oneRight], ?_, ?_⟩
              · simp only [argPut] at ca
                simp [oneRight, caseVals, argPut, canon_norm_eq cb, canon_norm_eq cva,
                  (canon_func.mp ca).2]
              · intro p hp
                simp only [oneRight, List.mem_singleton] at hp
                subst hp
                simpa [caseVals, argPut] using canon_norm_eq ca
              · rw [hmerged]
                simpa [oneRight, caseVals] using (hres co cva cb rfl).symm
          · rcases linSplit_cases hsb with ⟨rfl, -⟩ | ⟨-, hab, o', ho', rfl⟩
            · -- `b` is `g` at the atom `a`
              obtain ⟨rfl, rfl, co, rfl⟩ := hones rfl
              have qvb : Q vb := hQ.sub _ _ qb (subterm_arg (by simp [argPut]))
              have cvb := hcanon vb qvb
              refine pick (oneLeft g h' o) (List.mem_append_right _ (by simp)) [a, vb, a]
                (by simp [qa, qvb]) ⟨?_, by simp [oneLeft], ?_, ?_⟩
              · simp only [argPut] at cb
                simp [oneLeft, caseVals, argPut, canon_norm_eq ca, canon_norm_eq cvb,
                  (canon_func.mp cb).2]
              · intro p hp
                simp only [oneLeft, List.mem_singleton] at hp
                subst hp
                simpa [caseVals, argPut] using canon_norm_eq cb
              · rw [hmerged]
                simpa [oneLeft, caseVals] using (hres cvb co ca rfl).symm
            · -- one atom twice
              cases ho'
              obtain rfl : b = a := (List.singleton_inj.mp hab).symm
              obtain ⟨rfl, rfl, co, rfl⟩ := hones rfl
              refine pick (oneBoth g h' o) (List.mem_append_right _ (by simp)) [b]
                (by simp [qb]) ⟨?_, by simp [oneBoth], by simp [oneBoth], ?_⟩
              · simp [oneBoth, caseVals, canon_norm_eq cb]
              · rw [hmerged]
                simpa [oneBoth, caseVals] using (hres co co cb rfl).symm
      | some (.rule R), hms, hmg', hpair, hsum =>
          obtain ⟨hok, rfl⟩ := mergeCases_rule hms
          obtain ⟨σ, hσ, hmt⟩ := ruleCase_cover ht hok hQ qa qb hmg' (hsum.trans hpair)
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), σ, hσ, hmt⟩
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
    | some (.linear g n i h' one), hms =>
        obtain ⟨hgf, hgu, hin, -, -, ms', hone, rfl⟩ := mergeCases_linear hms
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        swap
        · -- `one`'s cases: `g` acts over `f`, so a normal `g(t, e)` merges with its base `t`
          cases one with
          | none => simp [oneCases] at hone; subst hone; cases hc
          | some o =>
          obtain ⟨rfl, rfl, -, hact, rfl⟩ := oneCases_some hone
          obtain ⟨X, hgl⟩ := actionOver_spec hact
          have hgf' : ∀ g', some f = some g' → g' ≠ g := by
            rintro _ ⟨⟩; exact fun he => hgf he.symm
          have hatom : ∀ t : GTerm TSig, ¬ Spine.IsApp g t → ACU.IsAtom f u t →
              ∀ s, Mergeable (acMerge P u (some (.linear g 2 1 h' (some o)))) t (.func g [t, s]) :=
            fun t ht _ s => ⟨[t], by
              simp [acMerge, MergeForm.toMerge, Merge.linear, linSplit_other ht, linSplit_app]⟩
          -- a normal `g(t, e)` has an atom of `f` as its base
          have hbase : ∀ t e : GTerm TSig, Canon P.top (.func g [t, e]) →
              ¬ Spine.IsApp g t ∧ ACU.IsAtom f u t ∧ ACU.IsAtom f u (.func g [t, e]) := by
            intro t e hc
            obtain ⟨-, -, -, -, hb, hga⟩ := (canon_act_iff hgl hgf').mp hc
            exact ⟨hga, hb, fun ⟨_, _, he⟩ => hgf (GTerm.func.inj he).1,
              fun he => hgu (GTerm.func.inj he).1⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
          rcases hc with rfl | rfl | rfl
          · have hr := hroot (.func g [pv 2, pv 1]) (by simp [oneLeft]) (by simp [oneLeft])
            simp only [Variant.RootNormal] at hr
            simp only [oneLeft, List.map_cons, List.map_nil]
            rw [hr]
            intro he
            have hcf := hcanon _ _ (cn _) (hr ▸ cn _) he
            obtain ⟨hga, ht, hB⟩ := hbase _ _ (hr ▸ cn _)
            exact canon_not_mergeable hop hM hcf ht hB (hatom _ hga ht _)
          · have hr := hroot (.func g [pv 2, pv 0]) (by simp [oneRight]) (by simp [oneRight])
            simp only [Variant.RootNormal] at hr
            simp only [oneRight, List.map_cons, List.map_nil]
            rw [hr]
            intro he
            have hcf := hcanon _ _ (hr ▸ cn _) (cn _) he
            obtain ⟨hga, ht, hB⟩ := hbase _ _ (hr ▸ cn _)
            obtain ⟨k, hk1, hk2⟩ := hatom _ hga ht (norm P.top ((pv 0).eval σ))
            exact canon_not_mergeable hop hM hcf hB ht ⟨k, hk2, hk1⟩
          · simp only [oneBoth, List.map_cons, List.map_nil]
            intro he
            have hcf := hcanon _ _ (cn _) (cn _) he
            have ht := canon_last hop hM hcf
            refine canon_not_mergeable hop hM hcf ht ht ?_
            generalize norm P.top ((pv 2).eval σ) = t
            by_cases hga : Spine.IsApp g t
            · obtain ⟨b, e, rfl⟩ := hga
              exact ⟨[b], by simp [acMerge, MergeForm.toMerge, Merge.linear, linSplit_app]⟩
            · exact ⟨[t], by simp [acMerge, MergeForm.toMerge, Merge.linear, linSplit_other hga]⟩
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
    | some (.rule R), hms =>
        obtain ⟨hok, rfl⟩ := mergeCases_rule hms
        simp only [List.mem_singleton] at hc
        subst hc
        exact ruleCase_rewrites h ht hl hok σ hroot
    | some (.fn _), hms => simp [mergeCases] at hms

/-! ## The table of a sum that never cancels, for sort conditions -/

/-- What a table of a sum for sort conditions is. -/
theorem sortTable?_spec {V : SymbolVariants TSig} (hV : sortTable? P f u m = some V) :
    ∃ ms, (m = none ∧ ms = [] ∨ (∃ g n i h' one, m = some (.linear g n i h' one) ∧
        P.keepsArgs g = true ∧ ms = [sumMerged f g n]) ∨
        ∃ R g ps, m = some (.rule R) ∧ R.result = .func g ps ∧ ruleMergeOk P f u R = true ∧
          P.keepsArgs g = true ∧ g ≠ u ∧ ms = [sumMerged f g ps.length]) ∧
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
        · next hin => cases hV; exact ⟨_, .inr (.inl ⟨g, n, i, h', one, rfl, hg, rfl⟩), rfl, hin⟩
        · cases hV
  · simp at hV
  · cases hres : R.result with
    | func g ps =>
        dsimp only at hV
        rw [hres] at hV
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hV
        by_cases hc : (ruleMergeOk P f u R = true ∧ P.keepsArgs g = true) ∧ ¬g = u
        · simp only [hc, and_self, not_false_eq_true, ↓reduceIte, Option.bind_some] at hV
          split at hV
          · next hin =>
              cases hV
              exact ⟨_, .inr (.inr ⟨R, g, ps, rfl, hres, hc.1.1, hc.1.2, hc.2, rfl⟩), rfl, hin⟩
          · cases hV
        · simp [hc] at hV
    | metaVar _ | fresh _ | const _ => dsimp only at hV; rw [hres] at hV; simp at hV
  · simp at hV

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
    rcases hms with ⟨rfl, -⟩ | ⟨g, n, i, h', one, rfl, hg, rfl⟩ |
      ⟨R, g, ps, rfl, hres, hok, hg, hgu, rfl⟩
    · exact absurd hxy (not_mergeable_noKeys x y)
    · obtain ⟨r, hr, xs, rfl, hxs⟩ := linear_kept_combine hg hxy
      exact ⟨_, hr, g, n, by simp, xs, rfl, hxs⟩
    · obtain ⟨r, hr, xs, rfl, hxs⟩ :=
        rule_kept_combine (ruleMergeOk_spec hok).2.2.2.1 hres hg hgu hxy
      exact ⟨_, hr, g, ps.length, by simp, xs, rfl, hxs⟩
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
  · rcases hms with ⟨-, rfl⟩ | ⟨g, n, -, -, -, -, -, rfl⟩ | ⟨-, g, ps, -, -, -, -, -, rfl⟩
    · cases hc
    all_goals
      simp only [List.mem_singleton] at hc
      subst hc
      simp [sumMerged] at hmk

end Tamalean.Metatheory.Theories.SymbolNormalizer
