module

public import Tamalean.Metatheory.Theories.DHModule.NormalizeSpec
public import Tamalean.Metatheory.Theories.DHModule.Atoms
public import Tamalean.Metatheory.Theories.PerSymbol
-- Privately: it brings Mathlib's `MvPolynomial` notation (see `NormalizeSpec`).
import Tamalean.Metatheory.Theories.DHModule.Polynomial

/-!
# The module, described per symbol

`perSymbol S`: `add` is an abelian group's sum with the inverse `neg` and the unit `zero`
(`SymbolNorm.group`); `mult` is a commutative ring's product over it with the unit `one`
(`SymbolNorm.ring`); `gmult` is associative and commutative with the unit `DH-neutral` and the
merge linear in `exp`'s second argument over `add`, `gmult(exp(x, y), exp(x, z)) ⇒ exp(x, y + z)`,
an atom `b` of another shape standing for `exp(b, one)` (`MergeForm.linear`); `exp` is the ring's
action on bases, distributing over `gmult` (`RootForm.action`); `zero`, `one` and `DH-neutral` are
kept.  When the sum of two exponents is `zero`, the action makes the merge `DH-neutral`, and the
sum drops it.

The engine's `top S` is the table's on normal arguments (`top_eq_of_canon`).  At `gmult` the engine
inserts the factors of one argument into those of the other, and the table inserts all of them
into none; both are sorted lists of factors over distinct bases with the same sums of exponents,
so they are equal (`gmultTop_eq`, by the merge's laws on the engine's normal forms,
`linearLaws`).  Hence both have the same normal forms (`canon_iff`) and normalize alike
(`norm_eq`).  The table's laws (`laws`) are its primitives', the action's and the merge's
(`linearLaws_table`), and both sides of each rule have one normal form by the module's agreement.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.DHModule

open Tamalean.Spec.Theories.DHModule Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly)

variable {TSig : GTermSignature}

/-! ## Constructors that agree on normal arguments -/

section Agree

variable {nm nm' : NormConstructor TSig}
  (h : ∀ f args, (∀ a ∈ args, Canon nm a) → nm f args = nm' f args)
include h

/-- Two constructors that agree on the first's canonical arguments have the same canonical
terms. -/
theorem canon_iff_of_agree : ∀ t : GTerm TSig, Canon nm t ↔ Canon nm' t
  | .fresh _ => Iff.rfl
  | .const _ => Iff.rfl
  | .func f args => by
      have ih : ∀ a ∈ args, (Canon nm a ↔ Canon nm' a) := fun a _ => canon_iff_of_agree a
      rw [canon_func, canon_func]
      constructor
      · rintro ⟨ha, hf⟩
        exact ⟨fun a hm => (ih a hm).mp (ha a hm), (h f args ha).symm.trans hf⟩
      · rintro ⟨ha, hf⟩
        have ha' : ∀ a ∈ args, Canon nm a := fun a hm => (ih a hm).mpr (ha a hm)
        exact ⟨ha', (h f args ha').trans hf⟩

/-- … and normalize alike, when the first sends canonical arguments to canonical results. -/
theorem norm_eq_of_agree (htop : TopCanon nm) : ∀ t : GTerm TSig, norm nm t = norm nm' t
  | .fresh _ => rfl
  | .const _ => rfl
  | .func f args => by
      rw [norm_func, norm_func]
      have hm : args.map (norm nm) = args.map (norm nm') :=
        List.map_congr_left fun a _ => norm_eq_of_agree htop a
      rw [← hm]
      exact h f _ fun a ha => by
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        exact Normalization.canon_norm htop q

end Agree

variable (S : Symbols TSig)

/-- The exponents of the scalar action: the exponent ring. -/
abbrev exps : Exponents TSig := .ring S.add S.neg S.zero S.mult S.one

/-- **The module, described per symbol.** -/
def perSymbol : PerSymbol TSig where
  entries := [(S.add, .group S.neg S.zero none), (S.neg, .inverse S.add S.zero),
    (S.zero, .kept), (S.mult, .ring S.add S.neg S.zero S.one), (S.one, .kept),
    (S.exp, .root (.action (exps S) S.neutral (some S.gmult))), (S.neutral, .kept),
    (S.gmult, .ac S.neutral (some (.linear S.exp 2 1 S.add (some S.one))))]
  nodup := S.distinct

/-! ## The table -/

theorem lookup_add : (perSymbol S).lookup S.add = some (.group S.neg S.zero none) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_neg : (perSymbol S).lookup S.neg = some (.inverse S.add S.zero) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_zero : (perSymbol S).lookup S.zero = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_mult : (perSymbol S).lookup S.mult = some (.ring S.add S.neg S.zero S.one) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_one : (perSymbol S).lookup S.one = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_exp :
    (perSymbol S).lookup S.exp = some (.root (.action (exps S) S.neutral (some S.gmult))) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_neutral : (perSymbol S).lookup S.neutral = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_gmult : (perSymbol S).lookup S.gmult =
    some (.ac S.neutral (some (.linear S.exp 2 1 S.add (some S.one)))) :=
  lookup_of_mem (by simp [perSymbol])

private theorem beq_eq (a b : TSig.FunSym) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem isOpaque_eq : opaqueGate S = (perSymbol S).isOpaque := by
  funext f
  simp only [PerSymbol.isOpaque, perSymbol, opaqueGate, List.any_cons, List.any_nil,
    Bool.or_false, beq_eq, Bool.not_or]
  simp only [eq_comm (a := f), Bool.and_assoc]

theorem layer_eq : layer (perSymbol S) = modLayer S := by
  funext f; simp [layer, modLayer, isOpaque_eq]

theorem acSpec_eq : acSpec S = (perSymbol S).acSpec := rfl

theorem baseTop_add (a b : GTerm TSig) :
    (perSymbol S).baseTop S.add [a, b] = gmul S.add S.neg S.zero a b := by
  rw [baseTop_of_lookup (lookup_add S)]; rfl

/-- The action is the engine's scalar action. -/
theorem actionTop_eq (b e : GTerm TSig) :
    actionTop (exps S) S.neutral (some S.gmult) S.exp b e = expTop S b e := by
  unfold actionTop expTop
  by_cases h0 : e = .func S.zero []
  · simp [Exponents.isZero, h0]
  · simp only [Exponents.isZero, h0, decide_false, Bool.false_eq_true, ite_false]
    congr 2
    exact List.map_congr_left fun c _ => by simp [DHRing.expTop, h0]; rfl

/-- At `exp`, the table is the engine on every term. -/
theorem baseTop_exp (args : List (GTerm TSig)) :
    (perSymbol S).baseTop S.exp args = top S S.exp args := by
  rw [baseTop_of_lookup (lookup_exp S)]
  match args with
  | [b, e] => rw [top_exp]; exact actionTop_eq S b e
  | [] => rfl
  | [a] =>
      refine (top_id S _ _ (by simp) fun h => ?_).symm
      have hd := S.distinct; rw [h.1] at hd; simp at hd
  | _ :: _ :: _ :: _ => rfl

theorem top_exp_eq (args : List (GTerm TSig)) :
    (perSymbol S).top S.exp args = top S S.exp args := by
  rw [← baseTop_exp, top_root (lookup_exp S), baseTop_of_lookup (lookup_exp S)]; rfl

/-- **Away from a binary `gmult`, the engine's normalizer is the table's**, on every term. -/
theorem top_eq_off (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ (f = S.gmult ∧ args.length = 2)) : top S f args = (perSymbol S).top f args := by
  have hd := S.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨an, az, am, ao, ae, au, ag⟩, ⟨nz, nm, no, nE, nu, ng⟩, ⟨zm, zo, ze, zu, zg⟩,
    ⟨mo, me, mu, mg⟩, ⟨oe, ou, og⟩, ⟨eu, eg⟩, ug⟩ := hd
  by_cases hA : f = S.add
  · subst hA
    match args with
    | [a, b] => rw [top_add, top_group (lookup_add S)]
    | [] => rw [top_group_of_length (lookup_add S) (by simp)]; rfl
    | [a] =>
        rw [top_group_of_length (lookup_add S) (by simp), top_id S _ _ (by simp) (by simp [an])]
    | _ :: _ :: _ :: _ => rw [top_group_of_length (lookup_add S) (by simp)]; rfl
  by_cases hN : f = S.neg
  · subst hN
    match args with
    | [a] => rw [top_neg, top_inverse (lookup_neg S) (lookup_add S)]
    | [] => rw [top_inverse_of_length (lookup_neg S) (by simp)]; rfl
    | [a, b] =>
        rw [top_inverse_of_length (lookup_neg S) (by simp),
          top_id S _ _ (by simp [Ne.symm an, nm, nE, ng]) (by simp)]
    | _ :: _ :: _ :: _ => rw [top_inverse_of_length (lookup_neg S) (by simp)]; rfl
  by_cases hM : f = S.mult
  · subst hM
    match args with
    | [a, b] => rw [top_mult, PerSymbol.top_ring (lookup_mult S)]; rfl
    | [] => rw [top_ring_of_length (lookup_mult S) (by simp)]; rfl
    | [a] =>
        rw [top_ring_of_length (lookup_mult S) (by simp),
          top_id S _ _ (by simp) (by simp [Ne.symm nm])]
    | _ :: _ :: _ :: _ => rw [top_ring_of_length (lookup_mult S) (by simp)]; rfl
  by_cases hE : f = S.exp
  · subst hE; exact (top_exp_eq S args).symm
  by_cases hG : f = S.gmult
  · subst hG
    have hl : args.length ≠ 2 := fun hl => h ⟨rfl, hl⟩
    rw [top_ac_of_length (lookup_gmult S) hl]
    exact top_id S _ _ (by simp [hl]) (by simp [Ne.symm ng])
  rw [top_id S f args (by simp [hA, hM, hE, hG]) (by simp [hN])]
  by_cases hz : f = S.zero
  · subst hz; exact (top_kept (lookup_zero S) args).symm
  by_cases ho : f = S.one
  · subst ho; exact (top_kept (lookup_one S) args).symm
  by_cases hu : f = S.neutral
  · subst hu; exact (top_kept (lookup_neutral S) args).symm
  refine (top_of_isOpaque ?_ args).symm
  rw [← isOpaque_eq]
  simp [opaqueGate, hA, hN, hz, hM, ho, hE, hu, hG]

/-! ## The merge at `gmult` -/

/-- The merge at `gmult`. -/
abbrev gmerge : Merge TSig :=
  Merge.linear (perSymbol S).baseTop S.neutral S.exp 2 1 S.add (some S.one)

/-- An atom's key is its base, its value its exponent. -/
theorem linSplit_eq (t : GTerm TSig) :
    linSplit S.exp 2 1 (some S.one) t = some ([fbase S.exp t], fexp S.exp S.one t) := by
  by_cases h : Spine.IsApp S.exp t
  · obtain ⟨b, p, rfl⟩ := h
    simp [linSplit, gSplit, argSplit]
  · rw [fbase_of_not h, fexp_of_not h]
    cases hs : gSplit S.exp 2 1 t with
    | some q =>
        obtain ⟨k, v⟩ := q
        obtain ⟨ht, hk⟩ := gSplit_some hs
        match k, hk with
        | [b], _ => exact absurd ⟨b, v, ht⟩ h
    | none => simp [linSplit, hs]

theorem key_eq (t : GTerm TSig) : (gmerge S).key t = some [fbase S.exp t] := by
  simp [Merge.linear, linSplit_eq]

/-- On a base, the scalar action is the factor over it. -/
theorem expTop_base {b s : GTerm TSig} (hb : IsBase S b) (h0 : s ≠ .func S.zero []) :
    expTop S b s = mkF S.exp S.one b s := by
  rw [expTop_atom ⟨hb.2.1, hb.2.2.2⟩ h0]
  unfold mkF; split
  · rename_i h1; subst h1; exact DHRing.expTop_one _ b
  · rename_i h1
    rw [DHRing.expTop_of_ne _ h0]
    exact DHMonoid.expTop_other h1 hb.2.2.2 hb.2.2.1

theorem mkF_ne_neutral {b p : GTerm TSig} (hb : IsBase S b) :
    mkF S.exp S.one b p ≠ .func S.neutral [] := by
  unfold mkF; split
  · exact hb.2.2.2
  · intro h; exact S.exp_ne_neutral (GTerm.func.inj h).1

/-- The merge of a factor with an atom: the factor over its base with the sum of both exponents,
none when that is `zero`. -/
theorem combine_eq {g f : GTerm TSig} (hg : IsFactor S g) :
    (gmerge S).combine g f =
      if gmul S.add S.neg S.zero (fexp S.exp S.one g) (fexp S.exp S.one f) = .func S.zero [] then
        none
      else some (mkF S.exp S.one (fbase S.exp g)
        (gmul S.add S.neg S.zero (fexp S.exp S.one g) (fexp S.exp S.one f))) := by
  rw [linear_combine (linSplit_eq S g) (linSplit_eq S f), baseTop_add]
  unfold linBuild
  simp only [argPut, baseTop_exp, top_exp]
  by_cases h0 : gmul S.add S.neg S.zero (fexp S.exp S.one g) (fexp S.exp S.one f) = .func S.zero []
  · simp [h0, expTop]
  · rw [expTop_base S hg.base h0, ite_eq_right (mkF_ne_neutral S hg.base), ite_eq_right h0]

/-- **The engine's insertion is the merge's**, into factors. -/
theorem ins_eq_merge (f : GTerm TSig) : ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, IsFactor S v) →
    ins S f L = (gmerge S).ins f L
  | [], _ => rfl
  | g :: gs, hL => by
      have hg := hL g (by simp)
      have hm : (gmerge S).mergeable g f = decide (fbase S.exp f = fbase S.exp g) := by
        simp [Merge.mergeable, key_eq]
      simp only [ins, Merge.ins, hm]
      by_cases hb : fbase S.exp f = fbase S.exp g
      · simp only [hb, decide_true, ite_true, combine_eq S hg,
          DHGroup.gmul_comm (fexp S.exp S.one f)]
        split <;> rfl
      · have ih := ins_eq_merge f (L := gs) fun v hv => hL v (List.mem_cons_of_mem _ hv)
        simp only [hb, decide_false, Bool.false_eq_true, ite_false, ih]

theorem foldr_eq_merge {R : List (GTerm TSig)} (hR : ∀ v ∈ R, IsFactor S v)
    (hn : (R.map (fbase S.exp)).Nodup) : ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, IsFactor S v) →
    L.foldr (ins S) R = L.foldr (gmerge S).ins R
  | [], _ => rfl
  | b :: L, hL => by
      have hL' : ∀ v ∈ L, IsFactor S v := fun v hv => hL v (by simp [hv])
      rw [List.foldr_cons, List.foldr_cons, ← foldr_eq_merge hR hn hL']
      exact ins_eq_merge S b (foldr_spec hR hn hL').1

/-- Factors over distinct bases have no two of one key. -/
theorem noMerge_of_nodup {L : List (GTerm TSig)} (hn : (L.map (fbase S.exp)).Nodup) :
    NoMerge (gmerge S) L :=
  (List.pairwise_map.mp hn).imp fun hne ⟨k, ha, hb⟩ => by
    rw [key_eq] at ha hb
    exact hne (List.singleton_inj.mp (Option.some.inj (ha.trans hb.symm)))

/-- A canonical atom of `gmult` is a factor. -/
theorem isFactor_of_atom {a : GTerm TSig} (ha : Canon (top S) a)
    (hat : ACU.IsAtom S.gmult S.neutral a) : IsFactor S a := by
  obtain ⟨L, -, hL, -, rfl⟩ := isGrp_of_canon S ha
  match L, hL, hat with
  | [], _, hat => exact absurd rfl hat.2
  | [v], hL, _ => exact hL v (by simp)
  | _ :: _ :: _, _, hat => exact absurd (isApp_encode S (by simp)) hat.1

/-- **What the merge at `gmult` needs**, on the engine's normal forms. -/
theorem linearLaws : LinearLaws (perSymbol S) (EquationalTheory.equations S) (Canon (top S))
    S.gmult S.neutral S.exp 2 1 S.add S.zero (some S.one) where
  sum := sumLaws_groupOf (lookup_add S) (lookup_neg S) (lookup_zero S)
    (hasGroup_of_mem (fun _ he => ringEqs_subset S ((ExpRing.hasACU_add S.toRing).ac he))
      fun _ he => ringEqs_subset S (by
        simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [ExpRing.eqs, ExpRing.eqsWithoutAC]))
    (top_add S) (top_neg S) (top_nil S S.zero)
  sub _ h := canon_args h
  linear k a b hk := by
    match k, hk with
    | [c], _ => exact eq_gmult_exp S c a b
  one_eq o ho t := by cases ho; exact (eq_exp_one S t).symm
  one_canon o ho := by cases ho; exact canon_func.mpr ⟨by simp, rfl⟩
  one_layer o ho := by cases ho; exact layer_of_lookup (lookup_one S)
  equal args := by rw [baseTop_exp]; exact top_stays_equal S S.exp args
  atoms args v hv := by
    rw [baseTop_exp, layer_eq] at hv
    rw [layer_eq]
    exact top_layerAtomsClosed S S.exp (by simp [modLayer, opaqueGate]) args v hv
  g_layer := layer_of_lookup (lookup_exp S)
  readback a k v ha hs := by
    rw [linSplit_eq] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have hf := isFactor_of_atom S ha.1 ha.2
    rw [show argPut 1 (fexp S.exp S.one a) [fbase S.exp a] = [fbase S.exp a, fexp S.exp S.one a]
      from rfl, baseTop_exp, top_exp, expTop_base S hf.base hf.ne_zero]
    exact hf.eq.symm
  build a k v s ha hs hsc := by
    rw [linSplit_eq] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    have hB := (isFactor_of_atom S ha.1 ha.2).base
    rw [show argPut 1 s [fbase S.exp a] = [fbase S.exp a, s] from rfl, baseTop_exp, top_exp]
    by_cases h0 : s = .func S.zero []
    · exact ⟨fun _ => h0, fun h => absurd (by simp [h0, expTop]) h⟩
    rw [expTop_base S hB h0]
    have hf : IsFactor S (mkF S.exp S.one (fbase S.exp a) s) :=
      ⟨_, s, hB, isPoly_of_canon S hsc, h0, rfl⟩
    refine ⟨fun h => absurd h (mkF_ne_neutral S hB), fun _ => ⟨⟨hf.canon, hf.atom⟩, ?_⟩⟩
    rw [linSplit_eq, fbase_mkF hB.2.2.1, fexp_mkF hB.2.2.1]

/-- **At `gmult`, the engine's product of normal forms is the table's.** -/
theorem gmultTop_eq {a b : GTerm TSig} (ha : Canon (top S) a) (hb : Canon (top S) b) :
    gmultTop S a b = (gmerge S).sum S.gmult S.neutral a b := by
  have hM := linear_laws (linearLaws S)
  obtain ⟨La, -, hLa, hna, rfl⟩ := isGrp_of_canon S ha
  obtain ⟨Lb, -, hLb, -, rfl⟩ := isGrp_of_canon S hb
  have hQ : ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, IsFactor S v) →
      ∀ v ∈ L, Canon (top S) v ∧ ACU.IsAtom S.gmult S.neutral v :=
    fun hL v hv => ⟨(hL v hv).canon, (hL v hv).atom⟩
  have hLab : ∀ v ∈ La ++ Lb, IsFactor S v := List.forall_mem_append.mpr ⟨hLa, hLb⟩
  unfold gmultTop Merge.sum
  rw [IsGrp.xflat_eq hLa, IsGrp.xflat_eq hLb, foldr_eq_merge S hLa hna hLb]
  have hX := forall_foldr_ins_Q hM (hQ hLa) (hQ hLb)
  have hY := forall_foldr_ins_Q hM (R := []) (by simp) (hQ hLab)
  congr 1
  refine eq_of_denEq (insertAll_sorted _ sorted_nil) (insertAll_sorted _ sorted_nil)
    (noMerge_perm (perm_insertAll_nil _).symm
      (noMerge_foldr hM (hQ hLa) (noMerge_of_nodup S hna) (hQ hLb)))
    (noMerge_perm (perm_insertAll_nil _).symm
      (noMerge_foldr hM (by simp) (by simp [NoMerge]) (hQ hLab))) ?_
  have hY' := denEq_foldr hM (R := []) (by simp) (hQ hLab)
  rw [List.nil_append] at hY'
  exact ((DenEq.of_perm hM (perm_insertAll_nil _) fun v hv =>
      hX v ((perm_insertAll_nil _).subset hv)).trans (denEq_foldr hM (hQ hLa) (hQ hLb))).trans
    (hY'.symm.trans (DenEq.of_perm hM (perm_insertAll_nil _).symm hY))

/-- **The engine's normalizer is the table's on normal arguments.** -/
theorem top_eq_of_canon (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, Canon (top S) a) : top S f args = (perSymbol S).top f args := by
  by_cases hg : f = S.gmult ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := hg
    match args, hl with
    | [a, b], _ =>
        rw [top_gmult, top_ac (lookup_gmult S)]
        exact gmultTop_eq S (h a (by simp)) (h b (by simp))
  · exact top_eq_off S f args hg

/-- The engine and the table have the same normal forms. -/
theorem canon_iff (t : GTerm TSig) : Canon (top S) t ↔ Canon (perSymbol S).top t :=
  canon_iff_of_agree (top_eq_of_canon S) t

theorem canon_eq : Canon (top S) = Canon (perSymbol S).top :=
  funext fun t => propext (canon_iff S t)

/-- **The engine and the table normalize alike.** -/
theorem norm_eq (t : GTerm TSig) : norm (top S) t = norm (perSymbol S).top t :=
  norm_eq_of_agree (top_eq_of_canon S) (top_topCanon S) t

/-! ## The facts per symbol -/

/-- The ring's product has what the scalar action needs. -/
theorem expsLaws : ExpsLaws (perSymbol S) (EquationalTheory.equations S) (exps S) :=
  expsLaws_ring (hd := S.toRing.distinct) (har := S.toRing.arities) (lookup_mult S)
    (PerSymbol.ringOps (lookup_mult S) (lookup_add S) (lookup_neg S) (lookup_zero S) (lookup_one S))
    (ringEqs_subset S) (lookup_add S) (lookup_neg S) (lookup_zero S) (lookup_one S)

/-- Exponentiation's equations are the module's: exponentiation's four, and its distributing
over `gmult`. -/
theorem actionEquations_sub :
    ∀ e ∈ actionEquations S.exp (exps S) S.neutral (some S.gmult), e ∈ EquationalTheory.equations S := by
  intro e he
  simp only [actionEquations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl) | rfl) | rfl <;>
    simp [EquationalTheory.equations, eqsWithoutAC, DHRing.eqsWithoutAC, DHRing.expRules,
      modRules, Exponents.one, Exponents.mult]

/-- `add` is a group of normal forms. -/
theorem sumLaws_add : SumLaws (perSymbol S) (EquationalTheory.equations S)
    (Canon (perSymbol S).top) S.add S.zero :=
  sumLaws_group (lookup_add S) (lookup_neg S) (lookup_zero S)
    (hasGroup_of_mem (fun _ he => ringEqs_subset S ((ExpRing.hasACU_add S.toRing).ac he))
      fun _ he => ringEqs_subset S (by
        simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [ExpRing.eqs, ExpRing.eqsWithoutAC]))

theorem gmult_ne_exp : ∀ g, some S.gmult = some g → g ≠ S.exp := by
  rintro g ⟨⟩ h
  have hd := S.distinct; rw [h] at hd; simp at hd

/-- **The merge at `gmult` has what a linear merge needs**, as the action's. -/
theorem linearLaws_table : LinearLaws (perSymbol S) (EquationalTheory.equations S)
    (Canon (perSymbol S).top) S.gmult S.neutral S.exp 2 1 S.add S.zero (some S.one) :=
  linearLaws_action (lookup_exp S) (expsLaws S) (lookup_neutral S) (gmult_ne_exp S)
    (lookup_gmult S) (sumLaws_add S) (by simp [Exponents.isZero])
    (actionEqs_of_mem (actionEquations_sub S)) (hasACU_gmult S)
    fun k a b hk => match k, hk with | [c], _ => eq_gmult_exp S c a b

theorem symbolLaws (f : TSig.FunSym) (k : SymbolNorm TSig) (hl : (perSymbol S).lookup f = some k) :
    SymbolLaws (perSymbol S) (EquationalTheory.equations S) f k := by
  have hm := mem_of_lookup hl
  simp only [perSymbol, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨lookup_neg S, lookup_zero S, fun e he => ringEqs_subset S ?_, noKeys_laws,
      negLaws_noKeys⟩
    simp only [SymbolNorm.groupEquations, SymbolNorm.unitEquation, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [ExpRing.eqs, ExpRing.eqsWithoutAC]
  · exact ⟨none, lookup_add S⟩
  · trivial
  · refine ⟨lookup_add S, lookup_one S, S.toRing.distinct, S.toRing.arities,
      fun e he => ringEqs_subset S ?_⟩
    simp only [SymbolNorm.ringEquations, SymbolNorm.unitEquation, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [ExpRing.eqs, ExpRing.eqsWithoutAC]
  · trivial
  · exact rootLaws_action (lookup_exp S) (expsLaws S) (lookup_neutral S)
      (fun g hg => by
        cases hg
        exact ⟨_, ⟨lookup_gmult S, Or.inr ⟨S.add, rfl⟩⟩, linear_laws (linearLaws_table S)⟩)
      (actionEqs_of_mem (actionEquations_sub S)) (fun g hg => by cases hg; exact hasACU_gmult S)
  · trivial
  · exact ⟨unit_of_kept (lookup_neutral S), (hasACU_gmult S).unit, linear_laws (linearLaws_table S)⟩

/-- **The module's facts per symbol.** -/
theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) where
  equations e := by rw [← acSpec_eq]; exact .rfl
  rules_freshFree := rfl
  inTheory e he := by rw [← isOpaque_eq]; exact rtheory_equations_inTheory S e he
  symbols := symbolLaws S
  rules_agree e he σ _ := by
    rw [← norm_eq, ← norm_eq]
    exact top_equations_agree S e.1 e.2 (List.mem_append_right _ he) σ

end Tamalean.Metatheory.Theories.DHModule
