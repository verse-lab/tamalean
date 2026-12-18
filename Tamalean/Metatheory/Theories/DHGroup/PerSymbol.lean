module

public import Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
public import Tamalean.Metatheory.Theories.PerSymbol
public import Tamalean.Metatheory.Theory.VariantsSound

/-!
# The DH group, described per symbol

`perSymbol S`: `mult` is an abelian group's product with the inverse `inv` and the unit `one`
(`SymbolNorm.group`, Lankford normal forms); `exp` has a rule at the root, the DH monoid's
exponent layer over the group product (`expRule`, a function: the tower rule rewrites to an
`exp` node that the rule reads again); `one` and `DH-neutral` are kept.

The group's facts are the group kind's.  Exponentiation's are its own (`expLaws`): the rule
stays equal by rules 1 to 3, returns normal forms (`canon_expTop`), and brings in no layer atom
(`layerAtoms_expTop`); and rules 1 to 3 have one normal form on both sides (`laws`).  The
engine's own normalizer `top S` is the table's on every term (`top_eq`), and its gates and AC
declaration are the table's, so the rewrite theory (`rtheory`) takes its laws from the table, and
adds the tables the search reads: the variants of exponentiation, the group of exponents and the
tower head.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.DHGroup

open Tamalean.Spec.Theories.DHGroup Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.PerSymbol
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- Exponentiation at the root: the DH monoid's exponent layer over the group product. -/
def expRule (args : List (GTerm TSig)) : Option (GTerm TSig) :=
  match args with
  | [b, e] => some (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)
  | _ => none

/-- **The DH group, described per symbol.** -/
def perSymbol : PerSymbol TSig where
  entries := [(S.exp, .root (.fn (expRule S))), (S.mult, .group S.inv S.one none),
    (S.inv, .inverse S.mult S.one), (S.one, .kept), (S.neutral, .kept)]
  nodup := S.distinct

/-! ## The table -/

theorem lookup_exp : (perSymbol S).lookup S.exp = some (.root (.fn (expRule S))) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_mult : (perSymbol S).lookup S.mult = some (.group S.inv S.one none) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_inv : (perSymbol S).lookup S.inv = some (.inverse S.mult S.one) :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_one : (perSymbol S).lookup S.one = some .kept :=
  lookup_of_mem (by simp [perSymbol])

theorem lookup_neutral : (perSymbol S).lookup S.neutral = some .kept :=
  lookup_of_mem (by simp [perSymbol])

private theorem beq_eq (a b : TSig.FunSym) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem isOpaque_eq : opaqueGate S = (perSymbol S).isOpaque := by
  funext f
  simp only [PerSymbol.isOpaque, perSymbol, opaqueGate, List.any_cons, List.any_nil,
    Bool.or_false, beq_eq, Bool.not_or]
  simp only [eq_comm (a := f), Bool.and_assoc]

theorem shapeSafe_eq : shapeGate S = (perSymbol S).shapeSafe := by
  funext f
  simp only [PerSymbol.shapeSafe, perSymbol, shapeGate, List.any_cons, List.any_nil,
    Bool.or_false, beq_eq, SymbolNorm.keepsShape, Bool.not_true, Bool.not_false, Bool.and_true,
    Bool.and_false, Bool.not_or]
  simp only [eq_comm (a := f), Bool.and_assoc]

theorem acSpec_eq : AC.acSpec₁ S.mult = (perSymbol S).acSpec := rfl

/-- **The engine's normalizer is the table's**, on every term. -/
theorem top_eq : top S = (perSymbol S).top := by
  funext f args
  by_cases he : f = S.exp
  · subst he
    rw [top_root (lookup_exp S)]
    match args with
    | [b, e] => rw [top_exp]; rfl
    | [] => rfl
    | [a] => rw [top_id S _ _ (by simp) (by simp [S.exp_ne_inv])]; rfl
    | _ :: _ :: _ :: _ => rfl
  by_cases hm : f = S.mult
  · subst hm
    match args with
    | [a, b] => rw [top_mult, top_group (lookup_mult S)]
    | [] => rw [top_group_of_length (lookup_mult S) (by simp)]; rfl
    | [a] =>
        rw [top_group_of_length (lookup_mult S) (by simp),
          top_id S _ _ (by simp) (by simp [S.mult_ne_inv])]
    | _ :: _ :: _ :: _ => rw [top_group_of_length (lookup_mult S) (by simp)]; rfl
  by_cases hi : f = S.inv
  · subst hi
    match args with
    | [a] => rw [top_inv, top_inverse (lookup_inv S) (lookup_mult S)]
    | [] => rw [top_inverse_of_length (lookup_inv S) (by simp)]; rfl
    | [a, b] =>
        rw [top_inverse_of_length (lookup_inv S) (by simp),
          top_id S _ _ (by simp [Ne.symm S.mult_ne_inv, Ne.symm S.exp_ne_inv]) (by simp)]
    | _ :: _ :: _ :: _ => rw [top_inverse_of_length (lookup_inv S) (by simp)]; rfl
  rw [top_id S f args (by simp [hm, he]) (by simp [hi])]
  by_cases ho : f = S.one
  · subst ho; exact (top_kept (lookup_one S) args).symm
  by_cases hn : f = S.neutral
  · subst hn; exact (top_kept (lookup_neutral S) args).symm
  refine (top_of_isOpaque ?_ args).symm
  rw [← isOpaque_eq]
  simp [opaqueGate, he, hm, hi, ho, hn]

/-! ## Exponentiation -/

/-- **The exponent layer never brings in a layer atom**: it returns its base (`exp(b, one) = b`,
and `exp(exp(b', e'), e) = b'` when the exponents cancel), `DH-neutral`, or an `exp` node over the
base (or the base's base) and a product of exponents. -/
theorem layerAtoms_expTop {inT : TSig.FunSym → Bool} (hexp : inT S.exp = true)
    (hmT : inT S.mult = true) (hiT : inT S.inv = true) (hoT : inT S.one = true)
    (hnT : inT S.neutral = true) {b e u : GTerm TSig}
    (h : u ∈ layerAtoms inT (expTop S.exp S.one S.neutral (gmul S.mult S.inv S.one) b e)) :
    u ∈ layerAtoms inT b ∨ u ∈ layerAtoms inT e := by
  by_cases he : e = .func S.one []
  · subst he; rw [expTop_one] at h; exact Or.inl h
  by_cases hb : b = .func S.neutral []
  · subst hb; rw [expTop_neutral he, layerAtoms_func_in hnT] at h; simp at h
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    have hlift : ∀ w, (w ∈ layerAtoms inT b' ∨ w ∈ layerAtoms inT e') →
        w ∈ layerAtoms inT (.func S.exp [b', e']) := by
      intro w hw
      refine (mem_layerAtoms_func_in hexp).mpr ?_
      rcases hw with hw | hw
      · exact ⟨b', by simp, hw⟩
      · exact ⟨e', by simp, hw⟩
    rw [expTop_exp he] at h
    split at h
    · exact Or.inl (hlift u (Or.inl h))
    · obtain ⟨x, hx, hu⟩ := (mem_layerAtoms_func_in hexp).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl (hlift u (Or.inl hu))
      · rcases layerAtoms_gmul hmT hiT hoT hu with h' | h'
        · exact Or.inl (hlift u (Or.inr h'))
        · exact Or.inr h'
  · rw [expTop_other he hb hna] at h
    obtain ⟨x, hx, hu⟩ := (mem_layerAtoms_func_in hexp).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr hu

/-- **Exponentiation's facts as a rule at the root**: it stays equal by rules 1 to 3, returns
normal forms on normal arguments, and brings in no layer atom. -/
theorem expLaws : RootLaws (perSymbol S) (EquationalTheory.equations S) S.exp
    ((RootForm.fn (expRule S)).rewrite S.exp) where
  equal args t h := by
    match args, h with
    | [b, e], h =>
        cases h
        exact DHMonoid.expTop_stays_equal (eq_exp_one S) (eq_exp_neutral S) (eq_exp_exp S)
          (eq_gmul (hasGroup S)) b e
  normal args t hargs h := by
    match args, h with
    | [b, e], h =>
        cases h
        rw [← top_eq] at hargs ⊢
        exact canon_expTop S (hargs b (by simp)) (hargs e (by simp))
  layer args t h v hv := by
    match args, h with
    | [b, e], h =>
        cases h
        have hl : ∀ {g k}, (perSymbol S).lookup g = some k → layer (perSymbol S) g = true :=
          fun h => layer_of_lookup h
        rcases layerAtoms_expTop S (hl (lookup_exp S)) (hl (lookup_mult S)) (hl (lookup_inv S))
            (hl (lookup_one S)) (hl (lookup_neutral S)) hv with h' | h'
        · exact ⟨b, by simp, h'⟩
        · exact ⟨e, by simp, h'⟩

/-! ## The facts per symbol -/

/-- The group's axioms are among the DH group's rules 4 to 13 (Lankford's). -/
theorem groupEquations_sub :
    ∀ e ∈ SymbolNorm.groupEquations S.mult S.inv S.one, e ∈ EquationalTheory.equations S :=
  fun _ he => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (groupEquations_sub_lankford he))))

theorem symbolLaws (f : TSig.FunSym) (k : SymbolNorm TSig) (hl : (perSymbol S).lookup f = some k) :
    SymbolLaws (perSymbol S) (EquationalTheory.equations S) f k := by
  have hm := mem_of_lookup hl
  simp only [perSymbol, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact expLaws S
  · exact ⟨lookup_inv S, lookup_one S, groupEquations_sub S, noKeys_laws, negLaws_noKeys⟩
  · exact ⟨none, lookup_mult S⟩
  · trivial
  · trivial

/-- `top` maps canonical arguments to canonical results. -/
theorem top_topCanon : TopCanon (top S) :=
  fun f args h => canon_top S f args (Normalization.canonList_iff.mp h)

/-- **The DH group's facts per symbol.** -/
theorem laws : Laws (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) where
  equations e := by rw [← acSpec_eq]; exact .rfl
  rules_freshFree := rfl
  inTheory e he := by
    rw [← isOpaque_eq]
    have hin : ∀ g, (g = S.exp ∨ g = S.mult ∨ g = S.inv ∨ g = S.one ∨ g = S.neutral) →
        opaqueGate S g = false := by
      rintro g (rfl | rfl | rfl | rfl | rfl) <;> simp [opaqueGate]
    have hexp := hin S.exp (Or.inl rfl)
    have hmul := hin S.mult (Or.inr (Or.inl rfl))
    have hinv := hin S.inv (Or.inr (Or.inr (Or.inl rfl)))
    have hone := hin S.one (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hneu := hin S.neutral (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [EquationalTheory.equations, List.mem_append] at he
    rcases he with he | he
    · simp only [Tamalean.Spec.Theories.AC.equations, List.mem_cons, List.not_mem_nil,
        or_false] at he
      rcases he with rfl | rfl <;> simp [patInTheory, patInTheoryList, hmul]
    · simp only [eqsWithoutAC, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [patInTheory, patInTheoryList, hexp, hmul, hinv, hone, hneu]
  symbols := symbolLaws S
  rules_agree e he σ hσ := by
    rw [← top_eq] at hσ ⊢
    rcases List.mem_cons.mp he with rfl | he
    · -- 1. `exp(x, one) = x`
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq S _ (hσ _), top_exp, top_nil]
      exact expTop_one _
    rcases List.mem_cons.mp he with rfl | he
    · -- 2. `exp(DH-neutral, x) = DH-neutral`
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq S _ (hσ _), top_exp, top_nil]
      by_cases h : σ ⟨0⟩ = .func S.one []
      · rw [h, expTop_one]
      · exact expTop_neutral h
    rcases List.mem_cons.mp he with rfl | he
    · -- 3. `exp(exp(x, y), z) = exp(x, mult(y, z))`
      simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
        norm_func, canon_norm_eq S _ (hσ _), top_exp, top_mult]
      exact expTop_tower_canon S (hσ _) (hσ _) (hσ _)
    · -- 4. to 13., the group's
      exact agree_group (top_mult S) (top_inv S) (top_nil S S.one) (top_topCanon S) he σ

/-! ## The certificate and the rewrite theory -/

/-- **`top` is a certified normalizing constructor for the DH group**, from the table. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) := by
  rw [top_eq]; exact PerSymbol.cert (laws S)

theorem dhgNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (dhgNorm S) :=
  isNormalizingFor (top_cert S)

theorem dhgNorm_idempotent (t : GTerm TSig) : dhgNorm S (dhgNorm S t) = dhgNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

/-- **The DH group as a rewrite theory modulo AC**: the table's laws, run by the engine's own
`top S` and gates, with the variants of exponentiation (`expVariants`), the group of exponents
(`expGroup`) and the tower head `exp` (`top_towerTop`), which the search reads. -/
def rtheory : RTheory TSig :=
  { PerSymbol.rtheoryWith (laws S) (AC.acSpec₁ S.mult) (acSpec_eq S) (top S) (top_eq S)
      (opaqueGate S) (isOpaque_eq S) (shapeGate S) (shapeSafe_eq S) with
    towerHead := towerGate S
    towerHead_sound f h := by
      obtain rfl : f = S.exp := by simpa [towerGate] using h
      exact ⟨by simp [opaqueGate], top_towerTop S⟩
    variants := [expVariants S]
    variants_sound _ h := by
      rw [List.mem_singleton] at h
      subst h
      exact ⟨SymbolVariants.CoverIn.cover (top_expVariants S) (normalClosed S _),
        top_expVariants S,
        by simp [SymbolVariants.inTheory, expVariants, variantUnitExponent, variantNeutralBase,
          variantCollapse, variantTower, variantIrreducible, Variant.patterns, mv, patInTheory,
          patInTheoryList, opaqueGate], expVariants_rewrites S⟩
    groups := [expGroup S]
    groups_sound _ h := by
      rw [List.mem_singleton] at h
      subst h
      exact ⟨expGroup_law S, expGroup_degreeLaw S,
        by simp [SymbolGroup.inTheory, expGroup, opaqueGate]⟩
    torsionFree := torsionFreeGate
    torsionFree_sound _ h _ := by
      rw [List.mem_singleton] at h
      subst h
      exact expGroup_torsionFree S }

theorem rtheory_rNorm : (rtheory S).rNorm = dhgNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

/-- **The DH group is composable**, from its table. -/
theorem rtheory_composable : (rtheory S).Composable :=
  have h := PerSymbol.rtheoryWith_composable (laws S) _ (acSpec_eq S) _ (top_eq S) _
    (isOpaque_eq S) _ (shapeSafe_eq S)
  ⟨h.topCanon, h.alien_subterm, h.equations_inTheory⟩

/-- **The layer-atom law**, from its table: at a symbol of the DH group, a layer atom of the
result is one of an argument. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  PerSymbol.rtheoryWith_layerAtomsClosed (laws S) _ (acSpec_eq S) _ (top_eq S) _ (isOpaque_eq S) _
    (shapeSafe_eq S)

end Tamalean.Metatheory.Theories.DHGroup
