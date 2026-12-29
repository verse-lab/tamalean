module

public import Tamalean.Metatheory.Theories.DHGroup.NormalizeSpec
public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theory.VariantsSound

/-!
# The DH group, described per symbol

`perSymbol S`: `mult` is an abelian group's product with the inverse `inv` and the unit `one`
(`SymbolNorm.group`, Lankford normal forms); `exp` is the group's action on bases with the
absorbing base `DH-neutral` (`RootForm.action`); `one` and `DH-neutral` are kept.

The laws are the table's (`symbol_normalizer_laws`): rules 1 to 3 are the action's, 8 and 9 the
group's axioms, and the group agrees on Lankford's rules 4 to 13.  The table has its laws for the
specification's axioms too, which are its own equations (`laws_spec`), so the thirteen rules and
the axioms prove the same equalities (`equationalEq_iff_spec`): the engine implements the
specification's Diffie–Hellman (`impl`).  The engine's own normalizer `top S` is the table's on
every term (`top_eq`), and its gates and AC declaration are the table's, so the rewrite theory
(`rtheory`) takes its laws, its group of exponents, its tower head and its variants of
exponentiation, which the search splits on, from the table.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup Tamalean.Engine.Theories.DHGroup
open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
  Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **The DH group, described per symbol.** -/
def perSymbol : SymbolNormalizer TSig where
  entries := [(S.exp, .root (.action (.group S.mult S.inv S.one) S.neutral none)),
    (S.mult, .group S.inv S.one none),
    (S.inv, .inverse S.mult S.one), (S.one, .kept), (S.neutral, .kept)]
  nodup := S.distinct

/-! ## The table -/

theorem lookup_exp :
    (perSymbol S).lookup S.exp =
      some (.root (.action (.group S.mult S.inv S.one) S.neutral none)) :=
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
  simp only [SymbolNormalizer.isOpaque, perSymbol, opaqueGate, List.any_cons, List.any_nil,
    Bool.or_false, beq_eq, Bool.not_or]
  simp only [eq_comm (a := f), Bool.and_assoc]

theorem shapeSafe_eq : shapeGate S = (perSymbol S).shapeSafe := by
  funext f
  simp only [SymbolNormalizer.shapeSafe, perSymbol, shapeGate, List.any_cons, List.any_nil,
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
    | [b, e] => rw [top_exp]; exact (actionTop_none (X := .group S.mult S.inv S.one) rfl).symm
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

/-! ## The facts per symbol -/

/-- **The DH group's facts per symbol**, from its table. -/
theorem laws :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) (eqsWithoutAC S) := by
  symbol_normalizer_laws [perSymbol, eqsWithoutAC]

/-! ## The certificate and the rewrite theory -/

/-- **`top` is a certified normalizing constructor for the DH group**, from the table. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) := by
  rw [top_eq]; exact SymbolNormalizer.cert (laws S)

theorem dhgNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (dhgNorm S) :=
  isNormalizingFor (top_cert S)

theorem dhgNorm_idempotent (t : GTerm TSig) : dhgNorm S (dhgNorm S t) = dhgNorm S t :=
  norm_idempotent (top_cert S).toSoundNormalizer t

/-! ## The specification's axioms -/

open GTermPattern (x y z) in
/-- The specification's Diffie–Hellman equations at `S` (`Spec.Theories.DHGroup.theory`): AC of
`mult` and five axioms. -/
def specEquations : Equations TSig :=
  Spec.Theories.AC.equations S.mult ++
  [ (.func S.exp [.func S.exp [x, y], z], .func S.exp [x, .func S.mult [y, z]]),
    (.func S.exp [x, .func S.one []], x),
    (.func S.mult [x, .func S.one []], x),
    (.func S.mult [x, .func S.inv [x]], .func S.one []),
    (.func S.exp [.func S.neutral [], x], .func S.neutral []) ]

/-- **The table's laws for the specification's axioms**, which are the table's own equations. -/
theorem laws_spec : LawfulSymbolNormalizer (perSymbol S) (specEquations S) := by
  symbol_normalizer_laws [perSymbol, specEquations]

/-- **Tamarin's thirteen rules and the specification's axioms prove the same equalities**: one
normalizer decides both. -/
theorem equationalEq_iff_spec (s t : GTerm TSig) :
    EquationalEq (EquationalTheory.equations S) s t ↔ EquationalEq (specEquations S) s t :=
  have h : NormalizerCert (specEquations S) (top S) := by
    rw [top_eq]; exact SymbolNormalizer.cert (laws_spec S)
  (dhgNorm_isNormalizingFor S s t).trans (isNormalizingFor h s t).symm

open Spec.Theories.DHGroup in
/-- **The specification's Diffie–Hellman**: in a signature that interprets it, its five
declarations, at which the thirteen rules prove what its equations prove. -/
instance impl : TheoryImpl Spec.Theories.DHGroup.theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ exp.sym, ρ mult.sym, ρ inv.sym, ρ one.sym, ρ neutral.sym,
      ι.nodup_map (l := [exp.sym, mult.sym, inv.sym, one.sym, neutral.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ s t := Iff.comm.mp (equationalEq_iff_spec _ s t)

/-- **The DH group as a rewrite theory modulo AC**: the table's laws, group of exponents, tower
head `exp` and variants of exponentiation, run by the engine's own `top S` and gates. -/
def rtheory : RTheory TSig :=
  SymbolNormalizer.rtheoryWith (laws S) (AC.acSpec₁ S.mult) (acSpec_eq S) (top S) (top_eq S)
    (opaqueGate S) (isOpaque_eq S) (shapeGate S) (shapeSafe_eq S)

/-- Its one table of variants is exponentiation's. -/
theorem rtheory_variants : (rtheory S).variants = [expVariants S] := by
  have hg : (perSymbol S).groupAtB S.mult S.inv S.one = true := by
    simp [Engine.SymbolNormalizer.groupAtB, lookup_mult, lookup_inv, lookup_one]
  have hn : (perSymbol S).keepsArgs S.neutral = true := by
    simp [Engine.SymbolNormalizer.keepsArgs, perSymbol]
  have hin : (expVariants S).inTheory (perSymbol S).isOpaque = true := by
    rw [← isOpaque_eq]
    simp [SymbolVariants.inTheory, expVariants, Engine.SymbolNormalizer.actionTable,
      Engine.SymbolNormalizer.actionUnitExponent, Engine.SymbolNormalizer.actionNeutralBase,
      Engine.SymbolNormalizer.actionCollapse, Engine.SymbolNormalizer.actionTower,
      Engine.SymbolNormalizer.actionIrreducible, Variant.patterns, patInTheory, patInTheoryList,
      opaqueGate]
  show (perSymbol S).variants ++ (perSymbol S).actionVariants = _
  rw [Engine.SymbolNormalizer.variants, Engine.SymbolNormalizer.actionVariants]
  simp only [perSymbol, List.filterMap_cons, List.filterMap_nil]
  simp only [perSymbol] at hg hn hin
  simp [hg, hn, hin]

theorem rtheory_rNorm : (rtheory S).rNorm = dhgNorm S := rfl

theorem rtheory_equations : (rtheory S).equations = EquationalTheory.equations S := rfl

/-- **The DH group is composable**, from its table. -/
theorem rtheory_composable : (rtheory S).Composable :=
  have h := SymbolNormalizer.rtheoryWith_composable (laws S) _ (acSpec_eq S) _ (top_eq S) _
    (isOpaque_eq S) _ (shapeSafe_eq S)
  ⟨h.topCanon, h.alien_subterm, h.equations_inTheory⟩

/-- **The layer-atom law**, from its table: at a symbol of the DH group, a layer atom of the
result is one of an argument. -/
theorem rtheory_layerAtomsClosed :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top :=
  SymbolNormalizer.rtheoryWith_layerAtomsClosed (laws S) _ (acSpec_eq S) _ (top_eq S) _
    (isOpaque_eq S) _ (shapeSafe_eq S)

end Tamalean.Metatheory.Theories.DHGroup
