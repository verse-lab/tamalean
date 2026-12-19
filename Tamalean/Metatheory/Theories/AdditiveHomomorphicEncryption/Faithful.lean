module

public import Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption.NormalForm
public import Tamalean.Metatheory.Theories.ACU
import Tamalean.Metatheory.Theories.ExpRing.Steps
import Tamalean.Metatheory.ModuloE.EquationsSound
import Tamalean.Metatheory.Theory.NormalizationSpecSound

/-!
# The normalizer decides exactly the theory

`top` is a certified normalizing constructor for the theory's equations (`top_cert`), so two terms
are equal modulo the theory exactly when their normal forms are (`heNorm_isNormalizingFor`).

* **Sound** (`top_stays_equal`): both additions are groups (`hasGroup_of`, from AC, the unit and the
  inverse law), so `padd`, `pneg`, `hadd` and `hneg` nodes are the Diffie–Hellman group's steps.
  Encryption is a homomorphism of the groups: `henc(pzero, k) = hzero` and
  `henc(pneg(x), k) = hneg(henc(x, k))` follow from the homomorphism equation
  (`eq_henc_pzero`, `eq_henc_pneg`), so encrypting a signed sum is the signed sum of the
  encryptions (`eq_henc_senc`).  Decryption is that, read backwards, and the decryption equation.
* **Faithful** (`top_equations_agree`): both sides of every equation have one normal form.  The
  groups' equations hold for `gmul` and `ginv` on normal forms; the homomorphism holds since a
  ciphertext's coefficients are its plaintext's (`hencTop_hadd`); decryption reads the plaintext's
  coefficients back (`hdecTop_hencTop`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption

open Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
open Tamalean.Engine.Theories.DHGroup (SBag gadd gflat gNF gmul ginv nfPair)
open Tamalean.Engine.Theories.Xor (encode)
open Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## A group from AC, a unit and inverses -/

section Group

variable {E : Equations TSig} {op inv u : TSig.FunSym} (hA : ACU.HasACU E op u)
  (hinv : ∀ x, EquationalEq E (.func op [x, .func inv [x]]) (.func u []))
include hA hinv

theorem eq_inv_inv (x : GTerm TSig) : EquationalEq E (.func inv [.func inv [x]]) x := by
  -- `--x = --x + (x + -x) = x + (-x + --x) = x`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 op (.refl _) (hinv x).symm).trans ?_
  refine (ACU.eq_comm hA _ _).trans ?_
  refine (ACU.eq_assoc hA _ _ _).symm.trans ?_
  refine (ACU.congr2 op (.refl _) (hinv _)).trans ?_
  exact ACU.eq_unit hA x

theorem eq_inv_op (x y : GTerm TSig) :
    EquationalEq E (.func op [.func inv [x], .func inv [y]]) (.func inv [.func op [x, y]]) := by
  -- `-x + -y = ((-x + -y) + (x + y)) + -(x + y) = ((x + -x) + (y + -y)) + -(x + y) = -(x + y)`
  refine (ACU.eq_unit hA _).symm.trans ?_
  refine (ACU.congr2 op (.refl _) (hinv (.func op [x, y])).symm).trans ?_
  refine (ACU.eq_assoc hA _ _ _).trans ?_
  refine (ACU.congr2 op ((ExpRing.eq_middle_four hA _ _ _ _).trans
    (ACU.congr2 op ((ACU.eq_comm hA _ _).trans (hinv x))
      ((ACU.eq_comm hA _ _).trans (hinv y)))) (.refl _)).trans ?_
  refine (ACU.congr2 op (ACU.eq_unit hA _) (.refl _)).trans ?_
  exact ACU.eq_unit_left hA _

/-- **AC, a unit and inverses make a group** in the sense of the signed bags. -/
theorem hasGroup_of : HasGroup E op inv u where
  acu := hA
  inv_right := hinv
  inv_inv := eq_inv_inv hA hinv
  inv_mult := eq_inv_op hA hinv
  inv_one := (ACU.eq_unit_left hA _).symm.trans (hinv _)

end Group

/-! ## Sound -/

section Steps

variable (S : Symbols TSig)

/-- The theory's equations. -/
abbrev eqs : Equations TSig := EquationalTheory.equations S

private theorem eq_rule {lhs rhs : GTermPattern TSig} (h : (lhs, rhs) ∈ eqsWithoutAC S)
    (tv : TermValuation TSig) : EquationalEq (eqs S) (lhs.eval tv) (rhs.eval tv) :=
  .equation (List.mem_append_right _ h) tv

theorem hasACU_padd : ACU.HasACU (eqs S) S.padd S.pzero where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq])

theorem hasACU_hadd : ACU.HasACU (eqs S) S.hadd S.hzero where
  ac := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  unit := List.mem_append_right _ (by simp [eqsWithoutAC, ACU.unitEq])

theorem eq_padd_pneg (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.padd [x, .func S.pneg [x]]) (.func S.pzero []) := by
  simpa using eq_rule S (lhs := .func S.padd [.metaVar ⟨0⟩, .func S.pneg [.metaVar ⟨0⟩]])
    (rhs := .func S.pzero []) (by simp [eqsWithoutAC]) (fun _ => x)

theorem eq_hadd_hneg (x : GTerm TSig) :
    EquationalEq (eqs S) (.func S.hadd [x, .func S.hneg [x]]) (.func S.hzero []) := by
  simpa using eq_rule S (lhs := .func S.hadd [.metaVar ⟨0⟩, .func S.hneg [.metaVar ⟨0⟩]])
    (rhs := .func S.hzero []) (by simp [eqsWithoutAC]) (fun _ => x)

/-- The homomorphism `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`. -/
theorem eq_hom (x y k : GTerm TSig) :
    EquationalEq (eqs S) (.func S.hadd [.func S.henc [x, k], .func S.henc [y, k]])
      (.func S.henc [.func S.padd [x, y], k]) := by
  simpa using eq_rule S
    (lhs := .func S.hadd [.func S.henc [.metaVar ⟨0⟩, .metaVar ⟨2⟩],
      .func S.henc [.metaVar ⟨1⟩, .metaVar ⟨2⟩]])
    (rhs := .func S.henc [.func S.padd [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩])
    (by simp [eqsWithoutAC]) (fun id => if id.val = 0 then x else if id.val = 1 then y else k)

/-- Decryption `hdec(henc(x, hpk(y)), y) = x`. -/
theorem eq_dec (x y : GTerm TSig) :
    EquationalEq (eqs S) (.func S.hdec [.func S.henc [x, .func S.hpk [y]], y]) x := by
  simpa using eq_rule S
    (lhs := .func S.hdec [.func S.henc [.metaVar ⟨0⟩, .func S.hpk [.metaVar ⟨1⟩]], .metaVar ⟨1⟩])
    (rhs := .metaVar ⟨0⟩) (by simp [eqsWithoutAC]) (fun id => if id.val = 0 then x else y)

theorem hasGroup_p : HasGroup (eqs S) S.padd S.pneg S.pzero :=
  hasGroup_of (hasACU_padd S) (eq_padd_pneg S)

theorem hasGroup_h : HasGroup (eqs S) S.hadd S.hneg S.hzero :=
  hasGroup_of (hasACU_hadd S) (eq_hadd_hneg S)

/-- `henc(pzero, k) = hzero`, derived: `e + e = e` for `e = henc(pzero, k)`. -/
theorem eq_henc_pzero (k : GTerm TSig) :
    EquationalEq (eqs S) (.func S.henc [.func S.pzero [], k]) (.func S.hzero []) := by
  have hH := hasACU_hadd S
  have hee : EquationalEq (eqs S)
      (.func S.hadd [.func S.henc [.func S.pzero [], k], .func S.henc [.func S.pzero [], k]])
      (.func S.henc [.func S.pzero [], k]) :=
    (eq_hom S _ _ k).trans (ACU.congr2 S.henc (ACU.eq_unit (hasACU_padd S) _) (.refl k))
  -- `e = e + (e + -e) = (e + e) + -e = e + -e = 0`
  refine (ACU.eq_unit hH _).symm.trans ?_
  refine (ACU.congr2 S.hadd (.refl _)
    (eq_hadd_hneg S (.func S.henc [.func S.pzero [], k])).symm).trans ?_
  refine (ACU.eq_assoc hH _ _ _).trans ?_
  refine (ACU.congr2 S.hadd hee (.refl _)).trans ?_
  exact eq_hadd_hneg S _

/-- `henc(pneg(a), k) = hneg(henc(a, k))`, derived: both are the inverse of `henc(a, k)`. -/
theorem eq_henc_pneg (a k : GTerm TSig) :
    EquationalEq (eqs S) (.func S.henc [.func S.pneg [a], k])
      (.func S.hneg [.func S.henc [a, k]]) := by
  have hH := hasACU_hadd S
  have hAB : EquationalEq (eqs S)
      (.func S.hadd [.func S.henc [a, k], .func S.henc [.func S.pneg [a], k]]) (.func S.hzero []) :=
    (eq_hom S _ _ k).trans
      ((ACU.congr2 S.henc (eq_padd_pneg S a) (.refl k)).trans (eq_henc_pzero S k))
  -- `B = B + (A + -A) = (B + A) + -A = 0 + -A = -A`
  refine (ACU.eq_unit hH _).symm.trans ?_
  refine (ACU.congr2 S.hadd (.refl _) (eq_hadd_hneg S (.func S.henc [a, k])).symm).trans ?_
  refine (ACU.eq_assoc hH _ _ _).trans ?_
  refine (ACU.congr2 S.hadd ((ACU.eq_comm hH _ _).trans hAB) (.refl _)).trans ?_
  exact ACU.eq_unit_left hH _

/-- Encrypting a sum is the sum of the encryptions. -/
theorem eq_henc_encode (k : GTerm TSig) : ∀ L : List (GTerm TSig),
    EquationalEq (eqs S) (.func S.henc [encode S.padd S.pzero L, k])
      (encode S.hadd S.hzero (L.map fun x => .func S.henc [x, k]))
  | [] => eq_henc_pzero S k
  | c :: cs => by
      rw [List.map_cons]
      refine (ACU.congr2 S.henc (ACU.eq_encode_cons (hasACU_padd S) c cs) (.refl k)).trans ?_
      refine (eq_hom S _ _ k).symm.trans ?_
      refine (ACU.congr2 S.hadd (.refl _) (eq_henc_encode k cs)).trans ?_
      exact (ACU.eq_encode_cons (hasACU_hadd S) _ _).symm

/-- **Encrypting a signed sum is the signed sum of the encryptions.** -/
theorem eq_henc_senc (X : SBag TSig) (k : GTerm TSig) :
    EquationalEq (eqs S) (.func S.henc [senc S.padd S.pneg S.pzero X, k])
      (senc S.hadd S.hneg S.hzero (encBag S.henc k X)) := by
  show EquationalEq (eqs S)
    (.func S.henc [.func S.padd [encode S.padd S.pzero X.1,
      .func S.pneg [encode S.padd S.pzero X.2]], k])
    (.func S.hadd [encode S.hadd S.hzero (X.1.map fun x => .func S.henc [x, k]),
      .func S.hneg [encode S.hadd S.hzero (X.2.map fun x => .func S.henc [x, k])]])
  refine (eq_hom S _ _ k).symm.trans ?_
  exact ACU.congr2 S.hadd (eq_henc_encode S k X.1)
    ((eq_henc_pneg S _ k).trans (congr1 S.hneg (eq_henc_encode S k X.2)))

theorem eq_hencTop (m k : GTerm TSig) :
    EquationalEq (eqs S) (.func S.henc [m, k]) (hencTop S m k) :=
  (ACU.congr2 S.henc (eq_senc_gflat (hasGroup_p S) m) (.refl k)).trans
    ((eq_henc_senc S _ k).trans (eq_senc_gNF (hasGroup_h S) _))

theorem eq_hdecTop (c s : GTerm TSig) :
    EquationalEq (eqs S) (.func S.hdec [c, s]) (hdecTop S c s) := by
  unfold hdecTop
  split
  · next hall =>
      have hc := eq_senc_gflat (hasGroup_h S) c
      generalize gflat S.hadd S.hneg S.hzero c = X at hc hall ⊢
      have h1 := (eq_henc_senc S (plainBag X) (.func S.hpk [s])).symm
      rw [encBag_plainBag hall] at h1
      refine (ACU.congr2 S.hdec (hc.trans h1) (.refl s)).trans ?_
      exact (eq_dec S _ s).trans (eq_senc_gNF (hasGroup_p S) _)
  · exact .refl _

/-- **`NormalizerCert.stays_equal`**. -/
theorem top_stays_equal (f : TSig.FunSym) (args : List (GTerm TSig)) :
    EquationalEq (eqs S) (.func f args) (top S f args) := by
  by_cases h : Rewritten S f args
  · rcases h with ⟨hf, hl⟩ | ⟨hf, hl⟩
    · match args, hl with
      | [a], _ =>
          rcases hf with rfl | rfl
          · rw [top_pneg]; exact eq_ginv (hasGroup_p S) a
          · rw [top_hneg]; exact eq_ginv (hasGroup_h S) a
    · match args, hl with
      | [a, b], _ =>
          rcases hf with rfl | rfl | rfl | rfl
          · rw [top_padd]; exact eq_gmul (hasGroup_p S) a b
          · rw [top_hadd]; exact eq_gmul (hasGroup_h S) a b
          · rw [top_henc]; exact eq_hencTop S a b
          · rw [top_hdec]; exact eq_hdecTop S a b
  · rw [top_id S f args h]
    exact .refl _

end Steps

/-! ## Faithful -/

section Agree

variable (S : Symbols TSig)

/-- **The homomorphism on normal forms**: a ciphertext's coefficients are its plaintext's. -/
theorem hencTop_hadd (x y k : GTerm TSig) :
    gmul S.hadd S.hneg S.hzero (hencTop S x k) (hencTop S y k) =
      hencTop S (gmul S.padd S.pneg S.pzero x y) k := by
  show gNF _ _ _ _ = gNF _ _ _ _
  refine gNF_congr fun w => ?_
  have hx := coef_hencTop S w x k
  have hy := coef_hencTop S w y k
  simp only [coef] at hx hy
  rw [gcoef_gadd, hx, hy]
  rcases gcoef_encBag_cases (henc := S.henc) (k := k) w with ⟨v, rfl⟩ | hz
  · simp only [gcoef_encBag]
    exact (coef_gmul (mult := S.padd) (inv := S.pneg) (one := S.pzero) v x y).symm
  · simp only [hz, Int.add_zero]

/-- **Decryption on normal forms** reads back a canonical plaintext. -/
theorem hdecTop_hencTop {x : GTerm TSig} (hx : Canon (top S) x) (y : GTerm TSig) :
    hdecTop S (hencTop S x (.func S.hpk [y])) y = x := by
  have hall : allEncUnder S.henc (.func S.hpk [y])
      (gflat S.hadd S.hneg S.hzero (hencTop S x (.func S.hpk [y]))) = true := by
    rw [gflat_hencTop]
    exact allEncUnder_of_inBag (allEncUnder_encBag _) fun _ hu => mem_nfPair hu
  unfold hdecTop
  rw [ite_eq_left hall]
  conv_rhs => rw [← gNF_gflat_of_canon (top_padd S) (top_pneg S) rfl hx]
  refine gNF_congr fun v => ?_
  rw [gcoef_plainBag hall, gflat_hencTop, gcoef_nfPair, gcoef_encBag]

/-- **`NormalizerCert.equations_agree`**. -/
theorem top_equations_agree :
    ∀ lhs rhs, (lhs, rhs) ∈ EquationalTheory.equations S →
      ∀ tv, norm (top S) (lhs.eval tv) = norm (top S) (rhs.eval tv) := by
  intro lhs rhs hmem tv
  have hc : ∀ i, Canon (top S) (norm (top S) (tv i)) := fun i => canon_heNorm S _
  simp only [EquationalTheory.equations, Theories.AC.equations, eqsWithoutAC, List.cons_append,
    List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil, norm_func, top_padd, top_hadd, top_pneg, top_hneg, top_henc, top_hdec,
      top_hpk, top_nil]
  · rw [gmul_assoc, gmul_assoc, gmul_comm (norm (top S) (tv ⟨1⟩))]
  · exact gmul_comm _ _
  · rw [gmul_assoc, gmul_assoc, gmul_comm (norm (top S) (tv ⟨1⟩))]
  · exact gmul_comm _ _
  · exact gmul_zero_right (top_padd S) (top_pneg S) rfl (hc _)
  · exact gmul_ginv_self _
  · exact gmul_zero_right (top_hadd S) (top_hneg S) rfl (hc _)
  · exact gmul_ginv_self _
  · exact hencTop_hadd S _ _ _
  · exact hdecTop_hencTop S (hc _) _

end Agree

variable (S : Symbols TSig)

/-- **The certificate**: `top` decides exactly the theory's equations. -/
theorem top_cert : NormalizerCert (EquationalTheory.equations S) (top S) where
  equations_agree := top_equations_agree S
  stays_equal := top_stays_equal S
  output_normal := top_output_normal S

/-- **Equality modulo the theory is equality of normal forms.** -/
theorem heNorm_isNormalizingFor : IsNormalizingFor (EquationalTheory.equations S) (heNorm S) :=
  isNormalizingFor (top_cert S)

end Tamalean.Metatheory.Theories.AdditiveHomomorphicEncryption
