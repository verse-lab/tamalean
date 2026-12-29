module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.DHGroup.Signed
import Tamalean.Metatheory.Theory.NormalizationSpecSound

/-!
# An abelian group in a carrier

The three symbols of an abelian group (`GroupSyms`: the sum `add`, the inverse `neg` and the unit
`zero`), and a carrier that computes the group's normal form at them (`GroupNormal`: `gmul`,
`ginv`), so its normal forms obey the group's laws, read off the signed bags' coefficients
(`DHGroup.coef`): a normal form is the normal form of its own signed bag (`gNF_gflat`), `-(-b)`
is `b` (`normTerm_neg_neg`), `-(a + b)` is `-a + -b` (`normTerm_neg_add`), and the negation of
an atom of the sum is its own normal form (`normTerm_neg_atom`).  The closure at the group's
symbols under Tamarin's normal-form tests reads only these (`GroupNeg.lean`, `GroupSum.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv gadd)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom gcoef coef)

/-- **The three symbols of an abelian group**: the sum, its inverse and its unit. -/
structure GroupSyms (TSig : GTermSignature) where
  add : TSig.FunSym
  neg : TSig.FunSym
  zero : TSig.FunSym
  arities : [add, neg, zero].map TSig.funArity = [2, 1, 0]
  distinct : [add, neg, zero].Nodup

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier computes the group's normal forms** at its symbols. -/
structure GroupNormal (T : GTheory Sig) (S : GroupSyms Sig.toGTermSignature) : Prop where
  normTerm_add : ∀ a b,
    T.normTerm (.func S.add [a, b]) = gmul S.add S.neg S.zero (T.normTerm a) (T.normTerm b)
  normTerm_neg : ∀ a, T.normTerm (.func S.neg [a]) = ginv S.add S.neg S.zero (T.normTerm a)
  normTerm_zero : T.normTerm (.func S.zero []) = .func S.zero []
  /-- `neg` is no symbol the canonical arrangement reorders. -/
  acCanon_neg : ∀ a, T.normTerm a = a → T.acCanon (.func S.neg [a]) = .func S.neg [a]

namespace GroupNormal

variable {T : GTheory Sig} {S : GroupSyms Sig.toGTermSignature} (h : GroupNormal T S)
include h

/-- **A normal form is the normal form of its signed bag** at `(add, neg, zero)`. -/
theorem gNF_gflat {t : Sig.GTerm} (ht : T.normTerm t = t) :
    gNF S.add S.neg S.zero (gflat S.add S.neg S.zero t) = t := by
  have hsub : ∀ u : Sig.GTerm, u.IsSubterm t → T.normTerm u = u :=
    fun _ hu => T.subtermNormal _ _ ht hu
  match t, ht, hsub with
  | .func f args, ht, hsub =>
    by_cases h₁ : f = S.add ∧ args.length = 2
    · obtain ⟨rfl, hl⟩ := h₁
      match args, hl with
      | [a, b], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          have hb := hsub b (.func (by simp) (.refl b))
          rw [DHGroup.gflat_mult]
          conv => rhs; rw [← ht, h.normTerm_add, ha, hb]
          rfl
    by_cases h₂ : f = S.neg ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := h₂
      match args, hl with
      | [a], _ =>
          have ha := hsub a (.func (by simp) (.refl a))
          rw [DHGroup.gflat_inv]
          conv => rhs; rw [← ht, h.normTerm_neg, ha]
          rfl
    by_cases h₃ : f = S.zero ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h₃
      rw [DHGroup.gflat_one]
      rfl
    rw [DHGroup.gflat_atom (DHGroup.isGAtom_func h₁ h₂ h₃)]
    rfl
  | .fresh n, _, _ => rfl
  | .const c, _, _ => rfl
  | .metaVar e, _, _ => exact e.elim

/-- `-(-b)` is `b`, for a normal form `b`. -/
theorem normTerm_neg_neg {b : Sig.GTerm} (hb : T.normTerm b = b) :
    T.normTerm (.func S.neg [T.normTerm (.func S.neg [b])]) = b := by
  rw [h.normTerm_neg (T.normTerm (.func S.neg [b])), T.normTerm_idempotent, h.normTerm_neg b, hb]
  conv => rhs; rw [← h.gNF_gflat hb]
  refine DHGroup.gNF_congr (fun x => ?_)
  have hc := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x b
  simp only [DHGroup.coef] at hc
  rw [DHGroup.gcoef_swap, hc]
  omega

/-- `-(a + b)` is `-a + -b`, for normal forms `a` and `b`. -/
theorem normTerm_neg_add {a b : Sig.GTerm} (ha : T.normTerm a = a) (hb : T.normTerm b = b) :
    T.normTerm (.func S.neg [T.normTerm (.func S.add [a, b])]) =
      T.normTerm (.func S.add [T.normTerm (.func S.neg [a]), T.normTerm (.func S.neg [b])]) := by
  have hl : T.normTerm (.func S.neg [T.normTerm (.func S.add [a, b])]) =
      ginv S.add S.neg S.zero (gmul S.add S.neg S.zero a b) := by
    rw [h.normTerm_neg (T.normTerm (.func S.add [a, b])), T.normTerm_idempotent,
      h.normTerm_add a b, ha, hb]
  have hr : T.normTerm (.func S.add [T.normTerm (.func S.neg [a]), T.normTerm (.func S.neg [b])]) =
      gmul S.add S.neg S.zero (ginv S.add S.neg S.zero a) (ginv S.add S.neg S.zero b) := by
    rw [h.normTerm_add, T.normTerm_idempotent (.func S.neg [a]),
      T.normTerm_idempotent (.func S.neg [b]), h.normTerm_neg a, h.normTerm_neg b, ha, hb]
  rw [hl, hr]
  refine DHGroup.gNF_congr (fun x => ?_)
  have h1 := DHGroup.coef_gmul (mult := S.add) (inv := S.neg) (one := S.zero) x a b
  have h2 := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x a
  have h3 := DHGroup.coef_ginv (mult := S.add) (inv := S.neg) (one := S.zero) x b
  simp only [DHGroup.coef] at h1 h2 h3
  rw [DHGroup.gcoef_swap, DHGroup.gcoef_gadd, h1, h2, h3]
  omega

/-- `-zero` is `zero`. -/
theorem normTerm_neg_zero :
    T.normTerm (.func S.neg [.func S.zero []]) = .func S.zero [] := by
  rw [h.normTerm_neg, h.normTerm_zero, ginv, DHGroup.gflat_one]
  rfl

/-- **The negation of an atom of the sum is its own normal form.** -/
theorem normTerm_neg_atom {a : Sig.GTerm} (ha : T.normTerm a = a)
    (hat : IsGAtom S.add S.neg S.zero a) : T.normTerm (.func S.neg [a]) = .func S.neg [a] := by
  rw [h.normTerm_neg, ha, ginv, DHGroup.gflat_atom hat]
  rfl

end GroupNormal

end Tamalean.Metatheory.Theories.NormalForm
