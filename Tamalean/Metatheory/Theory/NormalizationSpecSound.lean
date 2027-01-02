module

public import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Metatheory.ModuloE.EquationsSound

/-!
# What a normalization function has to satisfy: the proofs

That a normalizer meeting the specification decides equality modulo `E` (Theorem 2), with the lemmas
about `norm`.  The code they are about is in `NormalizationSpec.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Normalization
open Tamalean.Engine Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## Normalizing constructors -/

@[simp] theorem normList_eq (nm : NormConstructor TSig) (ts : List (GTerm TSig)) :
    normList nm ts = ts.map (norm nm) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [normList, ih]

@[simp] theorem norm_fresh (nm : NormConstructor TSig) (n : Nat) :
    norm nm (.fresh n) = .fresh n := rfl

@[simp] theorem norm_const (nm : NormConstructor TSig) (s : String) :
    norm nm (.const s) = .const s := rfl

/-- `norm`'s only real clause, with the list helper already unfolded: this is the
equation every normalizing constructor's shape lemmas are stated against. -/
@[simp] theorem norm_func (nm : NormConstructor TSig) (f : TSig.FunSym)
    (args : List (GTerm TSig)) : norm nm (.func f args) = nm f (args.map (norm nm)) := by
  simp only [norm, normList_eq]

/-- `norm` is a congruence for argument lists that normalize alike — the law
`GTheory.normFunc_congr` asks of a term normalizer. -/
theorem norm_func_congr (nm : NormConstructor TSig) (f : TSig.FunSym)
    (as bs : List (GTerm TSig)) (h : as.map (norm nm) = bs.map (norm nm)) :
    norm nm (.func f as) = norm nm (.func f bs) := by
  rw [norm_func, norm_func, h]

/-! ## The two theorems -/

variable {E : Equations TSig} {nm : NormConstructor TSig}

private theorem eqList_of_pointwise :
    ∀ (args : List (GTerm TSig)), (∀ q ∈ args, EquationalEq E q (norm nm q)) →
      EquationalEqList E args (normList nm args)
  | [], _ => .nil
  | a :: as, h =>
      .cons (h a (List.mem_cons_self ..))
        (eqList_of_pointwise as fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- Normalizing never leaves the equivalence class: `t ≈_E norm nm t`.  Only
`stays_equal` is needed. -/
theorem eq_norm (hs : SoundNormalizer E nm) : ∀ t : GTerm TSig, EquationalEq E t (norm nm t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => exact .refl _
  | const s => exact .refl _
  | func f args ih =>
      exact .trans (.congr (eqList_of_pointwise args ih)) (hs.stays_equal f (normList nm args))

/-- Equal normal forms ⇒ `E`-equal.  Soundness alone suffices. -/
theorem eq_of_norm_eq (hs : SoundNormalizer E nm) {s t : GTerm TSig}
    (h : norm nm s = norm nm t) : EquationalEq E s t :=
  .trans (h ▸ eq_norm hs s) (eq_norm hs t).symm

/-- `E`-equal ⇒ equal normal forms.  This is where `equations_agree` is spent. -/
theorem norm_eq_of_eq (hc : NormalizerCert E nm) {s t : GTerm TSig}
    (h : EquationalEq E s t) : norm nm s = norm nm t := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ => normList nm as = normList nm bs) with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr _ ih => simp only [norm, ih]
  | equation hmem tv => exact hc.equations_agree _ _ hmem tv
  | nil => rfl
  | cons _ _ ih₁ ih₂ => simp only [normList, ih₁, ih₂]

/-- **Theorem 2.**  The three local conditions give the global property. -/
theorem isNormalizingFor (hc : NormalizerCert E nm) : IsNormalizingFor E (norm nm) :=
  fun _ _ => ⟨norm_eq_of_eq hc, eq_of_norm_eq hc.toSoundNormalizer⟩

/-- The certificate survives a reordering of the equations. -/
theorem cert_of_mem_iff {E E' : Equations TSig} {nm : NormConstructor TSig}
    (h : NormalizerCert E nm) (hE : ∀ e, e ∈ E' ↔ e ∈ E) : NormalizerCert E' nm where
  stays_equal f args := (h.stays_equal f args).mono (by intro e he; exact (hE e).mpr he)
  output_normal := h.output_normal
  equations_agree l r hm := h.equations_agree l r ((hE _).mp hm)

/-- Normal forms are fixed points.  This is the condition `output_normal` buys, and the
reason `nm` may assume its arguments are already normalized. -/
theorem norm_idempotent (hs : SoundNormalizer E nm) (t : GTerm TSig) :
    norm nm (norm nm t) = norm nm t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      show norm nm (nm f (normList nm args)) = nm f (normList nm args)
      refine hs.output_normal f (normList nm args) ?_
      intro a ha
      simp only [normList_eq, List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact ih q hq

/-- …and hence `norm nm t` really is a normal form, for every `t`. -/
theorem isNormalized_norm (hs : SoundNormalizer E nm) (t : GTerm TSig) :
    IsNormalized nm (norm nm t) := norm_idempotent hs t

/-! ## Sanity: the free algebra is the empty theory

The degenerate instance, which also exercises every part of the interface: with no
equations and `GTerm.func` itself as the normalizing constructor, `norm` is the
identity and `≈_E` is syntactic equality.  If the definitions above were subtly wrong
this is the first thing that would break. -/

section Free

theorem norm_freeNorm (t : GTerm TSig) : norm (freeNorm TSig) t = t := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      show GTerm.func f (normList (freeNorm TSig) args) = .func f args
      simp only [normList_eq]
      congr 1
      exact List.map_congr_left ih |>.trans (List.map_id _)

theorem cert_free : NormalizerCert ([] : Equations TSig) (freeNorm TSig) where
  equations_agree := by intro _ _ hmem; exact absurd hmem (List.not_mem_nil)
  stays_equal := fun f args => .refl _
  output_normal := fun f args _ => by simp [IsNormalized, norm_freeNorm]

end Free

end Tamalean.Metatheory.Normalization
