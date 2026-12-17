module

import Tamalean.Metatheory.Theory.NormalizationSpecSound
public import Tamalean.Engine.Theory.NormalizationSpec

/-!
# Canonical terms of a normalizing constructor

Every certified theory in the repository proves its `output_normal` obligation through the
same predicate: a term is **canonical** when every application node in it is a fixed point
of the constructor and its arguments are canonical.  This module states that predicate once,
generically in the constructor `nm`, together with what follows from it:

* canonical terms are normal forms (`canon_norm_eq`), and canonicity is closed under
  subterms (`canon_of_subterm`) — by definition, which is the point;
* if `nm` sends canonical arguments to a canonical result (`TopCanon nm`), then every
  normal form is canonical (`canon_norm`), so `IsNormalized nm t ↔ Canon nm t`
  (`isNormalized_iff_canon`), and normal forms are closed under subterms
  (`isNormalized_of_subterm`) — the property `SoundNormalizer.output_normal` alone does
  not give.

`TopCanon` is what a theory discharges; `Canon` is what the combination of theories
(`DestructorLayer.lean`) reasons with.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Normalization
open Tamalean.Engine Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

mutual

/-- `t` is built entirely out of `nm`-fixed applications. -/
def Canon (nm : NormConstructor TSig) : GTerm TSig → Prop
  | .fresh _ => True
  | .const _ => True
  | .func f args => CanonList nm args ∧ nm f args = .func f args

/-- `Canon` on every element of a list. -/
def CanonList (nm : NormConstructor TSig) : List (GTerm TSig) → Prop
  | [] => True
  | t :: ts => Canon nm t ∧ CanonList nm ts

end

/-- `nm` sends canonical arguments to a canonical result. -/
def TopCanon (nm : NormConstructor TSig) : Prop :=
  ∀ f args, CanonList nm args → Canon nm (nm f args)

variable {nm : NormConstructor TSig}

theorem canonList_iff : ∀ {l : List (GTerm TSig)}, CanonList nm l ↔ ∀ t ∈ l, Canon nm t
  | [] => by simp [CanonList]
  | t :: ts => by
      simp only [CanonList, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => canonList_iff

@[simp] theorem canon_fresh (n : Nat) : Canon nm (.fresh n) := trivial
@[simp] theorem canon_const (s : String) : Canon nm (.const s) := trivial

theorem canon_func {f : TSig.FunSym} {args : List (GTerm TSig)} :
    Canon nm (.func f args) ↔ (∀ a ∈ args, Canon nm a) ∧ nm f args = .func f args := by
  simp only [Canon, canonList_iff]

/-- A canonical application's arguments are canonical. -/
theorem canon_args {f : TSig.FunSym} {args : List (GTerm TSig)} (h : Canon nm (.func f args)) :
    ∀ a ∈ args, Canon nm a :=
  (canon_func.mp h).1

/-- Canonicity is closed under subterms. -/
theorem canon_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t) (ht : Canon nm t) :
    Canon nm u := by
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih (canon_args ht _ ha)

/-- Canonical terms are normal forms. -/
theorem canon_norm_eq : ∀ {t : GTerm TSig}, Canon nm t → norm nm t = t
  | .fresh _, _ => rfl
  | .const _, _ => rfl
  | .func f args, h => by
      obtain ⟨hargs, hfix⟩ := canon_func.mp h
      rw [norm_func]
      have : args.map (norm nm) = args :=
        (List.map_congr_left fun a ha => canon_norm_eq (hargs a ha)).trans (List.map_id _)
      rw [this, hfix]

section TopCanon

variable (htop : TopCanon nm)
include htop

/-- Every normal form is canonical. -/
theorem canon_norm : ∀ t : GTerm TSig, Canon nm (norm nm t)
  | .fresh _ => trivial
  | .const _ => trivial
  | .func f args => by
      rw [norm_func]
      refine htop f _ (canonList_iff.mpr ?_)
      intro a ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      exact canon_norm q

theorem isNormalized_iff_canon (t : GTerm TSig) : IsNormalized nm t ↔ Canon nm t :=
  ⟨fun h => h ▸ canon_norm htop t, canon_norm_eq⟩

/-- Normal forms are closed under subterms. -/
theorem isNormalized_of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (ht : IsNormalized nm t) : IsNormalized nm u :=
  (isNormalized_iff_canon htop u).mpr (canon_of_subterm hsub ((isNormalized_iff_canon htop t).mp ht))

/-- `TopCanon` gives the `output_normal` obligation. -/
theorem output_normal_of_topCanon (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ∀ a ∈ args, IsNormalized nm a) : IsNormalized nm (nm f args) :=
  canon_norm_eq (htop f args (canonList_iff.mpr fun a ha => (isNormalized_iff_canon htop a).mp (h a ha)))

theorem norm_idempotent_of_topCanon (t : GTerm TSig) : norm nm (norm nm t) = norm nm t :=
  canon_norm_eq (canon_norm htop t)

end TopCanon

/-- Normalization depends on a valuation only through the normal forms of its values:
`norm (p.eval tv) = norm (p.eval (norm ∘ tv))`, for an idempotent, congruent normalizer. -/
theorem norm_eval_normTerm_valuation (hidem : ∀ t, norm nm (norm nm t) = norm nm t)
    (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, norm nm (p.eval tv) = norm nm (p.eval fun x => norm nm (tv x))
  | .metaVar x => by simp only [GTerm.eval]; exact (hidem _).symm
  | .fresh _ | .const _ => rfl
  | .func f ps => by
      simp only [GTermPattern.eval_func]
      apply norm_func_congr
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left fun p _ => norm_eval_normTerm_valuation hidem tv p

end Tamalean.Metatheory.Normalization
