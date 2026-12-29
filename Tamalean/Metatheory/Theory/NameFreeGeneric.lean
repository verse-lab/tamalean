module

public import Tamalean.Engine.Theory.FreshSubst
public import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Metatheory.Theory.FreshSubstSound
public import Tamalean.Engine.Syntax.Pattern

/-!
# Equations that mention no name make a faithful normalizer generic

**Genericity** (`Normalization.Generic`): an injective renaming of fresh atoms into fresh or public
names that two terms without destructors do not mention reflects equality of their normal forms.
A faithful normalizer for equations that mention no name has it
(`Normalization.IsNormalizingFor.generic`): its equational equality is closed under every renaming
of atoms (`EquationalEq.renameAtoms`), and the inverse renaming takes the renamed terms back.  So
the carrier of every rewrite theory whose equations mention no name is generic
(`GTheory.ofRTheory`, `GTheory.generic`).
-/

public section

open Tamalean.Spec
namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine

/-- **The encoding of a pattern without destructors has none**: a metavariable becomes a fresh
atom. -/
theorem GTermPattern.constructorOnly_encodeMetas {TSig : GTermSignature} [Destructors TSig]
    (off : Nat) :
    ∀ p : GTermPattern TSig, p.constructorOnly = true →
      (p.encodeMetas off).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.encodeMetas_func, GTermPattern.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)

namespace Normalization
open Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## Equations that mention no name -/

mutual

/-- No name, fresh or public, occurs in the pattern. -/
@[expose] def _root_.Tamalean.Spec.GTermPattern.nameFree : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .fresh _ | .const _ => false
  | .func _ args => Tamalean.Spec.GTermPattern.nameFreeList args

/-- No name occurs in any pattern of the list. -/
@[expose] def _root_.Tamalean.Spec.GTermPattern.nameFreeList :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => p.nameFree && Tamalean.Spec.GTermPattern.nameFreeList ps

end

end Normalization
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]

/-- **The equations mention no name**, fresh or public: both sides of every equation are built of
symbols and variables only, as the equations of Diffie–Hellman, xor, multiset union and the
destructors are.  Decided per theory. -/
@[expose] def Equations.nameFree (E : Equations TSig) : Bool :=
  E.all fun e => e.1.nameFree && e.2.nameFree

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)
namespace Normalization
open Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

@[simp] theorem nameFreeList_eq (ps : List (GTermPattern TSig)) :
    GTermPattern.nameFreeList ps = ps.all GTermPattern.nameFree := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [GTermPattern.nameFreeList, ih]

/-! ## Renaming atoms -/

mutual

/-- **Renaming the atoms of a term**: each fresh name by `φ`, each public name by `ψ`. -/
def renameAtoms (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) : GTerm TSig → GTerm TSig
  | .fresh n => φ n
  | .const c => ψ c
  | .func f args => .func f (renameAtomsList φ ψ args)

def renameAtomsList (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) :
    List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => renameAtoms φ ψ t :: renameAtomsList φ ψ ts

end

@[simp] theorem renameAtomsList_eq (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig)
    (ts : List (GTerm TSig)) : renameAtomsList φ ψ ts = ts.map (renameAtoms φ ψ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [renameAtomsList, ih]

@[simp] theorem renameAtoms_fresh (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) (n : Nat) :
    renameAtoms φ ψ (.fresh n) = φ n := by
  simp [renameAtoms]

@[simp] theorem renameAtoms_const (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) (c : String) :
    renameAtoms φ ψ (.const c) = ψ c := by
  simp [renameAtoms]

@[simp] theorem renameAtoms_func (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig)
    (f : TSig.FunSym) (args : List (GTerm TSig)) :
    renameAtoms φ ψ (.func f args) = .func f (args.map (renameAtoms φ ψ)) := by
  rw [show renameAtoms φ ψ (.func f args) = .func f (renameAtomsList φ ψ args) from rfl,
    renameAtomsList_eq]

/-- Renaming atoms commutes with evaluating a pattern that mentions no name: the renaming then
only reaches the valuation's values. -/
theorem eval_renameAtoms (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig)
    (tv : TermValuation TSig) :
    ∀ p : GTermPattern TSig, p.nameFree = true →
      renameAtoms φ ψ (p.eval tv) = p.eval (fun id => renameAtoms φ ψ (tv id)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | fresh n => intro h; simp [GTermPattern.nameFree] at h
  | const c => intro h; simp [GTermPattern.nameFree] at h
  | func f args ih =>
      intro h
      have h' : args.all GTermPattern.nameFree = true := by
        rw [← nameFreeList_eq]; exact h
      rw [List.all_eq_true] at h'
      simp only [GTermPattern.eval_func, renameAtoms_func, List.map_map]
      congr 1
      exact List.map_congr_left (fun a ha => ih a ha (h' a ha))

end Normalization
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)
variable {TSig : GTermSignature} [Destructors TSig]

/-- **Equality modulo equations that mention no name is closed under renaming atoms**: an
equation instance at the valuation `tv` becomes the instance at the renamed valuation, and the
closure rules are congruences. -/
theorem EquationalEq.renameAtoms {E : Equations TSig} (hE : E.nameFree = true)
    (φ : Nat → GTerm TSig) (ψ : String → GTerm TSig) {s t : GTerm TSig}
    (h : EquationalEq E s t) :
    EquationalEq E (Normalization.renameAtoms φ ψ s) (Normalization.renameAtoms φ ψ t) := by
  induction h using EquationalEq.rec
    (motive_2 := fun as bs _ =>
      EquationalEqList E (as.map (Normalization.renameAtoms φ ψ))
        (bs.map (Normalization.renameAtoms φ ψ))) with
  | refl t => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ ih =>
      rw [renameAtoms_func, renameAtoms_func]
      exact .congr ih
  | equation hmem tv =>
      have hfree := (List.all_eq_true.mp hE) _ hmem
      simp only [Bool.and_eq_true] at hfree
      rw [eval_renameAtoms φ ψ tv _ hfree.1, eval_renameAtoms φ ψ tv _ hfree.2]
      exact .equation hmem _
  | nil => exact .nil
  | cons _ _ ih₁ ih₂ => exact .cons ih₁ ih₂

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)
namespace Normalization
open Tamalean.Metatheory.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- **A faithful normalizer for equations that mention no name is generic**: the renamed terms
are equal modulo the equations, so their images under the inverse renaming, which are the two
terms, are; the inverse takes the image of each atom back, and fixes every public name of the
terms, which the renaming does not give. -/
theorem IsNormalizingFor.generic {E : Equations TSig} {N : GTerm TSig → GTerm TSig}
    (h : IsNormalizingFor E N) (hE : E.nameFree = true) : Generic N := by
  intro σ hinj hatom s t _ _ hc hst
  classical
  let φ : Nat → GTerm TSig := fun n =>
    if hk : ∃ k, σ k = .fresh n then .fresh hk.choose else .fresh n
  let ψ : String → GTerm TSig := fun c =>
    if hk : ∃ k, σ k = .const c then .fresh hk.choose else .const c
  -- the inverse renaming takes a renamed term back
  have hback : ∀ u : GTerm TSig, (∀ k c, σ k = .const c → c ∉ termConsts u) →
      renameAtoms φ ψ (u.substFresh σ) = u := by
    intro u
    induction u using GTerm.inductionOn with
    | fresh k =>
        intro _
        simp only [GTerm.substFresh_fresh]
        cases hk : σ k with
        | metaVar e => exact e.elim
        | fresh n =>
            have hex : ∃ k', σ k' = .fresh n := ⟨k, hk⟩
            simp only [renameAtoms, φ, dite_eq_left hex]
            rw [hinj _ _ (hex.choose_spec.trans hk.symm)]
        | const c =>
            have hex : ∃ k', σ k' = .const c := ⟨k, hk⟩
            simp only [renameAtoms, ψ, dite_eq_left hex]
            rw [hinj _ _ (hex.choose_spec.trans hk.symm)]
        | func f args =>
            exfalso
            rcases hatom k with ⟨n, hn⟩ | ⟨c, hc'⟩
            · rw [hn] at hk; cases hk
            · rw [hc'] at hk; cases hk
    | const c =>
        intro hu
        simp only [GTerm.substFresh_const, renameAtoms, ψ]
        rw [dite_eq_right]
        rintro ⟨k, hk⟩
        exact hu k c hk (by simp [termConsts])
    | func f args ih =>
        intro hu
        rw [GTerm.substFresh_func, renameAtoms_func, List.map_map]
        congr 1
        conv => rhs; rw [← List.map_id args]
        refine List.map_congr_left fun a ha => ih a ha fun k c hk hca => hu k c hk ?_
        rw [termConsts_func]
        exact List.mem_flatMap.mpr ⟨a, ha, hca⟩
  have hren := EquationalEq.renameAtoms hE φ ψ ((h _ _).mpr hst)
  rw [hback s fun k c hk => (hc k c hk).1, hback t fun k c hk => (hc k c hk).2] at hren
  exact (h s t).mp hren

end Normalization
end Tamalean.Engine
-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (nameFree nameFreeList)
end Tamalean.Spec.GTerm
