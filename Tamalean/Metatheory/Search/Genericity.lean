module

public import Tamalean.Engine.Search.SolvedForm
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Theory.FreshSubstSound

/-!
# Genericity: equality modulo the theory is reflected by a renaming of atoms

The construction of a trace read off a solved leaf gives the variables the leaf leaves open names
of their own (`openNames`): fresh names above every fresh name of the leaf and the rules, and the
primed public names `A'`, `B'`, … to those the leaf sorts public.  The check compares two
patterns as open terms (`openEq`): it normalizes encodings in which each variable is a fresh atom
of its own.  For the check to be exact on the built trace, two patterns it does not identify must
have two values there: renaming the encodings' atoms into the construction's names must keep the
two normal forms apart.  That is **genericity** (`Normalization.Generic`): an injective renaming
of fresh atoms into fresh or public names that the two terms do not mention reflects equality of
normal forms.

* **A rewrite theory whose equations mention no name** has it
  (`Normalization.IsNormalizingFor.generic`): its equational equality is closed under every
  renaming of atoms (`EquationalEq.renameAtoms`), and the inverse renaming takes the renamed
  terms back.  The equations of Diffie–Hellman, xor and multiset union are built of the theory's
  symbols and variables only, and so are the destructors' (`ModuloTheory.generic`).
* **A carrier argument-wise at every constructor** has it on terms without destructors
  (`GTheory.generic_of_normArgwise`): it is the identity there, and an injective renaming into
  atoms that the terms do not mention keeps two terms apart (`GTerm.eq_of_substFresh_eq`).  So the
  free constructors are one instance.

For fresh names alone genericity follows from the open-comparison law of every carrier
(`GTheory.freshSubstStable`) applied to the inverse renaming; the construction's primed public
names are what needs the law for constants too.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

variable {TSig : GTermSignature} [Destructors TSig]

/-- The public names of an application are its arguments'. -/
theorem termConsts_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    termConsts (.func f args) = args.flatMap termConsts := by
  rw [termConsts]
  simp

/-- **Replacing fresh atoms keeps two terms apart** where the replacement is injective, gives
atoms, and gives no public name of the two terms. -/
theorem GTerm.eq_of_substFresh_eq {σ : Nat → GTerm TSig}
    (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    ∀ s t : GTerm TSig, (∀ k c, σ k = .const c → c ∉ termConsts s ∧ c ∉ termConsts t) →
      s.substFresh σ = t.substFresh σ → s = t := by
  intro s
  induction s using GTerm.inductionOn with
  | fresh n =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' => simp only [GTerm.substFresh_fresh] at h; rw [hinj n n' h]
      | const c =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n c h).2; simp [termConsts] at this)
      | func g bs =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
  | const c =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_const] at h
          exact absurd (List.mem_singleton_self c) (by
            have := (hc n' c h.symm).1; simp [termConsts] at this)
      | const c' => simp only [GTerm.substFresh_const] at h; rw [h]
      | func g bs => simp at h
  | func f as ih =>
      intro t hc h
      cases t with
      | metaVar e => exact e.elim
      | fresh n' =>
          simp only [GTerm.substFresh_fresh, GTerm.substFresh_func] at h
          rcases hatom n' with ⟨m, hm⟩ | ⟨c, hm⟩ <;> rw [hm] at h <;> cases h
      | const c' => simp at h
      | func g bs =>
          simp only [GTerm.substFresh_func, GTerm.func.injEq] at h
          obtain ⟨rfl, hmap⟩ := h
          congr 1
          have key : ∀ (xs ys : List (GTerm TSig)), (∀ a ∈ xs, a ∈ as) →
              (∀ k c, σ k = .const c → c ∉ xs.flatMap termConsts ∧ c ∉ ys.flatMap termConsts) →
              xs.map (GTerm.substFresh σ) = ys.map (GTerm.substFresh σ) → xs = ys := by
            intro xs
            induction xs with
            | nil => intro ys _ _ h; cases ys <;> simp_all
            | cons x xs ihx =>
                intro ys hsub hcs h
                cases ys with
                | nil => simp at h
                | cons y ys =>
                    simp only [List.map_cons, List.cons.injEq] at h
                    have hxy := ih x (hsub x List.mem_cons_self) y (fun k c hk => by
                      have := hcs k c hk
                      simp only [List.flatMap_cons, List.mem_append, not_or] at this
                      exact ⟨this.1.1, this.2.1⟩) h.1
                    rw [hxy, ihx ys (fun a ha => hsub a (List.mem_cons_of_mem _ ha))
                      (fun k c hk => by
                        have := hcs k c hk
                        simp only [List.flatMap_cons, List.mem_append, not_or] at this
                        exact ⟨this.1.2, this.2.2⟩) h.2]
          exact key as bs (fun _ h => h) (fun k c hk => by
            have := hc k c hk
            rw [termConsts_func, termConsts_func] at this
            exact this) hmap

end Tamalean.Metatheory.Refutation.SolvedForm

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
      rw [GTermPattern.encodeMetas_func, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

namespace Normalization
open Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

/-- **Genericity of a normalizer**: an injective renaming of fresh atoms into atoms, fresh names
or public names, that gives no public name of two terms without destructors reflects equality of
their normal forms.  The construction's names for the variables a leaf leaves open are such a
renaming of the encodings the check compares (`openEq`), so two patterns the check does not
identify have two values on the built trace (`Refutation.SolvedForm.evalT_ne_of_not_equated`). -/
@[expose] def Generic (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ σ : Nat → GTerm TSig, (∀ k k', σ k = σ k' → k = k') →
    (∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) →
    ∀ s t : GTerm TSig, s.constructorOnly = true → t.constructorOnly = true →
      (∀ k c, σ k = .const c → c ∉ termConsts s ∧ c ∉ termConsts t) →
      N (s.substFresh σ) = N (t.substFresh σ) → N s = N t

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
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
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
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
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
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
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
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)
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

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Metatheory.Refutation.SolvedForm (termConsts_func)

/-- **The equations a registry's statements are about make its carrier generic** where they
mention no name (`Equations.nameFree`), as those of Diffie–Hellman, xor, multiset
union and the destructors do: the carrier decides them exactly (`LawfulCarrier.normalizing`). -/
theorem ModuloTheory.generic {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    [M : ModuloTheory registry] [LawfulCarrier registry]
    (h : (ModuloTheory.equations registry).nameFree = true) :
    Normalization.Generic registry.theory.normTerm :=
  (LawfulCarrier.normalizing (registry := registry)).generic h

/-- **A carrier argument-wise at every constructor is generic**: it is the identity on terms
without destructors, and an injective renaming into atoms that the terms do not mention keeps two
such terms apart (`GTerm.eq_of_substFresh_eq`).  The free constructors are so. -/
theorem GTheory.generic_of_normArgwise {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) : Normalization.Generic T.normTerm := by
  have hid : ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t := by
    intro t
    induction t using GTerm.inductionOn with
    | fresh n => intro _; exact T.atomsFixed.1 n
    | const c => intro _; exact T.atomsFixed.2 c
    | func f args ih =>
        intro h
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
        rw [hT f (by simpa using h.1) args]
        congr 1
        conv => rhs; rw [← List.map_id args]
        exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)
  have hren : ∀ (σ : Nat → Sig.GTerm), (∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) →
      ∀ t : Sig.GTerm, t.constructorOnly = true → (t.substFresh σ).constructorOnly = true := by
    intro σ hatom t
    induction t using GTerm.inductionOn with
    | fresh n =>
        intro _
        rcases hatom n with ⟨m, hm⟩ | ⟨c, hm⟩ <;> simp [hm]
    | const c => intro h; exact h
    | func f args ih =>
        intro h
        rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
        rw [GTerm.substFresh_func, GTerm.constructorOnly_func, Bool.and_eq_true,
          List.all_eq_true]
        refine ⟨h.1, fun a ha => ?_⟩
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
        exact ih a₀ ha₀ (h.2 a₀ ha₀)
  intro σ hinj hatom s t hs ht hc hst
  rw [hid _ (hren σ hatom s hs), hid _ (hren σ hatom t ht)] at hst
  rw [Refutation.SolvedForm.GTerm.eq_of_substFresh_eq hinj hatom s t hc hst]

end Tamalean.Engine

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (nameFree nameFreeList)
end Tamalean.Spec.GTerm
