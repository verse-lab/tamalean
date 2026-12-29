module

public import Tamalean.Engine.Search.SolvedForm
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
import Tamalean.Metatheory.Theory.FreshSubstSound
public import Tamalean.Metatheory.Theory.NameFreeGeneric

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

end Tamalean.Metatheory.Refutation.SolvedForm


namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Engine.Refutation.SolvedForm (termConsts)
open Tamalean.Engine.Refutation.SolvedForm (termConsts_func)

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

