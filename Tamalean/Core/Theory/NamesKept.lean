module

public import Tamalean.Core.Theory.FreshSubtermSound
public import Tamalean.Core.Normalized.ConstructorLaws

/-!
# Normalization invents no name

**The law** (`GTheory.NamesKept`): normalizing a term that applies no destructor gives a term
whose fresh and public names are the term's.  Tamarin's equations mention no name, so a rewrite
step never puts one into a term.  The walk behind a `KD` of a message variable reads it
(`VariableWalk`): it follows the value of a variable through the normal forms of the facts a leaf
links, and a normal form that named a new name would let a variable disappear behind it; and the
engine's reading of a term in normal form (`normNodeTerm`) takes the open normal form exactly where
it names nothing new, which the law says it always does.

It holds on

* every structural carrier, which is the identity on terms without destructors
  (`GTheory.NamesKept.of_structural`);
* every composable rewrite theory, where its law of foreign subterms keeps the atoms
  (`RTheory.Composable.normConstSubterm`, with `RTheory.Composable.normFreshSubterm`), and its
  layer of a model's equations whose ground right-hand sides are no public names
  (`RTheory.withDestructors_namesKept`): the frontend's carriers, whose equations mention no name
  (`ModuloTheory.generic`).
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-- **The closed form**: for a normalizer that fixes the atoms, a public name of `nrm t` is one of
`t`. -/
theorem NormConstSubterm.subterm_of_norm {nrm : GTerm TSig → GTerm TSig}
    (h : NormConstSubterm nrm) (hfr : ∀ m, nrm (.fresh m) = .fresh m)
    (hc : ∀ c, nrm (.const c) = .const c) {c : String} :
    ∀ t : GTerm TSig, (GTerm.const c).IsSubterm (nrm t) → (GTerm.const c).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m => intro hs; rw [hfr] at hs; exact hs
  | const c' => intro hs; rw [hc] at hs; exact hs
  | func f args ih =>
      intro hs
      obtain ⟨a, ha, hsub⟩ := h f args c hs
      exact .func ha (ih a ha hsub)

/-! ## The layer of a model's equations -/

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

/-- **A composable builtin with the model's equations never invents a public name** where no
ground right-hand side is one. -/
theorem withDestructors_normConstSubterm
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    NormConstSubterm (RTheory.withDestructors R D hc hd).rNorm :=
  destrTop_normConstSubterm R D hc hd hc.normConstSubterm hrhs

end Layer

/-! ## The law of a carrier -/

variable {Sig : GProtocolSignature}

/-- **Normalizing a term without destructors invents no name**: a fresh or a public name of the
normal form of an application without destructors is one of the normal form of an argument. -/
structure GTheory.NamesKept (T : GTheory Sig) : Prop where
  /-- A fresh name of the normal form of an application is one of an argument's. -/
  fresh : ∀ f args, (GTerm.func f args : Sig.GTerm).constructorOnly = true → ∀ n,
    (GTerm.fresh n).IsSubterm (T.normTerm (.func f args)) →
      ∃ a ∈ args, (GTerm.fresh n).IsSubterm (T.normTerm a)
  /-- A public name of the normal form of an application is one of an argument's. -/
  const : ∀ f args, (GTerm.func f args : Sig.GTerm).constructorOnly = true → ∀ c,
    (GTerm.const c).IsSubterm (T.normTerm (.func f args)) →
      ∃ a ∈ args, (GTerm.const c).IsSubterm (T.normTerm a)

/-- **A structural carrier keeps the names**: it is the identity on terms without destructors. -/
theorem GTheory.NamesKept.of_structural {T : GTheory Sig} (hT : T.constructorStructural = true) :
    T.NamesKept where
  fresh f args hco _ h := by
    rw [T.normTerm_id_of_constructorStructural hT _ hco] at h
    obtain ⟨a, ha, hsub⟩ := GTerm.IsSubterm.fresh_func h
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact ⟨a, ha, by rwa [T.normTerm_id_of_constructorStructural hT a (hco.2 a ha)]⟩
  const f args hco _ h := by
    rw [T.normTerm_id_of_constructorStructural hT _ hco] at h
    obtain ⟨a, ha, hsub⟩ := GTerm.IsSubterm.const_func h
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact ⟨a, ha, by rwa [T.normTerm_id_of_constructorStructural hT a (hco.2 a ha)]⟩

/-- **The carrier of a rewrite theory that invents no fresh and no public name keeps the
names.** -/
theorem GTheory.NamesKept.ofRTheory {R : RTheory Sig.toGTermSignature}
    (hf : NormFreshSubterm R.rNorm) (hc : NormConstSubterm R.rNorm) :
    (GTheory.ofRTheory R).NamesKept where
  fresh f args _ n h := hf f args n h
  const f args _ c h := hc f args c h

/-- **A fresh name of the normal form of a term without destructors is one of the term's**, over a
carrier that keeps the names. -/
theorem GTheory.NamesKept.fresh_subterm {T : GTheory Sig} (h : T.NamesKept) {n : Nat} :
    ∀ t : Sig.GTerm, t.constructorOnly = true →
      (GTerm.fresh n).IsSubterm (T.normTerm t) → (GTerm.fresh n).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m => intro _ hs; rw [T.atomsFixed.1] at hs; exact hs
  | const c => intro _ hs; rw [T.atomsFixed.2] at hs; exact hs
  | func f args ih =>
      intro hco hs
      obtain ⟨a, ha, hsub⟩ := h.fresh f args hco n hs
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      exact .func ha (ih a ha (hco.2 a ha) hsub)

/-- **A public name of the normal form of a term without destructors is one of the term's**,
over a carrier that keeps the names. -/
theorem GTheory.NamesKept.const_subterm {T : GTheory Sig} (h : T.NamesKept) {c : String} :
    ∀ t : Sig.GTerm, t.constructorOnly = true →
      (GTerm.const c).IsSubterm (T.normTerm t) → (GTerm.const c).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m => intro _ hs; rw [T.atomsFixed.1] at hs; exact hs
  | const c' => intro _ hs; rw [T.atomsFixed.2] at hs; exact hs
  | func f args ih =>
      intro hco hs
      obtain ⟨a, ha, hsub⟩ := h.const f args hco c hs
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      exact .func ha (ih a ha (hco.2 a ha) hsub)

/-- **A model's carrier keeps the names**: a composable builtin and the model's equations, none of
whose ground right-hand sides is a public name, as no equation the frontend reads mentions a name
(`ModuloTheory.generic`). -/
theorem RTheory.withDestructors_namesKept (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).NamesKept :=
  .ofRTheory (withDestructors_normFreshSubterm R D hc hd)
    (withDestructors_normConstSubterm R D hc hd hrhs)

end Tamalean.Core
