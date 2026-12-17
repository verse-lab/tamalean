module

public import Tamalean.Metatheory.Theory.FreshSubtermSound
public import Tamalean.Metatheory.Normalized.ConstructorLaws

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

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization

variable {TSig : GTermSignature} [Destructors TSig]

/-- **The public-name subterm law**: a public name occurring in the normal form of an application
occurs in the normal form of one of its arguments.  The counterpart of `NormFreshSubterm`. -/
def NormConstSubterm (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args c, (GTerm.const c).IsSubterm (nrm (.func f args)) →
    ∃ a ∈ args, (GTerm.const c).IsSubterm (nrm a)

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- A public name inside an application sits inside one of its arguments. -/
theorem GTerm.IsSubterm.const_func {c : String} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : (GTerm.const c).IsSubterm (.func f args)) :
    ∃ a ∈ args, (GTerm.const c).IsSubterm a := by
  cases h with
  | func ha hsub => exact ⟨_, ha, hsub⟩

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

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

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- **Every composable rewrite theory modulo AC never invents a public name**: at a symbol of the
theory, an atom of the result is in an argument (`Composable.alien_subterm`), and at an opaque
symbol normalization is argument-wise. -/
theorem RTheory.Composable.normConstSubterm {R : RTheory TSig} (hc : R.Composable) :
    NormConstSubterm R.rNorm := by
  intro f args c h
  change (GTerm.const c).IsSubterm (norm R.top (.func f args)) at h
  show ∃ a ∈ args, (GTerm.const c).IsSubterm (norm R.top a)
  cases hf : R.isOpaque f with
  | true =>
      rw [R.gated.argwise f hf args] at h
      obtain ⟨b, hbm, hsub⟩ := GTerm.IsSubterm.const_func h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
      exact ⟨a, ha, hsub⟩
  | false =>
      rw [norm_func] at h
      obtain ⟨b, hbm, hsub⟩ :=
        hc.alien_subterm f hf _ _ h (fun _ _ heq => by cases heq)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbm
      exact ⟨a, ha, hsub⟩

/-! ## The layer of a model's equations -/

/-- **The rule's right-hand side is a public name.** -/
def GRewriteRule.rhsNamed (r : GRewriteRule TSig) : Bool :=
  match r.rhs with
  | .const _ => true
  | _ => false

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

omit hc in
/-- **A ground result names no public name** where the rule's right-hand side is none: it is a
nullary application. -/
theorem ground_no_const {r : GRewriteRule TSig} (hr : r ∈ D.rules)
    (hg : GRewriteRule.publicGround r.rhs = true)
    (hnc : r.rhsNamed = false)
    (τ : TermValuation TSig) (c : String) :
    ¬ (GTerm.const c).IsSubterm (r.rhs.eval τ) := by
  intro hsub
  rcases ground_result_cases R D hd hr hg τ with ⟨s, hs⟩ | ⟨c', hrhs, hv, -, -, -⟩
  · rcases GRewriteRule.publicGround_cases hg with ⟨s', hs'⟩ | ⟨c'', hc''⟩
    · simp [GRewriteRule.rhsNamed, hs'] at hnc
    · rw [hc''] at hs; cases hs
  · rw [hv] at hsub
    cases hsub with
    | func ha _ => cases ha

/-- **The layer of a model's equations keeps the public-name law** where no ground right-hand
side is a public name: a rule projects to a subterm of an argument or returns a nullary
application, an unmatched destructor head is inert, and everywhere else it is the base theory on
canonical arguments. -/
theorem destrTop_normConstSubterm (hR : NormConstSubterm R.rNorm)
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    NormConstSubterm (norm (destrTop R D)) := by
  intro f args c h
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsC : ∀ b ∈ cs, Canon (destrTop R D) b := by
    intro b hb'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ b ∈ cs, Canon R.top b := fun b h' => canon_c_to_r R D hd (hcsC b h')
  suffices ∃ b ∈ cs, (GTerm.const c).IsSubterm b by
    obtain ⟨b, hbmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hbmem
    exact ⟨a, ha, hsub⟩
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm] at h
          rcases match_result_cases D hr hm with ⟨b, hbmem, hsub⟩ | hg
          · exact ⟨b, hbmem, h.trans hsub⟩
          · exact (ground_no_const R D hd hr hg (hrhs r hr) _ c h).elim
      | none =>
          rw [destrTop_of_nomatch R D hf hm,
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          exact GTerm.IsSubterm.const_func h
  | none =>
      rw [destrTop_of_none R D hf] at h
      have hmap : cs.map (norm R.top) = cs :=
        (List.map_congr_left fun b h' => canon_norm_eq (hcsR b h')).trans (List.map_id _)
      obtain ⟨b, hbmem, hsub⟩ := hR f cs c (by
        change (GTerm.const c).IsSubterm (norm R.top (.func f cs))
        rw [norm_func, hmap]; exact h)
      refine ⟨b, hbmem, ?_⟩
      change (GTerm.const c).IsSubterm (norm R.top b) at hsub
      rwa [canon_norm_eq (hcsR b hbmem)] at hsub

/-- **A composable builtin with the model's equations never invents a public name** where no
ground right-hand side is one. -/
theorem withDestructors_normConstSubterm
    (hrhs : ∀ r ∈ D.rules, r.rhsNamed = false) :
    NormConstSubterm (RTheory.withDestructors R D hc hd).rNorm :=
  destrTop_normConstSubterm R D hc hd hc.normConstSubterm hrhs

end Layer

/-! ## The law of a carrier -/

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

end Tamalean.Engine
