module

public import Tamalean.Engine.Theory.FreshSubterm
public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theory.ACComposable

/-!
# Normalization never invents a fresh atom — not even as a subterm

`GTheory.normFreshOccurs` (`NormFreshOccurs`, `Theory.lean`) is the weak freshness law:
if normalizing an application *is* a fresh atom, that atom sat inside an argument.  It
covers exactly one step of collapse.

Following a fresh atom through the attacker's knowledge (`FreshOrigin.lean`) needs the same
law for a fresh atom that merely *occurs* in the result:

    NormFreshSubterm nrm :=
      ∀ f args n, ~n ⊑ nrm (f args) → ∃ a ∈ args, ~n ⊑ nrm a

This module states that law as a standalone proposition about a normalizer (it is *not* a
`GTheory` field: no carrier has to change) and proves it

* for the free theory (`GTheory.free_normFreshSubterm`);
* **generically for every composable rewrite theory modulo AC**
  (`RTheory.Composable.normFreshSubterm`): the destructor layer's `alien_subterm`
  obligation says a subterm of `R.top f args` that is an atom or foreign-headed came from an
  argument, and a fresh atom is a special case of that — no new per-theory proof;
* hence for the AC engine at any spec (`AC.acNorm_normFreshSubterm`, `GTheory.ofACSpec`,
  `RTheory.ofAC`);
* through the destructor layer (`destrTop_normFreshSubterm`, `withDestructors_normFreshSubterm`),
  so every folded model — builtin plus its own destructor equations — gets it for free.

The concrete theories (`Tamalean/Metatheory/Theories/DHGroup/FreshSubterm.lean`,
`Tamalean/Metatheory/Theories/Xor/FreshSubterm.lean`) are instances of the generic theorem at their
`Composable` proofs.

`NormFreshSubterm.subterm_of_norm` is its closed form: for a
normalizer that fixes the atoms, `~n ⊑ nrm t → ~n ⊑ t` for *every* term `t`.

The definitions it is about are in `FreshSubterm.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- A fresh atom inside an application sits inside one of its arguments (`refl` is
impossible: `~n` is not an application). -/
theorem GTerm.IsSubterm.fresh_func {n : Nat} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : (GTerm.fresh n).IsSubterm (.func f args)) :
    ∃ a ∈ args, (GTerm.fresh n).IsSubterm a := by
  cases h with
  | func ha hsub => exact ⟨_, ha, hsub⟩

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-! ## 1. Sanity: it is a generalization -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]

/-- The subterm law implies the weak law `NormFreshOccurs`. -/
theorem NormFreshSubterm.normFreshOccurs {nrm : GTerm TSig → GTerm TSig}
    (h : NormFreshSubterm nrm) : NormFreshOccurs nrm := by
  intro f args n hn
  exact h f args n (by rw [hn]; exact .refl _)

/-- **The closed form.**  For a normalizer that fixes the atoms, a fresh atom that occurs in
`nrm t` occurred in `t` — for every term, by induction through the applications. -/
theorem NormFreshSubterm.subterm_of_norm {nrm : GTerm TSig → GTerm TSig}
    (h : NormFreshSubterm nrm) (hfr : ∀ m, nrm (.fresh m) = .fresh m)
    (hc : ∀ c, nrm (.const c) = .const c) {n : Nat} :
    ∀ t : GTerm TSig, (GTerm.fresh n).IsSubterm (nrm t) → (GTerm.fresh n).IsSubterm t := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m => intro hs; rw [hfr] at hs; exact hs
  | const c => intro hs; rw [hc] at hs; exact hs
  | func f args ih =>
      intro hs
      obtain ⟨a, ha, hsub⟩ := h f args n hs
      exact .func ha (ih a ha hsub)

/-- The closed form at a bottom-up normalizer `norm nm`, which fixes the atoms by
definition. -/
theorem NormFreshSubterm.subterm_of_norm_nm {nm : NormConstructor TSig}
    (h : NormFreshSubterm (norm nm)) {n : Nat} (t : GTerm TSig)
    (hs : (GTerm.fresh n).IsSubterm (norm nm t)) : (GTerm.fresh n).IsSubterm t :=
  h.subterm_of_norm (fun _ => rfl) (fun _ => rfl) t hs

/-! ## 2. The free theory -/

/-- The identity normalizer. -/
theorem NormFreshSubterm.id : NormFreshSubterm (fun t : GTerm TSig => t) :=
  fun _ _ _ h => GTerm.IsSubterm.fresh_func h

/-- Any theory whose normalizer is the identity. -/
theorem NormFreshSubterm.of_syntactic {nrm : GTerm TSig → GTerm TSig}
    (hid : ∀ t, nrm t = t) : NormFreshSubterm nrm := by
  intro f args n h
  rw [hid] at h
  obtain ⟨a, ha, hsub⟩ := GTerm.IsSubterm.fresh_func h
  exact ⟨a, ha, by rw [hid]; exact hsub⟩

end Tamalean.Engine

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The free theory** satisfies the subterm law — definitionally the identity case. -/
theorem GTheory.free_normFreshSubterm : NormFreshSubterm (GTheory.free Sig).normTerm :=
  NormFreshSubterm.id

/-! ## 3. Every composable rewrite theory modulo AC, hence the AC engine

The destructor layer's `Composable.alien_subterm` says: at a symbol of the theory, a subterm
of `R.top f args` that is an atom or foreign-headed is a subterm of an argument.  A fresh
atom is neither an application nor foreign-headed, so the side condition is vacuous.  At an
opaque symbol, `R.gated.argwise` makes the normalizer argument-wise, so the fresh atom sits
in a normalized argument directly.  Nothing else is needed. -/

/-- **The generic law.**  Every composable rewrite theory modulo AC never invents a fresh
atom as a subterm. -/
theorem RTheory.Composable.normFreshSubterm {R : RTheory TSig} (hc : R.Composable) :
    NormFreshSubterm R.rNorm := by
  intro f args n h
  change (GTerm.fresh n).IsSubterm (norm R.top (.func f args)) at h
  show ∃ a ∈ args, (GTerm.fresh n).IsSubterm (norm R.top a)
  cases hf : R.isOpaque f with
  | true =>
      rw [R.gated.argwise f hf args] at h
      obtain ⟨c, hcm, hsub⟩ := GTerm.IsSubterm.fresh_func h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
      exact ⟨a, ha, hsub⟩
  | false =>
      rw [norm_func] at h
      obtain ⟨c, hcm, hsub⟩ :=
        hc.alien_subterm f hf _ _ h (fun _ _ heq => by cases heq)
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
      exact ⟨a, ha, hsub⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The AC engine at **any** spec: one AC symbol, several, or none. -/
theorem AC.acNorm_normFreshSubterm (A : AC.ACSpec TSig) : NormFreshSubterm (AC.acNorm A) :=
  (AC.ofAC_composable A).normFreshSubterm

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem RTheory.ofAC_normFreshSubterm (A : AC.ACSpec TSig) :
    NormFreshSubterm (RTheory.ofAC A).rNorm :=
  (AC.ofAC_composable A).normFreshSubterm

theorem GTheory.ofACSpec_normFreshSubterm (A : AC.ACSpec Sig.toGTermSignature) :
    NormFreshSubterm (GTheory.ofACSpec A).normTerm :=
  AC.acNorm_normFreshSubterm A

theorem GTheory.ofRTheory_normFreshSubterm (R : RTheory Sig.toGTermSignature)
    (hc : R.Composable) : NormFreshSubterm (GTheory.ofRTheory R).normTerm :=
  hc.normFreshSubterm

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature} [Destructors TSig]
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## 4. The destructor layer

`destrTop R D` given the law for `R.top`: a rule *projects* to a subterm of an argument or
returns a ground right-hand side, which has no fresh atom (`match_result_cases`), an unmatched destructor head is inert on canonical
arguments (`top_opaque_id`), and everywhere else it is `R.top` on `R`-canonical arguments,
where `R`'s own law applies.  Same spine as `destrTop_fresh_occurs`. -/

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

/-- The combined constructor inherits the subterm law from `R.top`. -/
theorem destrTop_normFreshSubterm (hR : NormFreshSubterm R.rNorm) :
    NormFreshSubterm (norm (destrTop R D)) := by
  intro f args n h
  rw [norm_func] at h
  set cs := args.map (norm (destrTop R D)) with hcs
  have hcsC : ∀ c ∈ cs, Canon (destrTop R D) c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_norm (destrTop_topCanon R D hc hd) a
  have hcsR : ∀ c ∈ cs, Canon R.top c := fun c h' => canon_c_to_r R D hd (hcsC c h')
  suffices ∃ c ∈ cs, (GTerm.fresh n).IsSubterm c by
    obtain ⟨c, hcmem, hsub⟩ := this
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcmem
    exact ⟨a, ha, hsub⟩
  cases hf : D.ruleFor f with
  | some r =>
      obtain ⟨hr, rfl⟩ := D.ruleFor_some hf
      cases hm : dmatchList r.args cs [] with
      | some σ =>
          rw [destrTop_of_match R D hf hm] at h
          rcases match_result_cases D hr hm with ⟨c, hcmem, hsub⟩ | hg
          · exact ⟨c, hcmem, h.trans hsub⟩
          · exact (ground_no_fresh R D hd hr hg _ n h).elim
      | none =>
          rw [destrTop_of_nomatch R D hf hm,
            top_opaque_id R (hd.head_opaque r hr) hcsR] at h
          exact GTerm.IsSubterm.fresh_func h
  | none =>
      rw [destrTop_of_none R D hf] at h
      have hmap : cs.map (norm R.top) = cs :=
        (List.map_congr_left fun c h' => canon_norm_eq (hcsR c h')).trans (List.map_id _)
      obtain ⟨c, hcmem, hsub⟩ := hR f cs n (by
        change (GTerm.fresh n).IsSubterm (norm R.top (.func f cs))
        rw [norm_func, hmap]; exact h)
      refine ⟨c, hcmem, ?_⟩
      change (GTerm.fresh n).IsSubterm (norm R.top c) at hsub
      rwa [canon_norm_eq (hcsR c hcmem)] at hsub

/-- **Every folded model** — a composable builtin plus its own destructor equations — never
invents a fresh atom as a subterm.  No hypothesis beyond what `withDestructors` already
takes: `R`'s law is `hc.normFreshSubterm`. -/
theorem withDestructors_normFreshSubterm :
    NormFreshSubterm (RTheory.withDestructors R D hc hd).rNorm :=
  destrTop_normFreshSubterm R D hc hd hc.normFreshSubterm

end Layer

/-- The same at the protocol carrier. -/
theorem withDestructors_theory_normFreshSubterm
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    NormFreshSubterm (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm :=
  withDestructors_normFreshSubterm R D hc hd

/-- Any AC builtin (including the free theory, `ACSpec.empty`) plus the model's destructors:
the carrier a builtins-only or AC-plus-destructors model gets. -/
theorem withDestructors_ofAC_normFreshSubterm (A : AC.ACSpec TSig) (D : DestructorRules TSig)
    (hd : D.DisjointFrom (RTheory.ofAC A)) :
    NormFreshSubterm (RTheory.withDestructors (RTheory.ofAC A) D (AC.ofAC_composable A) hd).rNorm :=
  withDestructors_normFreshSubterm _ _ _ _

end Tamalean.Metatheory
