module

public import Tamalean.Engine.Theory.Theory
public import Tamalean.Core.Theory.DestructorLayerSound
public import Tamalean.Core.Theory.ACComposable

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

The concrete theories (`Tamalean/Theories/DHGroup/FreshSubterm.lean`,
`Tamalean/Theories/Xor/FreshSubterm.lean`) are instances of the generic theorem at their
`Composable` proofs.

`NormFreshSubterm.subterm_of_norm` is its closed form: for a
normalizer that fixes the atoms, `~n ⊑ nrm t → ~n ⊑ t` for *every* term `t`.

The law is defined in `Theory.lean`, next to the weak law `NormFreshOccurs`; the two theorems
the carrier's flag reads (`RTheory.Composable.normFreshSubterm`, `destrTop_normFreshSubterm`) are
in `DestructorLayerSound.lean`, before the layer that sets it.
-/

public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-! ## 1. Sanity: it is a generalization -/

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

variable {Sig : GProtocolSignature}

/-- **The free theory** satisfies the subterm law — definitionally the identity case. -/
theorem GTheory.free_normFreshSubterm : NormFreshSubterm (GTheory.free Sig).normTerm :=
  NormFreshSubterm.id

/-! ## 3. Every composable rewrite theory modulo AC, hence the AC engine

The destructor layer's `Composable.alien_subterm` says: at a symbol of the theory, a subterm
of `R.top f args` that is an atom or foreign-headed is a subterm of an argument.  A fresh
atom is neither an application nor foreign-headed, so the side condition is vacuous.  At an
opaque symbol, `R.gated.argwise` makes the normalizer argument-wise, so the fresh atom sits
in a normalized argument directly.  Nothing else is needed. -/

/-- The AC engine at **any** spec: one AC symbol, several, or none. -/
theorem AC.acNorm_normFreshSubterm (A : AC.ACSpec TSig) : NormFreshSubterm (AC.acNorm A) :=
  (AC.ofAC_composable A).normFreshSubterm

theorem RTheory.ofAC_normFreshSubterm (A : AC.ACSpec TSig) :
    NormFreshSubterm (RTheory.ofAC A).rNorm :=
  (AC.ofAC_composable A).normFreshSubterm

theorem GTheory.ofACSpec_normFreshSubterm (A : AC.ACSpec Sig.toGTermSignature) :
    NormFreshSubterm (GTheory.ofACSpec A).normTerm :=
  AC.acNorm_normFreshSubterm A

theorem GTheory.ofRTheory_normFreshSubterm (R : RTheory Sig.toGTermSignature)
    (hc : R.Composable) : NormFreshSubterm (GTheory.ofRTheory R).normTerm :=
  hc.normFreshSubterm

/-! ## 4. The destructor layer

`destrTop R D` given the law for `R.top`: a rule *projects* to a subterm of an argument or
returns a ground right-hand side, which has no fresh atom (`match_result_cases`), an unmatched destructor head is inert on canonical
arguments (`top_opaque_id`), and everywhere else it is `R.top` on `R`-canonical arguments,
where `R`'s own law applies.  Same spine as `destrTop_fresh_occurs`. -/

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)

include hc hd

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

end Tamalean.Core
