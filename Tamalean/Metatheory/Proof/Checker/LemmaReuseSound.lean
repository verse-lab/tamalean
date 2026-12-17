module

public import Tamalean.Engine.Proof.Checker.LemmaReuse
import Tamalean.Metatheory.Proof.Checker.InstantiateSound
public import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Metatheory.NonRedundant.Redundancy

/-!
# Reusing proved lemmas: the proofs

The certificate of a reusable lemma (`ReusableLemma.Holds`, `CertifiedLemma`), the constructors that
make a lemma from its proof (`ReusableLemma.ofHolds`, `ofModuloHolds`) with their certificates, and
the soundness of seeding (`ReusableLemma.seed`).  The code they are about is in `LemmaReuse.lean`.

**A lemma over the traces some criteria keep.**  A lemma proved over the traces the criteria `R`
keep (`TraceFormula.HoldsNonRedundant`, Tamarin's reading of a lemma about `KU`) holds on those
traces only (`ReusableLemma.HoldsOn`, `CertifiedLemmaOn`, `ofHoldsNonRedundant`).  It is seeded only
into a refutation over the same traces, with the trace's `R.NonRedundant` in hand
(`ReusableLemma.seedOn`): `certify`, which refutes over them every lemma it proves, through the
bridge for a lemma over every trace, and `certify_leaf` and the step tactics; never
`certify_all_traces`, which refutes over every trace.  A lemma that holds on every trace holds on
those (`ReusableLemma.Holds.holdsOn`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The certificate of a reusable lemma**: it holds on every valid trace. -/
def ReusableLemma.Holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (L : ReusableLemma registry) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), L.formula.evalT registry.theory dt tv iv

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A certificate for a lemma**, registered as an instance: the tactics seed a lemma only with a
certificate.  A lemma made from its proof (by `ofHolds` or `ofModuloHolds`) needs none: the
tactics unfold a lemma's definition to that constructor and take its certificate
(`ofHolds_holds`, `ofModuloHolds_holds`). -/
class CertifiedLemma {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (L : ReusableLemma registry) : Prop where
  holds : L.Holds

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ReusableLemma

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The lemma of a proved closed trace formula: its negation normal form.  The proof `h` is
what makes it a lemma; its certificate is `ofHolds_holds`. -/
def ofHolds {ψ : TraceFormula Sig} (_h : ψ.Holds registry)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc

/-- The lemma of a proof holds. -/
theorem ofHolds_holds {ψ : TraceFormula Sig} (h : ψ.Holds registry)
    (hc : (ψ.toNNF true).closed = true) : (ofHolds h hc).Holds := by
  intro dt htr hfu tv iv
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
  exact NNFFormula.realize_closed_lemma h hc.1 hc.2 htr hfu tv iv

/-- The lemma of a proved closed formula stated modulo the model's equations. -/
def ofModuloHolds [ModuloTheory registry] [LawfulCarrier registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry ψ)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry :=
  ofHolds ((ModuloTheory.holds_iff registry ψ).mp h) hc

/-- The lemma of a proof modulo the model's equations holds. -/
theorem ofModuloHolds_holds [ModuloTheory registry] [LawfulCarrier registry]
    {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry ψ) (hc : (ψ.toNNF true).closed = true) :
    (ofModuloHolds h hc).Holds :=
  ofHolds_holds _ hc

/-- **The certificate of a lemma over the traces `NR` keeps**: it holds on every valid trace that
meets `NR`. -/
def HoldsOn (NR : GDetailedTrace Sig → Prop) (L : ReusableLemma registry) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique → NR dt →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), L.formula.evalT registry.theory dt tv iv

/-- A lemma that holds on every valid trace holds on those `NR` keeps. -/
theorem Holds.holdsOn {L : ReusableLemma registry} (hL : L.Holds) (NR : GDetailedTrace Sig → Prop) :
    L.HoldsOn NR :=
  fun htr hfu _ tv iv => hL htr hfu tv iv

/-- The lemma of a closed trace formula proved over the traces the criteria `R` keep: its negation
normal form, as `ofHolds`.  Its certificate is `ofHoldsNonRedundant_holdsOn`, over those traces
only. -/
def ofHoldsNonRedundant {R : RedundancyCriteria registry} {ψ : TraceFormula Sig}
    (_h : ψ.HoldsNonRedundant registry R) (hc : (ψ.toNNF true).closed = true := by decide) :
    ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc

/-- The lemma of a proof over the traces the criteria keep holds on them. -/
theorem ofHoldsNonRedundant_holdsOn {R : RedundancyCriteria registry} {ψ : TraceFormula Sig}
    (h : ψ.HoldsNonRedundant registry R) (hc : (ψ.toNNF true).closed = true) :
    (ofHoldsNonRedundant h hc).HoldsOn R.NonRedundant := by
  intro dt htr hfu hn tv iv
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
  have h1 : (ψ.toNNF true).evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV :=
    (TraceFormula.toNNF_evalT registry.theory ψ true dt _ _).mpr (by simpa using h dt ⟨htr, hfu⟩ hn)
  exact (NNFFormula.evalT_congr_free registry.theory dt (ψ.toNNF true)
    (by simp [hc.1]) (by simp [hc.2])).mp h1

/-- **Seeding is sound**: a context extended by a seeded lemma that holds is realized wherever
the context is. -/
theorem seed (L : ReusableLemma registry) (hL : L.Holds) (offM offT : Nat)
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {ctx : Ctx Sig}
    (h : CtxRealized registry dt (.formula (L.seeded offM offT) :: ctx) → False) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, π, hπ, henv⟩
  apply h
  refine ⟨tv, iv, π, hπ, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed offM offT tv iv).mpr
      (hL htr hfu tv iv)
  · exact henv c hc

/-- **Seeding a lemma over the traces `NR` keeps is sound on them**: on a valid trace that meets
`NR`, a context extended by the seeded lemma is realized wherever the context is. -/
theorem seedOn (L : ReusableLemma registry) {NR : GDetailedTrace Sig → Prop} (hL : L.HoldsOn NR)
    (offM offT : Nat) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hn : NR dt) {ctx : Ctx Sig}
    (h : CtxRealized registry dt (.formula (L.seeded offM offT) :: ctx) → False) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, π, hπ, henv⟩
  apply h
  refine ⟨tv, iv, π, hπ, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed offM offT tv iv).mpr
      (hL htr hfu hn tv iv)
  · exact henv c hc

end ReusableLemma

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A certificate for a lemma over the traces `NR` keeps**, registered as an instance, as
`CertifiedLemma` is for a lemma over every trace.  A lemma made from its proof by
`ofHoldsNonRedundant` needs none. -/
class CertifiedLemmaOn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop)
    (L : ReusableLemma registry) : Prop where
  holdsOn : L.HoldsOn NR

end Tamalean.Metatheory
