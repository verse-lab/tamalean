module

public import Tamalean.Engine.Proof.Checker.LemmaReuse
import Tamalean.Core.Proof.Checker.InstantiateSound
public import Tamalean.Core.Normalized.ModuloTheorySound
public import Tamalean.Core.Normalized.ConstraintLanguageSound

/-!
# Reusing proved lemmas: the proofs

The certificate of a reusable lemma (`ReusableLemma.Holds`, `CertifiedLemma`), the constructors that
make a lemma from its proof (`ReusableLemma.ofHolds`, `ofModuloHolds`) with their certificates, and
the soundness of seeding (`ReusableLemma.seed`).  The code they are about is in `LemmaReuse.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The certificate of a reusable lemma**: it holds on every valid trace. -/
def ReusableLemma.Holds {registry : GRuleRegistry Sig} (L : ReusableLemma registry) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), L.formula.evalT registry.theory dt tv iv

/-- **A certificate for a lemma**, registered as an instance: the tactics seed a lemma only with a
certificate.  A lemma made from its proof (by `ofHolds` or `ofModuloHolds`) needs none: the
tactics unfold a lemma's definition to that constructor and take its certificate
(`ofHolds_holds`, `ofModuloHolds_holds`). -/
class CertifiedLemma {registry : GRuleRegistry Sig} (L : ReusableLemma registry) : Prop where
  holds : L.Holds

namespace ReusableLemma

variable {registry : GRuleRegistry Sig}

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
def ofModuloHolds [ModuloTheory registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry ψ)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry :=
  ofHolds ((ModuloTheory.holds_iff registry ψ).mp h) hc

/-- The lemma of a proof modulo the model's equations holds. -/
theorem ofModuloHolds_holds [ModuloTheory registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry ψ) (hc : (ψ.toNNF true).closed = true) :
    (ofModuloHolds h hc).Holds :=
  ofHolds_holds _ hc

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

end ReusableLemma

end Tamalean.Core
