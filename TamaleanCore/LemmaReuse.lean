import TamaleanCore.Instantiate
import TamaleanCore.ModuloTheory

/-!
# Reusing proved lemmas in a refutation

Tamarin's `[reuse]` lemmas are added to the constraint system of later proofs and
instantiated whenever an action matches their guard.  Here a proved trace-formula lemma
becomes a `ReusableLemma`: its closed NNF with the proof that it holds on every valid trace.
Seeding it (`ReusableLemma.seed`) adds it to a refutation's context as a formula constraint,
with its variables moved above the context's (`shiftM`/`shiftT`), so that instantiating it
(`Reduction.instantiate`) can substitute the context's terms under its binders without
capture.  The search matches a guard as Tamarin does, also modulo the theory under a carrier
with AC or rewrite equations (`Refutation.Search.matchActModE`).  It takes each instance once:
it records the instances taken on a path, and takes only instances that add something the
context does not already hold.

`certify`, `check?`, `check!` and `refute!` seed lemmas, and so does `reuse` at any point of an
interactive refutation.  A model registers the lemmas they seed by default with a
`DefaultLemmas` instance (none by default); `… with lemmas` passes them explicitly instead.
`certify_leaf` and the step-by-step tactics seed nothing: they work on the context they are
given.
-/

namespace TamaleanCore

open Refutation.Checker

variable {Sig : GProtocolSignature}

/-- A proved, closed lemma, ready to be seeded into a refutation. -/
structure ReusableLemma (registry : GRuleRegistry Sig) where
  /-- The lemma, in negation normal form. -/
  formula : NNFFormula Sig
  closed : formula.closed = true
  holds : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ (tv : Sig.TermValuation) (iv : TimeValuation), formula.evalT registry.theory dt tv iv

namespace ReusableLemma

variable {registry : GRuleRegistry Sig}

/-- A proved closed trace-formula lemma. -/
def ofHolds {ψ : TraceFormula Sig} (h : ψ.Holds registry)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc
  holds := by
    intro dt htr hfu tv iv
    simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
    exact NNFFormula.realize_closed_lemma h hc.1 hc.2 htr hfu tv iv

/-- A proved closed lemma stated modulo the model's equations. -/
def ofModuloHolds [ModuloTheory registry] {ψ : TraceFormula Sig}
    (h : ModuloTheory.Holds registry ψ)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry :=
  ofHolds ((ModuloTheory.holds_iff registry ψ).mp h) hc

/-- The formula seeded into a context: the lemma with its variables moved up by the offsets. -/
def seeded (L : ReusableLemma registry) (offM offT : Nat) : NNFFormula Sig :=
  L.formula.mapVars (shiftM offM) (shiftT offT)

/-- **Seeding is sound**: a context extended by a seeded lemma is realized wherever the
context is. -/
theorem seed (L : ReusableLemma registry) (offM offT : Nat) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {ctx : Ctx Sig}
    (h : CtxRealized registry dt (.formula (L.seeded offM offT) :: ctx) → False) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, henv⟩
  apply h
  refine ⟨tv, iv, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact (NNFFormula.evalT_shift_closed registry.theory dt L.closed offM offT tv iv).mpr
      (L.holds htr hfu tv iv)
  · exact henv c hc

end ReusableLemma

/-- The lemmas `certify`, `check?`, `check!` and `refute!` seed for a registry when no `with`
clause gives them (none unless a model registers some). -/
class DefaultLemmas (registry : GRuleRegistry Sig) where
  lemmas : List (ReusableLemma registry)

instance (priority := low) (registry : GRuleRegistry Sig) : DefaultLemmas registry := ⟨[]⟩

end TamaleanCore
