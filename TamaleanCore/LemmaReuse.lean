import TamaleanCore.Instantiate
import TamaleanCore.ModuloTheory

/-!
# Reusing proved lemmas in a refutation

Tamarin's `[reuse]` lemmas are added to the constraint system of later proofs and
instantiated whenever an action matches their guard.  The guard is every action and every
equality among the conjuncts of the lemma's antecedent (`formulaToGuarded` in Tamarin's
`Guarded.hs`): an equality one side of which the actions fix binds the variables of its other
side, and one both sides of which are fixed must hold in the branch
(`Refutation.Search.guardedOf`, `Refutation.Search.matchEqGuards`).  Here a proved
trace-formula lemma becomes a `ReusableLemma`: its closed NNF with the proof that it holds on
every valid trace.  Seeding it (`ReusableLemma.seed`) adds it to a refutation's context as a
formula constraint, with its variables moved above the context's (`shiftM`/`shiftT`), so that
instantiating it (`Reduction.instantiate`) can substitute the context's terms under its binders
without capture.  The search matches a guard as Tamarin does, also modulo the theory under a
carrier with AC or rewrite equations (`Refutation.Search.matchActModE`).  It takes each instance
once: it records the instances taken on a path, and takes only instances that add something the
context does not already hold.

`certify`, `check?` and `check!` seed lemmas into the property's refutation, `certify_leaf` and
`refute!` into the leaf they close, and `reuse` at any point of an interactive refutation.  A
model registers the lemmas they seed by default with a `DefaultLemmas` instance (none by
default); `… with lemmas` passes them explicitly instead.  A lemma the context already holds (a
`reuse` before `refute!`, say) is not seeded again (`seededIn`).  The step-by-step tactics seed
nothing.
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

/-- The ids of a formula's message and time binders. -/
def NNFFormula.binderIds : NNFFormula Sig → List Nat × List Nat
  | .tt | .ff | .atom _ _ => ([], [])
  | .and a b | .or a b => (a.binderIds.1 ++ b.binderIds.1, a.binderIds.2 ++ b.binderIds.2)
  | .allM _ x b | .exM _ x b => (x.val :: b.binderIds.1, b.binderIds.2)
  | .allT i b | .exT i b => (b.binderIds.1, i.val :: b.binderIds.2)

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

/-- How far `φ`'s binders of one kind sit above `L`'s (`0` when either has none). -/
private def binderOffset (ofL ofφ : List Nat) : Nat :=
  match ofL.min?, ofφ.min? with
  | some a, some b => b - a
  | _, _ => 0

/-- The lemma is already seeded in the context: a formula of the context is the lemma with its
variables moved up (`seeded`), at the offsets its binders show.  Seeding it again would add
nothing, so the tactics that seed lemmas skip it. -/
def seededIn (L : ReusableLemma registry) (ctx : Ctx Sig) : Bool :=
  let (ms, ts) := L.formula.binderIds
  ctx.any fun c => match c with
    | .formula φ =>
        let (ms', ts') := φ.binderIds
        φ == L.seeded (binderOffset ms ms') (binderOffset ts ts')
    | _ => false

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

/-- The lemmas `certify`, `certify_leaf`, `check?`, `check!` and `refute!` seed for a registry
when no `with` clause gives them (none unless a model registers some). -/
class DefaultLemmas (registry : GRuleRegistry Sig) where
  lemmas : List (ReusableLemma registry)

instance (priority := low) (registry : GRuleRegistry Sig) : DefaultLemmas registry := ⟨[]⟩

end TamaleanCore
