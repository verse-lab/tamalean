module

public import Tamalean.Core.Search.GuardsMatch
public import Tamalean.Core.Search.ArgwiseMatch
public import Tamalean.Core.Theory.NamesKept
public import Tamalean.Core.Normalized.Constructible

/-!
# The bindings of the saturation's matches over normal forms

The definitions the proofs of the saturation's matches modulo the theory share
(`GuardsModuloActs.lean`, `GuardsModuloEqs.lean`, `GuardsMatchModulo.lean`).
-/

public section

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- **No binder of `xs` is a variable of a positive atom of the context `X`**: the leaf's
definitions and observations, which the saturation substitutes into a guard and matches it
against, mention none of them.  A negated atom, which the saturation reads neither as a
definition nor as an observation, may mention one. -/
@[expose] def BindersApart (xs : List TermMetaId) (X : Ctx Sig) : Prop :=
  ∀ a, Constraint.formula (.atom true a) ∈ X → ∀ m ∈ (NNFFormula.atom true a).termMetas, m ∉ xs

variable {registry : GRuleRegistry Sig}

/-- **The bindings bind each variable at its value modulo the theory**: each variable they bind is
bound to a pattern the matcher may bind (`Bindable`), which mentions no binder of `xs`, and whose
value under the construction's names has, after the normalizer, the variable's value under `θ`;
and every pattern they hold applies no destructor and is well formed, as the saturation tests
them.  Matching modulo the theory binds a variable to a part of a normal form, of the same value
modulo the theory as the part of the observation the guard's variable stands at. -/
structure BindsAtN (registry : GRuleRegistry Sig) (X : Ctx Sig) (tv : Sig.TermValuation)
    (xs : List TermMetaId) (θ : Sig.TermValuation) (σ : Bindings Sig) : Prop where
  lookup : ∀ m p, σ.lookup m = some p → Bindable registry X tv p ∧ (∀ v ∈ p.metas, v ∉ xs) ∧
    registry.theory.normTerm (p.eval (openNames registry X)) = θ m
  entries : ∀ b ∈ σ, b.2.constructorOnly = true ∧ b.2.wellFormed = true


end Tamalean.Core.Refutation.SolvedForm
