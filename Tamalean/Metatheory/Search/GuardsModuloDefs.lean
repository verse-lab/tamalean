module

public import Tamalean.Metatheory.Search.GuardsMatch
public import Tamalean.Metatheory.Search.ArgwiseMatch
public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Normalized.Constructible

/-!
# The bindings of the saturation's matches over normal forms

The definitions the proofs of the saturation's matches modulo the theory share
(`GuardsModuloActs.lean`, `GuardsModuloEqs.lean`, `GuardsMatchModulo.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **No binder of `xs` is a variable of a positive atom of the context `X`**: the leaf's
definitions and observations, which the saturation substitutes into a guard and matches it
against, mention none of them.  A negated atom, which the saturation reads neither as a
definition nor as an observation, may mention one.  It holds of the binders the saturation
matches, which it renames apart from every variable of the leaf (`Search.Guarded.apart`,
`bindersApart_apart`). -/
@[expose] def BindersApart (xs : List TermMetaId) (X : Ctx Sig) : Prop :=
  ∀ a, Constraint.formula (.atom true a) ∈ X → ∀ m ∈ (NNFFormula.atom true a).termMetas, m ∉ xs

/-- **The equation guards of `g` bind its binders from its action guards' binders and slots**
(`EqsBind`), and every binder and slot binder is in a guard; every action guard is at a slot
binder.  The facts of a universal `guardedOf` reads as guarded that the matcher of its equation
guards reads (`GuardedBinds.of_guardedOf`). -/
structure GuardedBinds (g : Guarded Sig) : Prop where
  eqsBind : EqsBind g.xs g.is (· ∈ g.guards.flatMap (·.1.metas)) (· ∈ g.guards.map (·.2)) g.eqs
  binders : ∀ x ∈ g.xs, x ∈ g.guards.flatMap (·.1.metas) ∨ x ∈ g.eqs.flatMap eqTermMetas
  slots : ∀ i ∈ g.is, i ∈ g.guards.map (·.2) ∨ i ∈ g.eqs.flatMap eqSlots
  guardSlots : ∀ p ∈ g.guards, p.2 ∈ g.is

/-- A universal `guardedOf` reads as guarded binds its binders so. -/
theorem GuardedBinds.of_guardedOf {φ : NNFFormula Sig} {g : Guarded Sig}
    (hg : guardedOf φ = some g) : GuardedBinds g :=
  ⟨eqsBind_of_guardedOf hg, (binders_of_guardedOf hg).1, (binders_of_guardedOf hg).2.1,
    (binders_of_guardedOf hg).2.2⟩

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **The bindings bind each variable at its value modulo the theory**: each variable they bind is
bound to a pattern the matcher may bind (`Bindable`), which mentions no binder of `xs`, and whose
value under the construction's names has, after the normalizer, the variable's value under `θ`;
and every pattern they hold applies no destructor and is well formed, as the saturation tests
them.  Matching modulo the theory binds a variable to a part of a normal form, of the same value
modulo the theory as the part of the observation the guard's variable stands at. -/
structure BindsAtN (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (tv : Sig.TermValuation)
    (xs : List TermMetaId) (θ : Sig.TermValuation) (σ : Bindings Sig) : Prop where
  lookup : ∀ m p, σ.lookup m = some p → Bindable registry X tv p ∧ (∀ v ∈ p.metas, v ∉ xs) ∧
    registry.theory.normTerm (p.eval (openNames registry X)) = θ m
  entries : ∀ b ∈ σ, b.2.constructorOnly = true ∧ b.2.wellFormed = true


end Tamalean.Metatheory.Refutation.SolvedForm
