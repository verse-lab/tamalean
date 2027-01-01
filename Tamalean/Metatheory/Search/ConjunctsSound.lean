module

public import Tamalean.Engine.Search.Seed
public import Tamalean.Metatheory.Search.SeedSound
public import Tamalean.Metatheory.NonRedundant.Restrictions
public import Tamalean.Metatheory.Normalized.ModuloTheorySound

/-!
# A lemma from formulas that imply it, its conjuncts among them

Every statement of an all-traces lemma reads its formula on each trace of a set, whatever the
registry, the criteria and the restrictions.  So it transfers from formulas that imply its formula
on every trace (`Implies`, and the statements' `…_of_implies`): over every trace or over
non-redundant traces, with or without restrictions, against any registry, the textbook attacker's
included.  The conjuncts of a formula imply it (`implies_conjuncts`): `certify`,
`certify_all_traces` and `refute_enter` replace a lemma that is a conjunction at the top by its
conjuncts through these theorems (`conjunctGoals?`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Induction
open Tamalean.Engine Tamalean.Engine.Refutation

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Seed Tamalean.Engine.Refutation.Seed

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The statements of an all-traces lemma -/

/-- **The formulas `ψs` imply `φ` on every trace**: under every theory, on every trace and at
every valuation where all of them hold, `φ` holds.  Every statement of an all-traces lemma reads
its formula on each trace of a set, so it transfers along this. -/
def Implies (ψs : List (TraceFormula Sig)) (φ : TraceFormula Sig) : Prop :=
  ∀ (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
    (∀ ψ ∈ ψs, ψ.evalT T dt tv iv) → φ.evalT T dt tv iv

/-- The conjuncts imply the lemma. -/
theorem implies_conjuncts (φ : TraceFormula Sig) : Implies (conjuncts φ) φ :=
  fun T dt tv iv h => (conjuncts_evalT T dt φ tv iv).mpr h

theorem holds_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ψs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ψ.Holds registry) :
    φ.Holds registry :=
  fun dt htr hfu => h _ dt _ _ fun ψ hψ => hs ψ hψ dt htr hfu

theorem holdsNonRedundant_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ψ.HoldsNonRedundant registry R) :
    φ.HoldsNonRedundant registry R :=
  fun dt hv hn => h _ dt _ _ fun ψ hψ => hs ψ hψ dt hv hn

theorem holdsUnder_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)}
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ψ.HoldsUnder registry Rs) : φ.HoldsUnder registry Rs :=
  fun dt ha => h _ dt _ _ fun ψ hψ => hs ψ hψ dt ha

/-- Under restrictions in the formula, as a lemma of a model with restrictions is through its
bridge. -/
theorem holdsRestricted_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)} {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, (ψ.restricted Rs).Holds registry) :
    (φ.restricted Rs).Holds registry :=
  fun dt htr hfu => (TraceFormula.evalT_restricted _ _ _ _ Rs φ).mpr fun hr =>
    h _ dt _ _ fun ψ hψ => (TraceFormula.evalT_restricted _ _ _ _ Rs ψ).mp (hs ψ hψ dt htr hfu) hr

theorem holdsNonRedundantUnder_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {Rs : List (TraceFormula Sig)}
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ψ.HoldsNonRedundantUnder registry R Rs) :
    φ.HoldsNonRedundantUnder registry R Rs :=
  fun dt ha hn => h _ dt _ _ fun ψ hψ => hs ψ hψ dt ha hn

/-- Modulo the registry's equations, through the checker's statement (`ModuloTheory.holds_iff`). -/
theorem moduloHolds_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ModuloTheory.Holds registry ψ) : ModuloTheory.Holds registry φ :=
  (ModuloTheory.holds_iff registry φ).mpr
    (holds_of_implies h fun ψ hψ => (ModuloTheory.holds_iff registry ψ).mp (hs ψ hψ))

/-- Under restrictions modulo the registry's equations, through the statement of one formula
(`ModuloTheory.holdsUnder_iff`) and the checker's. -/
theorem moduloHoldsUnder_of_implies {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    {Rs : List (TraceFormula Sig)} {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ModuloTheory.HoldsUnder registry Rs ψ) :
    ModuloTheory.HoldsUnder registry Rs φ := by
  have hu : ∀ χ, ModuloTheory.HoldsUnder registry Rs χ ↔ χ.HoldsUnder registry Rs := fun χ =>
    (ModuloTheory.holdsUnder_iff Rs χ).trans
      ((ModuloTheory.holds_iff registry _).trans (TraceFormula.holdsUnder_iff Rs χ).symm)
  exact (hu φ).mpr (holdsUnder_of_implies h fun ψ hψ => (hu ψ).mp (hs ψ hψ))

end Tamalean.Metatheory.Refutation.Induction
