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
non-redundant traces, with or without restrictions, against any registry.  The conjuncts of a
formula imply it (`implies_conjuncts`): `certify`,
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

end Tamalean.Metatheory.Refutation.Induction
