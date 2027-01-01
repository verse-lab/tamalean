module

public import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
public import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
public import Tamalean.Metatheory.NonRedundant.RestrictedReuse
public import Tamalean.Metatheory.Textbook.Layers
public import Tamalean.Metatheory.Search.SeedSound
import Tamalean.Metatheory.Normalized.FormulaInstSound

/-!
# Source tables refined by lemmas under restrictions

A model with restrictions states its lemmas over the traces the restrictions admit
(`ModuloTheory.HoldsUnder`).  Tamarin proves its `[sources]` lemmas under the restrictions,
refines its sources with them, and proves every later lemma, all under the same restrictions,
with the refined sources.  A lemma under restrictions holds on the traces where they hold, not on
every trace, so a table it refines is certified over those traces only:

* **the traces** (`RedundancyCriteria.NonRedundantUnder R Rs`): the traces the criteria `R` keep
  on which every restriction of `Rs` holds (`GRuleRegistry.RestrictionsHold`).  A table entry's
  certificate (`SourceEntry.CheckedOn`) is over a set of traces already, and a refined table is
  certified over this one: its closed leaves need the criteria's traces only, and its seeds hold
  there, a lemma under restrictions among `Rs` (`ReusableLemma.ofTextbookUnder_holdsOnUnder` and
  the other forms) as a lemma over every trace or the criteria's traces does;
* **the table as graph sources** (`SourceEntry.graphSourcesExtendOnUnder`): certified over the
  same traces (`SourceEntry.graphExtendsOnOn`), and registered as the registry's sources under
  the restrictions (`DefaultGraphSourcesUnderRestrictions`, with `CertifiedGraphSourcesOn` over
  those traces), beside its sources under the criteria, which stay;
* **a goal that reads it**: `certify` enters a lemma under restrictions with the hypothesis that
  the restrictions hold on the trace (`Seed.holdsNonRedundant_restricted_of_seedOf`: a trace that
  realizes the seed of `Rs → φ` satisfies `Rs`; and, by induction,
  `Induction.holdsNonRedundant_of_stepCasesUnder`, for the safe ones), and a plan with the table
  is checked by `checkTree_sound` at these traces, the trace's membership built from
  that hypothesis and the containment of the table's restrictions in the goal's
  (`RedundancyCriteria.NonRedundantUnder.of`, the kernel deciding `TraceFormula.restrictionsIn`).

A trace on which a restriction of the table fails never gets the hypothesis, so it never reaches
the table.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The traces -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The restrictions `Rs` hold on the trace `dt`**: every formula of `Rs`, a closed trace
formula, is true of it. -/
def GRuleRegistry.RestrictionsHold (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Rs : List (TraceFormula Sig)) (dt : GDetailedTrace Sig) : Prop :=
  ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- Restrictions among `Rs'` hold where `Rs'` hold. -/
theorem GRuleRegistry.RestrictionsHold.mono {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {Rs Rs' : List (TraceFormula Sig)} {dt : GDetailedTrace Sig}
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) (h : registry.RestrictionsHold Rs' dt) :
    registry.RestrictionsHold Rs dt :=
  fun r hr => h r (TraceFormula.mem_of_restrictionsIn hin r hr)

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The traces the criteria `R` keep on which the restrictions `Rs` hold**: the set a source
table refined by lemmas under `Rs` is certified over. -/
def RedundancyCriteria.NonRedundantUnder {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (Rs : List (TraceFormula Sig)) (dt : GDetailedTrace Sig) :
    Prop :=
  R.NonRedundant dt ∧ registry.RestrictionsHold Rs dt

/-- Such a trace is one the criteria keep. -/
theorem RedundancyCriteria.NonRedundantUnder.nonRedundant {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {R : RedundancyCriteria registry} {Rs : List (TraceFormula Sig)}
    {dt : GDetailedTrace Sig} (h : R.NonRedundantUnder Rs dt) : R.NonRedundant dt :=
  h.1

/-- **A trace the criteria keep, on which restrictions `Rs'` hold, is one of the traces of the
restrictions `Rs` among them**: how a goal under `Rs'` reaches a table under `Rs`. -/
theorem RedundancyCriteria.NonRedundantUnder.of {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {R : RedundancyCriteria registry} {Rs Rs' : List (TraceFormula Sig)}
    {dt : GDetailedTrace Sig} (hn : R.NonRedundant dt)
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) (hr : registry.RestrictionsHold Rs' dt) :
    R.NonRedundantUnder Rs dt :=
  ⟨hn, hr.mono hin⟩

/-! ## The lemmas that refine such a table -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ReusableLemma

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The lemma of a closed formula proved over the normalized traces the restrictions `Rs` admit
(`TraceFormula.HoldsUnder`): its negation normal form.  Its certificate over the traces of a table
under restrictions that contain `Rs` is `ofHoldsUnderNormalized_holdsOnUnder`. -/
def ofHoldsUnderNormalized {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (_h : ψ.HoldsUnder registry Rs) (hc : (ψ.toNNF true).closed = true := by decide) :
    ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc

/-- The lemma of a closed formula proved over the admitted traces the criteria `R` keep
(`TraceFormula.HoldsNonRedundantUnder`, and `ModuloTheory.HoldsNonRedundantUnder`, which is it for
the registry's criteria): its negation normal form.  Its certificate is
`ofHoldsNonRedundantUnder_holdsOnUnder`. -/
def ofHoldsNonRedundantUnder {R : RedundancyCriteria registry} {Rs : List (TraceFormula Sig)}
    {ψ : TraceFormula Sig} (_h : ψ.HoldsNonRedundantUnder registry R Rs)
    (hc : (ψ.toNNF true).closed = true := by decide) : ReusableLemma registry where
  formula := ψ.toNNF true
  closed := hc

/-- **A lemma over the traces `NR` keeps holds over fewer traces.** -/
theorem HoldsOn.weaken {L : ReusableLemma registry} {NR NR' : GDetailedTrace Sig → Prop}
    (h : L.HoldsOn NR) (hw : ∀ dt, NR' dt → NR dt) : L.HoldsOn NR' :=
  fun htr hfu hn tv iv => h htr hfu (hw _ hn) tv iv

/-- **A lemma over the traces the criteria keep holds on those of them where restrictions
hold.** -/
theorem HoldsOn.under {L : ReusableLemma registry} {R : RedundancyCriteria registry}
    (h : L.HoldsOn R.NonRedundant) (Rs : List (TraceFormula Sig)) :
    L.HoldsOn (R.NonRedundantUnder Rs) :=
  h.weaken fun _ hn => hn.1

/-- **The certificate of the lemma of a closed formula `ψ`** over the traces `NR` keeps, from `ψ`
on each of them: its negation normal form holds there, under every valuation, since it is
closed. -/
theorem holdsOn_of_evalT {ψ : TraceFormula Sig} (hc : (ψ.toNNF true).closed = true)
    {NR : GDetailedTrace Sig → Prop}
    (h : ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → NR dt →
      ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    (⟨ψ.toNNF true, hc⟩ : ReusableLemma registry).HoldsOn NR := by
  intro dt htr hfu hn tv iv
  have hc' := hc
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc'
  have h1 : (ψ.toNNF true).evalT registry.theory dt (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV :=
    (TraceFormula.toNNF_evalT registry.theory ψ true dt _ _).mpr (by simpa using h dt htr hfu hn)
  exact (NNFFormula.evalT_congr_free registry.theory dt (ψ.toNNF true)
    (by simp [hc'.1]) (by simp [hc'.2])).mp h1

/-- **A lemma proved under the restrictions `Rs`, modulo the equations, holds on the traces of a
table under restrictions `Rs'` that contain them** (`ModuloTheory.HoldsUnder.on_admittedT`). -/
theorem ofHoldsUnder_holdsOnUnder [ModuloTheory registry] [LawfulCarrier registry]
    {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (h : ModuloTheory.HoldsUnder registry Rs ψ) (hc : (ψ.toNNF true).closed = true)
    (R : RedundancyCriteria registry) {Rs' : List (TraceFormula Sig)}
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) :
    (ofHoldsUnder h hc).HoldsOn (R.NonRedundantUnder Rs') :=
  holdsOn_of_evalT hc fun _ htr hfu hn => h.on_admittedT hin ⟨⟨htr, hfu⟩, hn.2⟩

/-- **A lemma proved under the restrictions `Rs` against the textbook attacker** (a `.spthy`
lemma of a theory with restrictions) **holds on the traces of a table under restrictions `Rs'`
that contain them**: the bridge under restrictions (`TextbookAttacker.holdsUnder_iff`, for a
formula that is stuck-invariant under them, which the kernel decides) takes it to the registry's
normalized traces. -/
theorem ofTextbookUnder_holdsOnUnder [ModuloTheory registry] [LawfulCarrier registry]
    [TextbookRequirements registry] {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (h : ModuloTheory.HoldsUnder registry.textbook Rs ψ) (hc : (ψ.toNNF true).closed = true)
    (hφ : (ψ.restricted Rs).stuckInvariantB = true)
    (R : RedundancyCriteria registry) {Rs' : List (TraceFormula Sig)}
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) :
    (ofTextbookUnder h hc).HoldsOn (R.NonRedundantUnder Rs') :=
  holdsOn_of_evalT hc fun dt htr hfu hn =>
    (TraceFormula.evalT_restricted _ _ _ _ Rs ψ).mp
      ((TextbookAttacker.holdsUnder_iff Rs hφ).mp h dt htr hfu) (hn.2.mono hin)

/-- **A lemma proved over the normalized traces the restrictions `Rs` admit holds on the traces of
a table under restrictions that contain them.** -/
theorem ofHoldsUnderNormalized_holdsOnUnder {Rs : List (TraceFormula Sig)}
    {ψ : TraceFormula Sig} (h : ψ.HoldsUnder registry Rs) (hc : (ψ.toNNF true).closed = true)
    (R : RedundancyCriteria registry) {Rs' : List (TraceFormula Sig)}
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) :
    (ofHoldsUnderNormalized h hc).HoldsOn (R.NonRedundantUnder Rs') :=
  holdsOn_of_evalT hc fun _ htr hfu hn => h _ ⟨⟨htr, hfu⟩, hn.2.mono hin⟩

/-- **A lemma of a model proved under its restrictions** (through the model's bridge, its formula
under them over normalized traces) **holds on the traces of a table under restrictions that contain
them.** -/
theorem ofHoldsRestricted_holdsOnUnder {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (h : (ψ.restricted Rs).Holds registry) (hc : (ψ.toNNF true).closed = true)
    (R : RedundancyCriteria registry) {Rs' : List (TraceFormula Sig)}
    (hin : TraceFormula.restrictionsIn Rs Rs' = true) :
    (ofHoldsRestricted h hc).HoldsOn (R.NonRedundantUnder Rs') :=
  holdsOn_of_evalT hc fun dt htr hfu hn =>
    (TraceFormula.evalT_restricted _ _ _ _ Rs ψ).mp (h dt htr hfu) (hn.2.mono hin)

/-- **A lemma proved over the admitted traces the criteria `R` keep holds on the traces of a table
under restrictions that contain its own, for the same criteria.** -/
theorem ofHoldsNonRedundantUnder_holdsOnUnder {R : RedundancyCriteria registry}
    {Rs : List (TraceFormula Sig)} {ψ : TraceFormula Sig}
    (h : ψ.HoldsNonRedundantUnder registry R Rs) (hc : (ψ.toNNF true).closed = true)
    {Rs' : List (TraceFormula Sig)} (hin : TraceFormula.restrictionsIn Rs Rs' = true) :
    (ofHoldsNonRedundantUnder h hc).HoldsOn (R.NonRedundantUnder Rs') :=
  holdsOn_of_evalT hc fun _ htr hfu hn => h _ ⟨⟨htr, hfu⟩, hn.2.mono hin⟩ hn.1

end ReusableLemma

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The table as graph sources -/

namespace Refutation.Checker
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

/-- **The graph sources of a registry under restrictions**, certified over the traces its criteria
keep on which the restrictions hold (`CertifiedGraphSourcesOn` for
`RedundancyCriteria.NonRedundantUnder R restrictions`): the source table refined by lemmas under
`restrictions` (`source_table with`), with the table of premise goals behind it.  `certify` reads
them, in place of the registry's `DefaultGraphSourcesUnderCriteria`, on a goal entered with the
hypothesis that restrictions containing `restrictions` hold on its trace. -/
class DefaultGraphSourcesUnderRestrictions (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] where
  restrictions : List (TraceFormula Sig)
  sources : List (GraphSource Sig)

end Refutation.Checker
end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
namespace Refutation.Checker
open Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

/-- **A table certified over the traces the criteria keep on which the restrictions `Rs` hold is
certified as graph sources over them** (`SourceEntry.graphExtendsOnOn`). -/
theorem SourceEntry.graphSourcesExtendOnUnder (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] (Rs : List (TraceFormula Sig))
    {table : List (SourceEntry Sig)}
    (h : ∀ e ∈ table, e.CheckedOn registry R.checkerData (R.NonRedundantUnder Rs)) :
    ∀ g ∈ SourceEntry.graphSources table, g.ExtendsOn registry (R.NonRedundantUnder Rs) := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact SourceEntry.graphExtendsOnOn registry R (fun _ h => h.1) (h e he)

/-- `SourceEntry.graphSourcesExtendOnUnder`, with the entries' cases given
(`SourceEntry.graphSourcesWith`). -/
theorem SourceEntry.graphSourcesWithExtendOnUnder (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (R : RedundancyCriteria registry)
    [ReductionEvidence R] [ReductionEvidenceSound R] (Rs : List (TraceFormula Sig))
    {table : List (SourceEntry Sig)} {cases : List (List (Ctx Sig))}
    (h : ∀ e ∈ table, e.CheckedOn registry R.checkerData (R.NonRedundantUnder Rs))
    (hc : table.map SourceEntry.cases = cases) :
    ∀ g ∈ SourceEntry.graphSourcesWith table cases,
      g.ExtendsOn registry (R.NonRedundantUnder Rs) := by
  rw [SourceEntry.graphSourcesWith_eq hc]
  exact SourceEntry.graphSourcesExtendOnUnder registry R Rs h

/-- **Graph sources certified over the traces the criteria keep are certified over those of them
where restrictions hold** (`GraphSource.ExtendsOn.weaken`): the table of premise goals behind a
table under restrictions. -/
theorem GraphSource.extendsOn_under {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {R : RedundancyCriteria registry} {S : List (GraphSource Sig)}
    (h : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant) (Rs : List (TraceFormula Sig)) :
    ∀ g ∈ S, g.ExtendsOn registry (R.NonRedundantUnder Rs) :=
  fun g hg => GraphSource.ExtendsOn.weaken (h g hg) fun _ hn => hn.1

end Refutation.Checker
end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## A goal under restrictions, with them on its trace -/

namespace Refutation.Seed
open Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Seed

/-- **A refutation of the seed, on traces where the restrictions hold, proves a closed lemma
under them** over the traces the criteria `R` keep: how `certify` enters a goal under
restrictions where the registry has a table refined under restrictions (`enterSeed`).  A trace
that realizes the seed of `φ.restricted Rs` violates it (`violates_of_seedOf`), so the
restrictions hold on it: the hypothesis costs nothing, and it is what the table's certificate asks
of a trace. -/
theorem holdsNonRedundant_restricted_of_seedOf {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {R : RedundancyCriteria registry} {Rs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (hc : ((φ.restricted Rs).toNNF true).closed = true)
    (h : ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → R.NonRedundant dt →
      registry.RestrictionsHold Rs dt →
      Refutation.Checker.CtxRealized registry dt (seedOf (φ.restricted Rs)) → False) :
    (φ.restricted Rs).HoldsNonRedundant registry R :=
  holdsNonRedundant_of_seedOf hc fun dt htr hfu hn hreal => by
    have hv := violates_of_seedOf hc htr hreal
    rw [TraceFormula.evalT_restricted] at hv
    exact h dt htr hfu hn (fun r hr => Classical.byContradiction fun hnr =>
      hv fun hall => absurd (hall r hr) hnr) hreal

end Refutation.Seed

end Tamalean.Metatheory
