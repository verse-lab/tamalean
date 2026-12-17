module

public import Tamalean.Metatheory.NonRedundant.DeconstructionFirst

/-!
# What the attacker knows in a state

A term is **known** in a state when the state has `KU` of it or `KD` of it (the papers'
`known↕`).  An elimination that replaces deconstruction knowledge by construction knowledge, or
the other way round, relates the two runs by what is known in their states, not by their facts.

* `Known s u`: the state `s` has `KU u` or `KD u`.
* `knownIn pre u`: a step of `pre` concludes `KU u` or `KD u`; on a run from the initial state
  it decides `Known` in the state the run reaches (`known_iff`).  A known term is a normal form
  (`Known.normal`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The term is **known** in the state: the state has `KU` of it or `KD` of it. -/
def Known (s : GState Sig) (u : Sig.GTerm) : Prop :=
  GFact.KU u ∈ s.persistent ∨ GFact.KD u ∈ s.persistent

instance (s : GState Sig) (u : Sig.GTerm) : Decidable (Known s u) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem Known.mono {s s' : GState Sig} (h : s.persistent ⊆ s'.persistent) {u : Sig.GTerm}
    (hu : Known s u) : Known s' u :=
  hu.imp (fun hu => h hu) (fun hu => h hu)

/-- A step of `pre` concludes `KU u` or `KD u`. -/
def knownIn (pre : GDetailedTrace Sig) (u : Sig.GTerm) : Bool :=
  kuConcludedIn pre u || kdConcludedIn pre u

/-- On a run from the initial state, a term is known in the state reached exactly when a step
of the run concludes `KU` or `KD` of it. -/
theorem known_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) {u : Sig.GTerm} :
    Known s u ↔ knownIn pre u = true := by
  rw [Known, knownIn, Bool.or_eq_true, ku_mem_iff hpre, kd_mem_iff hpre]

/-- A term known in a state of a run is a normal form. -/
theorem Known.normal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {pre : GDetailedTrace Sig} {s : GState Sig}
    (hpre : GSteps registry initialState pre s) {u : Sig.GTerm} (hu : Known s u) :
    registry.theory.normTerm u = u := by
  have hn := (hpre.state_normalized (initialState_normalized registry.theory)).2
  rcases hu with hu | hu
  · simpa [GTheory.FactNormalized, GTheory.normFact_eq, GFact.mapTerms] using hn _ hu
  · simpa [GTheory.FactNormalized, GTheory.normFact_eq, GFact.mapTerms] using hn _ hu

end Tamalean.Metatheory
