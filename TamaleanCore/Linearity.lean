import TamaleanCore.Semantics

/-!
# Linear-fact accounting (the `NonInjectiveFactInstance` kernel)

Tamarin closes a constraint system when a *linear* fact instance would have to be
consumed by two different steps: linear facts are consumed at most as often as
they are produced.  This module proves the trace-semantics kernel that backs
that closing rule — a **conservation law** for the multiplicity of a linear fact:

```
count f final.linear + (times f is consumed) = count f initial.linear + (times f is produced)
```

From it, `consumed f ≤ count f initial.linear + produced f`, and over a trace
from `initialState` (empty linear state) simply `consumed f ≤ produced f`.  A
fresh fact `Fr(t)` produced at most once is therefore consumed at most once —
the contradiction that refutes "two rules fired with the same fresh term".  This
file proves the general accounting; the freshness bridge (production ⟹ a unique
`Fresh` action) builds on it separately.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- How many copies of the linear fact `f` this step consumes (as a linear
premise). -/
def GStep.linConsumes (ra : GStep Sig) (f : GFact Sig) : Nat :=
  Multiset.count f (filterLinear ra.premise)

/-- How many copies of the linear fact `f` this step produces (as a linear
conclusion). -/
def GStep.linProduces (ra : GStep Sig) (f : GFact Sig) : Nat :=
  Multiset.count f (filterLinear ra.conclusion)

/-- Total consumption of `f` along a trace. -/
def GDetailedTrace.consumed (dt : GDetailedTrace Sig) (f : GFact Sig) : Nat :=
  (dt.map (·.linConsumes f)).sum

/-- Total production of `f` along a trace. -/
def GDetailedTrace.produced (dt : GDetailedTrace Sig) (f : GFact Sig) : Nat :=
  (dt.map (·.linProduces f)).sum

@[simp] theorem GDetailedTrace.consumed_append (a b : GDetailedTrace Sig) (f : GFact Sig) :
    GDetailedTrace.consumed (a ++ b) f = GDetailedTrace.consumed a f + GDetailedTrace.consumed b f := by
  simp [GDetailedTrace.consumed]

@[simp] theorem GDetailedTrace.produced_append (a b : GDetailedTrace Sig) (f : GFact Sig) :
    GDetailedTrace.produced (a ++ b) f = GDetailedTrace.produced a f + GDetailedTrace.produced b f := by
  simp [GDetailedTrace.produced]

@[simp] theorem GDetailedTrace.consumed_singleton (ra : GStep Sig) (f : GFact Sig) :
    GDetailedTrace.consumed [ra] f = ra.linConsumes f := by
  simp [GDetailedTrace.consumed]

@[simp] theorem GDetailedTrace.produced_singleton (ra : GStep Sig) (f : GFact Sig) :
    GDetailedTrace.produced [ra] f = ra.linProduces f := by
  simp [GDetailedTrace.produced]

/-- One transition conserves the multiplicity of `f`: final count plus what the
step consumes equals initial count plus what it produces. -/
theorem GTransition.count_linear {registry : GRuleRegistry Sig} {s s' : GState Sig}
    {ra : GStep Sig} (h : GTransition registry s ra s') (f : GFact Sig) :
    Multiset.count f s'.linear + ra.linConsumes f
      = Multiset.count f s.linear + ra.linProduces f := by
  cases h with
  | mk ra frame hmem hside hpers =>
    simp only [GStep.linConsumes, GStep.linProduces, Multiset.count_add]
    omega

/-- **Conservation law.** Over any run, the final multiplicity of `f` plus its
total consumption equals its initial multiplicity plus its total production. -/
theorem GSteps.linear_conservation {registry : GRuleRegistry Sig} {s0 : GState Sig}
    (f : GFact Sig) : ∀ {dt : GDetailedTrace Sig} {sf : GState Sig},
      GSteps registry s0 dt sf →
      Multiset.count f sf.linear + dt.consumed f
        = Multiset.count f s0.linear + dt.produced f := by
  intro dt sf h
  induction h with
  | refl => simp [GDetailedTrace.consumed, GDetailedTrace.produced]
  | ext _ htrans ih =>
    have ht := htrans.count_linear f
    simp only [GDetailedTrace.consumed_append, GDetailedTrace.produced_append,
      GDetailedTrace.consumed_singleton, GDetailedTrace.produced_singleton]
    omega

/-- Consumption is bounded by initial multiplicity plus production. -/
theorem GSteps.consumed_le {registry : GRuleRegistry Sig} {s0 sf : GState Sig}
    {dt : GDetailedTrace Sig} (h : GSteps registry s0 dt sf) (f : GFact Sig) :
    dt.consumed f ≤ Multiset.count f s0.linear + dt.produced f := by
  have := GSteps.linear_conservation f h; omega

/-- Over a protocol trace (from the empty initial linear state), a linear fact is
consumed no more often than it is produced. -/
theorem GRuleRegistry.consumed_le_produced {registry : GRuleRegistry Sig}
    {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) (f : GFact Sig) :
    dt.consumed f ≤ dt.produced f := by
  obtain ⟨sf, hsteps⟩ := h
  have := GSteps.consumed_le hsteps f
  simpa using this

end TamaleanCore
