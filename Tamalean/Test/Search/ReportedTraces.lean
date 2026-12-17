module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The trace `certify` reports: its redundancy elimination

When the search of `certify` fails, it builds a trace from an open leaf, a construction that keeps
the built-in redundancy criteria by design, and the kernel checks it.  The statement's criteria
may be others, and their redundancy elimination may change that trace.  `certify` then reports
the trace the elimination gives, where the kernel's check accepts it too
(`Search.eliminateWitness`); and where it does not, the trace as built, with what the elimination
did.  This file pins that down on a model of two rules and criteria of its own:

* **the criterion "public names first"** (`pubFirst`): the attacker's `pub` steps, which have no
  premises, come before every other step.  Its elimination moves them to the front, which keeps
  a run a run (`pubFirst_traces`) and the labels that are not `KU` actions, in order
  (`pubFirst_labels`);
* **a bridgeable lemma over these criteria**: the trace built from the leaf learns the public name
  after the run starts, and `certify` reports its redundancy elimination, which learns it first;
  the kernel checks the eliminated trace, and the negation of the lemma is proved by it;
* **a lemma that mentions `KU`, over every trace**, with the criteria the model's: the trace built
  violates it because the attacker learns the name late, its redundancy elimination does not,
  and `certify` proves the negation by the trace as built, with a note that says so.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.ReportedTraces

open Tamalean.Metatheory Tamalean.Engine

/-! ## The criterion "public names first" -/

section Criterion

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- The step is the attacker's `pub`: it knows a public name. -/
def isPub (st : GStep Sig) : Bool := st.lawfulRule == AttackerRules.pub Sig

/-- A `pub` step has no premises. -/
theorem pub_premise {st : GStep Sig} (h : isPub st = true) : st.premise = 0 := by
  simp only [isPub, beq_iff_eq] at h
  simp [GStep.premise, h, AttackerRules.pub]

/-- A `pub` step logs only `KU`. -/
theorem pub_label {st : GStep Sig} (h : isPub st = true) : ∀ a ∈ st.label, a.isKU = true := by
  simp only [isPub, beq_iff_eq] at h
  intro a ha
  simp only [GStep.label, h, AttackerRules.pub, List.map_cons, List.map_nil,
    Multiset.coe_singleton, Multiset.mem_singleton] at ha
  subst ha
  simp only [GActionPattern.evalT_isKU]
  rfl

/-- A `pub` step concludes only `KU`, a persistent fact. -/
theorem pub_conclusion {st : GStep Sig} (h : isPub st = true) :
    ∀ f ∈ st.conclusion, f.isPersistent = true := by
  simp only [isPub, beq_iff_eq] at h
  intro f hf
  simp only [GStep.conclusion, h, AttackerRules.pub, List.map_cons, List.map_nil,
    Multiset.coe_singleton, Multiset.mem_singleton] at hf
  subst hf
  simp [GFactPattern.evalT, st.theory.normFact_eq, GFact.eval, GFact.mapTerms]

/-- Every step of a run fires somewhere. -/
theorem fires_of_mem {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s₀ dt s) : ∀ st ∈ dt, ∃ a b, GTransition registry a st b := by
  induction h with
  | refl => intro st hst; simp at hst
  | ext _ hlast ih =>
      intro st hst
      simp only [List.mem_append, List.mem_singleton] at hst
      rcases hst with hp | rfl
      · exact ih st hp
      · exact ⟨_, _, hlast⟩

/-- A `pub` step that fires somewhere fires everywhere: it has no premises. -/
theorem pub_fires {st : GStep Sig} (hp : isPub st = true) {a b : GState Sig}
    (h : GTransition registry a st b) (t : GState Sig) :
    ∃ t', GTransition registry t st t' ∧ t.Le t' := by
  cases h with
  | mk _ _ hmem htheory hside _ =>
      exact GTransition.of_available hmem htheory hside (by simp [pub_premise hp, filterLinear])
        (by simp [pub_premise hp, filterPersistent])

/-- Steps of `pub` that fire somewhere run from every state. -/
theorem pubs_run : ∀ (l : GDetailedTrace Sig),
    (∀ st ∈ l, isPub st = true ∧ ∃ a b, GTransition registry a st b) →
    ∀ t, ∃ t', GSteps registry t l t'
  | [], _, t => ⟨t, .refl t⟩
  | st :: l, h, t => by
      obtain ⟨hp, a, b, hab⟩ := h st (by simp)
      obtain ⟨t₁, h₁, _⟩ := pub_fires hp hab t
      obtain ⟨t', h'⟩ := pubs_run l (fun s hs => h s (by simp [hs])) t₁
      exact ⟨t', by simpa using (GSteps.single h₁).append h'⟩

/-- The trace with its `pub` steps first. -/
def pubsFirst (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.filter isPub ++ dt.filter (!isPub ·)

/-- **Moving the `pub` steps to the front keeps a run a run**: they run from the initial state,
the trace runs from where they end, which offers more, and without them, since what they conclude
is there already. -/
theorem pubFirst_traces {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) :
    registry.DetailedTraces (pubsFirst dt) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s₁, h₁⟩ := pubs_run (dt.filter isPub)
    (fun st hst => by
      rw [List.mem_filter] at hst
      exact ⟨hst.2, fires_of_mem hs st hst.1⟩) initialState
  obtain ⟨t, ht, _⟩ := hs.mono (t := s₁) ⟨Multiset.zero_le _, fun _ hf => by
    simp [initialState] at hf⟩
  obtain ⟨u, hu, _⟩ := ht.filter (keep := fun st => !isPub st)
    fun pre st s _ hpfx hpre _ hk f hf => by
      have hp : isPub st = true := by simpa using hk
      have hst : st ∈ dt := hpfx.subset (by simp)
      exact ⟨pub_conclusion hp f hf, hpre.persistent_subset
        (h₁.concluded_mem (List.mem_filter.mpr ⟨hst, hp⟩) hf (pub_conclusion hp f hf))⟩
  exact ⟨u, h₁.append hu⟩

/-- **Moving the `pub` steps keeps the labels that are not `KU` actions**, in order: a `pub` step
logs only `KU`. -/
theorem pubFirst_labels (dt : GDetailedTrace Sig) :
    (pubsFirst dt).kuFreeLabels = dt.kuFreeLabels := by
  have drop : ∀ l : GDetailedTrace Sig,
      GDetailedTrace.kuFreeLabels (l.filter (!isPub ·)) = l.kuFreeLabels := fun l =>
    GDetailedTrace.kuFreeLabels_filter fun st _ hk => pub_label (by simpa using hk)
  have pubs : GDetailedTrace.kuFreeLabels (dt.filter isPub) = [] := by
    rw [← drop, List.filter_filter]
    simp
  rw [pubsFirst, GDetailedTrace.kuFreeLabels_append, pubs, drop, List.nil_append]

/-- **The criterion "public names first"**: the attacker's `pub` steps come before every other
step.  Its elimination moves them to the front. -/
def pubFirst (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    RedundancyStep registry (RedundancyCriteria.none : RedundancyCriteria registry).NonRedundant
    where
  criterion dt := pubsFirst dt = dt
  eliminate := pubsFirst
  valid dt hv _ := hv.of_kuFreeLabels (pubFirst_traces hv.1) (pubFirst_labels dt)
  establishes dt _ _ := by simp [pubsFirst, List.filter_append, List.filter_filter]
  preserves _ _ _ := trivial
  labels dt _ _ := pubFirst_labels dt

/-- The criteria with it alone. -/
def pubFirstCriteria (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : RedundancyCriteria registry :=
  RedundancyCriteria.none.extend (pubFirst registry)

end Criterion

end Tamalean.Test.Search.ReportedTraces

/-! ## A model that learns a public name

A run starts with a fresh name, and a name the attacker sends is accepted.  The trace `certify`
builds for a run that starts before a name is accepted has the attacker learn the name after the
run starts: `pubFirst` keeps it only with the name learned first. -/

namespace Tamalean.Test.Search.ReportedTraces

open Tamalean.Engine.Frontend

tamarin_theory PubLate
rule Start:
  [ Fr(~n) ]
  --[ Started(~n) ]->
  [ ]
rule Accept:
  [ In($x) ]
  --[ Accepted($x) ]->
  [ ]
end

end Tamalean.Test.Search.ReportedTraces

namespace Tamalean.Test.Search.ReportedTraces.PubLate

open Tamalean.Metatheory Tamalean.Engine Tamalean.Test.Search.ReportedTraces

abbrev S := protocolSig

/-! ## A bridgeable lemma: the eliminated trace is reported -/

/-- No name is accepted after a run starts: false.  Bridgeable. -/
abbrev acceptedFirst : TraceFormula S :=
  tamarinFormula All n x #i #j. Started(n) @ #i & Accepted(x) @ #j ==> #j < #i

example : acceptedFirst.bridgeableB = true := by decide

/--
error: certify: the lemma is false over non-redundant traces: the search found an attack, and the
kernel checked that it is a trace of the model that violates the lemma's formula.  The kernel's
check of a trace does not decide these criteria (these criteria are not the built-in ones), and
need not: the formula is bridgeable, so the trace's redundancy elimination is a trace they keep
that violates it too (`Witness.not_holdsNonRedundant_of_check_of_bridgeable`)
The redundancy elimination of the statement's criteria changes the trace built from a leaf of the
search (5 steps) into the one below.
attack trace (5 steps; ~n is a fresh name, $c a public name):
  0. pub: [] --[KU($A')]-> [KU($A')]
  1. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  2. Start: [Fr(~0)] --[Started(~0)]-> []
  3. isend: [KU($A')] --[K($A')]-> [In($A')]
  4. Accept: [In($A')] --[Accepted($A')]-> []
-/
#guard_msgs in
example : acceptedFirst.HoldsNonRedundant registry (pubFirstCriteria registry) := by
  certify

-- The negation is proved by the eliminated trace, through the bridge: the kernel checks it, and
-- the statistics show it.
/--
  0. pub: [] --[KU($A')]-> [KU($A')]
  1. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  2. Start: [Fr(~0)] --[Started(~0)]-> []
  3. isend: [KU($A')] --[K($A')]-> [In($A')]
  4. Accept: [In($A')] --[Accepted($A')]-> []
-/
#guard_msgs (substring := true) in
set_option tamalean.certifyStats true in
theorem accepted_late : ¬ acceptedFirst.HoldsNonRedundant registry (pubFirstCriteria registry) := by
  certify

/-! ## A lemma that mentions `KU`: the trace as built is reported, with a note -/

section Declared

/-- The model declares the criterion as its own, here locally: a statement over every trace is
searched for over the traces it keeps. -/
local instance (priority := high) declared : HasRedundancyCriteria registry :=
  ⟨pubFirstCriteria registry⟩

/-- The attacker knows an accepted name before any run starts: false.  It mentions `KU`. -/
abbrev knownFirst : TraceFormula S :=
  tamarinFormula All n x #i #j #k. Started(n) @ #i & Accepted(x) @ #k & KU(x) @ #j ==> #j < #i

example : knownFirst.bridgeableB = false := by decide

/--
info: certify: the trace is redundant under the model's criteria, and eliminating its redundancy
removes the violation; the goal is proved by the trace as built (6 steps; ~n is a fresh name, $c a
public name):
  0. pub: [] --[KU($A')]-> [KU($A')]
  1. isend: [KU($A')] --[K($A')]-> [In($A')]
  2. Accept: [In($A')] --[Accepted($A')]-> []
  3. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  4. Start: [Fr(~0)] --[Started(~0)]-> []
  5. pub: [] --[KU($A')]-> [KU($A')]
-/
#guard_msgs in
theorem known_late : ¬ ModuloTheory.Holds registry knownFirst := by
  certify

end Declared

/--
info: 'Tamalean.Test.Search.ReportedTraces.PubLate.accepted_late' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms accepted_late

/--
info: 'Tamalean.Test.Search.ReportedTraces.PubLate.known_late' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms known_late

end Tamalean.Test.Search.ReportedTraces.PubLate
