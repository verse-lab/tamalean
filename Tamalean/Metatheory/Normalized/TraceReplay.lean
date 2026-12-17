module

public import Tamalean.Metatheory.Normalized.Semantics

/-!
# Checking a concrete trace by evaluation

An exists-trace lemma (Tamarin's `exists-trace`) needs a witness: a detailed trace of the
registry.  Writing one by hand means stating every intermediate state and proving every
transition.  `replay` computes the states instead: it fires a list of rule instances (a rule and
a valuation each) in order, and fails as soon as one cannot fire.  `replay_traces` turns a
successful replay into the trace's validity, so a witness is checked by one `decide`:

    (registry.replay steps).isSome = true

The witness itself is still chosen by hand: there is no trace search here, only its checking.
A step fires when its rule is registered, its side conditions hold, its persistent premises are
in the state and its linear premises are a sub-multiset of the state's linear facts, exactly the
conditions of `GTransition`.

A replay does not establish fresh-name uniqueness (`GDetailedTrace.FreshUnique`), which
`GRuleRegistry.existsTrace` also asks of its witness.  That is a separate check, also by
`decide`: `GDetailedTrace.freshUnique_of_occ`, as `Tamalean.Test.Redundancy.Merges` uses it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Runs compose at the front**: a transition followed by a run is a run. -/
theorem GSteps.cons {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s₀ s₁ s : GState Sig} {ra : GStep Sig}
    {dt : GDetailedTrace Sig} (h : GTransition registry s₀ ra s₁)
    (hs : GSteps registry s₁ dt s) : GSteps registry s₀ (ra :: dt) s := by
  induction hs with
  | refl => simpa using GSteps.ext (.refl s₀) h
  | ext _ hlast ih => rw [← List.cons_append]; exact .ext ih hlast

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace GRuleRegistry

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- The step firing rule `r` under the valuation `ρ`, in the registry's theory. -/
def stepOf (r : GLawfulProtocolRule Sig) (ρ : Sig.TermValuation) : GStep Sig where
  lawfulRule := r
  valuation := ρ
  theory := registry.theory

/-- Fire `st` from `s`, if it can fire there: the state after it. -/
def fire (s : GState Sig) (st : GStep Sig) : Option (GState Sig) :=
  if st.lawfulRule ∈ registry.rules ∧ st.sideConditionsHold ∧
      filterPersistent st.premise ⊆ s.persistent ∧ filterLinear st.premise ≤ s.linear then
    some ⟨s.linear - filterLinear st.premise + filterLinear st.conclusion,
      s.persistent ∪ filterPersistent st.conclusion⟩
  else none

/-- Fire the steps in order from `s`. -/
def replayFrom : GState Sig → List (GStep Sig) → Option (GState Sig)
  | s, [] => some s
  | s, st :: sts =>
      match registry.fire s st with
      | some s' => replayFrom s' sts
      | none => none

/-- The detailed trace of a list of rule instances. -/
def traceOf (steps : List (GLawfulProtocolRule Sig × Sig.TermValuation)) :
    GDetailedTrace Sig :=
  steps.map fun (r, ρ) => registry.stepOf r ρ

/-- Replay a list of rule instances from the initial state. -/
def replay (steps : List (GLawfulProtocolRule Sig × Sig.TermValuation)) :
    Option (GState Sig) :=
  registry.replayFrom initialState (registry.traceOf steps)

variable {registry}

/-- A step that fires is a transition. -/
theorem fire_sound {s s' : GState Sig} {st : GStep Sig} (hth : st.theory = registry.theory)
    (h : registry.fire s st = some s') : GTransition registry s st s' := by
  unfold fire at h
  split_ifs at h with hc
  obtain ⟨hmem, hside, hpers, hle⟩ := hc
  simp only [Option.some.injEq] at h
  subst h
  refine GTransition.mk' st ⟨s.linear - filterLinear st.premise, s.persistent⟩ hmem hth hside
    hpers ?_ rfl
  cases s
  simp [Multiset.sub_add_cancel hle]

/-- A replay that succeeds is a run. -/
theorem replayFrom_sound : ∀ (sts : List (GStep Sig)) {s s' : GState Sig},
    (∀ st ∈ sts, st.theory = registry.theory) → registry.replayFrom s sts = some s' →
      GSteps registry s sts s'
  | [], s, s', _, h => by
      simp only [replayFrom, Option.some.injEq] at h
      subst h
      exact .refl s
  | st :: sts, s, s', hth, h => by
      simp only [replayFrom] at h
      split at h
      · rename_i s₁ hf
        exact GSteps.cons (fire_sound (hth st (by simp)) hf)
          (replayFrom_sound sts (fun st' h' => hth st' (by simp [h'])) h)
      · cases h

/-- **A successful replay is a trace of the registry.** -/
theorem replay_traces {steps : List (GLawfulProtocolRule Sig × Sig.TermValuation)}
    (h : (registry.replay steps).isSome = true) :
    registry.DetailedTraces (registry.traceOf steps) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  refine ⟨s, replayFrom_sound _ ?_ hs⟩
  intro st hst
  simp only [traceOf, List.mem_map] at hst
  obtain ⟨⟨r, ρ⟩, _, rfl⟩ := hst
  rfl

end GRuleRegistry

end Tamalean.Engine
