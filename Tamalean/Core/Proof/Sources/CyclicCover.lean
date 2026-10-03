import Tamalean.Core.Proof.Sources.SourceSetsSound

/-!
# Well-founded cyclic fact covers

An immediate producer tree is not always finite.  In particular, attacker
destruction rules can explain `KD(t)` through `KD(pair(t,x))`, then through an
even larger carrier, and so on.  The symbolic source graph is cyclic even though
every concrete backward step moves to a strictly earlier trace position.

`CyclicFactCover` packages the semantic local obligation for such a graph.  A
ground fact satisfying `focus` is either produced by a terminal step, or the
producing step has a premise satisfying `focus` again.  The latter is a sound
back-edge: `fact_origin` places the producer strictly before the state in which
the original fact was available.  `CyclicFactCover.sound` therefore follows by
strong induction on that state index rather than recursion on a finite tree.

This is intentionally the proof-theoretic kernel.  A later decidable graph
checker can establish `coversStep` from finite source nodes and checked edges; user
source refinements may establish a sharper instance directly.  In either case,
the only trusted statement is this structure and its theorem.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- A proof-carrying cyclic cover for ground facts.

`focus` describes the class of facts represented by graph nodes. `terminal`
describes the source steps at which the backward analysis stops.  `coversStep` is the
one-step coverage obligation: any registered, side-condition-valid producer of
a focused conclusion either is terminal or consumed another focused fact.

The recursive premise need not be syntactically smaller.  Soundness uses its
strictly earlier availability time instead. -/
structure CyclicFactCover (registry : GRuleRegistry Sig) where
  focus : GFact Sig → Prop
  terminal : GStep Sig → Prop
  coversStep : ∀ (step : GStep Sig),
    step.lawfulRule ∈ registry.rules →
    step.sideConditionsHold →
    ∀ {f : GFact Sig}, f ∈ step.conclusion → focus f →
      terminal step ∨ ∃ g ∈ step.premise, focus g

namespace CyclicFactCover

/-- A cyclic cover is sound for every reachable focused fact.  The returned
terminal step is strictly earlier than the state index at which the fact was
available.

The proof is the semantic justification for graph back-edges: if the local
cover follows a producer premise, that premise was available before the
producer, whose index `p` is strictly below the current bound `i`. -/
theorem sound {registry : GRuleRegistry Sig} (cover : CyclicFactCover registry)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    ∀ (i : Nat) {s : GState Sig},
      GSteps registry initialState (dt.take i) s →
      ∀ {f : GFact Sig}, f ∈ s → cover.focus f →
        ∃ p, ∃ hp : p < dt.length, p < i ∧ cover.terminal (dt[p]'hp) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro s hpre f hf hfocus
    obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hf
    rcases cover.coversStep (dt[p]'hp) hrule hside hconcl hfocus with hterminal | hfollow
    · exact ⟨p, hp, hpi, hterminal⟩
    · obtain ⟨g, hgPremise, hgFocus⟩ := hfollow
      obtain ⟨final, hsteps⟩ := htr
      obtain ⟨sBefore, sAfter, hbefore, htransition⟩ := hsteps.decompose hp
      have hgBefore : g ∈ sBefore := htransition.premise_avail g hgPremise
      obtain ⟨q, hq, hqp, hterminal⟩ := ih p hpi hbefore hgBefore hgFocus
      exact ⟨q, hq, Nat.lt_trans hqp hpi, hterminal⟩

end CyclicFactCover

end Tamalean.Core
