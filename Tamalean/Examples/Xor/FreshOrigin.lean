module

public import Tamalean.Examples.Xor.Secrecy
public import Tamalean.Metatheory.Proof.Invariants.FreshOrigin
meta import Tamalean.Examples.Xor.Secrecy
meta import Tamalean.Metatheory.Proof.Invariants.FreshOrigin
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# LAK06: state provenance and the fresh-origin law

* **Provenance** of the protocol facts.  `!Tag(k)` and `!Reader(k)` come from a `setup` step,
  which consumed `Fr(k)`.  `ReaderState1(k, r0)` comes from an `initiatereader` step, which
  consumed `Fr(r0)`.  `TagState1(k, r1, r0)` comes from a `tag1` step, which consumed
  `Fr(r1)` and received `r0`, so `r0` was attacker knowledge before it.

* **Fresh origin** (`fresh_origin`): if a fresh name `~n` occurs in a term the attacker knows
  after `q` steps, then `Fr(~n)` was consumed by a step before `q`.  With fresh-name
  uniqueness, a name consumed at step `t` occurs in nothing the attacker knew by `t`
  (`not_subterm_before_consumed`).  Both are the generic `KnowledgeInvariant.fresh_origin` at
  this registry, which reads of it that every rule but `fr` builds its conclusions from what its
  premises keep (`registry_argwiseBound`, decided by the kernel) and of its carrier that it never
  invents a fresh atom (`registry_normFreshSubterm`, `Carrier.lean`).  An output's xor sum is
  built from the step's `Fr` and the terms of its premises, so it needs no case of its own.
-/

public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.KnowledgeInvariant
  Tamalean.Engine.KnowledgeInvariant Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories.Xor (subterm_theory_head)
open Tamalean.Spec

namespace Tamalean.Examples.Xor.LAK06

/-- A term valuation given by a list of values. -/
def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-! ## Provenance -/

section Provenance

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- `!Tag(k)` is made only by `setup`. -/
theorem tag_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {k : Term} (h : GFact.ProtoFact Fact.Tag [k] ∈ state) : ∃ j < i, SetupAt dt j k := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Tag [.metaVar ⟨0⟩]).evalT registry.theory
      (valOf [k]) ∈ state := by
    simpa [valOf, hnorm] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Tag [.metaVar ⟨0⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Tag
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern)])).rules = [setup] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [setup, setupRule, htheory, valOf, hnorm] at hconcl
  refine ⟨p, hpi, hp, hrule, ?_⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨0⟩), by simp [setup, setupRule], by simp [htheory, hconcl]⟩

include htr in
/-- `!Reader(k)` is made only by `setup`. -/
theorem reader_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {k : Term} (h : GFact.ProtoFact Fact.Reader [k] ∈ state) : ∃ j < i, SetupAt dt j k := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Reader [.metaVar ⟨0⟩]).evalT registry.theory
      (valOf [k]) ∈ state := by
    simpa [valOf, hnorm] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Reader [.metaVar ⟨0⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Reader
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern)])).rules = [setup] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [setup, setupRule, htheory, valOf, hnorm] at hconcl
  refine ⟨p, hpi, hp, hrule, ?_⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨0⟩), by simp [setup, setupRule], by simp [htheory, hconcl]⟩

/-- An `initiatereader` step consuming `Fr(r0)` for a session of the key `k`. -/
@[expose] def ReaderInitAt (dt : GDetailedTrace protocolSig) (j : Nat) (k r0 : Term) : Prop :=
  ∃ hj : j < dt.length, (dt[j]'hj).lawfulRule = initiatereader ∧
    GFact.Fr r0 ∈ (dt[j]'hj).premise ∧ ∃ j' < j, SetupAt dt j' k

include htr in
/-- `ReaderState1(k, r0)` is made only by `initiatereader`. -/
theorem readerState1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {k r0 : Term} (h : GFact.ProtoFact Fact.ReaderState1 [k, r0] ∈ state) :
    ∃ j < i, ReaderInitAt dt j k r0 := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨hnk, hnr⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.ReaderState1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT
      registry.theory (valOf [k, r0]) ∈ state := by
    simpa [valOf, hnk, hnr] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.ReaderState1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
        (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.ReaderState1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules = [initiatereader] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [initiatereader, initiatereaderRule, htheory, valOf, hnk, hnr] at hconcl
  obtain ⟨hk, hr⟩ := hconcl
  have hReader : GFact.ProtoFact Fact.Reader [k] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Reader [.metaVar ⟨0⟩], by simp [initiatereader, initiatereaderRule],
      by simp [htheory, hk]⟩
  obtain ⟨j', hj', hS⟩ := reader_origin htr hpre0 hReader
  refine ⟨p, hpi, hp, hrule, ?_, j', hj', hS⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨1⟩), by simp [initiatereader, initiatereaderRule], by simp [htheory, hr]⟩

/-- A `tag1` step of the key `k` that consumed `Fr(r1)` and received `r0`. -/
@[expose] def TagInitAt (dt : GDetailedTrace protocolSig) (j : Nat) (k r1 r0 : Term) : Prop :=
  ∃ hj : j < dt.length, (dt[j]'hj).lawfulRule = tag1 ∧
    GFact.Fr r1 ∈ (dt[j]'hj).premise ∧ (∃ j' < j, SetupAt dt j' k) ∧
    ∃ j0 < j, KUAt registry dt j0 r0

include htr in
/-- `TagState1(k, r1, r0)` is made only by `tag1`. -/
theorem tagState1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {k r1 r0 : Term} (h : GFact.ProtoFact Fact.TagState1 [k, r1, r0] ∈ state) :
    ∃ j < i, TagInitAt dt j k r1 r0 := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨hnk, hnr1, hnr0⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.TagState1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]).evalT
      registry.theory (valOf [k, r1, r0]) ∈ state := by
    simpa [valOf, hnk, hnr1, hnr0] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.TagState1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩])).producer
        (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.TagState1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩])).rules =
      [tag1] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [tag1, tag1Rule, htheory, valOf, hnk, hnr1, hnr0] at hconcl
  obtain ⟨hk, hr1, hr0⟩ := hconcl
  have hTag : GFact.ProtoFact Fact.Tag [k] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Tag [.metaVar ⟨0⟩], by simp [tag1, tag1Rule], by simp [htheory, hk]⟩
  have hIn : GFact.In r0 ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.In (.metaVar ⟨2⟩), by simp [tag1, tag1Rule], by simp [htheory, hr0]⟩
  obtain ⟨j', hj', hS⟩ := tag_origin htr hpre0 hTag
  obtain ⟨j0, hj0, hKU⟩ := in_ku registry_split htr hpre0 hIn
  refine ⟨p, hpi, hp, hrule, ?_, ⟨j', hj', hS⟩, j0, hj0, hKU⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨1⟩), by simp [tag1, tag1Rule], by simp [htheory, hr1]⟩

end Provenance

/-! ## Subterms under construction -/

/-- A term whose head is not `xor`/`zero` is off the xor layer. -/
theorem offLayer_of_head {H : Term} (hH : ∀ g bs, H = .func g bs → g ≠ Fun.xor ∧ g ≠ Fun.zero) :
    OffLayer xorL H := by
  intro g bs h
  obtain ⟨h1, h2⟩ := hH g bs h
  revert h1 h2
  exact GTermSignature.forall_of_funSymbols
    (p := fun g => g ≠ Fun.xor → g ≠ Fun.zero → xorL g = false) (by decide +kernel) g

/-- The xor collapse for subterms, at the model's carrier. -/
theorem subterm_xor {H : Term} (hH : OffLayer xorL H) (a b : Term)
    (h : H.IsSubterm (nrm (.func Fun.xor [a, b]))) :
    H.IsSubterm (nrm a) ∨ H.IsSubterm (nrm b) := by
  obtain ⟨c, hc, hsub⟩ := subterm_theory_head (TSig := protocolSig.toGTermSignature) Fun.xor
    Fun.zero destructors xor_disjoint hH (f := Fun.xor) (by decide) [a, b] h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact .inl hsub
  · exact .inr hsub

/-- **Deconstruction and subterms**: a subterm of a projection is a subterm of the carrier. -/
theorem subterm_kd {H : Term} {ax : GLawfulRewriteRule protocolSig.toGTermSignature}
    (hax : ax ∈ axioms) (tv : protocolSig.TermValuation)
    (h : H.IsSubterm (nrm (ax.rule.rhs.eval tv))) :
    ∃ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true ∧ H.IsSubterm (nrm (c.eval tv)) := by
  obtain ⟨ps, hmem, hocc, hrhs⟩ := axiom_carrier ax hax
  exact ⟨_, hmem, hocc, h.trans (rhs_sub_carrier hrhs tv)⟩

/-! ## Fresh origin -/

/-- **Every rule but `fr` builds the terms of its conclusions from what its premises keep**, below
the symbols where the xor carrier is argument-wise (Tamarin's check of a rule's variables). -/
theorem registry_argwiseBound : registry.argwiseBoundB = true := by decide +kernel

section FreshOrigin

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) (n : Nat)

include htr in
/-- **Fresh origin**, at this registry: a fresh name occurring in a term the attacker knows
after `q` steps was consumed (its `Fr` resource) by a step before `q`. -/
theorem fresh_origin : ∀ q T, (GTerm.fresh n).IsSubterm T → KnownAt registry dt q T →
    ConsumedBefore dt n q :=
  KnowledgeInvariant.fresh_origin htr registry_argwiseBound registry_normFreshSubterm n

include htr hfu in
/-- **Nothing known by the time a name is consumed contains it.** -/
theorem not_subterm_before_consumed {t q : Nat} (hc : Consumes dt t (.fresh n)) (hq : q ≤ t)
    {T : Term} (hK : KnownAt registry dt q T) : ¬ (GTerm.fresh n).IsSubterm T :=
  KnowledgeInvariant.not_subterm_before_consumed htr registry_argwiseBound
    registry_normFreshSubterm n registry_frFromFresh hfu hc hq hK

end FreshOrigin

end Tamalean.Examples.Xor.LAK06
