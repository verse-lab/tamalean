module

public import Tamalean.Examples.Xor.Secrecy
public import Tamalean.Core.Proof.Invariants.FreshOrigin
meta import Tamalean.Examples.Xor.Secrecy
meta import Tamalean.Core.Proof.Invariants.FreshOrigin
import Tamalean.Theories
meta import Tamalean.Theories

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
  this registry.  Its carrier obligations are `registry_normFreshSubterm` and
  `registry_projectsSubterm` (`Carrier.lean`); its protocol obligation is `fo_case_out`.
  That case reads every fresh name of an honest output off the step's own `Fr` premise, off
  its state facts (provenance), or off its `In` (the induction hypothesis).  The xor sums in
  the outputs are split by `subterm_xor`, the subterm instance of the xor layer-atom law.
-/

public section

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.Normalization
open Tamalean.Theories.Xor (subterm_theory_head)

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
  cases g <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl

theorem offLayer_fresh (n : Nat) : OffLayer xorL (.fresh n : Term) := by
  intro g bs h; cases h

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

section FreshOrigin

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) (n : Nat)

theorem fresh_sub_fresh {n : Nat} {t : Term} (h : (GTerm.fresh n).IsSubterm t) (ht : t.IsFresh) :
    t = .fresh n :=
  (eq_of_isSubterm_atom h (.inr ht)).symm

include htr in
/-- **Network receipt**, the protocol obligation of fresh origin: every fresh name in an honest
output was consumed before, or sits in the step's own input. -/
theorem fo_case_out : FreshOriginOut registry protocolRules dt n := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hsub
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  have hoff := offLayer_fresh n
  -- a fresh name consumed at `r` itself
  have atR : GFact.Fr (.fresh n) ∈ (dt[r]'hr).premise → FreshOriginGoal dt n p :=
    fun hFr => .inl ⟨r, hrp, hr, hFr⟩
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h
  · -- setup: no output
    rw [GStep.conclusion, h] at hOut
    simp [setup, setupRule] at hOut
  · -- initiatereader: `Out(~r0)`, consumed here
    rw [GStep.conclusion, h] at hOut
    simp [initiatereader, initiatereaderRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [initiatereader, initiatereaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    have heq := fresh_sub_fresh hsub hfr
    refine atR ?_
    rw [GStep.mem_premise, h]
    exact ⟨.Fr (.metaVar ⟨1⟩), by simp [initiatereader, initiatereaderRule], by simp [hth, heq]⟩
  · -- tag1: `Out(<~r1, h(r0 ⊕ ~r1 ⊕ ~k)>)`
    rw [GStep.conclusion, h] at hOut
    simp [tag1, tag1Rule, hth, nrm_pair, nrm_h] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr1 := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [tag1, tag1Rule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr1
    have hfr0 := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [h]; simp [tag1, tag1Rule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr0
    -- `~r1`: consumed here
    have hR1 : (GTerm.fresh n).IsSubterm (nrm (ρ ⟨1⟩)) → FreshOriginGoal dt n p := by
      intro hs
      have heq := fresh_sub_fresh hs hfr1
      refine atR ?_
      rw [GStep.mem_premise, h]
      exact ⟨.Fr (.metaVar ⟨1⟩), by simp [tag1, tag1Rule], by simp [hth]; exact heq⟩
    -- `~k`: consumed by the `setup` step that made `!Tag(~k)`
    have hK : (GTerm.fresh n).IsSubterm (nrm (ρ ⟨0⟩)) → FreshOriginGoal dt n p := by
      intro hs
      have heq := fresh_sub_fresh hs hfr0
      have hTag : GFact.ProtoFact Fact.Tag [nrm (ρ ⟨0⟩)] ∈ s := by
        apply hprem
        rw [GStep.mem_premise, h]
        exact ⟨.ProtoFact Fact.Tag [.metaVar ⟨0⟩], by simp [tag1, tag1Rule], by simp [hth, hρ]⟩
      obtain ⟨j, hj, hS⟩ := tag_origin htr hpre hTag
      rw [heq] at hS
      exact .inl ⟨j, Nat.lt_trans hj hrp, hS.consumes⟩
    -- `r0`: the step's input, known before
    have hR0 : (GTerm.fresh n).IsSubterm (nrm (ρ ⟨2⟩)) → FreshOriginGoal dt n p := by
      intro hs
      have hIn : GFact.In (nrm (ρ ⟨2⟩)) ∈ s := by
        apply hprem
        rw [GStep.mem_premise, h]
        exact ⟨.In (.metaVar ⟨2⟩), by simp [tag1, tag1Rule], by simp [hth, hρ]⟩
      obtain ⟨j, hj, hKU⟩ := in_ku registry_split htr hpre hIn
      exact below j (Nat.lt_trans hj hrp) _ hs (.inl hKU)
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · cases heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hR1 hsub1
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · cases heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          subst hc'
          rcases subterm_xor hoff _ _ hsub2 with hs | hs
          · rcases subterm_xor hoff _ _ hs with hs' | hs'
            · exact hR0 hs'
            · exact hR1 hs'
          · exact hK hs
  · -- acceptreader: `Out(h(h(~r0 ⊕ r1 ⊕ ~k) ⊕ ~k ⊕ ~r0))`
    rw [GStep.conclusion, h] at hOut
    simp [acceptreader, acceptreaderRule, hth, nrm_h] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr1 := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [acceptreader, acceptreaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr1
    have hfr0 := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [h]; simp [acceptreader, acceptreaderRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr0
    have hRS : GFact.ProtoFact Fact.ReaderState1 [nrm (ρ ⟨0⟩), nrm (ρ ⟨1⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨.ProtoFact Fact.ReaderState1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        by simp [acceptreader, acceptreaderRule], by simp [hth, hρ]⟩
    obtain ⟨ji, hji, hRI⟩ := readerState1_origin htr hpre hRS
    -- `~r0`: consumed by `initiatereader`
    have hR0 : (GTerm.fresh n).IsSubterm (nrm (ρ ⟨1⟩)) → FreshOriginGoal dt n p := by
      intro hs
      have heq := fresh_sub_fresh hs hfr1
      obtain ⟨hjl, _, hFr, _⟩ := hRI
      rw [heq] at hFr
      exact .inl ⟨ji, Nat.lt_trans hji hrp, hjl, hFr⟩
    -- `~k`: consumed by `setup`
    have hK : (GTerm.fresh n).IsSubterm (nrm (ρ ⟨0⟩)) → FreshOriginGoal dt n p := by
      intro hs
      have heq := fresh_sub_fresh hs hfr0
      obtain ⟨_, _, _, j', hj', hS⟩ := hRI
      rw [heq] at hS
      exact .inl ⟨j', by omega, hS.consumes⟩
    -- the inner hash: part of the step's input, known before
    have hIn : GFact.In (nrm (.func Fun.pair [ρ ⟨2⟩, .func Fun.h [.func Fun.xor
        [.func Fun.xor [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩]]])) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), by simp [hth, hρ]⟩
    obtain ⟨j, hj, hKU⟩ := in_ku registry_split htr hpre hIn
    have hHash : (GTerm.fresh n).IsSubterm (nrm (.func Fun.h [.func Fun.xor
        [.func Fun.xor [ρ ⟨1⟩, ρ ⟨2⟩], ρ ⟨0⟩]])) → FreshOriginGoal dt n p := by
      intro hs
      refine below j (Nat.lt_trans hj hrp) _ (hs.trans ?_) (.inl hKU)
      rw [nrm_pair]
      exact .func (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (.refl _)
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · cases heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      rcases subterm_xor hoff _ _ hsub1 with hs | hs
      · rcases subterm_xor hoff _ _ hs with hs' | hs'
        · exact hHash hs'
        · exact hK hs'
      · exact hR0 hs
  · -- accepttag: no output
    rw [GStep.conclusion, h] at hOut
    simp [accepttag, accepttagRule] at hOut

include htr in
/-- **Fresh origin**, at this registry: a fresh name occurring in a term the attacker knows
after `q` steps was consumed (its `Fr` resource) by a step before `q`. -/
theorem fresh_origin : ∀ q T, (GTerm.fresh n).IsSubterm T → KnownAt registry dt q T →
    ConsumedBefore dt n q :=
  KnowledgeInvariant.fresh_origin registry_standard registry_split htr registry_normFreshSubterm
    registry_projectsSubterm n (fo_case_out htr n)

include htr hfu in
/-- **Nothing known by the time a name is consumed contains it.** -/
theorem not_subterm_before_consumed {t q : Nat} (hc : Consumes dt t (.fresh n)) (hq : q ≤ t)
    {T : Term} (hK : KnownAt registry dt q T) : ¬ (GTerm.fresh n).IsSubterm T :=
  KnowledgeInvariant.not_subterm_before_consumed registry_standard registry_split htr
    registry_normFreshSubterm registry_projectsSubterm n (fo_case_out htr n)
    registry_frFromFresh hfu hc hq hK

end FreshOrigin

end Tamalean.Examples.Xor.LAK06
