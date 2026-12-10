module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model

/-!
# One Diffie–Hellman lemma over every trace, by hand

`Lemmas.lean` proves the model's lemmas by `certify` over the built-in criteria.  This file proves
one of them, `ni_agreement_init`, over **every** trace of the registry's attacker
(`RedundancyCriteria.none`), by the step tactics.  It is a calibration of what such a proof costs
for a theory without criteria.

Over every trace the attacker's Diffie–Hellman deconstruction rules (`d_exp_0`, `d_mult_0`, …)
reach any term (`pk(~k)·(inv(pk(~k))·s)` gives `s`), so a chain from a received `pk(~k)` to a
signature cannot be closed by its ends: the lemma holds because the attacker must have known the
signature, or its key, before.  That first-time argument is proved here once, by strong
induction over the attacker's knowledge (`sig_invariant`), and stated as a trace formula over
`KU` (`sigSource`), which the step tactics seed (`reuse`).  The secrecy of a long-term key until
its owner's corruption has no trace formula (`Register_key` logs no action); it is a plain lemma
by the generic exposure analysis (`key_secret`), used at the one leaf that needs it.

The main proof (`ni_agreement_init`) seeds the source, then takes thirteen steps and one leaf
argument.
-/

@[expose] public section

namespace Tamalean.Examples.DH.AllTraces

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.Normalization
open Tamalean.Examples.DH.Dh

/-! ## The carrier -/

abbrev Term := protocolSig.GTerm

/-- The registry's normalizer. -/
abbrev nrm : Term → Term := registry.theory.normTerm

/-- Tamarin's Diffie–Hellman theory, before the model's equations are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature := Tamalean.Theories.DHGroup.rtheory theorySymbols

/-- The theory composes with the model's equations. -/
theorem dhR_composable : dhR.Composable := Tamalean.Theories.DHGroup.rtheory_composable _

/-- The model's equations are over symbols outside the theory. -/
theorem eq_disjoint : equationRules.DisjointFrom dhR := ⟨by decide, by decide, by decide⟩

/-- The registry's normalizer is the one of the theory with the equations layered on. -/
theorem nrm_eq_norm : nrm = norm (destrTop dhR equationRules) := rfl

/-- The normalizer is argument-wise at a symbol outside the theory. -/
theorem nrm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    nrm (.func f args) = .func f (args.map nrm) :=
  rtheory.gated.argwise f hf args

/-- **Where a signature in a normal form comes from**: a `sign`-headed subterm of the normal form
of `f(args)` is that normal form itself, at `f = sign`, or lies in the normal form of an
argument.  Normalization builds no signature: the theory's rules are over its own symbols
(`Composable.alien_subterm`), and the model's equations return a subterm of an argument or the
ground `true`. -/
theorem sign_sub {m k : Term} {f : Fun} {args : List Term}
    (h : (GTerm.func Fun.sign [m, k]).IsSubterm (nrm (.func f args))) :
    (f = Fun.sign ∧ GTerm.func Fun.sign [m, k] = nrm (.func f args)) ∨
      ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
  have hval : nrm (.func f args) =
      destrTop dhR equationRules f (args.map (norm (destrTop dhR equationRules))) := by
    rw [nrm_eq_norm, norm_func]
  rw [hval] at h ⊢
  set cs := args.map (norm (destrTop dhR equationRules)) with hcs
  have hmap : ∀ c ∈ cs, (GTerm.func Fun.sign [m, k]).IsSubterm c →
      ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
    intro c hc hsub
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, ha, hsub⟩
  have hcsR : ∀ c ∈ cs, Canon dhR.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r dhR equationRules eq_disjoint
      (canon_norm (destrTop_topCanon dhR equationRules dhR_composable eq_disjoint) a)
  -- an application kept as it is
  have kept : destrTop dhR equationRules f cs = .func f cs →
      (f = Fun.sign ∧ GTerm.func Fun.sign [m, k] = destrTop dhR equationRules f cs) ∨
        ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
    intro hk
    rw [hk] at h
    rcases isSubterm_func_cases h with he | ⟨c, hc, hsub⟩
    · refine .inl ⟨?_, by rw [hk, he]⟩
      injection he with hf
      exact hf.symm
    · exact .inr (hmap c hc hsub)
  cases hr : equationRules.ruleFor f with
  | none =>
      rw [destrTop_of_none _ _ hr] at h ⊢
      cases hop : dhR.isOpaque f with
      | false =>
          obtain ⟨c, hc, hsub⟩ := dhR_composable.alien_subterm f hop cs _ h
            (fun g bs he => by cases he; decide)
          exact .inr (hmap c hc hsub)
      | true =>
          have hk := top_opaque_id dhR hop hcsR
          rw [← destrTop_of_none dhR equationRules hr] at h hk ⊢
          exact kept hk
  | some r =>
      have hrm := (equationRules.ruleFor_some hr).1
      have hhead := (equationRules.ruleFor_some hr).2
      cases hm : dmatchList r.args cs [] with
      | none =>
          have hop : dhR.isOpaque f = true := hhead ▸ eq_disjoint.head_opaque r hrm
          have hk : destrTop dhR equationRules f cs = .func f cs := by
            rw [destrTop_of_nomatch _ _ hr hm]
            exact top_opaque_id dhR hop hcsR
          exact kept hk
      | some σ =>
          rw [destrTop_of_match _ _ hr hm] at h
          rcases match_result_cases equationRules hrm hm with ⟨c, hc, hsub⟩ | hg
          · exact .inr (hmap c hc (h.trans hsub))
          · exfalso
            rcases ground_result_cases dhR equationRules eq_disjoint hrm hg (DBind.toVal σ) with
              ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
            · rw [hs] at h; cases h
            · rw [hv] at h
              cases h with
              | func ha _ => cases ha

/-! ## Where the protocol's state facts come from -/

/-- A term valuation given by a list of values. -/
def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Facts in a reachable state are normalized. -/
theorem normFact_of_mem {dt : GDetailedTrace protocolSig} {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {f : GFact protocolSig} (hf : f ∈ state) : registry.theory.normFact f = f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  rcases hf with hlinear | hpersistent
  · exact hstateNorm.1 _ hlinear
  · exact hstateNorm.2 _ hpersistent

section Provenance

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- `!Sk(a, s)` is made only by `Register_key`, which drew `s` fresh for the public name `a`. -/
theorem sk_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule = Register_key ∧
      GFact.Fr s ∈ filterLinear (dt[p]'hp).premise ∧
      nrm ((dt[p]'hp).valuation ⟨1⟩) = a ∧ nrm ((dt[p]'hp).valuation ⟨0⟩) = s ∧
      a.IsConst ∧ s.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨ha, hs⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT
      registry.theory (valOf [a, s]) ∈ state := by
    simpa [valOf, ha, hs] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules = [Register_key] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Register_key, Register_keyRule, htheory, valOf, ha, hs] at hconcl
  obtain ⟨rfl, rfl⟩ := hconcl
  simp only [GStep.sideConditionsHold, hrule, Register_key, Register_keyRule, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, GTermCondition.evalT,
    GTermPattern.eval_metaVar, htheory] at hside
  refine ⟨p, hp, hpi, hrule, fr_mem_filterLinear ?_, rfl, rfl, hside.2, hside.1⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨0⟩), by simp [Register_key, Register_keyRule], by simp [htheory]⟩

include htr in
/-- `!Pubk(a, t)` is made only by `Register_key`, for a public name `a`. -/
theorem pubk_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a t : Term} (h : GFact.ProtoFact Fact.Pubk [a, t] ∈ state) : a.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨ha, ht⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT
      registry.theory (valOf [a, t]) ∈ state := by
    simpa [valOf, ha, ht] using h
  obtain ⟨p, hp, -, hrule, hconcl, hside, -⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules = [Register_key] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Register_key, Register_keyRule, htheory, valOf, ha, ht] at hconcl
  simp only [GStep.sideConditionsHold, hrule, Register_key, Register_keyRule, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, GTermCondition.evalT,
    GTermPattern.eval_metaVar, htheory] at hside
  rw [hconcl.1]
  exact hside.2

include htr in
/-- `Setup_Alice(rid, A, B, skA, skB)` is made only by `Alice_init`, from `!Sk(A, skA)`: `skA` is a
fresh name. -/
theorem setupAlice_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [x0, x1, x2, x3, x4] ∈ state) : x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).rules = [Alice_init] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Alice_init, Alice_initRule, htheory, valOf, h0, h1, h2, h3, h4] at hconcl
  have hSk : GFact.ProtoFact Fact.Sk [x1, x3] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], by simp [Alice_init, Alice_initRule],
      by simp [htheory, hconcl]⟩
  exact (sk_origin htr hpre0 hSk).choose_spec.choose_spec.2.2.2.2.2.2

include htr in
/-- `Setup_Bob(rid, B, A, skB, skA)` is made only by `Bob_init`, from `!Sk(B, skB)` and
`!Pubk(A, pk(skA))`: `B` and `A` are public names, `skB` a fresh name. -/
theorem setupBob_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [x0, x1, x2, x3, x4] ∈ state) :
    x1.IsConst ∧ x2.IsConst ∧ x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).rules = [Bob_init] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Bob_init, Bob_initRule, htheory, valOf, h0, h1, h2, h3, h4] at hconcl
  have hSk : GFact.ProtoFact Fact.Sk [x1, x3] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], by simp [Bob_init, Bob_initRule],
      by simp [htheory, hconcl]⟩
  have hPk :
      GFact.ProtoFact Fact.Pubk [x2, nrm (.func Fun.pk [(dt[p]'hp).valuation ⟨4⟩])] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]],
      by simp [Bob_init, Bob_initRule], by simp [htheory, hconcl]⟩
  obtain ⟨-, -, -, -, -, -, -, hc, hf⟩ := sk_origin htr hpre0 hSk
  exact ⟨hc, pubk_origin htr hpre0 hPk, hf⟩

include htr in
/-- `St_Alice_1(rid, A, B, skA, skB, x)` is made only by `Alice_send`, from `Setup_Alice`: `skA` is
a fresh name. -/
theorem stAlice1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 x5 : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [x0, x1, x2, x3, x4, x5] ∈ state) : x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4, x5]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4, h5] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).producer (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Alice_send, Alice_sendRule, htheory, valOf, h0, h1, h2, h3, h4, h5] at hconcl
  have hS : GFact.ProtoFact Fact.Setup_Alice [x0, x1, x2, x3, x4] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩],
      by simp [Alice_send, Alice_sendRule], by simp [htheory, hconcl]⟩
  exact setupAlice_origin htr hpre0 hS

end Provenance

/-! ## The signature source: the first time the attacker knows a signature -/

/-- The protocol rules, in file order. -/
abbrev protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend, Bob_init,
    Bob_recvAndSend, Bob_recv]

/-- The registry is the standard attacker plus the protocol rules. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

@[simp] theorem nrm_sign (a b : Term) :
    nrm (.func Fun.sign [a, b]) = .func Fun.sign [nrm a, nrm b] := by
  simpa using nrm_argwise (f := Fun.sign) (by decide) [a, b]

@[simp] theorem nrm_pk (a : Term) : nrm (.func Fun.pk [a]) = .func Fun.pk [nrm a] := by
  simpa using nrm_argwise (f := Fun.pk) (by decide) [a]

@[simp] theorem nrm_format (a b c d e : Term) :
    nrm (.func Fun.format [a, b, c, d, e]) =
      .func Fun.format [nrm a, nrm b, nrm c, nrm d, nrm e] := by
  simpa using nrm_argwise (f := Fun.format) (by decide) [a, b, c, d, e]

@[simp] theorem nrm_nrm (t : Term) : nrm (nrm t) = nrm t :=
  registry.theory.normTerm_idempotent t

@[simp] theorem nrm_const (c : String) : nrm (.const c) = .const c := rfl
@[simp] theorem nrm_fresh (n : Nat) : nrm (.fresh n) = .fresh n := rfl

/-- Every destructor equation of the model projects a direct argument of a `sign`, `format` or
`pair` application, at which the normalizer is argument-wise. -/
theorem axiom_carrier : ∀ ax ∈ axioms, ∃ f ps, GTermPattern.func f ps ∈ ax.rule.args ∧
    ax.rule.rhs.occursIn (.func f ps) = true ∧ ax.rule.rhs ∈ ps ∧ rtheory.isOpaque f = true := by
  intro ax hax
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, List.mem_singleton.mpr rfl, by decide, by decide, by decide⟩

/-- A projected argument is a subterm of the normalized carrier. -/
theorem rhs_sub_carrier {f : Fun} {ps : List protocolSig.GTermPattern}
    {rhs : protocolSig.GTermPattern} (hf : rtheory.isOpaque f = true) (hrhs : rhs ∈ ps)
    (tv : protocolSig.TermValuation) :
    (nrm (rhs.eval tv)).IsSubterm (nrm ((GTermPattern.func f ps).eval tv)) := by
  rw [GTermPattern.eval_func, nrm_argwise hf]
  exact GTerm.IsSubterm.of_mem (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩, rfl⟩)

/-- The conclusion of the signature source: the attacker logged the key as known, or Bob logged
the signed message as his. -/
def SigGoal (dt : GDetailedTrace protocolSig) (m k : Term) : Prop :=
  (∃ j, ∃ hj : j < dt.length, GAction.KU k ∈ (dt[j]'hj).label) ∨
    (∃ j, ∃ hj : j < dt.length, GAction.ProtoAction Action.OUT_BOB [m] ∈ (dt[j]'hj).label)

/-- A name or a constant contains no signature. -/
theorem atom_not_sign {m k T : Term} (h : (GTerm.func Fun.sign [m, k]).IsSubterm T)
    (hT : T.IsConst ∨ T.IsFresh) : False := by
  have := eq_of_isSubterm_atom h hT
  subst this
  rcases hT with hT | hT <;> simp [GTerm.IsConst, GTerm.IsFresh] at hT

/-- A part of a signed message of Bob's format is a subterm of the signature. -/
theorem sub_signed {u c b a e y k : Term} (hu : u ∈ [c, b, a, e, y]) :
    u.IsSubterm (.func Fun.sign [.func Fun.format [c, b, a, e, y], k]) :=
  (GTerm.IsSubterm.of_mem hu).trans (GTerm.IsSubterm.of_mem (List.mem_cons_self ..))

/-- A Diffie–Hellman share `'g'^x` of a fresh `x` contains no signature. -/
theorem share_not_sign {m k v : Term} (hv : (nrm v).IsFresh)
    (h : (GTerm.func Fun.sign [m, k]).IsSubterm (nrm (.func Fun.exp [.const "g", v]))) : False := by
  rcases sign_sub h with ⟨he, -⟩ | ⟨a, ha, hsub⟩
  · cases he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact atom_not_sign hsub (.inl (by simp [GTerm.IsConst]))
    · exact atom_not_sign hsub (.inr hv)

/-- **The signature invariant**, by strong induction over the attacker's knowledge: a term the
attacker knows that contains the signature `sign(m, k)` of a message `m` of Bob's format forces
the attacker to have known `k`, or Bob to have signed `m`. -/
theorem sig_invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {m k : Term} (hm : ∃ b a x y, m = .func Fun.format [.const "0", b, a, x, y]) :
    ∀ p T, (GTerm.func Fun.sign [m, k]).IsSubterm T → KnownAt registry dt p T →
      SigGoal dt m k := by
  refine knowledge_induction registry_standard registry_split htr _ (fun _ => SigGoal dt m k)
    (fun _ _ _ h => h) ?hatom ?hctor ?hout ?hkd ?hkdTheory (kdPath_vacuous (by decide))
    (by simp)
  case hatom =>
    intro p q hq _ T hP hT _
    exact (atom_not_sign hP hT).elim
  case hctor =>
    intro p below q hq hqp f as hnd hargs hlab hP
    rcases sign_sub hP with ⟨rfl, heq⟩ | ⟨a, ha, hsub⟩
    · rw [nrm_argwise (by decide)] at heq
      injection heq with _ hl
      have hk : k ∈ as.map nrm := by rw [← hl]; simp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      obtain ⟨j, hj, -, hlab⟩ := ku_logged registry_split (hargs a ha)
      exact .inl ⟨j, hj, hlab⟩
    · exact below q hqp _ hsub (.inl (hargs a ha))
  case hout =>
    intro p below r hr hrp hmem hside hpre T hOut hP
    obtain ⟨s, hpre, hprem⟩ := hpre
    have htheory : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
    -- the premises of the step, available before it
    have prem : ∀ F ∈ (dt[r]'hr).lawfulRule.rule.premises,
        F.evalT registry.theory (dt[r]'hr).valuation ∈ s := fun F hF =>
      hprem _ (GStep.mem_premise.mpr ⟨F, hF, by rw [htheory]⟩)
    -- what was received is known before the step
    have recv : ∀ t u, GFact.In t ∈ s → (GTerm.func Fun.sign [m, k]).IsSubterm u →
        u.IsSubterm t → SigGoal dt m k := fun t u hIn hu hut => by
      obtain ⟨j, hjr, hK⟩ := in_ku registry_split htr hpre hIn
      exact below j (Nat.lt_trans hjr hrp) _ (hu.trans hut) (.inl hK)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [GStep.conclusion] at hOut
    unfold GStep.sideConditionsHold at hside
    rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] at hOut hside
    all_goals simp [Register_key, Register_keyRule, Corrupt_Ltk, Corrupt_LtkRule, Alice_init,
      Alice_initRule, Alice_send, Alice_sendRule, Alice_recvAndSend, Alice_recvAndSendRule,
      Bob_init, Bob_initRule, Bob_recvAndSend, Bob_recvAndSendRule, Bob_recv, Bob_recvRule,
      htheory] at hOut
    all_goals subst hOut
    all_goals simp [Register_key, Register_keyRule, Corrupt_Ltk, Corrupt_LtkRule, Alice_send,
      Alice_sendRule, Alice_recvAndSend, Alice_recvAndSendRule, Bob_recvAndSend,
      Bob_recvAndSendRule, GTermCondition.evalT, htheory] at hside
    · -- `Register_key`: `pk(~sk)`
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · cases he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact (atom_not_sign hsub (.inr hside.1)).elim
    · -- `Corrupt_Ltk`: the key
      exact (atom_not_sign hP (.inr hside.2)).elim
    · -- `Alice_send`: a share
      exact (share_not_sign hside hP).elim
    · -- `Alice_recvAndSend`: Alice's signature on `format('1', …)`, whose parts she received
      have hIn := prem (.In (.func Fun.sign [.func Fun.format [.const "0", .metaVar ⟨2⟩,
        .metaVar ⟨1⟩, .func Fun.exp [.const "g", .metaVar ⟨5⟩], .metaVar ⟨6⟩], .metaVar ⟨4⟩]))
        (by rw [h]; simp [Alice_recvAndSend, Alice_recvAndSendRule])
      have hSt := prem (.ProtoFact Fact.St_Alice_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])
        (by rw [h]; simp [Alice_recvAndSend, Alice_recvAndSendRule])
      simp [-GState.mem_def] at hIn hSt
      obtain ⟨b, a, x, y, rfl⟩ := hm
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · simp at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rcases isSubterm_func_cases hsub with he | ⟨c', hc', hsub'⟩
          · cases he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · exact (atom_not_sign hsub' (.inl (by simp [GTerm.IsConst]))).elim
            all_goals exact recv _ _ hIn hsub' (sub_signed (by simp))
        · exact (atom_not_sign hsub (.inr (stAlice1_origin htr hpre hSt))).elim
    · -- `Bob_recvAndSend`: Bob's signature, on a message logged as `OUT_BOB`
      have hSetup := prem (.ProtoFact Fact.Setup_Bob [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩]) (by rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      have hIn := prem (.In (.metaVar ⟨6⟩))
        (by rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      simp [-GState.mem_def] at hSetup hIn
      obtain ⟨hB, hA, hSK⟩ := setupBob_origin htr hpre hSetup
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · injection he with _ hl
        injection hl with hm' _
        refine .inr ⟨r, hr, ?_⟩
        rw [GStep.mem_label, h]
        refine ⟨.ProtoAction Action.OUT_BOB [.func Fun.format [.const "0", .metaVar ⟨1⟩,
          .metaVar ⟨2⟩, .metaVar ⟨6⟩, .func Fun.exp [.const "g", .metaVar ⟨5⟩]]],
          by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
        simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
          GAction.mapTerms, htheory, hm']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rcases isSubterm_func_cases hsub with he | ⟨c', hc', hsub'⟩
          · cases he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · exact (atom_not_sign hsub' (.inl (by simp [GTerm.IsConst]))).elim
            · exact (atom_not_sign hsub' (.inl hB)).elim
            · exact (atom_not_sign hsub' (.inl hA)).elim
            · exact recv _ _ hIn hsub' (.refl _)
            · exact (share_not_sign hside hsub').elim
        · exact (atom_not_sign hsub (.inr hSK)).elim
  case hkd =>
    intro p below q hq hqp ax hax _ hcar _ hP
    obtain ⟨f, ps, hcarm, hocc, hrhs, hop⟩ := axiom_carrier ax hax
    exact below q hqp _ (hP.trans (rhs_sub_carrier hop hrhs _)) (.inr (hcar _ hcarm hocc))
  case hkdTheory =>
    intro p below q _ hqp f hf _ as i hi _ _ hknown hP
    rcases sign_sub hP with ⟨rfl, _⟩ | ⟨a, ha, hsub⟩
    · simp [builtinSymbols] at hf
    · exact below q hqp _ hsub (hknown a ha)

/-- **The signature source, as a lemma over every trace**: the attacker knows a signature on a
message of Bob's format only if it knew the key, or Bob signed the message.  Stated over `KU`
and over every trace of the registry's attacker, so that the step tactics can seed it (`reuse`). -/
abbrev sigSourceFormula : TraceFormula protocolSig :=
  tamarinFormula
    All B A X Y k #i.
      KU(sign(format("0", B, A, X, Y), k)) @ #i
        ==> (Ex #j. KU(k) @ #j) | (Ex #j. OUT_BOB(format("0", B, A, X, Y)) @ #j)

theorem sigSource : sigSourceFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT, TimeValuation.set, VarSort.ok,
    GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq, GAction.mapTerms]
  simp
  intro t0 t1 t2 t3 t4 i ⟨hi, hlab⟩
  have hc := ku_label_conclusion registry_split (registry.rule_mem_of_traces htr hi) hlab
  obtain ⟨s, hs, hK⟩ := avail_after htr hi hc
  rcases sig_invariant htr ⟨_, _, _, _, rfl⟩ (i + 1) _ (.refl _) (.inl ⟨s, hs, hK⟩) with
    ⟨j, hj, hl⟩ | ⟨j, hj, hl⟩
  · exact .inl ⟨j, hj, hl⟩
  · exact .inr ⟨j, hj, hl⟩

/-! ## Long-term keys stay secret until their owner is corrupted

No trace formula states this (`Register_key` logs no action), so it is a plain lemma, proved by the
generic exposure analysis (`Exposure.exposure_origin`): it follows the key's name backwards through
every rule of the registry, the attacker's included, and finds one rule that outputs a name it did
not receive, `Corrupt_Ltk`.  The analysis's tables are checked by the kernel here. -/

abbrev opn : Exposure.OpenTable protocolSig := Exposure.theoryOpen dhR equationRules
abbrev argw : protocolSig.FunSym → Bool :=
  Exposure.groundArgwise dhR equationRules registry.theory.argwise
abbrev keyPositions : List (protocolSig.FactSym × Nat) :=
  Exposure.cleanPositions argw opn [] Register_key registry.rules

open Exposure in
theorem key_cover : coverCheck argw opn [] keyPositions Register_key registry.rules = true := by
  decide +kernel

open Exposure in
theorem key_terminal : terminalSites argw opn [] keyPositions Register_key registry.rules =
    [(Corrupt_Ltk, .metaVar ⟨1⟩, ⟨1⟩)] := by
  decide +kernel

open Exposure in
/-- A fresh name that exposes `~n` is `~n`. -/
theorem eq_of_exposes_fresh {u : Term} {n : Nat} (hf : u.IsFresh) (h : exposes opn n u = true) :
    u = .fresh n := by
  cases u with
  | fresh j => simp [exposes] at h; rw [h]
  | const _ => simp [GTerm.IsFresh] at hf
  | func _ _ => simp [GTerm.IsFresh] at hf

open Exposure in
/-- **Long-term keys stay secret until their owner is corrupted**: if the attacker knows the key
`Register_key` drew for `b`, then `b` was corrupted. -/
theorem key_secret {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {r j : Nat} {b k : Term}
    (hrule : Refutation.Leaf.RuleAt dt Register_key r)
    (hfr : Refutation.Leaf.LinPremAt dt (GFact.Fr k) r)
    (hsk : Refutation.Leaf.ConcAt dt (GFact.ProtoFact Fact.Sk [b, k]) r) (hk : k.IsFresh)
    (hku : dt.actionAtIdx (GAction.KU k) j) :
    ∃ l, dt.actionAtIdx (GAction.ProtoAction Action.Corrupt [b]) l := by
  obtain ⟨n, rfl⟩ : ∃ n, k = .fresh n := by cases k <;> simp_all [GTerm.IsFresh]
  obtain ⟨hr, hrule⟩ := hrule
  obtain ⟨hr', hfr⟩ := hfr
  obtain ⟨hr'', hsk⟩ := hsk
  obtain ⟨hj, hlab⟩ := hku
  have hc := ku_label_conclusion registry_split (registry.rule_mem_of_traces htr hj) hlab
  obtain ⟨s, hs, hK⟩ := avail_after htr hj hc
  have hlaw : ExposureLaw registry.theory opn :=
    exposureLaw_theoryOpen dhR equationRules dhR_composable eq_disjoint
      (Tamalean.Theories.DHGroup.rtheory_layerAtomsClosed _)
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  have hpayload : registry.freshPayloadCheck = true := by decide
  obtain ⟨p, hp, -, hterm, -⟩ := exposure_origin registry opn hlaw
    (argwiseExposure_groundArgwise dhR equationRules dhR_composable eq_disjoint)
    (unionExposure_nil _ _) (fun c => registry.theory.atomsFixed.2 c) keyPositions Register_key
    key_cover n htr (j + 1) hs hK ⟨.fresh n, by simp [focusTerms], by simp [exposes]⟩
  have hthy := registry.step_theory htr hp
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨sBefore, _sAfter, hbefore, htrans⟩ := hsteps.decompose hp
  rcases hterm with ⟨m, hmFr, hne, hme⟩ | ⟨site, hsite, hsr, hexp⟩
  · -- another rule consumed the key's name: fresh-name uniqueness
    have hprem : GFact.Fr (registry.theory.normTerm ((dt[p]'hp).valuation m)) ∈
        (dt[p]'hp).premise := by
      have := GStep.mem_premise.mpr ⟨_, hmFr, rfl⟩
      simpa [hthy, GFactPattern.evalT, registry.theory.normFact_eq, GFact.mapTerms,
        GFactPattern.eval] using this
    have hfresh := reachable_Fr_isFresh registry hpayload hbefore (htrans.premise_avail _ hprem)
    rw [eq_of_exposes_fresh hfresh hme] at hprem
    have hps := fresh_consumed_unique hwf ⟨_final, hsteps⟩ hfu hp hr'
      (Multiset.mem_filter.mpr ⟨hprem, by simp [GFact.isPersistent]⟩) hfr
    subst hps
    exact (hne hrule).elim
  · -- `Corrupt_Ltk` revealed it
    have hsite : site ∈ terminalSites argw opn [] keyPositions Register_key registry.rules := hsite
    rw [key_terminal, List.mem_singleton] at hsite
    subst hsite
    simp only at hsr hexp
    have hside := htrans.side
    unfold GStep.sideConditionsHold at hside
    rw [hsr] at hside
    simp [Corrupt_Ltk, Corrupt_LtkRule, GTermCondition.evalT, hthy] at hside
    have hkey := eq_of_exposes_fresh hside.2 hexp
    have hSk := htrans.premise_avail _ (GStep.mem_premise.mpr
      ⟨.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by rw [hsr]; simp [Corrupt_Ltk,
        Corrupt_LtkRule], rfl⟩)
    simp [-GState.mem_def, hthy, GFactPattern.evalT, registry.theory.normFact_eq,
      GFact.mapTerms, GFactPattern.eval, hkey] at hSk
    obtain ⟨q, hq, -, -, hqfr, hqa, -⟩ := sk_origin ⟨_final, hsteps⟩ hbefore hSk
    have := fresh_consumed_unique hwf ⟨_final, hsteps⟩ hfu hq hr' hqfr hfr
    subst this
    rw [GStep.conclusion, hrule] at hsk
    simp [Register_key, Register_keyRule, registry.step_theory ⟨_final, hsteps⟩ hq] at hsk
    refine ⟨p, hp, ?_⟩
    rw [GStep.mem_label, hsr]
    refine ⟨.ProtoAction Action.Corrupt [.metaVar ⟨0⟩], by simp [Corrupt_Ltk, Corrupt_LtkRule], ?_⟩
    simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
      GAction.mapTerms, hthy, hqa, hsk]

/-! ## Non-injective agreement for the initiator, over every trace -/

open Tamalean.Core.Refutation.Checker in
/-- Whether a constraint is not a solved goal. -/
def notSolved : Constraint protocolSig → Bool
  | .solved _ => false
  | _ => true

open Tamalean.Core.Refutation.Checker in
/-- A leaf may forget its solved goals before `realize`, which reads literal constraints only. -/
theorem dropSolved {dt : GDetailedTrace protocolSig} {ctx : Ctx protocolSig}
    (h : CtxRealized registry dt (ctx.filter notSolved) → False) :
    CtxRealized registry dt ctx → False :=
  fun hc => h (Tamalean.Core.Refutation.Leaf.ctxRealized_sublist List.filter_sublist hc)

/-- The formula of the `.spthy` file's lemma `ni_agreement_init`. -/
abbrev niAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula All A B x #i. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
    ==> (((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j) | (Ex #k. Corrupt(A) @ #k))
      | (Ex #l. Corrupt(B) @ #l))

/-- The formula is the reader's: `Lemmas.ni_agreement_init` states it against the full attacker. -/
theorem niAgreementInitFormula_eq : Lemmas.ni_agreement_init =
    ModuloTheory.Holds registry.withDestructorConstructions niAgreementInitFormula := rfl

/-- **`lemma ni_agreement_init`, over every trace of the registry's attacker**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)

The steps follow Alice's commit back to her setup and to Bob's signature, which she received.
The signature source splits that signature: the attacker knew Bob's key, which `key_secret`
refutes unless Bob was corrupted, or Bob signed the message, which gives his `Running`. -/
theorem ni_agreement_init : ModuloTheory.Holds registry niAgreementInitFormula := by
  rw [ModuloTheory.holds_iff, RedundancyCriteria.holds_iff_none]
  refute_enter
  reuse [ReusableLemma.ofHolds sigSource]
  chase                -- the negated conclusion: no `Running`, no corruption of A or B
  origin Commit        -- Alice's `Alice_recvAndSend`, which received Bob's signature
  chase                -- the key is `Y^x`
  chase                -- the signature source, at that signature
  chase St_Alice_1     -- Alice's state, back to her setup ...
  chase Setup_Alice
  chase Pubk           -- ... and B's key, drawn fresh by `Register_key`
  chase                -- the rest of the negated conclusion
  chase                -- the source's two cases
  · -- the attacker knew B's key: B was corrupted (`key_secret`)
    chase
    apply dropSolved
    realize
    obtain ⟨l, hl⟩ := key_secret htr hfu h6 h8 h9 h12 h0
    exact h75 l hl
  · -- Bob signed the message, and logged `Running` for the same key
    chase
    origin OUT_BOB
    chase

end Tamalean.Examples.DH.AllTraces
