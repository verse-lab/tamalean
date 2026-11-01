module

public import Tamalean.Examples.DH.Modulo
public import Tamalean.Examples.DH.Properties
public import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Examples.DH.Properties
meta import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# `lemma types [sources]`, over Tamarin's full Diffie–Hellman theory

    lemma types [sources]:
      "All y m #i. IN_ALICE(y, m) @ #i ==>
         (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)"

proved for `Model.lean`'s registry and stated exactly as `Properties.types`, modulo all of
`dh.spthy`'s equations.  Those are `builtins: diffie-hellman` (AC multiplication of exponents
with `inv`, `one`, `DH_neutral` and Lankford's thirteen rules), the model's six destructor
equations, and `verify(sign(m, k), pk(k)) = true`.

## The argument

`IN_ALICE(y, m)` is emitted only by `Alice_recvAndSend`, whose premise
`In(sign(msgIn, skB))` has `msgIn = format('0', B, A, 'g'^x, Y)`: `m` is the normal form of
`msgIn`, a `format`-headed term whose fifth field is `y`.  The input was attacker knowledge
before the step (`KnowledgeInvariant.in_ku`), and `m` is a subterm of it.  So it suffices to
prove, by strong induction on the trace position, the invariant

    ∀ p T, m ⊑ T → (KU T or KD T available after p steps) →
      KU(y) was logged before p  ∨  OUT_BOB(m) was logged somewhere

which is an instance of `KnowledgeInvariant.knowledge_induction`.  Its cases:

* **construction** at an argument-wise head `f`: the normal form is `f` of the normalized
  arguments, so either `m` sits in an argument (induction), or `m` *is* the constructed
  term — then `f = format`, its fifth argument normalizes to `y`, and the construction
  consumed `KU(y)`, which was logged earlier (`ku_logged`).
* **construction** at a DH head (`exp`, `mult`, `inv`, `one`, `DH_neutral`): the collapse
  case.  `m` is `format`-headed, foreign to the DH theory, so by
  `withDestructors_alien_subterm` it sits inside the normal form of some argument
  (induction).
* **`pub` / `gen_fresh`**: an atom has no `format` subterm.
* **deconstruction**: all six axioms (`extract`, `ex1`–`ex5`) project a direct argument of an
  argument-wise carrier (`sign`, `format`), so `m` sits in the carrier (induction).
* **theory deconstruction** (`d_exp`, …: `KD` of a DH symbol applied to known arguments): the
  collapse case again (`theory_head_closure`, shared with construction).
* **network receipt** of a protocol `Out`:
  - `Register_key`, `Corrupt_Ltk`, `Alice_send` send `pk(~k)`, `~k`, `'g'^~x`: no `format`
    subterm (the last by the alien law again);
  - `Alice_recvAndSend` sends `sign(format('1', A, B, Y, 'g'^x), skA)`: `m` has tag `'0'`, so
    it is not the payload; `A`, `B`, `Y`, `'g'^x` all occur in that step's *own* input, which
    was known before (induction); `skA` is a registered long-term key, a fresh name;
  - `Bob_recvAndSend` sends `sign(format('0', B, A, X, 'g'^~y), skB)`: either `m` *is* the
    payload — and that step logged `OUT_BOB(m)` — or `m` sits in `X`, which Bob received, so
    it was known before (induction); `A`, `B` are public names, `skB` and `~y` fresh.

The result is proved in the checker's (normalized) reading over the base model
`DH.baseRegistry`.  That model has the same rules, and a carrier for the DH group and the
destructor equations only.  `Modulo.holds_of_base` carries the result to the statement
modulo all the equations.  It is the conservativity of the ground layer
(`GroundExtension.holds`) followed by the faithfulness of `DH.registry`'s carrier
(`ModuloTheory.holds_of_checker`).
-/

public section

namespace Tamalean.Examples.DH.Types

open Tamalean.Core Tamalean.Core.KnowledgeInvariant
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open Tamalean.Examples.DH.DH hiding registry rtheory
open Tamalean.Examples.DH.DH renaming baseRegistry → registry, baseRtheory → rtheory

abbrev Term := protocolSig.GTerm

/-! ## The registry -/

theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

theorem registry_split : ProtocolSplit registry axioms protocolRules builtinSymbols :=
  ⟨rfl, by decide⟩

/-! ## The carrier -/

/-- The base theory: Tamarin's DH group, before the model's destructors are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature :=
  Tamalean.Theories.DHGroup.rtheory theorySymbols

theorem dh_disjoint : destructors.DisjointFrom dhR := ⟨by decide, by decide⟩

theorem normTerm_eq (t : Term) :
    registry.theory.normTerm t =
      (RTheory.withDestructors dhR destructors
        (Tamalean.Theories.DHGroup.rtheory_composable theorySymbols) dh_disjoint).rNorm t :=
  rfl

/-- Normalization is argument-wise at a combined-opaque head. -/
theorem norm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    registry.theory.normTerm (.func f args) = .func f (args.map registry.theory.normTerm) :=
  rtheory.gated.argwise f hf args

/-- **The alien law for this carrier.**  At a symbol of the DH theory, a subterm of the
normal form whose head is foreign to DH (or which is an atom) sits inside the normal form of
some argument. -/
theorem alien_subterm {f : Fun} (hf : dhR.isOpaque f = false) (args : List Term) {u : Term}
    (hu : u.IsSubterm (registry.theory.normTerm (.func f args)))
    (hhead : ∀ g bs, u = .func g bs → dhR.isOpaque g = true) :
    ∃ a ∈ args, u.IsSubterm (registry.theory.normTerm a) :=
  withDestructors_alien_subterm dhR destructors
    (Tamalean.Theories.DHGroup.rtheory_composable theorySymbols) dh_disjoint hf args hu hhead

/-- Every non-destructor symbol is either argument-wise for the combined carrier, or a
symbol of the DH theory. -/
theorem fun_cases (f : Fun) (hf : protocolSig.isDestructor f = false) :
    rtheory.isOpaque f = true ∨ dhR.isOpaque f = false := by
  cases f <;> first | exact .inl (by decide) | exact .inr (by decide) | exact absurd hf (by decide)

@[simp] private theorem norm_const (c : String) :
    registry.theory.normTerm (.const c) = .const c := rfl

private theorem norm_sign (a b : Term) :
    registry.theory.normTerm (.func Fun.sign [a, b]) =
      .func Fun.sign [registry.theory.normTerm a, registry.theory.normTerm b] := by
  simpa using norm_argwise (f := Fun.sign) (by decide) [a, b]

private theorem norm_format (a₁ a₂ a₃ a₄ a₅ : Term) :
    registry.theory.normTerm (.func Fun.format [a₁, a₂, a₃, a₄, a₅]) =
      .func Fun.format [registry.theory.normTerm a₁, registry.theory.normTerm a₂,
        registry.theory.normTerm a₃, registry.theory.normTerm a₄,
        registry.theory.normTerm a₅] := by
  simpa using norm_argwise (f := Fun.format) (by decide) [a₁, a₂, a₃, a₄, a₅]

private theorem norm_pk (a : Term) :
    registry.theory.normTerm (.func Fun.pk [a]) =
      .func Fun.pk [registry.theory.normTerm a] := by
  simpa using norm_argwise (f := Fun.pk) (by decide) [a]

/-! ## Reachable protocol state -/

/-- Facts in a reachable state are normalized. -/
theorem normFact_of_mem {dt : GDetailedTrace protocolSig} {i : Nat}
    {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {f : GFact protocolSig} (hf : f ∈ state) :
    registry.theory.normFact f = f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  rcases hf with hlinear | hpersistent
  · exact hstateNorm.1 _ hlinear
  · exact hstateNorm.2 _ hpersistent

/-- A term valuation given by a list of values. -/
private def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- `!Sk(A, k)` is registered only by `Register_key`: `A` is a public name, `k` fresh. -/
theorem sk_const_fresh {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    a.IsConst ∧ s.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hns⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory (valOf [a, s]) ∈ state := by
    simpa [valOf, hna, hns] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
        (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and, valOf] at hSk
    obtain ⟨hav, hsv⟩ := hSk
    have hc := hside (GTermCondition.isConst (.metaVar ⟨1⟩)) (by
      rw [hrule]; simp [Register_key, Register_keyRule])
    have hf := hside (GTermCondition.isFresh (.metaVar ⟨0⟩)) (by
      rw [hrule]; simp [Register_key, Register_keyRule])
    simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hc hf
    refine ⟨?_, ?_⟩
    · rw [← hav] at hc; simpa [valOf, hna] using hc
    · rw [← hsv] at hf; simpa [valOf, hns] using hf
  · simp at hPubk
  · simp at hOut

/-- `!Pubk(A, q)` is registered only by `Register_key`: `A` is a public name. -/
theorem pubk_const {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a q : Term} (h : GFact.ProtoFact Fact.Pubk [a, q] ∈ state) : a.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hnq⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory (valOf [a, q]) ∈ state := by
    simpa [valOf, hna, hnq] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
        (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp at hSk
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and, valOf] at hPubk
    have hc := hside (GTermCondition.isConst (.metaVar ⟨1⟩)) (by
      rw [hrule]; simp [Register_key, Register_keyRule])
    simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hc
    rw [← hPubk.1] at hc
    simpa [valOf, hna] using hc
  · simp at hOut

/-- `Setup_Alice(rid, A, B, skA, skB)` is made only by `Alice_init`, from `!Sk(A, skA)`: the
initiator's own long-term key is a fresh name. -/
theorem setupAlice_key_fresh {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [r, a, b, ka, kb] ∈ state) : ka.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hna, hnb, hnka, hnkb⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩]).evalT registry.theory (valOf [r, a, b, ka, kb]) ∈ state := by
    simpa [valOf, hnr, hna, hnb, hnka, hnkb] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).producer
          (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩])).rules = [Alice_init] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Alice_init, Alice_initRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact,
    htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and, valOf] at hconcl
  obtain ⟨_, _, _, hkav, _⟩ := hconcl
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [htheory]
  have := (sk_const_fresh htr hpre0 hSkPrem).2
  rw [← hkav] at this
  simpa [valOf, hnka] using this

/-- `St_Alice_1(rid, A, B, skA, skB, x)` is made only by `Alice_send`, from
`Setup_Alice(rid, A, B, skA, skB)`: the initiator's long-term key is a fresh name. -/
theorem stAlice1_key_fresh {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) : ka.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hna, hnb, hnka, hnkb, hnx⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩]).evalT registry.theory (valOf [r, a, b, ka, kb, x]) ∈ state := by
    simpa [valOf, hnr, hna, hnb, hnka, hnkb, hnx] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).producer
          (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and, valOf] at hconcl
  rcases hconcl with hSt | hOut
  · obtain ⟨_, _, _, hkav, _, _⟩ := hSt
    have hSetup : GFact.ProtoFact Fact.Setup_Alice
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨4⟩)] ∈ s0 := by
      apply hprem
      rw [GStep.mem_premise, hrule]
      refine ⟨.ProtoFact Fact.Setup_Alice
        [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩], ?_, ?_⟩
      · simp [Alice_send, Alice_sendRule]
      · simp [htheory]
    have := setupAlice_key_fresh htr hpre0 hSetup
    rw [← hkav] at this
    simpa [valOf, hnka] using this
  · simp at hOut

/-- `Setup_Bob(rid, B, A, skB, skA)` is made only by `Bob_init`, from `!Sk(B, skB)` and
`!Pubk(A, pk(skA))`: both names are public, the responder's key is fresh. -/
theorem setupBob_facts {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r b a kb ka : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [r, b, a, kb, ka] ∈ state) :
    b.IsConst ∧ a.IsConst ∧ kb.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hnb, hna, hnkb, hnka⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩]).evalT registry.theory (valOf [r, b, a, kb, ka]) ∈ state := by
    simpa [valOf, hnr, hnb, hna, hnkb, hnka] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).producer
          (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩])).rules = [Bob_init] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Bob_init, Bob_initRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact,
    htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and, valOf] at hconcl
  obtain ⟨_, hbv, hav, hkbv, _⟩ := hconcl
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [htheory]
  have hPubkPrem : GFact.ProtoFact Fact.Pubk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩),
       registry.theory.normTerm (.func Fun.pk [(dt[p]'hp).valuation ⟨4⟩])] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [htheory]
  obtain ⟨hbc, hkbf⟩ := sk_const_fresh htr hpre0 hSkPrem
  have hac := pubk_const htr hpre0 hPubkPrem
  rw [← hbv] at hbc
  rw [← hkbv] at hkbf
  rw [← hav] at hac
  exact ⟨by simpa [valOf, hnb] using hbc, by simpa [valOf, hna] using hac,
    by simpa [valOf, hnkb] using hkbf⟩

/-! ## The invariant -/

/-- The first-flight payload `format('0', B, A, X, Y)`. -/
def fmt0 (b a x y : Term) : Term := .func Fun.format [.const "0", b, a, x, y]

/-- What the invariant concludes at position `p`: `KU(y)` was logged before `p`, or
`OUT_BOB(m)` was logged somewhere.  Monotone in `p`. -/
def Goal (dt : GDetailedTrace protocolSig) (m y : Term) (p : Nat) : Prop :=
  (∃ j, ∃ hj : j < dt.length, j < p ∧ GAction.KU y ∈ (dt[j]'hj).label) ∨
    ∃ j, ∃ hj : j < dt.length, GAction.ProtoAction Action.OUT_BOB [m] ∈ (dt[j]'hj).label

theorem Goal.mono {dt : GDetailedTrace protocolSig} {m y : Term} :
    ∀ p p', p ≤ p' → Goal dt m y p → Goal dt m y p' := by
  rintro p p' hle (⟨j, hj, hjp, hl⟩ | h)
  · exact .inl ⟨j, hj, Nat.lt_of_lt_of_le hjp hle, hl⟩
  · exact .inr h

/-- The payload is an application, so it is a subterm of no atom. -/
theorem not_sub_atom {b a x y t : Term} (ht : t.IsConst ∨ t.IsFresh) :
    ¬ (fmt0 b a x y).IsSubterm t := by
  intro h
  have heq := eq_of_isSubterm_atom h ht
  rw [← heq] at ht
  rcases ht with ht | ht <;> exact ht

/-- The payload's head is foreign to the DH theory. -/
theorem fmt0_alien {b a x y : Term} :
    ∀ g bs, fmt0 b a x y = .func g bs → dhR.isOpaque g = true := by
  intro g bs h
  simp only [fmt0, GTerm.func.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide

/-! ### The cases of `knowledge_induction` -/

section Cases

variable {dt : GDetailedTrace protocolSig} {b a x y : Term}

/-- `pub` and `gen_fresh` conclude atoms. -/
theorem case_atom : ∀ p q (hq : q < dt.length), q < p → ∀ T,
    (fmt0 b a x y).IsSubterm T → (T.IsConst ∨ T.IsFresh) →
    GAction.KU T ∈ (dt[q]'hq).label → Goal dt (fmt0 b a x y) y p := by
  intro p q hq hqp T hsub hT _
  exact absurd hsub (not_sub_atom hT)

/-- **The collapse argument at a DH head, factored out.**  The payload is `format`-headed,
foreign to the DH theory, so if it sits in the normal form of `f(as)` at a DH symbol `f` it
sits in the normal form of an argument (the alien law); an argument known after `q` steps then
hands the invariant back.  Shared by construction at a DH head (`case_ctor`) and by the
attacker's theory deconstruction (`case_kdTheory`, Tamarin's `d_exp`). -/
theorem theory_head_closure {dt : GDetailedTrace protocolSig} {b a x y : Term} {p q : Nat}
    (below : Below registry dt (fun T => (fmt0 b a x y).IsSubterm T)
      (Goal dt (fmt0 b a x y) y) p) (hqp : q < p)
    {f : Fun} (hop : dhR.isOpaque f = false) (as : List Term)
    (hknown : ∀ c ∈ as, KnownAt registry dt q (registry.theory.normTerm c))
    (hsub : (fmt0 b a x y).IsSubterm (registry.theory.normTerm (.func f as))) :
    Goal dt (fmt0 b a x y) y p := by
  obtain ⟨c, hc, hsub'⟩ := alien_subterm hop as hsub fmt0_alien
  exact below q hqp _ hsub' (hknown c hc)

/-- **Construction.**  At an argument-wise head the payload is the constructed term — then its
fifth argument normalizes to `y`, which the step consumed as `KU`, logged earlier — or sits in
an argument.  At a DH head it sits in an argument by the alien law. -/
theorem case_ctor : ∀ p, Below registry dt (fun T => (fmt0 b a x y).IsSubterm T)
      (Goal dt (fmt0 b a x y) y) p → ∀ q (hq : q < dt.length), q < p →
    ∀ (f : Fun) (as : List Term), protocolSig.isDestructor f = false →
    (∀ c ∈ as, KUAt registry dt q (registry.theory.normTerm c)) →
    GAction.KU (registry.theory.normTerm (.func f as)) ∈ (dt[q]'hq).label →
    (fmt0 b a x y).IsSubterm (registry.theory.normTerm (.func f as)) →
    Goal dt (fmt0 b a x y) y p := by
  intro p below q hq hqp f as hnd hargs _ hsub
  rcases fun_cases f hnd with hop | hop
  · rw [norm_argwise hop] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
    · simp only [fmt0, GTerm.func.injEq] at heq
      obtain ⟨-, hargsEq⟩ := heq
      have hy : y ∈ as.map registry.theory.normTerm := by rw [← hargsEq]; simp
      obtain ⟨c, hc, hcy⟩ := List.mem_map.mp hy
      have hKU := hargs c hc
      rw [hcy] at hKU
      obtain ⟨j, hj, hjq, hlab⟩ := ku_logged registry_split hKU
      exact .inl ⟨j, hj, Nat.lt_trans hjq hqp, hlab⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact below q hqp _ hsub' (.inl (hargs c' hc'))
  · exact theory_head_closure below hqp hop as (fun c hc => .inl (hargs c hc)) hsub

/-- **Theory deconstruction** (`d_exp` and its siblings at `mult`, `inv`): the conclusion is
the normal form of a DH symbol applied to arguments all known before, so the payload sits in
one of them — the collapse argument of `case_ctor`, verbatim. -/
theorem case_kdTheory : ∀ p, Below registry dt (fun T => (fmt0 b a x y).IsSubterm T)
      (Goal dt (fmt0 b a x y) y) p → ∀ q, q < dt.length → q < p →
    ∀ f ∈ builtinSymbols, protocolSig.isDestructor f = false →
    ∀ (as : List Term) (i : Nat) (hi : i < as.length),
    KDAt registry dt q (registry.theory.normTerm (as[i]'hi)) →
    (∀ j (hj : j < as.length), j ≠ i →
      KUAt registry dt q (registry.theory.normTerm (as[j]'hj))) →
    (∀ c ∈ as, KnownAt registry dt q (registry.theory.normTerm c)) →
    (fmt0 b a x y).IsSubterm (registry.theory.normTerm (.func f as)) →
    Goal dt (fmt0 b a x y) y p := by
  intro p below q _ hqp f hf _ as _ _ _ _ hknown hsub
  have hop : dhR.isOpaque f = false := by
    simp only [builtinSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  exact theory_head_closure below hqp hop as hknown hsub

/-- Every axiom projects a direct argument of an argument-wise carrier. -/
theorem axiom_carrier : ∀ ax ∈ axioms, ∃ (h : Fun) (ps : List protocolSig.GTermPattern),
    GTermPattern.func h ps ∈ ax.rule.args ∧ ax.rule.rhs.occursIn (.func h ps) = true ∧
    rtheory.isOpaque h = true ∧ ax.rule.rhs ∈ ps := by
  intro ax hax
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨.sign, [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide, by decide, by decide, by decide⟩
  rotate_right 2
  · exact ⟨.pair, [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide, by decide, by decide, by decide⟩
  · exact ⟨.pair, [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide, by decide, by decide, by decide⟩
  all_goals exact ⟨.format, [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
    .metaVar ⟨4⟩], by decide, by decide, by decide, by decide⟩

/-- A projected argument is a subterm of the normalized carrier. -/
theorem rhs_sub_carrier {h : Fun} {ps : List protocolSig.GTermPattern}
    {rhs : protocolSig.GTermPattern} (hop : rtheory.isOpaque h = true) (hrhs : rhs ∈ ps)
    (tv : protocolSig.TermValuation) :
    (registry.theory.normTerm (rhs.eval tv)).IsSubterm
      (registry.theory.normTerm ((GTermPattern.func h ps).eval tv)) := by
  rw [GTermPattern.eval_func, norm_argwise hop]
  exact GTerm.IsSubterm.of_mem (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩, rfl⟩)

/-- **Deconstruction.**  The payload sits in the carrier, known earlier. -/
theorem case_kd : ∀ p, Below registry dt (fun T => (fmt0 b a x y).IsSubterm T)
      (Goal dt (fmt0 b a x y) y) p → ∀ q (hq : q < dt.length), q < p →
    ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply protocolSig ax →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true →
      KDAt registry dt q (registry.theory.normTerm (c.eval (dt[q]'hq).valuation))) →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = false →
      KUAt registry dt q (registry.theory.normTerm (c.eval (dt[q]'hq).valuation))) →
    (fmt0 b a x y).IsSubterm
      (registry.theory.normTerm (ax.rule.rhs.eval (dt[q]'hq).valuation)) →
    Goal dt (fmt0 b a x y) y p := by
  intro p below q hq hqp ax hax _ hcar _ hsub
  obtain ⟨h, ps, hmem, hocc, hop, hrhs⟩ := axiom_carrier ax hax
  exact below q hqp _ (hsub.trans (rhs_sub_carrier hop hrhs _)) (.inr (hcar _ hmem hocc))

end Cases

/-! ### Network receipt of a protocol output -/

section Out

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt) {b a x y : Term}

/-- Shorthand for the induction hypothesis of the invariant. -/
abbrev BelowG (dt : GDetailedTrace protocolSig) (b a x y : Term) (p : Nat) : Prop :=
  Below registry dt (fun T => (fmt0 b a x y).IsSubterm T) (Goal dt (fmt0 b a x y) y) p

include htr in
/-- **Network receipt.**  Case analysis over the five protocol rules that send. -/
theorem case_out : ∀ p, BelowG dt b a x y p → ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → (fmt0 b a x y).IsSubterm T →
    Goal dt (fmt0 b a x y) y p := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hsub
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · -- Register_key: `Out(pk(~k))`
    rw [GStep.conclusion, h] at hOut
    simp [Register_key, Register_keyRule, hth, norm_pk] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨0⟩)) (by rw [h]; simp [Register_key, Register_keyRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · simp [fmt0] at heq
    · simp only [List.mem_singleton] at hc
      subst hc
      exact absurd hsub1 (not_sub_atom (.inr hfr))
  · -- Corrupt_Ltk: `Out(~k)`
    rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    exact absurd hsub (not_sub_atom (.inr hfr))
  · -- Alice_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · -- Alice_send: `Out('g'^~x)`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    obtain ⟨c, hc, hsub1⟩ := alien_subterm (f := Fun.exp) (by decide) _ hsub fmt0_alien
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hsub1 (not_sub_atom (.inl trivial))
    · exact absurd hsub1 (not_sub_atom (.inr hfr))
  · -- Alice_recvAndSend: `Out(sign(format('1', A, B, Y, 'g'^x), skA))`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_recvAndSend, Alice_recvAndSendRule, hth, norm_sign, norm_format] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    set N := registry.theory.normTerm with hN
    -- the step's own input, known before
    have hIn : GFact.In (.func Fun.sign [fmt0 (N (ρ ⟨2⟩)) (N (ρ ⟨1⟩))
        (N (.func Fun.exp [.const "g", ρ ⟨5⟩])) (N (ρ ⟨6⟩)), N (ρ ⟨4⟩)]) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp [hth, norm_sign, norm_format, fmt0, hN, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    have hknown := below j (Nat.lt_trans hjr hrp)
    -- the long-term key is fresh
    have hSt : GFact.ProtoFact Fact.St_Alice_1 [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩), N (ρ ⟨3⟩),
        N (ρ ⟨4⟩), N (ρ ⟨5⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hN, hρ]
    have hkey := stAlice1_key_fresh htr hpre hSt
    -- anything in `A`, `B`, `Y`, `'g'^x` is in the input
    have hinput : ∀ c ∈ [N (ρ ⟨1⟩), N (ρ ⟨2⟩), N (ρ ⟨6⟩),
        N (.func Fun.exp [.const "g", ρ ⟨5⟩])],
        (fmt0 b a x y).IsSubterm c → Goal dt (fmt0 b a x y) y p := by
      intro c hc hsubc
      refine hknown _ (hsubc.trans ?_) (.inl hKU)
      refine .func (List.mem_cons_self) (.func ?_ (.refl c))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · simp [fmt0] at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · simp [fmt0] at heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hsub2 (not_sub_atom (.inl trivial))
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
      · exact absurd hsub1 (not_sub_atom (.inr hkey))
  · -- Bob_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · -- Bob_recvAndSend: `Out(sign(format('0', B, A, X, 'g'^~y), skB))`
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recvAndSend, Bob_recvAndSendRule, hth, norm_sign, norm_format] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    set N := registry.theory.normTerm with hN
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by
      rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    -- Bob's input `X`, known before
    have hIn : GFact.In (N (ρ ⟨6⟩)) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨.In (.metaVar ⟨6⟩), by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
      simp [hth, hN, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    -- the session's names are public, its key fresh
    have hSetup : GFact.ProtoFact Fact.Setup_Bob [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩),
        N (ρ ⟨3⟩), N (ρ ⟨4⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hN, hρ]
    obtain ⟨hbc, hac, hkey⟩ := setupBob_facts htr hpre hSetup
    -- the step logged `OUT_BOB` of its payload
    have hlab : GAction.ProtoAction Action.OUT_BOB [fmt0 (N (ρ ⟨1⟩)) (N (ρ ⟨2⟩)) (N (ρ ⟨6⟩))
        (N (.func Fun.exp [.const "g", ρ ⟨5⟩]))] ∈ (dt[r]'hr).label := by
      rw [GStep.mem_label, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, norm_format, fmt0, hN, hρ]
    rw [hOut] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · simp [fmt0] at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · -- the payload itself: Bob logged `OUT_BOB` of it
          refine .inr ⟨r, hr, ?_⟩
          have heq' : fmt0 b a x y = fmt0 (N (ρ ⟨1⟩)) (N (ρ ⟨2⟩)) (N (ρ ⟨6⟩))
              (N (.func Fun.exp [.const "g", ρ ⟨5⟩])) := heq
          rw [heq']
          exact hlab
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hsub2 (not_sub_atom (.inl trivial))
          · exact absurd hsub2 (not_sub_atom (.inl hbc))
          · exact absurd hsub2 (not_sub_atom (.inl hac))
          · exact below j (Nat.lt_trans hjr hrp) _ hsub2 (.inl hKU)
          · obtain ⟨c'', hc'', hsub3⟩ :=
              alien_subterm (f := Fun.exp) (by decide) _ hsub2 fmt0_alien
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc''
            rcases hc'' with rfl | rfl
            · exact absurd hsub3 (not_sub_atom (.inl trivial))
            · exact absurd hsub3 (not_sub_atom (.inr hfr))
      · exact absurd hsub1 (not_sub_atom (.inr hkey))
  · -- Bob_recv: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

end Out

/-! ## The invariant, assembled -/

/-- **The invariant.**  Whatever the attacker knows that contains the first-flight payload
`format('0', B, A, X, Y)`, either `KU(Y)` was logged earlier or Bob logged `OUT_BOB` of that
payload. -/
theorem invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (b a x y : Term) :
    ∀ p T, (fmt0 b a x y).IsSubterm T → KnownAt registry dt p T →
      Goal dt (fmt0 b a x y) y p :=
  knowledge_induction registry_standard registry_split htr _ _ Goal.mono case_atom
    case_ctor (case_out htr) case_kd case_kdTheory (kdPath_vacuous (by decide)) (by simp)

/-! ## `types` -/

/-- **`types`, in the checker's (normalized) reading**, on the upstream lemma's formula
(`Properties.typesFormula`). -/
theorem types_checker : Properties.typesFormula.Holds registry := by
  intro dt htr _hfu
  simp only [TraceFormula.evalT]
  intro y _ m _ i hIN
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hIN ⊢
  obtain ⟨hi, hmem, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hIN
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hps := protoAction_emitter registry_split hrule hmem
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with h | h | h | h | h | h | h | h
  · rw [GStep.label, h] at hmem; simp [Register_key, Register_keyRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Corrupt_Ltk, Corrupt_LtkRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_init, Alice_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_send, Alice_sendRule] at hmem
  rotate_left
  · rw [GStep.label, h] at hmem; simp [Bob_init, Bob_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Bob_recvAndSend, Bob_recvAndSendRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Bob_recv, Bob_recvRule] at hmem
  -- `Alice_recvAndSend`: read `y` and `m` off the step
  rw [GStep.label, h] at hmem
  simp [Alice_recvAndSend, Alice_recvAndSendRule, hth, norm_format] at hmem
  obtain ⟨hy, hm⟩ := hmem
  -- the input `sign(m, skB)` was attacker knowledge before the step
  have hIn : GFact.In (.func Fun.sign [registry.theory.normTerm m,
      registry.theory.normTerm ((dt[i]'hi).valuation ⟨4⟩)]) ∈ s₁ := by
    apply hprem
    rw [GStep.mem_premise, h]
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    simp [hth, norm_sign, norm_format, hm]
  obtain ⟨j, hji, hKU⟩ := in_ku registry_split htr hpre hIn
  rw [hm] at hKU hIN ⊢
  have hgoal := invariant htr _ _ _ _ j _ (.func List.mem_cons_self (.refl _)) (.inl hKU)
  rcases hgoal with ⟨k, hk, hkj, hl⟩ | ⟨k, hk, hl⟩
  · exact .inl ⟨k, ⟨hk, by rw [hy]; exact hl⟩, Nat.lt_trans hkj hji⟩
  · exact .inr ⟨k, hk, hl⟩

/-- **`lemma types [sources]` of `dh.spthy`, modulo all its equations** (the DH group, the six
destructor equations and the verify equation): exactly `Properties.types`.  It is
transported from `types_checker` (over the base model) by `Modulo.holds_of_base`.  The
formula's shape is checked by `decide`. -/
theorem types_proved : Properties.types :=
  Modulo.holds_of_base (by decide) types_checker

/-- The base model's own statement, modulo its equations (without the verify equation),
through `Modulo.baseRegistry_faithful`. -/
example : ModuloTheory.Holds registry Properties.typesFormula :=
  (TraceFormula.holds_iff_holdsE_of_registry registry Modulo.baseRegistry_faithful
    (fun _ => rfl) (fun _ => rfl) Properties.typesFormula).mp types_checker

example : Properties.types := types_proved

end Tamalean.Examples.DH.Types
