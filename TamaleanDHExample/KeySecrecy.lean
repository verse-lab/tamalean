import TamaleanDHExample.Types
import TamaleanDHExample.KeyExposure

/-!
# Long-term-key secrecy, over Tamarin's full Diffie–Hellman theory

The signed-DH model of `dh.spthy` registers one long-term key per agent,

    rule Register_key: [ Fr(~skA) ] --> [ !Sk($A, ~skA), !Pubk($A, pk(~skA)), Out(pk(~skA)) ]

and hands it to the attacker only through

    rule Corrupt_Ltk: [ !Sk($A, ~skA) ] --[ Corrupt($A) ]-> [ Out(~skA) ]

This file proves, for `Model.lean`'s base registry (`DH.baseRegistry`: the model's rules over
Tamarin's full DH group together with the model's six destructor equations, i.e. every
equation except the ground verify equation), that this is the *only* way:

* **`ltk_secrecy`** — if `Register_key` registered `~n` for `A` (`Registered dt A ~n`) and the
  attacker knows `~n` after `p` steps (`KnownAt`, i.e. a `KU` or `KD` fact), then
  `Corrupt(A)` was logged at some step `< p`;
* **`sk_secrecy`** — the same from `!Sk(A, k)` in any reachable state (then `k` is fresh);
  **`sk_secrecy_logged`** — Tamarin's reading, `KU(k) @ #j ⇒ ∃ #l < #j. Corrupt(A) @ #l`;
* **`pubk_secrecy`** — from `!Pubk(B, pk(k))`: `pk` is injective on normal forms, so `k` is
  `B`'s registered key, and knowing `k` means `Corrupt(B)` was logged;
* **the forms the agreement lemmas consume** — for Alice's session state
  `St_Alice_1(rid, A, B, skA, skB, x)` the peer key `skB` is `B`'s registered key
  (`alice_peer_secrecy`), for Bob's `St_Bob_1(rid, B, A, skB, skA, y, X)` the peer key `skA` is
  `A`'s (`bob_peer_secrecy`); and at the receiving steps themselves,
  `alice_recvAndSend_peer_secrecy`, `bob_recv_peer_secrecy`.

Every hypothesis is a fact about the trace: `DetailedTraces`, `FreshUnique` (both supplied by
`forallTraces`), a reachable state or a step of the trace.

## The argument

Strong induction over attacker knowledge (`KnowledgeInvariant.knowledge_induction`) with the
term predicate `Exposed n` of `KeyExposure.lean` — `~n` reachable through `sign`'s message,
`format`'s fields and every DH-layer position, shielded under `pk` and `sign`'s key — and the
goal "`Corrupt(A)` was logged before `p`".  The cases:

* **construction** at a non-destructor head: normalization never invents exposure
  (`ctor_closure`).  At a head foreign to DH it is argument-wise (`exposed_construct_opaque`);
  at a DH head the collapse argument is **`theory_head_closure`** — factored out so that a
  KD-side theory rule (`[KD xᵢ, KU xⱼ] → [KD f(x₁…xₙ)]`, planned) is one line
  (`case_theory_head`, or `case_known_head` with no side condition on the head);
* **deconstruction**: each of the six axioms exposes only what its `KD` carrier exposes
  (`exposed_deconstruct`);
* **network receipt** of a protocol `Out`:
  - `Register_key`'s `pk(~k)`: `pk` shields;
  - `Corrupt_Ltk`'s `~k'`: then `~k' = ~n`, the step logged `Corrupt(A')` for the owner `A'` of
    its `!Sk(A', ~n)` premise, and `A' = A` because a fresh name is registered once
    (`Registered.owner_unique`, from `fresh_consumed_unique`);
  - `Alice_send`'s `'g'^~x`: by `theory_head_closure` the exposed atom is `~x`, whose `Fr` the
    step consumed — not the registering step, so `~x ≠ ~n` (`consumer_eq`);
  - `Alice_recvAndSend`'s `sign(format('1', A, B, Y, 'g'^x), skA)`: the key position shields,
    and every field but the tag is a field of the step's own input
    `sign(format('0', B, A, 'g'^x, Y), skB)`, known before (induction);
  - `Bob_recvAndSend`'s `sign(format('0', B, A, X, 'g'^~y), skB)`: the key shields, `A`, `B`
    are public names, `X` was received (induction), `'g'^~y` as for `Alice_send`;
* **public names / attacker-generated names** (`hatom`): the term is `~n` itself.
  `knowledge_induction` hands this case only the `KU(~n)` label of the step, not the rule that
  fired, so the step is classified here (`ku_label_rule`) and the recursive cases (`coerce`
  of a `KD(~n)`, construction collapsing onto `~n`) use an **outer** strong induction on the
  position: the invariant is instantiated with the goal capped at the current position
  (`fun p₀ => p₀ ≤ p → CorruptBefore dt A p₀`), which is monotone and lets the outer
  hypothesis serve every earlier position.  `pub` concludes a constant; `gen_fresh` consumes
  `Fr(~n)`, which only the registering step consumes.

The result is a statement about the checker's (normalized) traces of the base model; that is
also the reading in which the agreement lemmas are proved before their transport modulo `E`
(`Modulo.holds_of_base`).

## When the KD-side theory rules land

The planned rules `[KD xᵢ, KU xⱼ (j ≠ i)] → [KD f(x₁, …, xₙ)]` at the DH symbols close a gap
between this attacker and Tamarin's (`d_exp`).  They conclude `KD`, log nothing, and are
attacker rules, so this file needs exactly two local edits:

* `ku_label_rule`: one more branch of `rule_cases`, closed like `kdApply` (empty label);
* `invariant`: the new `hkdTheory` argument of `knowledge_induction`,
  `fun _ below _ _ hqp f _ _ as _ _ _ _ hknown hexp => case_known_head below hqp f as hknown hexp`
  (checked against the planned hypothesis type).

Every protocol-side argument is unaffected: exposure is closed under the new rules for the same
reason it is closed under construction at a DH head.
-/

namespace TamaleanDHExample.KeySecrecy

open TamaleanCore TamaleanCore.KnowledgeInvariant
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory
open TamaleanDHExample.KeyExposure (Term Exposed exposed_construct_opaque exposed_construct_dh
  exposed_construct_dh_of_normal exposed_deconstruct exposed_sign_iff not_exposed_pk
  not_exposed_const exposed_nrm_func exposed_func_offLayer)
open TamaleanDHExample.Types (registry_standard registry_split normFact_of_mem
  setupBob_facts)

/-- The registry's normalizer: Tamarin's DH group with the model's destructors on top. -/
local notation "N" => registry.theory.normTerm

/-- The base theory: Tamarin's DH group, before the model's destructors are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature :=
  TamaleanTheories.DHGroup.rtheory theorySymbols

/-! ## Small facts about terms and the normalizer -/

@[simp] private theorem norm_const (c : String) : N (.const c) = .const c := rfl
@[simp] private theorem norm_fresh (m : Nat) : N (.fresh m) = .fresh m := rfl

private theorem norm_sign (a b : Term) :
    N (.func Fun.sign [a, b]) = .func Fun.sign [N a, N b] := rfl

private theorem norm_format (a₁ a₂ a₃ a₄ a₅ : Term) :
    N (.func Fun.format [a₁, a₂, a₃, a₄, a₅]) =
      .func Fun.format [N a₁, N a₂, N a₃, N a₄, N a₅] := rfl

private theorem norm_pk (a : Term) : N (.func Fun.pk [a]) = .func Fun.pk [N a] := rfl

/-- An exposing atom is the name itself. -/
theorem exposed_atom {n : Nat} {t : Term} (h : Exposed n t) (ht : t.IsConst ∨ t.IsFresh) :
    t = .fresh n := by
  cases h with
  | fresh => rfl
  | sign _ => rcases ht with ht | ht <;> exact ht.elim
  | format _ _ => rcases ht with ht | ht <;> exact ht.elim
  | dh _ _ _ => rcases ht with ht | ht <;> exact ht.elim

/-- An exposing fresh name is the name itself. -/
theorem exposed_fresh_eq {n : Nat} {t : Term} (h : Exposed n t) (ht : t.IsFresh) :
    t = .fresh n :=
  exposed_atom h (.inr ht)

/-- The fields of an exposing `format`: one of them exposes. -/
theorem exposed_format_field {n : Nat} {args : List Term}
    (h : Exposed n (.func Fun.format args)) : ∃ x ∈ args, Exposed n x :=
  exposed_func_offLayer (by decide) h

/-! ## The theory-head closure

The one place the argument meets the DH collapse rules (`exp(x, one) = x`,
`x * inv(x) = one`, …).  Factored out as a standalone lemma so that every attacker rule
concluding a fact at a DH head — the construction rules today, the planned KD-side theory
rules (`[KD xᵢ, KU xⱼ (j ≠ i)] → [KD f(x₁, …, xₙ)]`) tomorrow — is closed by the same
one line. -/

/-- The DH group's symbols are exactly the model's DH layer. -/
theorem dhSym_of_theory {f : Fun} (hf : dhR.isOpaque f = false) :
    KeyExposure.dhSym f = true := by
  revert hf; cases f <;> decide

/-- **Theory-head closure.**  At a symbol `f` of the DH theory, an exposing normal form
`N(f(args))` had an exposing (normalized) argument: whatever the normalizer does at a DH
head, the DH-layer atoms of the result are DH-layer atoms of the arguments
(`TamaleanTheories.DHGroup.top_layerAtomsClosed`).  Cancellation can remove exposure
(`~n · ~n⁻¹ = one`); it never creates it. -/
theorem theory_head_closure {n : Nat} {f : Fun} (hf : dhR.isOpaque f = false)
    (args : List Term) (h : Exposed n (N (.func f args))) : ∃ a ∈ args, Exposed n (N a) :=
  exposed_construct_dh (dhSym_of_theory hf) args h

/-- `theory_head_closure` with normalized arguments: literally an argument. -/
theorem theory_head_closure_of_normal {n : Nat} {f : Fun} (hf : dhR.isOpaque f = false)
    {args : List Term} (hargs : ∀ a ∈ args, N a = a) (h : Exposed n (N (.func f args))) :
    ∃ a ∈ args, Exposed n a :=
  exposed_construct_dh_of_normal (dhSym_of_theory hf) hargs h

/-- Every non-destructor symbol is argument-wise for the combined carrier, or a symbol of the
DH theory. -/
theorem fun_cases (f : Fun) (hf : protocolSig.isDestructor f = false) :
    rtheory.isOpaque f = true ∨ dhR.isOpaque f = false := by
  cases f <;> first | exact .inl (by decide) | exact .inr (by decide) |
    exact absurd hf (by decide)

/-- **Construction closure**: at every non-destructor head, an exposing normal form had an
exposing argument — argument-wise heads directly, DH heads by `theory_head_closure`. -/
theorem ctor_closure {n : Nat} {f : Fun} (hnd : protocolSig.isDestructor f = false)
    (args : List Term) (h : Exposed n (N (.func f args))) : ∃ a ∈ args, Exposed n (N a) := by
  rcases fun_cases f hnd with hop | hth
  · exact exposed_construct_opaque hop args h
  · exact theory_head_closure hth args h

/-! ## Registration of long-term keys -/

/-- `Register_key` fired for agent `A` with the fresh key `~n`: some step of the trace fired
`Register_key` at a valuation whose normalized `A` (`?1`) is `A` and whose `~skA` (`?0`) is
`~n`. -/
def Registered (dt : GDetailedTrace protocolSig) (A : Term) (n : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, (dt[r]'hr).lawfulRule = Register_key ∧
    N ((dt[r]'hr).valuation ⟨1⟩) = A ∧ N ((dt[r]'hr).valuation ⟨0⟩) = .fresh n

/-- The registry produces `Fr` facts only through `fr`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

section Registration

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- A step whose rule has the premise `Fr(?k)` consumes `Fr` of its normalized `?k`. -/
theorem consumes_of_premise {r : Nat} (hr : r < dt.length) {k : Nat}
    (hk : GFactPattern.Fr (.metaVar ⟨k⟩) ∈ (dt[r]'hr).lawfulRule.rule.premises) :
    GFact.Fr (N ((dt[r]'hr).valuation ⟨k⟩)) ∈ filterLinear (dt[r]'hr).premise := by
  have hth := registry.step_theory htr hr
  refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
  rw [GStep.mem_premise]
  exact ⟨_, hk, by simp [hth]⟩

variable (hfu : dt.FreshUnique)

include htr hfu in
/-- **Only the registering step consumes the key's `Fr`.**  Two steps consuming one `Fr` fact
are the same step (`fresh_consumed_unique`). -/
theorem consumer_eq {A : Term} {n : Nat} (hreg : Registered dt A n) {r : Nat}
    (hr : r < dt.length) (hcons : GFact.Fr (.fresh n) ∈ filterLinear (dt[r]'hr).premise) :
    (dt[r]'hr).lawfulRule = Register_key := by
  obtain ⟨r0, hr0, hrule0, _, hkey0⟩ := hreg
  have h0 := consumes_of_premise htr hr0 (k := 0) (by rw [hrule0]; simp [Register_key,
    Register_keyRule])
  rw [hkey0] at h0
  have := fresh_consumed_unique frFromFresh htr hfu hr hr0 hcons h0
  subst this
  exact hrule0

include htr hfu in
/-- **A fresh name has one owner.**  Two registrations of `~n` are one `Register_key` step,
so they name the same agent. -/
theorem Registered.owner_unique {A A' : Term} {n : Nat} (h : Registered dt A n)
    (h' : Registered dt A' n) : A = A' := by
  obtain ⟨r, hr, hrule, hA, hk⟩ := h
  obtain ⟨r', hr', hrule', hA', hk'⟩ := h'
  have c := consumes_of_premise htr hr (k := 0) (by rw [hrule]; simp [Register_key,
    Register_keyRule])
  have c' := consumes_of_premise htr hr' (k := 0) (by rw [hrule']; simp [Register_key,
    Register_keyRule])
  rw [hk] at c
  rw [hk'] at c'
  have := fresh_consumed_unique frFromFresh htr hfu hr hr' c c'
  subst this
  rw [← hA, ← hA']

end Registration

/-- A term valuation given by a list of values. -/
private def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

section StateFacts

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- **`!Sk(a, s)` is a registration**: it is concluded only by `Register_key`, so `s` is a
fresh name `~n` registered for `a`. -/
theorem sk_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    ∃ n, s = .fresh n ∧ Registered dt a n := by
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
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hf := hside (GTermCondition.isFresh (.metaVar ⟨0⟩)) (by
    rw [hrule]; simp [Register_key, Register_keyRule])
  simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hf
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and, valOf] at hSk
    obtain ⟨hav, hsv⟩ := hSk
    have hA : N ((dt[p]'hp).valuation ⟨1⟩) = a := by rw [← hav]; simpa using hna
    have hS : N ((dt[p]'hp).valuation ⟨0⟩) = s := by rw [← hsv]; simpa using hns
    rw [hS] at hf
    obtain ⟨m, rfl⟩ : ∃ m, s = .fresh m := by
      cases s with
      | fresh m => exact ⟨m, rfl⟩
      | const _ => exact hf.elim
      | func _ _ => exact hf.elim
    exact ⟨m, rfl, p, hp, hrule, hA, hS⟩
  · simp at hPubk
  · simp at hOut

include htr in
/-- **`!Pubk(b, pk(k))` names a registration**: it is concluded only by `Register_key`, and `pk`
is injective on normal forms, so `k` is a fresh name `~n` registered for `b`. -/
theorem pubk_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {b k : Term} (h : GFact.ProtoFact Fact.Pubk [b, .func Fun.pk [k]] ∈ state) :
    ∃ n, k = .fresh n ∧ Registered dt b n := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and, norm_pk, GTerm.func.injEq] at hnorm
  obtain ⟨hnb, hnk⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory
        (valOf [b, .func Fun.pk [k]]) ∈ state := by
    simpa [valOf, hnb, hnk, norm_pk] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules =
      [Register_key] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  have hf := hside (GTermCondition.isFresh (.metaVar ⟨0⟩)) (by
    rw [hrule]; simp [Register_key, Register_keyRule])
  simp only [GTermCondition.evalT, htheory, GTermPattern.eval_metaVar] at hf
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Register_key, Register_keyRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GTermPattern.eval_func] at hconcl
  rcases hconcl with hSk | hPubk | hOut
  · simp at hSk
  · simp only [GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and, valOf] at hPubk
    obtain ⟨hbv, hkv⟩ := hPubk
    have hB : N ((dt[p]'hp).valuation ⟨1⟩) = b := by rw [← hbv]; simpa using hnb
    have hK : N ((dt[p]'hp).valuation ⟨0⟩) = k := by
      have := hkv
      simp only [List.getD_cons_succ, List.getD_cons_zero, norm_pk, GTerm.func.injEq,
        List.cons.injEq, and_true, true_and] at this
      rw [← this, hnk]
    rw [hK] at hf
    obtain ⟨m, rfl⟩ : ∃ m, k = .fresh m := by
      cases k with
      | fresh m => exact ⟨m, rfl⟩
      | const _ => exact hf.elim
      | func _ _ => exact hf.elim
    exact ⟨m, rfl, p, hp, hrule, hB, hK⟩
  · simp at hOut

end StateFacts

/-! ## The goal -/

/-- `Corrupt(A)` was logged at some step strictly before position `p`. -/
def CorruptBefore (dt : GDetailedTrace protocolSig) (A : Term) (p : Nat) : Prop :=
  ∃ j, ∃ hj : j < dt.length, j < p ∧
    GAction.ProtoAction Action.Corrupt [A] ∈ (dt[j]'hj).label

theorem CorruptBefore.mono {dt : GDetailedTrace protocolSig} {A : Term} {p p' : Nat}
    (hle : p ≤ p') (h : CorruptBefore dt A p) : CorruptBefore dt A p' := by
  obtain ⟨j, hj, hjp, hl⟩ := h
  exact ⟨j, hj, Nat.lt_of_lt_of_le hjp hle, hl⟩

/-! ## Steps that log `KU` -/

/-- A rule that concludes and logs one `KU pat` concludes whatever it logs. -/
theorem ku_conclusion_of_label {step : GStep protocolSig} {pat : protocolSig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Term}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  rw [GStep.label, hA] at h
  rw [GStep.conclusion, hC]
  simp only [List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
    evalT_actKU, GAction.KU.injEq] at h
  simp [h]

/-- **The steps that log `KU`** are `coerce`, `pub`, `gen_fresh` and the construction rules:
protocol rules log protocol actions only, and the other attacker rules log no `KU`. -/
theorem ku_label_rule {step : GStep protocolSig} (hmem : step.lawfulRule ∈ registry.rules)
    {t : Term} (h : GAction.KU t ∈ step.label) :
    step.lawfulRule = AttackerRules.coerce protocolSig ∨
      step.lawfulRule = AttackerRules.pub protocolSig ∨
      step.lawfulRule = AttackerRules.genFresh protocolSig ∨
      ∃ f, protocolSig.isDestructor f = false ∧
        step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig f := by
  rcases rule_cases registry_split hmem with hb | ⟨f, hf, hku⟩ | ⟨ax, _, hkd⟩ | hps
  · rcases hb with h' | h' | h' | h' | h' | h' | h'
    · rw [GStep.label, h'] at h
      simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rw [GStep.label, h'] at h
      simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.irecv] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.iequality] at h
  · exact .inr (.inr (.inr ⟨f, hf, hku⟩))
  · rw [GStep.label, hkd] at h; simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at h
  · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | hps
    · -- a theory-deconstruction step (`d_exp`, …) logs no action at all
      obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
      rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
    · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
      obtain ⟨s, args, rfl⟩ := registry_split.action_shape hps hap
      simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at hev

/-- A step that logs `KU` logs no protocol action. -/
theorem no_protoAction_of_ku_label {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Term} (h : GAction.KU t ∈ step.label)
    {a : Action} {args : List Term} : GAction.ProtoAction a args ∉ step.label := by
  intro hl
  rcases ku_label_rule hmem h with h' | h' | h' | ⟨f, _, h'⟩
  · rw [GStep.label, h'] at hl; simp [AttackerRules.coerce] at hl
  · rw [GStep.label, h'] at hl; simp [AttackerRules.pub] at hl
  · rw [GStep.label, h'] at hl; simp [AttackerRules.genFresh] at hl
  · rw [GStep.label, h'] at hl; simp [AttackerRules.kuApplyRule] at hl

/-! ## The cases of `knowledge_induction`

The attacker cases are generic in the goal `G`: they only hand the induction hypothesis a
term known earlier. -/

section Cases

variable {dt : GDetailedTrace protocolSig} {n : Nat}

/-- **A theory-headed conclusion with every argument known.**  If the attacker concluded a
fact about `N(f(as))` at a DH symbol `f` from knowledge (`KU` or `KD`) of every argument after
`q < p` steps, an exposing conclusion hands the induction hypothesis an exposing argument.
This is the construction case at DH heads, and — verbatim — the case a KD-side theory rule
`[KD xᵢ, KU xⱼ (j ≠ i)] → [KD f(x₁, …, xₙ)]` adds to `knowledge_induction`. -/
theorem case_theory_head {G : Nat → Prop} {p : Nat} (below : Below registry dt (Exposed n) G p)
    {q : Nat} (hqp : q < p) {f : Fun} (hf : dhR.isOpaque f = false) (as : List Term)
    (hargs : ∀ c ∈ as, KnownAt registry dt q (N c)) (hexp : Exposed n (N (.func f as))) :
    G p := by
  obtain ⟨c, hc, hexpc⟩ := theory_head_closure hf as hexp
  exact below q hqp _ hexpc (hargs c hc)

/-- **Any head, every argument known.**  `case_theory_head` without the side condition on the
head: normalization never invents exposure at any symbol (`exposed_nrm_func`, which sends DH
heads through the same layer-atom law as `theory_head_closure`).  With the planned
`hkdTheory` hypothesis of `knowledge_induction` (the KD-side theory rule at `f ∈ thys`, whose
arguments are all `KnownAt` after `q` steps), its case is the one line

    fun _ below _ _ hqp f _ _ as _ _ _ _ hknown hexp =>
      case_known_head below hqp f as hknown hexp -/
theorem case_known_head {G : Nat → Prop} {p : Nat} (below : Below registry dt (Exposed n) G p)
    {q : Nat} (hqp : q < p) (f : Fun) (as : List Term)
    (hargs : ∀ c ∈ as, KnownAt registry dt q (N c)) (hexp : Exposed n (N (.func f as))) :
    G p := by
  obtain ⟨c, hc, hexpc⟩ := exposed_nrm_func f as hexp
  exact below q hqp _ hexpc (hargs c hc)

/-- **Construction.**  An exposing constructed term had an exposing argument, known earlier:
argument-wise heads by `exposed_construct_opaque`, DH heads by `case_theory_head`. -/
theorem case_ctor {G : Nat → Prop} : ∀ p, Below registry dt (Exposed n) G p →
    ∀ q (hq : q < dt.length), q < p →
    ∀ (f : Fun) (as : List Term), protocolSig.isDestructor f = false →
    (∀ c ∈ as, KUAt registry dt q (N c)) →
    GAction.KU (N (.func f as)) ∈ (dt[q]'hq).label →
    Exposed n (N (.func f as)) → G p := by
  intro p below q _ hqp f as hnd hargs _ hexp
  rcases fun_cases f hnd with hop | hth
  · obtain ⟨c, hc, hexpc⟩ := exposed_construct_opaque hop as hexp
    exact below q hqp _ hexpc (.inl (hargs c hc))
  · exact case_theory_head below hqp hth as (fun c hc => .inl (hargs c hc)) hexp

/-- **Deconstruction.**  Each of the six axioms exposes only what its `KD` carrier exposes. -/
theorem case_kd {G : Nat → Prop} : ∀ p, Below registry dt (Exposed n) G p →
    ∀ q (hq : q < dt.length), q < p →
    ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply protocolSig ax →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true →
      KDAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = false →
      KUAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    Exposed n (N (ax.rule.rhs.eval (dt[q]'hq).valuation)) → G p := by
  intro p below q _ hqp ax hax _ hcar _ hexp
  obtain ⟨c, hc, hocc, hexpc⟩ := exposed_deconstruct hax _ hexp
  exact below q hqp _ hexpc (.inr (hcar c hc hocc))

/-- **Theory deconstruction** (`d_exp` and friends: `KD` of a DH application, one argument `KD`,
the others `KU`).  Every argument was known, and normalization never invents exposure at any head,
so this is `case_known_head`. -/
theorem case_kdTheory {G : Nat → Prop} : ∀ p, Below registry dt (Exposed n) G p →
    ∀ q, q < dt.length → q < p →
    ∀ f ∈ builtinSymbols, protocolSig.isDestructor f = false →
    ∀ (as : List Term) (i : Nat) (hi : i < as.length),
    KDAt registry dt q (N (as[i]'hi)) →
    (∀ j (hj : j < as.length), j ≠ i → KUAt registry dt q (N (as[j]'hj))) →
    (∀ c ∈ as, KnownAt registry dt q (N c)) →
    Exposed n (N (.func f as)) → G p := by
  intro p below q _ hqp f _ _ as _ _ _ _ hknown hexp
  exact case_known_head below hqp f as hknown hexp

end Cases

/-! ### Network receipt of a protocol output -/

section Out

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique) {A : Term} {n : Nat} (hreg : Registered dt A n)

theorem register_ne_alice_send : Alice_send ≠ Register_key := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Alice_send, Alice_sendRule, Register_key, Register_keyRule] at this

theorem register_ne_bob_recvAndSend : Bob_recvAndSend ≠ Register_key := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Bob_recvAndSend, Bob_recvAndSendRule, Register_key, Register_keyRule] at this

theorem register_ne_genFresh : AttackerRules.genFresh protocolSig ≠ Register_key := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [AttackerRules.genFresh, Register_key, Register_keyRule] at this

include htr hfu hreg in
/-- **Network receipt.**  Case analysis over the protocol rules that send. -/
theorem case_out {G : Nat → Prop}
    (hG : ∀ p j (hj : j < dt.length), j < p →
      GAction.ProtoAction Action.Corrupt [A] ∈ (dt[j]'hj).label → G p) :
    ∀ p, Below registry dt (Exposed n) G p → ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → Exposed n T → G p := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hexp
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  -- a fresh name a non-registering step consumed is not the key
  have hnot : ∀ k, (dt[r]'hr).lawfulRule ≠ Register_key →
      GFactPattern.Fr (.metaVar ⟨k⟩) ∈ (dt[r]'hr).lawfulRule.rule.premises →
      N ((dt[r]'hr).valuation ⟨k⟩) ≠ .fresh n := by
    intro k hne hk heq
    have hc := consumes_of_premise htr hr hk
    rw [heq] at hc
    exact hne (consumer_eq htr hfu hreg hr hc)
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · -- Register_key: `Out(pk(~k))`, and `pk` shields
    rw [GStep.conclusion, h] at hOut
    simp [Register_key, Register_keyRule, hth] at hOut
    rw [hOut, norm_pk] at hexp
    exact absurd hexp (not_exposed_pk _)
  · -- Corrupt_Ltk: `Out(~k)`
    rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hexp
    have hkey := exposed_fresh_eq hexp hfr
    -- the corrupted key's owner, from the `!Sk` premise
    have hSk : GFact.ProtoFact Fact.Sk
        [N ((dt[r]'hr).valuation ⟨0⟩), N ((dt[r]'hr).valuation ⟨1⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      exact ⟨.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        by simp [Corrupt_Ltk, Corrupt_LtkRule], by simp [hth]⟩
    obtain ⟨m, hm, hreg'⟩ := sk_registered htr hpre hSk
    rw [hkey] at hm
    obtain rfl : n = m := GTerm.fresh.inj hm
    -- a fresh name has one owner
    have hA := hreg'.owner_unique htr hfu hreg
    have hlab : GAction.ProtoAction Action.Corrupt [N ((dt[r]'hr).valuation ⟨0⟩)] ∈
        (dt[r]'hr).label := by
      rw [GStep.mem_label, h]
      exact ⟨.ProtoAction Action.Corrupt [.metaVar ⟨0⟩],
        by simp [Corrupt_Ltk, Corrupt_LtkRule], by simp [hth]⟩
    rw [hA] at hlab
    exact hG p r hr hrp hlab
  · -- Alice_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · -- Alice_send: `Out('g'^~x)`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hexp
    obtain ⟨c, hc, hexpc⟩ := theory_head_closure (f := Fun.exp) (by decide) _ hexp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [norm_const] at hexpc
      exact absurd hexpc (not_exposed_const trivial)
    · exact (hnot 5 (by rw [h]; exact register_ne_alice_send)
        (by rw [h]; simp [Alice_send, Alice_sendRule]) (exposed_fresh_eq hexpc hfr)).elim
  · -- Alice_recvAndSend: `Out(sign(format('1', A, B, Y, 'g'^x), skA))`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_recvAndSend, Alice_recvAndSendRule, hth, norm_sign, norm_format] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    -- the step's own input, known before
    have hIn : GFact.In (.func Fun.sign [.func Fun.format [.const "0", N (ρ ⟨2⟩), N (ρ ⟨1⟩),
        N (.func Fun.exp [.const "g", ρ ⟨5⟩]), N (ρ ⟨6⟩)], N (ρ ⟨4⟩)]) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp [hth, norm_sign, norm_format, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    -- the key position shields; every field but the tag is a field of the input
    rw [hOut, exposed_sign_iff] at hexp
    obtain ⟨x, hx, hxe⟩ := exposed_format_field hexp
    refine below j (Nat.lt_trans hjr hrp) _ (.sign (.format ?_ hxe)) (.inl hKU)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact absurd hxe (not_exposed_const trivial)
    all_goals tauto
  · -- Bob_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · -- Bob_recvAndSend: `Out(sign(format('0', B, A, X, 'g'^~y), skB))`
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recvAndSend, Bob_recvAndSendRule, hth, norm_sign, norm_format] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by
      rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    -- Bob's input `X`, known before
    have hIn : GFact.In (N (ρ ⟨6⟩)) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨.In (.metaVar ⟨6⟩), by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
      simp [hth, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    -- the session's names are public
    have hSetup : GFact.ProtoFact Fact.Setup_Bob [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩),
        N (ρ ⟨3⟩), N (ρ ⟨4⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hρ]
    obtain ⟨hbc, hac, _⟩ := setupBob_facts htr hpre hSetup
    -- the key position shields; the fields are the tag, two names, `X`, and `'g'^~y`
    rw [hOut, exposed_sign_iff] at hexp
    obtain ⟨x, hx, hxe⟩ := exposed_format_field hexp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact absurd hxe (not_exposed_const trivial)
    · exact absurd hxe (not_exposed_const hbc)
    · exact absurd hxe (not_exposed_const hac)
    · exact below j (Nat.lt_trans hjr hrp) _ hxe (.inl hKU)
    · obtain ⟨c, hc, hexpc⟩ := theory_head_closure (f := Fun.exp) (by decide) _ hxe
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [norm_const] at hexpc
        exact absurd hexpc (not_exposed_const trivial)
      · exact (hnot 5 (by rw [h]; exact register_ne_bob_recvAndSend)
          (by rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
          (exposed_fresh_eq hexpc hfr)).elim
  · -- Bob_recv: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

include htr hfu hreg in
/-- **Public names and attacker-generated names.**  The logged atom is `~n` itself.  The step
that logged `KU(~n)` is classified by `ku_label_rule`: `pub` concludes a constant, and
`gen_fresh` consumes `Fr(~n)`, which only the registering step consumes; the two recursive
possibilities — `coerce` of a `KD(~n)`, a construction collapsing onto `~n` — hand an
exposing term known before `q` to the outer induction hypothesis `ih`.  The goal is capped
at the outer position `p`, which is what lets `ih` serve every `p₀ ≤ p`. -/
theorem case_atom {p : Nat}
    (ih : ∀ m < p, ∀ T, Exposed n T → KnownAt registry dt m T → CorruptBefore dt A m) :
    ∀ p₀ q (hq : q < dt.length), q < p₀ → ∀ T, Exposed n T → (T.IsConst ∨ T.IsFresh) →
      GAction.KU T ∈ (dt[q]'hq).label → p₀ ≤ p → CorruptBefore dt A p₀ := by
  intro p₀ q hq hqp₀ T hexp hat hlab hp₀
  have lift : ∀ U, Exposed n U → KnownAt registry dt q U → CorruptBefore dt A p₀ :=
    fun U hU hK => (ih q (Nat.lt_of_lt_of_le hqp₀ hp₀) U hU hK).mono hqp₀.le
  obtain rfl := exposed_atom hexp hat
  have hth : (dt[q]'hq).theory = registry.theory := registry.step_theory htr hq
  obtain ⟨s0, _, hpre0, htrans⟩ := htr.choose_spec.decompose hq
  rcases ku_label_rule (registry.rule_mem_of_traces htr hq) hlab with h | h | h | ⟨f, _, h⟩
  · -- `coerce`: the premise `KD(~n)` was known after `q` steps
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    rw [GStep.conclusion, h] at hconcl
    simp [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id, hth] at hconcl
    have hKD : GFact.KD (.fresh n) ∈ s0 := by
      apply htrans.premise_avail
      rw [GStep.mem_premise, h]
      exact ⟨.KD AttackerRules.x, by simp [AttackerRules.coerce], by
        simp [AttackerRules.x, AttackerRules.x_id, hth, hconcl]⟩
    exact lift _ .fresh (.inr ⟨s0, hpre0, hKD⟩)
  · -- `pub`: a constant
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    exact (AttackerRules.pub_concludes_const hq h hconcl htrans.side).elim
  · -- `gen_fresh`: it consumed `Fr(~n)`, which only the registering step consumes
    have hconcl := ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl)
      (by rw [h]; rfl) hlab
    have hcons := AttackerRules.genFresh_consumes_fresh hq h hconcl
    exact absurd ((consumer_eq htr hfu hreg hq hcons).symm.trans h).symm register_ne_genFresh
  · -- construction: normalization never invents exposure
    have hconcl := ku_conclusion_of_label (by rw [h]; rfl) (by rw [h]; rfl) hlab
    set as : List Term :=
      (List.range (protocolSig.funArity f)).map fun k => (dt[q]'hq).valuation ⟨k⟩ with has
    have hT : (.fresh n : Term) = N (.func f as) := by
      rw [GStep.conclusion, h] at hconcl
      simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
        List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
        List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
      rw [hconcl, hth]
    have hexp' : Exposed n (N (.func f as)) := hT ▸ .fresh
    obtain ⟨c, hc, hexpc⟩ := exposed_nrm_func f as hexp'
    have hKU : KUAt registry dt q (N c) := by
      rw [has, List.mem_map] at hc
      obtain ⟨k, hk, rfl⟩ := hc
      refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
      rw [GStep.mem_premise, h]
      refine ⟨.KU (.metaVar ⟨k⟩), ?_, by simp [hth]⟩
      simp only [AttackerRules.kuApplyRule, List.mem_map]
      exact ⟨.metaVar ⟨k⟩, ⟨k, hk, rfl⟩, rfl⟩
    exact lift _ hexpc (.inl hKU)

end Out

/-! ## The invariant -/

/-- **The secrecy invariant.**  If `Register_key` registered `~n` for `A`, then whatever the
attacker knows that exposes `~n` — after any number `p` of steps — `Corrupt(A)` was logged
before `p`.

Proof: an outer strong induction on `p`; at each `p`, `knowledge_induction` with the goal
capped at `p` (see `case_atom`). -/
theorem invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {A : Term} {n : Nat} (hreg : Registered dt A n) :
    ∀ p T, Exposed n T → KnownAt registry dt p T → CorruptBefore dt A p := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  have key := knowledge_induction registry_standard registry_split htr (Exposed n)
    (fun p₀ => p₀ ≤ p → CorruptBefore dt A p₀)
    (fun p₀ p₁ h01 hG hp₁ => (hG (Nat.le_trans h01 hp₁)).mono h01)
    (case_atom htr hfu hreg ih) (fun p₀ => case_ctor p₀)
    (case_out htr hfu hreg (fun _ j hj hjp hl _ => ⟨j, hj, hjp, hl⟩)) (fun p₀ => case_kd p₀)
    (fun p₀ => case_kdTheory p₀)
  exact fun T hT hK => key p T hT hK (Nat.le_refl p)

/-! ## Long-term-key secrecy -/

section Secrecy

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique)

include htr hfu in
/-- **Long-term-key secrecy.**  If `Register_key` registered `~n` for `A`, and the attacker
knows `~n` (`KU` or `KD`) after `p` steps, then `Corrupt(A)` was logged before `p`. -/
theorem ltk_secrecy {A : Term} {n : Nat} (hreg : Registered dt A n) {p : Nat}
    (hK : KnownAt registry dt p (.fresh n)) : CorruptBefore dt A p :=
  invariant htr hfu hreg p _ .fresh hK

include htr hfu in
/-- **Long-term-key secrecy, from `!Sk(A, k)`.**  If `!Sk(A, k)` holds in a reachable state
and the attacker knows `k` after `p` steps, then `Corrupt(A)` was logged before `p`. -/
theorem sk_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {A k : Term}
    (hSk : GFact.ProtoFact Fact.Sk [A, k] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p k) : CorruptBefore dt A p := by
  obtain ⟨n, rfl, hreg⟩ := sk_registered htr hpre hSk
  exact ltk_secrecy htr hfu hreg hK

include htr hfu in
/-- **Long-term-key secrecy, from `!Pubk(B, pk(k))`.**  `pk` is injective on normal forms, so
`k` is the key registered for `B`: if the attacker knows `k` after `p` steps, then
`Corrupt(B)` was logged before `p`. -/
theorem pubk_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {B k : Term}
    (hPk : GFact.ProtoFact Fact.Pubk [B, .func Fun.pk [k]] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p k) : CorruptBefore dt B p := by
  obtain ⟨n, rfl, hreg⟩ := pubk_registered htr hpre hPk
  exact ltk_secrecy htr hfu hreg hK

/-! ### Tamarin's reading: `KU(k) @ #j ⇒ ∃ #l < #j. Corrupt(A) @ #l` -/

/-- A step's conclusions are available after it. -/
private theorem conclusion_mem' {s s' : GState protocolSig} {ra : GStep protocolSig}
    (h : GTransition registry s ra s') {f : GFact protocolSig} (hf : f ∈ ra.conclusion) :
    f ∈ s' := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    by_cases hp : f.isPersistent = true
    · refine GState.mem_def.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_)))
      rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hf, hp⟩
    · refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      rw [filterLinear, Multiset.mem_filter]
      exact ⟨hf, by simpa using hp⟩

include htr in
/-- A fact the step at `j` concluded is available after the first `j + 1` steps. -/
theorem avail_after {j : Nat} (hj : j < dt.length) {f : GFact protocolSig}
    (hf : f ∈ (dt[j]'hj).conclusion) :
    ∃ s, GSteps registry initialState (dt.take (j + 1)) s ∧ f ∈ s := by
  obtain ⟨s0, s1, hpre0, htrans⟩ := htr.choose_spec.decompose hj
  refine ⟨s1, ?_, conclusion_mem' htrans hf⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
  exact GSteps.ext hpre0 htrans

include htr in
/-- A step that logs `KU t` concludes `KU t`. -/
theorem ku_conclusion_of_ku_label {j : Nat} (hj : j < dt.length) {t : Term}
    (hlab : GAction.KU t ∈ (dt[j]'hj).label) : GFact.KU t ∈ (dt[j]'hj).conclusion := by
  rcases ku_label_rule (registry.rule_mem_of_traces htr hj) hlab with h | h | h | ⟨f, _, h⟩
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (by rw [h]; rfl) (by rw [h]; rfl) hlab

include htr hfu in
/-- **Long-term-key secrecy, as Tamarin states it**: a `KU(~n)` action at `#j` for a key
registered for `A` has a `Corrupt(A)` action at some `#l < #j`.  (`#l = #j` is impossible: a
step logging `KU` logs no protocol action.) -/
theorem ltk_secrecy_logged {A : Term} {n : Nat} (hreg : Registered dt A n) {j : Nat}
    (hj : j < dt.length) (hlab : GAction.KU (.fresh n) ∈ (dt[j]'hj).label) :
    CorruptBefore dt A j := by
  obtain ⟨s, hs, hKU⟩ := avail_after htr hj (ku_conclusion_of_ku_label htr hj hlab)
  obtain ⟨l, hl, hlj, hlab'⟩ := ltk_secrecy htr hfu hreg (p := j + 1) (.inl ⟨s, hs, hKU⟩)
  refine ⟨l, hl, ?_, hlab'⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlj with h | rfl
  · exact h
  · exact absurd hlab' (no_protoAction_of_ku_label (registry.rule_mem_of_traces htr hj) hlab)

include htr hfu in
/-- `ltk_secrecy_logged` from `!Sk(A, k)` in a reachable state. -/
theorem sk_secrecy_logged {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {A k : Term}
    (hSk : GFact.ProtoFact Fact.Sk [A, k] ∈ state) {j : Nat} (hj : j < dt.length)
    (hlab : GAction.KU k ∈ (dt[j]'hj).label) : CorruptBefore dt A j := by
  obtain ⟨n, rfl, hreg⟩ := sk_registered htr hpre hSk
  exact ltk_secrecy_logged htr hfu hreg hj hlab

end Secrecy

/-! ## Sessions: whose keys a session holds

`Alice_init` and `Bob_init` read the session's own key from `!Sk` and the peer's from `!Pubk`;
both are registrations (`sk_registered`, `pubk_registered`), and the session state carries
them unchanged. -/

section Sessions

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- `Setup_Alice(rid, A, B, skA, skB)` is made only by `Alice_init`, from `!Sk(A, skA)` and
`!Pubk(B, pk(skB))`: `skA` is registered for `A`, `skB` for `B`. -/
theorem setupAlice_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r a b ka kb : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [r, a, b, ka, kb] ∈ state) :
    (∃ n, ka = .fresh n ∧ Registered dt a n) ∧ (∃ n, kb = .fresh n ∧ Registered dt b n) := by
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
        .metaVar ⟨4⟩])).producer htr hpre hmem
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
  obtain ⟨_, hav, hbv, hkav, hkbv⟩ := hconcl
  have ea : N ((dt[p]'hp).valuation ⟨1⟩) = a := by rw [← hav]; simpa using hna
  have eb : N ((dt[p]'hp).valuation ⟨3⟩) = b := by rw [← hbv]; simpa using hnb
  have eka : N ((dt[p]'hp).valuation ⟨2⟩) = ka := by rw [← hkav]; simpa using hnka
  have ekb : N ((dt[p]'hp).valuation ⟨4⟩) = kb := by rw [← hkbv]; simpa using hnkb
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [N ((dt[p]'hp).valuation ⟨1⟩), N ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [htheory]
  have hPkPrem : GFact.ProtoFact Fact.Pubk
      [N ((dt[p]'hp).valuation ⟨3⟩), .func Fun.pk [N ((dt[p]'hp).valuation ⟨4⟩)]] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [htheory, norm_pk]
  rw [ea, eka] at hSkPrem
  rw [eb, ekb] at hPkPrem
  exact ⟨sk_registered htr hpre0 hSkPrem, pubk_registered htr hpre0 hPkPrem⟩

include htr in
/-- `St_Alice_1(rid, A, B, skA, skB, x)` is made only by `Alice_send`, from
`Setup_Alice(rid, A, B, skA, skB)`: `skA` is registered for `A`, `skB` for `B`. -/
theorem stAlice1_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) :
    (∃ n, ka = .fresh n ∧ Registered dt a n) ∧ (∃ n, kb = .fresh n ∧ Registered dt b n) := by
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
        .metaVar ⟨5⟩])).producer htr hpre hmem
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
  · obtain ⟨hrv, hav, hbv, hkav, hkbv, _⟩ := hSt
    have hSetup : GFact.ProtoFact Fact.Setup_Alice
        [N ((dt[p]'hp).valuation ⟨0⟩), N ((dt[p]'hp).valuation ⟨1⟩),
         N ((dt[p]'hp).valuation ⟨2⟩), N ((dt[p]'hp).valuation ⟨3⟩),
         N ((dt[p]'hp).valuation ⟨4⟩)] ∈ s0 := by
      apply hprem
      rw [GStep.mem_premise, hrule]
      refine ⟨.ProtoFact Fact.Setup_Alice
        [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩], ?_, ?_⟩
      · simp [Alice_send, Alice_sendRule]
      · simp [htheory]
    have ea : N ((dt[p]'hp).valuation ⟨1⟩) = a := by rw [← hav]; simpa using hna
    have eb : N ((dt[p]'hp).valuation ⟨2⟩) = b := by rw [← hbv]; simpa using hnb
    have eka : N ((dt[p]'hp).valuation ⟨3⟩) = ka := by rw [← hkav]; simpa using hnka
    have ekb : N ((dt[p]'hp).valuation ⟨4⟩) = kb := by rw [← hkbv]; simpa using hnkb
    rw [ea, eb, eka, ekb] at hSetup
    exact setupAlice_registered htr hpre0 hSetup
  · simp at hOut

include htr in
/-- `Setup_Bob(rid, B, A, skB, skA)` is made only by `Bob_init`, from `!Sk(B, skB)` and
`!Pubk(A, pk(skA))`: `skB` is registered for `B`, `skA` for `A`. -/
theorem setupBob_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r b a kb ka : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [r, b, a, kb, ka] ∈ state) :
    (∃ n, kb = .fresh n ∧ Registered dt b n) ∧ (∃ n, ka = .fresh n ∧ Registered dt a n) := by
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
        .metaVar ⟨4⟩])).producer htr hpre hmem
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
  obtain ⟨_, hbv, hav, hkbv, hkav⟩ := hconcl
  have eb : N ((dt[p]'hp).valuation ⟨1⟩) = b := by rw [← hbv]; simpa using hnb
  have ea : N ((dt[p]'hp).valuation ⟨3⟩) = a := by rw [← hav]; simpa using hna
  have ekb : N ((dt[p]'hp).valuation ⟨2⟩) = kb := by rw [← hkbv]; simpa using hnkb
  have eka : N ((dt[p]'hp).valuation ⟨4⟩) = ka := by rw [← hkav]; simpa using hnka
  have hSkPrem : GFact.ProtoFact Fact.Sk
      [N ((dt[p]'hp).valuation ⟨1⟩), N ((dt[p]'hp).valuation ⟨2⟩)] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [htheory]
  have hPkPrem : GFact.ProtoFact Fact.Pubk
      [N ((dt[p]'hp).valuation ⟨3⟩), .func Fun.pk [N ((dt[p]'hp).valuation ⟨4⟩)]] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [htheory, norm_pk]
  rw [eb, ekb] at hSkPrem
  rw [ea, eka] at hPkPrem
  exact ⟨sk_registered htr hpre0 hSkPrem, pubk_registered htr hpre0 hPkPrem⟩

include htr in
/-- `St_Bob_1(rid, B, A, skB, skA, y, X)` is made only by `Bob_recvAndSend`, from
`Setup_Bob(rid, B, A, skB, skA)`: `skB` is registered for `B`, `skA` for `A`. -/
theorem stBob1_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r b a kb ka y x : Term}
    (h : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ state) :
    (∃ n, kb = .fresh n ∧ Registered dt b n) ∧ (∃ n, ka = .fresh n ∧ Registered dt a n) := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hnb, hna, hnkb, hnka, hny, hnx⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩]).evalT registry.theory
        (valOf [r, b, a, kb, ka, y, x]) ∈ state := by
    simpa [valOf, hnr, hnb, hna, hnkb, hnka, hny, hnx] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩])).rules =
      [Bob_recvAndSend] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp only [Bob_recvAndSend, Bob_recvAndSendRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and, valOf] at hconcl
  rcases hconcl with hSt | hOut
  · obtain ⟨hrv, hbv, hav, hkbv, hkav, _⟩ := hSt
    have hSetup : GFact.ProtoFact Fact.Setup_Bob
        [N ((dt[p]'hp).valuation ⟨0⟩), N ((dt[p]'hp).valuation ⟨1⟩),
         N ((dt[p]'hp).valuation ⟨2⟩), N ((dt[p]'hp).valuation ⟨3⟩),
         N ((dt[p]'hp).valuation ⟨4⟩)] ∈ s0 := by
      apply hprem
      rw [GStep.mem_premise, hrule]
      refine ⟨.ProtoFact Fact.Setup_Bob
        [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩], ?_, ?_⟩
      · simp [Bob_recvAndSend, Bob_recvAndSendRule]
      · simp [htheory]
    have eb : N ((dt[p]'hp).valuation ⟨1⟩) = b := by rw [← hbv]; simpa using hnb
    have ea : N ((dt[p]'hp).valuation ⟨2⟩) = a := by rw [← hav]; simpa using hna
    have ekb : N ((dt[p]'hp).valuation ⟨3⟩) = kb := by rw [← hkbv]; simpa using hnkb
    have eka : N ((dt[p]'hp).valuation ⟨4⟩) = ka := by rw [← hkav]; simpa using hnka
    rw [eb, ea, ekb, eka] at hSetup
    exact setupBob_registered htr hpre0 hSetup
  · simp at hOut

end Sessions

/-! ## The forms the agreement lemmas consume

A session's peer key is the peer's registered key, so the attacker knows it only after the
peer was corrupted.  Stated on the session state, and at the two receiving steps whose
`In(sign(…, sk))` premise the agreement lemmas analyse: `Alice_recvAndSend` (`B ?2`,
`skB ?4`) and `Bob_recv` (`A ?2`, `skA ?4`). -/

section Agreement

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique)

include htr hfu in
/-- **Alice's peer key.**  In Alice's session `St_Alice_1(rid, A, B, skA, skB, x)`, if the
attacker knows `skB` after `p` steps, then `Corrupt(B)` was logged before `p`. -/
theorem alice_peer_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p kb) : CorruptBefore dt b p := by
  obtain ⟨-, n, rfl, hreg⟩ := stAlice1_registered htr hpre h
  exact ltk_secrecy htr hfu hreg hK

include htr hfu in
/-- **Alice's own key.**  In Alice's session, if the attacker knows `skA` after `p` steps,
then `Corrupt(A)` was logged before `p`. -/
theorem alice_own_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p ka) : CorruptBefore dt a p := by
  obtain ⟨⟨n, rfl, hreg⟩, -⟩ := stAlice1_registered htr hpre h
  exact ltk_secrecy htr hfu hreg hK

include htr hfu in
/-- **Bob's peer key.**  In Bob's session `St_Bob_1(rid, B, A, skB, skA, y, X)`, if the
attacker knows `skA` after `p` steps, then `Corrupt(A)` was logged before `p`. -/
theorem bob_peer_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r b a kb ka y x : Term}
    (h : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p ka) : CorruptBefore dt a p := by
  obtain ⟨-, n, rfl, hreg⟩ := stBob1_registered htr hpre h
  exact ltk_secrecy htr hfu hreg hK

include htr hfu in
/-- **Bob's own key.**  In Bob's session, if the attacker knows `skB` after `p` steps, then
`Corrupt(B)` was logged before `p`. -/
theorem bob_own_secrecy {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state) {r b a kb ka y x : Term}
    (h : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ state) {p : Nat}
    (hK : KnownAt registry dt p kb) : CorruptBefore dt b p := by
  obtain ⟨⟨n, rfl, hreg⟩, -⟩ := stBob1_registered htr hpre h
  exact ltk_secrecy htr hfu hreg hK

include htr hfu in
/-- **At `Alice_recvAndSend`.**  If the step at `i` fires `Alice_recvAndSend` and the attacker
knows its `skB` (`?4`) after `p` steps, then `Corrupt(B)` (`B` is `?2`) was logged before
`p`. -/
theorem alice_recvAndSend_peer_secrecy {i : Nat} (hi : i < dt.length)
    (hrule : (dt[i]'hi).lawfulRule = Alice_recvAndSend) {p : Nat}
    (hK : KnownAt registry dt p (N ((dt[i]'hi).valuation ⟨4⟩))) :
    CorruptBefore dt (N ((dt[i]'hi).valuation ⟨2⟩)) p := by
  obtain ⟨s0, _, hpre0, htrans⟩ := htr.choose_spec.decompose hi
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hSt : GFact.ProtoFact Fact.St_Alice_1
      [N ((dt[i]'hi).valuation ⟨0⟩), N ((dt[i]'hi).valuation ⟨1⟩),
       N ((dt[i]'hi).valuation ⟨2⟩), N ((dt[i]'hi).valuation ⟨3⟩),
       N ((dt[i]'hi).valuation ⟨4⟩), N ((dt[i]'hi).valuation ⟨5⟩)] ∈ s0 := by
    apply htrans.premise_avail
    rw [GStep.mem_premise, hrule]
    exact ⟨_, List.mem_cons_self, by simp [hth]⟩
  exact alice_peer_secrecy htr hfu hpre0 hSt hK

include htr hfu in
/-- **At `Bob_recv`.**  If the step at `i` fires `Bob_recv` and the attacker knows its `skA`
(`?4`) after `p` steps, then `Corrupt(A)` (`A` is `?2`) was logged before `p`. -/
theorem bob_recv_peer_secrecy {i : Nat} (hi : i < dt.length)
    (hrule : (dt[i]'hi).lawfulRule = Bob_recv) {p : Nat}
    (hK : KnownAt registry dt p (N ((dt[i]'hi).valuation ⟨4⟩))) :
    CorruptBefore dt (N ((dt[i]'hi).valuation ⟨2⟩)) p := by
  obtain ⟨s0, _, hpre0, htrans⟩ := htr.choose_spec.decompose hi
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hSt : GFact.ProtoFact Fact.St_Bob_1
      [N ((dt[i]'hi).valuation ⟨0⟩), N ((dt[i]'hi).valuation ⟨1⟩),
       N ((dt[i]'hi).valuation ⟨2⟩), N ((dt[i]'hi).valuation ⟨3⟩),
       N ((dt[i]'hi).valuation ⟨4⟩), N ((dt[i]'hi).valuation ⟨5⟩),
       N ((dt[i]'hi).valuation ⟨6⟩)] ∈ s0 := by
    apply htrans.premise_avail
    rw [GStep.mem_premise, hrule]
    exact ⟨_, List.mem_cons_self, by simp [hth]⟩
  exact bob_peer_secrecy htr hfu hpre0 hSt hK

end Agreement

end TamaleanDHExample.KeySecrecy
