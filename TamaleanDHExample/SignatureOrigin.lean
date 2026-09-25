import TamaleanDHExample.Types
import TamaleanDHExample.KeyAlgebra

/-!
# Signature origin for both roles, over Tamarin's full Diffie–Hellman theory

The authentication lemmas of `dh.spthy` rest on one fact about the model's signatures: a
signature under an honest key can only have been *made* by the honest role that signs such
messages, unless the attacker holds the key.  This file proves that fact for `Model.lean`'s
base registry (`DH.baseRegistry`: the model's rules over Tamarin's full DH group — AC `mult`,
`inv`, `one`, `DH_neutral`, Lankford's thirteen rules — together with the model's six
destructor equations, i.e. every equation except the ground verify equation), and derives
from it the four agreement lemmas of `dh.spthy` **conditionally on one hypothesis**,
long-term-key secrecy (`LtkSecrecy`).

## Signature origin

* **(1) initiator's input** (`alice_input_origin`): if the attacker knows, after `p` steps, any
  term containing `sign(format('0', B, A, X, Y), k)`, then a `Bob_recvAndSend` step `r < p`
  output exactly that signature — so it logged `OUT_BOB(format('0', B, A, X, Y))` and
  `Running('I','R', <A, B, X^y>)` with its own fresh `y` and its received `X`
  (`bob_step_facts`) — or `KU(k)` was logged before `p`;
* **(2) responder's input** (`bob_input_origin`): the same for
  `sign(format('1', A, B, Y, X), k)` and an `Alice_recvAndSend` step (which logged
  `Running('R','I', …)`, `alice_step_running`).

Both are instances of one invariant, generic in the signature `sign(m, k)`
(`sig_invariant`), proved by `KnowledgeInvariant.knowledge_induction` with the term
predicate `sign(m, k) ⊑ T` and the goal "an honest protocol step output exactly
`sign(m, k)` before `p`, or `KU(k)` was logged before `p`" — the structure of `Types.lean`'s
invariant with a signature as the target.  Its cases:

* **construction** at an argument-wise head: the signature is the constructed term — the
  step consumed `KU(k)`, logged earlier (`ku_logged`) — or sits in an argument (induction);
  at a DH head it sits in an argument: **`theory_head_closure`** (the alien law,
  `sign` being foreign to DH), used through `case_theory_head`, which is verbatim the case
  the planned KD-side theory rule adds to `knowledge_induction`;
* **deconstruction**: every destructor projects a direct argument of an argument-wise carrier;
* **atoms**: no signature inside;
* **network receipt** of a protocol `Out`: the output *is* the signature (the goal's honest
  disjunct), or the signature sits in a part of the output the sender itself received
  (induction), or in an atom or an honest DH share (impossible).  Only `Alice_recvAndSend`
  and `Bob_recvAndSend` output signatures, with tags `'1'` and `'0'`, which is how (1) and
  (2) name the sender (`sender_tag0`, `sender_tag1`).

## At the commits

`alice_commit_origin` / `bob_commit_origin`: at a committing step, the message received
(its `In(sign(…))` premise, attacker knowledge before the step by `in_ku`) was sent by the
peer role — and then, by `KeyAlgebra.alice_commit_data_eq_bob_running_data` /
`bob_commit_data_eq_alice_running_data`, the peer logged `Running` with **exactly** the
committing role's `<A, B, key>` — or `KU(peer key)` was logged before the commit.  Whose key
the peer key is: `stAlice1_registered` / `stBob1_registered` (the session state descends from
`!Pubk(B, pk(skB))`, made only by `Register_key`).

## The agreement lemmas, conditional on `LtkSecrecy`

`LtkSecrecy`: a registered key `~n` of agent `a` logged as `KU(~n)` means `Corrupt(a)` was
logged.  Given it, `KU(peer key)` yields the `Corrupt` disjunct, and the rest is proved here:

* `niAgreementInit_of_ltkSecrecy : LtkSecrecy → Properties.niAgreementInit`, and
  `niAgreementResp_of_ltkSecrecy`;
* `iAgreementInit_of_ltkSecrecy`, `iAgreementResp_of_ltkSecrecy` — injectivity: two sessions
  of one role committing on one key used the same multiset of fresh exponents
  (`KeyAlgebra.alice_keys_inj`/`bob_keys_inj`); if the role's own exponents coincide, both
  sessions consumed the one session state that exponent's unique `Fr` allowed to be produced
  (`stAlice1_produced_le_one`, `linearCollision`), otherwise one `Fr` was consumed by an
  `Alice_send` and a `Bob_recvAndSend` step (`fresh_consumed_unique`) — impossible
  (`alice_commit_unique`, `bob_commit_unique`).

All four are exactly the `Properties` statements (modulo all of `dh.spthy`'s equations).
They are transported from the checker's reading over the base model `DH.baseRegistry` by
`Modulo.holds_of_base`.  `LtkSecrecy` is what
`KeySecrecy.lean` proves: with its `Registered dt a n` (literally `Registered dt a (.fresh n)`
here), `fun _ htr hfu _ _ hreg _ hj hKU => let ⟨c, hc, _, hl⟩ :=
KeySecrecy.ltk_secrecy_logged htr hfu hreg hj hKU; ⟨c, hc, hl⟩` discharges it; the knowledge
form `LtkSecrecyKnown` (`KeySecrecy.ltk_secrecy`) implies it by `ltkSecrecy_of_known`.
-/

namespace TamaleanDHExample.SignatureOrigin

open TamaleanCore TamaleanCore.KnowledgeInvariant
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory
open TamaleanDHExample.Types (registry_standard registry_split norm_argwise alien_subterm
  fun_cases axiom_carrier rhs_sub_carrier stAlice1_key_fresh setupBob_facts)

private abbrev Term := protocolSig.GTerm

/-- The registry's normalizer. -/
local notation "N" => registry.theory.normTerm

/-- The base theory: Tamarin's DH group, before the model's destructors are layered on. -/
abbrev dhBase : RTheory protocolSig.toGTermSignature :=
  TamaleanTheories.DHGroup.rtheory theorySymbols

/-- A signature `sign(m, k)`. -/
abbrev signT (m k : Term) : Term := .func Fun.sign [m, k]

/-! ## The DH-collapse case, factored -/

/-- `sign` is foreign to the DH theory. -/
theorem signT_alien {m k : Term} :
    ∀ g bs, signT m k = .func g bs → dhBase.isOpaque g = true := by
  intro g bs h
  simp only [signT, GTerm.func.injEq] at h
  obtain ⟨rfl, -⟩ := h
  decide

/-- **Theory-head closure.**  At a symbol `f` of the DH theory, a signature inside the normal
form `N(f(args))` sits inside the normal form of some argument: the normal form of a
DH-headed term is built from the arguments' normal forms by the group's own operations, which
never create a foreign-headed subterm (`Types.alien_subterm`, i.e.
`KnowledgeInvariant.withDestructors_alien_subterm`).  The one place the invariant meets the
DH collapse rules. -/
theorem theory_head_closure {m k : Term} {f : Fun} (hf : dhBase.isOpaque f = false)
    (args : List Term) (h : (signT m k).IsSubterm (N (.func f args))) :
    ∃ a ∈ args, (signT m k).IsSubterm (N a) :=
  alien_subterm hf args h signT_alien

/-! ## The invariant -/

/-- A protocol step before `p` sent exactly `S`. -/
def SentBefore (dt : GDetailedTrace protocolSig) (S : Term) (p : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, r < p ∧ (dt[r]'hr).lawfulRule ∈ protocolRules ∧
    GFact.Out S ∈ (dt[r]'hr).conclusion

/-- `KU(k)` was logged before `p`. -/
def KeyBefore (dt : GDetailedTrace protocolSig) (k : Term) (p : Nat) : Prop :=
  ∃ j, ∃ hj : j < dt.length, j < p ∧ GAction.KU k ∈ (dt[j]'hj).label

/-- What the invariant concludes at `p`: the signature was sent by an honest step before
`p`, or its key was logged as `KU` before `p`.  Monotone in `p`. -/
def Goal (dt : GDetailedTrace protocolSig) (m k : Term) (p : Nat) : Prop :=
  SentBefore dt (signT m k) p ∨ KeyBefore dt k p

theorem Goal.mono {dt : GDetailedTrace protocolSig} {m k : Term} :
    ∀ p p', p ≤ p' → Goal dt m k p → Goal dt m k p' := by
  rintro p p' hle (⟨r, hr, hrp, h⟩ | ⟨j, hj, hjp, h⟩)
  · exact .inl ⟨r, hr, Nat.lt_of_lt_of_le hrp hle, h⟩
  · exact .inr ⟨j, hj, Nat.lt_of_lt_of_le hjp hle, h⟩

/-- A signature is an application, so it is a subterm of no atom. -/
theorem sign_not_sub_atom {m k t : Term} (ht : t.IsConst ∨ t.IsFresh) :
    ¬ (signT m k).IsSubterm t := by
  intro h
  have heq := eq_of_isSubterm_atom h ht
  rw [← heq] at ht
  rcases ht with ht | ht <;> exact ht

section Cases

variable {dt : GDetailedTrace protocolSig} {m k : Term}

/-- Shorthand for the induction hypothesis. -/
abbrev BelowS (dt : GDetailedTrace protocolSig) (m k : Term) (p : Nat) : Prop :=
  Below registry dt (fun T => (signT m k).IsSubterm T) (Goal dt m k) p

/-- `pub` and `gen_fresh` conclude atoms. -/
theorem case_atom : ∀ p q (hq : q < dt.length), q < p → ∀ T,
    (signT m k).IsSubterm T → (T.IsConst ∨ T.IsFresh) →
    GAction.KU T ∈ (dt[q]'hq).label → Goal dt m k p := by
  intro p q hq hqp T hsub hT _
  exact absurd hsub (sign_not_sub_atom hT)

/-- **A DH-headed conclusion with every argument known.**  If the attacker concluded a fact
about `N(f(as))` at a DH symbol `f` from knowledge (`KU` or `KD`) of every argument after
`q < p` steps, a signature inside the conclusion sits inside an argument
(`theory_head_closure`), which hands the invariant back.  This is the construction case at DH
heads (`case_ctor`), and — verbatim — the case the planned KD-side theory rule
`[KD xᵢ, KU xⱼ (j ≠ i)] → [KD f(x₁, …, xₙ)]` adds to `knowledge_induction` (its
`hkdTheory` hands over "every argument was known after `q` steps"):

    fun _ below _ _ hqp f hf _ as _ _ _ _ hknown hsub =>
      case_theory_head below hqp (dh_of_mem hf) as hknown hsub

where `dh_of_mem : f ∈ builtinSymbols → dhBase.isOpaque f = false` is `by decide` per
symbol. -/
theorem case_theory_head {p q : Nat} (below : BelowS dt m k p) (hqp : q < p) {f : Fun}
    (hop : dhBase.isOpaque f = false) (as : List Term)
    (hknown : ∀ c ∈ as, KnownAt registry dt q (N c))
    (hsub : (signT m k).IsSubterm (N (.func f as))) : Goal dt m k p := by
  obtain ⟨c, hc, hsub'⟩ := theory_head_closure hop as hsub
  exact below q hqp _ hsub' (hknown c hc)

/-- **Construction.**  At an argument-wise head the signature is the constructed term — then
its key was consumed as `KU`, logged earlier — or sits in an argument.  At a DH head it sits
in an argument (`case_theory_head`). -/
theorem case_ctor : ∀ p, BelowS dt m k p → ∀ q (hq : q < dt.length), q < p →
    ∀ (f : Fun) (as : List Term), protocolSig.isDestructor f = false →
    (∀ c ∈ as, KUAt registry dt q (N c)) →
    GAction.KU (N (.func f as)) ∈ (dt[q]'hq).label →
    (signT m k).IsSubterm (N (.func f as)) → Goal dt m k p := by
  intro p below q hq hqp f as hnd hargs _ hsub
  rcases fun_cases f hnd with hop | hop
  · rw [norm_argwise hop] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
    · simp only [signT, GTerm.func.injEq] at heq
      obtain ⟨-, hargsEq⟩ := heq
      have hk : k ∈ as.map N := by rw [← hargsEq]; simp
      obtain ⟨c, hc, hck⟩ := List.mem_map.mp hk
      have hKU := hargs c hc
      rw [hck] at hKU
      obtain ⟨j, hj, hjq, hlab⟩ := ku_logged registry_split hKU
      exact .inr ⟨j, hj, Nat.lt_trans hjq hqp, hlab⟩
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact below q hqp _ hsub' (.inl (hargs c' hc'))
  · exact case_theory_head below hqp hop as (fun c hc => .inl (hargs c hc)) hsub

/-- **Deconstruction.**  The signature sits in the carrier, known earlier. -/
theorem case_kd : ∀ p, BelowS dt m k p → ∀ q (hq : q < dt.length), q < p →
    ∀ ax ∈ axioms, (dt[q]'hq).lawfulRule = AttackerRules.kdApply protocolSig ax →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = true →
      KDAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    (∀ c ∈ ax.rule.args, ax.rule.rhs.occursIn c = false →
      KUAt registry dt q (N (c.eval (dt[q]'hq).valuation))) →
    (signT m k).IsSubterm (N (ax.rule.rhs.eval (dt[q]'hq).valuation)) →
    Goal dt m k p := by
  intro p below q hq hqp ax hax _ hcar _ hsub
  obtain ⟨h, ps, hmem, hocc, hop, hrhs⟩ := axiom_carrier ax hax
  exact below q hqp _ (hsub.trans (rhs_sub_carrier hop hrhs _)) (.inr (hcar _ hmem hocc))

/-- **Theory deconstruction** (`d_exp` and friends).  All arguments were known, and at a DH
head the signature sits in one of them — `case_theory_head`, as for construction at a DH head. -/
theorem case_kdTheory : ∀ p, BelowS dt m k p → ∀ q, q < dt.length → q < p →
    ∀ f ∈ builtinSymbols, protocolSig.isDestructor f = false →
    ∀ (as : List Term) (i : Nat) (hi : i < as.length),
    KDAt registry dt q (N (as[i]'hi)) →
    (∀ j (hj : j < as.length), j ≠ i → KUAt registry dt q (N (as[j]'hj))) →
    (∀ c ∈ as, KnownAt registry dt q (N c)) →
    (signT m k).IsSubterm (N (.func f as)) → Goal dt m k p := by
  intro p below q _ hqp f hf _ as _ _ _ _ hknown hsub
  have hop : dhBase.isOpaque f = false := by
    simp only [builtinSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  exact case_theory_head below hqp hop as hknown hsub

end Cases

/-! ### Network receipt of a protocol output -/

section Out

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt) {m k : Term}

private theorem norm_pk (a : Term) : N (.func Fun.pk [a]) = .func Fun.pk [N a] := rfl

include htr in
/-- **Network receipt.**  Either the output *is* the signature (an honest sender), or the
signature sits strictly inside it — in a part the sender itself received (induction), or in
an atom or a DH share (impossible). -/
theorem case_out : ∀ p, BelowS dt m k p → ∀ r (hr : r < dt.length), r < p →
    (dt[r]'hr).lawfulRule ∈ protocolRules → (dt[r]'hr).sideConditionsHold →
    (∃ s, GSteps registry initialState (dt.take r) s ∧ ∀ f ∈ (dt[r]'hr).premise, f ∈ s) →
    ∀ T, GFact.Out T ∈ (dt[r]'hr).conclusion → (signT m k).IsSubterm T →
    Goal dt m k p := by
  intro p below r hr hrp hmem hside ⟨s, hpre, hprem⟩ T hOut hsub
  by_cases hST : signT m k = T
  · subst hST
    exact .inl ⟨r, hr, hrp, hmem, hOut⟩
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
    · simp [signT] at heq
    · simp only [List.mem_singleton] at hc
      subst hc
      exact absurd hsub1 (sign_not_sub_atom (.inr hfr))
  · -- Corrupt_Ltk: `Out(~k)`
    rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    exact absurd hsub (sign_not_sub_atom (.inr hfr))
  · -- Alice_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · -- Alice_send: `Out('g'^~x)`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [hOut] at hsub
    obtain ⟨c, hc, hsub1⟩ := theory_head_closure (f := Fun.exp) (by decide) _ hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hsub1 (sign_not_sub_atom (.inl trivial))
    · exact absurd hsub1 (sign_not_sub_atom (.inr hfr))
  · -- Alice_recvAndSend: `Out(sign(format('1', A, B, Y, 'g'^x), skA))`
    rw [GStep.conclusion, h] at hOut
    simp [Alice_recvAndSend, Alice_recvAndSendRule, hth] at hOut
    set ρ := (dt[r]'hr).valuation with hρ
    -- the step's own input, known before
    have hIn : GFact.In (.func Fun.sign [.func Fun.format [.const "0", N (ρ ⟨2⟩), N (ρ ⟨1⟩),
        N (.func Fun.exp [.const "g", ρ ⟨5⟩]), N (ρ ⟨6⟩)], N (ρ ⟨4⟩)]) ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      simp [hth, hρ]
    obtain ⟨j, hjr, hKU⟩ := in_ku registry_split htr hpre hIn
    have hknown := below j (Nat.lt_trans hjr hrp)
    -- the long-term key is fresh
    have hSt : GFact.ProtoFact Fact.St_Alice_1 [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩), N (ρ ⟨3⟩),
        N (ρ ⟨4⟩), N (ρ ⟨5⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hρ]
    have hkey := stAlice1_key_fresh htr hpre hSt
    -- anything in `A`, `B`, `Y`, `'g'^x` is in the input
    have hinput : ∀ c ∈ [N (ρ ⟨1⟩), N (ρ ⟨2⟩), N (ρ ⟨6⟩),
        N (.func Fun.exp [.const "g", ρ ⟨5⟩])],
        (signT m k).IsSubterm c → Goal dt m k p := by
      intro c hc hsubc
      refine hknown _ (hsubc.trans ?_) (.inl hKU)
      refine .func (List.mem_cons_self) (.func ?_ (.refl c))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      tauto
    rw [hOut] at hsub hST
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · exact absurd heq hST
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · simp [signT] at heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hsub2 (sign_not_sub_atom (.inl trivial))
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
          · exact hinput _ (by simp) hsub2
      · exact absurd hsub1 (sign_not_sub_atom (.inr hkey))
  · -- Bob_init: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · -- Bob_recvAndSend: `Out(sign(format('0', B, A, X, 'g'^~y), skB))`
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recvAndSend, Bob_recvAndSendRule, hth] at hOut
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
    -- the session's names are public, its key fresh
    have hSetup : GFact.ProtoFact Fact.Setup_Bob [N (ρ ⟨0⟩), N (ρ ⟨1⟩), N (ρ ⟨2⟩),
        N (ρ ⟨3⟩), N (ρ ⟨4⟩)] ∈ s := by
      apply hprem
      rw [GStep.mem_premise, h]
      refine ⟨_, List.mem_cons_self, ?_⟩
      simp [hth, hρ]
    obtain ⟨hbc, hac, hkey⟩ := setupBob_facts htr hpre hSetup
    rw [hOut] at hsub hST
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub1⟩
    · exact absurd heq hST
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rcases isSubterm_func_cases hsub1 with heq | ⟨c', hc', hsub2⟩
        · simp [signT] at heq
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
          rcases hc' with rfl | rfl | rfl | rfl | rfl
          · exact absurd hsub2 (sign_not_sub_atom (.inl trivial))
          · exact absurd hsub2 (sign_not_sub_atom (.inl hbc))
          · exact absurd hsub2 (sign_not_sub_atom (.inl hac))
          · exact below j (Nat.lt_trans hjr hrp) _ hsub2 (.inl hKU)
          · obtain ⟨c'', hc'', hsub3⟩ :=
              theory_head_closure (f := Fun.exp) (by decide) _ hsub2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc''
            rcases hc'' with rfl | rfl
            · exact absurd hsub3 (sign_not_sub_atom (.inl trivial))
            · exact absurd hsub3 (sign_not_sub_atom (.inr hfr))
      · exact absurd hsub1 (sign_not_sub_atom (.inr hkey))
  · -- Bob_recv: no output
    rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

end Out

/-! ## The invariant, assembled -/

/-- **Signature origin, generic.**  Whatever the attacker knows that contains a signature
`sign(m, k)`: either an honest protocol step sent exactly that signature earlier, or `KU(k)`
was logged earlier. -/
theorem sig_invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    (m k : Term) :
    ∀ p T, (signT m k).IsSubterm T → KnownAt registry dt p T → Goal dt m k p :=
  knowledge_induction registry_standard registry_split htr _ _ Goal.mono case_atom
    case_ctor (case_out htr) case_kd case_kdTheory

/-! ## Who sends a tagged signature -/

/-- A five-field wire message with a constant tag. -/
abbrev fmtT (tag : String) (a₁ a₂ a₃ a₄ : Term) : Term :=
  .func Fun.format [.const tag, a₁, a₂, a₃, a₄]

section Senders

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- The side conditions of a step of a valid trace hold. -/
theorem side_of_trace {r : Nat} (hr : r < dt.length) : (dt[r]'hr).sideConditionsHold := by
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨_, _, _, ht⟩ := hsteps.decompose hr
  exact ht.side

include htr in
/-- **The sender of a tag-`'0'` signature.**  A protocol step that output
`sign(format('0', …), k)` is a `Bob_recvAndSend` step, and the signature is exactly the one
that step builds (`KeyAlgebra.bobOut`). -/
theorem sender_tag0 {r : Nat} (hr : r < dt.length)
    (hmem : (dt[r]'hr).lawfulRule ∈ protocolRules) {b a x y k : Term}
    (hOut : GFact.Out (signT (fmtT "0" b a x y) k) ∈ (dt[r]'hr).conclusion) :
    (dt[r]'hr).lawfulRule = Bob_recvAndSend ∧
      N (KeyAlgebra.bobOut (dt[r]'hr).valuation) = signT (fmtT "0" b a x y) k := by
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hside := side_of_trace htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · rw [GStep.conclusion, h] at hOut
    simp [Register_key, Register_keyRule, hth, norm_pk] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [← hOut] at hfr
    exact absurd hfr id
  · rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    have hsub : (signT (fmtT "0" b a x y) k).IsSubterm
        (N (.func Fun.exp [.const "g", (dt[r]'hr).valuation ⟨5⟩])) := by
      rw [← hOut]; exact .refl _
    obtain ⟨c, hc, hsub1⟩ := theory_head_closure (f := Fun.exp) (by decide) _ hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hsub1 (sign_not_sub_atom (.inl trivial))
    · exact absurd hsub1 (sign_not_sub_atom (.inr hfr))
  · rw [GStep.conclusion, h] at hOut
    simp [Alice_recvAndSend, Alice_recvAndSendRule, hth] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · refine ⟨h, ?_⟩
    have hc : (dt[r]'hr).conclusion = ↑(Bob_recvAndSendRule.conclusions.map
        (·.evalT registry.theory (dt[r]'hr).valuation)) := by
      rw [GStep.conclusion, h, hth]; rfl
    rw [hc, KeyAlgebra.bob_recvAndSend_conclusions] at hOut
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hOut
    rcases hOut with hOut | hOut
    · cases hOut
    · exact (GFact.Out.inj hOut).symm
  · rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

include htr in
/-- **The sender of a tag-`'1'` signature.**  A protocol step that output
`sign(format('1', …), k)` is an `Alice_recvAndSend` step, and the signature is exactly the
one that step builds (`KeyAlgebra.aliceOut`). -/
theorem sender_tag1 {r : Nat} (hr : r < dt.length)
    (hmem : (dt[r]'hr).lawfulRule ∈ protocolRules) {a b y x k : Term}
    (hOut : GFact.Out (signT (fmtT "1" a b y x) k) ∈ (dt[r]'hr).conclusion) :
    (dt[r]'hr).lawfulRule = Alice_recvAndSend ∧
      N (KeyAlgebra.aliceOut (dt[r]'hr).valuation) = signT (fmtT "1" a b y x) k := by
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hside := side_of_trace htr hr
  have hsc : ∀ c ∈ (dt[r]'hr).lawfulRule.rule.sideConditions,
      c.evalT registry.theory (dt[r]'hr).valuation := by
    intro c hc; have := hside c hc; rwa [hth] at this
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · rw [GStep.conclusion, h] at hOut
    simp [Register_key, Register_keyRule, hth, norm_pk] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Corrupt_Ltk, Corrupt_LtkRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨1⟩)) (by rw [h]; simp [Corrupt_Ltk, Corrupt_LtkRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    rw [← hOut] at hfr
    exact absurd hfr id
  · rw [GStep.conclusion, h] at hOut
    simp [Alice_init, Alice_initRule] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Alice_send, Alice_sendRule, hth] at hOut
    have hfr := hsc (.isFresh (.metaVar ⟨5⟩)) (by rw [h]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar] at hfr
    have hsub : (signT (fmtT "1" a b y x) k).IsSubterm
        (N (.func Fun.exp [.const "g", (dt[r]'hr).valuation ⟨5⟩])) := by
      rw [← hOut]; exact .refl _
    obtain ⟨c, hc, hsub1⟩ := theory_head_closure (f := Fun.exp) (by decide) _ hsub
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hsub1 (sign_not_sub_atom (.inl trivial))
    · exact absurd hsub1 (sign_not_sub_atom (.inr hfr))
  · refine ⟨h, ?_⟩
    have hc : (dt[r]'hr).conclusion = ↑(Alice_recvAndSendRule.conclusions.map
        (·.evalT registry.theory (dt[r]'hr).valuation)) := by
      rw [GStep.conclusion, h, hth]; rfl
    rw [hc, KeyAlgebra.alice_recvAndSend_conclusions] at hOut
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hOut
    rcases hOut with hOut | hOut
    · cases hOut
    · exact (GFact.Out.inj hOut).symm
  · rw [GStep.conclusion, h] at hOut
    simp [Bob_init, Bob_initRule] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Bob_recvAndSend, Bob_recvAndSendRule, hth] at hOut
  · rw [GStep.conclusion, h] at hOut
    simp [Bob_recv, Bob_recvRule] at hOut

end Senders

/-! ## Signature origin for both roles -/

section Roles

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- **(1) Signature origin, initiator's input.**  If the attacker knows, after `p` steps, any
term containing `sign(format('0', B, A, X, Y), k)`, then a `Bob_recvAndSend` step `r < p`
output exactly that signature, or `KU(k)` was logged before `p`. -/
theorem alice_input_origin (b a x y k : Term) :
    ∀ p T, (signT (fmtT "0" b a x y) k).IsSubterm T → KnownAt registry dt p T →
      (∃ r, ∃ hr : r < dt.length, r < p ∧ (dt[r]'hr).lawfulRule = Bob_recvAndSend ∧
        N (KeyAlgebra.bobOut (dt[r]'hr).valuation) = signT (fmtT "0" b a x y) k) ∨
      KeyBefore dt k p := by
  intro p T hsub hK
  rcases sig_invariant htr _ _ p T hsub hK with ⟨r, hr, hrp, hmem, hOut⟩ | hkey
  · exact .inl ⟨r, hr, hrp, sender_tag0 htr hr hmem hOut⟩
  · exact .inr hkey

include htr in
/-- **(2) Signature origin, responder's input.**  If the attacker knows, after `p` steps, any
term containing `sign(format('1', A, B, Y, X), k)`, then an `Alice_recvAndSend` step `r < p`
output exactly that signature, or `KU(k)` was logged before `p`. -/
theorem bob_input_origin (a b y x k : Term) :
    ∀ p T, (signT (fmtT "1" a b y x) k).IsSubterm T → KnownAt registry dt p T →
      (∃ r, ∃ hr : r < dt.length, r < p ∧ (dt[r]'hr).lawfulRule = Alice_recvAndSend ∧
        N (KeyAlgebra.aliceOut (dt[r]'hr).valuation) = signT (fmtT "1" a b y x) k) ∨
      KeyBefore dt k p := by
  intro p T hsub hK
  rcases sig_invariant htr _ _ p T hsub hK with ⟨r, hr, hrp, hmem, hOut⟩ | hkey
  · exact .inl ⟨r, hr, hrp, sender_tag1 htr hr hmem hOut⟩
  · exact .inr hkey

/-- The label of a step firing a known rule, at the registry's theory. -/
private theorem label_of {r : Nat} (hr : r < dt.length) {R : GLawfulProtocolRule protocolSig}
    (h : (dt[r]'hr).lawfulRule = R) (hth : (dt[r]'hr).theory = registry.theory) :
    (dt[r]'hr).label = ↑(R.rule.actions.map (·.evalT registry.theory (dt[r]'hr).valuation)) := by
  rw [GStep.label, h, hth]

/-- The premises of a step firing a known rule, at the registry's theory. -/
private theorem premise_of {r : Nat} (hr : r < dt.length) {R : GLawfulProtocolRule protocolSig}
    (h : (dt[r]'hr).lawfulRule = R) (hth : (dt[r]'hr).theory = registry.theory) :
    (dt[r]'hr).premise =
      ↑(R.rule.premises.map (·.evalT registry.theory (dt[r]'hr).valuation)) := by
  rw [GStep.premise, h, hth]

include htr in
/-- **What an honest responder step logs and uses.**  A `Bob_recvAndSend` step at valuation
`τ` logged `OUT_BOB(format('0', B, A, X, 'g'^y))` and `Running('I','R', <A, B, X^y>)`; its
exponent `y` is a fresh name; its input `X` was attacker knowledge before it. -/
theorem bob_step_facts {r : Nat} (hr : r < dt.length)
    (h : (dt[r]'hr).lawfulRule = Bob_recvAndSend) :
    GAction.ProtoAction Action.OUT_BOB
        [.func Fun.format [.const "0", N ((dt[r]'hr).valuation ⟨1⟩),
          N ((dt[r]'hr).valuation ⟨2⟩), N ((dt[r]'hr).valuation ⟨6⟩),
          N (KeyAlgebra.expT KeyAlgebra.gT ((dt[r]'hr).valuation ⟨5⟩))]] ∈ (dt[r]'hr).label ∧
      GAction.ProtoAction Action.Running [.const "I", .const "R",
        .func Fun.pair [N ((dt[r]'hr).valuation ⟨2⟩), .func Fun.pair [N ((dt[r]'hr).valuation ⟨1⟩),
          N (KeyAlgebra.expT ((dt[r]'hr).valuation ⟨6⟩) ((dt[r]'hr).valuation ⟨5⟩))]]] ∈
        (dt[r]'hr).label ∧
      (N ((dt[r]'hr).valuation ⟨5⟩)).IsFresh ∧
      ∃ j, j < r ∧ KUAt registry dt j (N ((dt[r]'hr).valuation ⟨6⟩)) := by
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hlab := label_of hr h hth
  have hB : Bob_recvAndSend.rule = Bob_recvAndSendRule := rfl
  rw [hB, KeyAlgebra.bob_recvAndSend_actions] at hlab
  refine ⟨by rw [hlab]; simp, by rw [hlab]; simp, ?_, ?_⟩
  · have hfr := side_of_trace htr hr (.isFresh (.metaVar ⟨5⟩)) (by
      rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
    simpa [GTermCondition.evalT, GTermPattern.eval_metaVar, hth] using hfr
  · obtain ⟨_, hsteps⟩ := id htr
    obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose hr
    have hIn : GFact.In (N ((dt[r]'hr).valuation ⟨6⟩)) ∈ s₁ := by
      apply ht.premise_avail
      rw [GStep.mem_premise, h]
      refine ⟨.In (.metaVar ⟨6⟩), by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
      simp [hth]
    exact in_ku registry_split htr hpre hIn

include htr in
/-- **What an honest initiator step logs.**  An `Alice_recvAndSend` step at valuation `τ`
logged `Running('R','I', <A, B, Y^x>)`. -/
theorem alice_step_running {r : Nat} (hr : r < dt.length)
    (h : (dt[r]'hr).lawfulRule = Alice_recvAndSend) :
    GAction.ProtoAction Action.Running [.const "R", .const "I",
        .func Fun.pair [N ((dt[r]'hr).valuation ⟨1⟩), .func Fun.pair [N ((dt[r]'hr).valuation ⟨2⟩),
          N (KeyAlgebra.expT ((dt[r]'hr).valuation ⟨6⟩) ((dt[r]'hr).valuation ⟨5⟩))]]] ∈
        (dt[r]'hr).label := by
  have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
  have hlab := label_of hr h hth
  have hA : Alice_recvAndSend.rule = Alice_recvAndSendRule := rfl
  rw [hA, KeyAlgebra.alice_recvAndSend_actions] at hlab
  rw [hlab]; simp

include htr in
/-- **At the initiator's commit.**  Let step `i` fire `Alice_recvAndSend` at valuation `τa`.
Either a `Bob_recvAndSend` step `r < i` sent exactly the message Alice received — and then
Bob logged `Running('I','R', <A, B, key>)` with Alice's own `A`, `B` and key — or
`KU(skB)` was logged before `i`. -/
theorem alice_commit_origin {i : Nat} (hi : i < dt.length)
    (h : (dt[i]'hi).lawfulRule = Alice_recvAndSend) :
    (∃ r, ∃ hr : r < dt.length, r < i ∧ (dt[r]'hr).lawfulRule = Bob_recvAndSend ∧
      N (KeyAlgebra.aliceIn (dt[i]'hi).valuation) =
        N (KeyAlgebra.bobOut (dt[r]'hr).valuation) ∧
      GAction.ProtoAction Action.Running [.const "I", .const "R",
        .func Fun.pair [N ((dt[i]'hi).valuation ⟨1⟩), .func Fun.pair [N ((dt[i]'hi).valuation ⟨2⟩),
          N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩))]]] ∈
        (dt[r]'hr).label) ∨
    KeyBefore dt (N ((dt[i]'hi).valuation ⟨4⟩)) i := by
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose hi
  have hIn : GFact.In (N (KeyAlgebra.aliceIn (dt[i]'hi).valuation)) ∈ s₁ := by
    apply ht.premise_avail
    have hp := premise_of hi h hth
    have hA : Alice_recvAndSend.rule = Alice_recvAndSendRule := rfl
    rw [hA, KeyAlgebra.alice_recvAndSend_premises] at hp
    rw [hp]; simp
  obtain ⟨j, hji, hKU⟩ := in_ku registry_split htr hpre hIn
  have hS : N (KeyAlgebra.aliceIn (dt[i]'hi).valuation) =
      signT (fmtT "0" (N ((dt[i]'hi).valuation ⟨2⟩)) (N ((dt[i]'hi).valuation ⟨1⟩))
        (N (KeyAlgebra.expT KeyAlgebra.gT ((dt[i]'hi).valuation ⟨5⟩)))
        (N ((dt[i]'hi).valuation ⟨6⟩))) (N ((dt[i]'hi).valuation ⟨4⟩)) := rfl
  rw [hS] at hKU
  rcases alice_input_origin htr _ _ _ _ _ j _ (.refl _) (.inl hKU) with
    ⟨r, hr, hrj, hbob, hmsg⟩ | ⟨k, hk, hkj, hl⟩
  · have hmsg' := hS.trans hmsg.symm
    refine .inl ⟨r, hr, Nat.lt_trans hrj hji, hbob, hmsg', ?_⟩
    rw [KeyAlgebra.alice_commit_data_eq_bob_running_data hmsg']
    exact (bob_step_facts htr hr hbob).2.1
  · exact .inr ⟨k, hk, Nat.lt_trans hkj hji, hl⟩

include htr in
/-- **At the responder's commit.**  Let step `i` fire `Bob_recv` at valuation `τb`.  Either
an `Alice_recvAndSend` step `r < i` sent exactly the message Bob received — and then Alice
logged `Running('R','I', <A, B, key>)` with Bob's own `A`, `B` and key — or `KU(skA)` was
logged before `i`. -/
theorem bob_commit_origin {i : Nat} (hi : i < dt.length)
    (h : (dt[i]'hi).lawfulRule = Bob_recv) :
    (∃ r, ∃ hr : r < dt.length, r < i ∧ (dt[r]'hr).lawfulRule = Alice_recvAndSend ∧
      N (KeyAlgebra.bobIn (dt[i]'hi).valuation) =
        N (KeyAlgebra.aliceOut (dt[r]'hr).valuation) ∧
      GAction.ProtoAction Action.Running [.const "R", .const "I",
        .func Fun.pair [N ((dt[i]'hi).valuation ⟨2⟩), .func Fun.pair [N ((dt[i]'hi).valuation ⟨1⟩),
          N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩))]]] ∈
        (dt[r]'hr).label) ∨
    KeyBefore dt (N ((dt[i]'hi).valuation ⟨4⟩)) i := by
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose hi
  have hIn : GFact.In (N (KeyAlgebra.bobIn (dt[i]'hi).valuation)) ∈ s₁ := by
    apply ht.premise_avail
    have hp := premise_of hi h hth
    have hB : Bob_recv.rule = Bob_recvRule := rfl
    rw [hB, KeyAlgebra.bob_recv_premises] at hp
    rw [hp]; simp
  obtain ⟨j, hji, hKU⟩ := in_ku registry_split htr hpre hIn
  have hS : N (KeyAlgebra.bobIn (dt[i]'hi).valuation) =
      signT (fmtT "1" (N ((dt[i]'hi).valuation ⟨2⟩)) (N ((dt[i]'hi).valuation ⟨1⟩))
        (N (KeyAlgebra.expT KeyAlgebra.gT ((dt[i]'hi).valuation ⟨5⟩)))
        (N ((dt[i]'hi).valuation ⟨6⟩))) (N ((dt[i]'hi).valuation ⟨4⟩)) := rfl
  rw [hS] at hKU
  rcases bob_input_origin htr _ _ _ _ _ j _ (.refl _) (.inl hKU) with
    ⟨r, hr, hrj, halice, hmsg⟩ | ⟨k, hk, hkj, hl⟩
  · have hmsg' := hS.trans hmsg.symm
    refine .inl ⟨r, hr, Nat.lt_trans hrj hji, halice, hmsg', ?_⟩
    rw [KeyAlgebra.bob_commit_data_eq_alice_running_data hmsg']
    exact alice_step_running htr hr halice
  · exact .inr ⟨k, hk, Nat.lt_trans hkj hji, hl⟩

end Roles

/-! ## Whose key it is: registration provenance -/

/-- `k` was registered for agent `a`: a `Register_key` step (`~skA ?0`, `$A ?1`) put
`!Sk(a, k)` and `!Pubk(a, pk(k))` into the state. -/
def Registered (dt : GDetailedTrace protocolSig) (a k : Term) : Prop :=
  ∃ r0, ∃ hr0 : r0 < dt.length, (dt[r0]'hr0).lawfulRule = Register_key ∧
    N ((dt[r0]'hr0).valuation ⟨1⟩) = a ∧ N ((dt[r0]'hr0).valuation ⟨0⟩) = k

/-- A term valuation given by a list of values. -/
private def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

section Provenance

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- `!Pubk(A, q)` is registered only by `Register_key`: `q = pk(k)` for the key `k` that step
registered for `A`. -/
theorem pubk_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a q : Term} (h : GFact.ProtoFact Fact.Pubk [a, q] ∈ state) :
    ∃ k, q = .func Fun.pk [k] ∧ Registered dt a k := by
  have hnorm := Types.normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hna, hnq⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT registry.theory (valOf [a, q]) ∈ state := by
    simpa [valOf, hna, hnq] using h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer htr hpre hmem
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
    obtain ⟨hA, hQ⟩ := hPubk
    refine ⟨N ((dt[p]'hp).valuation ⟨0⟩), ?_, p, hp, hrule, ?_, rfl⟩
    · simpa [valOf, hnq, norm_pk] using hQ
    · simpa [valOf, hna] using hA.symm
  · simp at hOut

include htr in
/-- `Setup_Alice(rid, A, B, skA, skB)` is made only by `Alice_init`, from
`!Pubk(B, pk(skB))`: the peer's key `skB` was registered for the peer `B`. -/
theorem setupAlice_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [r, a, b, ka, kb] ∈ state) : Registered dt b kb := by
  have hnorm := Types.normFact_of_mem hpre h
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
  obtain ⟨_, _, hbv, _, hkbv⟩ := hconcl
  have hPubkPrem : GFact.ProtoFact Fact.Pubk
      [N ((dt[p]'hp).valuation ⟨3⟩), N (.func Fun.pk [(dt[p]'hp).valuation ⟨4⟩])] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Alice_init, Alice_initRule]
    · simp [htheory]
  obtain ⟨k, hk, hreg⟩ := pubk_registered htr hpre0 hPubkPrem
  rw [norm_pk] at hk
  simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at hk
  rw [← hk] at hreg
  simp only [List.getD_cons_succ, List.getD_cons_zero, hnb, hnkb] at hbv hkbv
  rw [← hbv, ← hkbv] at hreg
  exact hreg

include htr in
/-- `St_Alice_1(rid, A, B, skA, skB, x)` is made only by `Alice_send`, from
`Setup_Alice(rid, A, B, skA, skB)`: the peer's key was registered for the peer. -/
theorem stAlice1_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) :
    Registered dt b kb := by
  have hnorm := Types.normFact_of_mem hpre h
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
  · obtain ⟨h0, h1, h2, h3, h4, _⟩ := hSt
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
    have := setupAlice_registered htr hpre0 hSetup
    simp only [List.getD_cons_succ, List.getD_cons_zero, hnb, hnkb] at h2 h4
    rwa [← h2, ← h4] at this
  · simp at hOut

include htr in
/-- `Setup_Bob(rid, B, A, skB, skA)` is made only by `Bob_init`, from
`!Pubk(A, pk(skA))`: the peer's key `skA` was registered for the peer `A`. -/
theorem setupBob_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r b a kb ka : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [r, b, a, kb, ka] ∈ state) : Registered dt a ka := by
  have hnorm := Types.normFact_of_mem hpre h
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
  obtain ⟨_, _, hav, _, hkav⟩ := hconcl
  have hPubkPrem : GFact.ProtoFact Fact.Pubk
      [N ((dt[p]'hp).valuation ⟨3⟩), N (.func Fun.pk [(dt[p]'hp).valuation ⟨4⟩])] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    refine ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]], ?_, ?_⟩
    · simp [Bob_init, Bob_initRule]
    · simp [htheory]
  obtain ⟨k, hk, hreg⟩ := pubk_registered htr hpre0 hPubkPrem
  rw [norm_pk] at hk
  simp only [GTerm.func.injEq, List.cons.injEq, and_true, true_and] at hk
  rw [← hk] at hreg
  simp only [List.getD_cons_succ, List.getD_cons_zero, hna, hnka] at hav hkav
  rw [← hav, ← hkav] at hreg
  exact hreg

include htr in
/-- `St_Bob_1(rid, B, A, skB, skA, y, X)` is made only by `Bob_recvAndSend`, from
`Setup_Bob(rid, B, A, skB, skA)`: the peer's key was registered for the peer. -/
theorem stBob1_registered {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r b a kb ka y x : Term}
    (h : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ state) :
    Registered dt a ka := by
  have hnorm := Types.normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hnb, hna, hnkb, hnka, hny, hnx⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩]).evalT registry.theory (valOf [r, b, a, kb, ka, y, x]) ∈
        state := by
    simpa [valOf, hnr, hna, hnb, hnka, hnkb, hny, hnx] using h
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
  · obtain ⟨h0, h1, h2, h3, h4, _⟩ := hSt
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
    have := setupBob_registered htr hpre0 hSetup
    simp only [List.getD_cons_succ, List.getD_cons_zero, hna, hnka] at h2 h4
    rwa [← h2, ← h4] at this
  · simp at hOut

end Provenance

/-! ## Session exponents are fresh, and consumed once -/

/-- The registry produces `Fr` facts only through `fr`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

theorem alice_send_ne_bob_recvAndSend : Alice_send ≠ Bob_recvAndSend := fun h => by
  have := congrArg (fun R => R.rule.name) h
  simp [Alice_send, Alice_sendRule, Bob_recvAndSend, Bob_recvAndSendRule] at this

section Exponents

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

include htr in
/-- **Alice's session state**: `St_Alice_1(rid, A, B, skA, skB, x)` in a reachable state was
concluded by an `Alice_send` step, which consumed `Fr(x)`; `x` is a fresh name. -/
theorem stAlice1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r a b ka kb x : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ state) :
    ∃ p, ∃ hp : p < dt.length, (dt[p]'hp).lawfulRule = Alice_send ∧
      GFact.Fr x ∈ filterLinear (dt[p]'hp).premise ∧
      GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ (dt[p]'hp).conclusion ∧
      ∃ n, x = .fresh n := by
  have hnorm := Types.normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hna, hnb, hnka, hnkb, hnx⟩ := hnorm
  have hev : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩]).evalT registry.theory (valOf [r, a, b, ka, kb, x]) =
      GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] := by
    simp [valOf, hnr, hna, hnb, hnka, hnkb, hnx]
  have hmem : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩]).evalT registry.theory (valOf [r, a, b, ka, kb, x]) ∈ state := by
    rw [hev]; exact h
  obtain ⟨p, hp, _hpi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [hev] at hconcl
  refine ⟨p, hp, hrule, ?_, hconcl, ?_⟩
  · have hcons := consumes_of_premise htr hp (k := 5) (by
      rw [hrule]; simp [Alice_send, Alice_sendRule])
    have hc := hconcl
    rw [GStep.conclusion, hrule] at hc
    simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
      htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq,
      and_true, true_and] at hc
    rcases hc with ⟨_, _, _, _, _, hx⟩ | hOut
    · rwa [← hx] at hcons
    · simp at hOut
  · have hfr := side_of_trace htr hp (.isFresh (.metaVar ⟨5⟩)) (by
      rw [hrule]; simp [Alice_send, Alice_sendRule])
    simp only [GTermCondition.evalT, GTermPattern.eval_metaVar, htheory] at hfr
    have hc := hconcl
    rw [GStep.conclusion, hrule] at hc
    simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil,
      Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
      htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq,
      and_true, true_and] at hc
    rcases hc with ⟨_, _, _, _, _, hx⟩ | hOut
    · rw [← hx] at hfr
      clear hx hnx hev hmem h hconcl
      cases x with
      | fresh n => exact ⟨n, rfl⟩
      | const _ => exact absurd hfr id
      | func _ _ => exact absurd hfr id
    · simp at hOut

include htr in
/-- **Bob's session state**: `St_Bob_1(rid, B, A, skB, skA, y, X)` in a reachable state was
concluded by a `Bob_recvAndSend` step, which consumed `Fr(y)`; `y` is a fresh name. -/
theorem stBob1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {r b a kb ka y x : Term}
    (h : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ state) :
    ∃ q, ∃ hq : q < dt.length, (dt[q]'hq).lawfulRule = Bob_recvAndSend ∧
      GFact.Fr y ∈ filterLinear (dt[q]'hq).premise ∧
      GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈ (dt[q]'hq).conclusion ∧
      ∃ n, y = .fresh n := by
  have hnorm := Types.normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true,
    true_and] at hnorm
  obtain ⟨hnr, hnb, hna, hnkb, hnka, hny, hnx⟩ := hnorm
  have hev : (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩]).evalT registry.theory (valOf [r, b, a, kb, ka, y, x]) =
      GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] := by
    simp [valOf, hnr, hna, hnb, hnka, hnkb, hny, hnx]
  have hmem : (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩]).evalT registry.theory (valOf [r, b, a, kb, ka, y, x]) ∈
        state := by
    rw [hev]; exact h
  obtain ⟨q, hq, _hqi, hrule, hconcl, _hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩])).producer htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩])).rules =
        [Bob_recvAndSend] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[q]'hq).theory = registry.theory := registry.step_theory htr hq
  rw [hev] at hconcl
  have hc := hconcl
  rw [GStep.conclusion, hrule] at hc
  simp only [Bob_recvAndSend, Bob_recvAndSendRule, List.map_cons, List.map_nil,
    Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    htheory, GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, List.cons.injEq,
    and_true, true_and] at hc
  rcases hc with ⟨_, _, _, _, _, hy, _⟩ | hOut
  · refine ⟨q, hq, hrule, ?_, hconcl, ?_⟩
    · have hcons := consumes_of_premise htr hq (k := 5) (by
        rw [hrule]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      rwa [← hy] at hcons
    · have hfr := side_of_trace htr hq (.isFresh (.metaVar ⟨5⟩)) (by
        rw [hrule]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      simp only [GTermCondition.evalT, GTermPattern.eval_metaVar, htheory] at hfr
      rw [← hy] at hfr
      clear hy hny hev hmem h hconcl
      cases y with
      | fresh n => exact ⟨n, rfl⟩
      | const _ => exact absurd hfr id
      | func _ _ => exact absurd hfr id
  · simp at hOut

/-- A multiset built from a two-element list whose second element is not `f` holds at most
one linear copy of `f`. -/
private theorem count_filterLinear_pair_le {f g h : GFact protocolSig} (hne : h ≠ f) :
    Multiset.count f (filterLinear (↑[g, h] : Multiset (GFact protocolSig))) ≤ 1 := by
  refine le_trans (Multiset.count_le_of_le _ (Multiset.filter_le _ _)) ?_
  rw [Multiset.coe_count]
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  split_ifs <;> simp_all

variable (hfu : dt.FreshUnique)

include htr hfu in
/-- **Alice's session state is produced at most once**: its `x` is consumed from a unique
`Fr(x)`, and each `Alice_send` step concludes one `St_Alice_1`. -/
theorem stAlice1_produced_le_one {r a b ka kb x : Term}
    (hnr : N r = r) (hna : N a = a) (hnb : N b = b) (hnka : N ka = ka) (hnkb : N kb = kb)
    (hnx : N x = x) :
    dt.produced (GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x]) ≤ 1 := by
  have hFr := produced_Fr_le_one frFromFresh htr hfu x
  have hcF := registry.consumed_le_produced htr (GFact.Fr x)
  refine le_trans (dt.produced_le_consumed_of_cover ?_) (le_trans hcF hFr)
  intro ra hra
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hra
  by_cases h0 : (dt[k]'hk).linProduces
      (GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x]) = 0
  · omega
  have hmemC : GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] ∈ (dt[k]'hk).conclusion :=
    (Multiset.mem_filter.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero h0))).1
  have hev : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩]).evalT registry.theory (valOf [r, a, b, ka, kb, x]) =
      GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x] := by
    simp [valOf, hnr, hna, hnb, hnka, hnkb, hnx]
  have hrule := (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).complete htr hk (qv := valOf [r, a, b, ka, kb, x])
        (by rw [hev]; exact hmemC)
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have hth : (dt[k]'hk).theory = registry.theory := registry.step_theory htr hk
  have hC : (dt[k]'hk).conclusion =
      ↑[GFact.ProtoFact Fact.St_Alice_1 [N ((dt[k]'hk).valuation ⟨0⟩),
          N ((dt[k]'hk).valuation ⟨1⟩), N ((dt[k]'hk).valuation ⟨2⟩),
          N ((dt[k]'hk).valuation ⟨3⟩), N ((dt[k]'hk).valuation ⟨4⟩),
          N ((dt[k]'hk).valuation ⟨5⟩)],
        GFact.Out (N (.func Fun.exp [.const "g", (dt[k]'hk).valuation ⟨5⟩]))] := by
    rw [GStep.conclusion, hrule, hth]
    simp [Alice_send, Alice_sendRule]
  have h1 : (dt[k]'hk).linProduces
      (GFact.ProtoFact Fact.St_Alice_1 [r, a, b, ka, kb, x]) ≤ 1 := by
    rw [GStep.linProduces, hC]
    exact count_filterLinear_pair_le (by simp)
  have hx : x = N ((dt[k]'hk).valuation ⟨5⟩) := by
    rw [hC] at hmemC
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hmemC
    rcases hmemC with ⟨_, _, _, _, _, hx⟩ | hOut
    · exact hx
    · simp at hOut
  have h2 : 1 ≤ (dt[k]'hk).linConsumes (GFact.Fr x) := by
    rw [GStep.linConsumes, hx]
    exact Multiset.count_pos.mpr (consumes_of_premise htr hk (k := 5) (by
      rw [hrule]; simp [Alice_send, Alice_sendRule]))
  omega

include htr hfu in
/-- **Bob's session state is produced at most once**: its `y` is consumed from a unique
`Fr(y)`, and each `Bob_recvAndSend` step concludes one `St_Bob_1`. -/
theorem stBob1_produced_le_one {r b a kb ka y x : Term}
    (hnr : N r = r) (hnb : N b = b) (hna : N a = a) (hnkb : N kb = kb) (hnka : N ka = ka)
    (hny : N y = y) (hnx : N x = x) :
    dt.produced (GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x]) ≤ 1 := by
  have hFr := produced_Fr_le_one frFromFresh htr hfu y
  have hcF := registry.consumed_le_produced htr (GFact.Fr y)
  refine le_trans (dt.produced_le_consumed_of_cover ?_) (le_trans hcF hFr)
  intro ra hra
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hra
  by_cases h0 : (dt[k]'hk).linProduces
      (GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x]) = 0
  · omega
  have hmemC : GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] ∈
      (dt[k]'hk).conclusion :=
    (Multiset.mem_filter.mp (Multiset.count_pos.mp (Nat.pos_of_ne_zero h0))).1
  have hev : (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩]).evalT registry.theory (valOf [r, b, a, kb, ka, y, x]) =
      GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x] := by
    simp [valOf, hnr, hna, hnb, hnka, hnkb, hny, hnx]
  have hrule := (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩, .metaVar ⟨6⟩])).complete htr hk (qv := valOf [r, b, a, kb, ka, y, x])
        (by rw [hev]; exact hmemC)
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Bob_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩, .metaVar ⟨6⟩])).rules =
        [Bob_recvAndSend] := by rfl
  rw [hrules, List.mem_singleton] at hrule
  have hth : (dt[k]'hk).theory = registry.theory := registry.step_theory htr hk
  have hC : (dt[k]'hk).conclusion =
      ↑[GFact.ProtoFact Fact.St_Bob_1 [N ((dt[k]'hk).valuation ⟨0⟩),
          N ((dt[k]'hk).valuation ⟨1⟩), N ((dt[k]'hk).valuation ⟨2⟩),
          N ((dt[k]'hk).valuation ⟨3⟩), N ((dt[k]'hk).valuation ⟨4⟩),
          N ((dt[k]'hk).valuation ⟨5⟩), N ((dt[k]'hk).valuation ⟨6⟩)],
        GFact.Out (N (KeyAlgebra.bobOut (dt[k]'hk).valuation))] := by
    have := KeyAlgebra.bob_recvAndSend_conclusions (dt[k]'hk).valuation
    rw [GStep.conclusion, hrule, hth]
    exact congrArg _ this
  have h1 : (dt[k]'hk).linProduces
      (GFact.ProtoFact Fact.St_Bob_1 [r, b, a, kb, ka, y, x]) ≤ 1 := by
    rw [GStep.linProduces, hC]
    exact count_filterLinear_pair_le (by simp)
  have hy : y = N ((dt[k]'hk).valuation ⟨5⟩) := by
    rw [hC] at hmemC
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
      GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hmemC
    rcases hmemC with ⟨_, _, _, _, _, hy, _⟩ | hOut
    · exact hy
    · simp at hOut
  have h2 : 1 ≤ (dt[k]'hk).linConsumes (GFact.Fr y) := by
    rw [GStep.linConsumes, hy]
    exact Multiset.count_pos.mpr (consumes_of_premise htr hk (k := 5) (by
      rw [hrule]; simp [Bob_recvAndSend, Bob_recvAndSendRule]))
  omega

include htr in
/-- An `Alice_send` step concludes exactly one `St_Alice_1` fact. -/
theorem alice_send_stAlice1 {p : Nat} (hp : p < dt.length)
    (h : (dt[p]'hp).lawfulRule = Alice_send) {l : List Term}
    (hl : GFact.ProtoFact Fact.St_Alice_1 l ∈ (dt[p]'hp).conclusion) :
    l = [N ((dt[p]'hp).valuation ⟨0⟩), N ((dt[p]'hp).valuation ⟨1⟩),
      N ((dt[p]'hp).valuation ⟨2⟩), N ((dt[p]'hp).valuation ⟨3⟩),
      N ((dt[p]'hp).valuation ⟨4⟩), N ((dt[p]'hp).valuation ⟨5⟩)] := by
  have hth : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, h, hth] at hl
  simp only [Alice_send, Alice_sendRule, List.map_cons, List.map_nil, Multiset.mem_coe,
    List.mem_cons, List.not_mem_nil, or_false, evalT_ProtoFact, evalT_Out,
    GTermPattern.eval_metaVar, GFact.ProtoFact.injEq, true_and] at hl
  rcases hl with hl | hOut
  · exact hl
  · simp at hOut

include htr in
/-- A `Bob_recvAndSend` step concludes exactly one `St_Bob_1` fact. -/
theorem bob_recvAndSend_stBob1 {q : Nat} (hq : q < dt.length)
    (h : (dt[q]'hq).lawfulRule = Bob_recvAndSend) {l : List Term}
    (hl : GFact.ProtoFact Fact.St_Bob_1 l ∈ (dt[q]'hq).conclusion) :
    l = [N ((dt[q]'hq).valuation ⟨0⟩), N ((dt[q]'hq).valuation ⟨1⟩),
      N ((dt[q]'hq).valuation ⟨2⟩), N ((dt[q]'hq).valuation ⟨3⟩),
      N ((dt[q]'hq).valuation ⟨4⟩), N ((dt[q]'hq).valuation ⟨5⟩),
      N ((dt[q]'hq).valuation ⟨6⟩)] := by
  have hth : (dt[q]'hq).theory = registry.theory := registry.step_theory htr hq
  have hc := KeyAlgebra.bob_recvAndSend_conclusions (dt[q]'hq).valuation
  have hC : (dt[q]'hq).conclusion = ↑(Bob_recvAndSendRule.conclusions.map
      (·.evalT registry.theory (dt[q]'hq).valuation)) := by
    rw [GStep.conclusion, h, hth]; rfl
  rw [hC, hc] at hl
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false,
    GFact.ProtoFact.injEq, true_and] at hl
  rcases hl with hl | hOut
  · exact hl
  · cases hOut

end Exponents

/-! ## Injectivity: one commit per key

Two sessions of one role that committed on one key, each on a message its honest peer sent,
used the same multiset of fresh exponents (`KeyAlgebra.alice_keys_inj`,
`KeyAlgebra.bob_keys_inj`).  Either the role's own exponents coincide — then both sessions
consumed the one session state that exponent's `Fr` allowed to be made, so they are one step
— or a fresh name was consumed by an honest step of *each* role, which `FreshUnique` rules
out. -/

section Injectivity

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
  (hfu : dt.FreshUnique)

include htr in
/-- The honest exponent of a responder step is a fresh name. -/
private theorem bob_y_fresh {r : Nat} (hr : r < dt.length)
    (hb : (dt[r]'hr).lawfulRule = Bob_recvAndSend) :
    ∃ n, N ((dt[r]'hr).valuation ⟨5⟩) = .fresh n := by
  have hfr := (bob_step_facts htr hr hb).2.2.1
  revert hfr
  cases N ((dt[r]'hr).valuation ⟨5⟩) with
  | fresh n => exact fun _ => ⟨n, rfl⟩
  | const _ => exact fun h => absurd h id
  | func _ _ => exact fun h => absurd h id

include htr in
/-- The session state an `Alice_recvAndSend` step consumes: available before it, and a linear
premise of it. -/
theorem alice_recvAndSend_state {c : Nat} (hc : c < dt.length)
    (hA : (dt[c]'hc).lawfulRule = Alice_recvAndSend) :
    ∃ s, GSteps registry initialState (dt.take c) s ∧
      GFact.ProtoFact Fact.St_Alice_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩)] ∈ s ∧
      GFact.ProtoFact Fact.St_Alice_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩)] ∈ filterLinear (dt[c]'hc).premise := by
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s, _, hpre, ht⟩ := hsteps.decompose hc
  have hth : (dt[c]'hc).theory = registry.theory := registry.step_theory htr hc
  have hmem : GFact.ProtoFact Fact.St_Alice_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩)] ∈ (dt[c]'hc).premise := by
    rw [premise_of hc hA hth]
    have hA' : Alice_recvAndSend.rule = Alice_recvAndSendRule := rfl
    rw [hA', KeyAlgebra.alice_recvAndSend_premises]
    simp
  exact ⟨s, hpre, ht.premise_avail _ hmem, Multiset.mem_filter.mpr ⟨hmem, rfl⟩⟩

include htr in
/-- The session state a `Bob_recv` step consumes: available before it, and a linear premise
of it. -/
theorem bob_recv_state {c : Nat} (hc : c < dt.length)
    (hB : (dt[c]'hc).lawfulRule = Bob_recv) :
    ∃ s, GSteps registry initialState (dt.take c) s ∧
      GFact.ProtoFact Fact.St_Bob_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩), N ((dt[c]'hc).valuation ⟨6⟩)] ∈ s ∧
      GFact.ProtoFact Fact.St_Bob_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩), N ((dt[c]'hc).valuation ⟨6⟩)] ∈
        filterLinear (dt[c]'hc).premise := by
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s, _, hpre, ht⟩ := hsteps.decompose hc
  have hth : (dt[c]'hc).theory = registry.theory := registry.step_theory htr hc
  have hmem : GFact.ProtoFact Fact.St_Bob_1 [N ((dt[c]'hc).valuation ⟨0⟩),
        N ((dt[c]'hc).valuation ⟨1⟩), N ((dt[c]'hc).valuation ⟨2⟩),
        N ((dt[c]'hc).valuation ⟨3⟩), N ((dt[c]'hc).valuation ⟨4⟩),
        N ((dt[c]'hc).valuation ⟨5⟩), N ((dt[c]'hc).valuation ⟨6⟩)] ∈
        (dt[c]'hc).premise := by
    rw [premise_of hc hB hth]
    have hB' : Bob_recv.rule = Bob_recvRule := rfl
    rw [hB', KeyAlgebra.bob_recv_premises]
    simp
  exact ⟨s, hpre, ht.premise_avail _ hmem, Multiset.mem_filter.mpr ⟨hmem, rfl⟩⟩

include htr hfu in
/-- **Initiator injectivity.**  Two `Alice_recvAndSend` steps `i`, `ii` whose received
messages were sent by `Bob_recvAndSend` steps `r`, `r'`, and which commit on the same key,
are the same step. -/
theorem alice_commit_unique {i ii : Nat} (hi : i < dt.length) (hii : ii < dt.length)
    (h : (dt[i]'hi).lawfulRule = Alice_recvAndSend)
    (h' : (dt[ii]'hii).lawfulRule = Alice_recvAndSend)
    {r r' : Nat} (hr : r < dt.length) (hr' : r' < dt.length)
    (hb : (dt[r]'hr).lawfulRule = Bob_recvAndSend)
    (hb' : (dt[r']'hr').lawfulRule = Bob_recvAndSend)
    (hmsg : N (KeyAlgebra.aliceIn (dt[i]'hi).valuation) =
      N (KeyAlgebra.bobOut (dt[r]'hr).valuation))
    (hmsg' : N (KeyAlgebra.aliceIn (dt[ii]'hii).valuation) =
      N (KeyAlgebra.bobOut (dt[r']'hr').valuation))
    (hk : N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩)) =
      N (KeyAlgebra.expT ((dt[ii]'hii).valuation ⟨6⟩) ((dt[ii]'hii).valuation ⟨5⟩))) :
    i = ii := by
  obtain ⟨s, hpre, hSt, hci⟩ := alice_recvAndSend_state htr hi h
  obtain ⟨s', hpre', hSt', hcii⟩ := alice_recvAndSend_state htr hii h'
  obtain ⟨p, hp, hpA, hpFr, hpC, a, ha⟩ := stAlice1_origin htr hpre hSt
  obtain ⟨p', hp', hpA', hpFr', hpC', a', ha'⟩ := stAlice1_origin htr hpre' hSt'
  obtain ⟨b, hbf⟩ := bob_y_fresh htr hr hb
  obtain ⟨b', hbf'⟩ := bob_y_fresh htr hr' hb'
  rcases KeyAlgebra.alice_keys_inj hmsg hmsg' ha hbf ha' hbf' hk with ⟨haa, -⟩ | ⟨hab, -⟩
  · -- the same initiator exponent: one `Alice_send`, one session state, one consumer
    subst haa
    rw [ha] at hpFr
    rw [ha'] at hpFr'
    have hpp : p = p' := fresh_consumed_unique frFromFresh htr hfu hp hp' hpFr hpFr'
    subst hpp
    have hl := alice_send_stAlice1 htr hp hpA hpC
    have hl' := alice_send_stAlice1 htr hp hpA hpC'
    rw [← hl'] at hl
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hl
    rw [e0, e1, e2, e3, e4, e5] at hci
    refine registry.linearCollision htr ?_ hi hii hci hcii
    exact stAlice1_produced_le_one htr hfu (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _)
  · -- the initiator's exponent is a responder's: one `Fr`, two consumers of different rules
    rw [ha] at hpFr
    have hcons := consumes_of_premise htr hr' (k := 5) (by
      rw [hb']; simp [Bob_recvAndSend, Bob_recvAndSendRule])
    rw [hbf', ← hab] at hcons
    have := fresh_consumed_unique frFromFresh htr hfu hp hr' hpFr hcons
    subst this
    exact absurd (hpA.symm.trans hb') alice_send_ne_bob_recvAndSend

include htr hfu in
/-- **Responder injectivity.**  Two `Bob_recv` steps `i`, `ii` whose received messages were
sent by `Alice_recvAndSend` steps `r`, `r'`, and which commit on the same key, are the same
step. -/
theorem bob_commit_unique {i ii : Nat} (hi : i < dt.length) (hii : ii < dt.length)
    (h : (dt[i]'hi).lawfulRule = Bob_recv) (h' : (dt[ii]'hii).lawfulRule = Bob_recv)
    {r r' : Nat} (hr : r < dt.length) (hr' : r' < dt.length)
    (ha : (dt[r]'hr).lawfulRule = Alice_recvAndSend)
    (ha' : (dt[r']'hr').lawfulRule = Alice_recvAndSend)
    (hmsg : N (KeyAlgebra.bobIn (dt[i]'hi).valuation) =
      N (KeyAlgebra.aliceOut (dt[r]'hr).valuation))
    (hmsg' : N (KeyAlgebra.bobIn (dt[ii]'hii).valuation) =
      N (KeyAlgebra.aliceOut (dt[r']'hr').valuation))
    (hk : N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩)) =
      N (KeyAlgebra.expT ((dt[ii]'hii).valuation ⟨6⟩) ((dt[ii]'hii).valuation ⟨5⟩))) :
    i = ii := by
  -- Bob's sessions: the exponent `y` of each, and the `Bob_recvAndSend` that consumed its `Fr`
  obtain ⟨s, hpre, hSt, hci⟩ := bob_recv_state htr hi h
  obtain ⟨s', hpre', hSt', hcii⟩ := bob_recv_state htr hii h'
  obtain ⟨q, hq, hqB, hqFr, hqC, b, hb⟩ := stBob1_origin htr hpre hSt
  obtain ⟨q', hq', hqB', hqFr', hqC', b', hb'⟩ := stBob1_origin htr hpre' hSt'
  -- Alice's sessions (the senders): the exponent `x` of each, and its `Alice_send`
  obtain ⟨sa, hprea, hSta, -⟩ := alice_recvAndSend_state htr hr ha
  obtain ⟨sa', hprea', hSta', -⟩ := alice_recvAndSend_state htr hr' ha'
  obtain ⟨p, hp, hpA, hpFr, -, a, hax⟩ := stAlice1_origin htr hprea hSta
  obtain ⟨p', hp', hpA', hpFr', -, a', hax'⟩ := stAlice1_origin htr hprea' hSta'
  rcases KeyAlgebra.bob_keys_inj hmsg hmsg' hax hb hax' hb' hk with ⟨hbb, -⟩ | ⟨hba, -⟩
  · -- the same responder exponent: one `Bob_recvAndSend`, one session state, one consumer
    subst hbb
    rw [hb] at hqFr
    rw [hb'] at hqFr'
    have hqq : q = q' := fresh_consumed_unique frFromFresh htr hfu hq hq' hqFr hqFr'
    subst hqq
    have hl := bob_recvAndSend_stBob1 htr hq hqB hqC
    have hl' := bob_recvAndSend_stBob1 htr hq hqB hqC'
    rw [← hl'] at hl
    simp only [List.cons.injEq, and_true] at hl
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := hl
    rw [e0, e1, e2, e3, e4, e5, e6] at hci
    refine registry.linearCollision htr ?_ hi hii hci hcii
    exact stBob1_produced_le_one htr hfu (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (registry.theory.normTerm_idempotent _)
      (registry.theory.normTerm_idempotent _) (registry.theory.normTerm_idempotent _)
  · -- the responder's exponent is an initiator's: one `Fr`, two consumers of different rules
    rw [hb] at hqFr
    rw [hax', ← hba] at hpFr'
    have := fresh_consumed_unique frFromFresh htr hfu hq hp' hqFr hpFr'
    subst this
    exact absurd (hpA'.symm.trans hqB) alice_send_ne_bob_recvAndSend

end Injectivity

/-! ## The one hypothesis: long-term-key secrecy -/

/-- **A registered key is a fresh name** (the side condition `isFresh(~skA)` of
`Register_key`). -/
theorem registered_fresh {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {a k : Term} (hreg : Registered dt a k) : ∃ n, k = .fresh n := by
  obtain ⟨r0, hr0, h, -, hk⟩ := hreg
  have hth : (dt[r0]'hr0).theory = registry.theory := registry.step_theory htr hr0
  have hfr := side_of_trace htr hr0 (.isFresh (.metaVar ⟨0⟩)) (by
    rw [h]; simp [Register_key, Register_keyRule])
  simp only [GTermCondition.evalT, GTermPattern.eval_metaVar, hth, hk] at hfr
  cases k with
  | fresh n => exact ⟨n, rfl⟩
  | const _ => exact absurd hfr id
  | func _ _ => exact absurd hfr id

/-- **Long-term-key secrecy** — the single fact the agreement theorems below take as a
hypothesis: in every valid trace, if `Register_key` registered the fresh name `~n` for agent
`a` and `KU(~n)` is logged at some step, then `Corrupt(a)` is logged at some step.

It is true of the model — `!Sk(a, ~n)` is made only by `Register_key`, `~n` is consumed from a
unique `Fr` fact, only `Corrupt_Ltk` outputs a long-term key, and no honest output exposes one
— and it is exactly what the key-secrecy development proves: with `KeySecrecy.lean`'s
`Registered dt a n` (the same `∃`-statement as `Registered dt a (.fresh n)` here),
`KeySecrecy.ltk_secrecy_logged htr hfu hreg hj hKU` yields `Corrupt(a)` logged before the `KU`
step, which is stronger than what is required.  The knowledge form `LtkSecrecyKnown`
(`KeySecrecy.ltk_secrecy`) implies it too (`ltkSecrecy_of_known`). -/
def LtkSecrecy : Prop :=
  ∀ dt : GDetailedTrace protocolSig, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ (a : Term) (n : Nat), Registered dt a (.fresh n) →
    ∀ j (hj : j < dt.length), GAction.KU (.fresh n) ∈ (dt[j]'hj).label →
    ∃ c, ∃ hc : c < dt.length, GAction.ProtoAction Action.Corrupt [a] ∈ (dt[c]'hc).label

/-- `LtkSecrecy` at a registered key given as a term. -/
theorem LtkSecrecy.apply (hsec : LtkSecrecy) {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) {a k : Term}
    (hreg : Registered dt a k) {j : Nat} (hj : j < dt.length)
    (hKU : GAction.KU k ∈ (dt[j]'hj).label) :
    ∃ c, ∃ hc : c < dt.length, GAction.ProtoAction Action.Corrupt [a] ∈ (dt[c]'hc).label := by
  obtain ⟨n, rfl⟩ := registered_fresh htr hreg
  exact hsec dt htr hfu a n hreg j hj hKU

/-! ### A logged `KU` is available knowledge

So `LtkSecrecy` follows from a key-secrecy statement phrased over *available* attacker
knowledge (`KUAt`) instead of logged `KU` actions (`ltkSecrecy_of_known`). -/

/-- A step's conclusions are in its post-state (as `GTransition.conclusion_mem` in
`LineageCheck`, which this file does not import). -/
private theorem transition_conclusion_mem {s s' : GState protocolSig} {ra : GStep protocolSig}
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

/-- A rule that concludes exactly what it logs as `KU`. -/
private theorem ku_conclusion_of_label {step : GStep protocolSig}
    {pat : protocolSig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Term}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  rw [GStep.label, hA] at h
  rw [GStep.conclusion, hC]
  simpa using h

/-- **A logged `KU(t)` is available knowledge right after its step.**  Every rule that logs
`KU(t)` — `coerce`, `pub`, `gen_fresh`, and every construction rule — concludes `KU(t)`. -/
theorem kuAt_of_label {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {j : Nat} (hj : j < dt.length) {t : Term} (h : GAction.KU t ∈ (dt[j]'hj).label) :
    KUAt registry dt (j + 1) t := by
  obtain ⟨_, hsteps⟩ := id htr
  obtain ⟨s₁, s₂, hpre, ht⟩ := hsteps.decompose hj
  refine ⟨s₂, ?_, transition_conclusion_mem ht ?_⟩
  · rw [List.take_succ_eq_append_getElem hj]
    exact hpre.ext ht
  · have hmem := registry.rule_mem_of_traces htr hj
    rcases rule_cases registry_split hmem with hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | hps
    · rcases hb with h' | h' | h' | h' | h' | h' | h'
      · rw [GStep.label, h'] at h
        simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
          GActionPattern.eval] at h
      · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h']; rfl)
          (by rw [h']; rfl) h
      · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h']; rfl)
          (by rw [h']; rfl) h
      · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h']; rfl)
          (by rw [h']; rfl) h
      · rw [GStep.label, h'] at h
        simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
          GActionPattern.eval] at h
      · rw [GStep.label, h'] at h; simp [AttackerRules.irecv] at h
      · rw [GStep.label, h'] at h; simp [AttackerRules.iequality] at h
    · exact ku_conclusion_of_label (by rw [hku]; rfl) (by rw [hku]; rfl) h
    · rw [GStep.label, hkd] at h
      simp [AttackerRules.kdApply, AttackerRules.kdApplyRule] at h
    · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | hps
      · -- a theory-deconstruction step (`d_exp`, …) logs no action at all
        obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
        rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
      · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
        obtain ⟨s, args, rfl⟩ := registry_split.action_shape hps hap
        simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
          GActionPattern.eval] at hev

/-- Long-term-key secrecy phrased over available knowledge (`KU` or `KD`), the form of
`KeySecrecy.ltk_secrecy`: a registered key the attacker ever knows means its owner was
corrupted. -/
def LtkSecrecyKnown : Prop :=
  ∀ dt : GDetailedTrace protocolSig, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ (a : Term) (n : Nat), Registered dt a (.fresh n) →
    ∀ p, KnownAt registry dt p (.fresh n) →
    ∃ c, ∃ hc : c < dt.length, GAction.ProtoAction Action.Corrupt [a] ∈ (dt[c]'hc).label

/-- The knowledge form implies the logged form the agreement theorems take. -/
theorem ltkSecrecy_of_known (h : LtkSecrecyKnown) : LtkSecrecy :=
  fun dt htr hfu a n hreg j hj hKU =>
    h dt htr hfu a n hreg (j + 1) (.inl (kuAt_of_label htr hj hKU))

/-! ## At a commit: who committed, and the corrupted peer -/

section Commits

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- **Who commits as initiator.**  A `Commit('I','R', <a, b, x>)` at `i` was logged by an
`Alice_recvAndSend` step, with `a`, `b`, `x` its `A`, `B` and key. -/
theorem alice_commit_read {a b x : Term} {i : Nat}
    (hC : dt.actionAtIdx (GAction.ProtoAction Action.Commit
      [.const "I", .const "R", .func Fun.pair [a, .func Fun.pair [b, x]]]) i) :
    ∃ hi : i < dt.length, (dt[i]'hi).lawfulRule = Alice_recvAndSend ∧
      a = N ((dt[i]'hi).valuation ⟨1⟩) ∧ b = N ((dt[i]'hi).valuation ⟨2⟩) ∧
      x = N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩)) := by
  obtain ⟨hi, hmem, hrule, _hside, _s₁, _hpre, _hprem⟩ := actionAtIdx_origin htr hC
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
  · rw [GStep.label, h] at hmem; simp [Bob_recv, Bob_recvRule, hth] at hmem
  have hlab := label_of hi h hth
  have hA : Alice_recvAndSend.rule = Alice_recvAndSendRule := rfl
  rw [hA, KeyAlgebra.alice_recvAndSend_actions] at hlab
  rw [hlab] at hmem
  simp at hmem
  exact ⟨hi, h, hmem⟩

include htr in
/-- **Who commits as responder.**  A `Commit('R','I', <a, b, x>)` at `i` was logged by a
`Bob_recv` step, with `a`, `b`, `x` its `A`, `B` and key. -/
theorem bob_commit_read {a b x : Term} {i : Nat}
    (hC : dt.actionAtIdx (GAction.ProtoAction Action.Commit
      [.const "R", .const "I", .func Fun.pair [a, .func Fun.pair [b, x]]]) i) :
    ∃ hi : i < dt.length, (dt[i]'hi).lawfulRule = Bob_recv ∧
      a = N ((dt[i]'hi).valuation ⟨2⟩) ∧ b = N ((dt[i]'hi).valuation ⟨1⟩) ∧
      x = N (KeyAlgebra.expT ((dt[i]'hi).valuation ⟨6⟩) ((dt[i]'hi).valuation ⟨5⟩)) := by
  obtain ⟨hi, hmem, hrule, _hside, _s₁, _hpre, _hprem⟩ := actionAtIdx_origin htr hC
  have hth : (dt[i]'hi).theory = registry.theory := registry.step_theory htr hi
  have hps := protoAction_emitter registry_split hrule hmem
  simp only [protocolRules, List.mem_cons, List.not_mem_nil, or_false] at hps
  rcases hps with h | h | h | h | h | h | h | h
  · rw [GStep.label, h] at hmem; simp [Register_key, Register_keyRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Corrupt_Ltk, Corrupt_LtkRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_init, Alice_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_send, Alice_sendRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Alice_recvAndSend, Alice_recvAndSendRule, hth] at hmem
  · rw [GStep.label, h] at hmem; simp [Bob_init, Bob_initRule] at hmem
  · rw [GStep.label, h] at hmem; simp [Bob_recvAndSend, Bob_recvAndSendRule] at hmem
  have hlab := label_of hi h hth
  have hB : Bob_recv.rule = Bob_recvRule := rfl
  rw [hB, KeyAlgebra.bob_recv_actions] at hlab
  rw [hlab] at hmem
  simp at hmem
  exact ⟨hi, h, hmem⟩

variable (hfu : dt.FreshUnique)

include htr hfu in
/-- Under `LtkSecrecy`: if `KU(skB)` of an `Alice_recvAndSend` step is logged, its peer `B`
was corrupted. -/
theorem alice_peer_corrupt (hsec : LtkSecrecy) {i : Nat} (hi : i < dt.length)
    (h : (dt[i]'hi).lawfulRule = Alice_recvAndSend) {j : Nat} (hj : j < dt.length)
    (hKU : GAction.KU (N ((dt[i]'hi).valuation ⟨4⟩)) ∈ (dt[j]'hj).label) :
    ∃ c, dt.actionAtIdx (GAction.ProtoAction Action.Corrupt
      [N ((dt[i]'hi).valuation ⟨2⟩)]) c := by
  obtain ⟨s, hpre, hSt, -⟩ := alice_recvAndSend_state htr hi h
  obtain ⟨c, hc, hl⟩ := hsec.apply htr hfu (stAlice1_registered htr hpre hSt) hj hKU
  exact ⟨c, hc, hl⟩

include htr hfu in
/-- Under `LtkSecrecy`: if `KU(skA)` of a `Bob_recv` step is logged, its peer `A` was
corrupted. -/
theorem bob_peer_corrupt (hsec : LtkSecrecy) {i : Nat} (hi : i < dt.length)
    (h : (dt[i]'hi).lawfulRule = Bob_recv) {j : Nat} (hj : j < dt.length)
    (hKU : GAction.KU (N ((dt[i]'hi).valuation ⟨4⟩)) ∈ (dt[j]'hj).label) :
    ∃ c, dt.actionAtIdx (GAction.ProtoAction Action.Corrupt
      [N ((dt[i]'hi).valuation ⟨2⟩)]) c := by
  obtain ⟨s, hpre, hSt, -⟩ := bob_recv_state htr hi h
  obtain ⟨c, hc, hl⟩ := hsec.apply htr hfu (stBob1_registered htr hpre hSt) hj hKU
  exact ⟨c, hc, hl⟩

end Commits

/-! ## Non-injective agreement, CONDITIONAL on `LtkSecrecy` -/

/-- The upstream `ni_agreement_init` formula. -/
abbrev niAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.niAgreementInit = ModuloTheory.Holds DH.registry niAgreementInitFormula := rfl

/-- **`ni_agreement_init`, in the checker's reading — CONDITIONAL on `LtkSecrecy`.** -/
theorem niAgreementInit_checker_of_ltkSecrecy (hsec : LtkSecrecy) :
    niAgreementInitFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro A _ B _ x _ i hC
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hC ⊢
  obtain ⟨hi, h, hNA, hNB, hNx⟩ := alice_commit_read htr hC
  rw [hNA, hNB, hNx]
  rcases alice_commit_origin htr hi h with ⟨r, hr, _, _, _, hrun⟩ | ⟨j, hj, _, hKU⟩
  · -- the responder ran on Alice's data
    exact .inl ⟨r, hr, hrun⟩
  · -- `KU(skB)`: the peer `B` was corrupted
    exact .inr (.inr (alice_peer_corrupt htr hfu hsec hi h hj hKU))

/-- The upstream `ni_agreement_resp` formula. -/
abbrev niAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.niAgreementResp = ModuloTheory.Holds DH.registry niAgreementRespFormula := rfl

/-- **`ni_agreement_resp`, in the checker's reading — CONDITIONAL on `LtkSecrecy`.** -/
theorem niAgreementResp_checker_of_ltkSecrecy (hsec : LtkSecrecy) :
    niAgreementRespFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro A _ B _ x _ i hC
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hC ⊢
  obtain ⟨hi, h, hNA, hNB, hNx⟩ := bob_commit_read htr hC
  rw [hNA, hNB, hNx]
  rcases bob_commit_origin htr hi h with ⟨r, hr, _, _, _, hrun⟩ | ⟨j, hj, _, hKU⟩
  · -- the initiator ran on Bob's data
    exact .inl ⟨r, hr, hrun⟩
  · -- `KU(skA)`: the peer `A` was corrupted
    exact .inr (.inl (bob_peer_corrupt htr hfu hsec hi h hj hKU))

/-! ## Injective agreement, CONDITIONAL on `LtkSecrecy` -/

/-- The upstream `i_agreement_init` formula. -/
abbrev iAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.iAgreementInit = ModuloTheory.Holds DH.registry iAgreementInitFormula := rfl

/-- **`i_agreement_init`, in the checker's reading — CONDITIONAL on `LtkSecrecy`.** -/
theorem iAgreementInit_checker_of_ltkSecrecy (hsec : LtkSecrecy) :
    iAgreementInitFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro A _ B _ x _ i hC
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hC ⊢
  obtain ⟨hi, h, hNA, hNB, hNx⟩ := alice_commit_read htr hC
  by_cases hcor : ∃ c, dt.actionAtIdx (GAction.ProtoAction Action.Corrupt [N B]) c
  · exact .inr (.inr hcor)
  -- no corruption of `B`: Alice's message came from Bob, and each commit is on its own key
  have honest : ∀ {c : Nat} (hc : c < dt.length),
      (dt[c]'hc).lawfulRule = Alice_recvAndSend → N B = N ((dt[c]'hc).valuation ⟨2⟩) →
      ∃ r, ∃ hr : r < dt.length, (dt[r]'hr).lawfulRule = Bob_recvAndSend ∧
        N (KeyAlgebra.aliceIn (dt[c]'hc).valuation) =
          N (KeyAlgebra.bobOut (dt[r]'hr).valuation) ∧
        GAction.ProtoAction Action.Running [.const "I", .const "R",
          .func Fun.pair [N ((dt[c]'hc).valuation ⟨1⟩),
            .func Fun.pair [N ((dt[c]'hc).valuation ⟨2⟩),
              N (KeyAlgebra.expT ((dt[c]'hc).valuation ⟨6⟩) ((dt[c]'hc).valuation ⟨5⟩))]]] ∈
          (dt[r]'hr).label := by
    intro c hc hA hB
    rcases alice_commit_origin htr hc hA with ⟨r, hr, _, hb, hmsg, hrun⟩ | ⟨j, hj, _, hKU⟩
    · exact ⟨r, hr, hb, hmsg, hrun⟩
    · exfalso
      apply hcor
      rw [hB]
      exact alice_peer_corrupt htr hfu hsec hc hA hj hKU
  obtain ⟨r, hr, hb, hmsg, hrun⟩ := honest hi h hNB
  refine .inl ⟨⟨r, hr, by rw [hNA, hNB, hNx]; exact hrun⟩, ?_⟩
  intro ii hC'
  obtain ⟨hii, h', hNA', hNB', hNx'⟩ := alice_commit_read htr hC'
  obtain ⟨r', hr', hb', hmsg', -⟩ := honest hii h' hNB'
  exact alice_commit_unique htr hfu hi hii h h' hr hr' hb hb' hmsg hmsg' (hNx.symm.trans hNx')

/-- The upstream `i_agreement_resp` formula. -/
abbrev iAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.iAgreementResp = ModuloTheory.Holds DH.registry iAgreementRespFormula := rfl

/-- **`i_agreement_resp`, in the checker's reading — CONDITIONAL on `LtkSecrecy`.** -/
theorem iAgreementResp_checker_of_ltkSecrecy (hsec : LtkSecrecy) :
    iAgreementRespFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT]
  intro A _ B _ x _ i hC
  simp [TermValuation.set, TimeValuation.set, registry.theory.normTerm_idempotent] at hC ⊢
  obtain ⟨hi, h, hNA, hNB, hNx⟩ := bob_commit_read htr hC
  by_cases hcor : ∃ c, dt.actionAtIdx (GAction.ProtoAction Action.Corrupt [N A]) c
  · exact .inr (.inl hcor)
  -- no corruption of `A`: Bob's message came from Alice, and each commit is on its own key
  have honest : ∀ {c : Nat} (hc : c < dt.length),
      (dt[c]'hc).lawfulRule = Bob_recv → N A = N ((dt[c]'hc).valuation ⟨2⟩) →
      ∃ r, ∃ hr : r < dt.length, (dt[r]'hr).lawfulRule = Alice_recvAndSend ∧
        N (KeyAlgebra.bobIn (dt[c]'hc).valuation) =
          N (KeyAlgebra.aliceOut (dt[r]'hr).valuation) ∧
        GAction.ProtoAction Action.Running [.const "R", .const "I",
          .func Fun.pair [N ((dt[c]'hc).valuation ⟨2⟩),
            .func Fun.pair [N ((dt[c]'hc).valuation ⟨1⟩),
              N (KeyAlgebra.expT ((dt[c]'hc).valuation ⟨6⟩) ((dt[c]'hc).valuation ⟨5⟩))]]] ∈
          (dt[r]'hr).label := by
    intro c hc hB hA
    rcases bob_commit_origin htr hc hB with ⟨r, hr, _, ha, hmsg, hrun⟩ | ⟨j, hj, _, hKU⟩
    · exact ⟨r, hr, ha, hmsg, hrun⟩
    · exfalso
      apply hcor
      rw [hA]
      exact bob_peer_corrupt htr hfu hsec hc hB hj hKU
  obtain ⟨r, hr, ha, hmsg, hrun⟩ := honest hi h hNA
  refine .inl ⟨⟨r, hr, by rw [hNA, hNB, hNx]; exact hrun⟩, ?_⟩
  intro ii hC'
  obtain ⟨hii, h', hNA', hNB', hNx'⟩ := bob_commit_read htr hC'
  obtain ⟨r', hr', ha', hmsg', -⟩ := honest hii h' hNA'
  exact bob_commit_unique htr hfu hi hii h h' hr hr' ha ha' hmsg hmsg' (hNx.symm.trans hNx')

/-! ### The upstream statements, modulo the equations -/

/-- **`lemma ni_agreement_init` of `dh.spthy` — CONDITIONAL on `LtkSecrecy`** (long-term-key
secrecy, the one hypothesis, a statement about the base model's traces), modulo all of
`dh.spthy`'s equations: exactly `Properties.niAgreementInit`.  The checker-level proof over
the base model is carried to `DH.registry` by `Modulo.holds_of_base`. -/
theorem niAgreementInit_of_ltkSecrecy (hsec : LtkSecrecy) : Properties.niAgreementInit :=
  Modulo.holds_of_base (by decide) (niAgreementInit_checker_of_ltkSecrecy hsec)

/-- **`lemma ni_agreement_resp` of `dh.spthy` — CONDITIONAL on `LtkSecrecy`** (long-term-key
secrecy, the one hypothesis): exactly `Properties.niAgreementResp`. -/
theorem niAgreementResp_of_ltkSecrecy (hsec : LtkSecrecy) : Properties.niAgreementResp :=
  Modulo.holds_of_base (by decide) (niAgreementResp_checker_of_ltkSecrecy hsec)

/-- **`lemma i_agreement_init` of `dh.spthy` — CONDITIONAL on `LtkSecrecy`** (long-term-key
secrecy, the one hypothesis): exactly `Properties.iAgreementInit`. -/
theorem iAgreementInit_of_ltkSecrecy (hsec : LtkSecrecy) : Properties.iAgreementInit :=
  Modulo.holds_of_base (by decide) (iAgreementInit_checker_of_ltkSecrecy hsec)

/-- **`lemma i_agreement_resp` of `dh.spthy` — CONDITIONAL on `LtkSecrecy`** (long-term-key
secrecy, the one hypothesis): exactly `Properties.iAgreementResp`. -/
theorem iAgreementResp_of_ltkSecrecy (hsec : LtkSecrecy) : Properties.iAgreementResp :=
  Modulo.holds_of_base (by decide) (iAgreementResp_checker_of_ltkSecrecy hsec)

end TamaleanDHExample.SignatureOrigin
