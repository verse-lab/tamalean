import TamaleanDHExample.Types

/-!
# Signature origin, over Tamarin's full Diffie–Hellman theory

The model's sources lemma (`SignatureSource.lean`, the counterpart of `dh.spthy`'s `types`) rests
on one fact about the model's signatures, proved here for `Model.lean`'s base registry
(`DH.baseRegistry`: the model's rules over Tamarin's full DH group together with the model's six
destructor equations, i.e. every equation except the ground verify equation):

  whatever the attacker knows that contains a signature `sign(m, k)`: either an honest protocol
  step output exactly that signature earlier, or `KU(k)` was logged earlier (`sig_invariant`).

It is proved by `KnowledgeInvariant.knowledge_induction` with the term predicate
`sign(m, k) ⊑ T` — the structure of `Types.lean`'s invariant with a signature as the target.
Its cases:

* **construction** at an argument-wise head: the signature is the constructed term — the step
  consumed `KU(k)`, logged earlier — or sits in an argument (induction); at a DH head it sits in
  an argument (`theory_head_closure`: the alien law, `sign` being foreign to DH), used through
  `case_theory_head`;
* **deconstruction**: every destructor projects a direct argument of an argument-wise carrier;
* **atoms**: no signature inside;
* **network receipt** of a protocol `Out`: the output *is* the signature (the goal's honest
  disjunct), or the signature sits in a part of the output the sender itself received
  (induction), or in an atom or an honest DH share (impossible).

Like `types`, this is proved by induction over the trace, by hand; Tamarin proves `types` itself.
The security lemmas are then found by the plan search (`Certified.lean`).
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

/-! The normalizer at atoms and at the model's argument-wise heads, by `rfl`; `simp` lemmas for
every file that reasons about the model's normal forms. -/

@[simp] theorem normTerm_fresh (n : Nat) : N (.fresh n) = .fresh n := rfl
@[simp] theorem normTerm_const (s : String) : N (.const s) = .const s := rfl
@[simp] theorem normTerm_pair (a b : Term) :
    N (.func .pair [a, b]) = .func .pair [N a, N b] := rfl
@[simp] theorem normTerm_sign (m k : Term) :
    N (.func .sign [m, k]) = .func .sign [N m, N k] := rfl
@[simp] theorem normTerm_format (a b c d e : Term) :
    N (.func .format [a, b, c, d, e]) = .func .format [N a, N b, N c, N d, N e] := rfl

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

end TamaleanDHExample.SignatureOrigin
