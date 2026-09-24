import TamaleanDHExample.Modulo

/-!
# The key algebra of the signed-DH model, over Tamarin's full DH group

The agreement lemmas of `dh.spthy` rest on two algebraic facts about the shared key,
both stated here against the registry's own normalizer `registry.theory.normTerm`
(`N` below) — the combined carrier of Tamarin's `diffie-hellman` theory (AC `mult`,
`inv`, `one`, `DH_neutral`, Lankford's thirteen rules) and the model's six destructor
equations.  Nothing here is over the exponent-commutation fragment `DHComm`.

* **Commutation** (`key_comm`, `key_comm_normalized`): `(g^x)^y` and `(g^y)^x` have one
  normal form, for *all* terms `x y`.  In the protocol Alice commits on
  `N(exp(Y, x))` with `Y = N(exp('g', y))` taken from Bob's message, and Bob on
  `N(exp(X, y))` with `X = N(exp('g', x))`; `key_comm_normalized` is exactly that.
  Route: faithfulness (`Modulo.baseRegistry_faithful`) with the tower rule
  `exp(exp(b, x), y) = exp(b, mult(x, y))` (rule 3 of the thirteen), plus the fact that
  the carrier's product `gmul` is commutative on all terms.
* **Exponent uniqueness** (`gpow_mult_fresh_inj`, `key_fresh_inj`,
  `key_fresh_inj_normalized`): for fresh names, `g^(x·y) = g^(x'·y')` forces
  `{x, y} = {x', y'}` as multisets.  Route: the normal form of `exp('g', mult(~x, ~y))`
  is the literal `exp` node `exp('g', gmul ~x ~y)` (the exponent has coefficient `≥ 1`
  at `~x`, so it is not `one`), and `gmul`'s integer coefficients
  (`DHGroup.coef_gmul`) read the multiset `{x, y}` back off it.

`x = y` is covered: then the exponent is `x·x`, whose coefficient `2` at `~x` still
determines the multiset.  Also: an honest key is never an honest share
(`key_fresh_ne_gpow_fresh`), and the explicit normal forms (`normTerm_gpow_fresh`,
`normTerm_key_fresh`).

**As the checker sees it.**  In a checker trace a rule variable carries a term known only
up to normalization, so every result is also given with hypotheses of the form
`N Y = N(exp('g', ~b))`, `N x = ~a` (`key_agree_of_shares`, `key_inj_of_shares`).  The
three key-carrying rules are evaluated at an arbitrary valuation (`alice_recvAndSend_actions`,
`bob_recvAndSend_actions`, `bob_recv_actions`, and the signed messages they send and
receive), and the algebraic core of the four agreement lemmas is proved against them:

* `alice_commit_data_eq_bob_running_data`, `bob_commit_data_eq_alice_running_data` — once
  the message a role received is the one its peer sent, the role's `Commit` data and the
  peer's `Running` data coincide (non-injective agreement, minus the signature-source
  argument that the message came from the peer);
* `alice_keys_inj`, `bob_keys_inj` — two sessions of one role that commit on one key used
  the same multiset of fresh exponents (injective agreement, minus fresh-name uniqueness).

What is *not* here: anything about the attacker (sources, secrecy).  Every statement is
about the normalizer and the rules' shapes only.
-/

namespace TamaleanDHExample.KeyAlgebra

open TamaleanCore TamaleanCore.Normalization
-- This file works over the model **without** the ground verify equation: `registry` and
-- `rtheory` below are `DH.baseRegistry` and `DH.baseRtheory` (same rules, the DH group and the
-- six destructor equations).  `Modulo.groundExtension` carries the results to `DH.registry`.
open TamaleanDHExample.DH hiding registry rtheory
open TamaleanDHExample.DH renaming baseRegistry → registry, baseRtheory → rtheory

/-- The registry's normalizer: the DH group with the model's destructors on top. -/
local notation "N" => registry.theory.normTerm

/-- The DH group's product, inverse and unit, at the frontend's symbols. -/
local notation "gmulN" => TamaleanTheories.DHGroup.gmul theorySymbols.mult theorySymbols.inv
  theorySymbols.one

/-- An atom's integer coefficient in a group expression. -/
local notation "coefN" => TamaleanTheories.DHGroup.coef theorySymbols.mult theorySymbols.inv
  theorySymbols.one

/-- The public generator `'g'`.  An `abbrev`, so every lemma below applies to the
frontend's literal spelling `.const "g"`. -/
abbrev gT : protocolSig.GTerm := .const "g"

/-- `exp(b, e)`, i.e. Tamarin's `b^e`. -/
abbrev expT (b e : protocolSig.GTerm) : protocolSig.GTerm := .func .exp [b, e]

/-- `mult(a, b)`, i.e. Tamarin's `a*b`. -/
abbrev multT (a b : protocolSig.GTerm) : protocolSig.GTerm := .func .mult [a, b]

/-! ## How the registry's normalizer acts on DH symbols

`exp` and `mult` have no destructor rule, so the combined constructor `destrTop` is the
DH group's `top` there. -/

theorem ruleFor_exp : destructors.ruleFor Fun.exp = none := rfl
theorem ruleFor_mult : destructors.ruleFor Fun.mult = none := rfl

/-- At a symbol with no destructor rule, `N` is the DH group's `top` on the normalized
arguments. -/
theorem normTerm_func_of_none {f : Fun} (hf : destructors.ruleFor f = none)
    (args : List protocolSig.GTerm) :
    N (.func f args) = TamaleanTheories.DHGroup.top theorySymbols f (args.map N) := by
  show norm (destrTop _ destructors) (.func f args) = _
  rw [norm_func, destrTop_of_none _ _ hf]
  rfl

@[simp] theorem normTerm_fresh (n : Nat) : N (.fresh n) = .fresh n := rfl
@[simp] theorem normTerm_const (s : String) : N (.const s) = .const s := rfl
@[simp] theorem normTerm_gT : N gT = gT := rfl

/-- `N(mult(a, b))` is the group product of the normal forms. -/
theorem normTerm_mult (a b : protocolSig.GTerm) :
    N (multT a b) = gmulN (N a) (N b) := by
  rw [multT, normTerm_func_of_none ruleFor_mult]
  simp only [List.map_cons, List.map_nil]
  exact TamaleanTheories.DHGroup.top_mult theorySymbols _ _

/-- `N(exp(b, e))` is the exponent layer on the normal forms. -/
theorem normTerm_exp (b e : protocolSig.GTerm) :
    N (expT b e) =
      TamaleanTheories.DHMonoid.expTop theorySymbols.exp theorySymbols.one
        theorySymbols.neutral gmulN (N b) (N e) := by
  rw [expT, normTerm_func_of_none ruleFor_exp]
  simp only [List.map_cons, List.map_nil]
  exact TamaleanTheories.DHGroup.top_exp theorySymbols _ _

/-! ## Equational facts, through faithfulness -/

/-- The DH group's equations are among the model's. -/
theorem group_sub_dhE : TamaleanTheories.DHGroup.eqs theorySymbols ⊆ Modulo.baseE :=
  List.subset_append_left _ _

/-- **The tower rule on normal forms**: `N((b^x)^y) = N(b^(x*y))`, for all terms. -/
theorem normTerm_tower (b x y : protocolSig.GTerm) :
    N (expT (expT b x) y) = N (expT b (multT x y)) :=
  (Modulo.baseRegistry_faithful _ _).mp
    ((TamaleanTheories.DHGroup.eq_exp_exp theorySymbols b x y).mono group_sub_dhE)

/-- **Commutativity of `mult` on normal forms**, for all terms. -/
theorem normTerm_mult_comm (x y : protocolSig.GTerm) : N (multT x y) = N (multT y x) := by
  rw [normTerm_mult, normTerm_mult, TamaleanTheories.DHGroup.gmul_comm]

/-- Normalizing the base first changes nothing. -/
theorem normTerm_exp_normTerm_base (b e : protocolSig.GTerm) :
    N (expT (N b) e) = N (expT b e) :=
  registry.theory.normFunc_congr _ _ _ (by
    simp only [List.map_cons, List.map_nil, registry.theory.normTerm_idempotent])

/-- Normalizing the exponent first changes nothing. -/
theorem normTerm_exp_normTerm_exp (b e : protocolSig.GTerm) :
    N (expT b (N e)) = N (expT b e) :=
  registry.theory.normFunc_congr _ _ _ (by
    simp only [List.map_cons, List.map_nil, registry.theory.normTerm_idempotent])

/-- `exp` respects equality of the exponents' normal forms. -/
theorem normTerm_exp_congr_exp (b : protocolSig.GTerm) {e e' : protocolSig.GTerm}
    (h : N e = N e') : N (expT b e) = N (expT b e') :=
  registry.theory.normFunc_congr _ _ _ (by simp only [List.map_cons, List.map_nil, h])

/-! ## 1. Commutation -/

/-- `N((b^x)^y) = N(b^(x*y))` with the product in either order. -/
theorem tower_comm (b x y : protocolSig.GTerm) :
    N (expT (expT b x) y) = N (expT (expT b y) x) := by
  rw [normTerm_tower, normTerm_tower]
  exact normTerm_exp_congr_exp b (normTerm_mult_comm x y)

/-- **Commutation**: `(g^x)^y` and `(g^y)^x` have one normal form, for all terms `x y`.
This is why Alice's key `Y^x` and Bob's key `X^y` agree. -/
theorem key_comm (x y : protocolSig.GTerm) :
    N (expT (expT gT x) y) = N (expT (expT gT y) x) :=
  tower_comm gT x y

/-- **Commutation, as the protocol produces it.**  Alice commits on `N(exp(Y, x))` where
`Y = N(exp('g', y))` is Bob's (normalized) share; Bob on `N(exp(X, y))` where
`X = N(exp('g', x))` is Alice's.  The two agree, for all terms `x y`. -/
theorem key_comm_normalized (x y : protocolSig.GTerm) :
    N (expT (N (expT gT y)) x) = N (expT (N (expT gT x)) y) := by
  rw [normTerm_exp_normTerm_base, normTerm_exp_normTerm_base]
  exact key_comm y x

/-- Both spellings of the key are the single normal form `N(g^(x*y))`. -/
theorem key_eq_gpow_mult (x y : protocolSig.GTerm) :
    N (expT (N (expT gT y)) x) = N (expT gT (multT x y)) := by
  rw [normTerm_exp_normTerm_base, normTerm_tower]
  exact normTerm_exp_congr_exp gT (normTerm_mult_comm y x)

/-! ## 2. Exponent uniqueness -/

section Uniqueness

open TamaleanTheories.DHGroup

theorem gT_ne_neutral : gT ≠ .func theorySymbols.neutral [] := by decide
theorem fresh_ne_one {n : Nat} :
    (.fresh n : protocolSig.GTerm) ≠ .func theorySymbols.one [] := by
  simp

/-- The coefficient of an atom in a fresh name. -/
theorem coef_fresh (a : protocolSig.GTerm) (n : Nat) :
    coefN a (.fresh n) = if a = .fresh n then 1 else 0 := by
  rw [coef, gflat_atom (isGAtom_fresh n)]
  simp only [gcoef, List.count_singleton, List.count_nil]
  split_ifs with h1 h2 h2 <;> simp_all [beq_iff_eq]

/-- The product of two fresh names is not `one`: it has coefficient `≥ 1` at the first. -/
theorem gmul_fresh_ne_one (n m : Nat) :
    gmulN (.fresh n) (.fresh m) ≠ .func theorySymbols.one [] := by
  intro h
  have hc := congrArg (coefN (.fresh n)) h
  rw [coef_gmul, coef_one, coef_fresh, coef_fresh] at hc
  split_ifs at hc <;> simp_all

/-- **The normal form of `g^(~n * ~m)`**: the literal `exp` node over the group product. -/
theorem normTerm_gpow_mult_fresh (n m : Nat) :
    N (expT gT (multT (.fresh n) (.fresh m))) =
      .func .exp [gT, gmulN (.fresh n) (.fresh m)] := by
  rw [normTerm_exp, normTerm_mult, normTerm_gT, normTerm_fresh, normTerm_fresh]
  exact TamaleanTheories.DHMonoid.expTop_other (gmul_fresh_ne_one n m) gT_ne_neutral
    (Spine.not_expApp_const _)

/-- **The normal form of an honest key** `(g^~y)^~x`. -/
theorem normTerm_key_fresh (x y : Nat) :
    N (expT (expT gT (.fresh y)) (.fresh x)) =
      .func .exp [gT, gmulN (.fresh y) (.fresh x)] := by
  rw [normTerm_tower, normTerm_gpow_mult_fresh]

/-- **The normal form of an honest share** `g^~x`: unchanged. -/
theorem normTerm_gpow_fresh (x : Nat) : N (expT gT (.fresh x)) = expT gT (.fresh x) := by
  rw [normTerm_exp, normTerm_gT, normTerm_fresh]
  exact TamaleanTheories.DHMonoid.expTop_other fresh_ne_one gT_ne_neutral
    (Spine.not_expApp_const _)

/-- The multiset `{a, b}` of naturals, read off indicator sums. -/
private theorem pair_of_indicators {a b a' b' : Nat}
    (h : ∀ k : Nat, ((if k = a then 1 else 0) + (if k = b then 1 else 0) : Int) =
      (if k = a' then 1 else 0) + (if k = b' then 1 else 0)) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  have h1 := h a
  have h2 := h b
  have h3 := h a'
  have h4 := h b'
  by_cases e1 : a = a' <;> by_cases e2 : b = b' <;> by_cases e3 : a = b' <;>
    by_cases e4 : b = a' <;> by_cases e5 : a = b <;> by_cases e6 : a' = b' <;>
    simp_all

/-- **Exponent uniqueness**: for fresh names, `g^(x*y) = g^(x'*y')` modulo the DH group
forces `{x, y} = {x', y'}` as multisets. -/
theorem gpow_mult_fresh_inj {x y x' y' : Nat}
    (h : N (expT gT (multT (.fresh x) (.fresh y))) =
      N (expT gT (multT (.fresh x') (.fresh y')))) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rw [normTerm_gpow_mult_fresh, normTerm_gpow_mult_fresh] at h
  simp only [GTerm.func.injEq, List.cons.injEq, true_and, and_true] at h
  refine pair_of_indicators (fun k => ?_)
  have hc := congrArg (coefN (.fresh k)) h
  simp only [coef_gmul, coef_fresh, GTerm.fresh.injEq] at hc
  exact hc

/-- **Exponent uniqueness, tower form**: `(g^~y)^~x = (g^~y')^~x'` modulo the DH group
forces `{x, y} = {x', y'}`. -/
theorem key_fresh_inj {x y x' y' : Nat}
    (h : N (expT (expT gT (.fresh y)) (.fresh x)) =
      N (expT (expT gT (.fresh y')) (.fresh x'))) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rw [normTerm_tower, normTerm_tower] at h
  rcases gpow_mult_fresh_inj h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

/-- **Exponent uniqueness, as the protocol produces it**: Alice's key
`N(exp(N(exp('g', ~y)), ~x))` determines `{x, y}`. -/
theorem key_fresh_inj_normalized {x y x' y' : Nat}
    (h : N (expT (N (expT gT (.fresh y))) (.fresh x)) =
      N (expT (N (expT gT (.fresh y'))) (.fresh x'))) :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  rw [normTerm_exp_normTerm_base, normTerm_exp_normTerm_base] at h
  exact key_fresh_inj h

/-- The key of an honest session is not an honest share: `g^(~x*~y) ≠ g^~z` modulo the
DH group (the exponents have coefficient sums `2` and `1`). -/
theorem gpow_mult_fresh_ne_gpow_fresh (x y z : Nat) :
    N (expT gT (multT (.fresh x) (.fresh y))) ≠ N (expT gT (.fresh z)) := by
  rw [normTerm_gpow_mult_fresh, normTerm_gpow_fresh]
  intro h
  simp only [GTerm.func.injEq, List.cons.injEq, true_and, and_true] at h
  have hx := congrArg (coefN (.fresh x)) h
  have hy := congrArg (coefN (.fresh y)) h
  simp only [coef_gmul, coef_fresh, GTerm.fresh.injEq] at hx hy
  by_cases e1 : x = y <;> by_cases e2 : x = z <;> by_cases e3 : y = z <;> simp_all

/-- `gpow_mult_fresh_ne_gpow_fresh` in tower form: an honest key `(g^~y)^~x` is no
honest share `g^~z`. -/
theorem key_fresh_ne_gpow_fresh (x y z : Nat) :
    N (expT (expT gT (.fresh y)) (.fresh x)) ≠ N (expT gT (.fresh z)) := by
  rw [normTerm_tower]
  exact gpow_mult_fresh_ne_gpow_fresh y x z

end Uniqueness

/-! ## As the checker sees it: shares known only up to normalization

In a checker trace a rule's variables carry whatever the matched (normalized) facts
carried, so the protocol never hands over the literal term `exp('g', ~y)` — only a
`Y` with `N Y = N(exp('g', ~y))`, and an `x` with `N x = ~n`.  Every result above
holds in that form. -/

/-- **Commutation, up to normalization of the shares**: if Alice's received share
`Y` is `g^y` and Bob's received share `X` is `g^x` (modulo the DH group), then Alice's
key `Y^x` and Bob's key `X^y` agree modulo the DH group — for all terms `x y`. -/
theorem key_agree_of_shares {X Y x y : protocolSig.GTerm}
    (hX : N X = N (expT gT x)) (hY : N Y = N (expT gT y)) :
    N (expT Y x) = N (expT X y) := by
  rw [← normTerm_exp_normTerm_base Y, hY, ← normTerm_exp_normTerm_base X, hX]
  exact key_comm_normalized x y

/-- **Exponent uniqueness, up to normalization of the shares and exponents**: two
keys `Y^x` and `Y'^x'` built from honest shares `Y = g^~b`, `Y' = g^~b'` and fresh
exponents `x = ~a`, `x' = ~a'` agree modulo the DH group only if
`{a, b} = {a', b'}`. -/
theorem key_inj_of_shares {x x' Y Y' : protocolSig.GTerm} {a b a' b' : Nat}
    (hx : N x = .fresh a) (hY : N Y = N (expT gT (.fresh b)))
    (hx' : N x' = .fresh a') (hY' : N Y' = N (expT gT (.fresh b')))
    (h : N (expT Y x) = N (expT Y' x')) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  rw [← normTerm_exp_normTerm_base Y, hY, ← normTerm_exp_normTerm_exp _ x, hx,
    ← normTerm_exp_normTerm_base Y', hY', ← normTerm_exp_normTerm_exp _ x', hx'] at h
  exact key_fresh_inj_normalized h

/-! ## The rules' view: where the keys sit

The three rules that mention a key, evaluated at an arbitrary valuation `τ` as the
semantics evaluates them (`GActionPattern.evalT`, i.e. `normAction ∘ eval`).  Variable
numbering is the frontend's: `Alice_recvAndSend` has `A ?1, B ?2, skA ?3, skB ?4, x ?5,
Y ?6`; `Bob_recvAndSend` and `Bob_recv` have `B ?1, A ?2, skB ?3, skA ?4, y ?5, X ?6`.
Everything except `exp` is argument-wise, so each key is exactly `N(exp(share, exponent))`.
-/

@[simp] theorem normTerm_pair (a b : protocolSig.GTerm) :
    N (.func .pair [a, b]) = .func .pair [N a, N b] := rfl

@[simp] theorem normTerm_sign (m k : protocolSig.GTerm) :
    N (.func .sign [m, k]) = .func .sign [N m, N k] := rfl

@[simp] theorem normTerm_format (a b c d e : protocolSig.GTerm) :
    N (.func .format [a, b, c, d, e]) = .func .format [N a, N b, N c, N d, N e] := rfl

theorem alice_recvAndSend_actions (τ : protocolSig.TermValuation) :
    Alice_recvAndSendRule.actions.map (·.evalT registry.theory τ) =
      [.ProtoAction .IN_ALICE [N (τ ⟨6⟩),
          .func .format [.const "0", N (τ ⟨2⟩), N (τ ⟨1⟩), N (expT gT (τ ⟨5⟩)), N (τ ⟨6⟩)]],
        .ProtoAction .Secret [N (τ ⟨1⟩), N (τ ⟨2⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))],
        .ProtoAction .Running [.const "R", .const "I",
          .func .pair [N (τ ⟨1⟩), .func .pair [N (τ ⟨2⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))]]],
        .ProtoAction .Commit [.const "I", .const "R",
          .func .pair [N (τ ⟨1⟩), .func .pair [N (τ ⟨2⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))]]]] := rfl

theorem bob_recvAndSend_actions (τ : protocolSig.TermValuation) :
    Bob_recvAndSendRule.actions.map (·.evalT registry.theory τ) =
      [.ProtoAction .OUT_BOB
          [.func .format [.const "0", N (τ ⟨1⟩), N (τ ⟨2⟩), N (τ ⟨6⟩), N (expT gT (τ ⟨5⟩))]],
        .ProtoAction .Running [.const "I", .const "R",
          .func .pair [N (τ ⟨2⟩), .func .pair [N (τ ⟨1⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))]]]] := rfl

theorem bob_recv_actions (τ : protocolSig.TermValuation) :
    Bob_recvRule.actions.map (·.evalT registry.theory τ) =
      [.ProtoAction .Commit [.const "R", .const "I",
          .func .pair [N (τ ⟨2⟩), .func .pair [N (τ ⟨1⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))]]],
        .ProtoAction .Secret [N (τ ⟨2⟩), N (τ ⟨1⟩), N (expT (τ ⟨6⟩) (τ ⟨5⟩))]] := rfl

/-- The signed messages, as the rules build them: `Alice_recvAndSend` receives
`aliceIn`, `Bob_recvAndSend` sends `bobOut`; `Alice_recvAndSend` sends `aliceOut`,
`Bob_recv` receives `bobIn`. -/
abbrev aliceIn (τ : protocolSig.TermValuation) : protocolSig.GTerm :=
  .func .sign [.func .format [.const "0", τ ⟨2⟩, τ ⟨1⟩, expT gT (τ ⟨5⟩), τ ⟨6⟩], τ ⟨4⟩]

abbrev bobOut (τ : protocolSig.TermValuation) : protocolSig.GTerm :=
  .func .sign [.func .format [.const "0", τ ⟨1⟩, τ ⟨2⟩, τ ⟨6⟩, expT gT (τ ⟨5⟩)], τ ⟨3⟩]

abbrev aliceOut (τ : protocolSig.TermValuation) : protocolSig.GTerm :=
  .func .sign [.func .format [.const "1", τ ⟨1⟩, τ ⟨2⟩, τ ⟨6⟩, expT gT (τ ⟨5⟩)], τ ⟨3⟩]

abbrev bobIn (τ : protocolSig.TermValuation) : protocolSig.GTerm :=
  .func .sign [.func .format [.const "1", τ ⟨2⟩, τ ⟨1⟩, expT gT (τ ⟨5⟩), τ ⟨6⟩], τ ⟨4⟩]

theorem alice_recvAndSend_premises (τ : protocolSig.TermValuation) :
    Alice_recvAndSendRule.premises.map (·.evalT registry.theory τ) =
      [.ProtoFact .St_Alice_1 [N (τ ⟨0⟩), N (τ ⟨1⟩), N (τ ⟨2⟩), N (τ ⟨3⟩), N (τ ⟨4⟩),
          N (τ ⟨5⟩)],
        .In (N (aliceIn τ))] := rfl

theorem alice_recvAndSend_conclusions (τ : protocolSig.TermValuation) :
    Alice_recvAndSendRule.conclusions.map (·.evalT registry.theory τ) =
      [.ProtoFact .St_Alice_2 [N (τ ⟨0⟩), N (τ ⟨1⟩), N (τ ⟨2⟩), N (τ ⟨3⟩), N (τ ⟨4⟩),
          N (τ ⟨5⟩), N (τ ⟨6⟩)],
        .Out (N (aliceOut τ))] := rfl

theorem bob_recvAndSend_conclusions (τ : protocolSig.TermValuation) :
    Bob_recvAndSendRule.conclusions.map (·.evalT registry.theory τ) =
      [.ProtoFact .St_Bob_1 [N (τ ⟨0⟩), N (τ ⟨1⟩), N (τ ⟨2⟩), N (τ ⟨3⟩), N (τ ⟨4⟩),
          N (τ ⟨5⟩), N (τ ⟨6⟩)],
        .Out (N (bobOut τ))] := rfl

theorem bob_recv_premises (τ : protocolSig.TermValuation) :
    Bob_recvRule.premises.map (·.evalT registry.theory τ) =
      [.ProtoFact .St_Bob_1 [N (τ ⟨0⟩), N (τ ⟨1⟩), N (τ ⟨2⟩), N (τ ⟨3⟩), N (τ ⟨4⟩),
          N (τ ⟨5⟩), N (τ ⟨6⟩)],
        .In (N (bobIn τ))] := rfl

/-! ### Agreement data, from one matched message

The algebraic core of the two non-injective agreement lemmas: once the message a role
received *is* (modulo the DH group) the one its peer sent, the peer's `Running` data and
the role's `Commit` data coincide.  What remains for the lemmas is to show that the
message was indeed sent by the peer (signature sources, when neither agent is
corrupted). -/

/-- **Initiator side.**  If the message `Alice_recvAndSend` (valuation `τa`) received is
the one `Bob_recvAndSend` (valuation `τb`) sent, then Alice's `Commit("I","R", d)` and
Bob's `Running("I","R", d')` carry the same data `d = d'` — shared key included. -/
theorem alice_commit_data_eq_bob_running_data {τa τb : protocolSig.TermValuation}
    (hmsg : N (aliceIn τa) = N (bobOut τb)) :
    (.func .pair [N (τa ⟨1⟩), .func .pair [N (τa ⟨2⟩), N (expT (τa ⟨6⟩) (τa ⟨5⟩))]] :
        protocolSig.GTerm) =
      .func .pair [N (τb ⟨2⟩), .func .pair [N (τb ⟨1⟩), N (expT (τb ⟨6⟩) (τb ⟨5⟩))]] := by
  simp only [normTerm_sign, normTerm_format, GTerm.func.injEq, List.cons.injEq,
    true_and, and_true] at hmsg
  obtain ⟨⟨hB, hA, hX, hY⟩, -⟩ := hmsg
  rw [hA, hB, key_agree_of_shares (x := τa ⟨5⟩) (y := τb ⟨5⟩) hX.symm hY]

/-- **Responder side.**  If the message `Bob_recv` (valuation `τb`) received is the one
`Alice_recvAndSend` (valuation `τa`) sent, then Bob's `Commit("R","I", d)` and Alice's
`Running("R","I", d')` carry the same data. -/
theorem bob_commit_data_eq_alice_running_data {τa τb : protocolSig.TermValuation}
    (hmsg : N (bobIn τb) = N (aliceOut τa)) :
    (.func .pair [N (τb ⟨2⟩), .func .pair [N (τb ⟨1⟩), N (expT (τb ⟨6⟩) (τb ⟨5⟩))]] :
        protocolSig.GTerm) =
      .func .pair [N (τa ⟨1⟩), .func .pair [N (τa ⟨2⟩), N (expT (τa ⟨6⟩) (τa ⟨5⟩))]] := by
  simp only [normTerm_sign, normTerm_format, GTerm.func.injEq, List.cons.injEq,
    true_and, and_true] at hmsg
  obtain ⟨⟨hA, hB, hX, hY⟩, -⟩ := hmsg
  rw [hA, hB, key_agree_of_shares (x := τb ⟨5⟩) (y := τa ⟨5⟩) hX.symm hY]

/-! ### Injectivity data, from matched messages

The algebraic core of the two injective agreement lemmas: two sessions of one role that
committed on the same key, each on a message its peer sent, used the same *multiset* of
fresh exponents.  What remains for the lemmas is trace reasoning: either the role's own
exponents coincide (one session), or a fresh name of one role equals a fresh name of the
other, which fresh-name uniqueness rules out. -/

/-- An exponent whose normal form is a fresh name can be replaced by that name. -/
theorem share_of_fresh {y : protocolSig.GTerm} {b : Nat} (h : N y = .fresh b) :
    N (expT gT y) = N (expT gT (.fresh b)) := by
  rw [← normTerm_exp_normTerm_exp, h]

/-- **Initiator side.**  Two `Alice_recvAndSend` instances `τa`, `τa'` whose messages
were sent by `Bob_recvAndSend` instances `τb`, `τb'`, with fresh exponents
(`N(x) = ~a`, `N(y) = ~b`, …), commit on the same key only if `{a, b} = {a', b'}`. -/
theorem alice_keys_inj {τa τa' τb τb' : protocolSig.TermValuation} {a b a' b' : Nat}
    (hmsg : N (aliceIn τa) = N (bobOut τb)) (hmsg' : N (aliceIn τa') = N (bobOut τb'))
    (hx : N (τa ⟨5⟩) = .fresh a) (hy : N (τb ⟨5⟩) = .fresh b)
    (hx' : N (τa' ⟨5⟩) = .fresh a') (hy' : N (τb' ⟨5⟩) = .fresh b')
    (hk : N (expT (τa ⟨6⟩) (τa ⟨5⟩)) = N (expT (τa' ⟨6⟩) (τa' ⟨5⟩))) :
    (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  simp only [normTerm_sign, normTerm_format, GTerm.func.injEq, List.cons.injEq,
    true_and, and_true] at hmsg hmsg'
  obtain ⟨⟨-, -, -, hY⟩, -⟩ := hmsg
  obtain ⟨⟨-, -, -, hY'⟩, -⟩ := hmsg'
  exact key_inj_of_shares hx (hY.trans (share_of_fresh hy)) hx'
    (hY'.trans (share_of_fresh hy')) hk

/-- **Responder side.**  Two `Bob_recv` instances `τb`, `τb'` whose messages were sent
by `Alice_recvAndSend` instances `τa`, `τa'`, with fresh exponents, commit on the same
key only if `{b, a} = {b', a'}`. -/
theorem bob_keys_inj {τa τa' τb τb' : protocolSig.TermValuation} {a b a' b' : Nat}
    (hmsg : N (bobIn τb) = N (aliceOut τa)) (hmsg' : N (bobIn τb') = N (aliceOut τa'))
    (hx : N (τa ⟨5⟩) = .fresh a) (hy : N (τb ⟨5⟩) = .fresh b)
    (hx' : N (τa' ⟨5⟩) = .fresh a') (hy' : N (τb' ⟨5⟩) = .fresh b')
    (hk : N (expT (τb ⟨6⟩) (τb ⟨5⟩)) = N (expT (τb' ⟨6⟩) (τb' ⟨5⟩))) :
    (b = b' ∧ a = a') ∨ (b = a' ∧ a = b') := by
  simp only [normTerm_sign, normTerm_format, GTerm.func.injEq, List.cons.injEq,
    true_and, and_true] at hmsg hmsg'
  obtain ⟨⟨-, -, -, hX⟩, -⟩ := hmsg
  obtain ⟨⟨-, -, -, hX'⟩, -⟩ := hmsg'
  exact key_inj_of_shares hy (hX.trans (share_of_fresh hx)) hy'
    (hX'.trans (share_of_fresh hx')) hk

/-! ## 3. Sanity checks at concrete indices -/

example :
    N (expT (expT gT (.fresh 0)) (.fresh 1)) = N (expT (expT gT (.fresh 1)) (.fresh 0)) := by
  decide

example : N (expT (expT gT (.fresh 0)) (.fresh 1)) =
    .func .exp [gT, .func .mult [.fresh 0, .fresh 1]] := by
  decide

example : N (expT (expT gT (.fresh 3)) (.fresh 3)) =
    .func .exp [gT, .func .mult [.fresh 3, .fresh 3]] := by
  decide

example :
    N (expT (expT gT (.fresh 0)) (.fresh 1)) ≠ N (expT (expT gT (.fresh 0)) (.fresh 2)) := by
  decide

example :
    N (expT (expT gT (.fresh 0)) (.fresh 0)) ≠ N (expT (expT gT (.fresh 0)) (.fresh 1)) := by
  decide

example : N (expT gT (.fresh 7)) = expT gT (.fresh 7) := by decide

/-- The exponent is the *sorted* product: order of the factors is immaterial. -/
example : N (expT gT (multT (.fresh 2) (.fresh 1))) =
    .func .exp [gT, .func .mult [.fresh 1, .fresh 2]] := by
  decide

/-- The full group is in play, not a fragment: `(g^x)^(x⁻¹) = g`. -/
example : N (expT (expT gT (.fresh 0)) (.func .inv [.fresh 0])) = gT := by decide

/-- A key is no share. -/
example : N (expT (expT gT (.fresh 0)) (.fresh 1)) ≠ N (expT gT (.fresh 0)) := by decide

/-- The agreement-data corollary at the honest run's valuations (`Properties.lean`'s
numbering: Alice `x = ~0`, Bob `y = ~1`). -/
example :
    N (aliceIn fun i => ([.fresh 2, .const "A", .const "B", .fresh 3, .fresh 4, .fresh 0,
        expT gT (.fresh 1)] : List protocolSig.GTerm).getD i.val (.const "undef")) =
      N (bobOut fun i => ([.fresh 5, .const "B", .const "A", .fresh 4, .fresh 3, .fresh 1,
        expT gT (.fresh 0)] : List protocolSig.GTerm).getD i.val (.const "undef")) := by
  decide

end TamaleanDHExample.KeyAlgebra
