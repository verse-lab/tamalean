import TamaleanCore.DSL
import TamaleanTheories.DH.DeterminateMatch
import TamaleanMinimalExample.DhTranslated

/-!
# The DH model's lemmas, stated against the normalized translated theory

`DhTranslated.lean` translates every rule of
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/main/dh/model/dh.spthy).
This file states its source lemma and six trace lemmas in the framework's own
vocabulary.  The translated registry selects the DH normalizer, so rule
instances, trace/state observations, message equality, and registry-aware
queries all compare normal forms syntactically.

## The equation used by this model

`.spthy` declares `builtins: diffie-hellman`, so Tamarin reasons modulo the DH
theory — in particular `(g^y)^x = (g^x)^y`.  Before normalization the two roles
do construct different syntax:

* Alice (`Alice_recvAndSend`) commits on `key = Y^x`.  When the responder's message
  is honest, `Y = "g"^y`, so her key is `exp(exp("g", y), x)`.
* Bob (`Bob_recvAndSend`) runs on `key = X^~y`.  When the initiator's message is
  honest, `X = "g"^x`, so his key is `exp(exp("g", x), y)`.

`alice_and_bob_disagree` records that raw syntactic fact.  The important regression is
`alice_and_bob_agree_mod_dh`: the registry normalizer maps both terms to one value.
The generated-rule regressions below likewise show that Bob's normalized `Running`
does carry the key queried by Alice's normalized `Commit`.

This is deliberately not a claim that Tamalean implements every equation in
Tamarin's full DH message theory.  The current signature and certified normalizer
cover exponent towers modulo permutation of exponents.  That is the fragment used by
this translated model; exponent multiplication, inverses, and other DH operators are
not represented here.

Two smaller translation notes, neither of them the blocker:

* `verify/2` and `true/0` with `verify(sign(m,k), pk(k)) = true` are dropped.  No rule
  of the model uses `verify` — signature checking happens by pattern matching on
  `In(sign(…, skB))` — and the framework represents only destructor axioms whose
  right-hand side is a variable of an argument, so a `true`-valued equation is rejected
  by construction (`GRewriteRule.valid`).  Dropping an unused destructor that yields a
  public constant does not weaken the attacker.
* `lemma types [sources]` is not a trace property but a Tamarin *source* lemma; its
  analogue here is a `SourceRefinement`, so it is listed below as scope, not as a
  `tamarinProperty`.
-/

namespace TamaleanMinimalExample.DhProperties

open TamaleanCore Dh

/-! ## Raw syntax and equality modulo DH -/

private def gT : protocolSig.GTerm := .const "g"

/-- The initiator's key after an honest run: `Y^x` with `Y = "g"^y`. -/
def aliceKey (x y : protocolSig.GTerm) : protocolSig.GTerm :=
  .func .exp [.func .exp [gT, y], x]

/-- The responder's key after the same run: `X^~y` with `X = "g"^x`. -/
def bobKey (x y : protocolSig.GTerm) : protocolSig.GTerm :=
  .func .exp [.func .exp [gT, x], y]

/-- Before the theory boundary, the two parties' keys are distinct syntax. -/
theorem alice_and_bob_disagree :
    aliceKey (.fresh 0) (.fresh 1) ≠ bobKey (.fresh 0) (.fresh 1) := by decide

/-- The registry selected by `builtins: diffie-hellman` identifies the keys by
normalizing both to the same exponent tower. -/
theorem alice_and_bob_agree_mod_dh :
    Dh.registry.theory.TermEq
      (aliceKey (.fresh 0) (.fresh 1))
      (bobKey (.fresh 0) (.fresh 1)) := by decide

/-- The disagreement is exactly exponent commutativity: the keys agree on the base and
on the *multiset* of exponents, and differ only in their order. -/
example :
    aliceKey (.fresh 0) (.fresh 1) = .func .exp [.func .exp [gT, .fresh 1], .fresh 0] ∧
    bobKey (.fresh 0) (.fresh 1) = .func .exp [.func .exp [gT, .fresh 0], .fresh 1] :=
  ⟨rfl, rfl⟩

/-! ### Normalized observations, read off the generated rules

Not an assertion about two hand-written terms: the honest run is instantiated on the
rules the frontend produced, and the two actions it emits are computed. -/

private def agentA : protocolSig.GTerm := .const "A"
private def agentB : protocolSig.GTerm := .const "B"
/-- Alice's exponent `~x`. -/
private def xT : protocolSig.GTerm := .fresh 0
/-- Bob's exponent `~y`. -/
private def yT : protocolSig.GTerm := .fresh 1
private def gPow (e : protocolSig.GTerm) : protocolSig.GTerm := .func .exp [gT, e]

/-- `Alice_recvAndSend` in the honest run: `ridA ?0, A ?1, B ?2, skA ?3, skB ?4,
x ?5, Y ?6`, with the responder's honest `Y = "g"^~y`. -/
private def aliceVal : protocolSig.TermValuation := fun id =>
  ([.fresh 2, agentA, agentB, .fresh 3, .fresh 4, xT, gPow yT] :
    List protocolSig.GTerm).getD id.val (.const "undef")

/-- `Bob_recvAndSend` in the same run: `ridB ?0, B ?1, A ?2, skB ?3, skA ?4,
y ?5, X ?6`, with the initiator's honest `X = "g"^~x`. -/
private def bobVal : protocolSig.TermValuation := fun id =>
  ([.fresh 5, agentB, agentA, .fresh 4, .fresh 3, yT, gPow xT] :
    List protocolSig.GTerm).getD id.val (.const "undef")

private def dfltAct : GActionPattern protocolSig := .ProtoAction .Commit []

-- the action positions the two theorems below select
example : Alice_recvAndSendRule.actions.length = 4 := rfl
example : Bob_recvAndSendRule.actions.length = 2 := rfl

/-- Raw pattern evaluation, before the theory boundary, gives Alice `(g^y)^x`. -/
theorem alice_commits_on_aliceKey :
    (Alice_recvAndSendRule.actions.getD 3 dfltAct).eval aliceVal
      = .ProtoAction .Commit
          [.const "I", .const "R",
           .func .pair [agentA, .func .pair [agentB, aliceKey xT yT]]] := by decide

/-- Raw pattern evaluation, before the theory boundary, gives Bob `(g^x)^y`. -/
theorem bob_runs_on_bobKey :
    (Bob_recvAndSendRule.actions.getD 1 dfltAct).eval bobVal
      = .ProtoAction .Running
          [.const "I", .const "R",
           .func .pair [agentA, .func .pair [agentB, bobKey xT yT]]] := by decide

/-- Raw evaluation alone still sees different syntax.  This theorem is intentionally
about `.eval`, not the `.evalT` operation used by the registry semantics. -/
theorem no_matching_running :
    (GAction.ProtoAction (Sig := protocolSig) .Running
      [.const "I", .const "R",
       .func .pair [agentA, .func .pair [agentB, aliceKey xT yT]]])
      ≠ (Bob_recvAndSendRule.actions.getD 1 dfltAct).eval bobVal := by decide

/-- At the actual theory boundary, Bob's generated `Running` action matches a query
written with Alice's spelling of the shared key. -/
theorem matching_running_mod_dh :
    (Bob_recvAndSendRule.actions.getD 1 dfltAct).evalT Dh.registry.theory bobVal
      = Dh.registry.theory.normAction
          (.ProtoAction .Running
            [.const "I", .const "R",
             .func .pair [agentA, .func .pair [agentB, aliceKey xT yT]]]) := by
  decide

/-- Alice's generated `Commit` is normalized at rule evaluation too. -/
theorem alice_commit_normalized :
    (Alice_recvAndSendRule.actions.getD 3 dfltAct).evalT Dh.registry.theory aliceVal
      = Dh.registry.theory.normAction
          (.ProtoAction .Commit
            [.const "I", .const "R",
             .func .pair [agentA, .func .pair [agentB, bobKey xT yT]]]) := by
  decide

/-! ## The lemmas

Stated verbatim from `dh.spthy`, with `<A, B, k>` as the frontend builds it
(right-nested `pair`), and `$A` written `A`.  This module checks their encoding and
the key-equality prerequisite; proving the protocol properties remains a separate
trace-proof task. -/

/-- `lemma ni_agreement_init` — non-injective agreement from the initiator's side:
some responder ran on the initiator's key, or an endpoint is corrupted. -/
def niAgreementInit : Prop :=
  tamarinProperty
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma i_agreement_init` — injective agreement: as above, plus at most one
`Commit` per key. -/
def iAgreementInit : Prop :=
  tamarinProperty
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma ni_agreement_resp` — the responder's mirror of `niAgreementInit`. -/
def niAgreementResp : Prop :=
  tamarinProperty
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma i_agreement_resp` — the responder's mirror of `iAgreementInit`. -/
def iAgreementResp : Prop :=
  tamarinProperty
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma forward_secrecy` — the agreed key stays secret unless an endpoint was
corrupted *before* the session. -/
def forwardSecrecy : Prop :=
  tamarinProperty
    All A B m #i.
      Secret(A, B, m) @ #i
        ==> (not (Ex #j. K(m) @ #j))
          | (Ex #j. Corrupt(A) @ #j & #j < #i)
          | (Ex #j. Corrupt(B) @ #j & #j < #i)

/-- `lemma exec` — executability, an *exists-trace* lemma: some run makes both roles
commit on one key.  Not a `tamarinProperty` (which is a forall-traces shape); this is
the `existsTrace` form, as `SpthyLemmas.executable` is for MinimalPSK. -/
def exec : Prop :=
  registry.existsTrace (fun dt =>
    ∃ (i j : Nat) (A B k : protocolSig.GTerm),
      dt.actionAtIdx (.ProtoAction .Commit
        [.const "R", .const "I", .func .pair [A, .func .pair [B, k]]]) i ∧
      dt.actionAtIdx (.ProtoAction .Commit
        [.const "I", .const "R", .func .pair [A, .func .pair [B, k]]]) j)

/-! ## Status

| `dh.spthy` lemma | here | blocked by |
| --- | --- | --- |
| `types [sources]` | a `SourceRefinement`, not a trace property | out of scope for this file |
| `exec` | `exec` | construct the full honest witness trace |
| `ni_agreement_init` | `niAgreementInit` | protocol trace proof/search |
| `i_agreement_init` | `iAgreementInit` | protocol trace proof/search and commit uniqueness |
| `ni_agreement_resp` | `niAgreementResp` | protocol trace proof/search |
| `i_agreement_resp` | `iAgreementResp` | protocol trace proof/search and commit uniqueness |
| `forward_secrecy` | `forwardSecrecy` | secrecy proof in the supported DH fragment |

All six trace lemmas are well-formed and elaborate.  This file does not claim proofs
of them.  It does establish the prerequisite that used to fail in the free algebra:
`alice_and_bob_agree_mod_dh`, `matching_running_mod_dh`, and
`alice_commit_normalized` show that the generated honest-role observations use the
same syntactic normal form. -/

/-! ## Routing: which positions a search may invert at

`TamaleanTheories.DH.Determinate` decides where matching still pins the valuation modulo
exponent commutativity.  Read off the *generated* rules, it separates this model's
positions exactly — which is what makes "route rather than guess" a plan rather than a
hope. -/

section Routing

open TamaleanTheories.DH

/-- The term Alice receives, projected out of the generated rule. -/
def aliceInTerm : protocolSig.GTermPattern :=
  match Alice_recvAndSendRule.premises.getD 1 (.In (.metaVar ⟨0⟩)) with
  | .In t => t
  | _ => .metaVar ⟨0⟩

/-- The argument of Alice's `Commit`, likewise. -/
def aliceCommitArg : protocolSig.GTermPattern :=
  match Alice_recvAndSendRule.actions.getD 3 dfltAct with
  | .ProtoAction _ [_, _, t] => t
  | _ => .metaVar ⟨0⟩

/-- Inverting through the **message** is safe: its exponent positions are `"g"^x` and a
bare variable, and neither can absorb an exponent. -/
example : Determinate Fun.exp aliceInTerm = true := by decide

/-- Inverting through the **key** is not: `Y^x` has a metavariable in base position, so
two different `(Y, x)` give one normal form. -/
example : Determinate Fun.exp aliceCommitArg = false := by decide

end Routing

end TamaleanMinimalExample.DhProperties
