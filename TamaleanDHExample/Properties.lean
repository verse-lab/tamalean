import TamaleanDHExample.Model
import TamaleanCore.DSL
import TamaleanTheories.DH.DeterminateMatch

/-!
# The signed-DH model's lemmas, stated

`Model.lean` translates every rule of
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/main/dh/model/dh.spthy).
This file states that theory's source lemma and six trace lemmas in the
framework's own vocabulary, one `def … : Prop` per upstream `lemma`.  The proofs
live in `Proofs.lean` (trace lemmas) and `Trace.lean` (`exec`); this file is the
statement surface, so that what is proved downstream can be read against the
upstream text without a proof script in the way.

Lexical correspondence with `dh.spthy`: `$A` is `A`, `'c'` is `"c"`, and
Tamarin's `<A, B, k>` is the right-nested pair the rule frontend builds, spelled
`⟨A, ⟨B, k⟩⟩` (the property DSL has binary `⟨_, _⟩` only).

## The equation this model uses

`.spthy` declares `builtins: diffie-hellman`, so Tamarin reasons modulo the DH
theory — in particular `(g^y)^x = (g^x)^y`.  Before normalization the two roles
really do construct different syntax:

* Alice (`Alice_recvAndSend`) commits on `key = Y^x`.  When the responder's
  message is honest, `Y = "g"^y`, so her key is `exp(exp("g", y), x)`.
* Bob (`Bob_recvAndSend`) runs on `key = X^~y`.  When the initiator's message is
  honest, `X = "g"^x`, so his key is `exp(exp("g", x), y)`.

`alice_and_bob_disagree` records that raw syntactic fact.  The regression that
matters is `alice_and_bob_agree_mod_dh`: the registry's normalizer maps both
terms to one value, so the agreement lemmas below can be stated with either
role's spelling.  `matching_running_mod_dh` and `alice_commit_normalized` check
that on the *generated* rules rather than on hand-written terms.

Since 2026-09-20 this model selects `builtins: diffie-hellman`, i.e. **Tamarin's own DH
theory**: AC multiplication of exponents with `inv`, `one` and `DH_neutral`, certified
against Lankford's thirteen rules (`TamaleanTheories.DHGroup.top_cert`).  So the equations
are Tamarin's, and `Modulo.exec_modE` states `exec` modulo exactly them.  What is *not*
matched is Tamarin's per-builtin constraint solving: its dedicated DH deduction rules and
normal-form conditions have no counterpart here, so proof automation over this theory is
weaker, and the source/agreement development still runs over the exponent-commutation
fragment in `ModelComm.lean`.

One translation note: `verify/2` and `true/0` with `verify(sign(m,k), pk(k)) =
true` are declared but their equation is not registered.  No rule of the model
uses `verify` — signature checking happens by matching `In(sign(…, skB))` — and
the framework represents only destructor axioms whose right-hand side is a
variable of an argument, so a `true`-valued equation is rejected by construction
(`GRewriteRule.valid`).  Dropping an unused destructor that yields a public
constant does not strengthen or weaken the attacker.
-/

namespace TamaleanDHExample.Properties

open TamaleanCore TamaleanDHExample.DH

/-! ## Raw syntax, and equality modulo DH -/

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
    registry.theory.TermEq
      (aliceKey (.fresh 0) (.fresh 1))
      (bobKey (.fresh 0) (.fresh 1)) := by decide

/-- The disagreement is exactly exponent commutativity: the keys agree on the
base and on the *multiset* of exponents, and differ only in their order. -/
example :
    aliceKey (.fresh 0) (.fresh 1) = .func .exp [.func .exp [gT, .fresh 1], .fresh 0] ∧
    bobKey (.fresh 0) (.fresh 1) = .func .exp [.func .exp [gT, .fresh 0], .fresh 1] :=
  ⟨rfl, rfl⟩

/-! ### Normalized observations, read off the generated rules

Not an assertion about two hand-written terms: the honest run is instantiated on
the rules the frontend produced, and the two actions it emits are computed. -/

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

/-- Raw evaluation alone still sees different syntax.  This theorem is
intentionally about `.eval`, not the `.evalT` operation the registry semantics
uses. -/
theorem no_matching_running :
    (GAction.ProtoAction (Sig := protocolSig) .Running
      [.const "I", .const "R",
       .func .pair [agentA, .func .pair [agentB, aliceKey xT yT]]])
      ≠ (Bob_recvAndSendRule.actions.getD 1 dfltAct).eval bobVal := by decide

/-- At the actual theory boundary, Bob's generated `Running` action matches a
query written with Alice's spelling of the shared key. -/
theorem matching_running_mod_dh :
    (Bob_recvAndSendRule.actions.getD 1 dfltAct).evalT registry.theory bobVal
      = registry.theory.normAction
          (.ProtoAction .Running
            [.const "I", .const "R",
             .func .pair [agentA, .func .pair [agentB, aliceKey xT yT]]]) := by
  decide

/-- Alice's generated `Commit` is normalized at rule evaluation too. -/
theorem alice_commit_normalized :
    (Alice_recvAndSendRule.actions.getD 3 dfltAct).evalT registry.theory aliceVal
      = registry.theory.normAction
          (.ProtoAction .Commit
            [.const "I", .const "R",
             .func .pair [agentA, .func .pair [agentB, bobKey xT yT]]]) := by
  decide

/-! ## The lemmas

Each `def` below is one `lemma` of `dh.spthy`, in source order. -/

/-- `lemma types [sources]` — the upstream *source* lemma: the peer share Alice
accepts was either already attacker-derivable, or the whole signed message came
from the responder.

Upstream this is annotated `[sources]`, which in Tamarin means it is used to
refine the precomputed sources rather than being a property of interest.  The
framework's corresponding device is a `SourceRefinement` (see `Sources.lean`);
stating it *also* as a trace property, as here, is what lets it be proved and
read like the other lemmas. -/
def types : Prop :=
  tamarinProperty
    All y m #i.
      IN_ALICE(y, m) @ #i
        ==> (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)

/-- `lemma ni_agreement_init` — non-injective agreement from the initiator's
side: some responder ran on the initiator's key, or an endpoint is corrupted. -/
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
          | (Ex #k. Corrupt(B) @ #k & #k < #i)

/-- `lemma exec` — executability, an *exists-trace* lemma: some run makes both
roles commit on one key.  Not a `tamarinProperty` (which is a forall-traces
shape); this is the `existsTrace` form.  Proved in `Trace.lean` by an explicit
23-step witness. -/
def exec : Prop :=
  registry.existsTrace (fun dt =>
    ∃ (i j : Nat) (a b k : protocolSig.GTerm),
      registry.actionAtIdx dt
        (.ProtoAction .Commit
          [.const "R", .const "I", .func .pair [a, .func .pair [b, k]]]) i ∧
      registry.actionAtIdx dt
        (.ProtoAction .Commit
          [.const "I", .const "R", .func .pair [a, .func .pair [b, k]]]) j)

end TamaleanDHExample.Properties
