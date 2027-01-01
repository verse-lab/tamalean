module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The DH model: the two roles' keys, raw and modulo DH

Alice's and Bob's spellings of the shared key differ as syntax and agree modulo the DH theory, on
hand-written terms and on the observations of the generated rules.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHGroupKeys

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

/-! ## Raw syntax, and equality modulo DH -/

private def gT : protocolSig.GTerm := .const "g"

/-- The initiator's key after an honest run: `Y^x` with `Y = "g"^y`. -/
def aliceKey (x y : protocolSig.GTerm) : protocolSig.GTerm :=
  .func Fun.exp [.func Fun.exp [gT, y], x]

/-- The responder's key after the same run: `X^~y` with `X = "g"^x`. -/
def bobKey (x y : protocolSig.GTerm) : protocolSig.GTerm :=
  .func Fun.exp [.func Fun.exp [gT, x], y]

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
    aliceKey (.fresh 0) (.fresh 1) = .func Fun.exp [.func Fun.exp [gT, .fresh 1], .fresh 0] ∧
    bobKey (.fresh 0) (.fresh 1) = .func Fun.exp [.func Fun.exp [gT, .fresh 0], .fresh 1] :=
  ⟨rfl, rfl⟩

/-! ### Normalized observations, read off the generated rules

Not an assertion about two hand-written terms: the honest run is instantiated on
the rules the frontend produced, and the two actions it emits are computed. -/

def agentA : protocolSig.GTerm := .const "A"
def agentB : protocolSig.GTerm := .const "B"
/-- Alice's exponent `~x`. -/
def xT : protocolSig.GTerm := .fresh 0
/-- Bob's exponent `~y`. -/
def yT : protocolSig.GTerm := .fresh 1
private def gPow (e : protocolSig.GTerm) : protocolSig.GTerm := .func Fun.exp [gT, e]

/-- `Alice_recvAndSend` in the honest run: `ridA ?0, A ?1, B ?2, skA ?3, skB ?4,
x ?5, Y ?6`, with the responder's honest `Y = "g"^~y`. -/
def aliceVal : protocolSig.TermValuation := fun id =>
  ([.fresh 2, agentA, agentB, .fresh 3, .fresh 4, xT, gPow yT] :
    List protocolSig.GTerm).getD id.val (.const "undef")

/-- `Bob_recvAndSend` in the same run: `ridB ?0, B ?1, A ?2, skB ?3, skA ?4,
y ?5, X ?6`, with the initiator's honest `X = "g"^~x`. -/
def bobVal : protocolSig.TermValuation := fun id =>
  ([.fresh 5, agentB, agentA, .fresh 4, .fresh 3, yT, gPow xT] :
    List protocolSig.GTerm).getD id.val (.const "undef")

def dfltAct : GActionPattern protocolSig := .ProtoAction .Commit []

-- the action positions the two theorems below select
example : Alice_recvAndSendRule.actions.length = 4 := rfl
example : Bob_recvAndSendRule.actions.length = 2 := rfl

/-- Raw pattern evaluation, before the theory boundary, gives Alice `(g^y)^x`. -/
theorem alice_commits_on_aliceKey :
    (Alice_recvAndSendRule.actions.getD 3 dfltAct).eval aliceVal
      = .ProtoAction .Commit
          [.const "I", .const "R",
           .func Fun.pair [agentA, .func Fun.pair [agentB, aliceKey xT yT]]] := by decide

/-- Raw pattern evaluation, before the theory boundary, gives Bob `(g^x)^y`. -/
theorem bob_runs_on_bobKey :
    (Bob_recvAndSendRule.actions.getD 1 dfltAct).eval bobVal
      = .ProtoAction .Running
          [.const "I", .const "R",
           .func Fun.pair [agentA, .func Fun.pair [agentB, bobKey xT yT]]] := by decide

/-- Raw evaluation alone still sees different syntax.  This theorem is
intentionally about `.eval`, not the `.evalT` operation the registry semantics
uses. -/
theorem no_matching_running :
    (GAction.ProtoAction (Sig := protocolSig) .Running
      [.const "I", .const "R",
       .func Fun.pair [agentA, .func Fun.pair [agentB, aliceKey xT yT]]])
      ≠ (Bob_recvAndSendRule.actions.getD 1 dfltAct).eval bobVal := by decide

/-- At the actual theory boundary, Bob's generated `Running` action matches a
query written with Alice's spelling of the shared key. -/
theorem matching_running_mod_dh :
    (Bob_recvAndSendRule.actions.getD 1 dfltAct).evalT registry.theory bobVal
      = registry.theory.normAction
          (.ProtoAction .Running
            [.const "I", .const "R",
             .func Fun.pair [agentA, .func Fun.pair [agentB, aliceKey xT yT]]]) := by
  decide

/-- Alice's generated `Commit` is normalized at rule evaluation too. -/
theorem alice_commit_normalized :
    (Alice_recvAndSendRule.actions.getD 3 dfltAct).evalT registry.theory aliceVal
      = registry.theory.normAction
          (.ProtoAction .Commit
            [.const "I", .const "R",
             .func Fun.pair [agentA, .func Fun.pair [agentB, bobKey xT yT]]]) := by
  decide

end Tamalean.Test.Theories.DHGroupKeys
