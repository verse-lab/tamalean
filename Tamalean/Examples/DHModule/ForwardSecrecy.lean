module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model
public import Tamalean.Metatheory.Theories.DHModule.Honest

/-!
# Forward secrecy over the module, over every trace

`forward_secrecy` of `dh.spthy`, over the module of group elements over the ring of exponents,
against the textbook attacker, over every trace and modulo every equation of the model, proved
by `certify_all_traces`, which crosses the bridge from the textbook attacker to the registry's
attacker (`registryTextbook`) and searches there, with the sources the frontend registers for the
model (the exposure analysis's, of fresh names and of protocol symbols) and a helper lemma proved
here by hand against the registry's attacker:

    lemma honest_key_secret:
      "All Y m A B k #i #j #l.
         IN_ALICE(Y, m) @ #i & OUT_BOB(m) @ #j & Secret(A, B, k) @ #i & K(k) @ #l ==> F"

When the message Alice accepted is one Bob sent, her key is never known.  The helper stays on the
layer where it is proved, the registry's attacker over every trace (`honestKeyFormula.Holds
registry`), the layer the search runs on once across the bridge; `certify_all_traces` takes it
there as a reusable lemma (`ReusableLemma.ofHolds`).

* **The helper** is entered by `refute_enter`; the step tactics follow Alice's and Bob's sessions
  to the leaf where the attacker knows `'g'^(~x * ~y)` (`KU`), `~x` drawn by `Alice_send` and `~y`
  by `Bob_recvAndSend`.  `refute_enter` enters the helper over the traces the model's criteria
  keep; there the steps reach that leaf and leave it open, as over every trace.  It is closed in
  Lean's context by the module's forward invariant
  (`Honest.key_unknown`): every term the attacker knows has, in each monomial of each exponent,
  at most one of these two names, of degree 1, and the key's `~x * ~y` has two.  The invariant is
  proved once for the theory (`Metatheory/Theories/DHModule/Honest.lean`); what the model adds is its table,
  computed by `leastTable` and checked by the kernel (`table_valid`).
* **The two roles' signatures** come from the model's source of `sign`: at the attacker's
  knowledge of a signature, it gives Alice's or Bob's signed output before the step that logs it,
  or the attacker's construction of the signature, after its knowledge of the key.  Both are
  orders in the graph.  So the attacker's construction needs the key before the signature was
  received, and the key's one way out, `Corrupt_Ltk`'s output, comes before the session, which
  the lemma's conclusion allows; a corruption after the session gives no case of its own.  The
  roles' outputs reach the helper's premises: Bob's session in Alice's case, and in Bob's case
  Alice's, whose `IN_ALICE` and `Secret` carry the same key modulo the module.

The plan of `forward_secrecy` has 143 nodes and 36 leaves; without the helper the search runs out
of fuel on a chain of the theory's deconstructions.

Tamarin proves this lemma of `dh.spthy` under its normal-form conditions
(`hasForbiddenExp`, `hasForbiddenKD`) and the file's `types` lemma; over every trace these are not
available, and the invariant states their effect for this goal.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.ForwardSecrecy

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.InvariantCover
  Tamalean.Engine.InvariantCover Tamalean.Metatheory.Refutation.Leaf Tamalean.Engine.Refutation.Leaf
open Tamalean.Metatheory.Theories.DHModule.Honest Tamalean.Examples.DHModule.Dh

/-! ## The invariant's table -/

/-- The rules whose fresh names are honest: the two ephemerals. -/
def names : List String := ["Alice_send", "Bob_recvAndSend"]

/-- The module's domain at this model's carrier. -/
abbrev domain : CoverDomain protocolSig Cls :=
  Tamalean.Metatheory.Theories.DHModule.Honest.domain theorySymbols (flatHeads theorySymbols equationRules)
    registry.theory.argwise (fun _ => false)

/-- The table of the protocol's state facts, computed. -/
def table : PosTable protocolSig Cls := leastTable domain names registry.rules

/-- **The kernel checks the table** against every rule of the registry, the attacker's
included. -/
theorem table_valid : coverCheck domain names table registry.rules = true := by decide +kernel

theorem carrier : Carrier registry.theory theorySymbols (flatHeads theorySymbols equationRules) :=
  Carrier.ofWithDestructors theorySymbols equationRules _ _

theorem payload : registry.freshPayloadCheck = true := by decide +kernel

theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide +kernel)

/-! ## The helper -/

/-- `honest_key_secret`, with conclusion `F`. -/
abbrev honestKeyFormula : TraceFormula protocolSig :=
  .allM .msg ⟨0⟩ <| .allM .msg ⟨1⟩ <| .allM .msg ⟨2⟩ <| .allM .msg ⟨3⟩ <| .allM .msg ⟨4⟩ <|
  .allT ⟨0⟩ <| .allT ⟨1⟩ <| .allT ⟨2⟩ <| .imp
    (.and (.action (.ProtoAction .IN_ALICE [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩) <|
     .and (.action (.ProtoAction .OUT_BOB [.metaVar ⟨1⟩]) ⟨1⟩) <|
     .and (.action (.ProtoAction .Secret [.metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]) ⟨0⟩)
          (.action (.K (.metaVar ⟨4⟩)) ⟨2⟩))
    .ff

/-- **The helper, over every trace**: when the message Alice accepted is one Bob sent, her key is
never known.  The steps reach the attacker's `KU` of `'g'^(~x * ~y)`; `realize` states the
leaf's constraints as hypotheses, and the module's invariant closes it.  Its premises are found
among them by their form, with no unfolding: the key's `KU` first, which fixes the two names,
then the steps that consumed them; so the proof does not name `realize`'s hypotheses, and does
not depend on their number or order. -/
theorem honest_key_secret : honestKeyFormula.Holds registry := by
  refute_enter
  origin IN_ALICE
  origin OUT_BOB
  origin K #2
  iterate 8 chase
  realize
  apply key_unknown registry carrier rfl table_valid payload frFromFresh htr hfu
  case hk => dsimp only [theorySymbols]; with_reducible assumption
  case hx => with_reducible assumption
  case hy => with_reducible assumption
  all_goals first | with_reducible assumption | rfl

/-! ## Forward secrecy -/

/-- **`lemma forward_secrecy`, against the textbook attacker, over every trace, modulo the module
and the model's equations**:

    All #i A B m. Secret(A, B, m)@i
      ==> (not (Ex #j. K(m)@j)) | (Ex #j. Corrupt(A)@j & j < i) | (Ex #j. Corrupt(B)@j & j < i)
-/
theorem forward_secrecy : Lemmas.forward_secrecy := by
  certify_all_traces with [ReusableLemma.ofHolds honest_key_secret]

/-- Without the helper the search runs out of fuel on a chain of the theory's deconstructions. -/
example : Lemmas.forward_secrecy := by
  fail_if_success certify_all_traces
  exact forward_secrecy

/-- info: 'Tamalean.Examples.DHModule.ForwardSecrecy.honest_key_secret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms honest_key_secret

/-- info: 'Tamalean.Examples.DHModule.ForwardSecrecy.forward_secrecy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forward_secrecy

end Tamalean.Examples.DHModule.ForwardSecrecy
