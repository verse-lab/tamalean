module

public import Tamalean.Examples.DH.Model
public import Tamalean.Core
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Core
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The signed-DH model's lemmas, stated

`Model.lean` translates every rule of
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/main/dh/model/dh.spthy).
This file states that theory's source lemma and six trace lemmas in the
framework's own vocabulary: per upstream `lemma`, its formula (`…Formula`), written once, and
the statement `def … : Prop` that the formula holds modulo the model's equations.  The proofs
are assembled in `Lemmas.lean`; this file is the
statement surface, so that what is proved downstream can be read against the
upstream text without a proof script in the way.

Lexical correspondence of the property DSL with `dh.spthy`'s lemmas (the rules in
`Model.lean` keep Tamarin's own spelling): `$A` is `A`, `'c'` is `"c"`, and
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

`Tamalean/Test/Theories/DHGroupKeys.lean` pins this down: `alice_and_bob_disagree` records that
raw syntactic fact.  The regression that
matters is `alice_and_bob_agree_mod_dh`: the registry's normalizer maps both
terms to one value, so the agreement lemmas below can be stated with either
role's spelling.  `matching_running_mod_dh` and `alice_commit_normalized` check
that on the *generated* rules rather than on hand-written terms.

Since 2026-09-20 this model selects `builtins: diffie-hellman`, i.e. **Tamarin's own DH
theory**: AC multiplication of exponents with `inv`, `one` and `DH_neutral`, certified
against Lankford's thirteen rules (`Tamalean.Theories.DHGroup.top_cert`).  So the equations
are Tamarin's, and `exec` is stated modulo exactly them.  Tamarin's
per-builtin constraint solving (its DH deduction rules and normal-form conditions) has no
counterpart here; the plan search reasons about DH terms through the certified normalizer
instead (`Certified.lean`).

The model registers every upstream equation, including `verify(sign(m, k), pk(k)) = true`
(`Modulo.verifyEq_mem`), and Tamarin's implicit pairing with its two projection equations.
`registry` below is the model with the whole theory, so every statement here is modulo all of
`dh.spthy`'s equations.

## The attacker the statements are against

The lemmas are stated against the **full attacker**, which applies every function symbol,
destructors included, as Tamarin's does (`registry.withDestructorConstructions`: the registry's
rules followed by a construction rule for every destructor symbol).  The one exception is
`types`, the upstream `[sources]` lemma: it is about `KU`, the action of the steps that conclude
the attacker's knowledge fact, and is stated over the registry's non-redundant traces, where it
refines the model's source table (see `types`).
-/

@[expose] public section

namespace Tamalean.Examples.DH.Properties

open Tamalean.Core Tamalean.Examples.DH.DH

/-! ## The lemmas

Each formula and `def` below is one `lemma` of `dh.spthy`, in source order.  A trace lemma's
statement is `ModuloTheory.Holds registry.withDestructorConstructions φ` for its formula `φ`,
which is what `tamarinProperty` abbreviates; the proofs run on the formula over the base model
(`Certified.lean`), against the registry's attacker, and are carried over
(`Modulo.holds_full_of_base`). -/

/-- The formula of `lemma types [sources]`. -/
abbrev typesFormula : TraceFormula protocolSig :=
  tamarinFormula
    All y m #i.
      IN_ALICE(y, m) @ #i
        ==> (Ex #j. KU(y) @ #j & #j < #i) | (Ex #j. OUT_BOB(m) @ #j)

/-- `lemma types [sources]` — the upstream *source* lemma: the peer share Alice
accepts was either already attacker-derivable, or the whole signed message came
from the responder.

Upstream this is annotated `[sources]`, which in Tamarin means it is used to
refine the precomputed sources rather than being a property of interest.  Here
too it refines the model's source table (`DH.registry_refinedTable`, by `source_table with
[types_proved]` in `Types.lean`).

**Over the registry's non-redundant traces**, restated so by hand, unlike the other lemmas:
a helper lemma that prunes the search is needed on the traces the search refutes over, the
traces the model's criteria keep, and only there.  That is Tamarin's reading of a lemma about
`KU`, which it proves over its normal dependency graphs (`LIMITATIONS.md` §8); over every trace
a lemma about `KU` may say more.  It mentions `KU`, which the bridge to the full attacker does
not take (the two attackers do not log it alike), so it is against the registry's attacker.
Stated over `K` instead it would be another lemma, and false: Alice receives the share
`y` inside a signed message, so the attacker who forges that message sends it, and never `y`
alone (`types_over_K_false`, `Tamalean/Test/FullAttacker/Frontend.lean`). -/
def types : Prop := ModuloTheory.HoldsNonRedundant registry typesFormula

/-- The formula of `lemma ni_agreement_init`. -/
abbrev niAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma ni_agreement_init` — non-injective agreement from the initiator's
side: some responder ran on the initiator's key, or an endpoint is corrupted. -/
def niAgreementInit : Prop :=
  ModuloTheory.Holds registry.withDestructorConstructions niAgreementInitFormula

/-- The formula of `lemma i_agreement_init`. -/
abbrev iAgreementInitFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma i_agreement_init` — injective agreement: as above, plus at most one
`Commit` per key. -/
def iAgreementInit : Prop :=
  ModuloTheory.Holds registry.withDestructorConstructions iAgreementInitFormula

/-- The formula of `lemma ni_agreement_resp`. -/
abbrev niAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma ni_agreement_resp` — the responder's mirror of `niAgreementInit`. -/
def niAgreementResp : Prop :=
  ModuloTheory.Holds registry.withDestructorConstructions niAgreementRespFormula

/-- The formula of `lemma i_agreement_resp`. -/
abbrev iAgreementRespFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

/-- `lemma i_agreement_resp` — the responder's mirror of `iAgreementInit`. -/
def iAgreementResp : Prop :=
  ModuloTheory.Holds registry.withDestructorConstructions iAgreementRespFormula

/-- The formula of `lemma forward_secrecy`. -/
abbrev forwardSecrecyFormula : TraceFormula protocolSig :=
  tamarinFormula
    All A B m #i.
      Secret(A, B, m) @ #i
        ==> (not (Ex #j. K(m) @ #j))
          | (Ex #j. Corrupt(A) @ #j & #j < #i)
          | (Ex #k. Corrupt(B) @ #k & #k < #i)

/-- `lemma forward_secrecy` — the agreed key stays secret unless an endpoint was
corrupted *before* the session. -/
def forwardSecrecy : Prop :=
  ModuloTheory.Holds registry.withDestructorConstructions forwardSecrecyFormula

/-- The agreement data `<A, B, k>`, as the frontend builds it (right-nested pairs), over
the metavariables `A ?0`, `B ?1`, `k ?2`. -/
def agreed : protocolSig.GTermPattern :=
  .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]

/-- The formula of `lemma exec`, as a `TraceFormula`. -/
def execFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <| .exT ⟨0⟩ <| .exT ⟨1⟩ <|
    .and
      (.action (.ProtoAction .Commit
        [.const "R", .const "I", agreed]) ⟨0⟩)
      (.action (.ProtoAction .Commit
        [.const "I", .const "R", agreed]) ⟨1⟩)

/-- `lemma exec: exists-trace "Ex A B k #i #j. Commit('R','I',<A,B,k>) @ #i &
Commit('I','R',<A,B,k>) @ #j"` — executability, an *exists-trace* lemma: some run makes both
roles commit on one key.  Not a `tamarinProperty` (which is a forall-traces shape); it is
`ModuloTheory.Sat`, the exists-trace statement against the full attacker and modulo the same
equations, which is what the `.spthy` reader emits for an exists-trace lemma.  Proved in
`Certified.lean` by a 23-step trace that `certify` builds and the kernel checks. -/
def exec : Prop := ModuloTheory.Sat registry.withDestructorConstructions execFormula

end Tamalean.Examples.DH.Properties
