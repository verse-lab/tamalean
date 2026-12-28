module

public import Tamalean.Examples.DH.Types
public import Tamalean.Examples.DH.Modulo
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Examples.DH.Modulo

/-!
# The other six lemmas of `dh.spthy`

Each theorem below is a lemma of the file, as the reader states it (`Dh.Lemmas`): against the
textbook attacker, which applies every function symbol, destructors included, and modulo every
equation of the file (`Modulo.dhE`).  The statements are over equivalence classes of terms and
consult no normalizer (`ModuloTheory.Holds`, `ModuloTheory.Sat`).  `certify` proves each over the
model's table refined by `types` (`Types.lean`), as Tamarin proves them over its sources refined by
the sources lemma, with no ranking, no hint and no proof written by hand; the kernel checks every
plan and every trace.

| lemma | kind | proof | Tamarin 1.12.0 |
|---|---|---|---|
| `exec` | exists-trace (a trace is built and checked) | `certify 52` | 11 steps |
| `ni_agreement_init` | non-injective agreement, initiator | `certify` | 7 steps |
| `i_agreement_init` | injective agreement, initiator | `certify 60` | 33 steps |
| `ni_agreement_resp` | non-injective agreement, responder | `certify` | 15 steps |
| `i_agreement_resp` | injective agreement, responder | `certify 60` | 53 steps |
| `forward_secrecy` | forward secrecy of the key | `certify` | 117 steps |

`certify` searches and checks against the registry's attacker, and takes an all-traces lemma from
the textbook attacker there through the bridge (`TextbookAttacker.holds_iff`), whose condition
on the formula the kernel decides; the bridge one way takes a trace of the registry's attacker to
one of the textbook attacker (`TextbookAttacker.sat_of_sat`), which proves `exec`.

The exists-trace lemma `exec` is proved by a trace that `certify` builds, with no trace written
out: the search for a proof of the formula's negation stops at the first leaf whose trace
satisfies the formula (`Search.certifyData`).  The trace is the honest run, with each message
relayed by the attacker's `irecv`, `coerce` and `isend` (`Modulo.honestRun` writes it out).

The contradiction that closes each non-injective proof is the one Tamarin finds by
unification: Alice's key `Y^x` and Bob's key `X^y`, with `Y = 'g'^y` and `X = 'g'^x` among
the branch's equations, are the same DH term.  The checker sees it by substituting the
equations and comparing the open terms modulo the theory (`Refutation.Checker.openContra`).
The injective proofs add the counterpart of Tamarin's split on the unifiers of the two
sessions' keys `(g^y₁)^x₁ = (g^y₂)^x₂`: one case per way of identifying the nonces under
which the two sides are equal modulo the theory (`Reduction.splitAtoms`; the others are
dropped by the checker), each closed by nonce uniqueness and the linear session state
(`freshUnique`, `consumerCollide`).

The sources are the model's table refined by `types`, Tamarin's refined sources
(`Dh.registry_refinedTable`): for a signature, the construction, and the receipt of Alice's or
Bob's signed output with the sender's session solved; for a fresh name, `Corrupt_Ltk`'s output
received, or the attacker's own name; and the table of the model's premise goals.  The table's
entries are plans the kernel checks, citing `types`' theorem.

This file is also the regression test for the sources, the checker's theory-aware closers
(`openContra`, `sortedClash`, `atomDistinctClash`), the nonce split and the step merge
(`nodeEq`): if the search or the sources change so that a plan is no longer found, it
stops building.

Every theorem below has axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DH.Proofs

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

/-- **`lemma exec: exists-trace`**, by a trace that `certify` builds and the kernel checks:

    Ex #i #j A B k. Commit('R', 'I', <A, B, k>)@i & Commit('I', 'R', <A, B, k>)@j
-/
theorem exec : Lemmas.exec := by
  certify 52

/-- `exec`, taken to the textbook attacker by the model's bridge and unfolded: a valid trace of
the textbook attacker modulo `dhE` in which the class of `Commit('R', 'I', <a, <b, k>>)` occurs
at `i` and that of `Commit('I', 'R', <a, <b, k>>)` at `j`. -/
theorem exec_unfolded :
    existsTraceE registry.textbook.rules Modulo.dhE fun dt =>
      ∃ (i j : Nat) (a b k : protocolSig.GTerm),
        dt.actionAtIdx Modulo.dhE
          (Quot.mk (GAction.EqModE (Sig := protocolSig) Modulo.dhE)
            (.ProtoAction .Commit
              [.const "R", .const "I", .func Fun.pair [a, .func Fun.pair [b, k]]])) i ∧
        dt.actionAtIdx Modulo.dhE
          (Quot.mk (GAction.EqModE (Sig := protocolSig) Modulo.dhE)
            (.ProtoAction .Commit
              [.const "I", .const "R", .func Fun.pair [a, .func Fun.pair [b, k]]])) j := by
  obtain ⟨dt, htr, hfu, i, j, a, -, b, -, k, -, hi, hj⟩ :=
    (model_sat_iff (by decide +kernel)).mp exec
  exact ⟨dt, htr, hfu, i, j, a, b, k, hi, hj⟩

/-- **`lemma ni_agreement_init`**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify

/-- **`lemma i_agreement_init`**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> ((Ex #j. Running('I', 'R', <A, B, x>)@j)
            & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify 60

/-- **`lemma ni_agreement_resp`**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> (Ex #j. Running('R', 'I', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_resp : Lemmas.ni_agreement_resp := by
  certify

/-- **`lemma i_agreement_resp`**:

    All A B x #i. Commit('R', 'I', <A, B, x>)@i
      ==> ((Ex #j. Running('R', 'I', <A, B, x>)@j)
            & (All #ii. Commit('R', 'I', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_resp : Lemmas.i_agreement_resp := by
  certify 60

/-- **`lemma forward_secrecy`**: the agreed key stays secret unless an endpoint was corrupted
before the claim:

    All #i A B m. Secret(A, B, m)@i
      ==> (not (Ex #j. K(m)@j)) | (Ex #j. Corrupt(A)@j & j < i) | (Ex #j. Corrupt(B)@j & j < i)
-/
theorem forward_secrecy : Lemmas.forward_secrecy := by
  certify

end Tamalean.Examples.DH.Proofs
