module

public import Tamalean.Examples.DH.PossibilityLaw
public import Tamalean.Examples.DH.Properties
public import Tamalean.Examples.DH.Modulo
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.DH.PossibilityLaw
meta import Tamalean.Examples.DH.Properties
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# `dh.spthy`'s security lemmas and `exec`, found by the search

`certify` finds the refutation plans of the five security lemmas of `dh.spthy` and the kernel
checks them, over `DH.baseRegistry`, on the formulas of `Properties.lean`; the result is then
transferred to the upstream statements, which are the same formulas' statements against the full
attacker of `DH.registry` (`Modulo.holds_full_of_base`: the conservativity of the verify
equation, then the bridge to the attacker that also applies destructors).  `Lemmas.lean`
collects all seven lemmas.

The exists-trace lemma `exec` is proved by a trace that `certify` builds, with no trace written
out: the search for a proof of the formula's negation stops at the first leaf whose trace
satisfies the formula (`Search.witnessData`).  It runs over `DH.baseRegistry`, whose sources
it has (`GroundBase`, which the frontend declares), and the kernel checks the trace over
`DH.registry` itself, so no transfer is needed: a trace of the registry's attacker is one of the
full attacker's (the inclusion).  The trace has 23 steps: the honest run, with each message
relayed by the attacker's `irecv`, `coerce` and `isend`.  It needs fuel 29: at the default fuel
the first branch runs out before it solves the chain to Alice's share.

The `…_base` theorems are intermediate statements, against the attacker of the base model, which
is where the search and the checker work, and over the base model's equations; a lemma of
`dh.spthy` is the statement it is transferred to.

The contradiction that closes each non-injective proof is the one Tamarin finds by
unification: Alice's key `Y^x` and Bob's key `X^y`, with `Y = 'g'^y` and `X = 'g'^x` among
the branch's equations, are the same DH term.  The checker sees it by substituting the
equations and comparing the open terms modulo the theory (`Refutation.Checker.openContra`).
The injective proofs add the counterpart of Tamarin's split on the unifiers of the two
sessions' keys `(g^y₁)^x₁ = (g^y₂)^x₂`: one case per way of identifying the nonces under
which the two sides are equal modulo the theory (`Reduction.splitAtoms`; the others are
dropped by the checker), each closed by nonce uniqueness and the linear session state
(`freshUnique`, `consumerCollide`).

All five lemmas use only the model's graph sources (`PossibilityLaw.lean`): the source of a
signature, Tamarin's refined source (the table entry of `KU(sign(?0, ?1))` refined by `dh.spthy`'s
`types`, `PossibilityLaw.signatureTable`: the construction, and the receipt of Alice's or Bob's
signed output with the sender's session solved), and two sources of `KU`.  For an honest fresh
name, the
exposure analysis (`Tamalean.Core.Exposure`, with the carrier's law from
`DHGroup.exposureLaw_withDestructors`) gives a registered key the single source "`Corrupt_Ltk`
output it", as Tamarin's precomputed source does.  For an honest DH key `('g'^~y)^~x`, the
possibility analysis (`Tamalean.Theories.DHGroup.PossCover`, an invariant of the attacker's
knowledge checked over every rule) gives no source at all, which is what closes
`forward_secrecy`.  None of the three is a proof about this protocol: the model supplies tables
that `decide` checks.

This file is also the regression test for the sources, the checker's theory-aware closers
(`openContra`, `sortedClash`, `atomDistinctClash`), the nonce split and the step merge
(`nodeEq`): if the search or the sources change so that a plan is no longer found, it
stops building.
-/

public section

namespace Tamalean.Examples.DH.Certified

open Tamalean.Core Tamalean.Examples.DH

/-- `ni_agreement_init`, in the checker's reading over the base model, by plan search. -/
theorem niAgreementInit_base :
    ModuloTheory.Holds DH.baseRegistry Properties.niAgreementInitFormula := by
  certify

/-- `ni_agreement_resp`, in the checker's reading over the base model, by plan search. -/
theorem niAgreementResp_base :
    ModuloTheory.Holds DH.baseRegistry Properties.niAgreementRespFormula := by
  certify

/-- `i_agreement_init`, in the checker's reading over the base model, by plan search. -/
theorem iAgreementInit_base :
    ModuloTheory.Holds DH.baseRegistry Properties.iAgreementInitFormula := by
  certify 60

set_option maxHeartbeats 4000000 in
/-- `i_agreement_resp`, in the checker's reading over the base model, by plan search. -/
theorem iAgreementResp_base :
    ModuloTheory.Holds DH.baseRegistry Properties.iAgreementRespFormula := by
  certify 60

/-- **`lemma ni_agreement_init`** of `dh.spthy`, against the full attacker and modulo all of its
equations. -/
theorem ni_agreement_init : Properties.niAgreementInit :=
  Modulo.holds_full_of_base (by decide) (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp niAgreementInit_base)

/-- **`lemma ni_agreement_resp`** of `dh.spthy`, against the full attacker and modulo all of its
equations. -/
theorem ni_agreement_resp : Properties.niAgreementResp :=
  Modulo.holds_full_of_base (by decide) (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp niAgreementResp_base)

/-- **`lemma i_agreement_init`** of `dh.spthy`, against the full attacker and modulo all of its
equations. -/
theorem i_agreement_init : Properties.iAgreementInit :=
  Modulo.holds_full_of_base (by decide) (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp iAgreementInit_base)

/-- **`lemma i_agreement_resp`** of `dh.spthy`, against the full attacker and modulo all of its
equations. -/
theorem i_agreement_resp : Properties.iAgreementResp :=
  Modulo.holds_full_of_base (by decide) (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp iAgreementResp_base)

/-- `forward_secrecy`, in the checker's reading over the base model, by plan search. -/
theorem forwardSecrecy_base :
    ModuloTheory.Holds DH.baseRegistry Properties.forwardSecrecyFormula := by
  certify

/-- **`lemma forward_secrecy`** of `dh.spthy`, against the full attacker and modulo all of its
equations. -/
theorem forward_secrecy : Properties.forwardSecrecy :=
  Modulo.holds_full_of_base (by decide) (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp forwardSecrecy_base)

/-- **`lemma exec`** of `dh.spthy`, against the full attacker and modulo all of its equations:
some trace of the protocol has both roles commit on one key.  By a trace that `certify` builds
and the kernel checks. -/
theorem exec : Properties.exec := by
  certify 52

/-- `exec`, unfolded: a valid trace of the full attacker modulo `dhE` in which the class of
`Commit("R", "I", <a, <b, k>>)` occurs at `i` and that of `Commit("I", "R", <a, <b, k>>)`
at `j`. -/
theorem exec_unfolded :
    existsTraceE DH.registry.withDestructorConstructions.rules Modulo.dhE fun dt =>
      ∃ (a b k : DH.protocolSig.GTerm) (i j : Nat),
        dt.actionAtIdx Modulo.dhE
          (Quotient.mk (actionSetoid (Sig := DH.protocolSig) Modulo.dhE)
            (.ProtoAction .Commit
              [.const "R", .const "I", .func .pair [a, .func .pair [b, k]]])) i ∧
        dt.actionAtIdx Modulo.dhE
          (Quotient.mk (actionSetoid (Sig := DH.protocolSig) Modulo.dhE)
            (.ProtoAction .Commit
              [.const "I", .const "R", .func .pair [a, .func .pair [b, k]]])) j := by
  obtain ⟨dt, htr, hfu, a, -, b, -, k, -, i, j, hi, hj⟩ := exec
  exact ⟨dt, htr, hfu, a, b, k, i, j, hi, hj⟩

end Tamalean.Examples.DH.Certified
