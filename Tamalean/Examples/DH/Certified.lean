import Tamalean.Examples.DH.PossibilityLaw
import Tamalean.Examples.DH.Properties
import Tamalean.Examples.DH.Modulo
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `dh.spthy`'s security lemmas, found by the plan search

`certify` finds the refutation plans of these lemmas of `dh.spthy` and the kernel checks
them, over `DH.baseRegistry`, on the formulas of `Properties.lean`; the result is then
transferred to the upstream statements, which are the same formulas' statements against the full
attacker of `DH.registry` (`Modulo.holds_full_of_base`: the conservativity of the verify
equation, then the bridge to the attacker that also applies destructors).  `Lemmas.lean`
collects all seven lemmas.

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

All five lemmas use only the model's default sources (`PossibilityLaw.lean`): the signature
source (`SignatureCheck.sources`, derived by `Tamalean.Core.KeyedOrigin`, the counterpart of
`dh.spthy`'s `types`) and one generic refinement of `KU`.  For an honest fresh name, the
exposure analysis (`Tamalean.Core.Exposure`, with the carrier's law from
`DHGroup.exposureLaw_withDestructors`) gives a registered key the single source "`Corrupt_Ltk`
output it", as Tamarin's precomputed source does.  For an honest DH key `('g'^~y)^~x`, the
possibility analysis (`Tamalean.Theories.DHGroup.PossCover`, an invariant of the attacker's
knowledge checked over every rule) gives no source at all, which is what closes
`forward_secrecy`.  None of the three is a proof about this protocol: the model supplies tables
that `decide` checks.

The model can also have a source table: it has normal deduction among its criteria, so
`source_table` computes one (8 entries and 327 cases for the base model), which the frontend
registers on request (`tamalean.theorySourceTables`).  `certify` reads a table where no source
of the model engages, and with the model's sources its plans are the ones it finds without
one.  The table does not replace them.  208 of its cases have a chain that waits at a message
variable: in 192 the variable is a parameter of a destructor step that read an exponentiation
over `'g'` as a pair, a `format` or a signature, an equation without a solution that the
unfolding does not close; in 16 it is a message a role received (Alice's `Y`, Bob's `X`), which
the attacker knew before.  With the table alone, or without any one of the three sources, the
search has no verdict within two minutes on the lemmas that need that source.

This file is also the regression test for the sources, the checker's theory-aware closers
(`openContra`, `sortedClash`, `atomDistinctClash`), the nonce split and the step merge
(`conclusionEq`): if the search or the sources change so that a plan is no longer found, it
stops building.
-/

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

end Tamalean.Examples.DH.Certified
