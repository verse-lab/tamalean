import Tamalean.Examples.DH.PossibilityLaw
import Tamalean.Examples.DH.Properties
import Tamalean.Examples.DH.Modulo
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# `dh.spthy`'s security lemmas, found by the plan search

`certify` finds the refutation plans of these lemmas of `dh.spthy` and the kernel checks
them, over `DH.baseRegistry`; the result is then transferred to the upstream statements over
`DH.registry` (`Modulo.holds_of_base`).  `Lemmas.lean` collects all seven lemmas.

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

This file is also the regression test for the sources, the checker's theory-aware closers
(`openContra`, `sortedClash`, `atomDistinctClash`), the nonce split and the step merge
(`conclusionEq`): if the search or the sources change so that a plan is no longer found, it
stops building.
-/

namespace Tamalean.Examples.DH.Certified

open Tamalean.Core Tamalean.Examples.DH

/-! ## The formulas, in the checker's reading -/

section Formulas

open Tamalean.Examples.DH.DH

/-- The upstream `ni_agreement_init` formula. -/
abbrev niAgreementInitFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.niAgreementInit = ModuloTheory.Holds DH.registry niAgreementInitFormula := rfl

/-- The upstream `ni_agreement_resp` formula. -/
abbrev niAgreementRespFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.niAgreementResp = ModuloTheory.Holds DH.registry niAgreementRespFormula := rfl

/-- The upstream `i_agreement_init` formula. -/
abbrev iAgreementInitFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.iAgreementInit = ModuloTheory.Holds DH.registry iAgreementInitFormula := rfl

/-- The upstream `i_agreement_resp` formula. -/
abbrev iAgreementRespFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B x #i.
      Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #i
        ==> ((Ex #j. Running("R", "I", ⟨A, ⟨B, x⟩⟩) @ #j)
              & (All #ii. Commit("R", "I", ⟨A, ⟨B, x⟩⟩) @ #ii ==> #i = #ii))
          | (Ex #k. Corrupt(A) @ #k)
          | (Ex #l. Corrupt(B) @ #l)

example : Properties.iAgreementResp = ModuloTheory.Holds DH.registry iAgreementRespFormula := rfl

end Formulas

set_option maxHeartbeats 1000000 in
/-- `ni_agreement_init`, in the checker's reading over the base model, by plan search. -/
theorem niAgreementInit_base :
    ModuloTheory.Holds DH.baseRegistry niAgreementInitFormula := by
  certify

set_option maxHeartbeats 1000000 in
/-- `ni_agreement_resp`, in the checker's reading over the base model, by plan search. -/
theorem niAgreementResp_base :
    ModuloTheory.Holds DH.baseRegistry niAgreementRespFormula := by
  certify

set_option maxHeartbeats 4000000 in
/-- `i_agreement_init`, in the checker's reading over the base model, by plan search. -/
theorem iAgreementInit_base :
    ModuloTheory.Holds DH.baseRegistry iAgreementInitFormula := by
  certify 60

set_option maxHeartbeats 4000000 in
/-- `i_agreement_resp`, in the checker's reading over the base model, by plan search. -/
theorem iAgreementResp_base :
    ModuloTheory.Holds DH.baseRegistry iAgreementRespFormula := by
  certify 60

/-- **`lemma ni_agreement_init`** of `dh.spthy`, modulo all of its equations. -/
theorem ni_agreement_init : Properties.niAgreementInit :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp niAgreementInit_base)

/-- **`lemma ni_agreement_resp`** of `dh.spthy`, modulo all of its equations. -/
theorem ni_agreement_resp : Properties.niAgreementResp :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp niAgreementResp_base)

/-- **`lemma i_agreement_init`** of `dh.spthy`, modulo all of its equations. -/
theorem i_agreement_init : Properties.iAgreementInit :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp iAgreementInit_base)

/-- **`lemma i_agreement_resp`** of `dh.spthy`, modulo all of its equations. -/
theorem i_agreement_resp : Properties.iAgreementResp :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp iAgreementResp_base)

open Tamalean.Examples.DH.DH in
/-- `forward_secrecy`'s formula, as `dh.spthy` states it. -/
abbrev fsFormula : TraceFormula DH.protocolSig :=
  tamarinFormula
    All A B m #i.
      Secret(A, B, m) @ #i
        ==> (not (Ex #j. K(m) @ #j))
          | (Ex #j. Corrupt(A) @ #j & #j < #i)
          | (Ex #k. Corrupt(B) @ #k & #k < #i)

example : Properties.forwardSecrecy = ModuloTheory.Holds DH.registry fsFormula := rfl

set_option maxHeartbeats 1000000 in
/-- `forward_secrecy`, in the checker's reading over the base model, by plan search. -/
theorem forwardSecrecy_base : ModuloTheory.Holds DH.baseRegistry fsFormula := by
  certify

/-- **`lemma forward_secrecy`** of `dh.spthy`, modulo all of its equations. -/
theorem forward_secrecy : Properties.forwardSecrecy :=
  Modulo.holds_of_base (by decide)
    ((ModuloTheory.holds_iff DH.baseRegistry _).mp forwardSecrecy_base)

end Tamalean.Examples.DH.Certified
