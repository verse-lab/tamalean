import TamaleanDHExample.Trace
import TamaleanDHExample.Modulo
import TamaleanDHExample.Types
import TamaleanDHExample.SignatureOrigin
import TamaleanDHExample.KeySecrecy
import TamaleanDHExample.ForwardSecrecy

/-!
# The seven lemmas of `dh.spthy`, proved

Every `lemma` of the upstream theory
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/dh/model/dh.spthy)
(`viperproject/protocol-verification-refinement`), each stated in `Properties.lean` in source
order and proved here over the model of `Model.lean`, `DH.registry`.  Its equations are **all
of the upstream ones** (`Modulo.dhE`):

* Tamarin's own Diffie–Hellman theory (`builtins: diffie-hellman`: AC `mult`, `inv`, `one`,
  `DH_neutral`, Lankford's thirteen rules, `TamaleanTheories.DHGroup`);
* the model's six destructor equations;
* the ground equation `verify(sign(m, k), pk(k)) = true` (`Modulo.verifyEq_mem`, by `decide`).

The six trace lemmas are `tamarinProperty`s, i.e. statements **modulo the equations**.  They
are over equivalence classes and consult no normalizer (`ModuloTheory.Holds`).  Each is proved
in the checker's normalized reading over the base model `DH.baseRegistry`, which has the same
rules and every equation except the verify equation.  The proof is then transferred by
`Modulo.holds_of_base`: the conservativity of the ground layer (`GroundExtension.holds`)
followed by the faithfulness of `DH.registry`'s carrier (`Modulo.registry_faithful`).  `exec`
is an exists-trace lemma.  `Properties.exec` is its checker form over `DH.registry`, and
`exec_modE` is its statement modulo the equations.  Its honest witness trace never mentions
`verify`, so it is a trace of `DH.registry` as well (`GroundExtension.sat_of_base`).

**Model fidelity.**  Every rule and every equation of `dh.spthy` is registered.  The verify
equation is handled as Tamarin handles it: `verify` and `true` keep their construction rules,
and a ground right-hand side gives no deconstruction rule.  `GroundVerify.lean` shows that the
equation makes the carrier identify strictly more terms.

**Attacker fidelity.**  The attacker is Tamarin's: construction steps log `KU` (as in Tamarin's
`c_f` rules) and theory symbols have KD-side deconstruction rules (as Tamarin's `d_exp`).
Without the latter the attacker was strictly weaker than Tamarin's
(`TamaleanMinimalExample/XorGap.lean` replays an attack Tamarin finds that it could not).

Every theorem below has axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace TamaleanDHExample.Lemmas

open TamaleanCore TamaleanDHExample

/-- The one fact the agreement proofs assume, discharged: a registered long-term key the attacker
knows was revealed by `Corrupt_Ltk` of its owner (`KeySecrecy`). -/
theorem ltkSecrecy : SignatureOrigin.LtkSecrecy :=
  fun _ htr hfu _ _ hreg _ hj hKU =>
    let ⟨c, hc, _, hl⟩ := KeySecrecy.ltk_secrecy_logged htr hfu hreg hj hKU
    ⟨c, hc, hl⟩

/-- `lemma exec: exists-trace "Ex #i #j A B k. Commit('R','I',<A,B,k>)@i & Commit('I','R',<A,B,k>)@j"`
— the checker form. -/
theorem exec : Properties.exec := Modulo.exec

/-- `lemma exec`, modulo all of `dh.spthy`'s equations. -/
theorem exec_modE :
    TraceFormula.SatE DH.registry.rules Modulo.dhE Modulo.execFormula :=
  Modulo.exec_modE

/-- `lemma types [sources]`. -/
theorem types : Properties.types := Types.types_proved

/-- `lemma ni_agreement_init`. -/
theorem ni_agreement_init : Properties.niAgreementInit :=
  SignatureOrigin.niAgreementInit_of_ltkSecrecy ltkSecrecy

/-- `lemma i_agreement_init`. -/
theorem i_agreement_init : Properties.iAgreementInit :=
  SignatureOrigin.iAgreementInit_of_ltkSecrecy ltkSecrecy

/-- `lemma ni_agreement_resp`. -/
theorem ni_agreement_resp : Properties.niAgreementResp :=
  SignatureOrigin.niAgreementResp_of_ltkSecrecy ltkSecrecy

/-- `lemma i_agreement_resp`. -/
theorem i_agreement_resp : Properties.iAgreementResp :=
  SignatureOrigin.iAgreementResp_of_ltkSecrecy ltkSecrecy

/-- `lemma forward_secrecy`. -/
theorem forward_secrecy : Properties.forwardSecrecy :=
  ForwardSecrecy.Assembly.forward_secrecy_proved

end TamaleanDHExample.Lemmas
