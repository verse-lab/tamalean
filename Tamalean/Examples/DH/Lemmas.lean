module

public import Tamalean.Examples.DH.Modulo
public import Tamalean.Examples.DH.Types
public import Tamalean.Examples.DH.Certified
meta import Tamalean.Examples.DH.Modulo
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Examples.DH.Certified
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The seven lemmas of `dh.spthy`, proved

Every `lemma` of the upstream theory
[`dh/model/dh.spthy`](https://github.com/viperproject/protocol-verification-refinement/blob/99938516dfd3612fbb6ec25d43ea88d06822453e/dh/model/dh.spthy)
(`viperproject/protocol-verification-refinement`), each stated in `Properties.lean` in source
order and proved here over the model of `Model.lean`, `DH.registry`.  Its equations are **all
of the upstream ones** (`Modulo.dhE`):

* Tamarin's own Diffie–Hellman theory (`builtins: diffie-hellman`: AC `mult`, `inv`, `one`,
  `DH_neutral`, Lankford's thirteen rules, `Tamalean.Theories.DHGroup`);
* the model's six destructor equations;
* the ground equation `verify(sign(m, k), pk(k)) = true` (`Modulo.verifyEq_mem`, by `decide`).

**How each is proved.**  All seven lemmas are proved by `certify`, with no protocol-specific
proof (`Certified.lean`, `Types.lean`).  The five security lemmas are found by the plan search
and checked by the kernel.  Where Tamarin needs `types`, the search reads the model's table
refined by it (`DH.baseRegistry_refinedTable`), as Tamarin refines its sources by a sources lemma.
`exec`, an exists-trace lemma, is proved by a trace that `certify` builds from a leaf of its
search and the kernel checks; no trace is written out.  `types`, the sources lemma, is proved by
Tamarin's induction (`certify by_induction`), as Tamarin proves it, and refines the model's source
table.

The five security lemmas are `ModuloTheory.Holds DH.registry.withDestructorConstructions φ` for
their formulas `φ` (what `tamarinProperty` abbreviates), i.e. statements **against the full
attacker**, which applies every function symbol, destructors included, as Tamarin's does, and
**modulo the equations**.  They are over equivalence classes and consult no normalizer
(`ModuloTheory.Holds`).  Each is proved in the checker's normalized reading over the base model
`DH.baseRegistry`, which has the same rules and every equation except the verify equation.  The
proof is then transferred by `Modulo.holds_full_of_base`: the conservativity of the ground equation
(`GroundExtension.holds`), the faithfulness of `DH.registry`'s carrier
(`Modulo.registry_faithful`), and the bridge from the registry's attacker to the full one
(`ModuloTheory.holds_withDestructorConstructions_of_holds`).  `types`, the sources lemma, is about
`KU`, which that bridge does not take: it is `ModuloTheory.HoldsNonRedundant DH.registry φ`,
over the registry's non-redundant traces (`Properties.types` says why).  `exec` is an
exists-trace lemma, and `Properties.exec` is its statement against the full attacker, modulo the
same equations (`ModuloTheory.Sat`).  `certify` searches for its trace over `DH.registry` itself,
with the model's table refined by `types`, and the kernel checks the trace there; a trace of the
registry's attacker is one of the full attacker's by the inclusion (`Certified.exec`).

**Model fidelity.**  Every rule and every equation of `dh.spthy` is registered, and so is
Tamarin's implicit pairing with its two projection equations.  The verify
equation is handled as Tamarin handles it: `verify` and `true` keep their construction rules,
and a ground right-hand side gives no deconstruction rule.  `Tamalean/Test/Theories/DHGroundLayer.lean` shows that the
equation makes the carrier identify strictly more terms.

**Attacker fidelity.**  The attacker is Tamarin's: construction steps log `KU` (as in Tamarin's
`c_f` rules) and theory symbols have KD-side deconstruction rules (as Tamarin's `d_exp`).
Without the latter the attacker was strictly weaker than Tamarin's
(`Tamalean/Test/Attacker/XorGap.lean` replays an attack Tamarin finds that it could not).
The security lemmas and `exec` are against the attacker that also has a construction rule for
every destructor symbol, as Tamarin's has (`c_fst`, `c_extract`, …).

Every theorem below has axioms `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Tamalean.Examples.DH.Lemmas

open Tamalean.Core Tamalean.Examples.DH

/-- `lemma exec: exists-trace "Ex #i #j A B k. Commit('R','I',<A,B,k>)@i & Commit('I','R',<A,B,k>)@j"`,
modulo all of `dh.spthy`'s equations, by a trace that `certify` builds. -/
theorem exec : Properties.exec := Certified.exec

/-- `lemma types [sources]`. -/
theorem types : Properties.types := Types.types_proved

/-- `lemma ni_agreement_init`, by plan search. -/
theorem ni_agreement_init : Properties.niAgreementInit := Certified.ni_agreement_init

/-- `lemma i_agreement_init`, by plan search. -/
theorem i_agreement_init : Properties.iAgreementInit := Certified.i_agreement_init

/-- `lemma ni_agreement_resp`, by plan search. -/
theorem ni_agreement_resp : Properties.niAgreementResp := Certified.ni_agreement_resp

/-- `lemma i_agreement_resp`, by plan search. -/
theorem i_agreement_resp : Properties.iAgreementResp := Certified.i_agreement_resp

/-- `lemma forward_secrecy`, by plan search. -/
theorem forward_secrecy : Properties.forwardSecrecy := Certified.forward_secrecy

end Tamalean.Examples.DH.Lemmas
