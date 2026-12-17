module

public import Tamalean.Examples.Xor.Traces
public import Tamalean.Examples.Xor.Secrecy
public import Tamalean.Examples.Xor.AgreementTag
meta import Tamalean.Examples.Xor.Traces
meta import Tamalean.Examples.Xor.Secrecy
meta import Tamalean.Examples.Xor.AgreementTag
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The four lemmas of `LAK06.spthy`, settled as Tamarin settles them

Every `lemma` of the upstream theory `LAK06.spthy` (`tamarin-prover/examples/csf18-xor/`),
each stated in `Properties.lean` in source order and settled here over the model of
`Model.lean`: Tamarin's xor theory (`builtins: xor`: `⊕` AC with unit `zero` and
nilpotence, `Tamalean.Metatheory.Theories.Xor`), together with the model's two pair projections.

| upstream lemma                      | Tamarin 1.10.0 | here                                     |
|-------------------------------------|----------------|------------------------------------------|
| `executable` (exists-trace)         | verified       | `executable`: a 17-step honest run       |
| `helpingSecrecy`                    | verified       | `certify`, table entry of a fresh name   |
| `noninjectiveagreementTAG`          | verified       | `noninjectiveagreementTAG`               |
| `noninjectiveagreementREADER`       | **falsified**  | `noninjectiveagreementREADER_falsified`: its negation, by the attack trace |

The trace lemmas are statements **against the textbook attacker**, the
attacker of the message deduction rules of Tamarin's publications, which applies every function
symbol, destructors included, and **modulo the equations**, over equivalence classes and consulting
no normalizer (`ModuloTheory.Holds LAK06.registry.textbook`).  Each is proved in the checker's
normalized reading against the registry's attacker, and transferred by the registry's faithfulness
certificate (`ModuloTheory.holds_of_checker`, `ModuloTheory.holds_iff`) and the bridge from the
textbook attacker (`TextbookAttacker.holds_iff`), which `certify` crosses itself. `executable` is
stated with `ModuloTheory.Sat`, the exists-trace statement against the same attacker and modulo the
same equations; its trace, and the attack on `noninjectiveagreementREADER`, are traces of the
registry's attacker, which the bridge one way takes to the textbook attacker
(`TextbookAttacker.sat_of_sat`).

**Attacker fidelity.**  The attacker is Tamarin's: construction steps log `KU`, as Tamarin's
`c_f` rules do, and the xor symbols have KD-side deconstruction rules, as Tamarin's `d_xor`
(`LAK06.registry_rules`).  `helpingSecrecy` is found by the plan search: its source, the table
entry of a fresh name in the model's source table (`LAK06.registry_sourceTable`, which the frontend
computes), is computed and checked over every rule
of the registry, those included, for the traces the model's criteria keep.  The invariant proof
of `noninjectiveagreementTAG` handles them in its theory-deconstruction case, by the same xor
layer-atom law as construction at `xor` (`Tamalean.Metatheory.Theories.Xor.theory_head_closure`).

**Model fidelity.**  The model matches upstream up to the lexical deviations listed in
`Model.lean`: `hashing` and Tamarin's built-in pairing are declared as `functions:` and
`equations:`, and `XOR` and `>>` are respelled.

Every theorem below has axioms `[propext, Classical.choice, Quot.sound]`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Examples.Xor.Lemmas

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Xor

/-- `lemma executable: exists-trace " (Ex #i. FinTag()@i) & (All x #i1 #i2. OnlyOnce(x)@i1 &
OnlyOnce(x)@i2 ==> #i1 = #i2)"`, modulo the model's equations. -/
theorem executable : Properties.executable := Traces.executable_holds

/-- `lemma helpingSecrecy[reuse]: "All k #i. Create(k)@i ==> not(Ex #j. K(k)@j)"`. -/
theorem helpingSecrecy : Properties.helpingSecrecy := LAK06.helpingSecrecy_proved

/-- `lemma noninjectiveagreementTAG[use_induction]:
"All t #i. Commit(<'T','R',t>) @i ==> (Ex #j. Running(<'T','R',t>) @j)"`. -/
theorem noninjectiveagreementTAG : Properties.noninjectiveagreementTAG :=
  LAK06.noninjectiveagreementTAG_proved

/-- `lemma noninjectiveagreementREADER[use_induction]:
"All t #i. Commit(<'R','T',t>) @i ==> (Ex #j. Running(<'R','T',t>) @j)"` is **false**, as
Tamarin finds: the reader accepts a response whose hash matches the tag's only modulo xor. -/
theorem noninjectiveagreementREADER_falsified : ¬ Properties.noninjectiveagreementREADER :=
  Traces.noninjectiveagreementREADER_falsified

end Tamalean.Examples.Xor.Lemmas
