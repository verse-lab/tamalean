module

public import Tamalean.Examples.DHModule.Model
meta import Tamalean.Examples.DHModule.Model

/-!
# `types`, over every trace

`lemma types [sources]` of `dh.spthy`, over the module of group elements over the ring of
exponents, against the registry's attacker, over every trace and modulo every equation of the
model:

    All y m #i. IN_ALICE(y, m) @ i ==> (Ex #j. KU(y) @ j & j < i) | (Ex #j. OUT_BOB(m) @ j)

It holds over every trace, not only over the traces Tamarin reads a lemma about `KU` on.  The
message Alice accepts is `format('0', B, A, 'g'^~x, Y)`, signed with Bob's key.  Either Bob signed
it, and logged `OUT_BOB` of it, or the attacker built the signature, which needs the message; the
attacker learns that message only by building it from its parts, after it knew `Y`, or by reading
it out of Bob's signed output.

The proof is entered by `refute_enter` and the step tactics, and no helper lemma is needed:

* the source of `sign` splits the signature Alice received into its cases: Bob's signed output,
  whose `OUT_BOB` is the message modulo the module, Alice's own, of the other format, and the
  attacker's construction;
* in the cases where the attacker built the signature, the source of `format` splits its
  knowledge of the message: its construction from the parts, after its `KU(Y)`, the lemma's
  first disjunct; Bob's output, whose `OUT_BOB` is the second; Alice's output, of the other
  format.

`rclose` closes every leaf.  `certify_all_traces` does not find this proof: it follows the
attacker's knowledge of Bob's key before its knowledge of the message, and over every trace a
chain of the theory's deconstructions (`d_add_0`) from a public key never ends, with or without
`by_induction`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.Types

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DHModule.Dh

/-- **`lemma types` of `dh.spthy`, over every trace, modulo the module and the model's
equations**:

    All y m #i. IN_ALICE(y, m) @ i ==> (Ex #j. KU(y) @ j & j < i) | (Ex #j. OUT_BOB(m) @ j)

Alice's step, then the source of `sign` at the signature she received, then the source of
`format` at the message in the cases where the attacker built the signature. -/
theorem types : Lemmas.types := by
  refute_enter
  origin IN_ALICE
  chase
  chase
  chase KU
  all_goals (try rclose)
  all_goals (chase; chase)
  all_goals chase KU 1
  all_goals rclose

/-- info: 'Tamalean.Examples.DHModule.Types.types' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms types

end Tamalean.Examples.DHModule.Types
