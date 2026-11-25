module

public import Tamalean.Examples.DH.SourcesGroup
public import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
meta import Tamalean.Examples.DH.SourcesGroup
meta import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The signature source: this model's counterpart of Tamarin's `types [sources]`

`dh.spthy` gives Tamarin one protocol-specific sources lemma, `types`: whenever Alice
receives `y` inside the message `m`, either the attacker knew `y` before, or Bob logged
`OUT_BOB(m)` for that message.  Tamarin uses it to refine its precomputed sources for
signed messages: without it, every lemma loops on "the signature came out of a message
that contains it".

For the traces the model's criteria keep, `types` plays that role here too: the table entry of
`KU(sign(?0, ?1))` refined by it is Tamarin's refined source (in `PossibilityLaw.typesTable`).
Over every trace there is no such entry, as the table needs the criteria; there the search uses
the corresponding refinement for signatures:

  if the attacker knows `sign(m, k)`, then an honest step output `sign(m, k)` earlier,
  or the attacker knew `m` and `k` earlier (the premises of Tamarin's construction rule).

`Tamalean.Core.KeyedOrigin` derives it for any model whose rules pass a decidable check, so the
model supplies only data, checked by `decide`:

* the view: the symbol `sign`, the carrier's argument-wise heads (`baseRtheory.isOpaque`) and
  the heads of Tamarin's DH theory;
* the protocol-fact positions that never hold a signature, printed by
  `InvariantCover.leastTable (KeyedOrigin.domain view) [] baseRegistry.rules`.

The check (`checked`) walks every protocol output: `sign` occurs only at an output's root, and
a signature can sit elsewhere only inside parts the sender received (Alice's echoed `Y`, Bob's
`X`) or that hold no signature (the registered keys, the ephemerals, the agents' names).
`types` itself is proved by `certify by_induction` over the traces the criteria keep
(`Types.lean`).

The source is a graph source of `KU(sign(m, k))` (`KeyedOrigin.graphSource`, which
`PossibilityLaw.lean` registers over every trace): its cases are the step of `Alice_recvAndSend` or
`Bob_recvAndSend` that sent the signature, and the step of `c_sign`.  A `KD` of a signature falls to the other sources: no plan of the five security lemmas
(`Certified.lean`) asks for one.
-/

public section

namespace Tamalean.Examples.DH.SignatureCheck

open Tamalean.Core Tamalean.Core.InvariantCover Tamalean.Examples.DH
open Tamalean.Examples.DH.DH

/-- The view: `sign`, the carrier's argument-wise heads, and the DH theory's heads. -/
@[expose] def view : KeyedOrigin.View protocolSig :=
  ⟨Fun.sign, baseRtheory.isOpaque,
    fun f => !(Tamalean.Theories.DHGroup.rtheory theorySymbols).isOpaque f⟩

/-- The protocol-fact positions that never hold a signature (unlisted positions read `top`),
printed by `leastTable (KeyedOrigin.domain view) [] baseRegistry.rules`. -/
def table : PosTable protocolSig KeyedOrigin.SF :=
  [((Fact.Sk, 0), .free), ((Fact.Sk, 1), .free),
   ((Fact.Pubk, 0), .free), ((Fact.Pubk, 1), .free),
   ((Fact.Setup_Alice, 0), .free), ((Fact.Setup_Alice, 1), .free),
   ((Fact.Setup_Alice, 2), .free), ((Fact.Setup_Alice, 3), .free),
   ((Fact.St_Alice_1, 0), .free), ((Fact.St_Alice_1, 1), .free),
   ((Fact.St_Alice_1, 2), .free), ((Fact.St_Alice_1, 3), .free),
   ((Fact.St_Alice_1, 5), .free),
   ((Fact.St_Alice_2, 0), .free), ((Fact.St_Alice_2, 1), .free),
   ((Fact.St_Alice_2, 2), .free), ((Fact.St_Alice_2, 3), .free),
   ((Fact.St_Alice_2, 5), .free),
   ((Fact.Setup_Bob, 0), .free), ((Fact.Setup_Bob, 1), .free),
   ((Fact.Setup_Bob, 2), .free), ((Fact.Setup_Bob, 3), .free),
   ((Fact.St_Bob_1, 0), .free), ((Fact.St_Bob_1, 1), .free),
   ((Fact.St_Bob_1, 2), .free), ((Fact.St_Bob_1, 3), .free),
   ((Fact.St_Bob_1, 5), .free),
   ((Fact.St_Bob_2, 0), .free), ((Fact.St_Bob_2, 1), .free),
   ((Fact.St_Bob_2, 2), .free), ((Fact.St_Bob_2, 3), .free),
   ((Fact.St_Bob_2, 5), .free)]

/-- The base model's rules are the attacker's rules followed by the protocol's. -/
theorem registry_split :
    KnowledgeInvariant.ProtocolSplit baseRegistry axioms protocolRules builtinSymbols :=
  ⟨rfl, by decide⟩

/-- The registry produces `Fr` facts only through `fr`. -/
theorem frFromFresh : baseRegistry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-- **The signature analysis passes** for the base model, every part by `decide`. -/
theorem checked :
    KeyedOrigin.Checked view baseRegistry builtinSymbols axioms protocolRules table where
  std := SourcesGroup.registry_standard
  split := registry_split
  carrier := KeyedOrigin.Carrier.ofWithDestructors _ destructors
    (Tamalean.Theories.DHGroup.rtheory_composable theorySymbols) ⟨by decide, by decide⟩ Fun.sign
    (by decide)
  funs := by
    intro f hf
    cases f <;>
      first | exact .inl (by decide) | exact .inr (by decide) | exact absurd hf (by decide)
  thys_ok := by decide
  axioms_ok := by decide
  frFromFresh := SignatureCheck.frFromFresh
  table := by decide
  outs := by decide

end Tamalean.Examples.DH.SignatureCheck
