module

public import Tamalean.Examples.DH.Model
public import Tamalean.Metatheory.Normalized.QuotientTransfer
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Metatheory.Normalized.QuotientTransfer

/-!
# The DH model modulo its equations, and its honest run

`Model.lean` reads every equation of `dh.spthy`:

* Tamarin's `diffie-hellman` builtin, as the specification states it: AC multiplication of
  exponents and five axioms (`Tamalean.Spec.Theories.DHGroup.equations`);
* the six destructor equations `extract(sign(m, k)) = m` and `exᵢ(format(…)) = xᵢ`, and implicit
  pairing's two;
* the ground equation `verify(sign(m, k), pk(k)) = true`.

`dhE` is their union, the model's equations, and `Dh.registry`'s carrier is faithful to it
(`registry_faithful`).  Every lemma the reader states (`Dh.Lemmas`) is about `Dh.registry` and
therefore modulo `dhE` (`ModuloTheory.equations registry` is `dhE` by `rfl`;
`Tamalean/Test/Frontend/DHModel.lean` pins that and the parts of `dhE` down).  The carrier's
certificate is over Tamarin's thirteen rules in place of the five axioms (`rtheory_equations_eq`),
which prove the same (`dhE_iff`).  `verifyEq_mem` checks by `decide` that the verify equation is
among them.

## The honest run, and the labels modulo the equations

`honestRun` is the honest run of the protocol, written out: the steps of the trace `certify`
builds for `exec` (`Lemmas.lean`), in another order.  The examples below evaluate `exec`'s formula
on its labels: both commits carry the one normal form of the key, so a formula may spell the key
as either role computes it.  `ModuloTheory.Sat registry φ` is `TraceFormula.SatE registry.rules
dhE φ`, which evaluates the formula over `dhE`-classes and consults no normalizer anywhere;
`witness` (and `certify`, which closes the goal as `witness` does) checks a trace in the checker's
semantics and transports the result (`ModuloTheory.sat_of_witness`).  The only model-specific
input of the transport is the faithfulness of the carrier (`registry_faithful`, which the model's
`LawfulCarrier` instance carries).

`free_not_faithful` shows the hypothesis has teeth: the free carrier is not faithful to
`dhE`, so no statement modulo `dhE` can be obtained from the free semantics; nor is the carrier
without the ground equation (`withoutGround_not_faithful`).
-/

public section
open Tamalean.Spec

namespace Tamalean.Examples.DH.Modulo

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.DH.Dh

/-! ## The equational theory the statements mention -/

/-- The symbols of Tamarin's DH theory, as this model names them. -/
@[expose] def dhSyms : Tamalean.Engine.Theories.DHGroup.Symbols protocolSig.toGTermSignature :=
  ⟨Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral, by decide, by decide⟩

/-- **The equational theory the statements below mention**: all of `dh.spthy`'s, the model's.
That is Tamarin's `diffie-hellman` (AC multiplication of exponents and five axioms), the model's
six destructor equations, and the ground equation `verify(sign(m, k), pk(k)) = true`. -/
abbrev dhE : Equations protocolSig.toGTermSignature :=
  ModuloTheory.equations registry

/-- The carrier's rewrite theory is Tamarin's own DH theory, with Lankford's thirteen rules, the
model's six destructor equations, and the ground equation: one layer over the group
(`RTheory.withDestructors`), with one certificate for their union. -/
theorem rtheory_equations_eq :
    rtheory.equations = EquationalTheory.equations dhSyms ++ destructors.equations ++
      groundRules.equations := by
  rw [List.append_assoc]
  erw [rtheory, withDestructors_equations, equationRules, DestructorRules.addGround_equations]
  rfl

/-- The upstream ground equation, as a pattern pair. -/
@[expose] def verifyEq : protocolSig.GTermPattern × protocolSig.GTermPattern :=
  (.func Fun.verify [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func Fun.pk [.metaVar ⟨1⟩]],
    .func Fun.«true» [])

/-- **`verify(sign(m, k), pk(k)) = true` is one of the model's equations.** -/
theorem verifyEq_mem : verifyEq ∈ dhE := by decide

/-- **Faithfulness of the registry's carrier to all of `dh.spthy`'s equations**: two terms
have the same normal form exactly when they are equal modulo `dhE`.  This rests on the
certificate of the layer of the model's equations (`destrTop_cert`) over the group and
`DHGroup.top_cert`, which the model's `LawfulCarrier` carries. -/
theorem registry_faithful :
    Normalization.IsNormalizingFor dhE registry.theory.normTerm :=
  LawfulCarrier.normalizing

/-- **Tamarin's thirteen rules prove what the five axioms prove**, with the model's other
equations: the carrier decides both. -/
theorem dhE_iff (s t : protocolSig.GTerm) :
    EquationalEq rtheory.equations s t ↔ EquationalEq dhE s t :=
  (GTheory.ofRTheory_termEq_iff rtheory s t).symm.trans (registry_faithful s t).symm

/-! ## The honest run -/

abbrev Term := protocolSig.GTerm

private def A : Term := .const "A"
private def B : Term := .const "B"
private def skA : Term := .fresh 0
private def skB : Term := .fresh 1
private def ridA : Term := .fresh 2
private def ridB : Term := .fresh 3
private def x : Term := .fresh 4
private def y : Term := .fresh 5

private def exp (a b : Term) : Term := .func .exp [a, b]
private def sign (m k : Term) : Term := .func .sign [m, k]
private def format (a b c d e : Term) : Term := .func .format [a, b, c, d, e]

private def gx : Term := exp (.const "g") x
private def gy : Term := exp (.const "g") y
private def bobSignature : Term := sign (format (.const "0") B A gx gy) skB
private def aliceSignature : Term := sign (format (.const "1") A B gy gx) skA

/-- **The honest run**: two key registrations, both session setups, Alice's share, Bob's signed
response and Alice's signed confirmation, each relayed by the attacker's `irecv`, `coerce` and
`isend`, since network delivery is not implicit.  Alice computes `("g"^~y)^~x` and Bob
`("g"^~x)^~y`; their commits carry the one DH normal form of the key. -/
def honestRun : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [skA]), ("Register_key", [skA, A]), ("fr", [skB]), ("Register_key", [skB, B]),
   ("fr", [ridA]), ("Alice_init", [ridA, A, skA, B, skB]),
   ("fr", [ridB]), ("Bob_init", [ridB, B, skB, A, skA]),
   ("fr", [x]), ("Alice_send", [ridA, A, B, skA, skB, x]),
   ("irecv", [gx]), ("coerce", [gx]), ("isend", [gx]),
   ("fr", [y]), ("Bob_recvAndSend", [ridB, B, A, skB, skA, y, gx]),
   ("irecv", [bobSignature]), ("coerce", [bobSignature]), ("isend", [bobSignature]),
   ("Alice_recvAndSend", [ridA, A, B, skA, skB, x, gy]),
   ("irecv", [aliceSignature]), ("coerce", [aliceSignature]), ("isend", [aliceSignature]),
   ("Bob_recv", [ridB, B, A, skB, skA, y, gx])]

/-! ## `exec`'s formula on the honest run's labels -/

/-- `exec` with the agents and the key written out. -/
private def execWith (k : Term) : TraceFormula protocolSig :=
  let data : protocolSig.GTermPattern :=
    .func .pair [A.toPattern, .func .pair [B.toPattern, k.toPattern]]
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .and
    (.action (.ProtoAction .Commit [.const "R", .const "I", data]) ⟨0⟩)
    (.action (.ProtoAction .Commit [.const "I", .const "R", data]) ⟨1⟩)

/-- **The labels are normalized**: both commits carry the one normal form of the key, so a
formula may write it as Bob computes it, `("g"^~x)^~y`, or as Alice does, `("g"^~y)^~x`… -/
example : Witness.satisfiesB registry.theory (Witness.labelsD registry honestRun)
    (execWith (exp gx y)) = true := by decide +kernel

example : Witness.satisfiesB registry.theory (Witness.labelsD registry honestRun)
    (execWith (exp gy x)) = true := by decide +kernel

/-- …but `"g"^~x` is another key. -/
example : Witness.satisfiesB registry.theory (Witness.labelsD registry honestRun)
    (execWith gx) = false := by decide +kernel

/-- A variable that occurs in its guard only under `^`, where normalization does not keep its
position, has no candidates: the evaluator leaves the quantifier undecided, and `witness` says
so. -/
example : TraceEval.evalG registry.theory (Witness.labelsD registry honestRun)
    ((TraceFormula.exM .msg ⟨0⟩ <| .exT ⟨0⟩ <| .action (.ProtoAction .Commit
        [.const "R", .const "I", .func .pair [A.toPattern,
          .func .pair [B.toPattern, .func .exp [gx.toPattern, .metaVar ⟨0⟩]]]]) ⟨0⟩ :
      TraceFormula protocolSig).toNNF true)
    (TraceFormula.dummyTV protocolSig) TraceFormula.dummyIV = none := by decide +kernel

/-! ## The faithfulness hypothesis is not vacuous -/

/-- `~0` at the equation's single metavariable. -/
private def unitValuation : protocolSig.TermValuation := fun _ => .fresh 0

/-- The free carrier — the identity, i.e. no normalizer at all — is **not** faithful to
Tamarin's DH equations: `exp(x, one) = x` relates `exp(~0, one)` and `~0`, which the identity
keeps apart.  So a proof against the free semantics transfers to the empty theory, never to
`dhE`: a statement modulo `dhE` needs a carrier faithful to `dhE`, which is what
`registry_faithful` supplies. -/
theorem free_not_faithful :
    ¬ Normalization.IsNormalizingFor dhE (GTheory.free protocolSig).normTerm := by
  intro h
  have hmem : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
      protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide
  have heq := (h _ _).mp (EquationalEq.equation hmem unitValuation)
  exact absurd heq (by decide)

/-- **The model's theory without its ground equation**: Tamarin's DH group with the layer of the
model's destructor equations alone, as `rtheory` is the group with all of them, the ground one
among them.  The model declares no such theory; it is here to show what the ground equation
adds. -/
@[expose] def withoutGround : RTheory protocolSig.toGTermSignature :=
  RTheory.withDestructors (Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols) destructors
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable theorySymbols) ⟨by decide, by decide, by decide⟩

/-- **The carrier without the ground equation is not faithful to `dhE` either**: it keeps the
verify redex `verify(sign(~0, ~1), pk(~1))` apart from `true`.  So the model needs the ground
equation, and statements over a carrier without it would not be statements modulo `dhE`. -/
theorem withoutGround_not_faithful :
    ¬ Normalization.IsNormalizingFor dhE (GTheory.ofRTheory withoutGround).normTerm := by
  intro h
  have heq := (h _ _).mp (EquationalEq.equation verifyEq_mem
    (fun x => .fresh x.val))
  exact absurd heq (by decide)

end Tamalean.Examples.DH.Modulo
