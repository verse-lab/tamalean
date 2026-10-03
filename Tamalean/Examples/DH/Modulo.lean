import Tamalean.Examples.DH.Properties
import Tamalean.Core.Normalized.QuotientTransfer
import Tamalean.Core.Normalized.GroundConservativeSound
import Tamalean.Theories.DHGroup

/-!
# The DH model modulo its equations, and the transfer from the base model

`Model.lean` registers every equation of `dh.spthy`:

* Tamarin's `diffie-hellman` builtin: AC multiplication of exponents together with
  Lankford's thirteen rules (`Tamalean.Theories.DHGroup.eqs`);
* the six destructor equations `extract(sign(m, k)) = m` and `exᵢ(format(…)) = xᵢ`;
* the ground equation `verify(sign(m, k), pk(k)) = true`.

`dhE` is their union, and `DH.registry`'s carrier is faithful to it (`registry_faithful`).
Every statement in `Properties.lean` is about `DH.registry` and therefore modulo `dhE`.
`verifyEq_mem` checks by `decide` that the verify equation is among them.

## Where the proofs run

The checker-level proofs of the all-traces lemmas (the plan search's in `Certified`, and
`Types` by hand) run over `DH.baseRegistry`.  It has the same rules and the carrier without
the verify equation (`baseE`).  `groundExtension` is the setup `GroundConservative.lean`
needs, with every side condition checked by `decide`.  `holds_of_base` carries the results to
`DH.registry`.  The formula must be a universal message prefix over a body without message
quantifiers, avoiding `verify`.  This is checked by `decide`, and every trace lemma of
`dh.spthy` has that shape.

The one exists-trace lemma, `exec`, needs no transfer: its witness, the honest run
`honestRun`, is checked over `DH.registry` itself (`exec_sat`, by `witness`).

## `exec`, modulo the equations

`exec` is written as a trace formula (`execFormula`), proved satisfiable in the checker's
semantics (`exec_sat`), and transported to the quotient semantics of `QuotientSemantics.lean`
(`exec_modE`):

    TraceFormula.SatE registry.rules dhE execFormula

`SatE` evaluates the formula over `dhE`-classes, consulting no normalizer anywhere.  The
transport is `TraceFormula.sat_iff_satE`, and its only model-specific input is the
faithfulness of the carrier (`registry_faithful`).

`free_not_faithful` shows the hypothesis has teeth: the free carrier is not faithful to
`dhE`, so no statement modulo `dhE` can be obtained from the free semantics.
-/
namespace Tamalean.Examples.DH.Modulo

open Tamalean.Core Tamalean.Examples.DH.DH

/-! ## The equational theory the statements mention -/

/-- The symbols of Tamarin's DH theory, as this model names them. -/
def dhSyms : Tamalean.Theories.DHGroup.Symbols protocolSig.toGTermSignature :=
  ⟨Fun.exp, Fun.mult, Fun.inv, Fun.one, Fun.DH_neutral, by decide⟩

/-- **The equational theory the statements below mention**: all of `dh.spthy`'s.  That is
Tamarin's `diffie-hellman` (AC multiplication of exponents together with Lankford's thirteen
rules), the model's six destructor equations, and the ground equation
`verify(sign(m, k), pk(k)) = true`.  The layers are combined by `RTheory.withDestructors` and
`RTheory.withGround`, and one certificate covers their union. -/
abbrev dhE : Normalization.Equations protocolSig.toGTermSignature :=
  rtheory.equations

/-- The builtin half of it is Tamarin's own DH theory… -/
example : (Tamalean.Theories.DHGroup.rtheory theorySymbols).equations
    = Tamalean.Theories.DHGroup.eqs dhSyms := rfl

/-- …and `dhE` is that, the model's six destructor equations, and the ground equation. -/
theorem dhE_eq :
    dhE = Tamalean.Theories.DHGroup.eqs dhSyms ++ destructors.equations ++
      groundRules.equations := by
  show rtheory.equations = _
  erw [rtheory, withGround_equations]
  rfl

/-- It is exactly the registry's theory, and the equations its statements are about. -/
example : registry.theory = GTheory.ofRTheory rtheory := rfl
example : ModuloTheory.equations registry = dhE := rfl

/-- The upstream ground equation, as a pattern pair. -/
def verifyEq : protocolSig.GTermPattern × protocolSig.GTermPattern :=
  (.func Fun.verify [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func Fun.pk [.metaVar ⟨1⟩]],
    .func Fun.«true» [])

/-- **`verify(sign(m, k), pk(k)) = true` is one of the model's equations.** -/
theorem verifyEq_mem : verifyEq ∈ dhE := by decide

/-- …and so it is one of the equations `tamarinProperty` statements are modulo. -/
theorem verifyEq_mem_moduloTheory : verifyEq ∈ ModuloTheory.equations registry := by decide

/-- A sample of the builtin part: rule 1 of the thirteen, `exp(x, one) = x`.
Commutation of exponents alone does not give it. -/
example : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
    protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide

/-- A sample of the destructor part: `extract(sign(m, k)) = m`. -/
example : ((.func Fun.extract [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]], .metaVar ⟨0⟩) :
    protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide

/-- **Faithfulness of the registry's carrier to all of `dh.spthy`'s equations**: two terms
have the same normal form exactly when they are equal modulo `dhE`.  This rests on the
certificate of the ground layer (`groundTop_cert`) over the destructor layer and
`DHGroup.top_cert`. -/
theorem registry_faithful :
    Normalization.IsNormalizingFor dhE registry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm

/-! ## The base model, and the transfer -/

/-- The equations of the base model: `dhE` without the verify equation. -/
abbrev baseE : Normalization.Equations protocolSig.toGTermSignature :=
  baseRtheory.equations

example : baseE = Tamalean.Theories.DHGroup.eqs dhSyms ++ destructors.equations := rfl

theorem baseRegistry_faithful :
    Normalization.IsNormalizingFor baseE baseRegistry.theory.normTerm :=
  fun s t => (GTheory.ofRTheory_termEq_iff baseRtheory s t).symm

/-- **The conservativity setup.**  `DH.registry` is `DH.baseRegistry` with the ground verify
equation added: same rules, and the ground layer on top of the base carrier.  Every rule
avoids `verify`, except the attacker's construction rule `c_verify`.  The construction rule
`c_true` of the right-hand side is registered.  Both checks are by `decide`. -/
def groundExtension : GroundExtension baseRegistry registry where
  base := baseRtheory
  ground := groundRules
  alien := withDestructors_alienSubterm _ _ _ _
  disjoint := ⟨by decide, by decide, by decide, by decide⟩
  rules_eq := rfl
  normB := rfl
  normV := rfl
  admissible := by decide
  rhs_constructible := by decide

/-- **The transfer for all-traces lemmas.**  A formula of the covered shape, proved in the
checker's reading over the base model, holds modulo the whole upstream theory `dhE`. -/
theorem holds_of_base {φ : TraceFormula protocolSig}
    (hφ : φ.forallAvoids groundRules.hasRule = true) (h : φ.Holds baseRegistry) :
    ModuloTheory.Holds registry φ :=
  ModuloTheory.holds_of_checker registry (groundExtension.holds hφ h)

/-! ## `exec` as a trace formula -/

/-- The agreement data `<A, B, k>`, as the frontend builds it (right-nested pairs), over
the metavariables `A ?0`, `B ?1`, `k ?2`. -/
def agreed : protocolSig.GTermPattern :=
  .func .pair [.metaVar ⟨0⟩, .func .pair [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]

/-- `lemma exec: exists-trace "Ex A B k #i #j. Commit('R','I',<A,B,k>) @ #i &
Commit('I','R',<A,B,k>) @ #j"`. -/
def execFormula : TraceFormula protocolSig :=
  .exM .msg ⟨0⟩ <| .exM .msg ⟨1⟩ <| .exM .msg ⟨2⟩ <| .exT ⟨0⟩ <| .exT ⟨1⟩ <|
    .and
      (.action (.ProtoAction .Commit
        [.concrete (.const "R"), .concrete (.const "I"), agreed]) ⟨0⟩)
      (.action (.ProtoAction .Commit
        [.concrete (.const "I"), .concrete (.const "R"), agreed]) ⟨1⟩)

/-! ## The honest run -/

private abbrev Term := protocolSig.GTerm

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

/-! ## In the checker's semantics -/

/-- **`exec` holds in the checker's semantics of the model** (the whole upstream theory): the
honest run is a witness. -/
theorem exec_sat : TraceFormula.Sat registry execFormula := by
  witness honestRun

/-- `exec` with the agents and the key written out. -/
private def execWith (k : Term) : TraceFormula protocolSig :=
  let data : protocolSig.GTermPattern :=
    .func .pair [.concrete A, .func .pair [.concrete B, .concrete k]]
  .exT ⟨0⟩ <| .exT ⟨1⟩ <| .and
    (.action (.ProtoAction .Commit [.concrete (.const "R"), .concrete (.const "I"), data]) ⟨0⟩)
    (.action (.ProtoAction .Commit [.concrete (.const "I"), .concrete (.const "R"), data]) ⟨1⟩)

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
        [.concrete (.const "R"), .concrete (.const "I"), .func .pair [.concrete A,
          .func .pair [.concrete B, .func .exp [.concrete gx, .metaVar ⟨0⟩]]]]) ⟨0⟩ :
      TraceFormula protocolSig).toNNF true)
    (TraceFormula.dummyTV protocolSig) TraceFormula.dummyIV = none := by decide +kernel

/-- **`lemma exec` of `dh.spthy`, in the checker form `Properties.exec`**, over the model with
all upstream equations. -/
theorem exec : Properties.exec := by
  obtain ⟨dt, htr, hfu, a, -, b, -, k, -, i, j, hi, hj⟩ := exec_sat
  refine ⟨dt, htr, hfu, i, j, registry.theory.normTerm a, registry.theory.normTerm b,
    registry.theory.normTerm k, ?_, ?_⟩
  · exact hi
  · exact hj

/-! ## Modulo the equations -/

/-- **`exec`, modulo all of `dh.spthy`'s equations.**  Some trace of the protocol has both
roles commit on one key, in the semantics over `dhE`-classes, which consults no normalizer.
It is derived from `exec_sat` by the transfer theorem.  The model-specific input is exactly
the faithfulness proof `registry_faithful`. -/
theorem exec_modE :
    TraceFormula.SatE registry.rules dhE execFormula :=
  (TraceFormula.sat_iff_satE registry.rules registry.theory registry_faithful
    (fun _ => rfl) (fun _ => rfl) execFormula).mp exec_sat

/-- `exec_modE`, unfolded: a valid trace modulo `dhE` in which the class of
`Commit("R", "I", <a, <b, k>>)` occurs at `i` and that of `Commit("I", "R", <a, <b, k>>)`
at `j`. -/
theorem exec_modE_unfolded :
    existsTraceE registry.rules dhE fun dt =>
      ∃ (a b k : protocolSig.GTerm) (i j : Nat),
        dt.actionAtIdx dhE
          (Quotient.mk (actionSetoid (Sig := protocolSig) dhE)
            (.ProtoAction .Commit
              [.const "R", .const "I", .func .pair [a, .func .pair [b, k]]])) i ∧
        dt.actionAtIdx dhE
          (Quotient.mk (actionSetoid (Sig := protocolSig) dhE)
            (.ProtoAction .Commit
              [.const "I", .const "R", .func .pair [a, .func .pair [b, k]]])) j := by
  obtain ⟨dt, htr, hfu, a, -, b, -, k, -, i, j, hi, hj⟩ := exec_modE
  exact ⟨dt, htr, hfu, a, b, k, i, j, hi, hj⟩

/-! ## The faithfulness hypothesis is not vacuous -/

/-- `~0` at the equation's single metavariable. -/
private def unitValuation : protocolSig.TermValuation := fun _ => .fresh 0

/-- The free carrier — the identity, i.e. no normalizer at all — is **not** faithful to
Tamarin's DH equations: rule 1 relates `exp(~0, one)` and `~0`, which the identity keeps
apart.  So a proof against the free semantics transfers to the empty theory, never to
`dhE`: a statement modulo `dhE` needs a carrier faithful to `dhE`, which is what
`registry_faithful` supplies. -/
theorem free_not_faithful :
    ¬ Normalization.IsNormalizingFor dhE (GTheory.free protocolSig).normTerm := by
  intro h
  have hmem : ((.func Fun.exp [.metaVar ⟨0⟩, .func Fun.one []], .metaVar ⟨0⟩) :
      protocolSig.GTermPattern × protocolSig.GTermPattern) ∈ dhE := by decide
  have heq := (h _ _).mp (Normalization.EquationalEq.equation hmem unitValuation)
  exact absurd heq (by decide)

/-- **The base carrier is not faithful to `dhE` either**: it keeps the verify redex
`verify(sign(~0, ~1), pk(~1))` apart from `true`.  So the model needs the ground layer, and
statements over `baseRegistry` alone would not be statements modulo `dhE`. -/
theorem base_not_faithful :
    ¬ Normalization.IsNormalizingFor dhE baseRegistry.theory.normTerm := by
  intro h
  have heq := (h _ _).mp (Normalization.EquationalEq.equation verifyEq_mem
    (fun x => .fresh x.val))
  exact absurd heq (by decide)

end Tamalean.Examples.DH.Modulo
