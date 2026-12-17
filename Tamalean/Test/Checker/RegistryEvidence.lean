module

public import Tamalean.Metatheory
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.Xor.Model
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
public import Tamalean.Test.Spthy.DeepDestructors
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.Xor.Model
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Test.Spthy.DeepDestructors
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The registry's evidence

The facts about a registry's rules that both plan checkers read (`RegistryEvidence`): only
`irecv` and the deconstruction rules conclude `KD`, every rule concluding `KU p` logs `KU p`,
every rule logging `KU p` concludes it, every rule concluding an `In` is `isend`, and only copies
of `fr` conclude `Fr`.  The frontend registers for every model a record with literal Booleans
(`RegistryEvidence.ofSplit`): every registry it builds is the default attacker followed by
protocol rules (`<registry>_split`), of which all but the first fact are proved once, and the
kernel decides the first once per model; the record is the checks' own
(`<registry>Evidence_eq`).  A registry built by hand has the checks themselves, evaluated where
they are read (`RegistryEvidence.ofChecks`).  What is checked here:

* **the record of three models**, MinimalPSK, Diffie–Hellman and xor: the instance found is the
  frontend's, its Booleans are literals and all `true`, it is the checks' own record, and the
  facts follow as propositions;
* **every model the frontend builds in the modules this file imports passes every check**,
  `inOnlyFromSendB` among them, read off the instances in the environment, and has `pub` and
  `gen_fresh`: so it has Tamarin's intruder, as the scope of the completeness statements asks
  (`ModelScope`);
* **the reductions read the record**: with a record that leaves a fact out, the exploitation of
  a node's premise that needs it adds nothing (`exploitAt`), and the reduction that needs it is
  rejected, on a registry that has the fact;
* **a registry built by hand** has the checks as its record;
* **a check that fails**: a rule other than `isend` that concludes an `In` fails
  `inOnlyFromSendB`, its record says so, and a received message gets no sending step there
  (`exploitAt`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.RegistryEvidence

open Lean Meta
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- Every fact of a record holds. -/
def allFacts {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (E : RegistryEvidence registry) : Bool :=
  E.kdFromOutputs && E.kuLogged && E.kuConcluded && E.inOnlyFromSend && E.frFromFresh &&
    E.frOnlyFromFr

/-! ## Three models -/

section MinimalPSK
open Tamalean.Examples.Minimal.MinimalPSK

/-- The instance found is the frontend's, its Booleans are literals, and it is the checks' own
record. -/
example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : registryEvidence = RegistryEvidence.ofSplit registry_split true (by decide +kernel) :=
  rfl
example : allFacts registryEvidence = true := rfl
example : registryEvidence = RegistryEvidence.ofChecks registry := registryEvidence_eq

/-- The facts, as propositions. -/
example : registry.kdFromOutputs := RegistryEvidence.kdFromOutputs_sound rfl
example : registry.kuLogged := RegistryEvidence.kuLogged_sound rfl
example : registry.kuConcluded := RegistryEvidence.kuConcluded_sound rfl
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl
example : registry.frFromFresh := RegistryEvidence.frFromFresh_sound rfl

end MinimalPSK

section DH
open Tamalean.Examples.DH.Dh

example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : allFacts registryEvidence = true := rfl
example : registryEvidence = RegistryEvidence.ofChecks registry := registryEvidence_eq
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl

end DH

section Xor
open Tamalean.Examples.Xor.LAK06

example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : allFacts registryEvidence = true := rfl
example : registryEvidence = RegistryEvidence.ofChecks registry := registryEvidence_eq
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl

end Xor

/-! ## Every model here

The frontend registers a record for every registry it builds (`<registry>Evidence`).  Each of
those in the environment, the models of the modules imported above, records every fact: over
Diffie–Hellman, xor and multiset union, with ground equations, and with equations below their
carrier's root. -/

/-- The records in the environment, the frontend's: their names and whether every fact holds. -/
meta def frontendRecords : MetaM (List (Name × Bool)) := do
  let mut out := []
  for (c, ci) in (← getEnv).constants.toList do
    unless ci.type.isAppOf ``RegistryEvidence do continue
    let args := ci.type.getAppArgs
    let all := mkApp5 (mkConst ``allFacts) args[0]! args[1]! args[2]! args[3]!
      (mkConst c (ci.levelParams.map mkLevelParam))
    out := (c, (← whnfD all).isConstOf ``Bool.true) :: out
  return out

run_meta do
  let records ← frontendRecords
  if records.length < 12 then
    throwError "expected the records of at least 12 registries, found {records.length}"
  let failed := records.filter (!·.2)
  unless failed.isEmpty do
    throwError "these registries fail a check: {failed.map (·.1)}"

/-! Each of those registries has the attacker's rules that derive a name, `pub` and `gen_fresh`
(`GRuleRegistry.nameRulesB`), which the scope asks for (`ModelScope.nameRules`): the frontend
builds every registry with the default attacker's rules (`defaultAttackerRules`). -/

run_meta do
  let mut failed := #[]
  for (c, ci) in (← getEnv).constants.toList do
    unless ci.type.isAppOf ``RegistryEvidence do continue
    let args := ci.type.getAppArgs
    let names := mkAppN (mkConst ``GRuleRegistry.nameRulesB) args
    unless ← unsafe evalExpr Bool (mkConst ``Bool) names do
      failed := failed.push c
  unless failed.isEmpty do
    throwError "these registries lack `pub` or `gen_fresh`: {failed}"

/-! ## The reductions read the record -/

abbrev S := Tamalean.Examples.Minimal.MinimalPSK.protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

section Reads
open Tamalean.Examples.Minimal.MinimalPSK

/-- MinimalPSK's record, without one fact. -/
@[instance_reducible]
private def noKuLogged : RegistryEvidence registry where
  __ := registryEvidence
  kuLogged := false
  kuLogged_sound := nofun
@[instance_reducible]
private def noInOnlyFromSend : RegistryEvidence registry where
  __ := registryEvidence
  inOnlyFromSend := false
  inOnlyFromSend_sound := nofun
@[instance_reducible]
private def noFrFromFresh : RegistryEvidence registry where
  __ := registryEvidence
  frFromFresh := false
  frFromFresh_sound := nofun

/-- With the frontend's record, a node's `KU` premise is logged before it, and its `In` premise
gets its sending step (`exploitAt`)… -/
example : exploitAt registry ⟨0⟩ 1 (.KU (mv 0)) 0 =
    [Constraint.observed (.KU (mv 0)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩] := by decide +kernel
example : (exploitAt registry ⟨0⟩ 1 (.In (mv 0)) 0).isEmpty = false := by decide +kernel

/-- …and with a record that leaves the fact out, on the same registry, neither premise gets
anything: the reductions read the record, and evaluate no check. -/
example : @exploitAt S _ registry _ noKuLogged ⟨0⟩ 1 (.KU (mv 0)) 0 = [] := by decide +kernel
example : @exploitAt S _ registry _ noInOnlyFromSend ⟨0⟩ 1 (.In (mv 0)) 0 = [] := by decide +kernel

/-- A rule that takes a fresh name: `[Fr x] --> []`. -/
private def takeFr : GLawfulProtocolRule S :=
  ⟨{ name := "takeFr", params := [⟨0⟩], premises := [.Fr (mv 0)], actions := [],
      conclusions := [] }, .protocol, by decide⟩

/-- The same for the uniqueness of a fresh name, which two steps take. -/
private def frCtx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst takeFr fun _ => mv 0), .node ⟨1⟩ (Node.ofSubst takeFr fun _ => mv 0)]
example : checkReduction registry frCtx (.freshUnique (mv 0)) =
    some [[Constraint.eqIdx ⟨0⟩ ⟨1⟩] ++ frCtx] := by decide +kernel
example : @checkReduction S _ registry _ noFrFromFresh frCtx (.freshUnique (mv 0)) = none := by
  decide +kernel

end Reads

/-! ## A registry built by hand, and a check that fails -/

section Hand
open Tamalean.Examples.Minimal.MinimalPSK

/-- A registry built by hand, without the frontend: the attacker's send and receive. -/
private def handRegistry : GRuleRegistry S :=
  { rules := [AttackerRules.isend S, AttackerRules.irecv S] }

private instance : RegistryCarrier handRegistry := .free handRegistry

/-- Its record is the checks themselves, evaluated where they are read. -/
example : (inferInstance : RegistryEvidence handRegistry) =
    RegistryEvidence.ofChecks handRegistry := rfl
example : allFacts (inferInstance : RegistryEvidence handRegistry) = true := by decide +kernel

/-- A rule that concludes an `In` and is not `isend`: `[Out x] --> [In x]`, a channel the
attacker does not see. -/
private def forward : GLawfulProtocolRule S :=
  ⟨{ name := "forward", params := [⟨0⟩], premises := [.Out (mv 0)], actions := [],
      conclusions := [.In (mv 0)] }, .attacker, by decide⟩

/-- MinimalPSK's registry with it. -/
private def withForward : GRuleRegistry S :=
  { rules := forward :: registry.rules }

private instance : RegistryCarrier withForward := ⟨registry.theory⟩

/-- It fails `inOnlyFromSendB`, and passes the other checks; its record says so. -/
example : withForward.inOnlyFromSendB = false := by decide +kernel
example : @RegistryEvidence.inOnlyFromSend _ _ withForward inferInstance _ = false := by
  decide +kernel
example : (withForward.kdFromOutputsB && withForward.kuLoggedB && withForward.kuConcludedB &&
    withForward.frFromFreshB) = true := by decide +kernel

/-- So a received message gets no sending step there: it need not have been sent by the
attacker. -/
example : exploitAt withForward ⟨0⟩ 1 (.In (mv 0)) 0 = [] := by decide +kernel

end Hand

/-! ## Axioms -/

/--
info: 'Tamalean.Engine.RegistryEvidence.ofSplit_eq_ofChecks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RegistryEvidence.ofSplit_eq_ofChecks

end Tamalean.Test.Checker.RegistryEvidence
