import Tamalean.Core
import Tamalean.Examples.Minimal.MinimalPSK
import Tamalean.Examples.DH.Model
import Tamalean.Examples.Xor.Model
import Tamalean.Test.Frontend.Builtins
import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Test.Spthy.DeepDestructors

/-!
# The registry's evidence

The facts about a registry's rules that both plan checkers read (`RegistryEvidence`): only
`irecv` and the deconstruction rules conclude `KD`, every rule concluding `KU p` logs `KU p`,
every rule logging `KU p` concludes it, every rule concluding an `In` is `isend`, and only copies
of `fr` conclude `Fr`.  The frontend decides them once per model, by the kernel, and registers the
record with literal Booleans (`RegistryEvidence.decided`); a registry built by hand has the checks
themselves, evaluated where they are read (`RegistryEvidence.ofChecks`).  What is checked here:

* **the record of three models**, MinimalPSK, Diffie–Hellman and xor: the instance found is the
  frontend's, its Booleans are literals and all `true`, and the facts follow as propositions;
* **every model the frontend builds in the modules this file imports passes every check**,
  `inOnlyFromSendB` among them, read off the instances in the environment;
* **the reductions read the record**: with a record that leaves a fact out, the reduction that
  needs it is rejected, on a registry that has the fact;
* **a registry built by hand** has the checks as its record;
* **a check that fails**: a rule other than `isend` that concludes an `In` fails
  `inOnlyFromSendB`, its record says so, and `inLog` is rejected there.
-/

namespace Tamalean.Test.Checker.RegistryEvidence

open Lean Meta
open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

/-- Every fact of a record holds. -/
def allFacts {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}
    (E : RegistryEvidence registry) : Bool :=
  E.kdFromOutputs && E.kuLogged && E.kuConcluded && E.inOnlyFromSend && E.frFromFresh &&
    E.frOnlyFromFr

/-! ## Three models -/

section MinimalPSK
open Tamalean.Examples.Minimal.MinimalPSK

/-- The instance found is the frontend's, and its Booleans are literals: the kernel decided the
checks once, where the model is defined. -/
example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : registryEvidence =
    RegistryEvidence.decided registry true true true true true true (by decide +kernel) := rfl
example : allFacts registryEvidence = true := rfl

/-- The facts, as propositions. -/
example : registry.kdFromOutputs := RegistryEvidence.kdFromOutputs_sound rfl
example : registry.kuLogged := RegistryEvidence.kuLogged_sound rfl
example : registry.kuConcluded := RegistryEvidence.kuConcluded_sound rfl
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl
example : registry.frFromFresh := RegistryEvidence.frFromFresh_sound rfl

end MinimalPSK

section DH
open Tamalean.Examples.DH.DH

example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : registryEvidence =
    RegistryEvidence.decided registry true true true true true true (by decide +kernel) := rfl
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl

end DH

section Xor
open Tamalean.Examples.Xor.LAK06

example : (inferInstance : RegistryEvidence registry) = registryEvidence := rfl
example : registryEvidence =
    RegistryEvidence.decided registry true true true true true true (by decide +kernel) := rfl
example : registry.inOnlyFromSend := RegistryEvidence.inOnlyFromSend_sound rfl

end Xor

/-! ## Every model here

The frontend registers a record for every registry it builds (`<registry>Evidence`).  Each of
those in the environment, the models of the modules imported above, records every fact: over
Diffie–Hellman, xor and multiset union, with ground equations, and with equations below their
carrier's root. -/

/-- The records in the environment, the frontend's: their names and whether every fact holds. -/
def frontendRecords : MetaM (List (Name × Bool)) := do
  let mut out := []
  for (c, ci) in (← getEnv).constants.toList do
    unless ci.type.isAppOf ``RegistryEvidence do continue
    let args := ci.type.getAppArgs
    let all := mkApp3 (mkConst ``allFacts) args[0]! args[1]!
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

/-! ## The reductions read the record -/

private abbrev S := Tamalean.Examples.Minimal.MinimalPSK.protocolSig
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

/-- A reachable `KU(?0)` at `#0`, and a reachable `In(?0)` at `#0`. -/
private def kuCtx : Ctx S := [.factInState (.KU (mv 0)) ⟨0⟩]
private def inCtx : Ctx S := [.factInState (.In (mv 0)) ⟨0⟩]

/-- With the frontend's record, `kuLog` and `inLog` are accepted… -/
example : (checkReduction registry [] kuCtx (.kuLog (mv 0) ⟨0⟩)).isSome = true := by
  decide +kernel
example : (checkReduction registry [] inCtx (.inLog (mv 0) ⟨0⟩)).isSome = true := by
  decide +kernel

/-- …and with a record that leaves the fact out, on the same registry, they are not: the
reductions read the record, and evaluate no check. -/
example : @checkReduction S registry noKuLogged [] kuCtx (.kuLog (mv 0) ⟨0⟩) = none := by
  decide +kernel
example : @checkReduction S registry noInOnlyFromSend [] inCtx (.inLog (mv 0) ⟨0⟩) = none := by
  decide +kernel

/-- The same for the uniqueness of a fresh name, which two steps take. -/
private def frCtx : Ctx S := [.frPremise (mv 0) ⟨0⟩, .frPremise (mv 0) ⟨1⟩]
example : checkReduction registry [] frCtx (.freshUnique (mv 0)) =
    some [[Constraint.eqIdx ⟨0⟩ ⟨1⟩] ++ frCtx] := by decide +kernel
example : @checkReduction S registry noFrFromFresh [] frCtx (.freshUnique (mv 0)) = none := by
  decide +kernel

end Reads

/-! ## A registry built by hand, and a check that fails -/

section Hand
open Tamalean.Examples.Minimal.MinimalPSK

/-- A registry built by hand, without the frontend: the attacker's send and receive. -/
private def handRegistry : GRuleRegistry S :=
  { rules := [AttackerRules.isend S, AttackerRules.irecv S] }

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
  { rules := forward :: registry.rules, theory := registry.theory }

/-- It fails `inOnlyFromSendB`, and passes the other checks; its record says so. -/
example : withForward.inOnlyFromSendB = false := by decide +kernel
example : RegistryEvidence.inOnlyFromSend (registry := withForward) = false := by decide +kernel
example : (withForward.kdFromOutputsB && withForward.kuLoggedB && withForward.kuConcludedB &&
    withForward.frFromFreshB) = true := by decide +kernel

/-- So `inLog` is rejected there: a received message need not have been sent by the attacker. -/
example : checkReduction withForward [] [.factInState (.In (mv 0)) ⟨0⟩] (.inLog (mv 0) ⟨0⟩) =
    none := by decide +kernel

end Hand

/-! ## Axioms -/

/--
info: 'Tamalean.Core.RegistryEvidence.decided' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms RegistryEvidence.decided

end Tamalean.Test.Checker.RegistryEvidence
