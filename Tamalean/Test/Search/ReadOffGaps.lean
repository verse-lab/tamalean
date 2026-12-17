module

public import Tamalean.Examples.Minimal.Properties
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Search.Completeness
meta import Tamalean.Examples.Minimal.Properties
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Search.Completeness

/-!
# Leaves whose trace read off the graph is no trace

The solved check's last condition decides that the trace read off a leaf's graph
(`SolvedForm.laidTrace`) replays (`SolvedForm.traceFailure`); on a model and a seed of the scope
it does, at a leaf that passes the check's other conditions
(`OpenReachable.nonRedundantB_eq_false`).  This file has three leaves that pass the other
conditions and whose trace does not replay, at which the search has no move:

* **`KU` premises not logged** (`NoKuLog`): the model `P: [ In(x) ] --[ A(x) ]-> [ ]`, its
  registry with one more attacker rule, `badku: [] --[]-> [KU('z')]`, which concludes a `KU` it
  does not log.  The registry fails `kuLoggedB` (`ModelScope.kuLogged`), so the search, whose
  evidence is the checks (`RegistryEvidence.ofChecks`), logs no `KU` premise of a node before it
  (`exploitAt`).  From `A('c') @ #0` it adds `P` and the `isend`
  that sends `'c'`, whose premise `KU('c')` is trivial.  The trace read off the leaf is
  `isend('c'), P('c')`, whose first step cannot fire; `pub('c'), isend('c'), P('c')` is an
  attack.
* **A public name without `pub`** (`NoPub`): the same model's registry without `pub`, which fails
  `nameRulesB` (`ModelScope.nameRules`).  The `KU('c')` logged before the `isend` is trivial, and
  no rule logs it: the trace read off the
  leaf has a step of no rule there, and no trace realizes the leaf, since no rule gives the
  attacker `'c'`.
* **Two loggings of one `KU` without the merges** (`Unmerged`): `P: [ In(h(x)) ] --[ A(x) ]-> [ ]`
  and `Q: [ In(h(x)) ] --[ B(x) ]-> [ ]`, with the data of no criteria, from `B(?0) @ #0` and
  `A(?0) @ #1`.  The search solves one logging of `KU(h(?0))` by `ku_h`; the other is settled
  because a step concludes `KU(h(?0))`, whatever the order, and nothing merges the two.  The trace
  read off the leaf derives `h(~0)` at the class of the second logging before `KU(~0)`.  The
  attack exists, in the other order.

The first two are outside the scope of the completeness statements, which asks for Tamarin's
intruder: rules that derive every name (`pub`, `gen_fresh`), each logging and concluding the `KU`
it derives, which Tamarin's are, and with which it always logs a node's `KU` premises before the
node.  Each passes every other check of the model's part of the scope, so they are the reason for
the two checks: with the model's own criteria the search has no move at a leaf that fails only the
check's last condition.  The third is outside it
(no criteria), where the general form of the attack
(`SearchReachable.attack_of_solved_anyCriteria`) needs the decided condition.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.ReadOffGaps

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend

tamarin_theory Recv
functions: h/1
rule P: [ In(x) ] --[ A(x) ]-> [ ]
end

tamarin_theory Twice
functions: h/1
rule P: [ In(h(x)) ] --[ A(x) ]-> [ ]
rule Q: [ In(h(x)) ] --[ B(x) ]-> [ ]
end

end Tamalean.Test.Search.ReadOffGaps

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

namespace Tamalean.Test.Search.ReadOffGaps

/-- The search from `seed` with `fuel`, and each of its open leaves: whether its path ran out of
fuel, the condition of the solved check it fails first, the rules of the trace read off it, and
whether that trace replays. -/
def leaves {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (fuel : Nat) (seed : Ctx Sig) : List (Bool × Option String × List String × Bool) :=
  match synthPlanE registry D fuel seed with
  | .ok _ => []
  | .error ls => ls.map fun l =>
      let w := laidTrace registry l.ctx {}
      (l.fuelOut, (leafFailure registry D [] l).toOption.bind (·.map (·.condition)),
        w.map fun st => (registry.rules[st.rule]?.map (·.name)).getD "none",
        (replayD registry w).isSome)

/-- Whether the search has a move at its open leaves. -/
def moves {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (fuel : Nat) (seed : Ctx Sig) : List Bool :=
  match synthPlanE registry D fuel seed with
  | .ok _ => []
  | .error ls => ls.map fun l => !(acceptedMoves registry D l.ctx l.memo l.next).isEmpty

namespace NoKuLog

open Recv

abbrev S := protocolSig

/-- An attacker rule that concludes a `KU` it does not log. -/
def badku : GLawfulProtocolRule S :=
  ⟨{ name := "badku", params := [], premises := [], actions := [],
      conclusions := [.KU (.const "z")] }, .attacker, by decide⟩

/-- The model's registry with `badku`. -/
def reg : GRuleRegistry S := { rules := registry.rules ++ [badku] }

instance : RegistryCarrier reg := ⟨registry.theory⟩

def D : CriteriaData S := (HasRedundancyCriteria.criteria (registry := registry)).checkerData
def seed : Ctx S := [.observed (.ProtoAction .A [.const "c"]) ⟨0⟩]

-- the registry is outside the scope: it fails `kuLoggedB`, and only that among the checks of the
-- model's part of the scope that are Booleans
#guard reg.kuLoggedB == false
#guard reg.attackerRulesB && reg.inOnlyFromSendB && reg.frFromFreshB && reg.nameRulesB &&
  reg.kuConcludedB && reg.frOnlyFromFrB && reg.attackerActionsAloneB && reg.unprimedNamesB &&
  reg.constructorOnlyB && reg.sidesConstructorOnlyB && reg.sidesOnVariablesB
#guard seed.seedScopeB reg.theory

-- one open leaf, not out of fuel, that fails the last condition only; its trace does not replay,
-- and the search has no move there
#guard leaves reg D 40 seed == [(false, some "the trace", ["isend", "P"], false)]
#guard moves reg D 40 seed == [false]

-- a report on that leaf says why it is outside the scope
#guard scopeNotes reg D seed == ["a rule of the model concludes a `KU` it does not log"]

-- an attack
#guard (replayD reg [⟨reg.rules.findIdx (·.name == "pub"), [.const "c"]⟩,
  ⟨reg.rules.findIdx (·.name == "isend"), [.const "c"]⟩,
  ⟨reg.rules.findIdx (·.name == "P"), [.const "c"]⟩]).isSome

-- the model's own registry is Tamarin's intruder, and there the leaf is solved
#guard registry.nameRulesB && registry.kuLoggedB && registry.kuConcludedB && registry.frOnlyFromFrB
#guard leaves registry D 40 seed == [(false, none, ["pub", "isend", "P"], true)]

end NoKuLog

namespace NoPub

open Recv

abbrev S := protocolSig

/-- The model's registry without `pub`. -/
def reg : GRuleRegistry S :=
  { rules := registry.rules.filter (·.name != "pub") }

instance : RegistryCarrier reg := ⟨registry.theory⟩

-- the registry is outside the scope: it fails `nameRulesB`, and only that among the checks of the
-- model's part of the scope that are Booleans
#guard reg.nameRulesB == false
#guard reg.attackerRulesB && reg.inOnlyFromSendB && reg.frFromFreshB && reg.kuLoggedB &&
  reg.kuConcludedB && reg.frOnlyFromFrB && reg.attackerActionsAloneB && reg.unprimedNamesB &&
  reg.constructorOnlyB && reg.sidesConstructorOnlyB && reg.sidesOnVariablesB

-- one open leaf that fails the last condition only: its trace has a step of no rule
#guard leaves reg NoKuLog.D 40 NoKuLog.seed ==
  [(false, some "the trace", ["none", "isend", "P"], false)]

-- a report on that leaf says why it is outside the scope
#guard scopeNotes reg NoKuLog.D NoKuLog.seed ==
  ["the model's attacker has no `pub` or no `gen_fresh`, so a name's `KU` may have no rule"]
#guard moves reg NoKuLog.D 40 NoKuLog.seed == [false]

end NoPub

namespace Unmerged

open Twice

abbrev S := protocolSig

def seed : Ctx S :=
  [.observed (.ProtoAction .B [.metaVar ⟨0⟩]) ⟨0⟩, .observed (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨1⟩]

-- without criteria, the leaf fails the last condition only: the first `ku_h` comes before
-- `gen_fresh`, which gives the attacker `~0`
#guard leaves registry {} 60 seed ==
  [(false, some "the trace", ["fr", "ku_h", "isend", "Q", "gen_fresh", "ku_h", "isend", "P"],
    false)]

-- with the seed's actions in the other order, the trace is laid out the other way and replays
#guard leaves registry {} 60 seed.reverse ==
  [(false, none, ["fr", "gen_fresh", "ku_h", "isend", "Q", "ku_h", "isend", "P"], true)]

end Unmerged

end Tamalean.Test.Search.ReadOffGaps
