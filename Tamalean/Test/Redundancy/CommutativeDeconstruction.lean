module

public import Tamalean.Test.Redundancy.NormalConstruction
meta import Tamalean.Test.Redundancy.NormalConstruction
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Deconstruction at a commutative symbol, end to end

At a commutative symbol the attacker's deconstruction rule at the second argument,
`[KU x, KD y] --> [KD f(x, y)]`, does what the rule at the first does with the arguments swapped.
Tamarin has one rule there (`d_xor`), or none (`mult`); the criterion
(`CommutativeDeconstruction.criterion`) keeps the traces without a step of the rule at the second
argument, and its elimination swaps such a step into the rule at the first.

Two models, one per theory, each leak two fresh names, which the attacker combines by the rule at
the second argument of `⊕` (`d_xor_1`) or of `mult` (`d_mult_1`).  What is checked here, for both:

* the requirements the frontend has the kernel decide (`registryCommutative`): the carrier
  records the symbol as commutative, and the model has the rule at its first argument; the
  criteria are the built-in ones (with normal deduction, for the model over xor) with this one on
  top, and the pattern `kdSecondArgument`;
* the elimination on a concrete trace, by `decide`: the step of the rule at the second argument
  becomes the rule at the first, the result replays, has the same labels once `KU` actions and
  silent steps are dropped, and no step of the rule at the second argument;
* the pattern closes a context that names such a step;
* the proofs' axioms.

The Diffie-Hellman model here also leaks the product of the two names, which nobody knows
before the step: its rule fails the multiplication restriction, so the frontend reports an error
and declares it without criteria, and the test runs the criterion's own elimination and pattern
on it.  A third model, without the product, has
normal deduction (`Tamalean/Test/Redundancy/NormalDeduction.lean`), which admits no
deconstruction at `mult`: its elimination answers `d_mult_1` by the construction `ku_mult`
before this criterion's runs, and its pattern `kdUnadmittedRule` closes every context that
`kdSecondArgument` closes.  The criterion and its pattern stay among such a model's all the
same.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.CommutativeDeconstruction

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

tamarin_theory XorPairs
builtins: xor
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(~n), Out(~k)]
end

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Leak`
-/
#guard_msgs (substring := true) in
tamarin_theory DhProducts
builtins: diffie-hellman
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(~n), Out(~k), Out(~n * ~k)]
end

tamarin_theory DhPairs
builtins: diffie-hellman
rule Leak: [Fr(~n), Fr(~k)] --[Secret(~n)]-> [Out(~n), Out(~k)]
end

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Steps of the deconstruction rule at the second argument of one of `syms`, counted. -/
private def secondArgument {S : GProtocolSignature} [Destructors S.toGTermSignature] (syms : List S.FunSym)
    (dt : GDetailedTrace S) : Nat :=
  (dt.filter fun st => syms.any fun f =>
    decide (st.lawfulRule.rule = AttackerRules.kdTheoryRule S f 1)).length

/-! ## Xor -/

namespace XorCase

open XorPairs

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The carrier records `⊕` as commutative. -/
example : registry.theory.commutative = [Fun.xor] := by decide +kernel

/-- The criteria are the built-in ones with normal deduction, this one among them, and
deconstruction before construction with fresh names on top… -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      normalConstructionCriterion registryNormalConstruction.inT dt ∧
        normalDeduction registryNormalDeduction.tests dt ∧
        pairingCriterion registry [registryPairingHead] dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry [registryPairingHead])
          registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion [] dt ∧ ForbiddenDeconstruction.criterion (fun _ => false) dt :=
  Builtin.nonRedundant_iff

/-- …with its pattern after normal construction's, normal deduction's and pairing's, and before
fresh names'. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "kdUnadmittedKey", "illegalCoerce", "kdSecondArgument", "kdFresh"] :=
  rfl

def n : Term := .fresh 0
def k : Term := .fresh 1

/-- The attacker receives `~n` and `~k`, coerces `~n`, and combines them by `d_xor_1`:
`[KU ~n, KD ~k] --> [KD ~n ⊕ ~k]`, which it coerces. -/
def combine : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [n]),
   (AttackerRules.coerce S, vals [n]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.kdTheory S Fun.xor 1 (by decide), vals [n, k]),
   (AttackerRules.coerce S, vals [registry.theory.normTerm (.func Fun.xor [n, k])])]

def dt : GDetailedTrace S := registry.traceOf combine

/-- The run is a run of the model, with one step the criterion rules out. -/
example : (registry.replay combine).isSome = true := by decide +kernel

example : secondArgument [Fun.xor] dt = 1 := by decide +kernel

/-- **The elimination swaps it into `d_xor_0`**, `[KD ~k, KU ~n] --> [KD ~k ⊕ ~n]`… -/
example : (CommutativeDeconstruction.eliminate registry dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "d_xor_0", "coerce"] := by
  decide +kernel

/-- …whose result replays… -/
example :
    (registry.replayFrom initialState (CommutativeDeconstruction.eliminate registry dt)).isSome =
      true := by
  decide +kernel

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (CommutativeDeconstruction.eliminate registry dt).kuFreeLabels = dt.kuFreeLabels := by
  decide +kernel

/-- …and no step of the rule at the second argument. -/
example : secondArgument [Fun.xor] (CommutativeDeconstruction.eliminate registry dt) = 0 := by
  decide +kernel

/-- **Among the model's criteria normal deduction answers the step first**, before this
criterion's elimination runs: `d_xor_1` has no admitted instance, and the closure builds
`~k ⊕ ~n` by `ku_xor(~k, ~n)` after a `coerce` of each name; the `coerce` of `~n` moves there
(nothing reads `KU(~n)` before), and that of the sum goes. -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_xor"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true ∧
    (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels ∧
    secondArgument [Fun.xor] (criteria.eliminate dt) = 0 := by
  decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

private def xor1Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.xor 1 (by decide)) fun m => .metaVar m)]

private def xor0Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.xor 0 (by decide)) fun m => .metaVar m)]

/-- **The pattern closes a context that names a step of `d_xor_1`**, as normal deduction's
`kdUnadmittedRule` does, and not one that names a step of `d_xor_0`. -/
example : criteria.patterns.map (fun p => p.check (.of xor1Ctx) xor1Ctx) =
    [false, true, false, false, false, false, false, true, false] := by
  decide +kernel

example : criteria.patterns.map (fun p => p.check (.of xor0Ctx) xor0Ctx) =
    [false, false, false, false, false, false, false, false, false] := by
  decide +kernel

end XorCase

/-! ## Diffie-Hellman -/

namespace DhCase

open DhProducts

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- The carrier records `mult` as commutative; `exp` is not. -/
example : registry.theory.commutative = [Fun.mult] := by decide +kernel

def n : Term := .fresh 0
def k : Term := .fresh 1

/-- The attacker receives `~n` and `~k`, coerces `~n`, and multiplies them by `d_mult_1`:
`[KU ~n, KD ~k] --> [KD ~n * ~k]`, which it coerces. -/
def combine : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [n]),
   (AttackerRules.coerce S, vals [n]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.kdTheory S Fun.mult 1 (by decide), vals [n, k]),
   (AttackerRules.coerce S, vals [registry.theory.normTerm (.func Fun.mult [n, k])])]

def dt : GDetailedTrace S := registry.traceOf combine

example : (registry.replay combine).isSome = true := by decide +kernel

example : secondArgument [Fun.mult] dt = 1 := by decide +kernel

/-- **The criterion's elimination swaps it into `d_mult_0`.** -/
example : (CommutativeDeconstruction.eliminate registry dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "coerce", "irecv", "d_mult_0", "coerce"] := by
  decide +kernel

example : (registry.replayFrom initialState (CommutativeDeconstruction.eliminate registry dt)).isSome
    = true := by
  decide +kernel

example : (CommutativeDeconstruction.eliminate registry dt).kuFreeLabels = dt.kuFreeLabels := by
  decide +kernel

example : secondArgument [Fun.mult] (CommutativeDeconstruction.eliminate registry dt) = 0 := by
  decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  ⟨GRuleRegistry.replay_traces (by decide +kernel),
    GDetailedTrace.freshUnique_of_occ (by decide +kernel)⟩

theorem eliminate_dt : registry.ValidTrace (CommutativeDeconstruction.eliminate registry dt) ∧
    CommutativeDeconstruction.criterion registry (CommutativeDeconstruction.eliminate registry dt) :=
  ⟨CommutativeDeconstruction.eliminate_valid registryCommutative dt_valid,
    CommutativeDeconstruction.eliminate_criterion registryCommutative⟩

private def mult1Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.mult 1 (by decide)) fun m => .metaVar m)]

private def exp1Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.exp 1 (by decide)) fun m => .metaVar m)]

/-- The pattern closes a context that names a step of `d_mult_1`; the rule at the exponent of
`exp`, which is not commutative, stays. -/
example : (Tamalean.Metatheory.CommutativeDeconstruction.secondArgument (registry := registry) fun _ => True).check
    (.of mult1Ctx) mult1Ctx = true := by
  decide +kernel

example : (Tamalean.Metatheory.CommutativeDeconstruction.secondArgument (registry := registry) fun _ => True).check
    (.of exp1Ctx) exp1Ctx = false := by
  decide +kernel

end DhCase

/-! ## Diffie-Hellman, with normal deduction -/

namespace DhNormalCase

open DhPairs

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- The model's rule does not multiply, so its criteria have normal deduction, with its four
patterns; the criterion on the second argument and its pattern come after pairing, and
deconstruction before construction with fresh names (`kdFresh`) last. -/
example : criteria.patterns.map (·.name) =
    ["kuOffLayer", "kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels",
      "illegalCoerce", "kdSecondArgument", "kdFresh", "impossibleChain",
      "forbiddenExp"] :=
  rfl

def n : Term := .fresh 0
def k : Term := .fresh 1

/-- The trace of `DhCase`: the attacker multiplies `~n` and `~k` by `d_mult_1`. -/
def combine : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [n]),
   (AttackerRules.coerce S, vals [n]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.kdTheory S Fun.mult 1 (by decide), vals [n, k]),
   (AttackerRules.coerce S, vals [registry.theory.normTerm (.func Fun.mult [n, k])])]

def dt : GDetailedTrace S := registry.traceOf combine

example : (registry.replay combine).isSome = true := by decide +kernel

/-- **Normal deduction's elimination answers `d_mult_1` by a construction**: no deconstruction at
`mult` is admitted, so the product is built by `ku_mult` from the two names, each coerced.  This
criterion's elimination, which runs last, finds no step to swap. -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "Leak", "irecv", "irecv", "coerce", "coerce", "ku_mult"] := by
  decide +kernel

example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

example : secondArgument [Fun.mult] (criteria.eliminate dt) = 0 := by decide +kernel

private def mult1Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.mult 1 (by decide)) fun m => .metaVar m)]

private def exp1Ctx : Ctx S :=
  [.node ⟨0⟩ (Node.ofSubst (AttackerRules.kdTheory S Fun.exp 1 (by decide)) fun m => .metaVar m)]

/-- **Two patterns close a context that names a step of `d_mult_1`**: normal deduction's
`kdUnadmittedRule`, which the search meets first, and `kdSecondArgument`, which is redundant on
this model and kept.  The rule at the exponent of `exp`, which this criterion leaves alone, is
closed by the first. -/
example : criteria.patterns.map (fun p => p.check (.of mult1Ctx) mult1Ctx) =
    [false, true, false, false, false, false, true, false, false, false] := by
  decide +kernel

example : criteria.patterns.map (fun p => p.check (.of exp1Ctx) exp1Ctx) =
    [false, true, false, false, false, false, false, false, false, false] := by
  decide +kernel

end DhNormalCase

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``XorCase.eliminate_dt, ``DhCase.eliminate_dt,
      ``Tamalean.Metatheory.CommutativeDeconstruction.eliminate_valid,
      ``Tamalean.Metatheory.CommutativeDeconstruction.eliminate_criterion,
      ``Tamalean.Metatheory.CommutativeDeconstruction.kuFreeLabels_eliminate,
      ``Tamalean.Metatheory.CommutativeDeconstruction.transition_commuteStep,
      ``Tamalean.Metatheory.keepsKU_of_map, ``Tamalean.Metatheory.normalConstructionCriterion_map,
      ``Tamalean.Metatheory.pairingCriterion_map,
      ``Tamalean.Engine.RTheory.rNorm_comm] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

#print axioms Tamalean.Metatheory.CommutativeDeconstruction.eliminate_valid
#print axioms Tamalean.Metatheory.pairingCriterion_map

end Tamalean.Test.Redundancy.CommutativeDeconstruction
