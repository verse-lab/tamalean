module

public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Syntax.Deconstruction
public import Tamalean.Engine.Normalized.Freshness

/-!
# Facts about a registry's rules, decided once

Some reductions of the checker are sound on every trace of a registry whose rules have a
property: which rules conclude `KD`, `KU`, `In` or `Fr`, and what they log.  These are facts about
the rules, not about the traces, so each is decidable (`GRuleRegistry.kdFromOutputsB`,
`kuLoggedB`, `kuConcludedB`, `inOnlyFromSendB`, `frFromFreshB`, `frOnlyFromFrB`), and each
Boolean check implies its fact, stated as a `Prop` (`GRuleRegistry.kdFromOutputs`, `kuLogged`,
`kuConcluded`, `inOnlyFromSend`, `frFromFresh`, `frOnlyFromFr`).

`RegistryEvidence registry` records them: one Boolean per fact, with its soundness.  The
frontend decides the checks once per model, by the kernel, and registers the record as an
instance whose Booleans are literals (`RegistryEvidence.decided`).  Both plan checkers take the
record, the one over every trace (`checkPlan`) and the one over non-redundant traces
(`checkPlanR`), and a reduction reads a Boolean of it where it would otherwise evaluate a check
over the whole rule list.  A registry without such an instance, one built by hand, has
`RegistryEvidence.ofChecks`, whose Booleans are the checks themselves, evaluated where they are
read.

The record is no part of the redundancy criteria's data: the facts are about the registry, and
the checker over every trace, which has no criteria, needs them as much as the other.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The facts -/

/-- **Only the rule that receives an output and the deconstruction rules conclude `KD`**: every
rule of the registry with a `KD` conclusion is `irecv`, or has the destruction shape
(`GProtocolRule.isDeconstruction`).  Then a `KD` premise ends a chain of deconstruction steps
from a received output (`deconPath_of_premise`). -/
def GRuleRegistry.kdFromOutputs (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, DeconstructionFirst.concludesKD lr.rule = true →
    lr = AttackerRules.irecv Sig ∨ lr.rule.isDeconstruction = true

/-- Decidable form of `kdFromOutputs`.  A protocol rule concludes no `KD`, so it is a fact about
the attacker's rules. -/
def GRuleRegistry.kdFromOutputsB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    !DeconstructionFirst.concludesKD lr.rule || decide (lr = AttackerRules.irecv Sig) ||
      lr.rule.isDeconstruction

theorem GRuleRegistry.kdFromOutputs_of_B {registry : GRuleRegistry Sig}
    (h : registry.kdFromOutputsB = true) : registry.kdFromOutputs := by
  intro lr hlr hkd
  have hall := List.all_eq_true.mp h _ hlr
  simp only [hkd, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hall
  exact hall

/-- **Every rule that concludes `KU p` logs the action `KU p`**: the attacker's `coerce`, `pub`,
`gen_fresh` and construction rules do; protocol rules conclude no `KU`.  Then a `KU` in a state
was logged before. -/
def GRuleRegistry.kuLogged (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.KU p ∈ lr.rule.conclusions → GActionPattern.KU p ∈ lr.rule.actions

/-- Decidable form of `kuLogged`. -/
def GRuleRegistry.kuLoggedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .KU p => decide (GActionPattern.KU p ∈ lr.rule.actions)
    | _ => true

theorem GRuleRegistry.kuLogged_of_B {registry : GRuleRegistry Sig}
    (h : registry.kuLoggedB = true) : registry.kuLogged := by
  intro lr hlr p hp
  simpa using (List.all_eq_true.mp ((List.all_eq_true.mp h) lr hlr)) _ hp

/-- **Every rule that logs the action `KU p` concludes `KU p`**.  Then a logged `KU` is in the
state right after its step. -/
def GRuleRegistry.kuConcluded (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GActionPattern.KU p ∈ lr.rule.actions → GFactPattern.KU p ∈ lr.rule.conclusions

/-- Decidable form of `kuConcluded`. -/
def GRuleRegistry.kuConcludedB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    match ap with
    | .KU p => decide (GFactPattern.KU p ∈ lr.rule.conclusions)
    | _ => true

theorem GRuleRegistry.kuConcluded_of_B {registry : GRuleRegistry Sig}
    (h : registry.kuConcludedB = true) : registry.kuConcluded := by
  intro lr hlr p hp
  simpa using (List.all_eq_true.mp ((List.all_eq_true.mp h) lr hlr)) _ hp

/-- **Every rule that concludes an `In` is the attacker's `isend`**, `[KU x] --[K x]-> [In x]`.
Protocol rules conclude no `In` (`conclusionsProtocolOnly`), so it is a fact about the attacker's
rules.  Then a received message was sent by a step of `isend`, whose parameter is the message. -/
def GRuleRegistry.inOnlyFromSend (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.In p ∈ lr.rule.conclusions → lr = AttackerRules.isend Sig

/-- Decidable form of `inOnlyFromSend`. -/
def GRuleRegistry.inOnlyFromSendB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .In _ => decide (lr = AttackerRules.isend Sig)
    | _ => true

theorem GRuleRegistry.inOnlyFromSend_of_B {registry : GRuleRegistry Sig}
    (h : registry.inOnlyFromSendB = true) : registry.inOnlyFromSend := by
  intro lr hlr p hp
  simpa using (List.all_eq_true.mp ((List.all_eq_true.mp h) lr hlr)) _ hp

/-- **Every rule that concludes an `Fr` is the attacker's `fr`**, `[] --[Fresh x]-> [Fr x]`.  Then
a fresh name a step takes was generated by a step of `fr`, whose parameter is the name.  (Stronger
than `frFromFresh`, which allows copies of `fr` under other names.) -/
def GRuleRegistry.frOnlyFromFr (registry : GRuleRegistry Sig) : Prop :=
  ∀ lr ∈ registry.rules, ∀ p : Sig.GTermPattern,
    GFactPattern.Fr p ∈ lr.rule.conclusions → lr = AttackerRules.fr Sig

/-- Decidable form of `frOnlyFromFr`. -/
def GRuleRegistry.frOnlyFromFrB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    match fp with
    | .Fr _ => decide (lr = AttackerRules.fr Sig)
    | _ => true

theorem GRuleRegistry.frOnlyFromFr_of_B {registry : GRuleRegistry Sig}
    (h : registry.frOnlyFromFrB = true) : registry.frOnlyFromFr := by
  intro lr hlr p hp
  simpa using (List.all_eq_true.mp ((List.all_eq_true.mp h) lr hlr)) _ hp

/-! ## The record -/

/-- **The facts about a registry's rules that the checkers read**, each a Boolean with its
soundness: when the Boolean is `true`, the fact holds.

* `kdFromOutputs`: only `irecv` and the deconstruction rules conclude `KD`.  Where a `KD` premise
  comes from (`Reduction.solvePremise` on a `KD` premise) needs it;
* `kuLogged`: every rule concluding `KU p` logs `KU p`.  A node's `KU` premise is then logged
  before it (`exploitPremises`);
* `kuConcluded`: every rule logging `KU p` concludes it.  The graph sources of the attacker's
  knowledge read it (`Exposure.graphSource`, `KeyedOrigin.graphSource`);
* `inOnlyFromSend`: every rule concluding an `In` is `isend`.  A node's `In` premise then gets
  the `isend` node that sent it (`exploitPremises`);
* `frFromFresh`: only copies of the attacker's `fr` rule conclude `Fr` or log `Fresh`, so a fresh
  name is consumed once (`Reduction.freshUnique`, `Reduction.chainUnique`,
  `Reduction.consumerCollide`);
* `frOnlyFromFr`: every rule concluding an `Fr` is `fr` itself.  A node's `Fr` premise then gets
  the `fr` node that generated it (`exploitPremises`), as an `In` premise gets its `isend` node
  (with `inOnlyFromSend`) and a `KU` premise its logging (with `kuLogged`).

A model registers an instance whose Booleans the kernel decided once (`RegistryEvidence.decided`,
which the frontend emits); every other registry has `RegistryEvidence.ofChecks`. -/
class RegistryEvidence (registry : GRuleRegistry Sig) : Type where
  /-- Only `irecv` and the deconstruction rules conclude `KD`. -/
  kdFromOutputs : Bool
  /-- Every rule concluding `KU p` logs `KU p`. -/
  kuLogged : Bool
  /-- Every rule logging `KU p` concludes `KU p`. -/
  kuConcluded : Bool
  /-- Every rule concluding an `In` is `isend`. -/
  inOnlyFromSend : Bool
  /-- Only copies of `fr` conclude `Fr` or log `Fresh`. -/
  frFromFresh : Bool
  /-- Every rule concluding an `Fr` is `fr`. -/
  frOnlyFromFr : Bool
  kdFromOutputs_sound : kdFromOutputs = true → registry.kdFromOutputs
  kuLogged_sound : kuLogged = true → registry.kuLogged
  kuConcluded_sound : kuConcluded = true → registry.kuConcluded
  inOnlyFromSend_sound : inOnlyFromSend = true → registry.inOnlyFromSend
  frFromFresh_sound : frFromFresh = true → registry.frFromFresh
  frOnlyFromFr_sound : frOnlyFromFr = true → registry.frOnlyFromFr

/-- **The checks, evaluated where they are read**: the record every registry has, at low
priority.  A model's own instance, whose Booleans were decided once, takes precedence; this one
is for registries built by hand. -/
instance (priority := low) RegistryEvidence.ofChecks (registry : GRuleRegistry Sig) :
    RegistryEvidence registry where
  kdFromOutputs := registry.kdFromOutputsB
  kuLogged := registry.kuLoggedB
  kuConcluded := registry.kuConcludedB
  inOnlyFromSend := registry.inOnlyFromSendB
  frFromFresh := registry.frFromFreshB
  frOnlyFromFr := registry.frOnlyFromFrB
  kdFromOutputs_sound := GRuleRegistry.kdFromOutputs_of_B
  kuLogged_sound := GRuleRegistry.kuLogged_of_B
  kuConcluded_sound := GRuleRegistry.kuConcluded_of_B
  inOnlyFromSend_sound := GRuleRegistry.inOnlyFromSend_of_B
  frFromFresh_sound := GRuleRegistry.frFromFresh_of_B
  frOnlyFromFr_sound := GRuleRegistry.frOnlyFromFr_of_B

/-- The Booleans `kd`, `ku`, `kc`, `io`, `ff`, `fo` claim no more than the checks give: each that
is `true` is a check that passes. -/
def RegistryEvidence.checksHold (registry : GRuleRegistry Sig) (kd ku kc io ff fo : Bool) : Bool :=
  (!kd || registry.kdFromOutputsB) && (!ku || registry.kuLoggedB) &&
    (!kc || registry.kuConcludedB) && (!io || registry.inOnlyFromSendB) &&
    (!ff || registry.frFromFreshB) && (!fo || registry.frOnlyFromFrB)

/-- **The record of checks decided once**: the Booleans are literals, and `h`, which the kernel
decides where the record is defined (`decide +kernel`), says that each `true` one is a check that
passes.  The frontend registers this for every model, so a reduction reads a literal. -/
@[instance_reducible]
def RegistryEvidence.decided (registry : GRuleRegistry Sig) (kd ku kc io ff fo : Bool)
    (h : RegistryEvidence.checksHold registry kd ku kc io ff fo = true) :
    RegistryEvidence registry where
  kdFromOutputs := kd
  kuLogged := ku
  kuConcluded := kc
  inOnlyFromSend := io
  frFromFresh := ff
  frOnlyFromFr := fo
  kdFromOutputs_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.kdFromOutputs_of_B h.1.1.1.1.1
  kuLogged_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.kuLogged_of_B h.1.1.1.1.2
  kuConcluded_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.kuConcluded_of_B h.1.1.1.2
  inOnlyFromSend_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.inOnlyFromSend_of_B h.1.1.2
  frFromFresh_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.frFromFresh_of_B h.1.2
  frOnlyFromFr_sound hk := by
    subst hk
    simp only [checksHold, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact GRuleRegistry.frOnlyFromFr_of_B h.2

end Tamalean.Core
