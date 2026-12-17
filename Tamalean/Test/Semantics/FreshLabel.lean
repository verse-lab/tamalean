module

public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.Minimal.ExampleTraces
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Examples.Minimal.ExampleTraces
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# MinimalPSK: the built-in `Fresh` label of the `fr` rule

The attacker's `fr` rule is `[] --[Fresh(~x)]-> [Fr(~x)]`: it logs the built-in action
`GAction.Fresh`, where Tamarin's Fresh rule logs none, and trace validity (`GDetailedTrace.FreshUnique`) is
stated on that label.  Both are deliberate differences from Tamarin (`LIMITATIONS.md`, §3.1).
This file pins them down on MinimalPSK:

* the shape of `fr`;
* the registry check `frFromFreshB`, by `decide` and from the way the registry is built, and
  with it the equivalence of the label reading of freshness and Tamarin's DG4 on MinimalPSK's
  traces;
* that the check rejects an attacker rule other than `fr` logging the built-in `Fresh`, and a
  silent Fresh rule of Tamarin's shape;
* statements about the built-in action: a name is generated at most once, and it is generated
  before the protocol consumes it (by `certify`);
* `minimal.spthy`'s own `Fresh(~n)`, logged by `I_1_send`, is a protocol action, which the
  property DSL still means by `Fresh(…)` and which trace validity does not count.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.FreshLabel

open Tamalean.Metatheory Tamalean.Engine Tamalean.Examples.Minimal.MinimalPSK

/-! ## The rule -/

/-- `fr` is `[] --[Fresh(~x)]-> [Fr(~x)]`: no premises, the built-in action, the one conclusion,
and the side condition that `x` is a fresh name. -/
example : (TextbookAttacker.fr protocolSig).rule =
    { name := "fr"
      params := [⟨0⟩]
      premises := []
      actions := [GActionPattern.Fresh (.metaVar ⟨0⟩)]
      conclusions := [GFactPattern.Fr (.metaVar ⟨0⟩)]
      sideConditions := [GTermCondition.isFresh (.metaVar ⟨0⟩)] } := rfl

/-- It is an attacker rule, and valid as one. -/
example : (TextbookAttacker.fr protocolSig).role = .attacker := rfl
example : (TextbookAttacker.fr protocolSig).rule.valid .attacker = true := by decide

/-- A protocol rule may not log the built-in action. -/
example : ({ i1SendRule with actions := [.Fresh (.metaVar ⟨4⟩)] } :
    GProtocolRule protocolSig).actionsProtocolOnly = false := rfl

/-- The built-in action prints as `FreshBuiltin`, since `Fresh(…)` is a protocol action's
spelling. -/
example : (GAction.Fresh (.fresh 3) : GAction protocolSig).toString = "FreshBuiltin(~3)" := by
  decide

/-! ## The two readings of freshness coincide on MinimalPSK -/

/-- MinimalPSK passes the registry check: only `fr` concludes `Fr` or logs the built-in
`Fresh`. -/
theorem frFromFresh : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)

/-- It passes because it is built the standard way: the default attacker rules, then the
model's rules, all of protocol role. -/
example : registry.frFromFresh := GRuleRegistry.frFromFresh_of_default rfl (by decide)

/-- On MinimalPSK's traces, trace validity (two steps logging the same built-in `Fresh t` are
one step) is Tamarin's DG4 (two steps concluding the same `Fr t` are one step). -/
theorem freshUnique_iff_freshInstanceUnique {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) : dt.FreshUnique ↔ dt.FreshInstanceUnique :=
  registry.freshUnique_iff_freshInstanceUnique frFromFresh htr

/-! ## The check is not vacuous on attacker rules

Attacker-role rules skip the protocol-only checks, so a hand-built one can log the built-in
`Fresh` or conclude `Fr` in a shape other than `fr`'s.  Its registry fails `frFromFreshB`, and
the equivalence above says nothing about it. -/

/-- An attacker rule other than `fr` that logs the built-in `Fresh`: `[KU x] --[Fresh(x)]->
[Out x]`. -/
def leakRule : GLawfulProtocolRule protocolSig where
  rule := { name := "leak", params := [⟨0⟩], premises := [.KU (.metaVar ⟨0⟩)],
            actions := [.Fresh (.metaVar ⟨0⟩)], conclusions := [.Out (.metaVar ⟨0⟩)] }
  role := .attacker
  valid := by decide

example : @GRuleRegistry.frFromFreshB _ _ ({ rules := registry.rules ++ [leakRule] } :
    GRuleRegistry protocolSig) ⟨registry.theory⟩ = false := by decide

/-- A silent Fresh rule of Tamarin's shape, `[] --[]-> [Fr(~x)]`, which concludes `Fr` without
logging the built-in `Fresh`. -/
def silentFr : GLawfulProtocolRule protocolSig where
  rule := { name := "fr_silent", params := [⟨0⟩], premises := [], actions := [],
            conclusions := [.Fr (.metaVar ⟨0⟩)], sideConditions := [.isFresh (.metaVar ⟨0⟩)] }
  role := .attacker
  valid := by decide

example : @GRuleRegistry.frFromFreshB _ _ ({ rules := registry.rules ++ [silentFr] } :
    GRuleRegistry protocolSig) ⟨registry.theory⟩ = false := by decide

/-! ## Statements about the built-in action -/

/-- Each fresh name is generated at most once: two steps logging the built-in `Fresh n` are the
same step.  On the label this is trace validity itself. -/
theorem generated_at_most_once :
    registry.forallTraces fun dt => ∀ (n : Term) (i j : Nat),
      registry.actionAtIdx dt (GAction.Fresh n) i →
        registry.actionAtIdx dt (GAction.Fresh n) j → i = j := by
  intro dt _ hfu n i j hi hj
  rw [GRuleRegistry.actionAtIdx, registry.theory.normAction_eq] at hi hj
  exact hfu _ i j hi hj

/-- … and so is each `Fr` fact, which is Tamarin's DG4, here a consequence of the label. -/
theorem generated_by_one_step :
    registry.forallTraces fun dt => ∀ (n : Term) (i j : Nat),
      (∃ hi : i < dt.length, GFact.Fr n ∈ dt[i].conclusion) →
        (∃ hj : j < dt.length, GFact.Fr n ∈ dt[j].conclusion) → i = j :=
  fun _ htr hfu => (freshUnique_iff_freshInstanceUnique htr).mp hfu

/--
warning: certify: the lemma `generation_precedes_use` is outside the completeness statements, which say that `certify` ends with a proof, an attack, or out of fuel:
- the universal `∀ #1. ¬FreshBuiltin(?0) @ #1 ∨ #1 ≮ #0` of the lemma's negation is guarded by the built-in `Fresh`: the trace built from a solved leaf starts with `fr` steps, which log that action at steps the leaf does not show.
So `certify` may end without a verdict on it.  Any verdict it gives is still checked by the kernel.
-/
#guard_msgs (warning) in
/-- **Generation precedes use**, by `certify`: the name of the protocol's `Fresh(n)` action
(logged by `I_1_send`, which consumes `Fr(n)`) was generated strictly earlier, by an `fr` step
logging the built-in `Fresh(n)`.  In the DSL's notation, with `FreshBuiltin` for the built-in:
`All n #i. Fresh(n) @ #i ==> Ex #j. FreshBuiltin(n) @ #j & #j < #i`.  This ordering, against the
step that consumes the name, is the robust kind of statement about when a name is generated
(`LIMITATIONS.md`, §3.1). -/
theorem generation_precedes_use :
    ModuloTheory.Holds registry
      (.allM VarSort.msg ⟨0⟩ (.allT ⟨0⟩ (.imp
        (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩)
        (.exT ⟨1⟩ (.and (.action (.Fresh (.metaVar ⟨0⟩)) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩)))))) := by
  certify

/-! ## `minimal.spthy`'s own `Fresh` is a protocol action -/

/-- In the property DSL, `Fresh(…)` is MinimalPSK's own action, not the built-in. -/
example : (tamarinFormula All n #i. Fresh(n) @ #i ==> Fresh(n) @ #i : TraceFormula protocolSig) =
    .allM VarSort.msg ⟨0⟩ (.allT ⟨0⟩ (.imp
      (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩)
      (.action (.ProtoAction .Fresh [.metaVar ⟨0⟩]) ⟨0⟩))) := rfl

/-- The two actions are different, and the protocol's is a well-formed `ProtoAction`. -/
example : (GAction.ProtoAction .Fresh [.fresh 3] : GAction protocolSig) ≠ GAction.Fresh (.fresh 3) :=
  by decide
example : (GAction.ProtoAction .Fresh [.fresh 3] : GAction protocolSig).wellFormed = true := rfl

open Tamalean.Examples.Minimal.ExampleTraces.HappyPath in
/-- On the happy path both occur: `fr` logs the built-in `Fresh ~3` at step 6, and `i1Send`
logs the protocol's `Fresh ~3` at step 7. -/
example : happyPath.actionAtIdx (GAction.Fresh (.fresh 3)) 6 ∧
    happyPath.actionAtIdx (GAction.ProtoAction .Fresh [.fresh 3]) 7 :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

open Tamalean.Examples.Minimal.ExampleTraces.HappyPath in
/-- Trace validity counts only the built-in action: the fresh names the happy path generates
are those of its four `fr` steps, and the protocol's `Fresh ~3` at step 7 is not among them. -/
example : happyPath.freshOccurrences =
    [(.fresh 0, 0), (.fresh 1, 2), (.fresh 2, 4), (.fresh 3, 6)] := by
  decide

end Tamalean.Test.Semantics.FreshLabel
