module

public import Tamalean.Spec.Syntax.Rule

/-!
# The attacker's variables and the rule that draws fresh names

The variables `?0` and `?1` of the attacker's rules (`AttackerRules.x`, `AttackerRules.y`) and the
rule that draws a fresh name (`AttackerRules.fr`), which the textbook attacker's rules use.  Moved
from `Engine/Syntax/Attacker.lean`, which keeps the split attacker's rules.
-/

@[expose] public section

namespace Tamalean.Core

namespace AttackerRules

variable (Sig : GProtocolSignature)

/-- The single shared parameter `?0` of the one-variable attacker rules. -/
abbrev x_id : TermMetaId := ⟨0⟩
abbrev x {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar x_id

/-- The second parameter `?1`, of the attacker rules with two variables. -/
abbrev y_id : TermMetaId := ⟨1⟩
abbrev y {Sig : GProtocolSignature} : Sig.GTermPattern := .metaVar y_id

/-- `[] --[Fresh(~x)]-> [Fr(~x)]` — freshness generation.  The `isFresh` side condition is
the sort of Tamarin's `~x`.

**A deliberate difference from Tamarin** (`LIMITATIONS.md`, §3.1).  Tamarin's Fresh rule logs
no action: `mkFreshRuleAC` in `lib/theory/src/Theory/Constraint/Solver/Reduction.hs` builds
its instances as `Rule (ProtoInfo (ProtoRuleACInstInfo FreshRule [] [])) [] [freshFact m] []
[m]`, with no premises, the one conclusion `Fr(m)` and no action.  This rule logs the built-in
action `Fresh(~x)` (`GAction.Fresh`), because refinement proofs, which relate an
implementation's observable traces to the model, need the generation of a name on the trace.
The built-in action is its own constructor, never a protocol action: a model's own `Fresh`
(such as `minimal.spthy`'s, logged by `I_1_send`) is a `ProtoAction`, the property DSL and
the `.spthy` reader read `Fresh(…)` as that protocol action, and the built-in has no surface
spelling there.  No protocol rule can log it (`GProtocolRule.actionsProtocolOnly`).

The difference is safe.  Every step keeps its position and only this rule's label, empty in
Tamarin, gains an action, so every formula that does not mention the built-in action has the
truth value it has in Tamarin.  A formula that mentions it says when a name was
generated, which no action of Tamarin's traces records.  That time is not canonical, since a step with no premises can be
scheduled anywhere before its consumer; only "generated no later than consumed" is robust.

That a name is generated at most once is not part of the rule.  It is trace validity,
`GDetailedTrace.FreshUnique`, stated on this label: two steps logging the same `Fresh(t)` are
one step.  Tamarin states it on rule instances instead — constraint rule DG4
(`enforceNodeUniqueness` in `lib/theory/src/Theory/Constraint/Solver/Simplify.hs`) merges any
two Fresh-rule nodes with the same instance — and the two readings coincide on every registry
that passes `GRuleRegistry.frFromFreshB` (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`),
since there only this rule concludes `Fr` (Tamarin's well-formedness check 3) and only this
rule logs `Fresh`. -/
def fr {Kn : Knowledge} : GLawfulProtocolRule Sig Kn where
  rule :=
    { name := "fr"
      params := [x_id]
      premises := []
      actions := [.Fresh x]
      conclusions := [.Fr x]
      sideConditions := [.isFresh x] }
  role := .attacker

end AttackerRules

end Tamalean.Core
