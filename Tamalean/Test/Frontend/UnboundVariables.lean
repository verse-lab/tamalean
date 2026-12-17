module

public import Tamalean.Metatheory
meta import Tamalean.Metatheory

/-!
# Unbound variables of a rule get a warning

Tamarin's wellformedness check reports the variables of a rule's actions and conclusions that no
premise binds, public ones excepted (`unboundCheck`,
`lib/theory/src/Theory/Tools/Wellformedness.hs:569–596`), and accepts the rule:
`tamarin-prover` 1.12.0 on `unbound_rule.spthy` prints

```
Unbound variables
=================
  rule `Leak' has unbound variables:
    ~x
```

and verifies the lemma `l`.  Both front ends now log a warning with the same content; a public
variable (`$y` in `LeakPub`) gets none, as in Tamarin.  The rule means the same in both: the
variable takes any value of its sort.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.UnboundVariables

open Tamalean.Metatheory Tamalean.Engine

/--
warning: tamarin_theory: rule `Leak` has unbound variables: ~x (Tamarin's wellformedness check reports them: they occur in an action or a conclusion of the rule, and in none of its premises)
-/
#guard_msgs in
tamarin_theory UnboundEmbedded
builtins: hashing
rule Leak: [ ] --[ L(~x) ]-> [ Out(~x) ]
rule LeakPub: [ ] --[ LP($y) ]-> [ Out($y) ]
end

/-- The rule is read as before: its variable is fresh, and bound by no premise. -/
example : UnboundEmbedded.LeakRule =
    { name := "Leak", params := [⟨0⟩], premises := []
      actions := [.ProtoAction .L [.metaVar ⟨0⟩]]
      conclusions := [.Out (.metaVar ⟨0⟩)]
      sideConditions := [.isFresh (.metaVar ⟨0⟩)] } := rfl

/--
warning: ../Spthy/spthy/unbound_rule.spthy:3:6: tamarin_theory: rule `Leak` has unbound variables: ~x (Tamarin's wellformedness check reports them: they occur in an action or a conclusion of the rule, and in none of its premises)
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/unbound_rule.spthy"

end Tamalean.Test.Frontend.UnboundVariables
