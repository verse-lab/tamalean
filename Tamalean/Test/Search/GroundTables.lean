module

import Tamalean.Core
import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The search at the heads of ground equations

A model with `builtins: signing` normalizes with the ground equation
`verify(sign(m, k), m, pk(k)) = true` over its destructor equations (`RTheory.withGround`).
`verify` is a constructor of the attacker, which the carrier does not normalize argument-wise,
and `true` is the equation's right-hand side.  A proof searches the model with the equation.
What is checked here:

* **an accepted message whose check is `true`**: `Accepted(m, true())` unifies with the action
  `Accepted(m, verify(s, m, pk(k)))` of `Accept`, and leaves the equation
  `verify(?4, ?0, pk(~?2)) = true()`;
* **a `KU` of a signature**: the case of `KU(sign('m', 'k'))` where `ku_verify` concludes it leaves
  `verify(?1, ?2, ?3) = sign($m, $k)`;
* **an attack with a junk signature**, which the search for an attack finds over the model
  without its ground equation (`GroundBase`), and the kernel checks over the model with it;
* **an attack the route through the model without the equation loses**: there the first trace
  the search finds checks an honest signature, which the model with the equation accepts as
  `true`.  An attack exists all the same (the attacker injects a junk signature), and `certify`
  says that the trace it found is none.
-/

open Tamalean.Core Tamalean.Core.Refutation

namespace Tamalean.Test.Search.GroundTables

/-! ## An accepted message whose check is `true` -/

tamarin_theory SigAccept
builtins: signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --[ Signed(~m, k) ]-> [ Out(<~m, sign(~m, k)>) ]
rule Accept: [ !Ltk(k), In(<m, s>) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation verify(?4, ?0, pk(~?2)) = true() does not hold once the leaf's definitions are substituted: verify(?4, ?0, pk(~?2)) ≠ true())
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. (Accepted(?0, true()) @ #0 ∧ (∀?1. (∀#1. ¬Signed(?0, ?1) @ #1))))) (its candidates: [~0])
path from the goal (3 steps):
  1. `origin Accepted` — the step that emitted Accepted(?0, true()) → Accept at #0
  2. split KU(pair(?0, ?4)) at #5 into its components' KU, earlier
  3. `chase Ltk` — case-split the sources of Ltk(~?2) → Key at #8
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6  KU(?0)
    ⤷ before #5
■ #7  KU(?4)
    ⤷ before #5
■ #9  fr
    actions:  FreshBuiltin(~?2)
    ⤷ before #8  [Fr(~?2)]
■ #5  KU(pair(?0, ?4))
    ⤷ before #4  [KU(pair(?0, ?4))]
■ #8  Key
    consumes: Fr(~?2)
    actions:  Key(~?2)
    ⤷ before #0  [Ltk(~?2)]
■ #4  isend
    consumes: KU(pair(?0, ?4))
    actions:  K(pair(?0, ?4))
    ⤷ before #0  [In(pair(?0, ?4))]
■ #0  Accept
    consumes: Ltk(~?2), In(pair(?0, ?4))
    actions:  Accepted(?0, verify(?4, ?0, pk(~?2))), Accepted(?0, true())
constraints: verify(?4, ?0, pk(~?2)) = true(); (∀?1. (∀#1. ¬Signed(?0, ?1) @ #1))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
open SigAccept in
example : ModuloTheory.Holds registry
    (tamarinFormula All m #i. Accepted(m, true()) @ #i ==> Ex k #j. Signed(m, k) @ #j) := by
  certify

/-! ## A `KU` of a signature -/

tamarin_theory SendSig
builtins: signing
rule Publish: [ ] --> [ Out(verify(sign('m', 'k'), 'm', pk('k'))), Out(sign('m', 'k')) ]
end

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: the equation verify(?1, ?2, ?3) = sign($m, $k) does not hold once the leaf's definitions are substituted: verify(?1, ?2, ?3) ≠ sign($m, $k))
  outside the scope the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`), or without a guard; the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃#0. ((KU(?0) @ #0 ∧ ?0 = sign($m, $k)) ∧ (∀#1. (¬KU($m) @ #1 ∨ #1 ≮ #0))))) (its candidates: [sign($m, $k)])
path from the goal (2 steps):
  1. substitute sign($m, $k) for ?0, which the context defines so
  2. `origin KU` — the step that emitted KU(sign($m, $k)) → case 5 of 5: ku_verify at #0
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #2  KU(?1)
    ⤷ before #0  [KU(?1) ?, KU(?2) ?, KU(?3) ?]
■ #4  KU(?2)
    ⤷ before #0  [KU(?1) ?, KU(?2) ?, KU(?3) ?]
■ #6  KU(?3)
    ⤷ before #0  [KU(?1) ?, KU(?2) ?, KU(?3) ?]
■ #0  ku_verify
    consumes: KU(?1), KU(?2), KU(?3)
    actions:  KU(verify(?1, ?2, ?3)), KU(sign($m, $k))
constraints: verify(?1, ?2, ?3) = sign($m, $k); (∀#1. (¬KU($m) @ #1 ∨ #1 ≮ #0))
(continue by hand from `refute_enter` with `steps?`, then `chase <fact>`/`origin <action>`/`collide <n>`/`close_suffix`, or `refute`.)
-/
#guard_msgs in
open SendSig in
example : ModuloTheory.HoldsNonRedundant registry
    (tamarinFormula All x #i. KU(x) @ #i & x = sign("m", "k") ==> Ex #j. KU("m") @ #j & #j < #i) := by
  certify

/-! ## An attack with a junk signature -/

open SigAccept in
example : ¬ ModuloTheory.Holds registry
    (tamarinFormula All m x #i. Accepted(m, x) @ #i ==> x = true()) := by
  certify

/-! ## An attack the route through the model without the equation loses -/

tamarin_theory SigInject
builtins: signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --[ Signed(~m, k) ]-> [ !Sig(~m, sign(~m, k), k) ]
rule Inject: [ !Ltk(k), In(<m, s>) ] --> [ !Sig(m, s, k) ]
rule Accept: [ !Sig(m, s, k) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

/--
error: certify: the trace the search found over `baseRegistry`, the model without its ground equations, is no attack over the goal's registry: the trace does not satisfy the formula: no value of ?0 satisfies (∃?0. (∃?1. (∃#0. (Accepted(?0, ?1) @ #0 ∧ ?1 ≠ true())))) (its candidates: [~0])
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. Key: [Fr(~4)] --[Key(~4)]-> [Ltk(~4), Out(pk(~4))]
  3. Sign: [Ltk(~4), Fr(~0)] --[Signed(~0, ~4)]-> [Sig(~0, sign(~0, ~4), ~4)]
  4. Accept: [Sig(~0, sign(~0, ~4), ~4)] --[Accepted(~0, verify(sign(~0, ~4), ~0, pk(~4)))]-> []
-/
#guard_msgs in
open SigInject in
example : ¬ ModuloTheory.Holds registry
    (tamarinFormula All m x #i. Accepted(m, x) @ #i ==> x = true()) := by
  certify

end Tamalean.Test.Search.GroundTables
