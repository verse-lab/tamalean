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
and `true` is the equation's right-hand side.  A proof searches the model with the equation, whose
carrier records a table of two variants for `verify` (`GroundRules.ruleVariants`): the
application reduces to `true`, or it is irreducible.  The search splits equations on it, and
nothing else (`SymbolVariants.equationsOnly`).  What is checked here:

* **an accepted message whose check is `true`**: `Accepted(m, true())` unifies with the action
  `Accepted(m, verify(s, m, pk(k)))` of `Accept`, and leaves the equation
  `verify(?4, ?0, pk(~?2)) = true()`, where the search used to be stuck.  Its split goes on to a
  key that is a `verify` application sorted fresh, where the search has no move;
* **a `KU` of a signature**: the case of `KU(sign('m', 'k'))` where `ku_verify` concludes it leaves
  `verify(?1, ?2, ?3) = sign($m, $k)`, where the search used to be stuck.  Both variants clash
  with `sign`.  Proved, as Tamarin proves it;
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
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (equations and sorts: verify(?7, ?8, ?9) is no fresh name, and the leaf sorts it fresh)
  outside the scope the solved check is designed for: the model has an equational builtin
attack extraction: the trace built from this leaf is no attack: step 12 (fr) cannot fire: its parameter verify(~7, ~8, ~9) is not a fresh name
path from the goal (9 steps):
  1. `origin Accepted` — the step that emitted Accepted(?0, true()) → Accept at #0
  2. split KU(pair(?0, sign(?0, verify(?7, ?8, ?9)))) at #5 into its components' KU, earlier
  3. `chase Ltk` — case-split the sources of Ltk(verify(?7, ?8, ?9)) → Key at #8
  4. split verify(sign(?0, verify(?7, ?8, ?9)), ?0, pk(verify(?7, ?8, ?9))) = true() on the variants of verify(sign(?0, verify(?7, ?8, ?9)), ?0, pk(verify(?7, ?8, ?9))) → case 1 of 2
  5. substitute verify(?7, ?8, ?9) for ?6, which the context defines so → verify(?7, ?8, ?9) = verify(?7, ?8, ?9)
  6. substitute sign(?0, verify(?7, ?8, ?9)) for ?4, which the context defines so
  7. `origin KU 2` — the step that emitted KU(sign(?0, verify(?7, ?8, ?9))) → case 4 of 5: ku_sign at #7
  8. KU(?0) logged at #6 and #10: one step, #6 = #10 → #6 = #10
  9. `origin KU 3` — the step that emitted KU(verify(?7, ?8, ?9)) → case 5 of 8: ku_verify at #12
leaf (~?n is fresh, $?n public; definitions substituted):
── constraint graph (happens-before order) ──
■ #6 = #10  KU(?0)
    ⤷ before #7  [KU(?0) ?, KU(verify(?7, ?8, ?9)) ?]
    ⤷ before #5
■ #9  fr
    actions:  FreshBuiltin(verify(?7, ?8, ?9))
    ⤷ before #8  [Fr(verify(?7, ?8, ?9))]
■ #13  KU(?7)
    ⤷ before #12  [KU(?7) ?, KU(?8) ?, KU(?9) ?]
■ #15  KU(?8)
    ⤷ before #12  [KU(?7) ?, KU(?8) ?, KU(?9) ?]
■ #17  KU(?9)
    ⤷ before #12  [KU(?7) ?, KU(?8) ?, KU(?9) ?]
■ #8  Key
    consumes: Fr(verify(?7, ?8, ?9))
    actions:  Key(verify(?7, ?8, ?9))
    ⤷ before #0  [Ltk(verify(?7, ?8, ?9))]
■ #12  ku_verify
    consumes: KU(?7), KU(?8), KU(?9)
    actions:  KU(verify(?7, ?8, ?9))
    ⤷ before #7  [KU(?0) ?, KU(verify(?7, ?8, ?9)) ?]
■ #7  ku_sign
    consumes: KU(?0), KU(verify(?7, ?8, ?9))
    actions:  KU(sign(?0, verify(?7, ?8, ?9)))
    ⤷ before #5
■ #5  KU(pair(?0, sign(?0, verify(?7, ?8, ?9))))
    ⤷ before #4  [KU(pair(?0, sign(?0, verify(?7, ?8, ?9))))]
■ #4  isend
    consumes: KU(pair(?0, sign(?0, verify(?7, ?8, ?9))))
    actions:  K(pair(?0, sign(?0, verify(?7, ?8, ?9))))
    ⤷ before #0  [In(pair(?0, sign(?0, verify(?7, ?8, ?9))))]
■ #0  Accept
    consumes: Ltk(verify(?7, ?8, ?9)), In(pair(?0, sign(?0, verify(?7, ?8, ?9))))
    actions:  Accepted(?0, verify(sign(?0, verify(?7, ?8, ?9)), ?0, pk(verify(?7, ?8, ?9)))), Accepted(?0, true())
constraints: isFresh(verify(?7, ?8, ?9)); verify(sign(?0, verify(?7, ?8, ?9)), ?0, pk(verify(?7, ?8, ?9))) = true(); (∀?1. (∀#1. ¬Signed(?0, ?1) @ #1))
other goals of this leaf that are not solved:
  KU(verify(?7, ?8, ?9)) at #7: no source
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
