module

import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Proof.Matching.CertCheck
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Engine.Proof.Sources.ConsumeBridge
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# The context guard of an honest fresh name

Tamarin states the source of a fresh name over a *fresh-sorted* query, `!KU(~t)`.  We have no
sorts, so the fresh-sortedness comes from the constraint context: `honestFreshSlot?` looks for a
slot that consumes `Fr t` under a rule the context records as *not* `gen_fresh`.  A freshness
resource is consumed once (`fresh_consumed_unique`), so if the context pins its consumption to an
honest rule, `gen_fresh` cannot have consumed it too, and the attacker cannot have generated `t`
himself.  The guard of a source table's entry for a fresh name (`honestFreshGuard`) and the
exposure source's cases (`Exposure.graphCases`) read it.

The proofs about these definitions are in `AtomicSourcesSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.AtomicSources

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The context guard -/

/-- Is this the attacker's own freshness generator?  Compared by rule **name**, which is sound
in the direction used below: different names imply different rules. -/
def isGenFreshRule (R : GLawfulProtocolRule Sig) : Bool :=
  decide (R.rule.name = (AttackerRules.genFresh Sig).rule.name)

/-- A context slot whose node consumes `Fr t` (`Node.freshTaken`) where the context has a node
whose rule is not `gen_fresh`.  This is the framework's stand-in for Tamarin's `~`-sorted query
variable. -/
def honestFreshSlot? (t : Sig.GTermPattern) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.flatMap fun c => match c with
    | .node slot m => m.freshTaken.filterMap fun t' =>
        if t' = t && ctx.any (fun c' => match c' with
            | .node slot' n => decide (slot' = slot) && !isGenFreshRule n.rule
            | _ => false) then
          some slot
        else none
    | _ => []).head?

end Tamalean.Engine.AtomicSources
