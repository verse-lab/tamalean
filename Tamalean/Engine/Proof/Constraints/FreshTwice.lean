import Tamalean.Engine.Proof.Constraints.OpenEquality
import Tamalean.Engine.Normalized.RegistryEvidence

/-!
# Closing a branch on a step that takes one fresh name twice

A rule with two `Fr` premises takes two fresh names, `[ Fr(~a), Fr(~b) ]`.  A branch can
identify them, as the attacker's knowledge of an output `~b` does with a secret `~a`, and then
the step consumes one `Fr` fact at two of its premises.  No trace has such a step: `fr` produces
`Fr t` at most once (`produced_Fr_le_one`, from Tamarin's DG4, which trace validity gives), and
each linear premise consumes a copy.  The reduction `freshUnique` identifies two steps that
consume one fresh name; this closer is the case of one step.

The closer (`freshTwiceClash`) reads the context's nodes (`Constraint.node`), which say what a
step consumes at each premise of its rule.  A node's loose record (`Node.record`) has a
`frPremise` for each premise, and those say that the step consumes the fact, not how often, so
the closer is given the context itself, as a forbidden pattern is.  The terms are compared after
the context's definitions (`ctxDefs`, `resolveN`), which every realization of the context
satisfies.  It needs the registry's evidence that only copies of `fr` conclude `Fr`
(`RegistryEvidence.frFromFresh`), which every registry the frontend builds has.

Tamarin closes such a branch with DG4, which identifies the two instances of its Fresh rule that
supply the two premises, and DG3: the one conclusion `Fr(~x)` then has two outgoing edges.  The
closer reads the step alone, which closes the branch also where its premises have no edges.

The proofs about these definitions are in `FreshTwiceSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The fresh names a node takes: the term of each `Fr` premise of its rule, under the node's
instance, in the rule's order. -/
def Node.freshTaken (n : Node Sig) : List Sig.GTermPattern :=
  n.rule.rule.premises.filterMap fun F => match F with
    | .Fr t => some (t.subst n.σ)
    | _ => none

/-- **A step that takes one fresh name at two of its premises**: a node of the context two of
whose `Fr` premises have one term after the context's definitions, on a registry whose evidence
records that only `fr` concludes `Fr`.  The nodes with two `Fr` premises are found first, and the
definitions computed only when there is one. -/
def freshTwiceClash (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (ctx : Ctx Sig) : Bool :=
  let taken := ctx.filterMap fun c => match c with
    | .node _ n => if 2 ≤ n.freshTaken.length then some n.freshTaken else none
    | _ => none
  !taken.isEmpty && E.frFromFresh &&
    let defs := ctxDefs registry.theory ctx
    let k := defs.length + 1
    taken.any fun ts => !decide (ts.map (resolveN defs k)).Nodup

end Tamalean.Core.Refutation.Checker
