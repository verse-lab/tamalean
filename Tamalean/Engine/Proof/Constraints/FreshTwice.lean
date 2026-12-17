module

public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Normalized.RegistryEvidence

/-!
# Closing a branch on a fresh name taken twice

A rule with two `Fr` premises takes two fresh names, `[ Fr(~a), Fr(~b) ]`.  A branch can
identify them, as the attacker's knowledge of an output `~b` does with a secret `~a`, and then
the step consumes one `Fr` fact at two of its premises.  No trace has such a step: `fr` produces
`Fr t` at most once (`produced_Fr_le_one`, from Tamarin's DG4, which trace validity gives), and
each linear premise consumes a copy.  For the same reason two steps that take one fresh name are
one step (`fresh_consumed_unique`), which has one rule: a branch with two steps of different rules
that take one fresh name has no trace either.  Such a branch arises where a source case of a goal
brings in a step that takes a fresh name a step of the branch already takes.  The reduction
`freshUnique` identifies two steps that take one fresh name; the closer takes the two cases with
no trace at once: one step that takes the name twice, and two steps of different rules, which
identified would be one step of two rules (the search would reach that leaf by a substitution,
`freshUnique` and the syntactic closer's rule mismatch).

The closer (`freshTwiceClash`) reads the context's nodes (`Constraint.node`), which say what a
step consumes at each premise of its rule (`Node.freshTaken`), and how often, so the closer is
given the context itself, as a forbidden pattern is.  The terms are compared after
the context's definitions (`ctxDefs`, `resolveN`), which every realization of the context
satisfies.  It needs the registry's evidence that only copies of `fr` conclude `Fr`
(`RegistryEvidence.frFromFresh`), which every registry the frontend builds has.

Tamarin closes such a branch with DG4, which identifies the two instances of its Fresh rule that
supply the two premises, and DG3: the one conclusion `Fr(~x)` then has two outgoing edges.  Its
simplifier drops the case of two steps of different rules this way, without showing it.  The
closer reads the steps alone, which closes the branch also where their premises have no edges.

The proofs about these definitions are in `FreshTwiceSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A step that takes one fresh name at two of its premises**: a node of the context two of
whose `Fr` premises have one term after the context's definitions, on a registry whose evidence
records that only `fr` concludes `Fr`.  The nodes with two `Fr` premises are found first, and the
definitions computed only when there is one. -/
def freshTakenTwiceByStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (ctx : Ctx Sig) : Bool :=
  let taken := ctx.filterMap fun c => match c with
    | .node _ n => if 2 ≤ n.freshTaken.length then some n.freshTaken else none
    | _ => none
  !taken.isEmpty && E.frFromFresh &&
    let defs := ctxDefs registry.theory ctx
    let k := defs.length + 1
    taken.any fun ts => !decide (ts.map (resolveN defs k)).Nodup

/-- **Two steps of different rules that take one fresh name**: two nodes of the context whose
rules differ and whose `Fr` premises have a term in common after the context's definitions, on a
registry whose evidence records that only `fr` concludes `Fr`.  The definitions are computed only
when two nodes take fresh names. -/
def freshTakenByTwoRules (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (ctx : Ctx Sig) : Bool :=
  let taken := ctx.filterMap fun c => match c with
    | .node _ n => if n.freshTaken.isEmpty then none else some n
    | _ => none
  decide (2 ≤ taken.length) && E.frFromFresh &&
    let defs := ctxDefs registry.theory ctx
    let k := defs.length + 1
    let names := taken.map fun n => (n.rule, n.freshTaken.map (resolveN defs k))
    names.any fun p => names.any fun q =>
      p.2.any (q.2.contains ·) && !decide (q.1 = p.1)

/-- **A fresh name taken twice**: by one step at two of its premises (`freshTakenTwiceByStep`),
or by two steps of different rules (`freshTakenByTwoRules`). -/
def freshTwiceClash (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (ctx : Ctx Sig) : Bool :=
  freshTakenTwiceByStep registry ctx || freshTakenByTwoRules registry ctx

end Tamalean.Engine.Refutation.Checker
