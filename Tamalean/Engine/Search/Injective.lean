module

public import Tamalean.Engine.Proof.Checker.RefutationChecker

/-!
# The contradiction to injective fact instances, as the search proposes it

Tamarin closes a constraint system with an edge from `#i` to `#k` that carries an injective fact
`f(t, …)` and a node `#j` with `#i < #j < #k` that has an `f(t, …)` among its premises or
conclusions (`nonInjectiveFactInstances`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:185-210`), asked at each step's start
with its other contradictions.  The search proposes the same: for each edge of the context whose
fact is `f(u, …)`, each node at another slot with an `f(u, …)` that the context's order puts
strictly between the edge's ends, and `f` in Tamarin's set of injective facts
(`injectiveFactSyms`), the reduction `injectiveEdge` with each of its cases closed, which the
order then refutes.  Untrusted: the closing test keeps a plan only where the checker accepts it.
Tamarin's set comes first (a pass over the rules): on a model without an injective fact
(WireGuard) nothing else is read.  Then one fact with one first argument, then the order.

Tamarin also closes the system where `#k` is the last position and `#j` is after `#i` alone
(`isLast se k`, `Contradictions.hs:208`).  The search proposes the reduction there too: the edge's
premise end of the class of a last slot, and the node after the edge's start.  Its cases
`#j < #i` and `#j = #i` are then cycles and `#k < #j` puts a step after the last one
(`lastClash`); `#j = #k` is closed only where the checker drops it (`injectiveEndApartB`), and
elsewhere the plan is not kept.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The classes after `a` in the order `less` (pairs of classes): breadth first, each round the
successors of the last round's new classes, at most `fuel` rounds. -/
def orderReach (less : List (Nat × Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | fuel + 1, frontier, seen =>
      let step := (frontier.flatMap fun a =>
        less.filterMap fun (x, b) => if x == a && !seen.contains b then some b else none).eraseDups
      if step.isEmpty then seen else orderReach less fuel step (seen ++ step)

/-- **The steps of the contradiction to injective fact instances** at `ctx`: for each edge
`s,k → t,l` of the context carrying `f(u, …)`, and each node at a slot `j` with a premise or a
conclusion `f(u, …)` that the context orders strictly between `s` and `t` (its orderings and its
edges, between the classes of its slot equations: Tamarin's `i < j < k`), or after `s` where `t`
is of the class of a last slot (Tamarin's `i < j` with `k` last), with `f` one of Tamarin's
injective facts, the reduction `injectiveEdge s k t l j`.  The closing test makes it a plan that
closes each case the checker leaves (`closingSuffix`). -/
def injectiveEdges (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : List (Reduction Sig) :=
  let edges := ctx.filterMap fun c => match c with
    | .edge s k t l => some (s, k, t, l)
    | _ => none
  if edges.isEmpty then [] else
  let inj := injectiveFactSyms registry
  if inj.isEmpty then [] else
  let nodeFacts := ctx.flatMap fun c => match c with
    | .node j n => (n.premises ++ n.conclusions).filterMap fun F => match F with
        | .ProtoFact f (u :: _) => if inj.contains f then some (j, f, u) else none
        | _ => none
    | _ => []
  if nodeFacts.isEmpty then [] else
  let cands := edges.flatMap fun (s, k, t, l) =>
    match (edgeFacts ctx s k t l).head? with
    | some (.ProtoFact f (u :: _)) =>
        (nodeFacts.filter fun (j, g, v) => g == f && v == u && j != s && j != t).map
          fun (j, _, _) => (s, k, t, l, j, f)
    | _ => []
  if cands.isEmpty then [] else
  let view := ctx.expand
  let cls := slotClasses view
  let rep := fun (x : TimeMetaId) => classRep cls x.val
  let less := classOrderings view
  let after := fun (a : Nat) => orderReach less (less.length + 1) [a] []
  let lasts := (lastSlots view).map rep
  let between := cands.filter fun (s, _, t, _, j, _) =>
    (after (rep s)).contains (rep j) &&
      (lasts.contains (rep t) || (after (rep j)).contains (rep t))
  between.map fun (s, k, t, l, j, _) => .injectiveEdge s k t l j

end Tamalean.Core.Refutation.Search
