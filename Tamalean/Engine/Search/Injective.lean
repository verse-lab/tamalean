module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Proof.Uniqueness.InjectiveMono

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

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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
def injectiveEdges (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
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

/-- **The steps of Tamarin's equations and orderings from monotonic positions** at `ctx`
(`simpInjectiveFactEqMon`, `Simplify.hs:539-628`): for two premises `f(u, …)` of nodes at two slots
(or two positions), of one of Tamarin's injective facts `f` and one first-argument pattern `u`, and
a further position `p`: `injectiveMono` where `p` is constant and the two arguments differ, where it
strictly increases and they are one pattern at two slots, or where it increases and the first occurs
inside the second through argument-wise symbols.  The kinds of each position are read once per fact
(`injectiveMonotoneB`).  The closing test makes each a plan that closes its case where the checker
keeps it. -/
def injectiveMonos (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : List (Reduction Sig) :=
  let inj := injectiveFactSyms registry
  if inj.isEmpty then [] else
  let prems := ctx.flatMap fun c => match c with
    | .node i n => (List.range n.rule.rule.premises.length).filterMap fun l =>
        match n.premise? l with
        | some (.ProtoFact f (u :: as)) => if inj.contains f then some (i, l, f, u :: as) else none
        | _ => none
    | _ => []
  if prems.length < 2 then [] else
  let T := registry.theory
  -- the kinds of each position of each fact, read once
  let kinds := (prems.map fun (_, _, f, args) => (f, args.length)).eraseDups.flatMap fun (f, n) =>
    (List.range n).filterMap fun p =>
      if p = 0 then none else
      let c := injectiveMonotoneB registry f p .constant
      let st := injectiveMonotoneB registry f p .strict
      let inc := injectiveMonotoneB registry f p .increasing
      if c || st || inc then some (f, p, c, st, inc) else none
  if kinds.isEmpty then [] else
  prems.flatMap fun (i, l, f, as) => prems.flatMap fun (j, l', g, bs) =>
    if g != f || as.head? != bs.head? || (i == j && l == l') then [] else
    (kinds.filter (·.1 == f)).filterMap fun (_, p, c, st, inc) =>
      match as[p]?, bs[p]? with
      | some s, some t =>
          if (c && s != t) || (!c && st && s == t && i != j) ||
              (!c && (inc || st) && GTermPattern.argwiseSub T s t) then
            some (.injectiveMono i l j l' p)
          else none
      | _, _ => none

end Tamalean.Engine.Refutation.Search
