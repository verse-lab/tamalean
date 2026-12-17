module

public import Tamalean.Engine.Proof.Constraints.SlotClasses
public import Tamalean.Engine.Proof.Constraints.Constraint

/-!
# Two nodes at one time point: `nodeEq`

A step fires one instance of one rule.  So two nodes of a context at one time point have one rule
and equal parameters (`node_unique`, in `NodeSound.lean`): Tamarin unifies the rule instances of
two nodes it identifies (`setNodes` and `solveRuleEqs`, `Theory/Constraint/Solver/Reduction.hs`),
parameter by parameter.

The reduction `nodeEq s t` (`checkNodeEqReduction`) takes the nodes the context records at the
slots `s` and `t`, which must be one slot or two of one class of the context's slot equations,
and compares every node at `s` with every node at `t` (every two nodes at `s`, when `t` is `s`):

* if two of them have different rules, there is no case: the branch is closed;
* otherwise there is one case, which adds, for every pair, the equation of their patterns at each
  parameter where the two differ (`Node.paramEquations`).

It is complete: a node names its parameters, so there is nothing to match; the facts of the two
steps would be one only where the rule has a single pattern either can be an instance of.  It is
sound on every trace (`nodeEq_sound`, in `NodeEqSound.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every unordered pair of a list, once. -/
def unorderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ unorderedPairs xs

/-- What is recorded at two slots, pair by pair: every element of `xs` with every element of
`ys`, or, when the two slots are the same one (`same`, and then `ys` is `xs`), every unordered
pair of `xs`. -/
def instancePairs {α : Type} (same : Bool) (xs ys : List α) : List (α × α) :=
  if same then unorderedPairs xs else xs.flatMap fun x => ys.map fun y => (x, y)

/-- The nodes the context records at `slot`. -/
def nodesAt (ctx : Ctx Sig) (slot : TimeMetaId) : List (Node Sig) :=
  ctx.filterMap fun c => match c with
    | .node s n => if s = slot then some n else none
    | _ => none

/-- **Two slots that are no one time point**: the context records a node at `s` and a node at `t`
of different rules.  A step fires one instance of one rule, so the two slots are different time
points (`nodesApart_sound`).  Tamarin's `nonUnifiableNodes`
(`Theory/Constraint/Solver/Simplify.hs`) tells two nodes apart whose rule instances do not unify,
of which nodes of different rules are the first kind. -/
def nodesApart (ctx : Ctx Sig) (s t : TimeMetaId) : Bool :=
  (nodesAt ctx s).any fun n => (nodesAt ctx t).any fun m => !decide (n.rule = m.rule)

/-- Every node the context records at `s` with every node it records at `t`; every two nodes it
records at `s`, once, when `t` is `s` (`instancePairs`).  The nodes at a slot are `nodes`, by
default a pass over the context; a reader may give them looked up (`LeafView.nodesAt`). -/
def nodePairs (ctx : Ctx Sig) (s t : TimeMetaId)
    (nodes : TimeMetaId → List (Node Sig) := nodesAt ctx) : List (Node Sig × Node Sig) :=
  instancePairs (decide (s = t)) (nodes s) (nodes t)

/-- **The cases of two nodes at one time point**, for the pairs `ps`: none if a pair has two
rules; otherwise one, which adds the equations of their parameters (`Node.paramEquations`), each
once. -/
def nodeEqBranches (T : GTheory Sig) (ps : List (Node Sig × Node Sig)) (next : Supply)
    (ctx : Ctx Sig) :
    List (Supply × Ctx Sig) :=
  if ps.all fun p => decide (p.1.rule = p.2.rule) then
    [next.case T ((ps.flatMap fun p => p.1.paramEquations p.2).eraseDups.map fun e =>
      Constraint.eqTerm e.1 e.2) ctx]
  else []

/-- **The `nodeEq s t` reduction**: `s` and `t` are one slot, or two of one class of the context's
slot equations, and the context records a node at each; its cases are `nodeEqBranches` of every
pair of a node at `s` with a node at `t`. -/
def checkNodeEqReduction (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (s t : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if decide (s = t) ||
      (let cls := slotClasses ctx; classRep cls s.val == classRep cls t.val) then
    match nodePairs ctx s t with
    | [] => none
    | ps => some (nodeEqBranches T ps next ctx)
  else none

end Tamalean.Engine.Refutation.Checker
