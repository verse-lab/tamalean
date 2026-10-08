import Tamalean.Test.Search.LeafMoves
import Tamalean.Engine.Search.SearchGoals

/-!
# The untrusted readers read a node through the context's expansion

A context may record a step as a node (`Constraint.node`: a rule and an instance of it).  The
search, its judgments, the solved check, the trace's construction and the graph read a context
through its expansion (`Search.readCtx`, `Ctx.expand`), in which a node is its loose record
(`Node.record`).  On `Twice` (`Tamalean/Test/Search/LeafMoves.lean`: `Start` takes `Fr(~n)` and
concludes `St($A)`, `Use` consumes `St(x)` and logs `Used(x)`):

* the expansion: a context without a node is read as it is;
* the move generators read a node's premise as an open premise to chase, and its action as the
  action of a known step;
* the leaf closer and the pruning see two nodes of two rules at one slot;
* the solved check reads the premise of a lone `Use` node as a fact no step supplies, and a leaf
  of a `Start` node and a `Use` node it feeds as solved, the instances being the nodes' own
  (`Certificate.withNodes`): the same leaf with the nodes' loose records lacks an instance;
* the construction builds the trace of that leaf, which replays and realizes the leaf, its
  nodes decided as nodes (`Witness.realizesB`);
* the graph draws the nodes from their records.

What the checker accepts on such a context is not tested here: its reductions read the context
as it is.
-/

namespace Tamalean.Test.Search.NodeReaders

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness Tamalean.Core.Refutation.Graph
open Tamalean.Test.Search.LeafMoves.Twice

private abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def st (n : Nat) : GFactPattern S := .ProtoFact .St [mv n]

/-- `Use` consuming `St(?0)`. -/
private def use : Checker.Node S := { rule := Use, inst := [mv 0] }
/-- `Start` taking `Fr(?1)` and concluding `St(?2)`. -/
private def start : Checker.Node S := { rule := Start, inst := [mv 1, mv 2] }

/-- A `Use` step at `#0`, as a node. -/
private def lone : Ctx S := [.node ⟨0⟩ use]

/-- A `Start` step at `#1` that feeds the `Use` step at `#0`, both as nodes. -/
private def fed : Ctx S :=
  [Constraint.eqTerm (mv 0) (mv 2), Constraint.ltIdx ⟨1⟩ ⟨0⟩, .node ⟨1⟩ start, .node ⟨0⟩ use]

/-! ## The expansion -/

#guard readCtx lone == use.record ⟨0⟩
#guard readCtx fed == fed.expand
#guard (use.record ⟨0⟩).length == 4
-- a context without a node is read as it is
#guard readCtx (use.record ⟨0⟩) == use.record ⟨0⟩

/-! ## The search -/

-- the node's premise is an open premise, which the search chases
#guard openPremises registry lone == [(st 0, ⟨0⟩)]
#guard (producerMoves registry [] {} lone {}).map reductionTag == ["producer"]
/-- The facts the `producer` moves at `ctx` chase. -/
private def chased (ctx : Ctx S) : List (GFactPattern S) :=
  (producerMoves registry [] {} ctx {}).filterMap fun r => match r with
    | .producer F => some F
    | _ => none

#guard chased lone == [st 0]
#guard chased lone == chased (use.record ⟨0⟩)
-- its action is that of a known step: no origin
#guard (actionOriginMoves (fun _ _ => false) lone).isEmpty
#guard (actionOriginMoves (fun _ _ => false)
  [Constraint.observed (Sig := S) (.ProtoAction .Used [mv 0]) ⟨0⟩]).length == 1

-- two nodes of two rules at one slot: the leaf closer and the pruning close the context
#guard leafCloses registry [.node ⟨0⟩ use, .node ⟨0⟩ start]
#guard prunedCase registry [.node ⟨0⟩ use, .node ⟨0⟩ start]
#guard SearchCloser.syntactic.holds registry {} [.node ⟨0⟩ use, .node ⟨0⟩ start]
#guard !leafCloses registry fed

/-! ## The solved check -/

-- the lone `Use` consumes a fact no step supplies
#guard match SolvedForm.firstFailure registry {} [] lone {} with
  | some (.unsupplied F s) => F == st 0 && s == ⟨0⟩
  | _ => false
-- a `Start` feeds it: solved, with the nodes' instances
#guard SolvedForm.solvedB registry {} [] fed {}
-- the nodes' loose records alone give `Start` no instance: its action names `~n`, not `$A`
#guard match SolvedForm.firstFailure registry {} [] fed.expand {} with
  | some (.noInstance R s) => R.name == "Start" && s == ⟨1⟩
  | _ => false

/-! ## The construction -/

-- the trace of `fed`: `fr`, `Start`, `Use`; it replays, and realizes `fed`, nodes and all
#guard match SolvedForm.buildRealizedFrom registry {} fed {} with
  | .ok (w, r) =>
      (w.map (·.rule)).map (fun i => (registry.rules[i]?.map (·.name)).getD "") ==
          ["fr", "Start", "Use"]
        && (replayD registry w).isSome && realizesB registry w r.tv r.iv fed
  | .error _ => false

/-! ## The graph -/

/--
info: ── constraint graph (happens-before order) ──
■ #1  Start
    consumes: Fr(?1)
    actions:  Started(?1)
    ⤷ before #0  [St(?0)]
■ #0  Use
    consumes: St(?0)
    actions:  Used(?0)
constraints: ?0 = ?2; isFresh(?1); isConst(?2)
-/
#guard_msgs in
#eval IO.print (renderText (buildGraph fed))

-- a node is drawn as its loose record is
#guard renderText (buildGraph lone) == renderText (buildGraph (use.record ⟨0⟩))

end Tamalean.Test.Search.NodeReaders
