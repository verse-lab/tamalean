module

public import Tamalean.Metatheory
public import Tamalean.Test.Search.LeafMoves
meta import Tamalean.Metatheory
meta import Tamalean.Test.Search.LeafMoves

/-!
# Edges

An edge (`Constraint.edge s k t l`) says that conclusion `k` of the step at `#s` supplies premise
`l` of the step at `#t`, as the trace's provider assignment `π` says.  On `Twice`
(`Tamalean/Test/Search/LeafMoves.lean`: `Start` takes `Fr(~n)` and concludes the linear
`St($A)`, `Use` consumes `St(x)` and logs `Used(x)`), each by the kernel:

* **`solvePremise`**: the premise of a `Use` node is solved by one case, a `Start` node at a new
  slot and the edge from its conclusion; refused without a node or a premise at the position;
* **`edgeUnique`**: two edges out of the one linear conclusion of a `Start` node go to one premise
  (DG3), so the two `Use` steps are one; two edges into one premise come from one conclusion
  (DG2₁): one case if the conclusion indices agree, none if they differ; refused for edges the
  context does not have, or that say nothing about each other;
* **on a trace**: the trace `fr`, `Start`, `Use` realizes a `Start` node feeding a `Use` node by
  an edge, under the provider assignment the construction records, and not under one that names
  no provider;
* **in Lean's context**: two edges into one premise from two conclusion indices are a
  contradiction that `grind` closes (`Leaf.edgeAt_source_unique`);
* the axioms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Checker.Edges

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness
open Tamalean.Test.Search.LeafMoves.Twice

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- `Use` consuming `St(?0)`, and one consuming `St(?1)`. -/
private def use (n : Nat) : Node S := { rule := Use, inst := [mv n] }
/-- `Start` taking `Fr(?3)` and concluding `St(?4)`. -/
private def start : Node S := { rule := Start, inst := [mv 3, mv 4] }

/-! ## `solvePremise` -/

/-- A `Use` step at `#0`. -/
private def lone : Ctx S := [.node ⟨0⟩ (use 0)]

-- one case: a `Start` node at the new slot `#1`, the edge from its conclusion `0` to the premise
-- `0` of `#0`, and its side conditions and actions
#guard (checkReduction registry lone (.solvePremise ⟨0⟩ 0)).map (·.map fun br =>
    (br.contains (.edge ⟨1⟩ 0 ⟨0⟩ 0), br.any fun c => match c with
      | .node s n => s == ⟨1⟩ && n.rule == Start
      | _ => false)) == some [(true, true)]
-- no node at `#1`; no premise `1` of the node at `#0`
#guard (checkReduction registry lone (.solvePremise ⟨1⟩ 0)).isNone
#guard (checkReduction registry lone (.solvePremise ⟨0⟩ 1)).isNone

/-! ## `edgeUnique` -/

/-- Two `Use` steps at `#0` and `#1`, both fed by the one `St` of the `Start` step at `#2`. -/
private def twoConsumers : Ctx S :=
  [.edge ⟨2⟩ 0 ⟨0⟩ 0, .edge ⟨2⟩ 0 ⟨1⟩ 0, .node ⟨2⟩ start, .node ⟨0⟩ (use 0), .node ⟨1⟩ (use 1)]

-- out of one linear conclusion: one premise, `#0 = #1`
example : checkReduction registry twoConsumers (.edgeUnique (⟨2⟩, 0, ⟨0⟩, 0) (⟨2⟩, 0, ⟨1⟩, 0)) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: twoConsumers] := by decide +kernel
-- without the node that says the conclusion is linear: refused
example : checkReduction registry (twoConsumers.take 2)
    (.edgeUnique (⟨2⟩, 0, ⟨0⟩, 0) (⟨2⟩, 0, ⟨1⟩, 0)) = none := by decide +kernel

/-- One `Use` step at `#0`, its premise supplied by `Start` steps at `#1` and `#2`. -/
private def twoProviders (k : Nat) : Ctx S :=
  [.edge ⟨1⟩ 0 ⟨0⟩ 0, .edge ⟨2⟩ k ⟨0⟩ 0, .node ⟨0⟩ (use 0)]

-- into one premise: one conclusion, `#1 = #2`; from two conclusion indices, no case
example : checkReduction registry (twoProviders 0)
    (.edgeUnique (⟨1⟩, 0, ⟨0⟩, 0) (⟨2⟩, 0, ⟨0⟩, 0)) =
      some [Constraint.eqIdx ⟨1⟩ ⟨2⟩ :: twoProviders 0] := by decide +kernel
example : checkReduction registry (twoProviders 1)
    (.edgeUnique (⟨1⟩, 0, ⟨0⟩, 0) (⟨2⟩, 1, ⟨0⟩, 0)) = some [] := by decide +kernel
-- an edge the context does not have; two edges that say nothing about each other
example : checkReduction registry (twoProviders 0)
    (.edgeUnique (⟨1⟩, 0, ⟨0⟩, 0) (⟨3⟩, 0, ⟨0⟩, 0)) = none := by decide +kernel
example : checkReduction registry [.edge ⟨1⟩ 0 ⟨0⟩ 0, .edge ⟨2⟩ 0 ⟨3⟩ 0]
    (.edgeUnique (⟨1⟩, 0, ⟨0⟩, 0) (⟨2⟩, 0, ⟨3⟩, 0)) = none := by decide +kernel

-- the search proposes it where it says something new
#guard (Search.edgeUniqueMoves twoConsumers).map Search.reductionTag == ["edgeUnique"]
#guard (Search.edgeUniqueMoves (Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: twoConsumers)).isEmpty

/-! ## On a trace -/

/-- The `Start` step at `#1` feeding the `Use` step at `#0` by an edge, its `Fr` premise exploited
(`withExploit`): the `fr` step at `#2` that generated the name, with its edge. -/
private def fed : Ctx S :=
  [Constraint.eqTerm (mv 0) (mv 4), .edge ⟨1⟩ 0 ⟨0⟩ 0] ++
    withExploit registry (.node ⟨1⟩ start :: (start.sides.map .termCondition ++
      start.actions.map (Constraint.observed · ⟨1⟩))) 2 ++
    (.node ⟨0⟩ (use 0) :: (use 0).actions.map (Constraint.observed · ⟨0⟩))

-- the trace the construction builds, `fr`, `Start`, `Use`, realizes it under the providers it
-- records, which are a provider assignment of the trace; and not when no premise has one
#guard
  let w := SolvedForm.laidTrace registry fed {}
  let r := SolvedForm.laidRealization registry fed {}
  (replayD registry w).isSome && providersB (traceOfD registry w) r.π
    && realizesB registry w r.tv r.iv r.π fed
    && !realizesB registry w r.tv r.iv (fun _ _ => none) fed

/-! ## In Lean's context -/

/-- Two edges into one premise, from two conclusion indices. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt [.edge ⟨1⟩ 0 ⟨0⟩ 0, .edge ⟨2⟩ 1 ⟨0⟩ 0] → False := by
  grind_leaf

/-! ## Axioms -/

/--
info: 'Tamalean.Metatheory.Refutation.Checker.solvePremise_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms solvePremise_sound

/--
info: 'Tamalean.Metatheory.Refutation.Checker.edgeUnique_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms edgeUnique_sound

/--
info: 'Tamalean.Metatheory.Refutation.Leaf.edgeAt_target_unique' depends on axioms: [propext, Classical.choice]
-/
#guard_msgs in
#print axioms Leaf.edgeAt_target_unique

end Tamalean.Test.Checker.Edges
