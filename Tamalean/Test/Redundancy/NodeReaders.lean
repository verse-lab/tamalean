module

public import Tamalean.Metatheory
public import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Metatheory
meta import Tamalean.Examples.Minimal.MinimalPSK

/-!
# The criteria read nodes

A node (`Constraint.node`) records a step as an instance of its rule.  The criteria's reductions
and forbidden patterns read a step's rule, premises and conclusions off its node, whatever its
rule, and the rest off the context's expansion (`Ctx.expand`).  Here the contexts are written as
the reductions write them, on MinimalPSK's registry and criteria: a receiving step is a node
(`stepRecord`), and a `coerce` is a node at a slot that logs its `KU`.  What is checked, by the
kernel:

* **the merge of two `KD` conclusions** (`kdUnique`): two receiving steps (`irecv`) that conclude
  one `KD` are one step; the expansion alone, which has no node, has nothing to merge;
* **deconstruction before construction** (`kdBeforeKu`): a receiving step that concludes `KD(?5)`
  comes before the `coerce` that logs `KU(?5)`;
* **eager splitting** (`kuImplicit`) of the `KU` of a pair that a `coerce` node logs;
* **the forbidden patterns**: a `coerce` of a pair (`illegalCoerce`), and a receiving step that
  concludes `KD` of a public constant (`kdFresh`), each closed by the pattern and by no other
  closer;
* **the soundness**, through `Ctx.expand_holds`: the case of the merge is realized wherever the
  context is, and no valid non-redundant trace realizes the `coerce` of a pair;
* the axioms.
-/

public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK
open Tamalean.Spec

namespace Tamalean.Test.Redundancy.NodeReaders

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def pairP (a b : S.GTermPattern) : S.GTermPattern := .func Fun.pair [a, b]

/-- A step of `irecv`, `[Out(x)] --> [KD(x)]`, receiving `t`. -/
private def recv (t : S.GTermPattern) : Node S := ⟨AttackerRules.irecv S, [t]⟩
/-- A step of `coerce`, `[KD(x)] --[KU(x)]-> [KU(x)]`, of `t`. -/
private def coerceN (t : S.GTermPattern) : Node S := ⟨AttackerRules.coerce S, [t]⟩

/-- The step at `#s` that receives `t`, as a chain records it: its node. -/
private def recvAt (t : S.GTermPattern) (s : TimeMetaId) : Ctx S :=
  stepRecord (AttackerRules.irecv S) (fun _ => t) s

example : recvAt (mv 5) ⟨0⟩ = [.node ⟨0⟩ (recv (mv 5))] := by
  decide +kernel

/-- A `coerce` of `t` at `#s`, which logs `KU(t)` there. -/
private def coerceAt (t : S.GTermPattern) (s : TimeMetaId) : Ctx S :=
  [.node s (coerceN t), Constraint.observed (.KU t) s]

/-! ## The merge of two `KD` conclusions -/

/-- Two steps that receive `?5`, at `#0` and at `#1`. -/
def twoRecv : Ctx S := recvAt (mv 5) ⟨0⟩ ++ recvAt (mv 5) ⟨1⟩

/-- Their `KD(?5)` conclusions are one: the two steps are one. -/
example : checkReductionR registry D twoRecv (.kdUnique (mv 5) ⟨0⟩ ⟨1⟩) =
    some [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: twoRecv] := by decide +kernel

/-- The expansion of the same steps has no node, so no conclusion to merge: the merge reads the
nodes. -/
example : checkReductionR registry D twoRecv.expand (.kdUnique (mv 5) ⟨0⟩ ⟨1⟩) = none := by
  decide +kernel

/-- Two steps that receive different messages are not merged. -/
example : checkReductionR registry D (recvAt (mv 5) ⟨0⟩ ++ recvAt (mv 6) ⟨1⟩)
    (.kdUnique (mv 5) ⟨0⟩ ⟨1⟩) = none := by decide +kernel

/-! ## Deconstruction before construction, and eager splitting -/

/-- A step at `#0` that receives `?5`, and a `coerce` of `?5` at `#1`. -/
private def recvThenCoerce : Ctx S := recvAt (mv 5) ⟨0⟩ ++ coerceAt (mv 5) ⟨1⟩

/-- The `KD(?5)` the first concludes comes before the `KU(?5)` the second logs; `?5` is a variable,
so nothing is said of the step at `#1`. -/
example : checkReductionR registry D recvThenCoerce (.kdBeforeKu (mv 5) ⟨0⟩ ⟨1⟩) =
    some [[Constraint.ltIdx ⟨0⟩ ⟨1⟩] ++ recvThenCoerce] := by decide +kernel

/-- A `coerce` of a pair at `#0`. -/
def coercePair : Ctx S := coerceAt (pairP (mv 0) (mv 1)) ⟨0⟩

/-- The `KU` of the pair it logs splits into its components' `KU`, logged before it. -/
example : checkReductionR registry D coercePair (.kuImplicit (pairP (mv 0) (mv 1)) ⟨0⟩) =
    some [[Constraint.observed (.KU (mv 0)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (mv 1)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ coercePair] := by
  decide +kernel

/-! ## The forbidden patterns -/

/-- The criteria's patterns: those of normal construction and normal deduction, which this model
without theory symbols never meets, pairing's and fresh names', and the impossible-chain closer. -/
example : criteria.patterns.map (·.name) = ["kuOffLayer", "kdUnadmittedRule",
    "kdUnadmittedPremise", "kdTwice", "kuCancels", "illegalCoerce", "kdSecondArgument",
    "kdFresh", "impossibleChain"] := by decide +kernel

/-- **A `coerce` of a pair** is forbidden (pairing, Tamarin's N2): the pattern reads the node's
rule and its premise `KD(<?0, ?1>)`. -/
example : D.patterns.map (· (.of coercePair) coercePair) =
    [false, false, false, false, false, true, false, false, false] := by decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      coercePair = false := by
  decide +kernel

/-- **A step that concludes `KD` of a public constant** is forbidden (fresh names, Tamarin's
forbidden `KD`): the pattern reads the step's conclusion `KD('c')`. -/
private def recvConst : Ctx S := recvAt (.const "c") ⟨0⟩

example : D.patterns.map (· (.of recvConst) recvConst) =
    [false, false, false, false, false, false, false, true, false] := by decide +kernel
example :
    checkCloserR registry
      { D with patterns := [] }
      recvConst = false := by
  decide +kernel

/-- A step that receives a message variable concludes nothing forbidden. -/
example : D.patterns.map (· (.of (recvAt (mv 0) ⟨0⟩)) (recvAt (mv 0) ⟨0⟩)) = List.replicate 9 false := by decide +kernel

/-! ## Soundness, through the expansion -/

/-- The case of the merge is realized on every valid non-redundant trace that realizes the two
steps (`checkTree_sound` on the merge with its case left open, whose arm reads the expansion by
`Ctx.expand_holds`). -/
theorem merge_realized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (h : CtxRealized registry dt twoRecv) :
    CtxRealized registry dt (Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: twoRecv) := by
  by_contra hcase
  exact checkTree_sound registry criteria [] (extendsOn_nil registry fun _ => True) hv hn trivial
    (.whole [.lean]) (.reduce (.kdUnique (mv 5) ⟨0⟩ ⟨1⟩) [.leaf .lean]) _ twoRecv
    [Constraint.eqIdx ⟨0⟩ ⟨1⟩ :: twoRecv] ⟨Supply.ofCtx_bounds _, by decide +kernel⟩
    (fun l hl => by rw [List.mem_singleton.mp hl]; exact hcase) h

/-- No valid non-redundant trace realizes a `coerce` of a pair (`NamedCloser.check_sound` on the
pattern, which reads the expansion by `Ctx.expand_holds`). -/
theorem coercePair_unrealized {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) : ¬ CtxRealized registry dt coercePair := fun h =>
  NamedCloser.check_sound hv hn (c := .pattern 5) (by decide +kernel) h

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Redundancy.NodeReaders.merge_realized' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms merge_realized

/--
info: 'Tamalean.Test.Redundancy.NodeReaders.coercePair_unrealized' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms coercePair_unrealized

end Tamalean.Test.Redundancy.NodeReaders
