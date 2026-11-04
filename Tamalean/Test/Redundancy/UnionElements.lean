module

public import Tamalean.Core
public import Tamalean.Theories.Multiset
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.Multiset
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Union elements end to end

A model under `builtins: multiset` declares, on top of pairing and the merges, the redundancy
criterion of its builtin: **union elements** (`Builtin.unionCriteria`, `RedundancyUnion.lean`),
and on top of it fresh names, Tamarin's forbidden `KD`, which Tamarin applies under every
builtin (`unionFreshStep`).
It is Tamarin's reading of the attacker's knowledge of a union.  Tamarin's solver never solves
the `KU` action of a union by a rule instance; `insertAction` adds the `KU` action of every
argument of the flattened union at an earlier node, and nothing else is asked of a union
(`illegalCoerce` has no clause for one).  So on a ground trace: a step that logs `KU` of a union
comes after steps that log the `KU` of each of its elements (`ElementsFirst`).

The model is `spthy/union_elements.spthy`, read as written: one rule that sends
`~a ++ ~b ++ 'c'` and logs `Sent(~a, ~b)`.  `tamarin-prover` 1.10.0 on that file:

    element_before_union (all-traces): verified (2 steps)
    public_element_before_union (all-traces): verified (2 steps)
    union_before_element (exists-trace): falsified - no trace found (2 steps)
    no_two_element_union (exists-trace): verified (4 steps)
    no_two_element_union_public (exists-trace): verified (2 steps)
    part_before_union (all-traces): verified (2 steps)
    part_before_union_instance (all-traces): falsified - found trace (2 steps)

What is checked here:

* the model's criteria, the requirements the kernel decided for them, and the checker's evidence:
  fresh names' check reads the union element by element, and the union deconstruction passes it;
* the elements of a normal form;
* the branch of eager splitting, by evaluation: the checker over non-redundant traces adds the
  `KU` of the parts of a union that denote elements (a name with its sort, a public name), and
  not of a message variable without a sort; it reads the logging after the context's
  definitions, as it reads a pair's; the checker over every trace rejects the reduction;
* the reader states the file's lemmas, which mention `KU`, over the model's non-redundant
  traces, as Tamarin reads them;
* `element_before_union` and `public_element_before_union`, which Tamarin verifies: proved as
  the reader states them by `certify`, whose search splits the logged `KU` of the union as soon
  as it appears, and again once the step that sent it gives its elements their sort; the search
  reads a union after the context's definitions, as it reads a pair.  Over every trace, stated
  by hand, the first is false (the attacker coerces the union he received);
* `union_before_element`, which Tamarin falsifies: the trace that proves it over every trace,
  stated by hand, is redundant;
* `no_two_element_union`, which Tamarin verifies: its trace is a non-redundant trace here, the
  union coerced after its three elements, the public one built by `pub` (taking it out of the
  union would conclude `KD('c')`, which fresh names forbid, as Tamarin does).  So over the non-redundant traces a known union needs
  no known union of two of its elements, as in Tamarin;
* `part_before_union`, which Tamarin verifies although it falsifies its instance: false here,
  over the non-redundant traces and over every trace, as its instance is;
* the elimination on the trace that coerces the union first, and the criterion decided on
  concrete traces;
* what `certify` does with a trace on this model: it refuses a statement over the non-redundant
  traces that a trace would prove, since its check of a trace's criteria does not decide union
  elements;
* the proofs' axioms.

`no_two_element_union_public` is where Tamalean still differs (`LIMITATIONS.md`, §3): the
attacker's construction rule at a union is binary, so a union of three public names is built
from a union of two.
-/

@[expose] public section

namespace Tamalean.Test.Redundancy

tamarin_theory_file "../Spthy/spthy/union_elements.spthy"

namespace UnionElements

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Interactive

abbrev S := protocolSig
abbrev Term := S.GTerm
abbrev N : Term → Term := registry.theory.normTerm

/-! ## The model's criteria -/

/-- The model's criteria, as the frontend declares them. -/
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

example : criteria = Builtin.unionCriteria registry [registryPairingHead] Fun.mun
    registryUnionElements (some registryFreshNames) := rfl

/-- The traces they keep: those without a coerced pair, with the merges, in which the elements of
a union are known before it, and in which no step concludes `KD` of a term without a fresh
name. -/
example (dt : GDetailedTrace S) :
    criteria.NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ ElementsFirst Fun.mun dt ∧ freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_unionFresh

/-- The requirements, decided once by the kernel when the model was read: the default attacker
with `coerce` and the union deconstruction, and the carrier's law for the union. -/
example : UnionElements.Requirements registry [registryPairingHead] Fun.mun :=
  registryUnionElements

example : registry.theory.UnionCarrier Fun.mun := registryUnionElements.carrier

/-- Fresh names' requirements read the union element by element: the union's law, and the
check of the rules at the gate through the union, which the union deconstruction passes. -/
example : registryFreshNames.union = some Fun.mun := rfl
example : FreshNames.okB registry (some Fun.mun) = true := registryFreshNames.ok
example : FreshNames.okB registry = false := by decide +kernel

/-- The forbidden patterns are pairing's and fresh names': Tamarin has none for a union. -/
example : criteria.patterns.map (·.name) = ["illegalCoerce", "kdFresh"] := rfl

/-- The checker's evidence: eager splitting of pairs and of unions, and the merges. -/
example : ReductionEvidence.transparent (R := criteria) = [(.pair, 2)] := by decide
example : ReductionEvidence.unions (R := criteria) = [.mun] := by decide
example : ReductionEvidence.kuUnique (R := criteria) = true := by decide
example : ReductionEvidence.kdUnique (R := criteria) = true := by decide
example : ReductionEvidence.freshNames (R := criteria) = true := by decide

/-! ## The elements of a normal form -/

def a : Term := .fresh 0
def b : Term := .fresh 1
def c : Term := .const "c"
def un (x y : Term) : Term := .func .mun [x, y]
private def pr (x y : Term) : Term := .func .pair [x, y]

/-- The union the rule sends, as the registry normalizes it. -/
def U : Term := N (un (un a b) c)

/-- Its elements are its three flattened arguments, however the union is written… -/
example : (unionElements Fun.mun U).Perm [a, b, c] := by decide +kernel
example : unionElements Fun.mun (N (un c (un b a))) = unionElements Fun.mun U := by decide +kernel

/-- …an element can be a pair, whose components are no elements of the union… -/
example : (unionElements Fun.mun (N (un (pr a b) c))).Perm [pr a b, c] := by decide +kernel

/-- …and a term that is no union has none. -/
example : unionElements Fun.mun a = [] := rfl
example : unionElements Fun.mun (pr a (un b c)) = [] := rfl

/-! ## The branch of eager splitting -/

/-- `?0 ++ ?1 ++ 'c'`, as the lemmas below write the union. -/
private def unionPat : S.GTermPattern :=
  .func .mun [.func .mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩], c.toPattern]

/-- A logged `KU(?0 ++ ?1 ++ 'c')` at `#0`, where `?0` is a fresh name. -/
private def splitCtx : Ctx S :=
  [Constraint.observed (.KU unionPat) ⟨0⟩, .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- The parts of the pattern, under its nested unions. -/
example : unionPatternParts Fun.mun unionPat = [.metaVar ⟨0⟩, .metaVar ⟨1⟩, c.toPattern] := rfl

/-- **Over non-redundant traces the union splits** into the `KU` of the parts that denote
elements, logged at fresh slots before it: the name `?0`, which has a sort, and the public name
`'c'`.  The message variable `?1` has no sort and may stand for a union, whose own `KU` need not
be logged: it is not split on. -/
example : checkReductionR registry criteria.checkerData splitCtx (.kuImplicit unionPat ⟨0⟩) =
    some [[Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (c.toPattern)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ splitCtx] := by
  decide +kernel

/-- The checker over every trace rejects the reduction… -/
example : checkReduction registry splitCtx (.kuImplicit unionPat ⟨0⟩) = none := rfl

/-- …and so does the checker over the traces of criteria without the evidence. -/
example : checkReductionR registry (RedundancyCriteria.none (registry := registry)).checkerData
    splitCtx (.kuImplicit unionPat ⟨0⟩) = none := by decide +kernel

/-- `<?0, ?1>`, and `<?0, ?1> ++ ?2`: a pair and a message variable. -/
private def pairPat : S.GTermPattern := .func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
private def pairUnionPat : S.GTermPattern := .func .mun [pairPat, .metaVar ⟨2⟩]

/-- Without a union symbol in the evidence the union arm never fires: for every model without
the multiset builtin the reduction is what it was. -/
example (next : Supply) (ctx : Ctx S) (t : S.GTermPattern) (j : TimeMetaId) :
    checkKuUnionReduction registry [] next ctx t j = none := by
  unfold checkKuUnionReduction
  split <;> simp

/-- A pair under a union is an element: the union splits on it, and not on the message variable
next to it. -/
example : checkReductionR registry criteria.checkerData
    [Constraint.observed (.KU pairUnionPat) ⟨0⟩] (.kuImplicit pairUnionPat ⟨0⟩) =
    some [[Constraint.observed (.KU pairPat) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU pairUnionPat) ⟨0⟩]] := by
  decide +kernel

/-- `?0 ++ 'c'`, and a logged `KU(?2)` at `#0` with `?2 = ?0 ++ 'c'` among the equations, `?0` a
fresh name. -/
private def definedPat : S.GTermPattern := .func .mun [.metaVar ⟨0⟩, c.toPattern]

private def definedCtx : Ctx S :=
  [Constraint.eqTerm (.metaVar ⟨2⟩) definedPat, Constraint.observed (.KU (.metaVar ⟨2⟩)) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩))]

/-- **A logging that is the union after the context's definitions splits as the union**, as a
pair behind a variable does: Tamarin substitutes the equation before it splits. -/
example : checkReductionR registry criteria.checkerData definedCtx (.kuImplicit definedPat ⟨0⟩) =
    some [[Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (c.toPattern)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++ definedCtx] := by
  decide +kernel

/-- Without the equation `KU(?2)` is no union's, and the reduction is rejected; a variable is
never split as it stands. -/
example : checkReductionR registry criteria.checkerData definedCtx.tail
    (.kuImplicit definedPat ⟨0⟩) = none := by
  decide +kernel

example : checkReductionR registry criteria.checkerData definedCtx
    (.kuImplicit (.metaVar ⟨2⟩) ⟨0⟩) = none := by
  decide +kernel

/-- **The search's split**: of `KU(?2)`, under the union it resolves to… -/
example : Search.splitsKU registry criteria.checkerData definedCtx (.metaVar ⟨2⟩) = true := by
  decide +kernel

example : (match Search.eagerSplitMoves registry criteria.checkerData definedCtx with
    | [.kuImplicit t j] => t == definedPat && j == ⟨0⟩
    | _ => false) = true := by
  decide +kernel

/-- …and none without the equation, or once the elements are logged before it. -/
example : Search.splitsKU registry criteria.checkerData definedCtx.tail (.metaVar ⟨2⟩) = false := by
  decide +kernel

example : (Search.eagerSplitMoves registry criteria.checkerData definedCtx.tail).isEmpty =
    true := by
  decide +kernel

example : (Search.eagerSplitMoves registry criteria.checkerData
    ([Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (c.toPattern)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩] ++
        definedCtx)).isEmpty = true := by
  decide +kernel

/-- A logged `KU(?2 ++ 'c')` at `#0` with `?2 = ?0 ++ ?1` among the equations, `?0` and `?1`
fresh names: as recorded, its one element is `'c'`. -/
private def nestedCtx : Ctx S :=
  [Constraint.eqTerm (.metaVar ⟨2⟩) (.func .mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]),
    Constraint.observed (.KU (.func .mun [.metaVar ⟨2⟩, c.toPattern])) ⟨0⟩,
    .termCondition (.isFresh (.metaVar ⟨0⟩)), .termCondition (.isFresh (.metaVar ⟨1⟩))]

/-- **A union behind a variable of a union**: the search splits under the pattern the logging
resolves to, `?0 ++ ?1 ++ 'c'`, which has the three elements, as Tamarin's flattened union after
its substitution; the checker accepts it, and adds the three. -/
example : (match Search.eagerSplitMoves registry criteria.checkerData nestedCtx with
    | [.kuImplicit t j] => t == unionPat && j == ⟨0⟩
    | _ => false) = true := by
  decide +kernel

example : checkReductionR registry criteria.checkerData nestedCtx (.kuImplicit unionPat ⟨0⟩) =
    some [[Constraint.observed (.KU (.metaVar ⟨0⟩)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
      Constraint.observed (.KU (.metaVar ⟨1⟩)) ⟨2⟩, Constraint.ltIdx ⟨2⟩ ⟨0⟩,
      Constraint.observed (.KU (c.toPattern)) ⟨3⟩, Constraint.ltIdx ⟨3⟩ ⟨0⟩] ++ nestedCtx] := by
  decide +kernel

/-- A `KU(?2)` premise of a node, not logged, is not split, though the equations make it a
union's: the search splits a logged `KU`, and a node's `KU` premise is logged when the node is
added (`withExploit`). -/
example : (Search.eagerSplitMoves registry criteria.checkerData
      [Constraint.eqTerm (.metaVar ⟨2⟩) definedPat,
        .node ⟨0⟩ ⟨AttackerRules.isend S, [.metaVar ⟨2⟩]⟩]).isEmpty = true := by
  decide +kernel

/-- `?0 ++ ?1`, two message variables: the split adds nothing. -/
private def partPat : S.GTermPattern := .func .mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

example : checkReductionR registry criteria.checkerData
    [Constraint.observed (.KU partPat) ⟨0⟩] (.kuImplicit partPat ⟨0⟩) =
    some [[Constraint.observed (.KU partPat) ⟨0⟩]] := by
  decide +kernel

/-! ## The traces -/

namespace Traces

/-- **The attacker coerces the union he received**: `KU(~a ++ ~b ++ 'c')` is logged, and no
`KU` of an element before it.  A trace of the model, and no non-redundant one. -/
def coerced : List (Witness.StepD S) := Witness.ofNamed registry
  [("fr", [a]), ("fr", [b]), ("R", [a, b]),
   ("irecv", [U]),
   ("coerce", [U])]

/-- **The elements first**: the attacker takes each fresh element out of the union and coerces
it, builds the public one, then coerces the union.  Tamarin's trace for `no_two_element_union`:
no union of two of the three elements is known.  Tamarin forbids `KD('c')`, so `'c'` is built by
`pub`. -/
def elementsFirst : List (Witness.StepD S) := Witness.ofNamed registry
  [("fr", [a]), ("fr", [b]), ("R", [a, b]),
   ("irecv", [U]),
   ("d_mun", [a, un b c]), ("coerce", [a]),
   ("d_mun", [b, un a c]), ("coerce", [b]),
   ("pub", [c]),
   ("coerce", [U])]

/-- **A union of three public names**, built from a union of two of them. -/
def built : List (Witness.StepD S) := Witness.ofNamed registry
  [("pub", [.const "x"]), ("pub", [.const "y"]), ("pub", [.const "z"]),
   ("ku_mun", [.const "y", .const "z"]),
   ("ku_mun", [.const "x", un (.const "y") (.const "z")])]

end Traces

/-! ## The elements of a known union are known before it -/

/-- The formula of `element_before_union`. -/
def elementFormula : TraceFormula S :=
  tamarinFormula All a b #k #i.
    Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==> Ex #j. KU(a) @ #j & #j < #i

/-- The file's lemma, as the reader states it: it mentions `KU`, so over the model's
non-redundant traces, Tamarin's reading. -/
example : Lemmas.element_before_union = ModuloTheory.HoldsNonRedundant registry elementFormula :=
  rfl

/-- **Over every trace of the full attacker the formula is false**: the attacker coerces the union
he received.  The trace is one of the registry's attacker, and so of the full one. -/
theorem element_before_union_every_trace :
    ¬ ModuloTheory.Holds registry.withDestructorConstructions elementFormula := by
  witness Traces.coerced

/-- **As the reader states it, it holds**, and `certify` proves it.  The step that logged
`Sent(a, b)` is `R`, so `a` is a fresh name; the split of the logged union adds the logged `KU(a)`
before it, which contradicts the negated consequent. -/
theorem element_before_union : Lemmas.element_before_union := by
  certify

/-!
The plan: the origin of `Sent`, the split, and the instance of the negated consequent.  The
search splits the union once before, on `'c'` alone, when `a` has no sort yet; the proof does not
need that split, and the plan does not keep it.
-/

/--
info: certify: plan of 3 nodes, 1 leaf, by a reflected closer: timeGuardClash ×1, 1 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: kuImplicit 1, solveAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All a b #k #i.
        Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==> Ex #j. KU(a) @ #j & #j < #i) := by
  certify

/-- The same proof, step by step. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All a b #k #i.
        Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==> Ex #j. KU(a) @ #j & #j < #i) := by
  refute_enter
  origin Sent
  rstep (.kuImplicit unionPat ⟨1⟩)
  certify_leaf

/-- The formula of `public_element_before_union`. -/
private def publicFormula : TraceFormula S :=
  tamarinFormula All a b #k #i.
    Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==> Ex #j. KU("c") @ #j & #j < #i

example : Lemmas.public_element_before_union =
    ModuloTheory.HoldsNonRedundant registry publicFormula := rfl

/-- The public element too, which needs no sort from the rule: the first split gives it. -/
theorem public_element_before_union : Lemmas.public_element_before_union := by
  certify

/-- The other fresh element. -/
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All a b #k #i.
        Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==> Ex #j. KU(b) @ #j & #j < #i) := by
  certify

/-- The formula of `union_before_element`, the negation of `element_before_union`'s. -/
def beforeFormula : TraceFormula S :=
  .exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exT ⟨0⟩ (.exT ⟨1⟩ (.and (.and
    (.action (.ProtoAction .Sent [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
    (.action (.KU (.func .mun [.func .mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .const "c"])) ⟨1⟩))
    (.neg (.exT ⟨2⟩ (.and (.action (.KU (.metaVar ⟨0⟩)) ⟨2⟩) (.tLt ⟨2⟩ ⟨1⟩))))))))

/-- The reader states the exists-trace lemma over the non-redundant traces, where Tamarin finds no
trace for it… -/
example : Lemmas.union_before_element = ModuloTheory.SatNonRedundant registry beforeFormula := rfl

/-- …and over every trace of the full attacker it has one, the redundant trace that coerces the
union first (`coerced_redundant`). -/
theorem union_before_element_every_trace :
    ModuloTheory.Sat registry.withDestructorConstructions beforeFormula := by
  witness Traces.coerced

/-! ## A known union needs no known union of two of its elements -/

/-- A trace none of whose steps coerces a pair meets the pairing criterion. -/
private theorem pairing_of_all {dt : GDetailedTrace S}
    (h : dt.all (fun st => !transparentCoerce registry [registryPairingHead] st) = true) :
    pairingCriterion registry [registryPairingHead] dt :=
  fun st hst => noTransparentCoerce_of_kept registry _
    (by simpa using List.all_eq_true.mp h st hst)

/-- The trace that takes the elements out first is a trace of the model… -/
def dtFirst : GDetailedTrace S := Witness.traceOfD registry Traces.elementsFirst

example : dtFirst.map (·.lawfulRule.rule.name) =
    ["fr", "fr", "R", "irecv", "d_mun", "coerce", "d_mun", "coerce", "pub", "coerce"] := by
  decide +kernel

/-- …which the criteria keep: it coerces no pair, derives every fact once, logs the three
elements before the union, and concludes `KD` of fresh names only.  The union is coerced: the
criterion asks for its elements, not for its construction, as Tamarin does. -/
theorem elementsFirst_nonRedundant : criteria.NonRedundant dtFirst :=
  Builtin.nonRedundant_iff_unionFresh.mpr
    ⟨pairing_of_all (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-- The trace that takes `'c'` out of the union is none of them: it concludes `KD('c')`. -/
example : ¬ criteria.NonRedundant (Witness.traceOfD registry (Witness.ofNamed registry
    [("fr", [a]), ("fr", [b]), ("R", [a, b]), ("irecv", [U]),
     ("d_mun", [a, un b c]), ("coerce", [a]), ("d_mun", [b, un a c]), ("coerce", [b]),
     ("d_mun", [c, un a b]), ("coerce", [c]), ("coerce", [U])])) := fun h =>
  (by decide +kernel : ¬ freshNamesCriterion (Witness.traceOfD registry (Witness.ofNamed registry
    [("fr", [a]), ("fr", [b]), ("R", [a, b]), ("irecv", [U]),
     ("d_mun", [a, un b c]), ("coerce", [a]), ("d_mun", [b, un a c]), ("coerce", [b]),
     ("d_mun", [c, un a b]), ("coerce", [c]), ("coerce", [U])])))
    (Builtin.nonRedundant_iff_unionFresh.mp h).2.2.2.2

/-- **Tamarin's exists-trace lemma, as the reader states it**, over the non-redundant traces: the
union is known, and no union of two of its elements is.  The trace's criteria are decided on it by
evaluation, as `witness` does not decide union elements. -/
theorem no_two_element_union : Lemmas.no_two_element_union :=
  Witness.satNonRedundant_of_check (by decide +kernel) elementsFirst_nonRedundant

/-- A known union of the three sent elements needs a known union of two of them. -/
def twoFormula : TraceFormula S :=
  tamarinFormula All a b #k #i.
    Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==>
      (Ex #j. KU(mun(a, b)) @ #j) | (Ex #j. KU(mun(a, "c")) @ #j) |
        (Ex #j. KU(mun(b, "c")) @ #j)

/-- **The all-traces counterpart is false** over the non-redundant traces: a known union of the
three sent elements needs no known union of two of them, by the same trace. -/
theorem no_two_element_union_nonRedundant :
    ¬ ModuloTheory.HoldsNonRedundant registry twoFormula :=
  Witness.not_holdsNonRedundant_of_check (by decide +kernel) elementsFirst_nonRedundant

/-- The trace that coerces the union first is none of them. -/
theorem coerced_redundant :
    ¬ criteria.NonRedundant (Witness.traceOfD registry Traces.coerced) := fun h =>
  (by decide +kernel : ¬ ElementsFirst Fun.mun (Witness.traceOfD registry Traces.coerced))
    (Builtin.nonRedundant_iff_unionFresh.mp h).2.2.2.1

/-! ## What `certify` does with a trace

`certify` proves a statement over non-redundant traces by a trace it builds with a proof that
the criteria keep the trace, which it has for the built-in criteria without normal construction
(`Witness.nonRedundantB`, `Builtin.nonRedundant_of_nonRedundantB`), or through the bridge, which
takes a trace of the model to the traces any criteria keep where the formula is bridgeable.  The
check does not decide union elements: it passes the trace that coerces the union first, which the
model's criteria do not keep.  And the formulas here mention `KU`, which the bridge does not
take.  So on this model `certify` refuses such a goal, before any search, and builds no trace for
an attack on such a lemma stated over the non-redundant traces.  The proofs above are written in
Lean instead (`Witness.not_holdsNonRedundant_of_check`), with the criteria decided on the trace
by evaluation.
-/

/-- The check of the built-in criteria passes the trace that coerces the union first, which the
model's criteria do not keep (`coerced_redundant`). -/
example : Witness.nonRedundantB registry criteria.checkerData Traces.coerced = true := by
  decide +kernel

/--
error: certify: a trace proves a statement over non-redundant traces only with a proof that the criteria keep it, and `certify` has one for the built-in criteria without normal construction alone (`Builtin.nonRedundant_of_nonRedundantB`): these criteria include union elements (a model over multiset union), which that check does not decide.
-/
#guard_msgs (substring := true) in
example :
    ¬ ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All a b #k #i.
        Sent(a, b) @ #k & KU(mun(mun(a, b), "c")) @ #i ==>
          (Ex #j. KU(mun(a, b)) @ #j) | (Ex #j. KU(mun(a, "c")) @ #j) |
            (Ex #j. KU(mun(b, "c")) @ #j)) := by
  certify

/-! ## A message variable for a part of a union

Tamarin verifies `part_before_union`, `KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j & j < i`, and in the same
file falsifies its instance at `x = 'x' ++ 'y'`, `y = 'z'`: its solver splits the union on the
variables as on elements.  Here both are false, over every trace and over the non-redundant
ones, by one trace: the attacker builds `'y' ++ 'z'` and then `'x' ++ 'y' ++ 'z'`, and never
`'x' ++ 'y'`.
-/

/-- The formula of `part_before_union_instance`. -/
def instanceFormula : TraceFormula S :=
  .allT ⟨0⟩ (.imp
    (.action (.KU (.func .mun [.func .mun [.const "x", .const "y"],
      .const "z"])) ⟨0⟩)
    (.exT ⟨1⟩ (.and
      (.action (.KU (.func .mun [.const "x", .const "y"])) ⟨1⟩)
      (.tLt ⟨1⟩ ⟨0⟩))))

example : Lemmas.part_before_union_instance =
    ModuloTheory.HoldsNonRedundant registry instanceFormula := rfl

/-- The formula of `part_before_union`. -/
def partFormula : TraceFormula S :=
  tamarinFormula All x y #i. KU(mun(x, y)) @ #i ==> Ex #j. KU(x) @ #j & #j < #i

example : Lemmas.part_before_union =
    ModuloTheory.HoldsNonRedundant registry partFormula := rfl

/-- The instance is false over every trace, as Tamarin finds. -/
theorem part_before_union_instance_every_trace :
    ¬ ModuloTheory.Holds registry.withDestructorConstructions instanceFormula := by
  witness Traces.built

def dtBuilt : GDetailedTrace S := Witness.traceOfD registry Traces.built

/-- The trace is non-redundant: a union built from its parts has its elements before it. -/
theorem built_nonRedundant : criteria.NonRedundant dtBuilt :=
  Builtin.nonRedundant_iff_unionFresh.mpr
    ⟨pairing_of_all (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-- So the instance is false over the non-redundant traces too, as the reader states it. -/
theorem part_before_union_instance : ¬ Lemmas.part_before_union_instance :=
  Witness.not_holdsNonRedundant_of_check (by decide +kernel) built_nonRedundant

/-- The lemma has its instance, on every trace. -/
private theorem instance_of_part {dt : GDetailedTrace S}
    (h : partFormula.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV) :
    instanceFormula.evalT registry.theory dt (TraceFormula.dummyTV S) TraceFormula.dummyIV := by
  simp only [partFormula, instanceFormula, TraceFormula.evalT] at h ⊢
  intro k hk
  obtain ⟨k₁, h₁, h₂⟩ := h (un (.const "x") (.const "y")) trivial (.const "z") trivial k
    (by convert hk using 1; decide +kernel)
  exact ⟨k₁, by convert h₁ using 1; decide +kernel, h₂⟩

/-- **The lemma Tamarin verifies is false** as the reader states it, over the non-redundant
traces… -/
theorem part_before_union : ¬ Lemmas.part_before_union := fun h =>
  part_before_union_instance fun dt hv hn => instance_of_part (h dt hv hn)

/-- …and over every trace. -/
theorem part_before_union_every_trace :
    ¬ ModuloTheory.Holds registry.withDestructorConstructions partFormula := fun h =>
  part_before_union_instance_every_trace
    ((ModuloTheory.holds_iff registry.withDestructorConstructions _).mpr fun dt htr hfu =>
      instance_of_part
        ((ModuloTheory.holds_iff registry.withDestructorConstructions _).mp h dt htr hfu))

/-!
`certify` does not prove it: the search splits a union on the parts that denote elements, and
`x` and `y` have no sort, so the split adds nothing.  The `KU` of a union is no goal of its own,
as in Tamarin, so nothing is left to do.  The report says that the search is stuck: the negated
lemma's universal is guarded by `KU`, which the solved check does not decide, and the search has
no move for it.
-/

/--
error: certify: stuck: the leaf is not solved, and the search has no move for the condition it fails (formulas: (∀#1. (¬KU(?0) @ #1 ∨ #1 ≮ #0)) is guarded by `KU` or the built-in `Fresh`: the steps the trace's construction adds log such actions, and the leaf does not record them)
  outside the scope the solved check is designed for: the leaf has a universal guarded by `KU` (or the built-in `Fresh`), or without a guard; the model has an equational builtin; the criteria are not the four built-in ones
-/
#guard_msgs (substring := true) in
example :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All x y #i. KU(mun(x, y)) @ #i ==> Ex #j. KU(x) @ #j & #j < #i) := by
  certify

/-! ## The elimination on a concrete trace -/

def dt : GDetailedTrace S := Witness.traceOfD registry Traces.coerced

example : dt.map (·.lawfulRule.rule.name) = ["fr", "fr", "R", "irecv", "coerce"] := by
  decide +kernel

/-- **The elimination makes the elements known before the union is coerced**: it takes the
union's two parts out, derives each (the first is a union itself), and then coerces the union.
Fresh names then replace the deconstruction and the `coerce` of `'c'`, which has no fresh name,
by `pub`… -/
example : (criteria.eliminate dt).map (·.lawfulRule.rule.name) =
    ["fr", "fr", "R", "irecv", "d_mun", "d_mun", "coerce", "d_mun", "coerce", "coerce", "pub",
      "coerce"] := by
  decide +kernel

/-- …the result replays… -/
example : (registry.replayFrom initialState (criteria.eliminate dt)).isSome = true := by
  decide +kernel

/-- …with the same labels once `KU` actions and silent steps are dropped… -/
example : (criteria.eliminate dt).kuFreeLabels = dt.kuFreeLabels := by decide +kernel

/-- …and meets the criterion, which the input does not. -/
example : ElementsFirst Fun.mun (criteria.eliminate dt) := by decide +kernel

private theorem dt_valid : registry.ValidTrace dt :=
  have hc : Witness.check registry elementFormula.neg Traces.coerced = true := by decide +kernel
  ⟨Witness.traces_of_check hc, Witness.freshUnique_of_check hc⟩

/-- The same from the elimination's specification: a valid, non-redundant trace. -/
theorem eliminate_dt : registry.ValidTrace (criteria.eliminate dt) ∧
    criteria.NonRedundant (criteria.eliminate dt) :=
  let ⟨hv, hn, _⟩ := criteria.eliminate_spec dt dt_valid
  ⟨hv, hn⟩

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Redundancy.UnionElements.element_before_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms element_before_union

/--
info: 'Tamalean.Test.Redundancy.UnionElements.no_two_element_union_nonRedundant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_two_element_union_nonRedundant

/--
info: 'Tamalean.Test.Redundancy.UnionElements.part_before_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms part_before_union

/--
info: 'Tamalean.Core.unionElementsStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unionElementsStep

/--
info: 'Tamalean.Core.elementsFirst_of_coerce' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elementsFirst_of_coerce

/--
info: 'Tamalean.Core.elementsFirst_mergeEliminate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms elementsFirst_mergeEliminate

/--
info: 'Tamalean.Core.Builtin.unionEvidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Builtin.unionEvidence_sound

/--
info: 'Tamalean.Core.Refutation.Checker.checkKuUnionReduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms checkKuUnionReduction_sound

/--
info: 'Tamalean.Core.RTheory.UnionAt.carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RTheory.UnionAt.carrier

/--
info: 'Tamalean.Theories.Multiset.unionCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.Multiset.unionCarrier

/--
info: 'Tamalean.Test.Redundancy.UnionElements.registryUnionElements' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms registryUnionElements

-- Fresh names over a union: Lean's axioms only.
run_meta do
  for thm in [``registryFreshNames, ``registryUnionGate, ``eliminate_dt,
      ``Tamalean.Core.unionFreshStep, ``Tamalean.Core.elementsFirst_freshEliminate,
      ``Tamalean.Core.KUBefore.rewrite, ``Tamalean.Core.constructKU_logs,
      ``Tamalean.Core.Builtin.unionEvidence_sound,
      ``Tamalean.Core.GTheory.ConstructionLaws.of_union,
      ``Tamalean.Core.GTheory.ConstructionLaws.of_union_argwise,
      ``Tamalean.Core.RTheory.withGround_constructionLaws_union,
      ``Tamalean.Core.GTermPattern.argwiseSubterms_transfer,
      ``Tamalean.Core.GTermPattern.argwiseMetas_transfer,
      ``Tamalean.Core.GTheory.UnionGate.transfer, ``Tamalean.Core.AC.of_bag,
      ``Tamalean.Core.reachable_constructible, ``Tamalean.Core.dropped_spec] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Core.unionFreshStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unionFreshStep

end UnionElements

/-! ## A variable from below the union

Tamarin's well-formedness check descends through multiset union, which it counts as irreducible,
so it accepts a rule that forwards a part of a received union.  Fresh names' check reads the
union element by element (`GTheory.keptAt`): the normal form of each part of a union is the comb
of elements of the union's normal form, so a reachable term's parts are constructible too. -/

open Tamalean.Core.Frontend in
tamarin_theory UnionForward
builtins: multiset
rule Forward:
  [ In(x ++ y) ]
  -->
  [ Out(x) ]
end

namespace UnionForward

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-- At the gate alone, `x` comes from below the union only; through the union, it is kept. -/
example : registry.argwiseGroundedB = false := by decide +kernel
example : registry.argwiseGroundedB (some Fun.mun) = true := by decide +kernel

/-- So the model has fresh names on top of union elements. -/
example : HasRedundancyCriteria.criteria (registry := registry) =
    Builtin.unionCriteria registry [registryPairingHead] Fun.mun registryUnionElements
      (some registryFreshNames) := rfl
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["illegalCoerce", "kdFresh"] := rfl
example : ReductionEvidence.freshNames
    (R := HasRedundancyCriteria.criteria (registry := registry)) = true := by decide

end UnionForward

/-! ## With a ground equation

The model's carrier is a ground layer over the multiset theory with its destructor equations, and
its construction laws are the ground layer's (`RTheory.withGround_constructionLaws_union`): at a
constructor other than the union the layer gives the application or a ground right-hand side.
Both registries have fresh names.  A rule that takes a variable from below a ground equation's
head alone keeps union elements without fresh names on the model's registry, as over ground
equations without a builtin (`Tamalean.Test.Redundancy.GroundCriteria`). -/

open Tamalean.Core.Frontend in
tamarin_theory UnionSigned
builtins: multiset, signing
rule Forward:
  [ In(x ++ y) ]
  -->
  [ Out(sign(x, 'k')) ]
end

namespace UnionSigned

open Tamalean.Core Tamalean.Core.Refutation.Checker

example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["illegalCoerce", "kdFresh"] := rfl
example : (HasRedundancyCriteria.criteria (registry := baseRegistry)).patterns.map (·.name) =
    ["illegalCoerce", "kdFresh"] := rfl

end UnionSigned

open Tamalean.Core.Frontend in
tamarin_theory UnionVerify
builtins: multiset, signing
rule Leak:
  [ In(verify(s, m, p)) ]
  -->
  [ Out(m) ]
end

namespace UnionVerify

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-- `m` comes from below `verify` alone, which the ground equation rewrites: no fresh names for
the model's registry… -/
example : registry.argwiseGroundedB (some Fun.mun) = false := by decide +kernel
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["illegalCoerce"] := rfl

/-- …and fresh names for the model without its ground equation, where `verify` is a plain
constructor. -/
example : (HasRedundancyCriteria.criteria (registry := baseRegistry)).patterns.map (·.name) =
    ["illegalCoerce", "kdFresh"] := rfl

end UnionVerify

end Tamalean.Test.Redundancy
