import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The leaves of a plan: explicit, each with a hint

The search finds a `Plan` (`goGreedyMin`) and judges its candidates by its own closers, run
compiled: a case of a reduction the syntactic closer closes has no sub-plan
(`checkReductionPrunedR`), and a leaf is closed when a disjunct of the leaf closer or a forbidden
pattern of the criteria closes it (`leafCloses`, `patternCloses`, `checkPlanR`).  None of that is
evaluated by the kernel.  What the tactics hand the kernel is the same proof as a `LeafPlan`
(`leafPlanOf`): the same reductions, with a leaf for **every** case that closes, the pruned ones
included, and at each leaf a hint the search decides here (`leafHint`): closed in Lean's context,
or by one reflected closer.  The kernel checks it with `checkLeafPlan`, which runs no closer on a
case that is not a leaf, and only the named one on a leaf that names one; the leaves closed in
Lean's context are obligations the tactics prove with `omega` and `grind`.  A plan written by hand
(`check`, `check_open`) is converted the same way, a leaf no closer of the search closes becoming a
leaf in Lean's context too.

**The oracle.**  Which test of the search closes a leaf (`SearchCloser`) decides its hint:

* a leaf one of the tests Lean's automation stands in for closes (`SearchCloser.inLean`) is
  closed in Lean's context: the syntactic closer, the sort and head clashes, the time-point
  closers, the occurs check, and, where the carrier is constructor-structural (a destructor layer
  over a free base, whose normal forms of the terms the checker sees are constructor trees) or
  the theory has a lemma set for Lean's context, the three that compare terms modulo the theory;
* any other leaf by the first reflected closer that closes it (`NamedCloser`): under an
  equational theory without such a lemma set, a closer that compares terms modulo the theory
  (`clashEquation`, `openContra`, `atomDistinctClash`), whose contradiction is mostly the
  normalizer's, which `grind` then sees through `T.normTerm` as an uninterpreted function; and a
  criterion's forbidden pattern, which no lemma states as a fact about steps.

A leaf that only a closer specific to an equational theory closes goes to Lean's context when the
theory has its own lemma set there (`CriteriaData.theoryLeaves`, which the tactics set when the
registry has a `Leaf.LeafTheory` instance: Diffie–Hellman, xor and multiset union), and stays with
its closer otherwise.

So `grind` is not tried on a leaf it cannot close.  A leaf the oracle sends to Lean's context
that `omega` and `grind` do not close is an error of the tactic, which names the test that judged
it closed: the oracle and the automation disagree, and nothing falls back: the kernel has no
generic closer to fall back to.
-/

namespace Tamalean.Core.Refutation

/-- The name of the reflected closer, as the checker calls the test. -/
def NamedCloser.name : NamedCloser → String
  | .clashEquation => "clashEquation"
  | .openContra => "openContra"
  | .atomDistinct => "atomDistinctClash"
  | .pattern k => s!"forbidden pattern {k}"

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The search's closers, by name**: the tests the search judges a leaf closed by (`leafCloses`,
`patternCloses`), the disjuncts of `checkCloserT` in its order and then the criteria's forbidden
patterns.  Untrusted: the kernel runs only those that are also reflected closers
(`SearchCloser.named?`); the others' leaves are closed in Lean's context. -/
inductive SearchCloser where
  | syntactic
  | clashEquation
  | openContra
  | sortedClash
  | atomDistinct
  | timeGuard
  | order
  | cyclic
  | slotEq
  | adjacent
  | occurs
  | pattern (k : Nat)
  deriving DecidableEq, Inhabited, Repr

/-- The test, on `ctx` (`syntactic` is `checkCloserF`, with the freshness flags `checkCloserT`
gives it). -/
def SearchCloser.holds (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    SearchCloser → Bool
  | .syntactic =>
      checkCloserF registry.theory.freshSafe ctx .contra registry.theory.constructorStructural
  | .clashEquation => Checker.clashEquation registry ctx
  | .openContra => Checker.openContra registry ctx
  | .sortedClash => Checker.sortedClash registry ctx
  | .atomDistinct => Checker.atomDistinctClash registry ctx
  | .timeGuard => Checker.timeGuardClash registry ctx
  | .order => Checker.orderClash ctx
  | .cyclic => Checker.cyclicOrder ctx
  | .slotEq => Checker.slotEqClash ctx
  | .adjacent => Checker.adjacentClash ctx
  | .occurs => Checker.occursClash registry ctx
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p ctx
      | none => false

/-- The name of the test, as the search calls it. -/
def SearchCloser.name : SearchCloser → String
  | .syntactic => "the syntactic closer"
  | .clashEquation => "clashEquation"
  | .openContra => "openContra"
  | .sortedClash => "sortedClash"
  | .atomDistinct => "atomDistinctClash"
  | .timeGuard => "timeGuardClash"
  | .order => "orderClash"
  | .cyclic => "cyclicOrder"
  | .slotEq => "slotEqClash"
  | .adjacent => "adjacentClash"
  | .occurs => "occursClash"
  | .pattern k => s!"forbidden pattern {k}"

/-- The reflected closer the kernel runs for the test, if it has one: the comparisons modulo the
theory and the forbidden patterns. -/
def SearchCloser.named? : SearchCloser → Option NamedCloser
  | .clashEquation => some .clashEquation
  | .openContra => some .openContra
  | .atomDistinct => some .atomDistinct
  | .pattern k => some (.pattern k)
  | _ => none

/-- The disjuncts of the leaf closer `checkCloserT`, in its order. -/
def closerOrder : List SearchCloser :=
  [.syntactic, .clashEquation, .openContra, .sortedClash, .atomDistinct, .timeGuard, .order,
    .cyclic, .slotEq, .adjacent, .occurs]

/-- **`openContra` read syntactically**: its three shapes (an observed action against a
time-universal negative action, an action and its negation at one slot, a negated equation),
with the patterns compared for syntactic equality after the context's definitions are substituted,
in place of the comparison modulo the theory.  On the realized leaf such a contradiction is one of
congruence: the definitions come from equations split along argument-wise heads, which the
realization keeps as constructor trees, so `grind` gets them by injectivity, and equal patterns
realize as equal terms.  What `openContra` finds only modulo the theory (`(g^x)^y` against
`(g^y)^x`) this does not. -/
def openContraSyn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let obs := obsActions ctx
  let univ := univNegActions ctx
  let negs := negActions ctx
  let neqs := negEqs ctx
  openCandidates obs univ negs neqs &&
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    let eq := fun (p q : Sig.GTermPattern) => decide (resolveN defs n p = resolveN defs n q)
    let actEq := fun (A B : GActionPattern Sig) => match A, B with
      | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => eq a b
      | .ProtoAction x as, .ProtoAction y bs =>
          decide (x = y) && as.length == bs.length && (as.zip bs).all fun ab => eq ab.1 ab.2
      | _, _ => false
    (obs.any fun o => univ.any fun Aneg => actEq o.1 Aneg)
      || (obs.any fun o => negs.any fun ng => decide (o.2 = ng.2) && actEq o.1 ng.1)
      || (neqs.any fun ab => eq ab.1 ab.2)

/-- **Whether Lean's automation closes what the closer closes on `ctx`**, on the realized leaf,
with the translation lemmas `tamalean_leaf` and the lemma set of the registry's theory: every
closer but the forbidden patterns, and of those that compare terms modulo the theory
(`clashEquation`, `openContra`, `atomDistinctClash`) only

* those of a theory with a lemma set for Lean's context (`CriteriaData.theoryLeaves`: the
  registry has a `Leaf.LeafTheory` instance, which the frontend emits over Diffie–Hellman, xor
  and multiset union);
* those of a constructor-structural carrier, where the realization of the terms the checker sees
  is a constructor tree, so that equal normal forms are equal trees;
* and `openContra` where its contradiction is one of syntactic equality after the definitions
  (`openContraSyn`).

Under another equational theory the others stay with their closer. -/
def SearchCloser.inLean (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    SearchCloser → Bool
  | .clashEquation | .atomDistinct => D.theoryLeaves || registry.theory.constructorStructural
  | .openContra =>
      D.theoryLeaves || registry.theory.constructorStructural || openContraSyn registry ctx
  | .pattern _ => false
  | _ => true

/-- The first test, in the leaf closer's order and then the criteria's patterns, that `ok` admits
and that closes `ctx`. -/
def firstCloser (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (ok : SearchCloser → Bool) : Option SearchCloser :=
  (closerOrder ++ (List.range D.patterns.length).map SearchCloser.pattern).find? fun c =>
    ok c && c.holds registry D ctx

/-- **The oracle**: the hint of a leaf `ctx`, with the test that judges it closed: in Lean's
context if a test Lean's automation stands in for closes it (`SearchCloser.inLean`), else by the
first reflected closer that does (`SearchCloser.named?`).  `none`: the search does not judge the
leaf closed. -/
def leafHint (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option (LeafHint × SearchCloser) :=
  match firstCloser registry D ctx (·.inLean registry D ctx) with
  | some c => some (.lean, c)
  | none =>
      (firstCloser registry D ctx (·.named?.isSome)).bind fun c =>
        c.named?.map fun n => (.closer n, c)

/-- The syntactic closer closes the case: `checkPlanR` gives it no sub-plan
(`checkReductionPrunedR`). -/
def prunedCase (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  checkCloserF registry.theory.freshSafe ctx .contra registry.theory.constructorStructural

/-- What the conversion collects, in the plan's order: every leaf, with its hint and the test that
judged it closed (`none`: a leaf of a plan given by hand that the search does not judge closed,
left to Lean's context). -/
structure LeafAcc (Sig : GProtocolSignature) where
  leaves : Array (Ctx Sig × LeafHint × Option SearchCloser) := #[]

/-- Record the leaf `ctx`, hinted `h` and judged closed by `c`. -/
def LeafAcc.add (acc : LeafAcc Sig) (h : LeafHint) (c : Option SearchCloser) (ctx : Ctx Sig) :
    LeafAcc Sig :=
  { acc with leaves := acc.leaves.push (ctx, h, c) }

mutual
/-- **The plan with an explicit leaf for every case**: `plan` at `ctx`, walked as `checkLeafPlan`
walks it: at each reduction its cases (`checkReductionR`), a case the syntactic closer closes
becoming a leaf of its own (the plan has no sub-plan for it, as the search builds it,
`checkReductionPrunedR`), every other taking the next sub-plan; every leaf hinted by the oracle
(`leafHint`).  A leaf the search does not judge closed fails the conversion, unless `openLeaves`
(a plan given by hand, whose leaves may need Lean's automation): it is then a leaf in Lean's
context with no test.  `none` if the plan does not fit (a reduction does not apply, the cases and
the sub-plans do not match). -/
partial def leafPlanOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (openLeaves : Bool) (acc : LeafAcc Sig) (ctx : Ctx Sig) :
    Plan Sig → Option (LeafPlan Sig × LeafAcc Sig)
  | .close _ =>
      match leafHint registry D ctx with
      | some (h, c) => some (.leaf h, acc.add h (some c) ctx)
      | none => if openLeaves then some (.leaf .lean, acc.add .lean none ctx) else none
  | .reduce r cases => do
      let ctxs ← checkReductionR registry refs D ctx r
      let (subs, acc) ← leafPlanOfList registry refs D openLeaves acc ctxs cases
      some (.reduce r subs, acc)
/-- Companion of `leafPlanOf`: the cases of a reduction, with the sub-plans of those that are
not closed at once. -/
partial def leafPlanOfList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (openLeaves : Bool)
    (acc : LeafAcc Sig) : List (Ctx Sig) → List (Plan Sig) →
      Option (List (LeafPlan Sig) × LeafAcc Sig)
  | [], [] => some ([], acc)
  | [], _ :: _ => none
  | br :: brs, cases =>
      if prunedCase registry br then do
        let (h, c) ← leafHint registry D br
        let (subs, acc) ← leafPlanOfList registry refs D openLeaves (acc.add h (some c) br) brs
          cases
        some (.leaf h :: subs, acc)
      else
        match cases with
        | [] => none
        | p :: ps => do
            let (sub, acc) ← leafPlanOf registry refs D openLeaves acc br p
            let (subs, acc) ← leafPlanOfList registry refs D openLeaves acc brs ps
            some (sub :: subs, acc)
end

mutual
/-- The nodes of a plan with explicit leaves. -/
def leafPlanSize : LeafPlan Sig → Nat
  | .leaf _ => 1
  | .reduce _ cases => 1 + leafPlanSizeList cases
/-- Companion of `leafPlanSize`. -/
def leafPlanSizeList : List (LeafPlan Sig) → Nat
  | [] => 0
  | p :: ps => leafPlanSize p + leafPlanSizeList ps
end

/-- A constraint about a step's facts: a fact in a state, a premise or a conclusion of a step, a
consumed fresh name, or a node (the step's rule instance, `Constraint.node`).  No closer reads
one. -/
def stateConstraint : Constraint Sig → Bool
  | .factInState .. | .premiseAt .. | .conclusionAt .. | .frPremise .. | .node .. => true
  | _ => false

/-- **The constraints of a leaf its proof in Lean's context reads**: all but those about a
step's facts (`stateConstraint`), when the test `c` that judged the leaf closed closes them too, as
a mask over the leaf; else (or for a leaf no test judged closed) all of them.  The contradiction
is among them, and `grind` works on fewer hypotheses (`Leaf.ctxRealized_sublist`). -/
def leafKeep (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (c : Option SearchCloser)
    (ctx : Ctx Sig) : List Bool :=
  let keep := ctx.map (!stateConstraint ·)
  match c with
  | some c =>
      if keep.any (!·) && c.holds registry D (ctx.filter (!stateConstraint ·)) then keep
      else ctx.map fun _ => true
  | none => ctx.map fun _ => true

/-- **What the tactics get for a plan**: the plan with explicit, hinted leaves, encoded; the
leaves it closes in Lean's context, encoded, in its order, each with the test that judged it
closed (`none`: not judged closed, a leaf of a plan given by hand) and the mask of the constraints
its proof reads (`leafKeep`); the reflected closers of the other leaves; and the plan's nodes. -/
structure LeafPlanData where
  plan : Checker.LeafPlanD
  leaves : List (List Checker.ConstraintD)
  reasons : List (Option SearchCloser)
  keep : List (List Bool)
  closers : List NamedCloser
  nodes : Nat
  deriving Inhabited

/-- `leafPlanOf` from the empty record, encoded; or why it cannot be. -/
def leafPlanData (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) (openLeaves : Bool := false) :
    Except String LeafPlanData :=
  match leafPlanOf registry refs D openLeaves {} ctx plan with
  | none =>
      .error (if openLeaves then "the plan does not fit the context: a reduction does not \
          apply, or its cases and the plan's sub-plans differ in number"
        else "the plan could not be given an explicit leaf for every case")
  | some (lp, acc) =>
      let lean := acc.leaves.toList.filterMap fun (c, h, r) =>
        if h == .lean then some (c, r) else none
      match Checker.encodeLeafPlan registry lp, lean.mapM fun (c, _) => Checker.encodeCtx registry c
      with
      | some d, some ls =>
          .ok { plan := d, leaves := ls, reasons := lean.map (·.2),
                keep := lean.map fun (c, r) => leafKeep registry D r c,
                closers := acc.leaves.toList.filterMap fun (_, h, _) => match h with
                  | .closer c => some c
                  | .lean => none
                nodes := leafPlanSize lp }
      | _, _ => .error "the plan with explicit leaves could not be encoded"

/-- The plan that closes the leaf `ctx` at once, if there is one (`closingPlan?`), with explicit
leaves (`leafPlanData`): what `close_suffix` and `saturate` ask. -/
def closingPlanData (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Except String (Option LeafPlanData) :=
  match closingPlan? registry refs ctx with
  | none => .ok none
  | some p =>
      match leafPlanData registry refs D ctx p with
      | .ok d => .ok (some d)
      | .error e => .error s!"the closing plan: {e}"

/-- Every leaf of `leafPlanOf`'s plan, in its order, with its hint and the test that judged it
closed: the part of it a proof in Lean's context reads (`leafKeep`), encoded; or why there are
none.  For the tests of the oracle (`Test/Tactics/GrindLeaves.lean`). -/
def leafPlanLeaves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) :
    Except String (List (List Checker.ConstraintD × LeafHint × SearchCloser)) :=
  match synthPlanE registry refs D fuel ctx with
  | .error _ => .error "the search fails"
  | .ok plan =>
      match leafPlanOf registry refs D false {} ctx plan with
      | none => .error "the plan could not be given an explicit leaf for every case"
      | some (_, acc) =>
          match acc.leaves.toList.mapM fun (c, h, r) =>
              let part := (c.zip (leafKeep registry D r c)).filterMap fun (x, k) =>
                if k then some x else none
              (Checker.encodeCtx registry part).map fun d => (d, h, r.getD .syntactic) with
          | some ls => .ok ls
          | none => .error "a leaf could not be encoded"

end Tamalean.Core.Refutation.Search
