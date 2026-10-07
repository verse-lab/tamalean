import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The leaves of a plan: explicit, each with a hint

The search finds a `Plan` (`goGreedyMin`) and judges its candidates with the checker over
non-redundant traces, `checkPlanR`, which closes a case of a reduction the syntactic closer
closes in place (it has no sub-plan, `checkReductionPrunedR`) and a leaf by the leaf closer's
chain of disjuncts (`checkCloserR`).  What the tactics hand the kernel is the same proof as a
`LeafPlan` (`leafPlanOf`): the same reductions, with a leaf for **every** case that closes, the
pruned ones included, and at each leaf a hint the search decides here (`leafHint`): closed in
Lean's context, or by one named closer.  The kernel checks it with `checkLeafPlan`, which runs no
closer on a case that is not a leaf, and only the named one on a leaf that names one; the leaves
closed in Lean's context are obligations the tactic proves with `omega` and `grind`.

**The oracle.**  The search's judgement that a leaf is closed is the reflected closers', run
compiled (`leafCloses`, `patternCloses`), as before.  Which of them closes it decides its hint:

* a leaf one of the closers Lean's automation stands in for closes (`NamedCloser.inLean`) is
  closed in Lean's context: the syntactic closer, the sort and head clashes, the time-point
  closers, the occurs check, and, where the carrier is constructor-structural (a destructor layer
  over a free base, whose normal forms of the terms the checker sees are constructor trees), the
  three that compare terms modulo the theory; under any carrier, `atomDistinctClash` where its
  half about sort conditions closes the leaf (`atomSortClash`: `'g'^~y` is no fresh name, which
  the carrier's weak freshness law `Leaf.norm2_fresh` gives `grind`);
* any other leaf by the first closer that closes it: under an equational theory such as
  Diffie–Hellman, xor or multiset union, a contradiction modulo the theory (`clashEquation`,
  `openContra`, `atomDistinctClash` on an equation), which only the normalizer decides and
  `grind` sees through `T.normTerm` as an uninterpreted function; and a criterion's forbidden
  pattern, which no lemma states as a fact about steps.

So `grind` is not tried on a leaf it cannot close.  A leaf the oracle sends to Lean's context
that `omega` and `grind` do not close is an error of the tactic, which names the closer that
judged it closed: the oracle and the automation disagree, and nothing falls back.

`HintPolicy` names two other ways to hint, for measurements: every leaf by its closer
(`reflected`, the plan form alone), and the pruned cases by the syntactic closer
(`prunedSyntactic`).
-/

namespace Tamalean.Core.Refutation

/-- The name of the closer, as the checker calls the test. -/
def NamedCloser.name : NamedCloser → String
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

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The disjuncts of the leaf closer `checkCloserT`, in its order. -/
def closerOrder : List NamedCloser :=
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

/-- **`atomDistinctClash`'s half about sort conditions** (`openSortClash`): a sort condition of
`ctx` that its term, built over pairwise-distinct fresh names, cannot meet, its open normal form
being an application (`'g'^~y` is no fresh name).  On the realized leaf, the carrier's weak
freshness law (`Leaf.norm2_fresh`) reduces such a condition to an equation between the term's
normal form and one of its atoms, which `grind` refutes from the leaf's other constraints, on the
corpus through the uniqueness of fresh names and a rule clash: facts of steps, so such a leaf is
proved whole (`leafKeep`). -/
def atomSortClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  registry.theory.openSubst &&
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    (sortConds ctx).any
      (openSortClash registry.theory defs n (freshMetasR defs n ctx) (negEqs ctx))

/-- **Whether Lean's automation closes what the closer closes on `ctx`**, on the realized leaf,
with the translation lemmas `tamalean_leaf`: every closer but the forbidden patterns, and of those
that compare terms modulo the theory (`clashEquation`, `openContra`, `atomDistinctClash`) only

* those of a constructor-structural carrier, where the realization of the terms the checker sees
  is a constructor tree, so that equal normal forms are equal trees;
* `openContra` where its contradiction is one of syntactic equality after the definitions
  (`openContraSyn`);
* and `atomDistinctClash` where its half about sort conditions closes the leaf
  (`atomSortClash`), under any carrier.

Under an equational theory the others' contradictions are the normalizer's. -/
def _root_.Tamalean.Core.Refutation.NamedCloser.inLean (registry : GRuleRegistry Sig)
    (ctx : Ctx Sig) : NamedCloser → Bool
  | .clashEquation => registry.theory.constructorStructural
  | .atomDistinct => registry.theory.constructorStructural || atomSortClash registry ctx
  | .openContra => registry.theory.constructorStructural || openContraSyn registry ctx
  | .pattern _ => false
  | _ => true

/-- How the search hints the leaves of a plan. -/
inductive HintPolicy where
  /-- A leaf Lean's automation closes (`NamedCloser.inLean`) in Lean's context, any other by its
  closer: what `certify` does. -/
  | lean
  /-- As `lean`, but a case the syntactic closer closes by its closer: the cases `checkPlanR`
  prunes stay with the closer that pruned them.  For measurements. -/
  | prunedSyntactic
  /-- Every leaf by the first closer that closes it: the plan form, without Lean's
  automation.  For measurements. -/
  | reflected
  deriving Inhabited, BEq, Repr

/-- The first closer, in the leaf closer's order and then the criteria's patterns, that `ok`
admits and that closes `ctx`. -/
def firstCloser (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (ok : NamedCloser → Bool) : Option NamedCloser :=
  (closerOrder ++ (List.range D.patterns.length).map NamedCloser.pattern).find? fun c =>
    ok c && c.check registry D ctx

/-- **The oracle**: the hint of a leaf `ctx` (`pruned`: a case the syntactic closer closes), with
the closer that judges it closed.  Under `HintPolicy.lean`: in Lean's context if a closer Lean's
automation stands in for closes it (`NamedCloser.inLean`), else by the first closer that does.
`none`: no closer closes the leaf. -/
def leafHint (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (policy : HintPolicy)
    (pruned : Bool) (ctx : Ctx Sig) : Option (LeafHint × NamedCloser) :=
  let byCloser := fun (_ : Unit) =>
    (firstCloser registry D ctx fun _ => true).map fun c => (LeafHint.closer c, c)
  if policy == .reflected || (policy == .prunedSyntactic && pruned) then byCloser ()
  else
    match firstCloser registry D ctx (·.inLean registry ctx) with
    | some c => some (.lean, c)
    | none => byCloser ()

/-- The syntactic closer closes the case: `checkPlanR` gives it no sub-plan
(`checkReductionPrunedR`). -/
def prunedCase (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  checkCloserF registry.theory.freshSafe ctx .contra registry.theory.constructorStructural

/-- What the conversion collects, in the plan's order: every leaf, with its hint and the closer
that judged it closed. -/
structure LeafAcc (Sig : GProtocolSignature) where
  leaves : Array (Ctx Sig × LeafHint × NamedCloser) := #[]

/-- Record the leaf `ctx`, hinted `h` and judged closed by `c`. -/
def LeafAcc.add (acc : LeafAcc Sig) (h : LeafHint) (c : NamedCloser) (ctx : Ctx Sig) :
    LeafAcc Sig :=
  { acc with leaves := acc.leaves.push (ctx, h, c) }

mutual
/-- **The plan with an explicit leaf for every case**: `plan`, which `checkPlanR` accepts at
`ctx`, walked as `checkLeafPlan` walks it: at each reduction its unpruned cases
(`checkReductionR`), a case the syntactic closer closes becoming a leaf, every other taking the
next sub-plan; every leaf hinted by the oracle (`leafHint`).  `none` if the plan does not fit (a
reduction does not apply, the cases and the sub-plans do not match, a leaf no closer closes). -/
partial def leafPlanOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (policy : HintPolicy) (acc : LeafAcc Sig) (ctx : Ctx Sig) :
    Plan Sig → Option (LeafPlan Sig × LeafAcc Sig)
  | .close _ => do
      let (h, c) ← leafHint registry D policy false ctx
      some (.leaf h, acc.add h c ctx)
  | .reduce r cases => do
      let ctxs ← checkReductionR registry refs D ctx r
      let (subs, acc) ← leafPlanOfList registry refs D policy acc ctxs cases
      some (.reduce r subs, acc)
/-- Companion of `leafPlanOf`: the cases of a reduction, with the sub-plans of those that are
not pruned. -/
partial def leafPlanOfList (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (policy : HintPolicy)
    (acc : LeafAcc Sig) : List (Ctx Sig) → List (Plan Sig) →
      Option (List (LeafPlan Sig) × LeafAcc Sig)
  | [], [] => some ([], acc)
  | [], _ :: _ => none
  | br :: brs, cases =>
      if prunedCase registry br then do
        let (h, c) ← leafHint registry D policy true br
        let (subs, acc) ← leafPlanOfList registry refs D policy (acc.add h c br) brs cases
        some (.leaf h :: subs, acc)
      else
        match cases with
        | [] => none
        | p :: ps => do
            let (sub, acc) ← leafPlanOf registry refs D policy acc br p
            let (subs, acc) ← leafPlanOfList registry refs D policy acc brs ps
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
consumed fresh name.  No closer reads one. -/
def stateConstraint : Constraint Sig → Bool
  | .factInState .. | .premiseAt .. | .conclusionAt .. | .frPremise .. => true
  | _ => false

/-- Whether the proof in Lean's context of a leaf `c` judged closed reads the facts of steps,
though `c` does not: `atomDistinctClash` outside a constructor-structural carrier, which goes to
Lean's context by its half about sort conditions (`atomSortClash`), and whose proof there goes
through the uniqueness of fresh names and a rule clash. -/
def readsStepFacts (registry : GRuleRegistry Sig) (c : NamedCloser) : Bool :=
  c == .atomDistinct && !registry.theory.constructorStructural

/-- **The constraints of a leaf its proof in Lean's context reads**: all but those about a
step's facts (`stateConstraint`), when the closer `c` that judged the leaf closed closes them
too and the proof does not read them (`readsStepFacts`), as a mask over the leaf; else all of
them.  The contradiction is among them, and `grind` works on fewer hypotheses
(`Leaf.ctxRealized_sublist`). -/
def leafKeep (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (c : NamedCloser)
    (ctx : Ctx Sig) : List Bool :=
  let keep := ctx.map (!stateConstraint ·)
  if keep.any (!·) && !readsStepFacts registry c
      && c.check registry D (ctx.filter (!stateConstraint ·)) then keep
  else ctx.map fun _ => true

/-- **What the tactics get for a plan**: the plan with explicit, hinted leaves, encoded; the
leaves it closes in Lean's context, encoded, in its order, each with the closer that judged it
closed and the mask of the constraints its proof reads (`leafKeep`); the closers of the other
leaves; and the plan's nodes. -/
structure LeafPlanData where
  plan : Checker.LeafPlanD
  leaves : List (List Checker.ConD)
  reasons : List NamedCloser
  keep : List (List Bool)
  closers : List NamedCloser
  nodes : Nat
  deriving Inhabited

/-- `leafPlanOf` from the empty record, encoded; or why it cannot be. -/
def leafPlanData (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (policy : HintPolicy) (ctx : Ctx Sig) (plan : Plan Sig) :
    Except String LeafPlanData :=
  match leafPlanOf registry refs D policy {} ctx plan with
  | none => .error "the plan could not be given an explicit leaf for every case"
  | some (lp, acc) =>
      let lean := acc.leaves.toList.filterMap fun (c, h, r) =>
        if h == .lean then some (c, r) else none
      match Checker.encodeLeafPlan registry lp, lean.mapM fun (c, _) => Checker.encCtx registry c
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
      match leafPlanData registry refs D .lean ctx p with
      | .ok d => .ok (some d)
      | .error e => .error s!"the closing plan: {e}"

/-- Every leaf of `leafPlanOf`'s plan, in its order, with its hint and the closer that judged it
closed: the part of it a proof in Lean's context reads (`leafKeep`), encoded; or why there are
none.  For the tests of the oracle (`Test/Tactics/GrindLeaves.lean`). -/
def leafPlanLeaves (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) :
    Except String (List (List Checker.ConD × LeafHint × NamedCloser)) :=
  match synthPlanE registry refs D fuel ctx with
  | .error _ => .error "the search fails"
  | .ok plan =>
      match leafPlanOf registry refs D .lean {} ctx plan with
      | none => .error "the plan could not be given an explicit leaf for every case"
      | some (_, acc) =>
          match acc.leaves.toList.mapM fun (c, h, r) =>
              let part := (c.zip (leafKeep registry D r c)).filterMap fun (x, k) =>
                if k then some x else none
              (Checker.encCtx registry part).map fun d => (d, h, r) with
          | some ls => .ok ls
          | none => .error "a leaf could not be encoded"

end Tamalean.Core.Refutation.Search
