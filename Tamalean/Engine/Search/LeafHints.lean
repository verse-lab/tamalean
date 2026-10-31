module

public import Tamalean.Engine.Search.Driver
public import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The leaves of a plan: explicit, each with a hint

The search finds a `Plan` (`goGreedyMin`) and judges its candidates by its own closers, run
compiled: a case of a reduction the syntactic closer closes has no sub-plan (`prunedCasesR`,
`prunedCase`), and a leaf is closed when a disjunct of the leaf closer or a forbidden pattern of
the criteria closes it (`leafCloses`, `patternCloses`, `planChecksR`).  Each reads a context
through its expansion (`readCtx`), as the search does.  None of that is evaluated by the
kernel.  What the tactics hand the kernel is the same proof as a `LeafPlan`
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
  closers, the occurs check, the test on irreducible applications (`irreducibleClash`) where the
  reflected closer that compares an irreducible application's head (`irreducibleHead`) does not
  close the leaf, a sort condition no term meets (`sortConflict`) and a group term no term it is
  equated with or sorted as meets (`groupConflict`), which the kernel has no closer for, and,
  where the carrier is constructor-structural (a destructor layer over a free base, whose normal
  forms of the terms the checker sees are constructor trees) or the theory has a lemma set for
  Lean's context, the three that compare terms modulo the theory;
* any other leaf by the first reflected closer that closes it (`NamedCloser`): under an
  equational theory without such a lemma set, a closer that compares terms modulo the theory
  (`clashEquation`, `openContra`, `atomDistinctClash`), whose contradiction is mostly the
  normalizer's, which `grind` then sees through `T.normTerm` as an uninterpreted function; a step
  that takes one fresh name at two of its premises (`freshTwiceClash`), whose two premises the
  realized leaf states as one fact, without its multiplicity; and a criterion's forbidden
  pattern, which no lemma states as a fact about steps; and a leaf the irreducibility test closes
  first, where the comparison of heads closes it (`irreducibleHead`), which the kernel decides
  in a few steps.

A leaf hinted to a reflected closer names the positions of the constraints the closer reads
(`LeafHint.closer`, `closerPositions`): those the test needs (`leafKeep`), one to eight on the
examples' plans, of leaves of up to some two hundred, as the search finds them by turning
constraints off while the test still holds (`shrinkMask`).  The kernel evaluates the closer on
those alone.

A leaf that only a closer specific to an equational theory closes goes to Lean's context when the
theory has its own lemma set there (`CriteriaData.theoryLeaves`, which the tactics set when the
registry has a `Leaf.LeafTheory` instance: Diffie–Hellman, xor and multiset union), and stays with
its closer otherwise.

**The fallback.**  A leaf in Lean's context that a reflected closer judged closed keeps that
closer as its fallback (`LeafPlanData.fallbacks`): when `omega` and `grind` do not close it, the
tactics hint it to the closer instead (`LeafPlanData.fallBack`), which the kernel then evaluates
on the constraints the test needs (`leafKeep`), as on a leaf hinted to it at once.  The closer
accepts them: the test that judged the leaf closed is the kernel's closer itself
(`SearchCloser.holds_named`), and it holds of them.  A leaf a generic test judged closed has no
fallback, since the kernel has no generic closer: one that `omega` and `grind` do not close is an
error of the tactic, which names the test (the oracle and the automation disagree).
-/

@[expose] public section

namespace Tamalean.Core.Refutation

/-- The name of the reflected closer, as the checker calls the test. -/
def NamedCloser.name : NamedCloser → String
  | .syntactic => "syntactic"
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
  | .sortConflict => "sortConflict"
  | .freshTwice => "freshTwiceClash"
  | .pattern k => s!"forbidden pattern {k}"
  | .irreducibleHead => "irreducibleHead"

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
  | irreducible
  | sortConflict
  | groupConflict
  | freshTwice
  | pattern (k : Nat)
  | irreducibleHead
  deriving DecidableEq, Inhabited, Repr

/-- The test, on `ctx` (`syntactic` is `checkCloserF`, with the freshness flags `checkCloserT`
gives it, on the expansion and the nodes, `Ctx.sourceView`), read through its expansion
(`readCtx`), as the search reads a context; a forbidden
pattern, and the closer for a step that takes one fresh name twice, are given the context itself,
whose expansion or whose nodes they read.  A test that is a reflected closer is so the kernel's
closer, which reads the same (`NamedCloser.check`, `holds_named`). -/
def SearchCloser.holds (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (whole : Ctx Sig)
    (c : SearchCloser) : Bool :=
  let ctx := readCtx whole
  match c with
  | .syntactic =>
      checkCloserF registry.theory.freshSafe whole.sourceView .contra
        registry.theory.constructorStructural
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
  | .irreducible => Checker.irreducibleClash registry ctx
  | .sortConflict => Checker.sortConflict registry ctx
  | .groupConflict => Search.groupConflict registry ctx
  | .freshTwice => Checker.freshTwiceClash registry whole
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p whole
      | none => false
  | .irreducibleHead => Checker.irreducibleHead registry ctx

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
  | .irreducible => "irreducibleClash"
  | .sortConflict => "a sort condition no term meets"
  | .groupConflict => "a group term no term it is equated with or sorted as meets"
  | .freshTwice => "freshTwiceClash"
  | .pattern k => s!"forbidden pattern {k}"
  | .irreducibleHead => "irreducibleHead"

/-- The reflected closer the kernel runs for the test, if it has one: the comparisons modulo the
theory, the step that takes one fresh name twice, the forbidden patterns, and the comparison of
an irreducible application's head. -/
def SearchCloser.named? : SearchCloser → Option NamedCloser
  | .clashEquation => some .clashEquation
  | .openContra => some .openContra
  | .atomDistinct => some .atomDistinct
  | .freshTwice => some .freshTwice
  | .pattern k => some (.pattern k)
  | .irreducibleHead => some .irreducibleHead
  | _ => none

/-- A test that is a reflected closer is that closer: on every context, it holds exactly when the
kernel's closer (`NamedCloser.check`) accepts.  So the reflected closer of the test that judged a
leaf closed accepts the leaf, which makes it the leaf's fallback (`LeafPlanData.fallbacks`). -/
theorem SearchCloser.holds_named {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {c : SearchCloser} {n : NamedCloser} (h : c.named? = some n) :
    c.holds registry D ctx = n.check registry D ctx := by
  cases c <;> cases h <;> rfl

/-- The disjuncts of the leaf closer `checkCloserT`, in its order. -/
def closerOrder : List SearchCloser :=
  [.syntactic, .clashEquation, .openContra, .sortedClash, .atomDistinct, .timeGuard, .order,
    .cyclic, .slotEq, .adjacent, .occurs, .irreducible]

/-- **`openContra` read syntactically**: its three shapes (an observed action against a
time-universal negative action, an action and its negation at two slots of one class of the
context's time-point equalities, a negated equation), with the patterns compared for syntactic
equality after the context's definitions are substituted, in place of the comparison modulo the
theory.  On the realized leaf such a contradiction is one of congruence: the definitions come
from equations split along argument-wise heads, which the realization keeps as constructor
trees, so `grind` gets them by injectivity, equal patterns realize as equal terms, and the
time-point equalities are hypotheses.  What `openContra` finds only modulo the theory (`(g^x)^y` against
`(g^y)^x`) this does not. -/
def openContraSyn (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let ctx := readCtx ctx
  let obs := obsActions ctx
  let univ := univNegActions ctx
  let negs := negActions ctx
  let neqs := negEqs ctx
  openCandidates (sameSlot ctx) obs univ negs neqs &&
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    let eq := fun (p q : Sig.GTermPattern) => decide (resolveN defs n p = resolveN defs n q)
    let actEq := fun (A B : GActionPattern Sig) => match A, B with
      | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => eq a b
      | .ProtoAction x as, .ProtoAction y bs =>
          decide (x = y) && as.length == bs.length && (as.zip bs).all fun ab => eq ab.1 ab.2
      | _, _ => false
    (obs.any fun o => univ.any fun Aneg => actEq o.1 Aneg)
      || (obs.any fun o => negs.any fun ng => sameSlot ctx o.2 ng.2 && actEq o.1 ng.1)
      || (neqs.any fun ab => eq ab.1 ab.2)

/-- **Whether Lean's automation closes what the closer closes on `ctx`**, on the realized leaf,
with the translation lemmas `tamalean_leaf` and the lemma set of the registry's theory: every
closer but the forbidden patterns and the step that takes one fresh name twice (the realized leaf
states a node by its rule and its premises, `Leaf.looseOf`, where two premises with one fact are
one hypothesis), and of those that compare terms modulo the theory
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
  | .freshTwice | .pattern _ | .irreducibleHead => false
  | _ => true

/-- The first test, in the leaf closer's order, then the sort and the group conflicts, the step
that takes one fresh name twice, the comparison of an irreducible application's head, and the
criteria's patterns, that `ok` admits and that closes `ctx`. -/
def firstCloser (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (ok : SearchCloser → Bool) : Option SearchCloser :=
  (closerOrder ++ [SearchCloser.sortConflict, .groupConflict, .freshTwice] ++
      [SearchCloser.irreducibleHead] ++
    (List.range D.patterns.length).map SearchCloser.pattern).find?
    fun c =>
    ok c && c.holds registry D ctx

/-- A constraint about a step's facts: a node (the step's rule instance, `Constraint.node`).  No
closer reads one but the syntactic closer, which compares two nodes' rules. -/
def stateConstraint : Constraint Sig → Bool
  | .node .. => true
  | _ => false

/-- **The constraints of a leaf a proof in Lean's context reads at most**: all but those about a
step's facts (`stateConstraint`), when the test `c` that judged the leaf closed closes them too, as
a mask over the leaf; else (or for a leaf no test judged closed) all of them.  The tactics fall
back to these constraints when the ones the test needs (`leafKeep`) are not enough for `omega`
and `grind`; a source table's leaves are proved from these. -/
def leafKeepWide (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (c : Option SearchCloser)
    (ctx : Ctx Sig) : List Bool :=
  let keep := ctx.map (!stateConstraint ·)
  match c with
  | some c =>
      if keep.any (!·) && c.holds registry D (ctx.filter (!stateConstraint ·)) then keep
      else ctx.map fun _ => true
  | none => ctx.map fun _ => true

/-- The elements of `xs` at the positions where `stay` is `true`. -/
def keptWhere {α : Type} (stay : List Bool) (xs : List α) : List α :=
  (xs.zip stay).filterMap fun (x, s) => if s then some x else none

/-- `mask` with every position in `drop` turned off. -/
def maskWithout (mask : List Bool) (drop : List Nat) : List Bool :=
  mask.zipIdx.map fun (b, i) => b && !drop.contains i

/-- The sizes of the chunks `shrinkMask` tries to remove, largest first: half of `n`, a quarter,
and so on down to `1`. -/
def chunkSizes (n : Nat) : List Nat :=
  ((List.range (Nat.log2 n + 1)).map fun k => n / 2 ^ (k + 1)).filter (· > 0) ++ [1]

/-- The positions in `ps`, in chunks of `size` consecutive ones. -/
def chunksOf (size : Nat) (ps : List Nat) : List (List Nat) :=
  (List.range ((ps.length + size - 1) / max size 1)).map fun k => (ps.drop (k * size)).take size

/-- **The positions of `mask` that `holds` needs**, where `holds mask` is true: chunks of the kept
positions are turned off, largest chunks first, as long as `holds` stays true, and every position
alone last.  A position the result keeps cannot be turned off alone: `holds` would fail.  With
`holds` monotone, as the leaf tests are (a test that closes some constraints closes more), the
result is minimal so, and it takes about as many calls of `holds` as it keeps positions, times
the logarithm of their number. -/
def shrinkMask (holds : List Bool → Bool) (mask : List Bool) : List Bool :=
  (chunkSizes (mask.count true)).foldl (fun mask size =>
    let kept := (mask.zipIdx.filter (·.1)).map (·.2)
    (chunksOf size kept).foldl (fun mask chunk =>
      let mask' := maskWithout mask chunk
      if holds mask' then mask' else mask) mask) mask

/-- **The constraints of a leaf the test that closes it needs**: those of `leafKeepWide`'s that
the test `c` that judged the leaf closed needs (`shrinkMask`), as a mask over the leaf.  A proof
in Lean's context reads them first, and a reflected closer reads them alone
(`closerPositions`).  On the Diffie–Hellman plans a leaf keeps two to eight of some seventy
constraints, and `grind` works on a few hypotheses besides the registry's facts
(`Leaf.ctxRealized_sublist`).  A leaf no test judged closed keeps all of them. -/
def leafKeep (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (c : Option SearchCloser)
    (ctx : Ctx Sig) : List Bool :=
  let wide := leafKeepWide registry D c ctx
  match c with
  | some c => shrinkMask (fun m => c.holds registry D (keptWhere m ctx)) wide
  | none => wide

/-- The positions at which `mask` is `true`, in increasing order: the constraints of a context at
them are those the mask keeps (`atPositions_maskPositions`). -/
def maskPositions : List Bool → List Nat
  | [] => []
  | b :: mask => (if b then [0] else []) ++ (maskPositions mask).map (· + 1)

/-- **The positions a leaf hinted to the reflected closer of the test `c` names**
(`LeafHint.closer`): those of the constraints the test needs (`leafKeep`), on which the kernel
evaluates the closer (`Ctx.atPositions`).  The test that judged the leaf closed holds of them,
and is that closer (`SearchCloser.holds_named`). -/
def closerPositions (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (c : SearchCloser)
    (ctx : Ctx Sig) : List Nat :=
  maskPositions (leafKeep registry D (some c) ctx)

/-- **The oracle**: the hint of a leaf `ctx`, with the test that judges it closed: in Lean's
context if a test Lean's automation stands in for closes it (`SearchCloser.inLean`), else by the
first reflected closer that does (`SearchCloser.named?`), on the constraints it needs
(`closerPositions`).  `none`: the search does not judge the leaf closed.

One exception: a leaf whose first such test is the irreducibility test (`irreducibleClash`) is
closed by the reflected closer that compares the heads (`irreducibleHead`) where that closes it.
The kernel decides it by heads and sorts, where a proof in Lean's context reads the theory's
lemma set, about 30 ms a leaf. -/
def leafHint (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option (LeafHint × SearchCloser) :=
  match firstCloser registry D ctx (·.inLean registry D ctx) with
  | some .irreducible =>
      if SearchCloser.irreducibleHead.holds registry D ctx then
        some (.closer .irreducibleHead (closerPositions registry D .irreducibleHead ctx),
          .irreducibleHead)
      else some (.lean, .irreducible)
  | some c => some (.lean, c)
  | none =>
      (firstCloser registry D ctx (·.named?.isSome)).bind fun c =>
        c.named?.map fun n => (.closer n (closerPositions registry D c ctx), c)

/-- What the conversion collects, in the plan's order: every leaf, with its hint and the test that
judged it closed (`none`: a leaf of a plan given by hand that the search does not judge closed,
left to Lean's context). -/
structure LeafAcc (Sig : GProtocolSignature) where
  leaves : Array (Ctx Sig × LeafHint × Option SearchCloser) := #[]
  /-- The plan's reductions by kind (`reductionTag`), each with its number of nodes, in the order
  the conversion first meets them; for the statistics. -/
  kinds : List (String × Nat) := []
  /-- The `substitute` steps that follow the use of a source case or of an entry of the source
  table at once, one after another (`LeafAcc.tally`); for the statistics. -/
  afterSource : Nat := 0

/-- Record the leaf `ctx`, hinted `h` and judged closed by `c`. -/
def LeafAcc.add (acc : LeafAcc Sig) (h : LeafHint) (c : Option SearchCloser) (ctx : Ctx Sig) :
    LeafAcc Sig :=
  { acc with leaves := acc.leaves.push (ctx, h, c) }

/-- The `substitute` steps at the head of a plan, one after another. -/
def substituteRun : Plan Sig → Nat
  | .reduce (.substitute _ _) [p] => substituteRun p + 1
  | _ => 0

/-- **The reduction takes a source case or an entry of the source table** at `ctx`, whose supply is
`next`: a `solveAction` whose cases are a graph source's or a table entry's
(`graphActionCases?`, `tableSolveActionCases?`), or a `solvePremise` whose cases are a graph
source's (`graphPremiseCases?`), as the plan checker takes them. -/
def usesSource (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction s A => (graphActionCases? registry D.graphSources next ctx s A).isSome
      || (tableSolveActionCases? registry D.table next ctx s A).isSome
  | .solvePremise t l => (graphPremiseCases? registry D.graphSources next ctx t l).isSome
  | _ => false

/-- **A `solveAction` that takes the cases of a fresh name's graph source**: the first graph
source of the data that applies at the action, as the plan checker reads it
(`graphActionCases?`), has a sort condition in its goal (the entry of a fresh name). -/
def freshSourceAt? (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction s A =>
      (nodesAt ctx s).isEmpty &&
        (match D.graphSources.find? fun g =>
            ((g.useAtAction? A s).bind (g.casesAt? registry next ctx)).isSome with
          | some g => g.goal.any (fun c => c matches .termCondition (.isFresh _))
          | none => false)
  | _ => false

/-- **The plan nodes below the cases of a fresh name's graph source** (`freshSourceAt?`), in the
plan `plan` at `ctx`, whose supply is `next`, walked as `leafPlanOf` walks it (a case the
syntactic closer closes is a leaf of its own): the plan's nodes, those below the outermost use of
such a source (`inFresh`: below one already), and of those the nodes of its sub-plans that start
with `freshUnique`, a case in which another step takes the name, which an entry per rule that
takes `Fr` would close inside itself.  For the statistics only. -/
partial def freshCensus (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (inFresh : Bool) (next : Supply) (ctx : Ctx Sig) :
    Plan Sig → Nat × Nat × Nat
  | .close _ => (1, 0, 0)
  | .reduce r cases =>
      match checkReductionFromG registry D next ctx r with
      | none => (1, 0, 0)
      | some ctxs =>
          let fresh := !inFresh && freshSourceAt? registry D next ctx r
          let (subs, _) := ctxs.foldl (fun (acc, ps) br =>
              if prunedCase registry br.2 then (acc.push ((1, 0, 0), false), ps)
              else match ps with
                | p :: ps =>
                    (acc.push (freshCensus registry D (inFresh || fresh) br.1 br.2 p,
                      p matches .reduce (.freshUnique _) _), ps)
                | [] => (acc, []))
            ((#[] : Array ((Nat × Nat × Nat) × Bool)), cases)
          let size := (subs.map (·.1.1)).foldl (· + ·) 0
          if fresh then
            (1 + size, size, ((subs.filter (·.2)).map (·.1.1)).foldl (· + ·) 0)
          else
            (1 + size, (subs.map (·.1.2.1)).foldl (· + ·) 0,
              (subs.map (·.1.2.2)).foldl (· + ·) 0)

/-- **The statistics of a reduction of the plan**, `r` at `ctx` with the sub-plans `cases`: one
more node of its kind, and, where it takes a source case or a table entry (`usesSource`), the
`substitute` steps at the head of its sub-plans (`substituteRun`), which apply the case's
equations as a substitution would.  `usesSource` is computed only where there are some. -/
def LeafAcc.tally (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (acc : LeafAcc Sig)
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (cases : List (Plan Sig)) :
    LeafAcc Sig :=
  let tag := reductionTag r
  let kinds := if acc.kinds.any (·.1 == tag) then
      acc.kinds.map fun (k, n) => if k == tag then (k, n + 1) else (k, n)
    else acc.kinds ++ [(tag, 1)]
  let run := (cases.map substituteRun).sum
  { acc with
    kinds := kinds
    afterSource := acc.afterSource +
      if run != 0 && usesSource registry D next ctx r then run else 0 }

/-- The leaves hinted to Lean's context, in order, each with the test that judged it closed: those
the tactics state as obligations. -/
def LeafAcc.leanLeaves (acc : LeafAcc Sig) : List (Ctx Sig × Option SearchCloser) :=
  acc.leaves.toList.filterMap fun (c, h, r) => if h == .lean then some (c, r) else none

mutual
/-- **The plan with an explicit leaf for every case**: `plan` at `ctx`, whose supply is `next`,
walked as `checkLeafPlanFrom` walks it: at each reduction its cases, each with its supply
(`checkReductionFromG`, the data's graph sources first), a case the syntactic closer closes
becoming a leaf of its own (the plan has no sub-plan for it, as the search builds it,
`prunedCasesR`), every other taking the next sub-plan; every leaf hinted by the oracle
(`leafHint`).  A leaf the search does not judge closed fails the conversion, unless `openLeaves`
(a plan given by hand, whose leaves may need Lean's automation): it is then a leaf in Lean's
context with no test.  `none` if the plan does not fit (a reduction does not apply, the cases and
the sub-plans do not match).  A total function, by recursion on the plan. -/
def leafPlanOf (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (openLeaves : Bool) (acc : LeafAcc Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Option (LeafPlan Sig × LeafAcc Sig)
  | .close _ =>
      match leafHint registry D ctx with
      | some (h, c) => some (.leaf h, acc.add h (some c) ctx)
      | none => if openLeaves then some (.leaf .lean, acc.add .lean none ctx) else none
  | .reduce r cases => do
      let ctxs ← checkReductionFromG registry D next ctx r
      let (subs, acc) ← leafPlanOfList registry D openLeaves acc ctxs cases
      some (.reduce r subs, acc.tally registry D next ctx r cases)
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf`: the cases of a reduction, with the sub-plans of those that are
not closed at once. -/
def leafPlanOfList (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (openLeaves : Bool)
    (acc : LeafAcc Sig) : List (Supply × Ctx Sig) → List (Plan Sig) →
      Option (List (LeafPlan Sig) × LeafAcc Sig)
  | [], [] => some ([], acc)
  | [], _ :: _ => none
  | br :: brs, cases =>
      if prunedCase registry br.2 then do
        let (h, c) ← leafHint registry D br.2
        let (subs, acc) ← leafPlanOfList registry D openLeaves (acc.add h (some c) br.2) brs
          cases
        some (.leaf h :: subs, acc)
      else
        match cases with
        | [] => none
        | p :: ps => do
            let (sub, acc) ← leafPlanOf registry D openLeaves acc br.1 br.2 p
            let (subs, acc) ← leafPlanOfList registry D openLeaves acc brs ps
            some (sub :: subs, acc)
termination_by brs cases => (sizeOf cases, brs.length)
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


/-- Whether the test compares terms: `omega` closes none of its leaves, so the leaf tactics try
`grind` alone on the constraints it needs.  (Of the 79 such leaves of the Diffie–Hellman plans,
`omega` closes none.) -/
def SearchCloser.comparesTerms : SearchCloser → Bool
  | .sortedClash | .openContra | .atomDistinct | .clashEquation => true
  | _ => false

/-! ## Why a leaf `sortedClash` closes

For a leaf the test `sortedClash` judges closed, the search names the constraints the clash is
between (`LeafWitness`), by their positions in the leaf, so that the tactics prove the leaf by one
lemma of the proof library applied to those constraints, instead of by `grind`
(`Leaf.directProof`).  The witness is untrusted: one that does not fit the leaf only makes the
direct proof fail, and the tactics then run `grind`. -/

/-- **Why a leaf `sortedClash` judges closed closes**, by positions in the leaf. -/
inductive LeafWitness where
  /-- The sort condition at `cond` (`isFresh p` or `isConst p`) is about a term that is an
  application of an argument-wise symbol, so that it is no atom.  `chain` lists the equations
  that make it one: for a condition about a metavariable, each equation in turn equates the
  current metavariable with the next one, and the last one equates it with the application; the
  flag of an equation says whether the current metavariable is on its left.  The chain is empty
  when `p` is the application itself. -/
  | sortFunc (cond : Nat) (chain : List (Nat × Bool))
  /-- The equation at `eq` equates an application of a symbol of the theory to two atoms with an
  application of an argument-wise symbol foreign to the theory (`GTheory.alienOpaque`), which the
  alien-head law forbids.  `left` says whether the theory's application is on the left; `atoms`
  gives, for each of its two arguments, the position of the sort condition that makes it an
  atom, or `none` for a public constant. -/
  | alienHead (eq : Nat) (left : Bool) (atoms : List (Option Nat))
  deriving Inhabited, Repr, BEq

/-- The positions of the constraints the witness reads. -/
def LeafWitness.positions : LeafWitness → List Nat
  | .sortFunc c chain => c :: chain.map (·.1)
  | .alienHead e _ atoms => e :: atoms.filterMap id

/-- The witness's positions as a mask over a leaf of `n` constraints. -/
def LeafWitness.mask (w : LeafWitness) (n : Nat) : List Bool :=
  (List.range n).map w.positions.contains

/-- The chain of equations from the metavariable `x` to an application of an argument-wise symbol
(`LeafWitness.sortFunc`), through equations between metavariables, among the equations `eqs`
(position, left side, right side); the shortest one, found breadth first. -/
def defChain (T : GTheory Sig) (eqs : List (Nat × Sig.GTermPattern × Sig.GTermPattern))
    (x : TermMetaId) : Option (List (Nat × Bool)) :=
  go (eqs.length + 1) [(x, [])] [x]
where
  /-- `frontier`: the metavariables reached, each with its chain so far, the last step first. -/
  go : Nat → List (TermMetaId × List (Nat × Bool)) → List TermMetaId → Option (List (Nat × Bool))
    | 0, _, _ => none
    | fuel + 1, frontier, seen =>
        let defined := frontier.findSome? fun (v, path) => eqs.findSome? fun (j, a, b) =>
          match a, b with
          | .metaVar y, .func f _ =>
              if y == v && T.argwise f then some ((j, true) :: path).reverse else none
          | .func f _, .metaVar y =>
              if y == v && T.argwise f then some ((j, false) :: path).reverse else none
          | _, _ => none
        match defined with
        | some chain => some chain
        | none =>
            let next := frontier.flatMap fun (v, path) => eqs.filterMap fun (j, a, b) =>
              match a, b with
              | .metaVar y, .metaVar z =>
                  if y == v && !seen.contains z then some (z, (j, true) :: path)
                  else if z == v && !seen.contains y then some (y, (j, false) :: path)
                  else none
              | _, _ => none
            if next.isEmpty then none else go fuel next (seen ++ next.map (·.1))

/-- **The witness of a leaf `sortedClash` closes**, for the two shapes the direct proof knows:
a sort condition about an argument-wise application, directly or through a chain of equations
(`sortFunc`), and an equation the alien-head law forbids (`alienHead`); `none` for any other. -/
def sortedWitness (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Option LeafWitness :=
  let T := registry.theory
  let idx := ctx.zipIdx
  let conds : List (Nat × Sig.GTermPattern) := idx.filterMap fun (c, i) => match c with
    | .termCondition (.isFresh p) | .termCondition (.isConst p) => some (i, p)
    | _ => none
  let eqs : List (Nat × Sig.GTermPattern × Sig.GTermPattern) := idx.filterMap fun (c, i) =>
    match c with
    | .formula (.atom true (.mEq a b)) => some (i, a, b)
    | _ => none
  let viaSort := conds.findSome? fun (k, p) => match p with
    | .func f _ => if T.argwise f then some (LeafWitness.sortFunc k []) else none
    | .metaVar x => (defChain T eqs x).map (.sortFunc k)
    | .fresh _ | .const _ => none
  -- an argument of a theory's application that is an atom: a public constant, or a metavariable
  -- with a sort condition
  let atomArg : Sig.GTermPattern → Option (Option Nat) := fun p => match p with
    | .const _ => some none
    | .metaVar m => conds.findSome? fun (k, q) => match q with
        | .metaVar m' => if m' == m then some (some k) else none
        | _ => none
    | _ => none
  let alien := fun (j : Nat) (a b : Sig.GTermPattern) (left : Bool) => match a, b with
    | .func f [p, q], .func g _ =>
        if !T.argwise f && !T.alienOpaque f && T.argwise g && T.alienOpaque g then
          match atomArg p, atomArg q with
          | some x, some y => some (LeafWitness.alienHead j left [x, y])
          | _, _ => none
        else none
    | _, _ => none
  let viaAlien := eqs.findSome? fun (j, a, b) => (alien j a b true).orElse fun _ => alien j b a false
  viaSort.orElse fun _ => viaAlien

/-- **What the tactics get for a plan**: the plan with explicit, hinted leaves, encoded; the
leaves it closes in Lean's context, encoded, in its order, each with the test that judged it
closed (`none`: not judged closed, a leaf of a plan given by hand), the masks of the constraints
its proof reads first (`leafKeep`) and at most (`leafKeepWide`), and its fallback; the reflected
closers of the other leaves; and the plan's nodes. -/
structure LeafPlanData where
  plan : Checker.LeafPlanD
  leaves : List (List Checker.ConstraintD)
  reasons : List (Option SearchCloser)
  keep : List (List Bool)
  closers : List NamedCloser
  nodes : Nat
  /-- For each leaf in Lean's context, the reflected closer the tactics hint it to when `omega`
  and `grind` do not close it, with the positions of the constraints it reads: that of the test
  that judged it closed, on the constraints the test needs (`leafKeep`, as `closerPositions`
  names them), which it accepts (`SearchCloser.holds_named`); `none` for a generic test, or a
  leaf no test judged closed. -/
  fallbacks : List (Option (NamedCloser × List Nat)) := []
  /-- The reflected closers of the leaves hinted to them by the fallback (`fallBack`), in the
  plan's order. -/
  fellBack : List NamedCloser := []
  /-- For each leaf in Lean's context, the mask of the constraints its proof reads at most
  (`leafKeepWide`), which contains `keep`'s: the tactics prove the leaf from these when `keep`'s
  are not enough.  Empty, as for a plan built by hand: `keep`'s alone. -/
  keepWide : List (List Bool) := []
  /-- The number of leaves the tactics proved only from the constraints of `keepWide` (set by
  the tactics, for the statistics). -/
  provedWide : Nat := 0
  /-- For each leaf in Lean's context, why it closes, where `sortedClash` judged it closed and the
  search has a witness (`sortedWitness`); its `keep` is then the witness's constraints. -/
  witnesses : List (Option LeafWitness) := []
  /-- The plan's reductions by kind, each with its number of nodes (`LeafAcc.kinds`). -/
  kinds : List (String × Nat) := []
  /-- The `substitute` steps that follow a source case or a table entry at once
  (`LeafAcc.afterSource`). -/
  afterSource : Nat := 0
  /-- The plan nodes below the cases of a fresh name's graph source, and, of those, the nodes of
  its sub-plans that start with `freshUnique` (`freshCensus`), computed only where they are read;
  for the statistics. -/
  freshNodes : Thunk (Nat × Nat) := Thunk.pure (0, 0)
  deriving Inhabited

/-- `p` with every leaf in Lean's context whose position among those leaves, counted from `k`,
`swap` maps to a closer and positions hinted to that closer on those positions instead; with the
position after `p`'s leaves. -/
partial def swapLeanLeaves (swap : Nat → Option (NamedCloser × List Nat)) (k : Nat) :
    Checker.LeafPlanD → Checker.LeafPlanD × Nat
  | .leaf .lean =>
      (((swap k).map fun (c, keep) => Checker.LeafPlanD.leaf (.closer c keep)).getD (.leaf .lean),
        k + 1)
  | .leaf h => (.leaf h, k)
  | .reduce r cases =>
      let (cs, k) := cases.foldl (fun (cs, k) p =>
        let (p, k) := swapLeanLeaves swap k p
        (cs.push p, k)) (#[], k)
      (.reduce r cs.toList, k)

/-- **The fallback**: `d` with the leaves in Lean's context at the positions `failed` (among those
leaves, in order) that have a fallback hinted to it instead.  Each such leaf leaves the
obligations, and its closer joins `fellBack`; the kernel evaluates it on the constraints of the
leaf the test needs, which the fallback names.  The tactics call it with the leaves `omega` and
`grind` do not close (`Interactive.closeWithLeafPlan`). -/
def LeafPlanData.fallBack (d : LeafPlanData) (failed : List Nat) : LeafPlanData :=
  let swap := fun k => if failed.contains k then (d.fallbacks[k]?).join else none
  let stay := (List.range d.leaves.length).map fun k => (swap k).isNone
  { d with
    plan := (swapLeanLeaves swap 0 d.plan).1
    leaves := keptWhere stay d.leaves, reasons := keptWhere stay d.reasons
    keep := keptWhere stay d.keep, fallbacks := keptWhere stay d.fallbacks
    keepWide := keptWhere stay d.keepWide, witnesses := keptWhere stay d.witnesses
    fellBack := d.fellBack ++ (List.range d.leaves.length).filterMap fun k => (swap k).map (·.1) }

/-- `leafPlanOf` from the empty record and the context's ceilings, the supply `checkLeafPlan`
starts from, encoded; or why it cannot be. -/
def leafPlanData (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) (openLeaves : Bool := false) :
    Except String LeafPlanData :=
  match leafPlanOf registry D openLeaves {} (Supply.ofCtx ctx) ctx plan with
  | none =>
      .error (if openLeaves then "the plan does not fit the context: a reduction does not \
          apply, or its cases and the plan's sub-plans differ in number"
        else "the plan could not be given an explicit leaf for every case")
  | some (lp, acc) =>
      let lean := acc.leanLeaves
      match Checker.encodeLeafPlan registry lp, lean.mapM fun (c, _) => Checker.encodeCtx registry c
      with
      | some d, some ls =>
          let witnesses := lean.map fun (c, r) =>
            if r == some .sortedClash then sortedWitness registry c else none
          -- a leaf with a witness reads the witness's constraints first
          let keep := (lean.zip witnesses).map fun ((c, r), w?) => match w? with
            | some w => w.mask c.length
            | none => leafKeep registry D r c
          .ok { plan := d, leaves := ls, reasons := lean.map (·.2), keep
                keepWide := lean.map fun (c, r) => leafKeepWide registry D r c
                witnesses,
                closers := acc.leaves.toList.filterMap fun (_, h, _) => match h with
                  | .closer c _ => some c
                  | .lean => none
                nodes := leafPlanSize lp
                -- a leaf with a fallback has no witness (`sortedClash` is no reflected closer):
                -- its `keep` is `leafKeep`'s, whose positions `closerPositions` names
                fallbacks := (lean.zip keep).map fun ((_, r), k) =>
                  (r.bind SearchCloser.named?).map (·, maskPositions k)
                kinds := acc.kinds, afterSource := acc.afterSource
                freshNodes := Thunk.mk fun _ =>
                  let (_, u, m) := freshCensus registry D false (Supply.ofCtx ctx) ctx plan
                  (u, m) }
      | _, _ => .error "the plan with explicit leaves could not be encoded"

/-- The plan that closes the leaf `ctx` at once, if there is one (`closingPlan?`), with explicit
leaves (`leafPlanData`): what `close_suffix` and `saturate` ask. -/
def closingPlanData (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Except String (Option LeafPlanData) :=
  match closingPlan? registry D (Supply.ofCtx ctx) ctx with
  | none => .ok none
  | some p =>
      match leafPlanData registry D ctx p with
      | .ok d => .ok (some d)
      | .error e => .error s!"the closing plan: {e}"

/-- Every leaf of `leafPlanOf`'s plan, in its order, with its hint and the test that judged it
closed: the part of it a proof in Lean's context reads first (`leafKeep`), encoded; or why there are
none.  For the tests of the oracle (`Test/Tactics/GrindLeaves.lean`). -/
def leafPlanLeaves (registry : GRuleRegistry Sig)
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) :
    Except String (List (List Checker.ConstraintD × LeafHint × SearchCloser)) :=
  match synthPlanE registry D fuel ctx with
  | .error _ => .error "the search fails"
  | .ok plan =>
      match leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx plan with
      | none => .error "the plan could not be given an explicit leaf for every case"
      | some (_, acc) =>
          match acc.leaves.toList.mapM fun (c, h, r) =>
              let part := (c.zip (leafKeep registry D r c)).filterMap fun (x, k) =>
                if k then some x else none
              (Checker.encodeCtx registry part).map fun d => (d, h, r.getD .syntactic) with
          | some ls => .ok ls
          | none => .error "a leaf could not be encoded"

end Tamalean.Core.Refutation.Search
