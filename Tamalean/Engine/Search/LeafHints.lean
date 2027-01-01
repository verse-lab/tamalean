module

public import Tamalean.Engine.Search.Step
public import Tamalean.Engine.Proof.Checker.LeafPlanChecker

/-!
# The leaves of a plan: explicit, each with a hint

The search finds a `Plan` (`synthPlanE`) and judges its candidates by its own closers, run
compiled: a case of a reduction the syntactic closer closes has no sub-plan (`prunedCasesR`,
`prunedCase`), and a leaf is closed when a disjunct of the leaf closer or a forbidden pattern of
the criteria closes it (`leafCloses`, `patternCloses`, `planChecksR`).  Each reads a context
through its expansion (`readCtx`), as the search does.  None of that is evaluated by the
kernel.  What the tactics hand the kernel is the same proof as a `LeafPlan`
(`leafPlanOf`): the same reductions, with a leaf for **every** case that closes, the pruned ones
included, and at each leaf a hint the search decides here (`leafHint`).  The kernel checks it
with `checkLeafPlan`, which runs no closer on a case that is not a leaf, and only the named one
on a leaf that names one.  A plan written by hand (`check`, `check_open_partial`) is converted
the same way, a leaf no test of the search closes becoming a leaf in Lean's context, which
`check_open_partial` tries with `omega` and `grind` and hands back.

**The oracle.**  Which test of the search closes a leaf decides its hint.  Every test is a
reflected closer (`NamedCloser`), and a leaf one of them closes is hinted to the first that does,
in the oracle's order (`closerOrder`).  It names the positions of the constraints the closer
reads (`LeafHint.closer`, `closerPositions`): those the test needs (`leafKeep`), one to eight on
the examples' plans, of leaves of up to some two hundred, as the search finds them by turning
constraints off while the test still holds (`shrinkMask`).  The kernel evaluates the closer on
those alone.  So the plan of a lemma `certify` proves hands no leaf to Lean's context
(`leafPlanOf_leanLeaves_nil`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation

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
  | .variantSort => "variantSortClash"
  | .irreducible => "irreducibleClash"
  | .groupConflict => "groupConflict"
  | .atomConflict => "atomConflict"
  | .sumAtom => "sumAtomClash"
  | .last => "lastClash"

end Tamalean.Engine.Refutation

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The reflected closers, in the oracle's order**: the disjuncts of the search's leaf test
(`leafCloses`) but the three of a theory with a table of variants or a group, in its order, then
the comparison of an irreducible application's head, the sort condition on an application with a
table (`variantSort`), the criteria's patterns, and last those three: the irreducibility test
beyond heads (`irreducible`), the group conflict (`groupConflict`), the atom conflict
(`atomConflict`) and a name a sum keeps (`sumAtom`), which the cheaper closers before them leave
fewer leaves to. -/
@[expose] def closerOrder (D : CriteriaData Sig) : List NamedCloser :=
  [.syntactic, .clashEquation, .openContra, .sortedClash, .atomDistinct, .timeGuard, .order,
    .cyclic, .slotEq, .adjacent, .last, .occurs, .sortConflict, .freshTwice, .irreducibleHead,
    .variantSort] ++
    (List.range D.patterns.length).map NamedCloser.pattern ++
      [.irreducible, .groupConflict, .atomConflict, .sumAtom]

/-- A constraint about a step's facts: a node (the step's rule instance, `Constraint.node`).  No
closer reads one but the syntactic closer, which compares two nodes' rules. -/
@[expose] def stateConstraint : Constraint Sig → Bool
  | .node .. => true
  | _ => false

/-- **The constraints of a leaf a proof in Lean's context reads at most**: all but those about a
step's facts (`stateConstraint`), when the closer `c` that judged the leaf closed closes them too,
as a mask over the leaf; else (or for a leaf no closer judged closed) all of them.  The tactics
fall back to these constraints when the ones the closer needs (`leafKeep`) are not enough for
`omega` and `grind`. -/
@[expose] def leafKeepWide (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Option NamedCloser) (ctx : Ctx Sig) : List Bool :=
  let keep := ctx.map (!stateConstraint ·)
  match c with
  | some c =>
      if keep.any (!·) && c.check registry D (ctx.filter (!stateConstraint ·)) then keep
      else ctx.map fun _ => true
  | none => ctx.map fun _ => true

/-- The elements of `xs` at the positions where `stay` is `true`. -/
@[expose] def keptWhere {α : Type} (stay : List Bool) (xs : List α) : List α :=
  (xs.zip stay).filterMap fun (x, s) => if s then some x else none

/-- `mask` with every position in `drop` turned off. -/
@[expose] def maskWithout (mask : List Bool) (drop : List Nat) : List Bool :=
  mask.zipIdx.map fun (b, i) => b && !drop.contains i

/-- The sizes of the chunks `shrinkMask` tries to remove, largest first: half of `n`, a quarter,
and so on down to `1`. -/
@[expose] def chunkSizes (n : Nat) : List Nat :=
  ((List.range (Nat.log2 n + 1)).map fun k => n / 2 ^ (k + 1)).filter (· > 0) ++ [1]

/-- The positions in `ps`, in chunks of `size` consecutive ones. -/
@[expose] def chunksOf (size : Nat) (ps : List Nat) : List (List Nat) :=
  (List.range ((ps.length + size - 1) / max size 1)).map fun k => (ps.drop (k * size)).take size

/-- **The positions of `mask` that `holds` needs**, where `holds mask` is true: chunks of the kept
positions are turned off, largest chunks first, as long as `holds` stays true, and every position
alone last.  A position the result keeps cannot be turned off alone: `holds` would fail.  With
`holds` monotone, as the leaf tests are (a test that closes some constraints closes more), the
result is minimal so, and it takes about as many calls of `holds` as it keeps positions, times
the logarithm of their number. -/
@[expose] def shrinkMask (holds : List Bool → Bool) (mask : List Bool) : List Bool :=
  (chunkSizes (mask.count true)).foldl (fun mask size =>
    let kept := (mask.zipIdx.filter (·.1)).map (·.2)
    (chunksOf size kept).foldl (fun mask chunk =>
      let mask' := maskWithout mask chunk
      if holds mask' then mask' else mask) mask) mask

/-- **The constraints of a leaf the closer that closes it needs**: those of `leafKeepWide`'s that
the closer `c` that judged the leaf closed needs (`shrinkMask`), as a mask over the leaf.  A
reflected closer reads them alone (`closerPositions`), and a proof in Lean's context reads them
first.  On the Diffie–Hellman plans a leaf keeps two to eight of some seventy constraints.  A
leaf no closer judged closed keeps all of them. -/
@[expose] def leafKeep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig)
    (c : Option NamedCloser) (ctx : Ctx Sig) : List Bool :=
  let wide := leafKeepWide registry D c ctx
  match c with
  | some c => shrinkMask (fun m => c.check registry D (keptWhere m ctx)) wide
  | none => wide

/-- The positions at which `mask` is `true`, in increasing order: the constraints of a context at
them are those the mask keeps (`atPositions_maskPositions`). -/
@[expose] def maskPositions : List Bool → List Nat
  | [] => []
  | b :: mask => (if b then [0] else []) ++ (maskPositions mask).map (· + 1)

/-- **The positions a leaf hinted to the reflected closer `c` names** (`LeafHint.closer`): those
of the constraints its test needs (`leafKeep`), on which the kernel evaluates the closer
(`Ctx.atPositions`).  The closer holds of them where it holds of the leaf
(`closerPositions_holds`). -/
@[expose] def closerPositions (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (c : NamedCloser)
    (ctx : Ctx Sig) : List Nat :=
  maskPositions (leafKeep registry D (some c) ctx)

/-- **The oracle**: the hint of a leaf `ctx`, with the closer that judges it closed: the first
reflected closer that closes it, in the oracle's order (`closerOrder`), on the constraints it
needs (`closerPositions`).  `none`: the search does not judge the leaf closed. -/
@[expose] def leafHint (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option (LeafHint × NamedCloser) :=
  match (closerOrder D).find? (·.check registry D ctx) with
  | some c => some (.closer c (closerPositions registry D c ctx), c)
  | none => none

/-- **The oracle on a leaf stated without the trace's hypotheses**: `leafHint` among the closers
that are sound on every trace (`NamedCloser.anyTrace`), for `rclose` on such a leaf
(`anyTraceClosingData`).  The search does not call it. -/
@[expose] def anyTraceHint (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Option (NamedCloser × List Nat) :=
  match ((closerOrder D).filter NamedCloser.anyTrace).find? (·.check registry D ctx) with
  | some c => some (c, closerPositions registry D c ctx)
  | none => none

/-- What the conversion collects, in the plan's order: every leaf, with its hint and the closer that
judged it closed (`none`: a leaf of a plan given by hand that the search does not judge closed,
left to Lean's context). -/
structure LeafAcc (Sig : GProtocolSignature) where
  leaves : Array (Ctx Sig × LeafHint × Option NamedCloser) := #[]
  /-- The plan's reductions by kind (`reductionTag`), each with its number of nodes, in the order
  the conversion first meets them; for the statistics. -/
  kinds : List (String × Nat) := []
  /-- The `substitute` steps that follow the use of a source case at once, one after another
  (`LeafAcc.tally`); for the statistics. -/
  afterSource : Nat := 0

/-- Record the leaf `ctx`, hinted `h` and judged closed by `c`. -/
@[expose] def LeafAcc.add (acc : LeafAcc Sig) (h : LeafHint) (c : Option NamedCloser)
    (ctx : Ctx Sig) : LeafAcc Sig :=
  { acc with leaves := acc.leaves.push (ctx, h, c) }

/-- The `substitute` steps at the head of a plan, one after another. -/
def substituteRun : Plan Sig → Nat
  | .reduce (.substitute _ _ _) [p] => substituteRun p + 1
  | _ => 0

/-- **The reduction takes a source case** at `ctx`, whose supply is `next`: a `solveAction` or a
`solvePremise` whose cases are a graph source's (`graphActionCases?`, `graphPremiseCases?`), an
entry of the model's source table among them, as the plan checker takes them. -/
def usesSource (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Reduction Sig → Bool
  | .solveAction s A => (graphActionCases? registry D.graphSources next ctx s A).isSome
  | .solvePremise t l => (graphPremiseCases? registry D.graphSources next ctx t l).isSome
  | _ => false

/-- **A `solveAction` that takes the cases of a fresh name's graph source**: the first graph
source of the data that applies at the action, as the plan checker reads it
(`graphActionCases?`), has a sort condition in its goal (the entry of a fresh name). -/
def freshSourceAt? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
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
partial def freshCensus (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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

/-- **The sort of the metavariable `?m` at `ctx`**, as Tamarin marks a variable's sort: `~` fresh,
`$` public, nothing for a message.  A metavariable the context's definitions resolve to another
has that one's sort, and one they resolve to a name has the name's; the sorts are those the
smart ranking reads (`freshMetasR`, `publicVars`). -/
def sortSigil (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : TermMetaId → String :=
  let rc := readCtx ctx
  let defs := ctxDefs registry.theory rc
  let n := defs.length + 1
  let fresh := freshMetasR defs n rc
  let pubs := publicVars defs n rc
  fun m =>
    if fresh.contains m then "~" else if pubs.contains m.val then "$" else
    match resolveN defs n (.metaVar m) with
    | .metaVar m' => if fresh.contains m' then "~" else if pubs.contains m'.val then "$" else ""
    | .fresh _ => "~"
    | .const _ => "$"
    | _ => ""

/-- **A move Tamarin's simplifier makes**, which answers no goal of its ranking: one
`moveGoalView` gives no goal, and the split of a conjunction (a disjunction is a goal). -/
def simplifierMove (ctx : Ctx Sig) (r : Reduction Sig) : Bool :=
  match moveGoalView ctx r, r with
  | .other _, _ => true
  | .disjunction, .decomposeFormula φ => !(φ matches .or ..)
  | _, _ => false

/-- **A step of a plan in Tamarin's proof syntax**: `solve( g )` for a move that answers a goal
Tamarin's ranking sees (`moveGoalView`: a premise, an action, a `KU`, a `KD`, a chain, a
disjunction, an equation split), with the goal in Tamarin's syntax (`tamarinGoalText`), each
metavariable marked with its sort at `ctx` (`sortSigil`), as Tamarin prints `~x` and `$A`; the
move's kind in brackets for one Tamarin's simplifier makes (`simplifierMove`). -/
def tamarinStepText (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (r : Reduction Sig) :
    String :=
  if simplifierMove ctx r then s!"[{reductionTag r}]"
  else
    s!"solve( {tamarinGoalText (moveGoalViewWith (sortedTermView (sortSigil registry ctx)) ctx r)
      (goalSlot r)} )"

/-- The rules of the steps a case adds to the context `ctx`, as Tamarin names a case. -/
def caseRules (ctx c : Ctx Sig) : String :=
  let added := c.filterMap fun x => match x with
    | .node _ n => if ctx.contains x then none else some n.rule.name
    | _ => none
  "+".intercalate added.eraseDups

/-- The cases of `r` at `ctx`, whose supply is `next`, each with its sub-plan of `cases`, as
`leafPlanOf` pairs them: a case the syntactic closer closes (`prunedCase`) has none.  `none`
where `r` does not apply. -/
def casePlans (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (cases : List (Plan Sig)) :
    Option (List ((Supply × Ctx Sig) × Option (Plan Sig))) :=
  (checkReductionFromG registry D next ctx r).map fun ctxs =>
    (ctxs.foldl (fun (acc, ps) br =>
        if prunedCase registry br.2 then (acc.push (br, none), ps)
        else match ps with
          | p :: ps => (acc.push (br, some p), ps)
          | [] => (acc.push (br, none), []))
      ((#[] : Array ((Supply × Ctx Sig) × Option (Plan Sig))), cases)).1.toList

/-- **The plan in Tamarin's proof syntax** (`tamalean.certifyTrace`), for a comparison with a
proof Tamarin saves: `plan` at `ctx`, whose supply is `next`, walked as `leafPlanOf` walks it, one
line per step (`tamarinStepText`) and per case of a step with several, indented by depth.  A case
names the rules of the steps it adds (`caseRules`); a case the syntactic closer closes, or a
leaf, ends in `by contradiction`.  With the lines, whether the plan answers a goal Tamarin's
ranking sees.

**A split Tamarin's equation store makes.**  A split whose cases, all but at most one, close
without such a goal is printed in brackets, with the steps of the one case that has a goal in its
place, or `by contradiction` where none has: Tamarin makes it without a goal.  Its store drops a
disjunct that has no unifier with the substitution (`applyEqStore`,
`Theory/Tools/EquationStore.hs:272-281`) or that makes a term of the system not normal
(`simpMinimize` with `substCreatesNonNormalTerms`, `EquationStore.hs:544-553`,
`Theory/Constraint/Solver/Contradictions.hs:161-168`, at each equation it adds,
`Theory/Constraint/Solver/Reduction.hs:741`), applies the one left (`simpSingleton`,
`EquationStore.hs:411-417`) and removes the split's goal (`removeSolvedSplitGoals`,
`Reduction.hs:556-561`); the unifiers of an equation it adds are cases of the step that adds it
(`SplitNow`, `Reduction.hs:742-749`), no goal.  `dh.spthy`'s `forward_secrecy` splits the shared
key `'g'^(~x*~y)` into the case of an exponent `one`, which the degrees of the group close, and its
normal form: Tamarin's rule `Bob_recvAndSend` has three variants of `X^~y`, and two of them drop
once `X` is `'g'^~x`.  For the measurements only. -/
partial def tamarinTraceG (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (depth : Nat)
    (next : Supply) (ctx : Ctx Sig) : Plan Sig → List String × Bool
  | .close _ => (["".pushn ' ' (2 * depth) ++ "by contradiction"], false)
  | .reduce r cases =>
      let pad := "".pushn ' ' (2 * depth)
      let head := pad ++ tamarinStepText registry ctx r
      match casePlans registry D next ctx r cases with
      | none => ([head, pad ++ "  (does not apply)"], true)
      | some cs =>
          -- each case's steps, at this depth, and whether they answer a goal
          let subs := cs.map fun (br, p?) => p?.map (tamarinTraceG registry D depth br.1 br.2)
          let goals := subs.map fun s? => s?.any (·.2)
          let simp := simplifierMove ctx r
          if moveGoalView ctx r matches .split && goals.count true ≤ 1 then
            let kept := (subs.zip goals).findSome? fun (s?, g) => if g then s?.map (·.1) else none
            ((pad ++ s!"[{reductionTag r}]") :: kept.getD [pad ++ "by contradiction"],
              goals.any id)
          else if cs.isEmpty then ([head, pad ++ "by contradiction"], !simp)
          else
            -- the steps of a case of several are indented below its label
            let shift := if cs.length == 1 then "" else "    "
            let lines := (cs.zip subs).zipIdx.flatMap fun (((br, _), s?), i) =>
              let label := if cs.length == 1 then [] else
                [s!"{pad}  case {i + 1}/{cs.length} {caseRules ctx br.2}"]
              label ++ match s? with
                | some (ls, _) => ls.map (shift ++ ·)
                | none =>
                    if prunedCase registry br.2 then [shift ++ pad ++ "by contradiction"] else []
            (head :: lines, if simp then goals.any id else true)

/-- The lines of `tamarinTraceG`. -/
def tamarinTrace (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (depth : Nat)
    (next : Supply) (ctx : Ctx Sig) (plan : Plan Sig) : List String :=
  (tamarinTraceG registry D depth next ctx plan).1

/-- **The statistics of a reduction of the plan**, `r` at `ctx` with the sub-plans `cases`: one
more node of its kind, and, where it takes a source case (`usesSource`), the
`substitute` steps at the head of its sub-plans (`substituteRun`), which apply the case's
equations as a substitution would.  `usesSource` is computed only where there are some. -/
@[expose] def LeafAcc.tally (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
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

/-- The leaves hinted to Lean's context, in order, each with the closer that judged it closed:
those the tactics state as obligations. -/
@[expose] def LeafAcc.leanLeaves (acc : LeafAcc Sig) : List (Ctx Sig × Option NamedCloser) :=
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
the sub-plans do not match, a reduction that marks a construction node has a leaf in Lean's
context below it, which the checker rejects).  A total function, by recursion on the plan. -/
@[expose] def leafPlanOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (openLeaves : Bool) (acc : LeafAcc Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Option (LeafPlan Sig × LeafAcc Sig)
  | .close _ =>
      match leafHint registry D ctx with
      | some (h, c) => some (.leaf h, acc.add h (some c) ctx)
      | none => if openLeaves then some (.leaf .lean, acc.add .lean none ctx) else none
  | .reduce r cases => do
      let ctxs ← checkReductionFromG registry D next ctx r
      let (subs, acc) ← leafPlanOfList registry D openLeaves acc ctxs cases
      if r.marksConstruction && !LeafPlan.closesAllList subs then none
      else some (.reduce r subs, acc.tally registry D next ctx r cases)
termination_by p => (sizeOf p, 0)
/-- Companion of `leafPlanOf`: the cases of a reduction, with the sub-plans of those that are
not closed at once. -/
@[expose] def leafPlanOfList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
@[expose] def leafPlanSize : LeafPlan Sig → Nat
  | .leaf _ => 1
  | .reduce _ cases => 1 + leafPlanSizeList cases
/-- Companion of `leafPlanSize`. -/
@[expose] def leafPlanSizeList : List (LeafPlan Sig) → Nat
  | [] => 0
  | p :: ps => leafPlanSize p + leafPlanSizeList ps
end


/-- **The supply and the context `checkLeafPlanFrom` reaches a sub-plan with**: the sub-plan of
`plan` at `path`, the indices of the cases taken from its root, where `plan` is checked from the
supply `next` and the context `ctx`, each reduction on the way giving its cases as the checker does
(`checkReductionFromG`); `none` where `path` is not a position of the plan.  What a piece of the
plan the kernel checks on its own starts from. -/
partial def reachAt (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (next : Supply) (ctx : Ctx Sig) : LeafPlan Sig → List Nat → Option (Supply × Ctx Sig)
  | _, [] => some (next, ctx)
  | .leaf _, _ :: _ => none
  | .reduce r cases, i :: path => do
      let ctxs ← checkReductionFromG registry D next ctx r
      let (next', ctx') ← ctxs[i]?
      let sub ← cases[i]?
      reachAt registry D next' ctx' sub path

/-- **What the tactics get for a plan**: the plan with explicit, hinted leaves, encoded; the
leaves it closes in Lean's context, encoded, in its order, each with the closer that judged it
closed (`none`: not judged closed, a leaf of a plan given by hand), the masks of the constraints
its proof reads first (`leafKeep`) and at most (`leafKeepWide`); the reflected closers of the
other leaves; and the plan's nodes. -/
structure LeafPlanData where
  plan : Checker.LeafPlanD
  leaves : List (List Checker.ConstraintD)
  reasons : List (Option NamedCloser)
  keep : List (List Bool)
  closers : List NamedCloser
  nodes : Nat
  /-- For each leaf in Lean's context, the mask of the constraints its proof reads at most
  (`leafKeepWide`), which contains `keep`'s: the tactics prove the leaf from these when `keep`'s
  are not enough.  Empty, as for a plan built by hand: `keep`'s alone. -/
  keepWide : List (List Bool) := []
  /-- The number of leaves the tactics proved only from the constraints of `keepWide` (set by
  the tactics, for the statistics). -/
  provedWide : Nat := 0
  /-- The plan's reductions by kind, each with its number of nodes (`LeafAcc.kinds`). -/
  kinds : List (String × Nat) := []
  /-- The `substitute` steps that follow a source case at once (`LeafAcc.afterSource`). -/
  afterSource : Nat := 0
  /-- The plan nodes below the cases of a fresh name's graph source, and, of those, the nodes of
  its sub-plans that start with `freshUnique` (`freshCensus`), computed only where they are read;
  for the statistics. -/
  freshNodes : Thunk (Nat × Nat) := Thunk.pure (0, 0)
  /-- The plan in Tamarin's proof syntax (`tamarinTrace`), computed only where it is read; for the
  comparisons with Tamarin's proofs. -/
  trace : Thunk (List String) := Thunk.pure []
  /-- The supply and the context, encoded, that `checkLeafPlanFrom` reaches the sub-plan at each
  of the positions asked with (`reachAt`), in their order; `none` where a position is
  not one of the plan's, or a context does not encode.  Where the tactics cut the plan into
  pieces for the kernel (`tamalean.kernelPieceNodes`). -/
  reach : List (List Nat) → Option (List (Supply × List Checker.ConstraintD)) := fun _ => none
  deriving Inhabited

/-- `leafPlanOf` from the empty record and the context's ceilings, the supply `checkLeafPlan`
starts from, encoded; or why it cannot be. -/
@[expose] def leafPlanData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
          .ok { plan := d, leaves := ls, reasons := lean.map (·.2)
                keep := lean.map fun (c, r) => leafKeep registry D r c
                keepWide := lean.map fun (c, r) => leafKeepWide registry D r c
                closers := acc.leaves.toList.filterMap fun (_, h, _) => match h with
                  | .closer c _ => some c
                  | .lean => none
                nodes := leafPlanSize lp
                kinds := acc.kinds, afterSource := acc.afterSource
                freshNodes := Thunk.mk fun _ =>
                  let (_, u, m) := freshCensus registry D false (Supply.ofCtx ctx) ctx plan
                  (u, m)
                trace := Thunk.mk fun _ => tamarinTrace registry D 0 (Supply.ofCtx ctx) ctx plan
                reach := fun paths => paths.mapM fun path => do
                  let (next, c) ← reachAt registry D (Supply.ofCtx ctx) ctx lp path
                  let e ← Checker.encodeCtx registry c
                  some (next, e) }
      | _, _ => .error "the plan with explicit leaves could not be encoded"

/-- The plan that closes the leaf `ctx` at once, if there is one (`closingPlan?`), with explicit
leaves (`leafPlanData`): what `close_suffix` and `saturate` ask. -/
@[expose] def closingPlanData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Except String (Option LeafPlanData) :=
  match closingPlan? registry D (Supply.ofCtx ctx) ctx with
  | none => .ok none
  | some p =>
      match leafPlanData registry D ctx p with
      | .ok d => .ok (some d)
      | .error e => .error s!"the closing plan: {e}"

/-- **The plan that closes a leaf stated without the trace's hypotheses at once**, if there is
one: a plan of one leaf, hinted to the closer `anyTraceHint` picks on the constraints it needs,
as `leafPlanData` gives that plan.  `none`: no closer that is sound on every trace closes it.
What `rclose` asks on such a leaf, in the type of `closingPlanData`'s answer. -/
@[expose] def anyTraceClosingData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) : Except String (Option LeafPlanData) :=
  .ok ((anyTraceHint registry D ctx).map fun (c, keep) =>
    { plan := .leaf (.closer c keep), leaves := [], reasons := [], keep := [], closers := [c]
      nodes := 1 })

/-- Every leaf of `leafPlanOf`'s plan, in its order, with its hint and the closer that judged it
closed: the part of it the closer reads (`leafKeep`), encoded; or why there are none.  For the
tests of the oracle (`Test/Tactics/GrindLeaves.lean`). -/
def leafPlanLeaves (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (fuel : Nat) (ctx : Ctx Sig) :
    Except String (List (List Checker.ConstraintD × LeafHint × NamedCloser)) :=
  match synthPlanE registry D fuel ctx with
  | .error _ => .error "the search fails"
  | .ok plan =>
      match leafPlanOf registry D false {} (Supply.ofCtx ctx) ctx plan with
      | none => .error "the plan could not be given an explicit leaf for every case"
      | some (_, acc) =>
          match acc.leaves.toList.mapM fun (c, h, r) =>
              let part := (c.zip (leafKeep registry D r c)).filterMap fun (x, k) =>
                if k then some x else none
              (Checker.encodeCtx registry part).map fun d => (d, h, r.getD .syntactic)
            with
          | some ls => .ok ls
          | none => .error "a leaf could not be encoded"

end Tamalean.Engine.Refutation.Search
