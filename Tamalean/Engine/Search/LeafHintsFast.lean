module

public import Tamalean.Engine.Search.LeafHints
public import Tamalean.Engine.Search.LeafIndex

/-!
# The leaf hints, computed with less work (untrusted, the same hints)

`leafPlanOf` hints each leaf with the first closer in the oracle's order that closes it
(`leafHint`) and the positions it needs (`closerPositions`, `shrinkMask`).  Two parts of that
repeat work whose result they could share:

* each closer tried computes the leaf's expansion (`Ctx.expand`) and its source view again
  (`NamedCloser.check`); here they are computed once per leaf (`checkPre`, `leafHintFast`);
* `shrinkMask` turns off a chunk of positions with `maskWithout`, which asks of every position
  whether it is in the chunk, a time per position the chunk's length; the chunks are increasing
  runs of positions, so one merge does it (`maskWithoutSorted`).

The hints are the same (`checkPre` is `NamedCloser.check` with the expansion and the source view
given, `maskWithoutSorted` is `maskWithout` on an increasing chunk); nothing here needs a proof,
as the kernel checks the hints.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **`NamedCloser.check`, with the context's expansion `e` and source view `sv` given.** -/
def checkPre (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx e sv : Ctx Sig) : NamedCloser → Bool
  | .syntactic =>
      checkCloserF registry.theory.freshSafe sv .contra registry.theory.constructorStructural
  | .clashEquation => clashEquation registry e
  | .openContra => openContra registry e
  | .sortedClash => sortedClash registry e
  | .atomDistinct => atomDistinctClash registry e
  | .timeGuard => timeGuardClash registry e
  | .order => orderClash e
  | .cyclic => cyclicOrder e
  | .slotEq => slotEqClash e
  | .adjacent => adjacentClash e
  | .occurs => occursClash registry e
  | .sortConflict => sortConflict registry e
  | .freshTwice => freshTwiceClash registry ctx
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p (LeafView.of ctx) ctx
      | none => false
  | .irreducibleHead => irreducibleHead registry e
  | .variantSort => variantSortClash registry e
  | .irreducible => irreducibleClash registry e
  | .groupConflict => groupConflict registry e
  | .atomConflict => atomConflict registry e
  | .last => lastClash sv

/-! ### The closers that read the definitions, given them

`sortedClash`, `atomDistinctClash`, `sortConflict`, `occursClash`, `timeGuardClash` and
`openContra` each compute the definitions of the context they are given (`ctxDefs`); the oracle
runs them in turn on one leaf's expansion.  Here each is its own body with the definitions given,
computed once per leaf (`checkPreD`): the same Booleans. -/

/-- `sortedClash`, the definitions `defs` of `ctx` given. -/
def sortedClashD (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (ctx : Ctx Sig) :
    Bool :=
  sortedClashWith T defs (defs.length + 1) (closeUnderDefs defs (defs.length + 1) (atomMetas ctx))
    (sortConds ctx) (ctxEqPairs T ctx)

/-- `atomDistinctClash`, the definitions `defs` of `ctx` given. -/
def atomDistinctClashD (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (ctx : Ctx Sig) : Bool :=
  let n := defs.length + 1
  let neqs := negEqs ctx
  let fresh := freshMetasR defs n ctx
  ((ctxEqPairs T ctx).any fun ab => distinctClash T defs n fresh neqs ab.1 ab.2)
    || (sortConds ctx).any (openSortClash T defs n fresh neqs)

/-- `sortConflict`, the definitions `defs` of `ctx` given. -/
def sortConflictD (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (ctx : Ctx Sig) :
    Bool :=
  let n := defs.length + 1
  let fresh := ctx.filterMap fun c => match c with
    | .termCondition (.isFresh p) => some (resolveN defs n p)
    | _ => none
  (!fresh.isEmpty && ctx.any fun c => match c with
    | .termCondition (.isConst p) => fresh.contains (resolveN defs n p)
    | _ => false)
  || ctx.any fun c => match c with
    | .termCondition cond =>
        let q := resolveN defs n (condPattern cond)
        q.metas.isEmpty &&
          match cond, T.normTerm (q.eval fun _ => .const "") with
          | .isFresh _, .const _ | .isConst _, .fresh _ => true
          | _, _ => false
    | _ => false

/-- `occursClash`, the definitions of `ctx` given (`defs`, computed only where read). -/
def occursClashD (T : GTheory Sig) (defs : Thunk (List (TermMetaId × Sig.GTermPattern)))
    (ctx : Ctx Sig) : Bool :=
  let pairs := (ctxEqPairs T ctx).filter fun p => match p with
    | (.metaVar _, _) | (_, .metaVar _) => true
    | _ => false
  !pairs.isEmpty &&
    let defs := defs.get
    let irrs := (irreducibleApps ctx).map (resolveN defs (defs.length + 1))
    pairs.any fun p =>
      occursPairIn T.argwise irrs (resolveN defs (defs.length + 1) p.1)
        (resolveN defs (defs.length + 1) p.2)

/-- `timeGuardClash`, the definitions of `ctx` given (`defs`, computed only where read). -/
def timeGuardClashD (T : GTheory Sig) (defs : Thunk (List (TermMetaId × Sig.GTermPattern)))
    (ctx : Ctx Sig) : Bool :=
  let guards := timeGuards ctx
  !guards.isEmpty &&
    let obs := obsActions ctx
    (guards.any fun g => obs.any fun o => sameHead o.1 g.1) &&
      let defs := defs.get
      guards.any fun g => obs.any fun o =>
        sameHead o.1 g.1 && before ctx o.2 g.2
          && actOpenEq T defs (defs.length + 1) o.1 g.1

/-- `openContra`, the definitions of `ctx` given (`defs`, computed only where read). -/
def openContraD (T : GTheory Sig) (defs : Thunk (List (TermMetaId × Sig.GTermPattern)))
    (ctx : Ctx Sig) : Bool :=
  let obs := obsActions ctx
  let univ := univNegActions ctx
  let negs := negActions ctx
  let neqs := negEqs ctx
  openCandidates (sameSlot ctx) obs univ negs neqs &&
    let defs := defs.get
    openContraWith T defs (defs.length + 1) (sameSlot ctx) obs univ negs neqs

/-- **`checkPre`, the definitions of the expansion given** (`defs`, computed at most once per leaf,
where a closer reads them), and the leaf's view for the criteria's patterns (`view`, built once
per leaf, as `LeafIndex.view`, which is `LeafView.of`'s, `LeafIndex.view_build`, looked up): the
same Booleans. -/
def checkPreD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx e sv : Ctx Sig)
    (defs : Thunk (List (TermMetaId × Sig.GTermPattern))) (view : Thunk (LeafView Sig)) :
    NamedCloser → Bool
  | .sortedClash => sortedClashD registry.theory defs.get e
  | .atomDistinct => atomDistinctClashD registry.theory defs.get e
  | .sortConflict => sortConflictD registry.theory defs.get e
  | .occurs => occursClashD registry.theory defs e
  | .timeGuard => timeGuardClashD registry.theory defs e
  | .openContra => openContraD registry.theory defs e
  | .pattern k =>
      match D.patterns[k]? with
      | some p => p view.get ctx
      | none => false
  | c => checkPre registry D ctx e sv c

/-- **`maskWithout` for an increasing `drop`**: one merge of the mask with the positions. -/
def maskWithoutSorted (mask : List Bool) (drop : List Nat) : List Bool :=
  go mask drop 0
where
  go : List Bool → List Nat → Nat → List Bool
    | [], _, _ => []
    | bs, [], _ => bs
    | b :: bs, d :: ds, i =>
        if d < i then go (b :: bs) ds i
        else if d == i then false :: go bs ds (i + 1)
        else b :: go bs (d :: ds) (i + 1)

/-- **`shrinkMask`, with `maskWithoutSorted`**: the same trials, in the same order. -/
def shrinkMaskFast (holds : List Bool → Bool) (mask : List Bool) : List Bool :=
  (chunkSizes (mask.count true)).foldl (fun mask size =>
    let kept := (mask.zipIdx.filter (·.1)).map (·.2)
    (chunksOf size kept).foldl (fun mask chunk =>
      let mask' := maskWithoutSorted mask chunk
      if holds mask' then mask' else mask) mask) mask

/-- **`shrinkMask` on an array**, the test given the chunk turned off too: the same chunks, tried
in the same order, so the same mask where `holds chunk m` is `holds m`. -/
def shrinkMaskArr (holds : Array Nat → Array Bool → Bool) (mask : Array Bool) : Array Bool :=
  (chunkSizes (mask.foldl (fun n b => if b then n + 1 else n) 0)).foldl (fun mask size =>
    let kept := (Array.range mask.size).filter (mask[·]!)
    (List.range ((kept.size + size - 1) / max size 1)).foldl (fun mask k =>
      let chunk := kept.extract (k * size) (k * size + size)
      let mask' := chunk.foldl (fun m i => m.set! i false) mask
      if holds chunk mask' then mask' else mask) mask) mask

/-- The equations a constraint gives the context's definitions (`ctxEqPairs`, one constraint). -/
def eqPairsOf (T : GTheory Sig) : Constraint Sig → List (Sig.GTermPattern × Sig.GTermPattern)
  | .formula (.atom true (.mEq a b)) => alignArgwise T.argwise alignDepth a b
  | _ => []

/-- **What `freshTwiceClash` can read of a leaf, read once**: by position, the nodes that take a
fresh name, with their rule's name and the names they take (`nodes`); the equations whose
metavariables are connected, through the leaf's equations, to a metavariable of a name a node
takes, and the sort conditions of such metavariables (`defs`), in the leaf's order; which positions
those are (`reads`).

A definition of a metavariable depends only on the equations and sorts of the metavariables it is
connected to (`addDef`: its orientation reads whether the other side is defined, its cycle check
the definitions of the right-hand side's metavariables), and a term after the definitions only on
the definitions of its own metavariables; so on any part of the leaf the closer gives what it gives
on the constraints of that part this keeps (`resolveN`'s rounds, more than the definitions it
substitutes, reach the same fixed point).  Rules are compared by name: one registry names each rule
once. -/
structure FreshTwiceLeaf (Sig : GProtocolSignature) where
  nodes : Array (Nat × String × List Sig.GTermPattern)
  defs : Array (Nat × Constraint Sig)
  reads : Array Bool

/-- `FreshTwiceLeaf` of a leaf. -/
def FreshTwiceLeaf.of (T : GTheory Sig) (ctx : Ctx Sig) : FreshTwiceLeaf Sig :=
  let arr := ctx.toArray
  let nodes : Array (Nat × String × List Sig.GTermPattern) := arr.zipIdx.filterMap fun (c, i) =>
    match c with
    | .node _ n => let ts := n.freshTaken; if ts.isEmpty then none else some (i, n.rule.rule.name, ts)
    | _ => none
  let seeds : Std.HashSet Nat := nodes.foldl (fun s (_, _, ts) =>
    ts.foldl (fun s t => t.metas.foldl (fun s x => s.insert x.val) s) s) {}
  -- each equation's metavariables, by position (`eqPairsOf` once per constraint)
  let eqAt : Array (Nat × List TermMetaId) := arr.zipIdx.filterMap fun (c, i) =>
    match eqPairsOf T c with
    | [] => none
    | ps => some (i, ps.flatMap fun (l, r) => l.metas ++ r.metas)
  let eqs : Array (List TermMetaId) := eqAt.map (·.2)
  -- the metavariables connected to the names taken, through the equations
  let vars := grow eqs seeds (eqs.size + 1)
  let connected : Array Bool := eqAt.foldl (fun a (i, ms) =>
    if ms.any (vars.contains ·.val) then a.set! i true else a) (Array.replicate arr.size false)
  let defs : Array (Nat × Constraint Sig) := arr.zipIdx.filterMap fun (c, i) => match c with
    | .node _ _ => none
    | .termCondition (.isFresh (.metaVar m)) | .termCondition (.isConst (.metaVar m)) =>
        if vars.contains m.val then some (i, c) else none
    | c => if connected[i]! then some (i, c) else none
  let reads := (defs.foldl (fun a (i, _) => a.set! i true)
    (nodes.foldl (fun a (i, _, _) => a.set! i true) (Array.replicate arr.size false)))
  { nodes, defs, reads }
where
  /-- Add the metavariables of every equation that names one already in, for `fuel` rounds or
  until a round adds none. -/
  grow (eqs : Array (List TermMetaId)) (vars : Std.HashSet Nat) : Nat → Std.HashSet Nat
    | 0 => vars
    | fuel + 1 =>
        let (vars', added) := eqs.foldl (fun (s, added) ms =>
          if ms.any (s.contains ·.val) && ms.any (!s.contains ·.val) then
            (ms.foldl (fun s x => s.insert x.val) s, true)
          else (s, added)) (vars, false)
        if added then grow eqs vars' fuel else vars'

/-- **`freshTwiceClash` on the constraints of the leaf a mask keeps**, from what it can read
(`FreshTwiceLeaf`): the definitions of the kept equations and sorts, the kept nodes' names after
them, compared.  The same Boolean. -/
def FreshTwiceLeaf.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (T : GTheory Sig) (v : FreshTwiceLeaf Sig) (keep : Array Bool) : Bool :=
  let kept := v.nodes.filter fun (i, _, _) => keep[i]!
  E.frFromFresh && (kept.size ≥ 2 || kept.any fun (_, _, ts) => 2 ≤ ts.length) &&
    let defs := ctxDefs T (v.defs.foldr (fun (i, c) acc => if keep[i]! then c :: acc else acc) [])
    let k := defs.length + 1
    let names := kept.map fun (_, r, ts) => (r, ts.map (resolveN defs k))
    names.any (fun (_, ts) => 2 ≤ ts.length && !decide ts.Nodup) || pairsClash names.toList
where
  /-- Two of different rules with a name in common. -/
  pairsClash : List (String × List Sig.GTermPattern) → Bool
    | [] => false
    | (r, ts) :: rest => rest.any (fun (r', ts') => r' != r && ts.any (ts'.contains ·)) ||
        pairsClash rest

/-- `closerPositions`, with `shrinkMaskFast`; for `freshTwice` on an array (`shrinkMaskArr`), each
test on what the closer can read (`FreshTwiceLeaf.holds`), and a chunk of none of that turned off
without a test (the mask without it keeps what the closer reads of the mask, of which it holds):
the same tests' answers, so the same positions. -/
def closerPositionsFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (c : NamedCloser) (ctx : Ctx Sig)
    (ft : Thunk (FreshTwiceLeaf Sig) := Thunk.mk fun _ => FreshTwiceLeaf.of registry.theory ctx) :
    List Nat :=
  let wide := leafKeepWide registry D (some c) ctx
  match c with
  | .freshTwice =>
      let v := ft.get
      maskPositions (shrinkMaskArr (fun chunk m =>
        !chunk.any (v.reads[·]!) || v.holds (registry := registry) registry.theory m)
        wide.toArray).toList
  | .atomDistinct =>
      -- the closer reads the expansion's equations, negated equations and sort conditions, which
      -- are the leaf's own: on the kept ones alone, in order, it gives what it gives on the
      -- expansion of what the mask keeps
      let reads : Array (Option (Constraint Sig)) := ctx.toArray.map fun c => match c with
        | .formula (.atom _ (.mEq _ _)) | .termCondition _ => some c
        | _ => none
      maskPositions (shrinkMaskArr (fun chunk m =>
        !chunk.any (reads[·]!.isSome) ||
          atomDistinctClash registry ((Array.range reads.size).foldr (fun i acc =>
            if m[i]! then match reads[i]! with
              | some c => c :: acc
              | none => acc
            else acc) []))
        wide.toArray).toList
  | c => maskPositions (shrinkMaskFast (fun m => c.check registry D (keptWhere m ctx)) wide)

/-- **`leafHint`, with the expansion and the source view computed once.**  `unpruned`: the leaf is
a case the search did not prune, so the syntactic closer, the first of the oracle's order, is known
not to close it (`prunedCase`), and is not run again.  What `freshTwice` reads of the leaf
(`FreshTwiceLeaf`) is read only where it closes the leaf, for its positions. -/
def leafHintFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (unpruned : Bool := false) :
    Option (LeafHint × NamedCloser) :=
  let e := ctx.expand
  let sv := if ctx.any Constraint.isNode then e ++ ctx.filter Constraint.isNode else ctx
  let order := if unpruned then
      .freshTwice :: (closerOrder D).filter fun c => c != .syntactic && c != .freshTwice
    else closerOrder D
  let defs := Thunk.mk fun _ => ctxDefs registry.theory e
  let view := Thunk.mk fun _ => (LeafIndex.build ctx).view
  let ft := Thunk.mk fun _ => FreshTwiceLeaf.of registry.theory ctx
  match order.find? (checkPreD registry D ctx e sv defs view) with
  | some c => some (.closer c (closerPositionsFast registry D c ctx ft), c)
  | none => none

mutual
/-- `leafPlanOf`, each leaf hinted by `leafHintFast`. -/
partial def leafPlanOfFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (openLeaves : Bool) (acc : LeafAcc Sig) (next : Supply)
    (ctx : Ctx Sig) : Plan Sig → Option (LeafPlan Sig × LeafAcc Sig)
  | .close _ =>
      match leafHintFast registry D ctx with
      | some (h, c) => some (.leaf h, acc.add h (some c) ctx)
      | none => if openLeaves then some (.leaf .lean, acc.add .lean none ctx) else none
  | .reduce r cases => do
      let ctxs ← checkReductionFromG registry D next ctx r
      let (subs, acc) ← leafPlanOfListFast registry D openLeaves acc ctxs cases
      if r.marksConstruction && !LeafPlan.closesAllList subs then none
      else some (.reduce r subs, acc.tally registry D next ctx r cases)
/-- Companion of `leafPlanOfFast`. -/
partial def leafPlanOfListFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (openLeaves : Bool)
    (acc : LeafAcc Sig) : List (Supply × Ctx Sig) → List (Plan Sig) →
      Option (List (LeafPlan Sig) × LeafAcc Sig)
  | [], [] => some ([], acc)
  | [], _ :: _ => none
  | br :: brs, cases =>
      if prunedCase registry br.2 then do
        let (h, c) ← leafHintFast registry D br.2
        let (subs, acc) ← leafPlanOfListFast registry D openLeaves (acc.add h (some c) br.2) brs
          cases
        some (.leaf h :: subs, acc)
      else
        match cases with
        | [] => none
        | p :: ps => do
            let (sub, acc) ← leafPlanOfFast registry D openLeaves acc br.1 br.2 p
            let (subs, acc) ← leafPlanOfListFast registry D openLeaves acc brs ps
            some (sub :: subs, acc)
end

/-- **`leafPlanData`, with `leafPlanOfFast`**: the same answer, for a plan whose leaves the search
closes (no leaf in Lean's context). -/
def leafPlanDataFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) : Except String LeafPlanData :=
  match leafPlanOfFast registry D false {} (Supply.ofCtx ctx) ctx plan with
  | none => .error "the plan could not be given an explicit leaf for every case"
  | some (lp, acc) =>
      if !acc.leanLeaves.isEmpty then leafPlanData registry D ctx plan else
      match Checker.encodeLeafPlan registry lp with
      | some d =>
          .ok { plan := d, leaves := [], reasons := [], keep := [], keepWide := []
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
      | none => .error "the plan with explicit leaves could not be encoded"

end Tamalean.Engine.Refutation.Search
