module

public import Tamalean.Engine.Search.FramePieces
public import Tamalean.Engine.Search.SettleWith
public import Tamalean.Engine.Search.LeafHintsFast
public import Tamalean.Engine.Search.SliceHandOff
public import Tamalean.Engine.Search.FramedGuard

/-!
# Settling by the read trace: the found plan sliced while its frame is computed

Untrusted compiled code, for the check mode `"framed"`.  `chooseFrom` (`FramePieces.lean`) walks a
plan from the leaves up and knows, at each reduction, which constraints of each case the plan
below **needs**: those a reduction or a closer below reads, traced back through the cases.  A
step with one case none of whose needed constraints is one the step wrote (each is the very
constraint of the step's own context, `CaseInfo.aligned`), and that leaves the supply as it was,
is needed by nobody: the plan below checks with the same frame without it, each reduction run on
the same constraints with the same supply.  `sliceFrom` is `chooseFrom` that leaves such a step
out as it goes up: the frame of the plan below is read against the step's context instead
(`remapChoice`), and the step's own reads are never computed.

So one walk of the found plan settles it and frames it: `slicePieces` gives the sliced plan with
the pieces `framePieces` would give for it.  The plain checker need not accept the sliced plan
(a substitution left out leaves the context spelled with `?x` where the plan below is spelled with
`t`, but nothing below reads those constraints); `checkFramedFrom`, which the kernel runs, does,
and compiled code runs it on every piece before the tactic builds a term (`slicePiecesData`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The counts of a slice. -/
structure SliceStats where
  /-- Steps left out, by kind. -/
  dropped : Array (String × Nat) := #[]
  /-- Substitutions left out with the steps below that read what they wrote respelled
  (`respellBelow`), and the steps and leaves run again for them. -/
  respelled : Nat := 0
  reruns : Nat := 0
  /-- Of those, the substitutions whose equation a respelled reader reads. -/
  respelledEq : Nat := 0
  /-- Substitutions whose readers below could not be respelled, and why, by reason. -/
  respellKept : Nat := 0
  respellWhy : Array (String × Nat) := #[]
  /-- Steps with one case kept, by kind. -/
  keptOne : Array (String × Nat) := #[]
  /-- Steps with one case whose case adds nothing needed, kept since they move the supply. -/
  supplyKept : Array (String × Nat) := #[]
  /-- Steps with one case whose case adds nothing needed, left out, the supply raised in their
  place (`Frame.bump`). -/
  bumped : Array (String × Nat) := #[]
  /-- Steps with several cases replaced by a case that needs nothing the step adds, and the nodes
  of their other cases. -/
  splitsDropped : Array (String × Nat) := #[]
  splitNodes : Nat := 0
  /-- Steps with several cases, one of which needs nothing the step adds, and the nodes of the
  other cases (counted only). -/
  multiFree : Nat := 0
  multiFreeNodes : Nat := 0
  /-- Of those, the splits whose free case has the step's own supply, and their other nodes. -/
  multiSame : Nat := 0
  multiSameNodes : Nat := 0
  /-- Nodes of the plan as found, and of the slice. -/
  nodesIn : Nat := 0
  deriving Inhabited, Repr

/-- `a` with one more of `k`. -/
def bumpCount (a : Array (String × Nat)) (k : String) : Array (String × Nat) :=
  match a.findIdx? (·.1 == k) with
  | some i => a.modify i fun (k, n) => (k, n + 1)
  | none => a.push (k, 1)

/-- The counts, as one line. -/
def SliceStats.render (s : SliceStats) : String :=
  let r := fun (a : Array (String × Nat)) =>
    let a := a.qsort fun x y => x.2 > y.2
    s!"{a.foldl (· + ·.2) 0} {a.toList.map fun (k, n) => s!"{k}:{n}"}"
  s!"dropped {r s.dropped}; substitutions dropped with their readers respelled {s.respelled} \
    ({s.respelledEq} reading the equation) \
    ({s.reruns} steps and leaves run again), kept {s.respellKept} {r s.respellWhy}; \
    dropped with the supply raised {r s.bumped}; splits replaced by a \
    free case {r s.splitsDropped} ({s.splitNodes} nodes); one-case kept {r s.keptOne}; kept for \
    the supply {r s.supplyKept}; \
    {s.multiFree} splits with a free case ({s.multiFreeNodes} nodes in their other cases), \
    {s.multiSame} of them with the step's supply ({s.multiSameNodes} nodes)"

/-- A choice read against the context of a step left out above it: an index `k` of the step's
case is the index `al[k]` of the step's context; a constraint the step wrote (`none`) is read by
nobody below, and is given a level no constraint has. -/
def remapChoice (al : Array (Option Nat)) : Choice Sig → Choice Sig
  | .lean => .lean
  | .bump next sub => .bump next (remapChoice al sub)
  | .close idxs => .close (idxs.map fun k => (al[k]!).getD 0)
  | .reduce idxs whole cases run =>
      .reduce (idxs.map fun k => (al[k]!).getD 0) whole (cases.map fun c =>
        let .mk next ctx front src needed cut nodes sub := c
        .mk next ctx front (src.map fun (old, j) =>
          if old then match al[j]! with
            | some p => (true, p)
            | none => (false, noLevel)
          else (old, j)) needed cut nodes sub) run

/-! ### A substitution left out, its readers respelled

The search substitutes a definition `?x = t` as soon as the context has it, and the steps below
name what they are about with `t`; so the plan below reads constraints the substitution wrote,
and the slice above would keep it.  Default settling leaves such a substitution out where the
plan below checks without it, each step the context then refuses spelled with `?x` for `t` again
(`respellReduction`, `respell`).  Here the same is done inside the read trace: only the steps and
leaves that read, through the plan below, what the substitution wrote are run again, on the
constraints as they are without it; every other step reads what it read and writes what it
wrote.  `respellBelow` simulates the framed checker on the constraints the plan below needs: a
constraint whose value changes is *respelled* (`taint`, by index in the real context of its
node); a step that reads one is run again on the respelled constraints, as it is and else
respelled, and must give as many cases with the same supplies, each putting as many constraints
in front; a leaf that reads one must still close.  What its cases put in front is compared with
what they put before, and the constraints that differ are respelled below. -/

/-- Whether `?x` occurs in the pattern, without listing its metavariables: `p.metas.contains x`. -/
partial def patHasMeta (x : TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar y => y == x
  | .fresh _ | .const _ => false
  | .func _ args => args.any (patHasMeta x)

/-- **`Constraint.mentions`, a node's instance and an irreducibility read without listing their
metavariables** (`patHasMeta`): the same Boolean, without the lists `metas` builds, which the
slice asks of every constraint of a context for each substitution it reads or leaves out. -/
def mentionsFast (x : TermMetaId) : Constraint Sig → Bool
  | .node _ n => n.inst.any (patHasMeta x)
  | .irreducible p | .irreducibleAC p => patHasMeta x p
  | c => c.mentions x

/-- **Whether a substitution can rewrite `c` into `w`**: a substitution of a term metavariable
rewrites a node into a node at the same slot of the same rule, and nothing else into a node. -/
def sameShape (c w : Constraint Sig) : Bool :=
  match c, w with
  | .node s n, .node s' n' => s == s' && n.rule.rule.name == n'.rule.rule.name
  | .node .., _ | _, .node .. => false
  | _, _ => true

/-- For each constraint `w` of `written`, an index of `ctx` whose constraint mentions `?x` and
which `substitute x t` rewrites into `w` (`Constraint.substituteMentioned`); `none` where one has
none. -/
def substOrigins (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (ctx : Ctx Sig)
    (written : Array (Constraint Sig)) : Option (Array Nat) :=
  let cands := (ctx.zipIdx.filterMap fun (c, i) =>
    if mentionsFast x c then some (i, c) else none).toArray
  -- the oldest candidate that the substitution rewrites into `w`, rewritten only where it can be
  -- (`sameShape`)
  written.mapM fun w =>
    (cands.findRev? fun (_, c) => sameShape c w && c.substituteMentioned T x t == w).map (·.1)

/-- The constraints `idxs` of a real context, those respelled (`taint`) as respelled. -/
def readRespelled (rctx : Array (Constraint Sig)) (taint : Std.HashMap Nat (Constraint Sig))
    (idxs : Array Nat) : Ctx Sig :=
  idxs.toList.map fun i => taint.getD i rctx[i]!

/-- **The plan below a substitution `substitute x t` left out, its readers respelled**: the
choices and the plan of a node whose real context is `rctx` and whose supply is `next`, where the
constraints `taint` (by index) are respelled; with the count of steps and leaves run again, and
whether the plan below reads the substitution's equation `E` (`ext`: its index in `rctx`, one past
its end where `rctx` does not have it).  A reader that reads a respelled constraint is run on what
it read, respelled, and else on that and `E`, from which a reader resolves `?x` where the steps
below are spelled with `t`: the equation is then read, and the contexts on the way down to it
have it at their end (`ChoiceCase` with one more constraint, which comes from the one above).
An error, the reason, where a reader cannot be respelled (the substitution is then kept). -/
partial def respellBelow (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (next : Supply) (rctx : Array (Constraint Sig)) (taint : Std.HashMap Nat (Constraint Sig))
    (ext : Option (Nat × Constraint Sig)) (reruns : Nat) :
    Choice Sig → LeafPlan Sig → Except String (Choice Sig × LeafPlan Sig × Nat × Bool)
  | .lean, _ => throw "a leaf left to Lean"
  | .bump n sub, p => do
      let (sub', p', k, u) ← respellBelow registry D x t n rctx taint ext reruns sub p
      pure (.bump n sub', p', k, u)
  | .close idxs, .leaf (.closer c keep) =>
      if idxs.any taint.contains then
        let S := readRespelled rctx taint idxs
        if c.check registry D S then
          pure (.close idxs, .leaf (.closer c keep), reruns + 1, false)
        else match ext with
          | some (e, E) =>
              if c.check registry D (S ++ [E]) then
                pure (.close (idxs.push e), .leaf (.closer c keep), reruns + 1, true)
              else throw s!"closer {(repr c).pretty}"
          | none => throw s!"closer {(repr c).pretty}"
      else pure (.close idxs, .leaf (.closer c keep), reruns, false)
  | .reduce idxs whole cases run₀, .reduce r ps => do
      unless cases.length == ps.length do throw "shape"
      -- the step run again where it reads a respelled constraint: as it is, else respelled; on
      -- what it read, else with the equation too
      let (idxs', r', fronts, reruns, usedHere) ← if idxs.any taint.contains then do
          let S := readRespelled rctx taint idxs
          let r₁ := respellReduction x t r
          -- the step as it is and respelled, each run on `S` and on `S` with the equation
          -- the step as the walk ran it is run with the walk's staging (`Staged.run`: what
          -- `checkReductionFromG` gives on every context), whose cases' fronts it computed
          let st := Staged.of registry D next S r
          let st₁ := Staged.of registry D next S r₁
          let attempt := fun (S : Ctx Sig) (r'' : Reduction Sig) => do
            let n := S.length
            let cs ← if r'' == run₀.1 && next == run₀.2.1 then run₀.2.2 S
              else (if r'' == r then st else st₁).run registry D next S
            unless cs.length == cases.length do none
            let fr : List (Ctx Sig) := cs.map fun (c : Supply × Ctx Sig) =>
              if whole then c.2 else c.2.take (c.2.length - n)
            let same := (cases.zip (cs.zip fr)).all
              fun ((cc : ChoiceCase Sig), (c : Supply × Ctx Sig), (f : Ctx Sig)) => match cc with
              | .mk cn _ front _ _ _ _ _ => cn == c.1 && f.length == front
            unless same do none
            some (r'', some (fr.toArray.map List.toArray))
          let on := fun (S : Ctx Sig) =>
            (attempt S r).orElse fun _ => if r₁ == r then none else attempt S r₁
          match on S with
          | some (r', fr) => pure (idxs, r', fr, reruns + 1, false)
          | none => match ext with
            | some (e, E) => match on (S ++ [E]) with
                | some (r', fr) => pure (idxs.push e, r', fr, reruns + 1, true)
                | none => throw s!"step {reductionTag r}"
            | none => throw s!"step {reductionTag r}"
        else pure (idxs, r, none, reruns, false)
      -- below a substitution kept, `t` is spelled with it too (`respell`)
      let t' := match r' with
        | .substitute y u _ => t.subst (substAt y u)
        | _ => t
      let rec go (i : Nat) (k : Nat) (used : Bool) : List (ChoiceCase Sig) → List (LeafPlan Sig) →
          Except String (List (ChoiceCase Sig) × List (LeafPlan Sig) × Nat × Bool)
        | cc :: ccs, p :: ps => do
            let .mk cn cctx front src needed cut nodes csub := cc
            let carr := cctx.toArray
            let ct : Std.HashMap Nat (Constraint Sig) := needed.foldl (fun m kk =>
                match src[kk]! with
                | (true, q) => match taint[q]? with
                    | some v => m.insert kk v
                    | none => m
                | (false, j) => match fronts with
                    | some fr => match fr[i]![j]? with
                        | some v => if v == carr[kk]! then m else m.insert kk v
                        | none => m
                    | none => m) {}
            -- the equation in the case: where it comes from the node's, else at its end; in a
            -- case that puts `front` constraints in front of the node's, at `front + e`, in one
            -- that rewrites the node's in place, at about `e`
            let cext := ext.map fun (e, E) =>
              -- one past the node's context: the case does not have it either
              if e ≥ rctx.size then (carr.size, E) else
              match [front + e, e, e - 1, e + 1].find? (src[·]? == some (true, e)) with
              | some ke => (ke, E)
              | none =>
              match src.findIdx? (· == (true, e)) with
              | some ke => (ke, E)
              | none => (carr.size, E)
            let (cc', p', k, u) ← if ct.isEmpty then pure (cc, p, k, false) else do
              let (csub', p', k, u) ← respellBelow registry D x t' cn carr ct cext k csub p
              let carr' := ct.fold (fun (a : Array (Constraint Sig)) kk v => a.set! kk v) carr
              let (carr', src', needed') := match u, ext, cext with
                | true, some (e, _), some (ke, E) =>
                    if ke == carr.size then
                      (carr'.push E, src.push (true, e), sortDedup (needed.push ke))
                    else (carr', src, sortDedup (needed.push ke))
                | _, _, _ => (carr', src, needed)
              pure (ChoiceCase.mk cn carr'.toList front src' needed' cut nodes csub', p', k, u)
            let (ccs', ps', k, used') ← go (i + 1) k (used || u) ccs ps
            pure (cc' :: ccs', p' :: ps', k, used')
        | [], [] => pure ([], [], k, used)
        | _, _ => throw "shape"
      let (cases', ps', reruns, used) ← go 0 reruns usedHere cases ps
      pure (.reduce idxs' whole cases' run₀, .reduce r' ps', reruns, used)
  | _, _ => throw "shape"

/-- **A substitution left out, its readers below respelled**: for the step `r` = `substitute x t`
at `ctx`, with its one real case `info` whose sub-plan needs `needed` (some of which the step
wrote), has the choices `sub` and is `lp`: the choices and the plan below respelled
(`respellBelow`), the case's constraints read against `ctx` (`info.aligned`, each written
constraint that is needed aligned to the one it was rewritten from, and the equation, where the
plan below reads it and the case has it no more, at the case's end), the constraints of `ctx`
needed besides (the equation, where read), and the steps and leaves run again.  An error, the
reason, where `r` is no substitution or a reader cannot be respelled. -/
def respellDrop (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig)
    (info : CaseInfo Sig) (needed : Array Nat) (sub : Choice Sig) (lp : LeafPlan Sig) :
    Except String (Choice Sig × LeafPlan Sig × Array (Option Nat) × Array Nat × Nat) := do
  let .substitute x t _ := r | throw "no substitution"
  let written := needed.filter fun k => (info.aligned[k]!).isNone
  let carr := info.ctx.toArray
  let some origins := substOrigins registry.theory x t ctx (written.map fun k => carr[k]!)
    | throw "a written constraint with no origin"
  let arr := ctx.toArray
  let pairs := written.zip origins
  let taint : Std.HashMap Nat (Constraint Sig) :=
    pairs.foldl (fun m (k, o) => m.insert k arr[o]!) {}
  -- the equation, in the step's context and in the case's (at its end where it went)
  let eq? := (ctx.zipIdx.find? fun (c, _) => isSubstEquation x t c).map (·.2) <|>
    (ctx.zipIdx.find? fun (c, _) => hasSubstEquationBelow registry.theory x t c).map (·.2)
  let ext := eq?.map fun e =>
    match info.aligned.findIdx? (· == some e) with
    | some ke => (ke, arr[e]!)
    | none => (carr.size, arr[e]!)
  let (sub', lp', reruns, used) ← respellBelow registry D x t info.supply carr taint ext 0 sub lp
  let al := pairs.foldl (fun a (k, o) => a.set! k (some o)) info.aligned
  let (al, extra) := match used, eq?, ext with
    | true, some e, some (ke, _) => (if ke == carr.size then al.push (some e) else al, #[e])
    | _, _, _ => (al, #[])
  pure (sub', lp', al, extra, reruns)

/-! ### Finding a step's reads with fewer runs -/

/-- **What `substitute x t` must read to write `wanted`**: an equation of `?x` with `t`, and the
constraints it rewrites into those wanted (`substOrigins`), as indices of `ctx`, ascending;
`none` where `r` is no substitution, or one of them is not found. -/
def substReads (T : GTheory Sig) (ctx : Ctx Sig) (r : Reduction Sig) (wanted : Ctx Sig) :
    Option (Array Nat) := do
  let .substitute x t _ := r | none
  let cands := ctx.zipIdx.toArray
  -- a wanted constraint the substitution wrote, or one it left as it was (which the case's
  -- alignment, `caseInfo`, did not find)
  -- the oldest where there are several: the steps above more likely leave it as it is, so that
  -- the slice can leave them out (as `shrink`, which removes the newest first); a constraint is
  -- rewritten only where it can give the one wanted (`sameShape`)
  let origins ← wanted.toArray.mapM fun w => (cands.findRev? fun (c, _) =>
    sameShape c w && (if mentionsFast x c then c.substituteMentioned T x t else c) == w).map (·.2)
  let ctxA := ctx.zipIdx.toArray
  let e ← (ctxA.findRev? fun (c, _) => isSubstEquation x t c).map (·.2) <|>
    (ctxA.findRev? fun (c, _) => hasSubstEquationBelow T x t c).map (·.2)
  some (sortDedup (origins.push e))

/-- The step as it is named for the constraints `S` it is run on: a substitution names the
position of its equation among them (the plan as found names it in the real context, whose length
differs between symmetric branches, which then would not give the same piece). -/
def renameFor (T : GTheory Sig) (S : Ctx Sig) : Reduction Sig → Reduction Sig
  | .substitute x t pos => match (S.zipIdx.find? fun (c, _) => isSubstEquation x t c) with
      | some (_, j) => .substitute x t j
      | none => match (S.zipIdx.find? fun (c, _) => hasSubstEquationBelow T x t c) with
        | some (_, j) => .substitute x t j
        | none => .substitute x t pos
  | r => r

/-- What the slice's walk carries: the frame's statistics and the slice's counts; and, of the plan
it walks, the nodes, the closers of the leaves in its order, and the statistics `leafPlanOf`
gathers for a plan as found (`LeafAcc.tally`). -/
structure SliceAcc where
  stats : Array FrameStat := #[]
  slice : SliceStats := {}
  nodesIn : Nat := 0
  closers : Array NamedCloser := #[]
  kinds : List (String × Nat) := []
  afterSource : Nat := 0

/-- **What the slice walks**: a plan as found (`found`), whose leaves the walk hints as it meets
them (`leafHintFast`, as `leafPlanOfFast` hints them), so that each step runs once on its real
context for the hints and the slice together; or a plan with explicit, hinted leaves (`hinted`). -/
inductive SliceIn (Sig : GProtocolSignature) where
  | found (p : Plan Sig)
  | hinted (p : LeafPlan Sig)

/-- **The cases of a step of a plan as found, each with what the slice walks below it**, as
`leafPlanOfListFast` pairs them: a case the syntactic closer closes (`prunedCase`) has no sub-plan
in the plan as found, and is a leaf of its own, hinted; every other case takes the next sub-plan.
The search gives a sub-plan to each case it does not prune, so there are as many pruned cases as
cases more than sub-plans, and the syntactic closer is run only until they are found: on no case
where there are as many sub-plans as cases.  `none` where they do not fit, or such a leaf has no
hint. -/
def pairFound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (cases : List (Supply × Ctx Sig))
    (ps : List (Plan Sig)) : Option (List (SliceIn Sig)) :=
  if ps.length > cases.length then none else go cases ps (cases.length - ps.length)
where
  /-- `pruned`: the pruned cases among those left. -/
  go : List (Supply × Ctx Sig) → List (Plan Sig) → Nat → Option (List (SliceIn Sig))
    | [], [], _ => some []
    | [], _ :: _, _ => none
    | br :: brs, ps, pruned =>
        let leaf := fun (_ : Unit) => do
          let (h, _) ← leafHintFast registry D br.2
          let rest ← go brs ps (pruned - 1)
          some (.hinted (.leaf h) :: rest)
        let sub := fun (_ : Unit) => match ps with
          | [] => none
          | .close _ :: ps => do
              -- a leaf of a case the search did not prune: the syntactic closer does not close it
              let (h, _) ← leafHintFast registry D br.2 (unpruned := true)
              let rest ← go brs ps pruned
              some (.hinted (.leaf h) :: rest)
          | p :: ps => do
              let rest ← go brs ps pruned
              some (.found p :: rest)
        if pruned == 0 then sub ()
        else if ps.isEmpty then leaf ()
        else if prunedCase registry br.2 then leaf ()
        else sub ()

/-- `LeafAcc.tally`'s statistics of a step `r` at `ctx` of a plan as found, with the sub-plans
`ps`. -/
def SliceAcc.tally (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (acc : SliceAcc) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) (ps : List (Plan Sig)) : SliceAcc :=
  let t := ({ kinds := acc.kinds, afterSource := acc.afterSource } : LeafAcc Sig).tally
    registry D next ctx r ps
  { acc with kinds := t.kinds, afterSource := t.afterSource }

mutual
/-- **`chooseFrom`, leaving out the steps nobody needs**: the choices of the sliced plan, the
constraints of `ctx` it needs, its nodes above its cuts, and the sliced plan; `none` where the
plain checker rejects the plan as found.  `drop`: which steps to leave out: `0` none, `1` the
steps with one case that need nothing and keep the supply, `2` those that move it too, the supply
raised in their place, `3` also the steps with several cases one of which needs nothing the step
adds, replaced by that case's plan, `4` also the substitutions whose readers below can be
respelled (`respellDrop`). -/
partial def sliceFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat)
    (next : Supply) (ctx : Ctx Sig) (acc : SliceAcc) :
    SliceIn Sig → Option (Choice Sig × Array Nat × Nat × LeafPlan Sig × SliceAcc)
  | .hinted (.leaf .lean) =>
      some (.lean, Array.range ctx.length, 1, .leaf .lean, { acc with nodesIn := acc.nodesIn + 1 })
  | .hinted (.leaf (.closer c keep)) =>
      let idxs := (keep.filter (· < ctx.length)).toArray
      some (.close idxs, sortDedup idxs, 1, .leaf (.closer c keep),
        { acc with nodesIn := acc.nodesIn + 1, closers := acc.closers.push c })
  | .found (.close _) => do
      -- a leaf of the plan as found, hinted here
      let (h, _) ← leafHintFast registry D ctx
      sliceFrom registry D bound drop next ctx acc (.hinted (.leaf h))
  | inp => do
      let (r, run, cases, ins, found?) ← match inp with
        | .hinted (.reduce r ps) => do
            -- the step, run here and on the parts of `ctx` tried for its reads
            let st := Staged.of registry D next ctx r
            let run := fun S => st.run registry D next S
            let cases ← run ctx
            some (r, run, cases, ps.map .hinted, none)
        | .found (.reduce r ps) => do
            -- the step once on its real context, for its leaves' hints and for the slice
            let st := Staged.of registry D next ctx r
            let run := fun S => st.run registry D next S
            let cases ← run ctx
            some (r, run, cases, ← pairFound registry D cases ps, some ps)
        | _ => none
      let infos := cases.map (caseInfo ctx)
      let arr := ctx.toArray
      let n := arr.size
      let additive := infos.all (·.additive)
      -- the plan below first, on the real cases: what it needs of each
      let (below, acc) ← sliceList registry D bound drop infos ins acc
      let acc := { acc with nodesIn := acc.nodesIn + 1 }
      let acc := match found? with
        | some ps => acc.tally registry D next ctx r ps
        | none => acc
      -- whether a case needs nothing the step wrote
      let free := fun (info : CaseInfo Sig) (needed : Array Nat) =>
        needed.all fun k => (info.aligned[k]!).isSome
      -- the plan below a case that needs nothing the step wrote, in the step's place: read
      -- against the step's context, the supply raised to the case's where it moved
      let replace := fun (info : CaseInfo Sig) (needed : Array Nat) (sub : Choice Sig) =>
        let needed' := sortDedup (needed.filterMap fun k => info.aligned[k]!)
        let sub' := remapChoice info.aligned sub
        (if info.supply == next then sub' else .bump info.supply sub', needed')
      match below with
      | [(info, needed, nodes, sub, lp)] =>
          if drop ≥ 1 && free info needed then
            if info.supply == next then
              -- the step is left out: the plan below, read against the step's context
              let acc := { acc with slice := { acc.slice with
                dropped := bumpCount acc.slice.dropped (reductionTag r) } }
              let (sub', needed') := replace info needed sub
              return (sub', needed', nodes, lp, acc)
            else if drop ≥ 2 then
              let acc := { acc with slice := { acc.slice with
                bumped := bumpCount acc.slice.bumped (reductionTag r) } }
              let (sub', needed') := replace info needed sub
              return (sub', needed', nodes, lp, acc)
            else
              let acc := { acc with slice := { acc.slice with
                supplyKept := bumpCount acc.slice.supplyKept (reductionTag r) } }
              keep r run n cases infos additive below acc
          else
            match (if drop ≥ 4 then respellDrop registry D ctx r info needed sub lp
                else throw "no substitution") with
            | .ok (sub', lp', al, extra, reruns) =>
                -- the substitution left out, its readers below respelled
                let acc := { acc with slice := { acc.slice with
                  respelled := acc.slice.respelled + 1, reruns := acc.slice.reruns + reruns
                  respelledEq := acc.slice.respelledEq + (if extra.isEmpty then 0 else 1) } }
                let needed' := sortDedup (needed.filterMap (fun k => al[k]!) ++ extra)
                let sub' := remapChoice al sub'
                return (if info.supply == next then sub' else .bump info.supply sub', needed',
                  nodes, lp', acc)
            | .error why =>
            let acc := { acc with slice := { acc.slice with
              keptOne := bumpCount acc.slice.keptOne (reductionTag r)
              respellKept := acc.slice.respellKept +
                (if drop ≥ 4 then match r with | .substitute .. => 1 | _ => 0 else 0)
              respellWhy := if drop ≥ 4 && why != "no substitution" then
                bumpCount acc.slice.respellWhy why else acc.slice.respellWhy } }
            keep r run n cases infos additive below acc
      | _ =>
          let total := below.foldl (fun t (_, _, m, _, _) => t + m) 0
          let acc := match below.find? fun (info, needed, _, _, _) => free info needed with
            | some (_, _, nodes, _, _) =>
                { acc with slice := { acc.slice with multiFree := acc.slice.multiFree + 1
                                                     multiFreeNodes := acc.slice.multiFreeNodes +
                                                       (total - nodes) } }
            | none => acc
          let acc := match below.find? fun (info, needed, _, _, _) =>
              free info needed && info.supply == next with
            | some (_, _, nodes, _, _) =>
                { acc with slice := { acc.slice with multiSame := acc.slice.multiSame + 1
                                                     multiSameNodes := acc.slice.multiSameNodes +
                                                       (total - nodes) } }
            | none => acc
          -- the smallest free case, in the step's place
          let frees := below.filter fun (info, needed, _, _, _) => free info needed
          match frees.foldl (fun best x => match best with
              | some b => if x.2.2.1 < b.2.2.1 then some x else best
              | none => some x) none with
          | some (info, needed, nodes, sub, lp) =>
              if drop ≥ 3 then
                let acc := { acc with slice := { acc.slice with
                  splitsDropped := bumpCount acc.slice.splitsDropped (reductionTag r)
                  splitNodes := acc.slice.splitNodes + (1 + total - nodes) } }
                let (sub', needed') := replace info needed sub
                return (sub', needed', nodes, lp, acc)
              else keep r run n cases infos additive below acc
          | none => keep r run n cases infos additive below acc
where
  /-- The step kept: its reads, as `chooseFrom` finds them, and its cuts.  `run`: the step on a
  part of `ctx` (`Staged.run`). -/
  keep (r : Reduction Sig) (run : Ctx Sig → Option (List (Supply × Ctx Sig))) (n : Nat)
      (cases : List (Supply × Ctx Sig))
      (infos : List (CaseInfo Sig))
      (additive : Bool)
      (below : List (CaseInfo Sig × Array Nat × Nat × Choice Sig × LeafPlan Sig))
      (acc : SliceAcc) :
      Option (Choice Sig × Array Nat × Nat × LeafPlan Sig × SliceAcc) := do
    let arr := ctx.toArray
    let wanted : List (Ctx Sig) := below.map fun (info, needed, _, _, _) =>
      let own := info.ctx.toArray
      (needed.filter fun k => info.aligned[k]!.isNone).toList.map fun k => own[k]!
    let pick := fun (idxs : Array Nat) => idxs.toList.map fun i => arr[i]!
    let good := fun (idxs : Array Nat) =>
      let S := pick idxs
      match run S with
      | some cs =>
          if additive then (if casesGive additive infos S cs then some cs else none)
          else if cs.length == infos.length && ((infos.zip wanted).zip cs).all
            fun ((info, w), c) => info.supply == c.1 &&
              w.all (fun x => c.2.any (constraintEqFast · x)) then some cs
          else none
      | none => none
    -- a substitution: the equation and what it rewrites into what is wanted (the oldest where
    -- several would do), checked once; any other step: `readsFor`
    let needs : List (Array Nat) := below.map fun (_, needed, _, _, _) => needed
    let (idxs, cs, tests, level) : Array Nat × List (Supply × Ctx Sig) × Nat × Nat :=
      match substReads registry.theory ctx r (wanted.headD []) with
      | some reads => match good reads with
          | some cs => (reads, cs, 1, 1)
          | none => readsFor registry D next ctx r cases infos additive needs run
      | none => readsFor registry D next ctx r cases infos additive needs run
    let r₀ := r
    -- a substitution names its equation among its reads
    let r' := renameFor registry.theory (pick idxs) r
    let cs ← if r' == r then pure cs else checkReductionFromG registry D next (pick idxs) r'
    let r := r'
    let subs := (below.zip cs).map fun ((info, needed, nodes, sub, lp), c) =>
      let front := if additive then info.new else c.2
      let src := ((info.ctx.zip info.aligned.toList).zipIdx.map fun ((x, a), k) =>
        match a with
        | some p => (true, p)
        | none => (false, if additive then k else front.idxOf x)).toArray
      (info, front.length, src, needed, nodes, sub, lp)
    let stats := acc.stats.push
      { kind := reductionTag r, ctx := n, reads := idxs.size, whole := !additive, tests, level
        exact := idxs.size == n
        cases := subs.length
        front := subs.foldl (fun n (_, front, _, _, _, _, _) => n + front) 0
        frontRead := subs.foldl (fun n (_, front, src, needed, _, _, _) =>
          n + (sortDedup (needed.filterMap fun k => match src[k]! with
            | (false, j) => if j < front then some j else none
            | _ => none)).size) 0 }
    let sizes := subs.toArray.map fun (_, _, _, _, nodes, _, _) => nodes
    let order := ((List.range sizes.size).filter fun i => sizes[i]! > 1).mergeSort
      fun i j => sizes[i]! ≥ sizes[j]!
    let (size, cut) := order.foldl (fun (size, cut) i =>
        if bound == 0 || size ≤ bound then (size, cut)
        else (size - sizes[i]! + 1, cut.push i)) (1 + sizes.foldl (· + ·) 0, (#[] : Array Nat))
    let cases := subs.zipIdx.map fun ((info, front, src, needed, nodes, sub, _), i) =>
      ChoiceCase.mk info.supply info.ctx front src needed (cut.contains i) nodes sub
    let reads := subs.foldl (fun acc (_, _, src, needed, _, _, _) =>
      acc ++ needed.filterMap fun k => match src[k]! with
        | (true, p) => some p
        | _ => none) idxs
    some (.reduce idxs (!additive) cases (r₀, next, run), sortDedup reads, size,
      .reduce r (subs.map (·.2.2.2.2.2.2)), { acc with stats })
/-- Companion of `sliceFrom`: the real cases of a reduction with their sub-plans; for each, the
constraints its sliced sub-plan needs, its nodes above its cuts, its choices and the sliced
sub-plan. -/
partial def sliceList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat) :
    List (CaseInfo Sig) → List (SliceIn Sig) → SliceAcc →
      Option (List (CaseInfo Sig × Array Nat × Nat × Choice Sig × LeafPlan Sig) × SliceAcc)
  | [], [], acc => some ([], acc)
  | info :: cs, p :: ps, acc => do
      let (sub, needed, nodes, lp, acc) ← sliceFrom registry D bound drop info.supply info.ctx acc p
      let (subs, acc) ← sliceList registry D bound drop cs ps acc
      some ((info, needed, nodes, sub, lp) :: subs, acc)
  | _, _, _ => none
end

/-- **The sliced plan and its pieces with their frames** (`framePieces` for the sliced plan),
with the frame's statistics and the slice's counts; `none` where the plain checker rejects the
plan as found. -/
def slicePieces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat) (next : Supply)
    (ctx : Ctx Sig) (plan : SliceIn Sig) :
    Option (LeafPlan Sig × List (FramePiece Sig) × SliceAcc) := do
  let (choice, needed, nodes, lp, acc) ← sliceFrom registry D bound drop next ctx {} plan
  let (gaps, start, pos) ← sliceOf ctx ctx.length
    ((Array.range ctx.length).map fun i => ctx.length - 1 - i) needed
  let ((f, subs), pieces) ← (layoutFrom [] start.length pos choice).run #[]
  some (lp, { path := [], next, start := ctx, frame := .trim gaps f, subs, nodes, real := ctx } ::
    pieces.toList, acc)

/-- **The plan with no positions at its leaves**: the framed checker reads a leaf's constraints
off its frame (`Frame.close`), not off the leaf's `keep`, which names positions of the real
context.  Two symmetric branches of a plan as found have real contexts of different lengths, so
their leaves name different positions; without them, their pieces are the same theorem, which
the kernel checks once. -/
partial def withoutKeep : LeafPlan Sig → LeafPlan Sig
  | .leaf (.closer c _) => .leaf (.closer c [])
  | .leaf .lean => .leaf .lean
  | .reduce r ps => .reduce r (ps.map withoutKeep)

/-- **How far the frame's reads walk**: at each node, the position of the last constraint it
names (`Ctx.pick` walks the context to it), summed. -/
partial def frameDepth : Frame → Nat
  | .lean => 0
  | .close gaps _ => walk gaps
  | .trim gaps f => walk gaps + frameDepth f
  | .bump _ _ f => frameDepth f
  | .reduce gaps _ _ fs => walk gaps + fs.foldl (· + frameDepth ·) 0
where
  walk (gaps : List Nat) : Nat := gaps.foldl (· + ·) 0 + gaps.length

/-- What compiled code gives the tactic for a plan sliced by its read trace: the sliced plan,
encoded, its pieces (`FramePieceD`), the frame's statistics, the slice's counts as a line, and
the slice's nodes. -/
abbrev SlicePiecesOut :=
  Option (Checker.LeafPlanD × List FramePieceD × Array FrameStat × String × Nat)

/-- **The plan sliced by its read trace and its pieces, unchecked** (`slicePieces`, its leaves
without positions), from a plan as found or a hinted one, with the frame's statistics, the slice's
counts as a line, and what the walk gathered: a framed answer proposed, which the guard checks
(`framedPieces?`, `FramedGuard.lean`).  `none` where the plain checker rejects the plan as found. -/
def sliceCandidateIn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat)
    (ctx : Ctx Sig) (plan : SliceIn Sig) :
    Option (LeafPlan Sig × List (FramePiece Sig) × Array FrameStat × String × SliceAcc) := do
  let (lp, pieces, acc) ← slicePieces registry D bound drop (Supply.ofCtx ctx) ctx plan
  let lp := withoutKeep lp
  let slice := { acc.slice with nodesIn := acc.nodesIn }
  let depth := pieces.foldl (fun n p => n + frameDepth p.frame) 0
  -- the runs of the reductions made to find their reads, by kind
  let byKind := acc.stats.foldl (fun (a : Array (String × Nat × Nat × Nat)) st =>
      match a.findIdx? (·.1 == st.kind) with
      | some i => a.modify i fun (k, c, t, r) => (k, c + 1, t + st.tests, r + st.reads)
      | none => a.push (st.kind, 1, st.tests, st.reads)) #[]
  let byKind := (byKind.qsort fun x y => x.2.2.1 > y.2.2.1).toList.map fun (k, c, t, r) =>
    s!"{k} {c}/{t}/{r}"
  some (lp, pieces, acc.stats, s!"{slice.render}; positions walked to by the frame's reads \
    {depth}; steps/runs to find their reads/reads, by kind: {byKind}", acc)

/-- **The pieces of the plan sliced by its read trace** (`sliceCandidateIn`), from a plan as found
or a hinted one, guarded (`framedAnswer`: compiled code runs the framed checker once on every
piece, which must give the starts of the pieces cut out of it) and encoded; with what the walk
gathered.  `none` where there are no pieces, the guard fails, or a context does not encode. -/
def slicePiecesDataIn (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat)
    (ctx : Ctx Sig) (plan : SliceIn Sig) :
    Option (Checker.LeafPlanD × List FramePieceD × Array FrameStat × String × Nat × SliceAcc) := do
  let (lp, pieces, stats, line, acc) ← sliceCandidateIn registry D bound drop ctx plan
  match framedAnswer registry D ctx { data := default, plan := lp, pieces, stats, line } with
  | .ok (d, (out, stats, line, nodes)) => some (d.plan, out, stats, line, nodes, acc)
  | .error _ => none

/-- **`framePiecesData` for the plan sliced by its read trace** (`slicePiecesDataIn` on a hinted
plan): guarded and encoded.  `none` where there are no pieces, the guard fails, or a context does
not encode. -/
def slicePiecesData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (bound : Nat) (drop : Nat)
    (ctx : Ctx Sig) (plan : LeafPlan Sig) : SlicePiecesOut :=
  (slicePiecesDataIn registry D bound drop ctx (.hinted plan)).map
    fun (lpD, out, stats, line, nodes, _) => (lpD, out, stats, line, nodes)

/-- **The plan as found, not settled, with its leaves hinted by `leafPlanDataFast`**: a settling
(`tamalean.settleWith`) for `tamalean.settle "off"`, for measurements.  It gives no pieces, so
the framed check takes a plan it settles as under "kernel". -/
def foundPlanFast (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) : Settling Sig := fun ctx p =>
  let plan := p.get.toPlan
  { nodes := planSize plan
    encode := fun _ =>
      match leafPlanDataFast registry D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the found plan: {e}" }


/-! ### The slice as the settling

`sliceSettled` slices the plan as found where the search settles it (`tamalean.settleWith`, with
`tamalean.settle "off"`): one walk hints its leaves as it meets them and slices it
(`sliceCandidateIn` on the plan as found: each step runs once on its real context), the frame is
laid out, and the slice and its pieces are proposed to the guard (`guardedSettling`): where it
passes, the settled plan handed on is the slice, and its pieces are handed to the framed check as
the settled plan's `framed`, so the tactic does not compute them again from the plan rebuilt as a
term, which it would compile for `evalExpr`: a plan of tens of thousands of nodes as found is too
deep for the code generator.  Where it fails, the answer is the search's own settling's. -/

/-- The bound of the pieces `sliceSettled` cuts a plan into (`tamalean.kernelPieceNodes`'s
default; the framed check uses the pieces as they are). -/
def sliceSettledBound : Nat := 200

/-- The closers of the leaves of a plan, in order. -/
partial def leafPlanClosers : LeafPlan Sig → List NamedCloser
  | .leaf (.closer c _) => [c]
  | .leaf .lean => []
  | .reduce _ cases => cases.flatMap leafPlanClosers

/-- **`sliceSettled`'s framed answer proposed**: the plan as found, its leaves hinted as the slice
meets them, sliced at `level` (`sliceFrom`'s `drop`) while its frame is computed
(`sliceCandidateIn`), unchecked; `none` where the slice fails, or is one leaf: a plan of one leaf
is checked as under "kernel" (`leafPlanProofOf`), whose checker needs the leaf's positions, which
the slice leaves out, so it takes the search's own settling (`guardedSettling`).  Its statistics
count the slice's own leaves; the fresh names' census and the trace in Tamarin's syntax are those
of the plan as found and of the plan as the search settles it, computed only where they are read
(`tamalean.certifyStats`, `tamalean.certifyTrace`). -/
def sliceFramer (level : Nat) (bound : Nat) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig) :
    Framer Sig := fun ctx p => do
  let (lp, pieces, stats, line, acc) ←
    sliceCandidateIn registry D bound level ctx (.found p.get.toPlan)
  guard (1 < leafPlanSize lp)
  let data : LeafPlanData := { plan := default, leaves := [], reasons := [], keep := []
                               closers := leafPlanClosers lp, nodes := 0, kinds := acc.kinds
                               afterSource := acc.afterSource
                               freshNodes := Thunk.mk fun _ =>
                                 let (_, u, m) := freshCensus registry D false (Supply.ofCtx ctx)
                                   ctx p.get.toPlan
                                 (u, m)
                               trace := Thunk.mk fun _ =>
                                 tamarinTrace registry D 0 (Supply.ofCtx ctx) ctx
                                   (settleChain registry { D with settle := true }
                                     (Supply.ofCtx ctx) ctx p.get) }
  some { data, plan := lp, pieces, stats, line }

/-- **The plan as found, settled by its read trace, at `level`** (`sliceFrom`'s `drop`), guarded
(`guardedSettling`): the framed answer `sliceFramer` proposes, where the guard passes on it, with
its pieces as the settled plan's `framed`, which the tactic carries to the framed check of its
goal (`SearchRun`); else the search's own settling (`settledPlan`). -/
def sliceSettledAt (level : Nat) (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) : Settling Sig :=
  guardedSettling (sliceFramer level sliceSettledBound registry D) registry D

/-- **The plan as found, settled by its read trace** (`tamalean.settle "slice"`, or
`tamalean.settleWith` with `tamalean.settle "off"`, under `tamalean.check "framed"`): hinted,
sliced at level 4 (respelling included) while its frame is computed, the pieces handed to the
framed check of the goal.  Only for `"framed"`: the plain checker need not accept the slice; the
tactic uses it under no other mode.  The tactic evaluates it once per file and model
(`settlerCache`): the code generator specializes it to the model's `RegistryEvidence` instance,
which runs faster than this module's generic code on large plans, and takes about half a second. -/
def sliceSettled (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) : Settling Sig :=
  sliceSettledAt 4 registry D

/-- `sliceSettled` without respelling (`sliceFrom` at level 3): substitutions whose readers below
read what they wrote are kept.  For comparisons. -/
def sliceSettled3 (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) : Settling Sig :=
  sliceSettledAt 3 registry D

end Tamalean.Engine.Refutation.Search
