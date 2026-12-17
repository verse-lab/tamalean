module

public import Tamalean.Engine.Proof.Checker.Framed
public import Tamalean.Engine.Search.LeafHints
public import Tamalean.Engine.Search.StagedRun

/-!
# Computing the frame of a plan

Untrusted compiled code: from a plan with explicit leaves (`LeafPlan`) and the context it is
checked from, the **frame** (`Checker.Frame`) that names, at each reduction, the constraints the
reduction reads, so that `checkFramedFrom` accepts the plan with it.

The walk carries two contexts: the one `checkLeafPlanFrom` reaches (the *real* context), on which
the plan is known to check, and the one `checkFramedFrom` reaches (the *framed* context), which
holds every constraint of the real one, at a position the walk records, besides constraints that
a rewriting reduction has left behind.  At a reduction it picks constraints of the real context,
in the real context's order (`readsOf`: a function per kind of reduction where there is one, a
minimization by testing otherwise), runs the reduction on them, and accepts the choice where the
result gives the real case: what the reduction adds, for a reduction that only adds, or every
constraint of the real case that is not one of the context, for one that rewrites.  The whole
real context is such a choice, since the reduction then runs as the plain checker runs it; so a
frame is found for every plan the plain checker accepts.

`FramePieces.lean` does the same walk in two passes, to start each piece of a plan from the
constraints the plan below reads.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A constraint to read past an array's end with (never read). -/
instance : Inhabited (Constraint Sig) := ⟨.last ⟨0⟩⟩

/-- The gaps of ascending positions (`Ctx.pick`). -/
def gapsOf (ps : List Nat) : List Nat :=
  go 0 ps
where
  go (from_ : Nat) : List Nat → List Nat
    | [] => []
    | p :: ps => (p - from_) :: go (p + 1) ps

/-- Where the walk is: the supply and the real context, the framed context **reversed** (so the
index of a constraint, its *level*, stays when constraints are put in front), and the level of
each constraint of the real context. -/
structure FrameSt (Sig : GProtocolSignature) where
  next : Supply
  ctx : Ctx Sig
  fctx : Array (Constraint Sig)
  pos : Array Nat

/-- The walk's start: both contexts are `ctx`. -/
def FrameSt.start (next : Supply) (ctx : Ctx Sig) : FrameSt Sig :=
  { next, ctx, fctx := ctx.toArray.reverse
    pos := (Array.range ctx.length).map fun i => ctx.length - 1 - i }

/-- **How the frame names the real constraints `idxs`, in their order**: the gaps of their
positions in the framed context, ascending and each once, and the order among those, empty where
it is theirs (`Ctx.reads`). -/
def FrameSt.reads (st : FrameSt Sig) (idxs : Array Nat) : List Nat × List Nat :=
  let own := idxs.map fun i => st.fctx.size - 1 - st.pos[i]!
  let sorted := (own.qsort (· < ·)).foldl
    (fun acc l => if acc.back? == some l then acc else acc.push l) #[]
  let perm := if sorted == own then [] else own.toList.map fun p => sorted.idxOf p
  (gapsOf sorted.toList, perm)

/-- The real constraints `idxs`, in their order, read off the framed context. -/
def FrameSt.at (st : FrameSt Sig) (idxs : Array Nat) : Ctx Sig :=
  idxs.toList.map fun i => st.fctx[st.pos[i]!]!

/-- What a node of the frame cost to compute: the reduction's kind, the real context's size, the
constraints it reads, whether its cases go in whole, the runs of the reduction made to find them,
and whether it reads by position. -/
structure FrameStat where
  kind : String
  ctx : Nat
  reads : Nat
  whole : Bool
  tests : Nat
  exact : Bool
  /-- The reduction's cases, the constraints its framed cases put in front of the context, and
  those of them that the plan below reads (`FramePieces.lean`; `0` where not computed). -/
  cases : Nat := 0
  front : Nat := 0
  frontRead : Nat := 0
  /-- Which choice gave the reads (`chooseReads`): `1` the kind's reader, `2` the constraints
  that name what the reduction names, `3` a minimization from the whole context, `0` none. -/
  level : Nat := 0
  deriving Inhabited, Repr

/-- A real case, read against the real context: whether it is what it adds in front of the
context, what it adds then, and, for each of its constraints, its index in the context where it
is one of the context's in the context's order. -/
structure CaseInfo (Sig : GProtocolSignature) where
  supply : Supply
  ctx : Ctx Sig
  additive : Bool
  new : Ctx Sig
  aligned : Array (Option Nat)
  /-- For a case that rewrites, for each of its constraints that the reduction wrote, the index of
  the context's constraint in whose place it stands. -/
  wrote : Array (Option Nat) := #[]

/-- **Two constraints equal, a node's rule compared by its name**: one registry names each rule
once (`sameCaseData` compares nodes so too), so on the constraints of one search the same Boolean
as `==`, without comparing two copies of a rule term by term, which `==` does for every node of two
equal contexts. -/
def constraintEqFast : Constraint Sig → Constraint Sig → Bool
  | .node s n, .node t m => s == t && n.rule.rule.name == m.rule.rule.name && n.inst == m.inst
  | c, d => c == d

/-- Two contexts equal, by `constraintEqFast`. -/
def ctxEqFast : Ctx Sig → Ctx Sig → Bool
  | [], [] => true
  | c :: cs, d :: ds => constraintEqFast c d && ctxEqFast cs ds
  | _, _ => false

/-- `CaseInfo` of a case (contexts compared by `ctxEqFast`). -/
def caseInfo (ctx : Ctx Sig) (c : Supply × Ctx Sig) : CaseInfo Sig :=
  let n := ctx.length
  let k := c.2.length - n
  let additive := c.2.length ≥ n && ctxEqFast (c.2.drop k) ctx
  if additive then
    { supply := c.1, ctx := c.2, additive, new := c.2.take k
      aligned := (Array.range c.2.length).map fun i => if i < k then none else some (i - k) }
  else
    -- from the end, where the context is: a constraint of the case is the context's next one,
    -- or the one after a few the reduction dropped; otherwise the reduction wrote it, in the
    -- place of the context's next one
    let arr := ctx.toArray
    let (aligned, wrote, _) := c.2.foldr (fun x (acc, wr, p) =>
        -- `p`: the number of constraints of the context not yet passed
        match (List.range 4).find? fun d => d < p && constraintEqFast arr[p - 1 - d]! x with
        | some d => (acc.push (some (p - 1 - d)), wr.push none, p - 1 - d)
        | none => (acc.push none, wr.push (if p > 0 then some (p - 1) else none), p - 1))
      ((#[] : Array (Option Nat)), (#[] : Array (Option Nat)), n)
    { supply := c.1, ctx := c.2, additive, new := [], aligned := aligned.reverse
      wrote := wrote.reverse }

/-- Whether the reduction's cases on the constraints `S` give the real cases: the same supplies,
and what each adds (`additive`), or every constraint of the real case that is not the
context's. -/
def casesGive (additive : Bool) (infos : List (CaseInfo Sig)) (S : Ctx Sig)
    (cs : List (Supply × Ctx Sig)) : Bool :=
  cs.length == infos.length && (infos.zip cs).all fun (info, c) =>
    info.supply == c.1 &&
      if additive then
        c.2.length ≥ S.length && ctxEqFast (c.2.take (c.2.length - S.length)) info.new
      else
        (info.ctx.zip info.aligned.toList).all fun (x, a) =>
          a.isSome || c.2.any (constraintEqFast · x)

/-- Shrink `cur` while `good` holds, removing runs of `size` indices, then of a quarter. -/
partial def shrink (good : Array Nat → Bool) (cur : Array Nat) (size : Nat) (tests : Nat) :
    Array Nat × Nat :=
  if size == 0 then (cur, tests) else
    let rec loop (cur : Array Nat) (i : Nat) (tests : Nat) : Array Nat × Nat :=
      if i ≥ cur.size then (cur, tests) else
        let cand := cur.extract 0 i ++ cur.extract (i + size) cur.size
        if good cand then loop cand i (tests + 1) else loop cur (i + size) (tests + 1)
    let (cur, tests) := loop cur 0 tests
    shrink good cur (size / 4) tests

/-- **Shrink `cur` while `test` gives a result**, as `shrink`, keeping the result of the last
set that gave one (`res`, that of `cur`). -/
partial def shrinkR {α : Type} (test : Array Nat → Option α) (cur : Array Nat) (res : α)
    (size : Nat) (tests : Nat) : Array Nat × α × Nat :=
  if size == 0 then (cur, res, tests) else
    let rec loop (cur : Array Nat) (res : α) (i : Nat) (tests : Nat) : Array Nat × α × Nat :=
      if i ≥ cur.size then (cur, res, tests) else
        let cand := cur.extract 0 i ++ cur.extract (i + size) cur.size
        match test cand with
        | some r => loop cand r i (tests + 1)
        | none => loop cur res (i + size) (tests + 1)
    let (cur, res, tests) := loop cur res 0 tests
    shrinkR test cur res (size / 4) tests

/-- **The slots and the metavariables a reduction names.** -/
def reductionVars : Reduction Sig → List TimeMetaId × List TermMetaId
  | .freshUnique n => ([], n.metas)
  | .openExistsAction φ | .decomposeFormula φ | .openExistsFormula φ | .openExistsMsg φ =>
      (φ.timeMetas, φ.termMetas)
  | .rewriteObserved A a b => ([], A.metas ++ a.metas ++ b.metas)
  | .decomposeTermEq l r | .splitAtoms l r | .variants l r => ([], l.metas ++ r.metas)
  | .chainUnique A n _ _ => ([], A.metas ++ n.metas)
  | .consumerCollide n _ _ => ([], n.metas)
  | .splitEq a b => ([], [a, b])
  | .instantiate φ σ ρ =>
      (φ.timeMetas ++ ρ.flatMap (fun (a, b) => [a, b]),
        φ.termMetas ++ σ.flatMap fun (x, p) => x :: p.metas)
  | .kuImplicit t j => ([j], t.metas)
  | .kuUnique t i j | .kdUnique t i j | .kdBeforeKu t i j => ([i, j], t.metas)
  | .splitNotBefore i j | .nodeEq i j | .substituteSlot i j => ([i, j], [])
  | .injectiveEdge s _ t _ j => ([s, t, j], [])
  | .injectiveMono i _ j _ _ => ([i, j], [])
  | .solvePremise t _ | .constructionNormal t => ([t], [])
  | .edgeUnique (a, _, b, _) (c, _, d, _) => ([a, b, c, d], [])
  | .solveAction s A => ([s], A.metas)
  | .irreducibleEq l r p q => ([], l.metas ++ r.metas ++ p.metas ++ q.metas)
  | .substitute x t _ | .defVariants x t | .changeVar x _ t => ([], x :: t.metas)
  | .solveFor l r x t => ([], x :: (l.metas ++ r.metas ++ t.metas))
  | .splitGroupAtoms l r u v | .root l r u v _ =>
      ([], l.metas ++ r.metas ++ u.metas ++ v.metas)
  | .nameTerm c | .sortVariants c => ([], c.metas)
  | .chainStep s _ t _ => ([s, t], [])

/-- The indices of the constraints of `ctx` that `p` holds of. -/
def idxsWhere (ctx : Ctx Sig) (p : Constraint Sig → Bool) : Array Nat :=
  (ctx.zipIdx.filterMap fun (c, i) => if p c then some i else none).toArray

/-- **A choice of the constraints a reduction reads**, by kind of reduction: indices in the real
context, or `none` where the kind has no function yet.  A guess: the walk runs the reduction on
it, and minimizes by testing where the result is not the real one (as for a fresh name that the
context's definitions resolve, or two slots equated through a third).

* `substitute x t`: the equation (or one it is below argument-wise symbols), and the
  constraints that mention `?x`.
* `nodeEq s t`: the nodes at the two slots, and the equation of the two slots.
* `freshUnique n`: the nodes that take or generate `n` as written.
* `solveAction s A`: the observation of `A` at `s`, and the nodes at `s`.
* `solvePremise t l`: the nodes at `t`.
* the steps on a formula of the context (`decomposeFormula`, the `openExists…`, `instantiate`):
  that formula.
* `solveFor l r …`, `variants l r`, `splitAtoms l r`: the equation of `l` and `r`.
* `kuImplicit t j`, `kuUnique t i j`: the loggings of `KU t` at the slots; `kdBeforeKu t i j`:
  the logging at `#j` and the nodes at `#i`; `kdUnique t i j`: the nodes at the two slots.
* `edgeUnique e₁ e₂`: the two edges; `splitNotBefore i j`: the formula `¬(#i < #j)`. -/
def readsOf (_registry : GRuleRegistry Sig) [RegistryCarrier _registry]
    (_D : CriteriaData Sig) (ctx : Ctx Sig) : Reduction Sig → Option (Array Nat)
  | .substitute x t _ => some (idxsWhere ctx fun c => c.mentions x || isSubstEquation x t c ||
      hasSubstEquationBelow _registry.theory x t c)
  | .nodeEq s t => some (idxsWhere ctx fun c => match c with
      | .node u _ => u == s || u == t
      | c => c == Constraint.eqIdx s t || c == Constraint.eqIdx t s)
  | .freshUnique nPat => some (idxsWhere ctx fun c => match c with
      | .node _ nd => nd.freshTaken.contains nPat || nd.freshGenerated.contains nPat
      | _ => false)
  | .solveAction s A => some (idxsWhere ctx fun c => match c with
      | .node u _ => u == s
      | c => c == Constraint.observed A s)
  | .solvePremise t _ => some (idxsWhere ctx fun c => match c with
      | .node u _ => u == t
      | _ => false)
  | .openExistsAction φ | .decomposeFormula φ | .openExistsFormula φ | .openExistsMsg φ
  | .instantiate φ _ _ => some (idxsWhere ctx (· == .formula φ))
  | .solveFor l r _ _ | .variants l r | .splitAtoms l r =>
      some (idxsWhere ctx fun c => c == Constraint.eqTerm l r || c == Constraint.eqTerm r l)
  | .kuImplicit t j => some (idxsWhere ctx (· == Constraint.observed (.KU t) j))
  | .kuUnique t i j => some (idxsWhere ctx fun c =>
      c == Constraint.observed (.KU t) i || c == Constraint.observed (.KU t) j)
  | .kdBeforeKu t i j => some (idxsWhere ctx fun c => match c with
      | .node u _ => u == i
      | c => c == Constraint.observed (.KU t) j)
  | .kdUnique _ i j => some (idxsWhere ctx fun c => match c with
      | .node u _ => u == i || u == j
      | _ => false)
  | .edgeUnique (s, k, t, l) (s', k', t', l') => some (idxsWhere ctx fun c => match c with
      | .edge a b d e => (a == s && b == k && d == t && e == l) ||
          (a == s' && b == k' && d == t' && e == l')
      | _ => false)
  | .splitNotBefore i j => some (idxsWhere ctx (· == .formula (.atom false (.tLt i j))))
  | _ => none

/-- **The constraints that name what a reduction names, through the context's equations**: the
metavariables the reduction names, with those an equation of the context relates them to (three
rounds), and the constraints that name one of them or a slot the reduction names.  A guess wider
than `varsGuess`, for a reduction that reads its terms after the context's definitions. -/
def closureGuess (ctx : Ctx Sig) (r : Reduction Sig) : Option (Array Nat) :=
  let (ts, xs) := reductionVars r
  if ts.isEmpty && xs.isEmpty then none else
    let eqs := ctx.filterMap fun c => match c with
      | .formula (.atom true (.mEq a b)) => some (a.metas ++ b.metas)
      | _ => none
    let grow := fun (ms : List TermMetaId) =>
      eqs.foldl (fun ms e => if e.any ms.contains then ms ++ e.filter (!ms.contains ·) else ms) ms
    let ms := grow (grow (grow xs))
    some (idxsWhere ctx fun c =>
      (!ts.isEmpty && c.timeMetas.any ts.contains) || (!ms.isEmpty && c.termMetas.any ms.contains))

/-- **The constraints that name a slot or a metavariable the reduction names**: a guess of what
it reads where the kind has no function or its function's guess is not enough. -/
def varsGuess (ctx : Ctx Sig) (r : Reduction Sig) : Option (Array Nat) :=
  let (ts, xs) := reductionVars r
  if ts.isEmpty && xs.isEmpty then none else
    some (idxsWhere ctx fun c =>
      (!ts.isEmpty && c.timeMetas.any ts.contains) || (!xs.isEmpty && c.termMetas.any xs.contains))

/-- Sorted, each once. -/
def sortDedup (a : Array Nat) : Array Nat :=
  (a.qsort (· < ·)).foldl (fun acc l => if acc.back? == some l then acc else acc.push l) #[]

/-- **The constraints a reduction reads, chosen** among guesses, in order: each a set `fixed`, a
set `g` with it, whether to minimize `g` (while `test` accepts `fixed` with what is left of it),
and a level for the statistics.  The first that `test` accepts, and otherwise a minimization from
the whole context (`all`: the reduction's result on it; level `3`).  With `test`'s result on the
choice, the runs of `test`, and the level. -/
def chooseReads {α : Type} (n : Nat) (all : α)
    (guesses : List (Thunk (Option (Array Nat × Array Nat × Bool × Nat))))
    (test : Array Nat → Option α) : Array Nat × α × Nat × Nat :=
  go guesses 0
where
  /-- A guess is computed only when the guesses before it fail (`none`: no guess). -/
  go : List (Thunk (Option (Array Nat × Array Nat × Bool × Nat))) → Nat →
      Array Nat × α × Nat × Nat
    | t :: gs, tests =>
        match t.get with
        | none => go gs tests
        | some (fixed, g, min, level) =>
        let with_ := fun (h : Array Nat) => sortDedup (fixed ++ h)
        match test (with_ g) with
        | some r =>
            if min && g.size > 0 then
              let (i, r, t) := shrinkR (test ∘ with_) g r (if g.size > 16 then 4 else 1)
                (tests + 1)
              (with_ i, r, t, level)
            else (with_ g, r, tests + 1, level)
        | none => go gs (tests + 1)
    | [], tests =>
        let (i, r, t) := shrinkR test (Array.range n) all 64 tests
        (i, r, t, 3)

/-- The constraints a rewriting reduction rewrites the context by: the equation of `substitute`,
the slot equation of `substituteSlot`. -/
def keyOf (T : GTheory Sig) (ctx : Ctx Sig) : Reduction Sig → Array Nat
  | .substitute x t _ =>
      idxsWhere ctx fun c => isSubstEquation x t c || hasSubstEquationBelow T x t c
  | .substituteSlot s t => idxsWhere ctx (isSlotEquation s t)
  | _ => #[]

/-- **The constraints of `ctx` a reduction `r` reads in a frame, and its cases on them**: given
its real cases (`cases`, `infos`, on the whole of `ctx`) and, for each, the constraints the plan
below needs (`needs`).  A reduction that only adds must add what the real one adds; one that
rewrites must write what the plan below needs, and may leave the rest of the context as it is.
The guesses, in order (`chooseReads`): for a reduction that only adds, the kind's reader
(`readsOf`), then the constraints that name what the reduction names, minimized; for one that
rewrites, its equation with the constraints in whose place it wrote what is needed below, then
the kind's reader, minimized.  With the runs of the reduction and the level of the guess taken.
`run`: the reduction run on a part of `ctx` (`checkReductionFromG`; `Staged.run` gives the same
with its context-free work done once). -/
def readsFor (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig)
    (r : Reduction Sig) (cases : List (Supply × Ctx Sig)) (infos : List (CaseInfo Sig))
    (additive : Bool) (needs : List (Array Nat))
    (run : Ctx Sig → Option (List (Supply × Ctx Sig)) :=
      fun S => checkReductionFromG registry D next S r) :
    Array Nat × List (Supply × Ctx Sig) × Nat × Nat :=
  let arr := ctx.toArray
  let wanted : List (Ctx Sig) := (infos.zip needs).map fun (info, needed) =>
    let own := info.ctx.toArray
    (needed.filter fun k => info.aligned[k]!.isNone).toList.map fun k => own[k]!
  let pick := fun (idxs : Array Nat) => idxs.toList.map fun i => arr[i]!
  let test := fun (idxs : Array Nat) =>
    let S := pick idxs
    match run S with
    | some cs =>
        if additive then (if casesGive additive infos S cs then some cs else none)
        else if cs.length == infos.length && ((infos.zip wanted).zip cs).all
            fun ((info, w), c) => info.supply == c.1 &&
              w.all (fun x => c.2.any (constraintEqFast · x)) then some cs
        else none
    | none => none
  let reader := (readsOf registry D ctx r).toList
  -- the wider guesses are computed only where those before them fail
  let vars := Thunk.mk fun _ => varsGuess ctx r
  let names : List (Thunk (Option (Array Nat × Array Nat × Bool × Nat))) :=
    [Thunk.mk fun _ => vars.get.map (#[], ·, true, 2),
     Thunk.mk fun _ =>
      ((closureGuess ctx r).filter fun g => some g != vars.get).map (#[], ·, true, 2)]
  -- `solveAction`: a source's guard reads the nodes that take or generate a fresh name the
  -- action names, and its sort conditions: tried with the reader's, minimized among themselves
  let wider : List (Thunk (Option (Array Nat × Array Nat × Bool × Nat))) := match r with
    | .solveAction _ A =>
        reader.map fun g => Thunk.mk fun _ =>
          let xs := A.metas
          let named := fun (p : Sig.GTermPattern) => p.metas.any xs.contains
          some (g, (idxsWhere ctx fun c => match c with
            | .node _ nd => nd.freshTaken.any named || nd.freshGenerated.any named
            | .termCondition _ => c.termMetas.any xs.contains
            | _ => false).filter (!g.contains ·), true, 1)
    | _ => []
  let guesses : List (Thunk (Option (Array Nat × Array Nat × Bool × Nat))) :=
    if additive then
      reader.map (fun g => Thunk.pure (some (#[], g, false, 1))) ++ wider ++
        Thunk.pure (some (#[], #[], false, 0)) :: names
    else
      Thunk.mk (fun _ =>
        let wrote := (infos.zip needs).foldl (fun acc (info, needed) =>
          acc ++ needed.filterMap fun k =>
            if (info.aligned[k]?.join).isNone then (info.wrote[k]?).join else none) #[]
        some (#[], sortDedup (keyOf registry.theory ctx r ++ wrote), false, 1)) ::
        reader.map (fun g => Thunk.pure (some (#[], g, true, 1))) ++
        Thunk.pure (some (#[], #[], false, 0)) :: names
  chooseReads arr.size cases guesses test

mutual
/-- **The frame of a plan**, from where the walk is, with the statistics of its nodes; `none`
where the plain checker rejects the plan.  `trimLeaves`: a leaf left to Lean's context is the
real context's constraints (in the framed context's order), not the framed context. -/
partial def frameOfFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (trimLeaves : Bool)
    (st : FrameSt Sig) (stats : Array FrameStat) :
    LeafPlan Sig → Option (Frame × Array FrameStat)
  | .leaf .lean =>
      if trimLeaves then
        -- the real context's constraints, in the framed context's order
        let own := (st.pos.map fun l => st.fctx.size - 1 - l).qsort (· < ·)
        let own := own.foldl (fun acc l => if acc.back? == some l then acc else acc.push l) #[]
        some (.trim (gapsOf own.toList) .lean, stats)
      else some (.lean, stats)
  | .leaf (.closer _ keep) =>
      let (gaps, perm) := st.reads (keep.filter (· < st.pos.size)).toArray
      some (.close gaps perm, stats)
  | .reduce r ps => do
      let cases ← checkReductionFromG registry D st.next st.ctx r
      let n := st.pos.size
      let infos := cases.map (caseInfo st.ctx)
      let additive := infos.all (·.additive)
      let good := fun (idxs : Array Nat) =>
        let S := st.at idxs
        match checkReductionFromG registry D st.next S r with
        | some cs => casesGive additive infos S cs
        | none => false
      let all := Array.range n
      -- the choice: the kind's function where it gives the real cases, a minimization otherwise;
      -- the whole real context gives them
      let (idxs, tests) : Array Nat × Nat :=
        match (readsOf registry D st.ctx r).filter good with
        | some idxs => (idxs, 1)
        | none => if good #[] then (#[], 1) else shrink good all 64 1
      let S := st.at idxs
      let cs ← checkReductionFromG registry D st.next S r
      let sts := (infos.zip cs).map fun (info, c) =>
        let front := if additive then info.new else c.2
        let base := st.fctx.size + front.length - 1
        let pos := (info.ctx.zip info.aligned.toList).zipIdx.map fun ((x, a), k) =>
          match a with
          | some p => st.pos[p]!
          | none => if additive then base - k else base - (front.idxOf x)
        ({ next := info.supply, ctx := info.ctx, fctx := st.fctx ++ front.toArray.reverse
           pos := pos.toArray } : FrameSt Sig)
      let stats := stats.push
        { kind := reductionTag r, ctx := n, reads := idxs.size, whole := !additive, tests
          exact := idxs.size == n }
      let (fs, stats) ← frameOfList registry D trimLeaves sts ps stats
      let (gaps, perm) := st.reads idxs
      some (.reduce gaps perm (!additive) fs, stats)
/-- Companion of `frameOfFrom`: the cases of a reduction with their sub-plans. -/
partial def frameOfList (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (trimLeaves : Bool) :
    List (FrameSt Sig) → List (LeafPlan Sig) → Array FrameStat →
      Option (List Frame × Array FrameStat)
  | [], [], stats => some ([], stats)
  | st :: sts, p :: ps, stats => do
      let (f, stats) ← frameOfFrom registry D trimLeaves st stats p
      let (fs, stats) ← frameOfList registry D trimLeaves sts ps stats
      some (f :: fs, stats)
  | _, _, _ => none
end

/-- **The frame of `plan` checked from the supply `next` and the context `ctx`**, with its
nodes' statistics. -/
def frameOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (trimLeaves : Bool) (next : Supply)
    (ctx : Ctx Sig) (plan : LeafPlan Sig) : Option (Frame × Array FrameStat) :=
  frameOfFrom registry D trimLeaves (.start next ctx) #[] plan

/-- **The frame of a plan with the leaves `checkFramedFrom` returns with it**, encoded: what a
tactic states the kernel's check with.  `none` where there is no frame, compiled code's own run
of `checkFramedFrom` rejects it, or a leaf does not encode. -/
def frameData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (trimLeaves : Bool) (next : Supply)
    (ctx : Ctx Sig) (plan : LeafPlan Sig) :
    Option (Frame × List (List Checker.ConstraintD) × Array FrameStat) := do
  let (f, stats) ← frameOf registry D trimLeaves next ctx plan
  let leaves ← checkFramedFrom registry D next ctx f plan
  let ls ← leaves.mapM (Checker.encodeCtx registry)
  some (f, ls, stats)

end Tamalean.Engine.Refutation.Search
