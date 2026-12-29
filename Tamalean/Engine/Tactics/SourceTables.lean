module

public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Search.SourceUnfold
public import Tamalean.Engine.Proof.Sources.CaseDataKernelForm
public meta import Tamalean.Engine.Tactics.RefutationInteractive
public meta import Tamalean.Engine.Search.SourceUnfold
public meta import Tamalean.Engine.Tactics.KernelFormMore

/-!
# A model's source table, with its certificate

Tamarin precomputes a model's sources once.  The commands here do the same for a registry: they
compute the model's table of checked plans and emit it, with the certificate of every entry, as
declarations.

* `source_table T for registry` computes the table with the registry's redundancy criteria
  (`HasRedundancyCriteria`), certified over the traces they keep;
* `source_table_all_traces T for registry` computes it with the data of no criteria, certified
  over every trace; `goals`, `with` and `fuel` as for `source_table`, and
  `source_table_all_traces with [thm₁, …]` as `source_table with`, over every trace, registered as
  the model's sources over every trace;
* `source_table T for registry goals [q₁, …] with [thm₁, …] fuel n` computes, with the
  criteria, the entries of the goals `KU(q₁)`, … alone, each refined by the theorems `thm₁`, …
  as `source_table with` refines them (`Search.unfoldGoalsData`), with the fuel `n` for the search
  that drops a branch; `with` and `fuel` are optional;
* `source_table T for registry premises` (and `source_table_all_traces T for registry premises`)
  computes the entries of the registry's **premise goals** (`Search.unfoldPremiseTableData`): one
  per premise of a rule that is a protocol fact, Tamarin's sources of protocol facts
  (`protoGoals`, `Theory/Constraint/Solver/Sources.hs`).  Each entry's goal is the rule's node,
  and its plan solves the premise and then the producers' premises (`Search.unfoldPremiseEntry`).
  The table reaches the checker as premise sources (`SourceEntry.graphSourcesWithPremises`).
* `source_table with [thm₁, …]`, placed after the theorems, computes the model's whole table with
  its criteria, each entry refined by the theorems in the order listed
  (`Search.unfoldRefinedTableData`), as Tamarin refines every precomputed source by the model's
  sources lemmas when it loads a theory, and registers it as the model's sources for the later
  `certify` and step tactics, in place of the frontend's table (followed by the frontend's table
  of premise goals, where it made one).  It takes the theorems themselves:
  their statements say the model, and whether each holds over every trace or over the traces the
  criteria keep (`theoremLemmas`); the table is `<registry>_refinedTable`, or `T` with
  `source_table T with [...]`.

**What runs where.**  The unfolding (`Search.unfoldTableData`, `Search.unfoldGoalsData`,
`Search.unfoldRefinedTableData`) runs
compiled, in the elaborator, with the fuel and the premise depth of the options
`tamalean.sourceTableFuel` (default `0`, unless the command gives one) and
`tamalean.sourceTableDepth` (default `0`, until Tamarin's loop breakers), and hands over
signature-independent data, as the search hands over a plan to `certify`.  The
command rebuilds each entry as a literal term and emits:

* `T.entry<k>`, the entry (`SourceEntry`), a definition;
* `T.entry<k>_checks`, the plan checker's verdict `checkLeafPlan … = some leaves` on the literal
  start (the entry's seeds, if it has any, in front of its goal), plan and leaves, proved by
  reflexivity: the kernel evaluates the checker, and with it the reflected closer of every leaf
  a test of the search closes, on the constraints the search names; under `tamalean.check
  "native"` compiled code evaluates it instead, and under `"none"` it is `sorry`;
* `T.entry<k>_closed<j>`, one theorem per closed leaf in Lean's context, one only a test of a
  theory with a table of variants or a group closes, which has no reflected closer: no valuation
  realizes it on a valid trace (one the criteria keep), proved in Lean's context as `certify`
  proves such a leaf (`Leaf.closeLeaf`), on the part of the leaf a proof reads at most
  (`Search.leafKeepWide`);
* `T.entry<k>_checked`, the entry's certificate (`SourceEntry.CheckedOn`), from these and, for
  each seed, the theorem of its lemma (`ReusableLemma.seeded_holds`, with the lemma's certificate
  as `certify`'s `with` clause finds it, `lemmaCertificate`; `ReusableLemma.seeded_holdsOn` for a
  lemma over the traces the criteria keep, with its certificate over them, as `certify`'s
  `with_nonredundant` clause finds it, `lemmaCertificateOn`);
* `T`, the table, the list of its entries, and `T.checked`, the certificate of each of them: the
  hypothesis of `SourceEntry.graphSourcesExtendOn`.

**Entries outside the scope.**  The kernel decides of every entry whether it is in the
completeness statements' scope (`SourceEntry.scopeB`: its start, the seeds in front of the goal,
of formulas and sort conditions, no seed an atom, its plan's data, a node at the goal's slot in
every case, …).  Every table keeps every entry, and marks one outside the scope, in its
documentation (`T.entry<k>`) and in the measurements.  Each entry is a certified source, so
soundness does not depend on the scope, and an entry outside it still shortens the search.  The
scope bounds the completeness statements only: a statement about a model whose table has an entry
outside the scope takes the table of its entries in the scope (`ModelScope.graphSources`,
`TableScope.of_scopeB`; `Examples/Native/WireGuard/Completeness.lean`), and the search it speaks of solves
the other entries' goals by the rules, until the scope admits them.  An entry is outside the scope
where, say, its goal is the application of a symbol with a table of variants
(`KU(exp(?0, ?1))` over Diffie–Hellman), or where a seed is an atom.  An entry refined by lemmas is
in the scope where it passes the test, its seeds certified by the theorems it cites
(`Search.SeedsCertified.ofChecked` on `T.checked`).  A table of premise goals has no entry that
passes the test of an entry of a `KU` goal: its goal is a node.  The statements admit an entry of a
premise goal as a premise source where it passes a test of its own (`SourceEntry.premiseScopeB`:
among other things, the plan checker returns its leaves with the goal's side conditions and actions
behind them, from the goal with them behind it), which this command does not decide; a table each
of whose entries passes it is of the scope (`PremiseTableScope`, `GraphScope.ofTables`).

**A leaf Lean's automation does not close.**  A leaf a test of a theory judges closed, which has
no reflected closer, and that `omega` and `grind` do not close is emitted **open**: it is a case
of the entry, which is sound, and useless.  The command reports every such leaf, with the test
that judged it closed.  Nothing is assumed.

**Where it declines.**  The unfolding ends because a chain ends or waits at a message variable.
Over a theory that is no destructor layer over free constructors (an equational builtin), the
theory's own deconstruction rules apply to any term it does not tell apart, the chains multiply
up to the search's bound, and the table is too large to use.  The commands refuse such a
registry, by a test on the registry's own theory (`GTheory.structuralOrGroundLayerB`: every
symbol that is no destructor and has an argument is argument-wise, or the head of a ground
equation).  A destructor layer with ground equations, as with `builtins: signing`, passes it:
the ground equations bring no deconstruction rule (`c_verify` and `c_true` are constructions),
so the chains are those of the destructor equations.  The commands make the table anyway where
normal deduction is among the criteria (`normalDeductionAmong`: Diffie–Hellman and xor, with or
without ground equations), whose forbidden patterns close a deconstruction at a theory symbol
that Tamarin has no variant for and a `d_exp` step after another, so the chains end.  Over every
trace there are no criteria, and no table over such a theory.  A model over multiset union has
criteria without normal deduction (union elements), and no table of `KU` goals.  A table of
premise goals is made over any registry: its entries follow protocol facts, and have no chain.

**Seeds.**  A model's raw table is computed from bare goals: it seeds no lemma.  The entries of a
refined table, of goals asked for or of every goal, are computed with the theorems of `with` seeded
in front of each goal, in the order listed (`Search.goalSeeds`), each as the lemma its statement
asks for (`theoremLemmas`: `ReusableLemma.ofHolds`, `ofModuloHolds`, `ofTextbook` for a lemma over
every trace, `ofHoldsNonRedundant` for one over the traces the criteria keep, a sources lemma about
`KU`, say), so that the unfolding refines a partial deconstruction by their instances, as Tamarin
refines its raw sources with its sources lemmas. The kernel checks such an entry's plan from the
seeds and the goal, and its certificate cites each theorem.  The entries are certified over the
traces the criteria keep, so a lemma over those traces may seed them.  Over every trace
(`source_table_all_traces … with`) the entries are certified there, and only a lemma that holds on
every trace seeds them; one over the traces the criteria keep is refused.  The table cites the
theorems as they are: a theorem proved with `sorry` (while the user works on the others) makes the
table and every theorem proved with it depend on `sorryAx`, which the line reports in a warning.

A table reaches the tactics as graph sources (`SourceEntry.graphSources T`), registered as a
model's default (`DefaultGraphSourcesUnderCriteria`, `DefaultGraphSources`, with their
certificates `CertifiedGraphSourcesOn`, `CertifiedGraphSources`, from `T.checked` by
`SourceEntry.graphSourcesExtendOn`, `SourceEntry.graphSourcesExtendOn_all`), as the frontend
registers a model's tables, and as `source_table with` registers the table it refines.
-/

public meta section

open Tamalean.Spec

/-- **Measurements**, off by default: with `set_option tamalean.sourceTableStats true`, the
commands that emit a source table log, per entry, its cases, its closed leaves proved and those
emitted open, the time of the plan check and the time of the closed leaves' proofs, and
the command's total.  The kernel then checks every declaration before the next is made
(`Elab.async` off inside the command), so the times include its checks of the leaves' theorems. -/
register_option tamalean.sourceTableStats : Bool := {
  defValue := false
  descr := "`source_table` logs, per entry, its cases and closed leaves and the time of the \
    plan check and of the closed leaves' proofs (measurements only)"
}

/-- **The fuel of the search that drops a branch** when a table is computed
(`Search.dropPlan?`): with `0`, the default, the search takes only the steps that cost none
(`Memo.freeStep`).  On the models tried more fuel dropped nothing more, and only cost time. -/
register_option tamalean.sourceTableFuel : Nat := {
  defValue := 0
  descr := "the fuel of the search that drops a branch of a source table's entry (default 0: \
    only the steps that cost no fuel)"
}

/-- **The premise depth** when a table is computed.  Default `0`: the unfolding does as Tamarin's
precomputation of its sources (`solveAllSafeGoals`, `Theory/Constraint/Solver/Sources.hs`): it
solves every protocol-fact premise of every protocol step of a case that is no loop breaker,
through any number of edges, with one case per rule that produces it
(`Search.PremiseBound.breakers`).  With a depth above `0` the protocol-fact premises with at most
one producer are solved through at most this many edges from the receiving step, a step that
solves an action a seed brings counting as a sending step, one edge away (`Search.premiseSteps`,
`Search.singleProducerMove?`). -/
register_option tamalean.sourceTableDepth : Nat := {
  defValue := 0
  descr := "the premise depth when a source table is computed (default 0: every protocol-fact \
    premise that is no loop breaker, one case per producer, as Tamarin's sources); above 0: the \
    premises with at most one producer, through at most that many edges from the receiving step"
}

namespace Tamalean.Engine.Refutation.Interactive

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Tactic

/-- **The plan nodes the kernel checks in one declaration** when a table is emitted: the plan checks
of consecutive entries are one theorem, the conjunction of their equations, up to this many plan
nodes (an entry larger than that alone), and each entry's `_checks` is a projection of it.  The
kernel evaluates in each declaration what every entry's check reads of the model (its registry's
rules, its normalizer, its criteria), so a declaration per entry pays it once per entry: on
WireGuard, more than a short entry's own plan costs.  The kernel also keeps what it evaluates
until the end of the declaration, so a batch's memory grows with its plans: WireGuard's whole `KU`
table in one declaration took less time than a declaration per entry, but far more memory.
Hence a bound on a batch's plan nodes, not one declaration per table. -/
def sourceTableBatchNodes : Nat := 600

private unsafe def evalDataImpl (α : Type) [Inhabited α] (ty e : Expr) : MetaM α := do
  evalExpr α ty (← SearchCompiled.boxSymbols e)

/-- **The commands' bridge to the compiled search**: the value of `e`, of type `ty` (the expression
of `α`), computed by the compiled code (`evalExpr`).  Untrusted: the commands only read the data
it gives, and the kernel checks every declaration they make of it.  The one evaluator of this file:
the table's entries (`evalTable`) and the cases of a table with seeds (`emitTableCases`). -/
@[implemented_by evalDataImpl]
private def evalData (α : Type) [Inhabited α] (_ty _e : Expr) : MetaM α :=
  return default

/-- **Add and compile a definition of the table**, its value with every subterm nested 64
applications deep made a definition of its own (`cutDeep`), exported with it.  Lean's compiler
walks a value recursively, and a table's literals nest as deep as their longest list: a leaf of
some 500 constraints is a `List.cons` chain 545 applications deep, past the compiler's recursion
depth (SecureDrop's entry of `KU(~?0)`, refined by its three sources lemmas, stopped `source_table`
at the maximum recursion depth).  The value is the same; the kernel unfolds the definitions where
it reads it. -/
private def addAndCompileCut (name : Name) (type value : Expr) : MetaM Unit := do
  let (value, _) ← withExporting <| withDeclNameForAuxNaming name <| cutDeep value 64
  withExporting <| addAndCompile (.defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

private def evalTable (e : Expr) : MetaM (Except String (List Search.EntryData)) := do
  evalData (Except String (List Search.EntryData))
    (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``List #[mkConst ``Search.EntryData]]) e

/-- What the commands know of the registry a table is for: the signature, the registry, what the
kernel checks a plan with (`CheckerArgs`), the criteria the table is certified over (`none`: over
every trace), and the set of traces the certificate is over, as a predicate. -/
private structure TableArgs where
  sig : Expr
  /-- The destructors of the signature (`Destructors`), which every function of the proof library
  about the registry takes after `sig`. -/
  inst : Expr
  registry : Expr
  A : CheckerArgs
  criteria? : Option Expr
  NR : Expr
  /-- The table is certified over the traces the criteria keep on which the table's restrictions
  hold (`RedundancyCriteria.NonRedundantUnder`): it is refined by a lemma under restrictions. -/
  under : Bool := false

/-- The proof that no valuation realizes the leaf `cs` on a valid trace (one the criteria keep),
closed over the trace and its hypotheses: `∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
(R.NonRedundant dt →) CtxRealized registry dt leaf → False`, with its statement; `none` if
`omega` and `grind` do not close the leaf.  The leaf is closed on the part `keep` keeps of it
(`Search.leafKeepWide`), lifted to the leaf by `Leaf.ctxRealized_sublist`, as `certify` closes a
plan's leaves when the constraints their closing test needs are not enough (`Leaf.closeLeaf`). -/
private def closedLeafProof? (T : TableArgs) (cache : Leaf.Cache) (cs : List Expr)
    (keep : List Bool) : TermElabM (Option (Expr × Expr)) := do
  let cTy := mkApp (mkConst ``Constraint) T.sig
  let leaf := listE cTy cs
  -- the trace and its hypotheses are the proof library's, so they are named by their literal names
  let dtTy := mkApp2 (mkConst `Tamalean.Metatheory.GDetailedTrace) T.sig T.inst
  withLocalDeclD `dt dtTy fun dt => do
  withLocalDeclD `htr
    (← mkAppM `Tamalean.Engine.GRuleRegistry.DetailedTraces #[T.registry, dt]) fun htr => do
  withLocalDeclD `hfu (← mkAppM `Tamalean.Metatheory.GDetailedTrace.FreshUnique #[dt]) fun hfu => do
  let over (k : Array Expr → TermElabM (Option (Expr × Expr))) :
      TermElabM (Option (Expr × Expr)) :=
    match T.criteria? with
    | some R => do
        withLocalDeclD `hnonredundant
          (← mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundant #[R, dt]) fun hn => k #[hn]
    | none => k #[]
  over fun hns => do
    let realized := fun (l : Expr) =>
      mkAppN (mkConst `Tamalean.Metatheory.Refutation.Checker.CtxRealized)
        #[T.sig, T.inst, T.registry, T.A.C, dt, l]
    let (part, hpart?) ← if keep.all id then pure (leaf, none) else do
      let (sub, pf) ← sublistE cTy cs keep
      pure (sub, some pf)
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkArrow (realized part) (mkConst ``False))
    let closed ← IO.mkRef false
    discard <| Tactic.run m.mvarId! do
      if let .closed ← Leaf.closeLeaf cache m.mvarId! then closed.set true
      setGoals []
    unless ← closed.get do return none
    let proof ← instantiateMVars m
    let proof ← match hpart? with
      | none => pure proof
      | some hpart =>
          withLocalDeclD `h (realized leaf) fun h => do
            mkLambdaFVars #[h] (mkApp proof (mkAppN
              (mkConst `Tamalean.Metatheory.Refutation.Leaf.ctxRealized_sublist)
              #[T.sig, T.inst, T.registry, T.A.C, dt, part, leaf, hpart, h]))
    let xs := #[dt, htr, hfu] ++ hns
    let stmt ← mkForallFVars xs (← mkArrow (realized leaf) (mkConst ``False))
    return some (stmt, ← mkLambdaFVars xs proof)

/-- What the command says of one entry (`tamalean.sourceTableStats`). -/
private structure EntryStats where
  text : String
  nodes : Nat
  cases : Nat
  proved : Nat
  /-- The leaves emitted open, each with its position among the entry's leaves and the test that
  judged it closed. -/
  opened : List (Nat × String)
  checkMs : Nat
  leavesMs : Nat
  /-- Whether the kernel decided the entry is in the scope (`SourceEntry.scopeB`). -/
  inScope : Bool := true

/-- **An entry emitted but for its plan check and its certificate** (`emitEntry`): the statement of
its plan check `name_checks` with its proof, and what adds the check,
given a proof of it, and the certificate after it. -/
private structure PendingEntry where
  /-- The theorem of the plan check, `T.entry<k>_checks`. -/
  checks : Name
  /-- What the unfolding says of the entry (its goal), for an error. -/
  text : String
  nodes : Nat
  /-- `checkLeafPlan … = some leaves`. -/
  type : Expr
  /-- Its proof: by the kernel's evaluation (`evalEqProof`) under `tamalean.check "kernel"`, else
  by compiled code or `sorry`. -/
  proof : Expr
  /-- Adds `checks` with the proof given (`none`: it is added), then the certificate, and says
  what the command says of the entry, with the milliseconds of the plan check given. -/
  finish : Option Expr → Nat → TermElabM EntryStats

/-- **Emit one entry** `d` of a table as `name` (`T.entry<k>`), with its certificate
`name_checked`: the closed leaves first, each a theorem `name_closed<j>` or, where Lean's
automation does not close it, emitted open; then the entry, the plan checker's verdict on it from
its seeds and its goal (`name_checks`, checked as `tamalean.check` says), and the certificate from
these.  `seedsHold` has, for each seed of the entry in its order, a proof that it holds on every
valid trace of the certificate's set, under every valuation (`SourceEntry.CheckedOn.seedsHold`):
the theorem of the lemma seeded (`ReusableLemma.seeded_holds`).

The plan check and the certificate are left to the caller (`PendingEntry.finish`), which has the
kernel check the plans of several entries in one declaration (`checkPending`). -/
private def emitEntry (T : TableArgs) (sc : SymCtx) (cache : Leaf.Cache) (name : Name)
    (d : Search.EntryData) (seedsHold : Array Expr := #[]) : TermElabM PendingEntry := do
  let sig := T.sig
  let cTy := mkApp (mkConst ``Constraint) sig
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let suffixed := fun (s : String) => name.appendAfter s
  unless seedsHold.size == d.seeds.length do
    throwError "source_table: the entry of {d.text} has {d.seeds.length} seeds, and \
      {seedsHold.size} proofs that they hold"
  let goalCs ← d.goal.mapM fun c => constraintE sc c
  let goalE := listE cTy goalCs
  -- the seeds, as formula constraints in front of the goal, where the plan starts
  let seedCs ← d.seeds.mapM fun c => constraintE sc c
  let fmlTy := mkApp (mkConst ``NNFFormula) sig
  let seedsE := listE fmlTy (seedCs.map (·.appArg!))
  let startE := listE cTy (seedCs ++ goalCs)
  let planE ← leafPlanE sc d.plan
  -- the closed leaves, in Lean's context
  let t₀ ← IO.monoMsNow
  let mut leaves : Array (Expr × Bool) := #[]
  let mut closedThms : Array (Expr × Name) := #[]
  let mut opened : Array (Nat × String) := #[]
  for cs in d.leaves, reason in d.reasons, keep in d.keep, k in [0:d.leaves.length] do
    let cs ← cs.mapM fun c => constraintE sc c
    let leaf := listE cTy cs
    match reason with
    | none => leaves := leaves.push (leaf, false)
    | some c =>
        let thm := suffixed s!"_closed{closedThms.size}"
        match ← withDeclNameForAuxNaming thm (closedLeafProof? T cache cs keep) with
        | some (type, value) =>
            addDecl (.thmDecl { name := thm, levelParams := [], type, value })
            leaves := leaves.push (leaf, true)
            closedThms := closedThms.push (leaf, thm)
        | none =>
            leaves := leaves.push (leaf, false)
            opened := opened.push (k, c.name)
  let t₁ ← IO.monoMsNow
  -- the entry
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) ctxTy (mkConst ``Bool)
  let leavesE := listE pairTy <| leaves.toList.map fun (l, b) =>
    mkApp4 (mkConst ``Prod.mk [0, 0]) ctxTy (mkConst ``Bool) l (toExpr b)
  let guardE ← match d.fresh with
    | some q => pure (mkApp2 (mkConst ``honestFreshGuard) sig (← patE sc q))
    | none => pure (mkApp (mkConst ``SourceEntry.alwaysGuard) sig)
  let entryTy := mkApp (mkConst ``SourceEntry) sig
  addAndCompileCut name entryTy
    (mkAppN (mkConst ``SourceEntry.mk) #[sig, goalE, planE, leavesE, guardE, seedsE])
  let entry := mkConst name
  -- the plan checker's verdict, on the literal start, plan and leaves: under `tamalean.check
  -- "kernel"` the kernel evaluates it, or its kernel form (`evalEqProof`,
  -- `tamalean.kernelPrecompute`); never `checkTreeFrom`, which omits the `marksConstruction`
  -- guard an entry's certificate needs (`checkLeafPlan_reachedUnmarked`).  Under `"native"`
  -- compiled code evaluates it, and under `"none"` it is `sorry`
  let args := #[sig, T.inst, T.registry, T.A.C, T.A.E, T.A.D, startE, planE]
  let lhs := mkAppN (mkConst ``checkLeafPlan) args
  let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) ctxTy)
    (listE ctxTy (leaves.toList.map (·.1)))
  let checks := suffixed "_checks"
  let mode ← checkMode
  let t₂ ← IO.monoMsNow
  let (type, proof) ← match mode with
    | .kernel => pure (← mkEq lhs rhs, ← evalEqProof ``checkLeafPlan args rhs)
    | _ =>
        let chk := mkAppN (mkConst ``SourceEntry.checks)
          #[sig, T.inst, T.registry, T.A.C, T.A.E, T.A.D, entry]
        let h ← if mode == .native then
            try nativeTrue s!"the plan of the entry of {d.text}" chk
            catch e =>
              throwError "source_table: compiled code does not confirm the plan of the entry of \
                {d.text} (`checkLeafPlan` does not return the leaves the unfolding gives); this is \
                a bug of the unfolding\n{e.toMessageData}"
          else mkLabeledSorry (← mkEq chk (mkConst ``Bool.true)) (synthetic := false)
                 (unique := true)
        let value := mkAppN (mkConst `Tamalean.Engine.Refutation.Checker.SourceEntry.checks_eq)
          #[sig, T.inst, T.registry, T.A.C, T.A.E, T.A.D, entry, h]
        pure (← inferType value, value)
  -- outside "kernel", the plan check's time includes compiled code's
  let t₃ ← IO.monoMsNow
  let preMs := if mode == .kernel then 0 else t₃ - t₂
  -- the certificate, once the plan check is a theorem
  let finish (checksPf? : Option Expr) (checkMs : Nat) : TermElabM EntryStats := do
    if let some checksPf := checksPf? then
      addDecl (.thmDecl { name := checks, levelParams := [], type, value := checksPf })
    -- the certificate
    let certName := `Tamalean.Engine.Refutation.Checker.SourceEntry.CheckedOn
    let partial_ := mkAppN (mkConst (certName ++ `mk))
      #[sig, T.inst, T.registry, T.A.C, T.A.E, T.A.D, T.NR, entry, mkConst checks]
    let .forallE _ closedTy _ _ ← whnf (← inferType partial_)
      | throwError "source_table: unexpected type of `SourceEntry.CheckedOn.mk`"
    let closedPf ← forallBoundedTelescope closedTy (some 5) fun xs _ => do
      let #[l, hl, dt, hv, hn] := xs
        | throwError "source_table: unexpected statement of `SourceEntry.CheckedOn.closed`"
      let htr ← mkAppM ``And.left #[hv]
      let hfu ← mkAppM ``And.right #[hv]
      -- the trace the criteria keep, from the traces the table is certified over
      let hn ← if T.under then
          mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder.nonRedundant #[hn]
        else pure hn
      let pfs := closedThms.map fun (_, thm) =>
        mkAppN (mkConst thm) (#[dt, htr, hfu] ++ if T.criteria?.isSome then #[hn] else #[])
      let all ← mkMemForall T.registry dt sig (closedThms.map (·.1)) pfs
      mkLambdaFVars xs (mkApp2 all l hl)
    -- each seed holds, by the proof given for it, stated for the seed as emitted: the kernel checks
    -- that the proof's formula is the emitted one
    let .forallE _ seedsTy _ _ ← whnf (← inferType (mkApp partial_ closedPf))
      | throwError "source_table: unexpected type of `SourceEntry.CheckedOn.mk`"
    let seedsPf ← forallBoundedTelescope (← whnf seedsTy.consumeTypeAnnotations) (some 2)
        fun xs body => do
      let #[φ, _] := xs
        | throwError "source_table: unexpected statement of `SourceEntry.CheckedOn.seedsHold`"
      let P ← mkLambdaFVars #[φ] body
      let seeds := (seedCs.map (·.appArg!)).toArray
      let pfs ← (seeds.zip seedsHold).mapM fun (φ, pf) => mkExpectedTypeHint pf (P.beta #[φ])
      mkMemForallOf fmlTy P seeds pfs
    addDecl (.thmDecl {
      name := suffixed "_checked", levelParams := []
      type := mkAppN (mkConst certName)
        #[sig, T.inst, T.registry, T.A.C, T.A.E, T.A.D, T.NR, entry]
      value := mkApp2 partial_ closedPf seedsPf })
    return { text := d.text, nodes := d.nodes
             cases := (leaves.filter (!·.2)).size - opened.size
             proved := closedThms.size, opened := opened.toList
             checkMs := preMs + checkMs, leavesMs := t₁ - t₀ }
  return { checks, text := d.text, nodes := d.nodes, type, proof, finish }

/-- One entry's plan check, alone, in the theorem `name_checks`, and the entry's certificate. -/
private def finishAlone (p : PendingEntry) : TermElabM EntryStats := do
  let t₀ ← IO.monoMsNow
  try
    withOptions (fun o => Elab.async.set (maxHeartbeats.set o 0) false) <|
      addDecl (.thmDecl { name := p.checks, levelParams := [], type := p.type
                          value := p.proof })
  catch e =>
    throwError "source_table: the kernel does not confirm the plan of the entry of {p.text} \
      (`checkLeafPlan` does not return the leaves the unfolding gives); this is a bug of the \
      unfolding\n{e.toMessageData}"
  let t₁ ← IO.monoMsNow
  p.finish none (t₁ - t₀)

/-- **The kernel checks the plans of the entries `ps` in one declaration** `name`: the conjunction
of their plan checks, proved by the kernel's evaluation of each, so that what every check reads of
the model is evaluated once (`sourceTableBatchNodes`).  Each entry's `_checks` is then
the projection of the conjunction, and its certificate follows.  Where the kernel rejects the
conjunction, each entry is checked alone, which names the entry it rejects; outside `tamalean.check
"kernel"` too, where there is no evaluation to share. -/
private def finishBatch (name : Name) (ps : Array PendingEntry) : TermElabM (Array EntryStats) := do
  if ps.size ≤ 1 || (← checkMode) != .kernel then return ← ps.mapM finishAlone
  -- `a₀ ∧ (a₁ ∧ … aₙ)`, with its proof
  let last := ps.size - 1
  let some pl := ps[last]? | return #[]
  let (type, proof) := (ps.extract 0 last).foldr (init := (pl.type, pl.proof))
    fun p (b, pb) => (mkAnd p.type b, mkApp4 (mkConst ``And.intro) p.type b p.proof pb)
  let t₀ ← IO.monoMsNow
  let ok ← try
      withOptions (fun o => Elab.async.set (maxHeartbeats.set o 0) false) <|
        addDecl (.thmDecl { name, levelParams := [], type, value := proof })
      pure true
    catch _ => pure false
  let t₁ ← IO.monoMsNow
  unless ok do return ← ps.mapM finishAlone
  -- the projections: `.2.2….1`, and `.2.2….2` for the last
  let mut stats := #[]
  let mut rest := mkConst name
  let mut restTy := type
  for p in ps, i in [0:ps.size] do
    let pf ← if i == last then pure rest else do
      let some (a, b) := restTy.and? | throwError "source_table: unexpected batch statement"
      let pf := mkApp3 (mkConst ``And.left) a b rest
      rest := mkApp3 (mkConst ``And.right) a b rest
      restTy := b
      pure pf
    stats := stats.push (← p.finish (some pf) ((t₁ - t₀) / ps.size))
  return stats

/-- Whether the commands make a table for `registry`: its theory is a destructor layer over free
constructors, or one with ground equations (`GTheory.structuralOrGroundLayerB`, evaluated by the
kernel on the registry's own theory).  Ground equations add no deconstruction rule, so the chains
are those of the destructor equations.  The certificate of a table needs nothing of the carrier. -/
def structuralOrGroundLayer (sig registry : Expr) : MetaM Bool := do
  let D ← destructorsE registry
  let theory := mkApp4 (mkConst ``GRuleRegistry.theory) sig D registry (← carrierE registry)
  return (← kernelWhnf (mkApp3 (mkConst ``GTheory.structuralOrGroundLayerB) sig D theory)).isConstOf
    ``Bool.true

/-- The names of the forbidden patterns of normal deduction (`NormalDeduction.step`), which close
a deconstruction at a theory's symbol that Tamarin has no variant for, and a deconstruction at
`exp` of what another one at `exp` concluded (Tamarin's `forbiddenEdge`). -/
def normalDeductionPatterns : List String :=
  ["kdUnadmittedRule", "kdUnadmittedPremise", "kdTwice", "kuCancels"]

/-- **Normal deduction is among the registry's criteria** (`HasRedundancyCriteria`): their
forbidden patterns, evaluated, have normal deduction's (`normalDeductionPatterns`).  Its patterns
end the chains of a theory with deconstruction rules of its own: a deconstruction at a theory
symbol reads only what Tamarin's variants read, and none at `exp` follows another.  `false` for a
registry without criteria. -/
def normalDeductionAmong (registry : Expr) : MetaM Bool := do
  let names ← try
      let R ← mkAppOptM `Tamalean.Metatheory.HasRedundancyCriteria.criteria
        #[none, none, some registry, some (← carrierE registry), none]
      let pats ← mkAppM `Tamalean.Metatheory.RedundancyCriteria.patterns #[R]
      let .app _ elemTy ← whnfR (← inferType pats) | return false
      let name ← withLocalDeclD `p elemTy fun p => do
        mkLambdaFVars #[p] (← mkAppM `Tamalean.Metatheory.ForbiddenPattern.name #[p])
      evalStrings (← mkAppM ``List.map #[name, pats])
    catch _ => pure []
  return normalDeductionPatterns.all names.contains

/-- **What a theorem given to `source_table … with` proves**, read off its statement: the registry
the table is for, the constructor that makes a lemma ready to be seeded of it, and whether the lemma
holds on the traces the criteria keep only. -/
private structure TheoremLemma where
  registry : Expr
  /-- `ReusableLemma.ofHolds`, `ofModuloHolds`, `ofTextbook`, `ofHoldsNonRedundant`, or for a
  lemma under restrictions `ofHoldsRestricted`, `ofTextbookUnder`, `ofHoldsUnder`,
  `ofHoldsUnderNormalized`, `ofHoldsNonRedundantUnder`. -/
  ctor : Name
  nonRedundant : Bool
  /-- For a lemma under restrictions: the restrictions, the formula, and the theorem that
  certifies the lemma over the traces of a table under restrictions that contain its own
  (`ReusableLemma.ofTextbookUnder_holdsOnUnder` and the others). -/
  under? : Option (Expr × Expr × Name) := none

/-- Read a theorem's statement `ty` (`TheoremLemma`): a statement over every trace
(`TraceFormula.Holds`, `ModuloTheory.Holds`, against the registry's attacker, or against its
textbook attacker, `registry.textbook`, whose lemmas with a bridgeable formula
do), or over the traces the criteria keep (`TraceFormula.HoldsNonRedundant`,
`ModuloTheory.HoldsNonRedundant`), or one of these under restrictions
(`ModuloTheory.HoldsUnder`, against the registry's attacker or its textbook attacker,
`TraceFormula.HoldsUnder`, `TraceFormula.HoldsNonRedundantUnder`,
`ModuloTheory.HoldsNonRedundantUnder`).  A definition that states one, such as a lemma
`Lemmas.l` of a `.spthy` file, is unfolded, at most `fuel` times.  `none` for any other
statement. -/
private partial def readStatement (ty : Expr) (fuel : Nat := 8) : MetaM (Option TheoremLemma) := do
  let ty := (← instantiateMVars ty).consumeMData.headBeta
  let args := ty.getAppArgs
  let underArgs? (args : Array Expr) : Option (Expr × Expr) :=
    if args.size < 6 then none else some (args[args.size - 2]!, args[args.size - 1]!)
  -- the registry follows the signature and its destructors (`Destructors`)
  let lemma (ctor : Name) (nr : Bool) : Option TheoremLemma :=
    args[2]?.map fun r => { registry := r, ctor, nonRedundant := nr }
  match ty.getAppFn.constName? with
  | some `Tamalean.Engine.ModuloTheory.Holds =>
      let r := (args[2]?.getD ty).consumeMData
      if r.isAppOfArity `Tamalean.Engine.GRuleRegistry.textbook 4 then
        return some
          { registry := r.appFn!.appArg!, ctor := `Tamalean.Engine.ReusableLemma.ofTextbook
            nonRedundant := false }
      return lemma `Tamalean.Engine.ReusableLemma.ofModuloHolds false
  | some `Tamalean.Spec.TraceFormula.Holds =>
      -- a lemma of a model with restrictions, through its bridge: its formula under them
      let f := (args[4]?.getD ty).consumeMData
      if f.isAppOf `Tamalean.Spec.TraceFormula.restricted then
        let fargs := f.getAppArgs
        return (lemma `Tamalean.Engine.ReusableLemma.ofHoldsRestricted false).map
          ({ · with under? := some (fargs[fargs.size - 2]!, fargs[fargs.size - 1]!,
            `Tamalean.Engine.ReusableLemma.ofHoldsRestricted_holdsOnUnder) })
      return lemma `Tamalean.Engine.ReusableLemma.ofHolds false
  | some `Tamalean.Engine.ModuloTheory.HoldsNonRedundant
  | some `Tamalean.Spec.TraceFormula.HoldsNonRedundant =>
      return lemma `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundant true
  -- under restrictions: the restrictions and the formula are the last two arguments
  | some `Tamalean.Engine.ModuloTheory.HoldsUnder =>
      let some (Rs, ψ) := underArgs? args | return none
      let r := (args[2]?.getD ty).consumeMData
      if r.isAppOfArity `Tamalean.Engine.GRuleRegistry.textbook 4 then
        return some
          { registry := r.appFn!.appArg!, ctor := `Tamalean.Engine.ReusableLemma.ofTextbookUnder
            nonRedundant := false
            under? := some (Rs, ψ, `Tamalean.Engine.ReusableLemma.ofTextbookUnder_holdsOnUnder) }
      return (lemma `Tamalean.Engine.ReusableLemma.ofHoldsUnder false).map
        ({ · with under? := some (Rs, ψ, `Tamalean.Engine.ReusableLemma.ofHoldsUnder_holdsOnUnder) })
  | some `Tamalean.Spec.TraceFormula.HoldsUnder =>
      let some (Rs, ψ) := underArgs? args | return none
      return (lemma `Tamalean.Engine.ReusableLemma.ofHoldsUnderNormalized false).map
        ({ · with under? := some (Rs, ψ,
          `Tamalean.Engine.ReusableLemma.ofHoldsUnderNormalized_holdsOnUnder) })
  | some `Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder =>
      let some (Rs, ψ) := underArgs? args | return none
      return (lemma `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundantUnder true).map
        ({ · with under? := some (Rs, ψ,
          `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundantUnder_holdsOnUnder) })
  | _ =>
      if fuel == 0 then return none
      match ← unfoldDefinition? ty with
      | some ty' => readStatement ty' (fuel - 1)
      | none => return none

/-- **A theorem of `with`, as a lemma ready to be seeded**: the lemma, whether it holds on the
traces the criteria keep only, and, for a lemma under restrictions, its restrictions, its formula,
the theorem that certifies it over the traces of a table under restrictions that contain its own,
the theorem's proof, and the lemma's proof that its formula is closed. -/
private structure SeededLemma where
  L : Expr
  nonRedundant : Bool
  under? : Option (Expr × Expr × Name × Expr × Expr) := none

/-- **The theorems of `with`, as lemmas ready to be seeded**, in the order given: each made by the
constructor its statement asks for (`readStatement`), as a proof would write it
(`ReusableLemma.ofHoldsNonRedundant thm`), with whether it holds on the traces the criteria keep
only.  Each is about `registry?`, else about the registry of the first, which is returned; a
theorem about another is an error that names it, as is one over the traces the criteria keep for a
table over every trace (`overEveryTrace`).  A theorem that depends on `sorryAx` is reported in a
warning: the table cites it, so every theorem proved with the table depends on `sorryAx` too. -/
private def theoremLemmas (theorems : Array Syntax) (registry? : Option Expr)
    (overEveryTrace : Bool) : TermElabM (Option Expr × Array SeededLemma) := do
  let mut registry? := registry?
  let mut lemmas : Array SeededLemma := #[]
  for thm in theorems do
    let pf ← Term.withoutErrToSorry do
      let pf ← Term.elabTerm thm none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars pf
    -- a lemma of a model, through its bridge: the statement over the textbook registry
    let pf₀ := pf
    let pf ← Tamalean.Engine.Tactics.ModelBridge.bridgeProof "source_table" pf
    let bridged := !(pf == pf₀)
    let ty ← instantiateMVars (← inferType pf)
    let some st ← readStatement ty |
      throwErrorAt thm "source_table: `{thm}` states{indentExpr ty}\nwhich refines no table: \
        a table is refined by a lemma over every trace (`ModuloTheory.Holds`, against the \
        registry's attacker, its textbook attacker, as a lemma `Lemmas.l` of a `.spthy` file, \
        or `TraceFormula.Holds`) or over the traces the criteria keep \
        (`ModuloTheory.HoldsNonRedundant`, `TraceFormula.HoldsNonRedundant`), or by one of \
        these under restrictions (`ModuloTheory.HoldsUnder`, as a lemma of a `.spthy` file \
        with restrictions states it, `TraceFormula.HoldsUnder`, \
        `TraceFormula.HoldsNonRedundantUnder`, `ModuloTheory.HoldsNonRedundantUnder`)"
    let registry ← match registry? with
      | none => pure st.registry
      | some r => do
          unless ← withReducible (isDefEq r st.registry) do
            throwErrorAt thm "source_table: `{thm}` is about the registry{indentExpr st.registry}\n\
              and the table about{indentExpr r}"
          pure r
    registry? := some registry
    if overEveryTrace && st.nonRedundant then
      throwErrorAt thm "source_table: `{thm}` holds on the traces the criteria keep, and this \
        table is over every trace"
    if overEveryTrace && st.under?.isSome then
      throwErrorAt thm "source_table: `{thm}` holds on the traces its restrictions admit, and \
        this table is over every trace: a table refined under restrictions is certified over the \
        traces the criteria keep on which they hold, and read by `certify`"
    let lemmaTy ← mkAppMI ``ReusableLemma #[registry]
    let pfStx : Term ← if bridged then Lean.Elab.Term.exprToSyntax pf else pure ⟨thm⟩
    let L ← Term.elabTermEnsuringType (Syntax.mkApp (mkIdent (`_root_ ++ st.ctor)) #[pfStx]) lemmaTy
    Term.synthesizeSyntheticMVarsNoPostponing
    let L ← instantiateMVars L
    -- under restrictions: the proof, and the lemma's proof that its formula is closed
    let under? ← st.under?.mapM fun (Rs, ψ, cert) => do
      pure (← instantiateMVars Rs, ← instantiateMVars ψ, cert, pf, L.getAppArgs.back!)
    lemmas := lemmas.push { L, nonRedundant := st.nonRedundant, under? }
    -- a `sorry` in the theorem's proof, or in what it uses, but for the proofs of imported
    -- theorems, which the module system does not load
    let mut sorried := false
    for c in pf.getUsedConstants do
      if (← collectAxioms c (onUnresolved := .ignore)).contains ``sorryAx then sorried := true
    if sorried then
      logWarningAt thm m!"source_table: `{thm}` depends on `sorryAx`: the table cites it, so the \
        table and every theorem proved with it depend on `sorryAx` too"
  return (registry?, lemmas)

/-- **`e = lit` by the kernel's evaluation of `e`**, `lit` a literal the compiled code wrote: where
`tamalean.kernelPrecompute` is on and `e` has constants with copies or core twins
(`KernelForm.kernelFormOf`: the copies of `SourceEntry.caseDataOf` and `SourceEntry.cases`,
`CaseDataKernelForm.lean`), the kernel evaluates the copy `e'`, and `e' = e` turns its verdict into
one about `e`; otherwise `e` itself (`Eq.refl lit`).  On WireGuard the kernel checks the equation
of the source table's case data faster on the copy than on `e`. -/
private def evalEqByKernelForm (e lit : Expr) : MetaM Expr := do
  let some (e', h) ← (if !tamalean.kernelPrecompute.get (← getOptions) then pure none
      else Tamalean.Engine.KernelForm.kernelFormOf e)
    | mkExpectedTypeHint (← mkEqRefl lit) (← mkEq e lit)
  -- `h : e' = e`; the kernel evaluates `e'` against the literal
  let h₁ ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq e' lit)
  mkEqTrans (← mkEqSymm h) h₁

/-- **The cases of a table with seeds, written out**: for the table `T` of `registry`, where an
entry has seeds, `T_cases`, the list of its entries' cases (`SourceEntry.cases`) as literal
contexts, and `T_cases_eq : T.map SourceEntry.cases = T_cases`, which the kernel checks by
evaluation, once.  An entry with seeds computes its cases from its leaves (`SourceEntry.unseed`),
and the kernel would compute them again in every declaration that reads the table's graph
sources: on WireGuard, every piece of the plans of `auth_resp` and `auth_init`.  The registered
sources read the literal instead (`SourceEntry.graphSourcesWith`).  `none` for a table without
seeds, whose cases are its open leaves as they are, or where a case does not encode
(`Search.tableCasesData`). -/
private def emitTableCases (registry T : Name) : CommandElabM (Option (Name × Name)) :=
  liftTermElabM do
    let regE := mkConst registry
    let .app (.app (.const ``GRuleRegistry _) sig) D ← whnfR (← inferType regE) | return none
    let tE := mkConst T
    let casesDataTy ← mkAppM ``Option #[← mkAppM ``List #[← mkAppM ``List #[← mkAppM ``List
      #[mkConst ``ConstraintD]]]]
    let some cases ← evalData (Option (List (List (List ConstraintD)))) casesDataTy
      (← mkAppM ``Search.tableCasesData #[regE, tE]) | return none
    let sc ← mkSymCtx "source_table" sig regE
    let cTy := mkApp (mkConst ``Constraint) sig
    let ctxTy := mkApp (mkConst ``Ctx) sig
    let casesTy ← mkAppM ``List #[← mkAppM ``List #[ctxTy]]
    let mut entries := #[]
    for e in cases do
      let mut cs := #[]
      for c in e do
        cs := cs.push (listE cTy (← c.mapM fun x => constraintE sc x))
      entries := entries.push (listE ctxTy cs.toList)
    let tc := T.appendAfter "_cases"
    addAndCompileCut tc casesTy (listE (← mkAppM ``List #[ctxTy]) entries.toList)
    let tcEq := T.appendAfter "_cases_eq"
    let lhs ← mkAppM ``List.map #[mkApp2 (mkConst ``SourceEntry.cases) sig D, tE]
    let value ← evalEqByKernelForm lhs (mkConst tc)
    withOptions (fun o => Elab.async.set o false) <|
      addDecl (.thmDecl { name := tcEq, levelParams := [], type := ← mkEq lhs (mkConst tc)
                          value })
    return some (tc, tcEq)

/-- **Data of cases, written out**: `N_data`, the value of `spec` (a list of lists of `CaseData`)
as literals, computed by the compiled code (`Search.encodeCaseData`), and `N_data_eq : N_data =
spec`, which the kernel checks by evaluation, once.  Graph sources that read the data
(`SourceEntry.graphSourcesD`, `Exposure.graphSourceD`, `Exposure.headSourcesD`) read literals
where the kernel would otherwise compute them from every leaf in every declaration that reads the
sources.  Written once for a name: a second call reads the first's.  `none` where a case does not
encode. -/
private def emitCaseData (registry N : Name) (spec : Expr) : CommandElabM (Option (Name × Name)) :=
  liftTermElabM do
    let td := N.appendAfter "_data"
    let tdEq := N.appendAfter "_data_eq"
    if (← getEnv).contains tdEq then return some (td, tdEq)
    let regE := mkConst registry
    let .app (.app (.const ``GRuleRegistry _) sig) _ ← whnfR (← inferType regE) | return none
    let cdTy ← mkAppM ``List #[mkConst ``ConstraintD]
    let rowTy ← mkAppM ``Prod #[cdTy, ← mkAppM ``Prod #[cdTy,
      ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``Nat]]]
    let dataTy ← mkAppM ``Option #[← mkAppM ``List #[← mkAppM ``List #[rowTy]]]
    let some data ← evalData (Option (List (List (List ConstraintD × List ConstraintD × Nat × Nat))))
      dataTy (← mkAppM ``Search.encodeCaseData #[regE, spec]) | return none
    let sc ← mkSymCtx "source_table" sig regE
    let cTy := mkApp (mkConst ``Constraint) sig
    let dTy := mkApp (mkConst ``CaseData) sig
    let mut entries := #[]
    for e in data do
      let mut ds := #[]
      for (k, a, tc, slc) in e do
        let kE := listE cTy (← k.mapM fun x => constraintE sc x)
        let aE := listE cTy (← a.mapM fun x => constraintE sc x)
        ds := ds.push (mkAppN (mkConst ``CaseData.mk) #[sig, kE, aE, mkNatLit tc, mkNatLit slc])
      entries := entries.push (listE dTy ds.toList)
    let dsTy ← mkAppM ``List #[dTy]
    addAndCompileCut td (← mkAppM ``List #[dsTy]) (listE dsTy entries.toList)
    let value ← mkEqSymm (← evalEqByKernelForm spec (mkConst td))
    withOptions (fun o => Elab.async.set o false) <|
      addDecl (.thmDecl { name := tdEq, levelParams := [], type := ← mkEq (mkConst td) spec
                          value })
    return some (td, tdEq)

/-- **The data of a table's cases, written out** (`emitCaseData`): for the table `T` of
`registry`, whose cases are `cases` (an expression: the literal `T_cases` of a table with seeds,
or `T.map SourceEntry.cases`), `T_data`, the data of each case of each entry (`CaseData.of`), and
`T_data_eq : T_data = SourceEntry.caseDataOf T cases`.  The registered sources read the data
(`SourceEntry.graphSourcesD`). -/
private def emitTableData (registry T : Name) (cases : Expr) : CommandElabM (Option (Name × Name)) :=
  do emitCaseData registry T (← liftTermElabM (mkAppM ``SourceEntry.caseDataOf #[mkConst T, cases]))

/-- **Register a table as the model's sources** for the traces its criteria keep, which `certify`,
the step tactics and the search for a trace read (`DefaultGraphSourcesUnderCriteria`, at the
default priority, above the frontend's `mid`), with its certificate over those traces
(`CertifiedGraphSourcesOn`, from `T.checked` by `SourceEntry.graphSourcesExtendOn`).  The table of
the model's premise goals that the frontend makes beside the model's source table
(`<registry>_premiseTable`, the frontend's name for it) stays registered: it follows the
table (`SourceEntry.graphSourcesWithPremises`), as in the frontend's own registration, and the
certificate covers both (`GraphSource.extendsOn_append`).  A model file that registers graph
sources of its own after this overrides them, to put a source of its own in front of the table,
say.

With `overEveryTrace`, a table over every trace is registered so as the model's sources over every
trace, which `certify_all_traces` and the steps over every trace read (`DefaultGraphSources`,
with `CertifiedGraphSources`), followed by the frontend's table of premise goals over every trace
(`<registry>_premiseTableAll`); its certificate is the one over the traces no criteria keep, which
are every trace.

With `underRestrictions`, a table refined by lemmas under restrictions is registered as the
model's sources under its restrictions `T.restrictions` (`DefaultGraphSourcesUnderRestrictions`,
with `CertifiedGraphSourcesOn` over the traces the criteria keep on which they hold, from
`T.checked` by `SourceEntry.graphSourcesExtendOnUnder`), followed by the frontend's table of
premise goals, whose certificate over the criteria's traces holds there a fortiori
(`GraphSource.extendsOn_under`).  The model's sources under its criteria stay as they were: a lemma
`certify` does not enter with the restrictions on its trace reads them. -/
private def registerTable (registry T : Name) (overEveryTrace : Bool := false)
    (underRestrictions : Bool := false) : CommandElabM Unit := do
  let ns := "Tamalean.Engine.Refutation.Checker"
  let nsMeta := "Tamalean.Metatheory.Refutation.Checker"
  let reg := s!"_root_.{registry}"
  let t := s!"_root_.{T}"
  let R := if overEveryTrace then s!"(Tamalean.Metatheory.RedundancyCriteria.none (registry := {reg}))"
    else s!"(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := {reg}))"
  -- under restrictions: the table's restrictions, `T.restrictions`
  let Rs := s!"{t}.restrictions"
  let TP := registry.appendAfter (if overEveryTrace then "_premiseTableAll" else "_premiseTable")
  -- a table with seeds as graph sources with its entries' cases written out (`emitTableCases`)
  -- the cases of a table, `T.map SourceEntry.cases`
  let casesOfTable (T : Name) : MetaM Expr := do
    let .app (.app (.const ``GRuleRegistry _) sig) D ← whnfR (← inferType (mkConst registry))
      | throwError "source_table: no registry"
    pure (mkAppN (mkConst ``List.map [0, 0]) #[mkApp (mkConst ``SourceEntry) sig,
      mkApp (mkConst ``List [0]) (mkApp (mkConst ``Ctx) sig),
      mkApp2 (mkConst ``SourceEntry.cases) sig D, mkConst T])
  let tcs ← emitTableCases registry T
  -- the data of the table's cases written out (`emitTableData`), read by the checker
  let tdata ← emitTableData registry T (← match tcs with
    | some (tc, _) => pure (mkConst tc)
    | none => liftTermElabM (casesOfTable T))
  let (src, srcCert) ← match tcs, tdata with
    | some (tc, tcEq), some (td, tdEq) =>
        pure (s!"{ns}.SourceEntry.graphSourcesD false {t} _root_.{tc} _root_.{td} _root_.{tdEq}",
          s!"{ns}.SourceEntry.graphSourcesD_extendsOn_with (" ++
          (if underRestrictions then
            s!"{ns}.SourceEntry.graphSourcesWithExtendOnUnder {reg} {R} {Rs} {t}.checked \
              _root_.{tcEq}"
          else s!"{ns}.SourceEntry.graphSourcesWithExtendOn {reg} {R} {t}.checked _root_.{tcEq}")
          ++ ")")
    | none, some (td, tdEq) =>
        pure (s!"{ns}.SourceEntry.graphSourcesD false {t} (List.map {ns}.SourceEntry.cases {t}) \
            _root_.{td} _root_.{tdEq}",
          s!"{ns}.SourceEntry.graphSourcesD_extendsOn_with (" ++
          (if underRestrictions then
            s!"{ns}.SourceEntry.graphSourcesWithExtendOnUnder {reg} {R} {Rs} {t}.checked rfl"
          else s!"{ns}.SourceEntry.graphSourcesWithExtendOn {reg} {R} {t}.checked rfl")
          ++ ")")
    | some (tc, tcEq), none =>
        pure (s!"{ns}.SourceEntry.graphSourcesWith {t} _root_.{tc}",
          if underRestrictions then
            s!"{ns}.SourceEntry.graphSourcesWithExtendOnUnder {reg} {R} {Rs} {t}.checked \
              _root_.{tcEq}"
          else s!"{ns}.SourceEntry.graphSourcesWithExtendOn {reg} {R} {t}.checked _root_.{tcEq}")
    | none, none =>
        pure (s!"{ns}.SourceEntry.graphSources {t}",
          if underRestrictions then
            s!"{ns}.SourceEntry.graphSourcesExtendOnUnder {reg} {R} {Rs} {t}.checked"
          else s!"{ns}.SourceEntry.graphSourcesExtendOn {reg} {R} {t}.checked")
  let tpdata ← if (← getEnv).contains TP then
      emitTableData registry TP (← liftTermElabM (casesOfTable TP))
    else pure none
  let (S, cert) :=
    if (← getEnv).contains TP then
      let tp := s!"_root_.{TP}"
      let premCert0 := s!"{ns}.SourceEntry.graphSourcesWithPremisesExtendOn {reg} {R} {tp}.checked"
      let (premSrc, premCert) := match tpdata with
        | some (td, tdEq) =>
            (s!"{ns}.SourceEntry.graphSourcesD true {tp} (List.map {ns}.SourceEntry.cases {tp}) \
                _root_.{td} _root_.{tdEq}",
              s!"{ns}.SourceEntry.graphSourcesD_extendsOn_premises ({premCert0})")
        | none => (s!"{ns}.SourceEntry.graphSourcesWithPremises {tp}", premCert0)
      (s!"({src} ++ {premSrc})",
        s!"{ns}.GraphSource.extendsOn_append\n" ++
        s!"    ({srcCert})\n" ++
        (if underRestrictions then s!"    ({ns}.GraphSource.extendsOn_under ({premCert}) {Rs})"
          else s!"    ({premCert})"))
    else
      (s!"({src})", srcCert)
  let instances := if underRestrictions then
      [s!"instance : {nsMeta}.DefaultGraphSourcesUnderRestrictions {reg} :=\n  ⟨{Rs}, {S}⟩",
        s!"instance : {nsMeta}.CertifiedGraphSourcesOn {reg}\n    \
          (Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder {R} {Rs})\n    {S} :=\n  ⟨{cert}⟩"]
    else if overEveryTrace then
      [s!"instance : {ns}.DefaultGraphSources {reg} :=\n  ⟨{S}⟩",
        s!"instance : {nsMeta}.CertifiedGraphSources {reg}\n    {S} :=\n  ⟨{cert}⟩"]
    else
      [s!"instance : {ns}.DefaultGraphSourcesUnderCriteria {reg} :=\n  ⟨{S}⟩",
        s!"instance : {nsMeta}.CertifiedGraphSourcesOn {reg} {R}.NonRedundant\n    {S} :=\n  ⟨{cert}⟩"]
  for src in instances do
    match Parser.runParserCategory (← getEnv) `command src "<source_table>" with
    | .ok stx => elabCommand stx
    | .error e => throwError "source_table: could not register the table:\n{src}\n\nerror: {e}"

/-- **The commands' core**: compute the table of `registry` and emit it as `name`, with its
certificates (see the header); with `overEveryTrace`, computed with the data of no criteria and
certified over every trace.  With `goals?`, the table has the entries of those goals, each the
`KU` of a pattern; without, of every goal of the model's table.  The entries are refined by the
lemmas of `theorems`, in their order, each made from the theorem as its statement asks
(`theoremLemmas`: over every trace, or over the traces the criteria keep; see the header); with
`premises`, the entries of the registry's premise goals; `fuel?` is the fuel of the search that
drops a branch, else the option's.  Without `registryStx?` the registry is read off the theorems,
and without `name?` the table is `<registry>_refinedTable`; with `register`, the table is
registered as the model's sources for its criteria, or over every trace (`registerTable`).  The
table's name is returned (`tamalean.timing` names it in its line). -/
def sourceTableMade (name? : Option Name) (registryStx? : Option Syntax) (overEveryTrace : Bool)
    (goals? : Option Syntax := none) (fuel? : Option Nat := none)
    (theorems : Array Syntax := #[]) (premises : Bool := false) (register : Bool := false) :
    CommandElabM Name := do
  let t₀ ← IO.monoMsNow
  -- for the measurements every declaration is checked by the kernel before the next is made, so
  -- that the times are of the whole work
  let measured := tamalean.sourceTableStats.get (← getOptions)
  let sync := fun (o : Options) => if measured then Elab.async.set o false else o
  -- no heartbeat limit: the fuel and the premise depth bound the unfolding, which runs compiled,
  -- the leaves' closers have a budget each (`Leaf.leafHeartbeats`), and the kernel checks what
  -- the unfolding gives, within no limit either (`emitEntry`), as `certify`'s search runs
  -- (`evalCertifyUnlimited`).  `maxHeartbeats` is read into `Core.Context` when the command
  -- starts, so it is lifted there, as `unlimited` does.  WireGuard's tables took the command past
  -- the default limit, the unfolding and the closers' work on the thread's counter.
  let (stats, unfoldMs, name, registryName?, under) ← liftTermElabM <| withOptions sync <|
      withTheReader Core.Context (fun c => { c with maxHeartbeats := 0 }) do
    let given? ← registryStx?.mapM fun stx => do instantiateMVars (← Term.elabTerm stx none)
    -- the theorems the entries are refined by, as lemmas ready to be seeded, and the registry
    let (registry?, lemmas) ← theoremLemmas theorems given? overEveryTrace
    let some registry := registry?
      | throwError "source_table: no theorem to refine the table by"
    let registryName? := registry.consumeMData.constName?
    if register && registryName?.isNone then
      throwError "source_table: the theorems are about the registry{indentExpr registry}\nwhich \
        is no constant, so the table cannot be registered as its sources"
    let name ← match name?, registryName? with
      | some n, _ => pure n
      | none, some r =>
          pure (r.appendAfter (if overEveryTrace then "_refinedTableAll" else "_refinedTable"))
      | none, none => throwError "source_table: the theorems are about the \
          registry{indentExpr registry}\nwhich is no constant, so the table has no name of its \
          own: name it (`source_table T with [...]`)"
    -- a second line for one model, where the first named its table by default
    if (← getEnv).contains name then
      if name?.isNone then
        throwError "source_table: the model's refined table `{name}` exists already, made by \
          an earlier `source_table with` for this model; give this line a name of its own: \
          `source_table T with [...]`"
      throwError "source_table: `{name}` exists already; give the table another name"
    let regTy ← whnfR (← inferType registry)
    unless regTy.isAppOfArity ``GRuleRegistry 2 do
      throwError "source_table: expected a registry (`GRuleRegistry`), got{indentExpr registry}\n\
        of type{indentExpr regTy}"
    let (sig, dI) := (regTy.appFn!.appArg!, regTy.appArg!)
    unless (← getEnv).contains `Tamalean.Engine.Refutation.Checker.SourceEntry.CheckedOn do
      throwError "source_table: the certificate of a table entry (`SourceEntry.CheckedOn`) is \
        not imported (`import Tamalean`)"
    -- over a theory with deconstruction rules of its own, a table only where the criteria end
    -- the chains; a table of premise goals has no chain
    let theory := mkApp4 (mkConst ``GRuleRegistry.theory) sig dI registry (← carrierE registry)
    unless premises || (← structuralOrGroundLayer sig registry) do
      unless !overEveryTrace && (← normalDeductionAmong registry) do
        throwError "source_table: no table for this registry: its theory is no destructor layer \
          over free constructors, with ground equations or without, as with an equational \
          builtin (`GTheory.structuralOrGroundLayerB` is false), and normal deduction is not among \
          the criteria the table is computed with.  The deconstruction rules such a theory brings \
          apply to every term it does not tell apart, so the chains of an entry multiply up to \
          the search's bound on their steps, and the table is too large to use; normal deduction \
          ends them."
    let criteria? ← if overEveryTrace then pure none else do
      let R ← try
          mkAppOptM `Tamalean.Metatheory.HasRedundancyCriteria.criteria
            #[none, none, some registry, some (← carrierE registry), none]
        catch _ =>
          throwError "source_table: the registry has no redundancy criteria \
            (`HasRedundancyCriteria`); `source_table_all_traces` computes its table over every \
            trace"
      pure (some R)
    let A ← checkerArgs sig registry criteria?
    -- under restrictions: the table's restrictions are those of the first lemma under
    -- restrictions, written as a definition `T.restrictions`; every other lemma under
    -- restrictions has its restrictions among them, which the kernel decides
    let restrictions? ← match lemmas.findSome? (·.under?.map (·.1)) with
      | none => pure none
      | some Rs => do
          let rsName := name ++ `restrictions
          addAndCompileCut rsName (← mkAppM ``List #[mkApp (mkConst ``TraceFormula) sig]) Rs
          pure (some (mkConst rsName))
    let inProof := fun (Rs RsT : Expr) (thm : Syntax) => do
      let inE ← mkAppM `Tamalean.Spec.TraceFormula.restrictionsIn #[Rs, RsT]
      unless (← kernelWhnf inE).isConstOf ``Bool.true do
        throwErrorAt thm "source_table: `{thm}` is proved under restrictions that are not among \
          the table's, those of the first lemma under restrictions{indentExpr RsT}\nA table under \
          restrictions is certified over the traces on which they hold, and a lemma under others \
          need not hold there."
      mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq inE (mkConst ``Bool.true))
    let NR ← match criteria?, restrictions? with
      | some R, some RsT => mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundantUnder #[R, RsT]
      | some R, none => mkAppM `Tamalean.Metatheory.RedundancyCriteria.NonRedundant #[R]
      | none, _ => do
          let dtTy := mkApp2 (mkConst `Tamalean.Metatheory.GDetailedTrace) sig dI
          pure (.lam `dt dtTy (mkConst ``True) .default)
    let T : TableArgs := { sig, inst := dI, registry, A, criteria?, NR, under := restrictions?.isSome }
    let fuel := mkNatLit (fuel?.getD (tamalean.sourceTableFuel.get (← getOptions)))
    let depth := mkNatLit (tamalean.sourceTableDepth.get (← getOptions))
    -- the lemmas the entries are refined by, in the order given, each with its certificate:
    -- over every trace, or over the traces the criteria keep
    let lemmasE ← mkListLit (← mkAppMI ``ReusableLemma #[registry]) (lemmas.map (·.L)).toList
    let certs ← lemmas.mapIdxM fun i l => do
      let L := l.L
      match l.under?, criteria?, restrictions? with
      -- a lemma under restrictions, over the traces of the table under restrictions
      | some (Rs, ψ, cert, pf, hc), some R, some RsT =>
          let hin ← inProof Rs RsT theorems[i]!
          if cert == `Tamalean.Engine.ReusableLemma.ofTextbookUnder_holdsOnUnder then
            -- the bridge under restrictions, for a formula stuck-invariant under them
            let si ← mkAppM `Tamalean.Spec.TraceFormula.stuckInvariantB
              #[← mkAppM `Tamalean.Spec.TraceFormula.restricted #[Rs, ψ]]
            unless (← kernelWhnf si).isConstOf ``Bool.true do
              throwErrorAt theorems[i]! "source_table: `{theorems[i]!}` is a lemma against the \
                textbook attacker whose formula under its restrictions is not stuck-invariant \
                (`TraceFormula.stuckInvariantB`), so the bridge does not take it to the \
                registry's traces, which the table is certified over"
            let hφ ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
              (← mkEq si (mkConst ``Bool.true))
            mkAppM cert #[pf, hc, hφ, R, hin]
          else if cert == `Tamalean.Engine.ReusableLemma.ofHoldsNonRedundantUnder_holdsOnUnder then
            mkAppM cert #[pf, hc, hin]
          else mkAppM cert #[pf, hc, R, hin]
      | some _, _, _ => throwError "source_table: the lemma{indentExpr L}\nholds on the traces \
          its restrictions admit, and this table is over every trace"
      | none, _, _ =>
          if !l.nonRedundant then (lemmaCertificate L : MetaM Expr)
          else match criteria? with
            | some R => do
                let c ← lemmaCertificateOn R L
                match restrictions? with
                | some RsT => mkAppM `Tamalean.Engine.ReusableLemma.HoldsOn.under #[c, RsT]
                | none => pure c
            | none => throwError "source_table: the lemma{indentExpr L}\nholds on the traces the \
                criteria keep, and this table is over every trace"
    -- the unfolding runs compiled, here in the elaborator
    let D ← withSearchOptions A.D
    let refined := !lemmas.isEmpty
    let tableE ← match goals? with
      | none =>
          if premises then mkAppM ``Search.unfoldPremiseTableData #[registry, D, fuel, depth]
          else if refined then
            mkAppM ``Search.unfoldRefinedTableData #[registry, D, lemmasE, fuel, depth]
          else mkAppM ``Search.unfoldTableData #[registry, D, fuel, depth]
      | some stx => do
          let tsig := mkApp (mkConst ``GActionSignature.toGTermSignature)
            (mkApp (mkConst ``GProtocolSignature.toGActionSignature) sig)
          let patTy := mkApp (mkConst ``GTermSignature.GTermPattern) tsig
          let goals ← Term.elabTermEnsuringType stx (mkApp (mkConst ``List [0]) patTy)
          Term.synthesizeSyntheticMVarsNoPostponing
          mkAppM ``Search.unfoldGoalsData
            #[registry, D, ← instantiateMVars goals, lemmasE, fuel, depth]
    -- with `tamalean.searchCompiled`, an error where the search would run interpreted code
    Tamalean.Engine.SearchCompiled.checkSearchCompiled "source_table" tableE
    let tu₀ ← IO.monoMsNow
    let table ← match ← evalTable tableE with
      | .ok t => pure t
      | .error e => throwError "source_table: {e}"
    let tu₁ ← IO.monoMsNow
    let sc ← mkSymCtx "source_table" sig registry
    let cache ← Leaf.Cache.new
    let mut stats : Array EntryStats := #[]
    -- the kernel decides whether an entry is in the completeness statements' scope
    -- (`SourceEntry.scopeB`, in the proof library); the table keeps every entry, and marks one
    -- that is not: its certificate makes it a sound source all the same
    let scopeB := "Tamalean.Engine.Refutation.Checker.SourceEntry.scopeB".toName
    let checkScope := (← getEnv).contains scopeB
    let mut pending : Array (PendingEntry × Bool) := #[]
    let mut pendingNodes := 0
    let mut batches := 0
    for d in table, k in [0:table.length] do
      let entryName := name ++ Name.mkSimple s!"entry{k}"
      -- each seed holds: the seeded lemma's certificate (`ReusableLemma.seeded_holds`, or
      -- `seeded_holdsOn` for a lemma over the traces the criteria keep)
      let seedsHold ← d.seedLemmas.toArray.mapM fun (i, offM, offT) => do
        let some l := lemmas[i]? | throwError "source_table: a seed without its lemma"
        let L := l.L
        if !l.nonRedundant && l.under?.isNone then
          mkAppOptM `Tamalean.Engine.ReusableLemma.seeded_holds
            #[sig, dI, registry, none, L, certs[i]!, mkNatLit offM, mkNatLit offT, NR]
        else
          mkAppOptM `Tamalean.Engine.ReusableLemma.seeded_holdsOn
            #[sig, dI, registry, none, L, NR, certs[i]!, mkNatLit offM, mkNatLit offT]
      let p ← emitEntry T sc cache entryName d seedsHold
      let inScope ← if checkScope then do
          let v ← kernelWhnf (mkAppN (mkConst scopeB) #[sig, dI, theory, mkConst entryName])
          pure (v.isConstOf ``Bool.true)
        else pure true
      -- the mark of an entry outside the scope
      unless inScope do
        addDocStringCore entryName s!"An entry of the table `{name}` outside the completeness \
          statements' scope (`SourceEntry.scopeB` is false).  The table keeps it, a certified \
          source the search uses; {if premises then "the statements admit an entry of a table of \
            premise goals as a premise source where `SourceEntry.premiseScopeB` holds" else
            "a completeness statement about the model takes the table of its entries in the \
            scope"}."
      -- the plan checks of consecutive entries, up to `sourceTableBatchNodes` plan nodes, in one
      -- declaration (`finishBatch`)
      if !pending.isEmpty && pendingNodes + p.nodes > sourceTableBatchNodes then
        stats := stats ++ (← finishBatch (name ++ Name.mkSimple s!"checks{batches}")
          (pending.map (·.1))).zipWith (fun st (_, b) => { st with inScope := b }) pending
        batches := batches + 1
        pending := #[]
        pendingNodes := 0
      pending := pending.push (p, inScope)
      pendingNodes := pendingNodes + p.nodes
    unless pending.isEmpty do
      stats := stats ++ (← finishBatch (name ++ Name.mkSimple s!"checks{batches}")
        (pending.map (·.1))).zipWith (fun st (_, b) => { st with inScope := b }) pending
    -- the table, and the certificate of each of its entries
    let entryTy := mkApp (mkConst ``SourceEntry) sig
    let kept := Array.range table.length
    let entries := kept.map fun k => mkConst (name ++ Name.mkSimple s!"entry{k}")
    withExporting <| addAndCompile (.defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [0]) entryTy
      value := listE entryTy entries.toList, hints := .abbrev, safety := .safe })
    let P ← withLocalDeclD `e entryTy fun e => do
      mkLambdaFVars #[e]
        (mkAppN (mkConst `Tamalean.Engine.Refutation.Checker.SourceEntry.CheckedOn)
          #[sig, dI, registry, A.C, A.E, A.D, NR, e])
    let all ← mkMemForallOf entryTy P entries
      (kept.map fun k => mkConst (name ++ Name.mkSimple s!"entry{k}_checked"))
    addDecl (.thmDecl {
      name := name ++ `checked, levelParams := []
      type := ← withLocalDeclD `e entryTy fun e => do
        let mem ← mkAppM ``Membership.mem #[mkConst name, e]
        mkForallFVars #[e] (← mkArrow mem (P.beta #[e]))
      value := all })
    return (stats, tu₁ - tu₀, name, registryName?, restrictions?.isSome)
  let t₁ ← IO.monoMsNow
  -- the leaves the search judged closed that are emitted open
  let opened := stats.toList.flatMap fun s => s.opened.map fun (k, c) =>
    s!"  leaf {k + 1} of the entry of {s.text} (judged closed by {c})"
  unless opened.isEmpty do
    logInfo m!"source_table: {opened.length} of the leaves the search judged closed are not \
      closed by `omega` and `grind` (with the translation lemmas `tamalean_leaf`); they are \
      emitted open, as cases of their entries:\n{"\n".intercalate opened}"
  if tamalean.sourceTableStats.get (← getOptions) then
    let lines := stats.toList.map fun s =>
      s!"  {s.text}: plan of {s.nodes} nodes, {Search.plural s.cases "case" "cases"}, \
        {s.proved} closed leaves proved in {s.leavesMs} ms, {s.opened.length} emitted open, \
        plan checked in {s.checkMs} ms" ++
        (if s.inScope then "" else ", outside the scope")
    let sum := fun (f : EntryStats → Nat) => stats.foldl (fun n s => n + f s) 0
    logInfo m!"source_table: {Search.plural stats.size "entry" "entries"}, \
      {sum (·.cases)} cases, {sum (·.proved)} closed leaves proved, \
      {sum (·.opened.length)} emitted open, over \
      {if overEveryTrace then "every trace" else "non-redundant traces"}; the unfolding \
      {unfoldMs} ms, the plan checks {sum (·.checkMs)} ms, the closed leaves \
      {sum (·.leavesMs)} ms, the command {t₁ - t₀} ms\n{"\n".intercalate lines}"
  if register then
    if let some r := registryName? then
      registerTable r name overEveryTrace (underRestrictions := under)
  return name

/-- `sourceTableMade`, without the name. -/
def sourceTableCore (name? : Option Name) (registryStx? : Option Syntax) (overEveryTrace : Bool)
    (goals? : Option Syntax := none) (fuel? : Option Nat := none)
    (theorems : Array Syntax := #[]) (premises : Bool := false) (register : Bool := false) :
    CommandElabM Unit :=
  discard <| sourceTableMade name? registryStx? overEveryTrace goals? fuel? theorems premises
    register

/-- `source_table T for registry` — compute the source table of `registry` with its redundancy
criteria and emit it as `T`, a list of entries `T.entry<k>` (`SourceEntry`), with the certificate
of each entry over the traces the criteria keep (`T.entry<k>_checked`, `T.checked`): the kernel
evaluates the plan checker on each entry's plan, with the reflected closer of each leaf the
search judged closed, and a leaf only a test of a theory closes is a theorem proved in Lean's
context, or, where Lean's automation does not close it, emitted open and reported.  The table keeps
every entry, and marks one outside the completeness statements' scope in its documentation.

`source_table T for registry goals [q₁, …] with [thm₁, …] fuel n` — the table of the goals
`KU(q₁)`, … alone (`Search.patternGoal`: the goal of a fresh name for a metavariable), each
refined by the theorems `thm₁`, … as `source_table with` refines the model's table (below), with
the fuel `n` for the search that drops a branch; `with` and `fuel` are optional.  Such a table has
an entry for every goal asked for, in the completeness statements' scope or not, and is not
registered: it is for looking at entries.

`source_table T for registry premises` — the table of the registry's premise goals
(`Search.premiseGoals`): the entry of every premise of a rule that is a protocol fact, each kept;
the completeness statements admit an entry as a premise source where the kernel decides
`SourceEntry.premiseScopeB` (`PremiseTableScope`).  Registered as premise sources with
`SourceEntry.graphSourcesWithPremises`, certified by `SourceEntry.graphSourcesWithPremisesExtendOn`.
-/
syntax (name := sourceTableStx) "source_table " ident " for " term:max
  (&" goals " term:max)? (" with " "[" term,* "]")? (&" premises")? (&" fuel " num)? : command

/-- `source_table with [thm₁, …]` — **the model's table refined by proved theorems**, registered as
the sources the later `certify` and step tactics read, Tamarin's refined sources.  Placed after the
theorems, it takes them themselves:

```
theorem types : ModuloTheory.HoldsNonRedundant registry typesFormula := by certify by_induction
source_table with [types]
theorem secrecy : Lemmas.secrecy := by certify   -- reads the refined table
```

* each theorem is made a lemma ready to be seeded as its statement asks: over every trace
  (`ModuloTheory.Holds`, against the registry's attacker, its textbook attacker, as a lemma
  `Lemmas.l` of a `.spthy` file states it, or `TraceFormula.Holds`;
  `ReusableLemma.ofModuloHolds`, `ofTextbook`, `ofHolds`), or over the traces
  the criteria keep (`ModuloTheory.HoldsNonRedundant`, `TraceFormula.HoldsNonRedundant`;
  `ReusableLemma.ofHoldsNonRedundant`), a sources lemma about `KU`, say; a statement given by a
  definition (`Lemmas.l`) is unfolded;
* the model is the registry the theorems are about, the same for all (else an error names the odd
  one);
* the whole table (`Search.tableGoals`) is computed with the model's criteria, every entry starting
  from its goal with the lemmas seeded in front, in the order listed (`SourceEntry.seeds`), its
  partial deconstructions refined by their instances (`Search.refineMove?`,
  `Search.unfoldRefinedTableData`), and checked by the kernel on this line, its certificate citing
  each theorem (`ReusableLemma.seeded_holds`, `ReusableLemma.seeded_holdsOn`);
* the table is `<registry>_refinedTable` (`Dh.registry_refinedTable`), or `T` with
  `source_table T with [...]`, and every entry is kept, those outside the completeness statements'
  scope marked (`SourceEntry.scopeB`);
* it is registered as the model's sources for its criteria, in place of the frontend's table and
  followed by the frontend's table of premise goals where the frontend made one, for a model outside
  the completeness statements' scope (`registerTable`); a model file may register sources of its
  own after it, with a source of its own in front of the table;
* a theorem that depends on `sorryAx` is reported in a warning: the table and every theorem proved
  with it then depend on `sorryAx`. -/
syntax (name := sourceTableWithStx) "source_table " (ident)? " with " "[" term,* "]" : command

/-- `source_table_all_traces T for registry` — `source_table` with the data of no criteria: the
table over every trace, certified there.  Refused over a theory with deconstruction rules of its
own.  With `premises`, the table of the premise goals over every trace; with `goals [q₁, …]`, the
entries of the goals `KU(q₁)`, … alone; with `with [thm₁, …]`, each entry refined by the theorems,
which must hold on every trace (a theorem over the traces the criteria keep is refused, as
`certify_all_traces` refuses such a lemma); `fuel` as for `source_table`. -/
syntax (name := sourceTableAllTracesStx) "source_table_all_traces " ident " for " term:max
  (&" goals " term:max)? (" with " "[" term,* "]")? (&" premises")? (&" fuel " num)? : command

/-- `source_table_all_traces with [thm₁, …]` — `source_table with`, over every trace: the model's
whole table computed with the data of no criteria, each entry refined by the theorems, which must
hold on every trace (`ModuloTheory.Holds`, `TraceFormula.Holds`, against the registry's attacker,
or its textbook attacker), certified over every trace, and registered as the model's sources over
every trace (`DefaultGraphSources`, with `CertifiedGraphSources`), which `certify_all_traces` and
the steps over every trace read, in place of the frontend's table over every trace and followed by
its table of premise goals.  The table is `<registry>_refinedTableAll`, or `T` with
`source_table_all_traces T with [...]`.  Refused over a theory with deconstruction rules of its own,
as `source_table_all_traces` is: over every trace no criterion ends their chains. -/
syntax (name := sourceTableAllTracesWithStx)
  "source_table_all_traces " (ident)? " with " "[" term,* "]" : command

/-- `source_case_data N for registry := spec` — the data of cases `spec`, a list of lists of
`CaseData` of `registry`'s signature, written out as `N_data`, with `N_data_eq : N_data = spec`,
which the kernel checks once (`emitCaseData`).  The frontend writes the data of the model's tables
and of its exposure analysis so, and registers graph sources that read them
(`SourceEntry.graphSourcesD`, `Exposure.theoryGraphSourceD`, `Exposure.theoryHeadSourcesD`). -/
syntax (name := sourceCaseDataStx) "source_case_data " ident " for " ident " := " term : command

elab_rules : command
  | `(command| source_case_data $N:ident for $registry:ident := $spec) => do
      let r ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo registry
      let specE ← liftTermElabM do
        let e ← Term.elabTerm spec none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      discard <| emitCaseData r ((← getCurrNamespace) ++ N.getId) specE

/-- A `source_table` command, timed where `tamalean.timing` asks for it (`Timing.timedCommand`):
`made` or `failed`, under `name` in both lines; the end line gives the table made as `declaration`
where its name differs. -/
def timedSourceTable (command name : String) (k : CommandElabM Name) : CommandElabM Unit :=
  Tamalean.Engine.Timing.timedCommand command name "made" "failed" do
    return some (← k).toString

/-- The `name` of `tamalean.timing`'s lines for a table: `T` where it is written, else
`the refined table`. -/
def tableNameFor (T? : Option Name) : String :=
  match T? with
  | some T => T.toString
  | none => "the refined table"

elab_rules : command
  | `(command| source_table $T:ident for $registry
        $[goals $goals?]? $[with [$thms?,*]]? $[premises%$p]? $[fuel $fuel?]?) => do
      let name := (← getCurrNamespace) ++ T.getId
      timedSourceTable "source_table" name.toString do
        if goals?.isSome && p.isSome then
          throwError "source_table: a table is of the goals asked for (`goals`) or of the \
            premise goals (`premises`), not both"
        if p.isSome && thms?.isSome then
          throwError "source_table: a table of premise goals is refined by no theorem (`with`): \
            its entries follow protocol facts, and have no partial deconstruction to refine"
        if goals?.isNone && thms?.isSome then
          throwError "source_table: the model's whole table refined by theorems is \
            `source_table with [thm, …]`, which reads the model off the theorems and registers \
            the table as its sources; `with` here refines the entries of the goals asked for \
            (`goals`)"
        sourceTableMade (some name) (some registry) false goals?
          (fuel?.map (·.getNat)) ((thms?.map (·.getElems.map (·.raw))).getD #[])
          (premises := p.isSome)
  | `(command| source_table $[$T?:ident]? with [$thms,*]) => do
      let name? := (T?.map ((← getCurrNamespace) ++ ·.getId))
      timedSourceTable "source_table" (tableNameFor name?) do
        sourceTableMade name? none false
          (theorems := thms.getElems.map (·.raw)) (register := true)
  | `(command| source_table_all_traces $T:ident for $registry:term
        $[goals $goals?]? $[with [$thms?,*]]? $[premises%$p]? $[fuel $fuel?]?) => do
      let name := (← getCurrNamespace) ++ T.getId
      timedSourceTable "source_table_all_traces" name.toString do
        if goals?.isSome && p.isSome then
          throwError "source_table: a table is of the goals asked for (`goals`) or of the \
            premise goals (`premises`), not both"
        if p.isSome && thms?.isSome then
          throwError "source_table: a table of premise goals is refined by no theorem (`with`): \
            its entries follow protocol facts, and have no partial deconstruction to refine"
        if goals?.isNone && thms?.isSome then
          throwError "source_table: the model's whole table refined by theorems over every \
            trace is `source_table_all_traces with [thm, …]`, which reads the model off the \
            theorems and registers the table as its sources; `with` here refines the entries of \
            the goals asked for (`goals`)"
        sourceTableMade (some name) (some registry) true goals?
          (fuel?.map (·.getNat)) ((thms?.map (·.getElems.map (·.raw))).getD #[])
          (premises := p.isSome)
  | `(command| source_table_all_traces $[$T?:ident]? with [$thms,*]) => do
      let name? := (T?.map ((← getCurrNamespace) ++ ·.getId))
      timedSourceTable "source_table_all_traces" (tableNameFor name?) do
        sourceTableMade name? none true
          (theorems := thms.getElems.map (·.raw)) (register := true)

end Tamalean.Engine.Refutation.Interactive
