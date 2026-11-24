module

public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Engine.Search.SourceUnfold
public meta import Tamalean.Engine.Tactics.RefutationInteractive
public meta import Tamalean.Engine.Search.SourceUnfold

/-!
# A model's source table, with its certificate

Tamarin precomputes a model's sources once.  The commands here do the same for a registry: they
compute the model's table of checked plans and emit it, with the certificate of every entry, as
declarations.

* `source_table T for registry` computes the table with the registry's redundancy criteria
  (`HasRedundancyCriteria`), certified over the traces they keep;
* `source_table_all_traces T for registry` computes it with the data of no criteria, certified
  over every trace;
* `source_table T for registry goals [q₁, …] with [L₁, …] with_nonredundant [M₁, …] fuel n`
  computes, with the criteria, the entries of the goals `KU(q₁)`, … alone, each refined by the
  proved lemmas `L₁`, … that hold on every trace and `M₁`, … that hold on the traces the criteria
  keep (`Search.unfoldGoalsData`), with the fuel `n` for the search that drops a branch; `with`,
  `with_nonredundant` and `fuel` are optional;
* `source_table T for registry premises` (and `source_table_all_traces T for registry premises`)
  computes the entries of the registry's **premise goals** (`Search.unfoldPremiseTableData`): one
  per premise of a rule that is a protocol fact, Tamarin's sources of protocol facts
  (`protoGoals`, `Theory/Constraint/Solver/Sources.hs`).  Each entry's goal is the rule's node,
  and its plan solves the premise and then the producers' premises (`Search.unfoldPremiseEntry`).
  The table reaches the checker as premise sources (`SourceEntry.graphSourcesWithPremises`).
* `source_table T for registry with [L₁, …] with_nonredundant [M₁, …]`, without `goals`, computes
  the whole table with the criteria, each entry refined by the lemmas
  (`Search.unfoldRefinedTableData`), as Tamarin refines every precomputed source by the model's
  sources lemmas.

**What runs where.**  The unfolding (`Search.unfoldTableData`, `Search.unfoldGoalsData`,
`Search.unfoldRefinedTableData`) runs
compiled, in the elaborator, with the fuel and the premise depth of the options
`tamalean.sourceTableFuel` (default `0`, unless the command gives one) and
`tamalean.sourceTableDepth` (default `4`), and hands over signature-independent data, as the search hands over a plan to `certify`.  The
command rebuilds each entry as a literal term and emits:

* `T.entry<k>`, the entry (`SourceEntry`), a definition;
* `T.entry<k>_checks`, the plan checker's verdict `checkLeafPlan … = some leaves` on the literal
  start (the entry's seeds, if it has any, in front of its goal), plan and leaves, proved by
  reflexivity: the kernel evaluates the checker, and with it the reflected closer of every leaf
  a test of the search closes, on the constraints the search names;
* `T.entry<k>_closed<j>`, one theorem per closed leaf in Lean's context, one only a test of a
  theory with a table of variants or a group closes, which has no reflected closer: no valuation
  realizes it on a valid trace (one the criteria keep), proved in Lean's context as `certify`
  proves such a leaf (`Leaf.closeLeaf`), on the part of the leaf a proof reads at most
  (`Search.leafKeepWide`);
* `T.entry<k>_checked`, the entry's certificate (`SourceEntry.CheckedOn`), from these and, for
  each seed, the theorem of its lemma (`ReusableLemma.seeded_holds`, with the lemma's certificate
  as `certify`'s `with` clause finds it, `lemmaCertificate`; `ReusableLemma.seeded_holdsOn` for a
  lemma of `with_nonredundant`, with its certificate over the traces the criteria keep, as
  `certify`'s `with_nonredundant` clause finds it, `lemmaCertificateOn`);
* `T`, the table, the list of its entries, and `T.checked`, the certificate of each of them: the
  hypothesis of `SourceEntry.graphSourcesExtendOn`.

**Entries outside the scope.**  The kernel decides of every entry whether it is in the
completeness statements' scope (`SourceEntry.scopeB`: its goal of formulas and sort conditions,
its plan's data, a node at the goal's slot in every case, …).  Which of those that are not a table
keeps depends on the model:

* a model whose carrier is in the scope (`GTheory.scopeCarrierB`: structural, without a table of
  variants, a group or a commutative symbol) has a table without them: such an entry is emitted
  with its certificate but left out of `T`, and the search solves its goal by the rules; so the
  table is of the scope (`TableScope.of_scopeB`), where the model's evidence says that every rule
  concluding a `KU` logs it, and no model of the scope loses a completeness statement;
* a model outside the scope by its carrier (an equational builtin, or ground equations) keeps
  them: no completeness statement is about it (`ModelScope.scopeCarrierB`), and the entries are
  certified sources, so soundness does not depend on the scope.  Each such entry is marked, in
  its documentation (`T.entry<k>`) and in the measurements;
* a table of goals asked for, or refined by lemmas, keeps every entry, marked so too: an entry
  refined by lemmas, which has seeds, is outside the scope, as is the goal of a symbol with a table
  of variants;
* a table of premise goals keeps every entry too, and none is in the scope: its goal is a node,
  and the statements admit action sources only (`GraphScope`).

When the scope admits more carriers (Diffie–Hellman, say), `ModelScope.scopeCarrierB` stops
building, and such a model's entries are to be brought into the scope with it.

**A leaf Lean's automation does not close.**  A leaf a test of a theory judges closed, which has
no reflected closer, and that `omega` and `grind` do not close is emitted **open**: it is a case
of the entry, which is sound, and useless.  The command reports every such leaf, with the test
that judged it closed.  Nothing is assumed.

**Where it declines.**  The unfolding ends because a chain ends or waits at a message variable.
Over a theory that is no destructor layer over free constructors (`GTheory.constructorStructural`
is false: an equational builtin), the theory's own deconstruction rules apply to any term it
does not tell apart, the chains multiply up to the search's bound, and the table is too large to
use.  The commands refuse such a registry, unless it is a ground layer over a destructor layer
(`GroundBase`, with a structural base: `structuralOrGroundLayer`), as with `builtins: signing`:
the ground equations bring no deconstruction rule (`c_verify` and `c_true` are constructions), so
the chains are the base's; or unless normal deduction is among the criteria
(`normalDeductionAmong`: Diffie–Hellman and xor, with or without ground equations), whose
forbidden patterns close a deconstruction at a theory symbol that Tamarin has no variant for and
a `d_exp` step after another, so the chains end.  Over every trace there are no criteria, and
no table over such a theory.  A model over multiset union has criteria without normal deduction
(union elements), and no table of `KU` goals.  A table of premise goals is made over any
registry: its entries follow protocol facts, and have no chain.

**Seeds.**  A model's raw table is computed from bare goals: it seeds no lemma.  The entries of a
refined table, of goals asked for or of every goal, are computed with the lemmas of `with` seeded
in front of each goal (`Search.goalSeeds`),
so that the unfolding refines a partial deconstruction by their instances, as Tamarin refines its
raw sources with its sources lemmas.  The kernel checks such an entry's plan from the seeds and
the goal, and its certificate cites each lemma's theorem.  A sources lemma about `KU`, which holds
on the traces the criteria keep only (`ReusableLemma.HoldsOn`, proved by `certify` and made by
`ReusableLemma.ofHoldsNonRedundant`), is seeded by `with_nonredundant`, as in `certify`: the
entries are certified over those traces, so they may seed it, and `with` refuses it.  Over every
trace (`source_table_all_traces`) no lemma is seeded.

A table reaches the tactics as graph sources (`SourceEntry.graphSources T`), registered as a
model's default (`DefaultGraphSourcesUnderCriteria`, `DefaultGraphSources`, with their
certificates `CertifiedGraphSourcesOn`, `CertifiedGraphSources`, from `T.checked` by
`SourceEntry.graphSourcesExtendOn`, `SourceEntry.graphSourcesExtendOn_all`), as the frontend
registers a model's tables.
-/

public meta section

/-- **Measurements**, off by default: with `set_option tamalean.sourceTableStats true`, the
commands that emit a source table log, per entry, its cases, its closed leaves proved and those
emitted open, the kernel's time for the plan check and the time of the closed leaves' proofs, and
the command's total.  The kernel then checks every declaration before the next is made
(`Elab.async` off inside the command), so the times include its checks of the leaves' theorems. -/
register_option tamalean.sourceTableStats : Bool := {
  defValue := false
  descr := "`source_table` logs, per entry, its cases and closed leaves and the time of the \
    kernel's plan check and of the closed leaves' proofs (measurements only)"
}

/-- **The fuel of the search that drops a branch** when a table is computed
(`Search.dropOrKeep`): with `0`, the default, the search takes only the steps that cost none
(`Memo.freeStep`).  On the models tried more fuel dropped nothing more, and only cost time. -/
register_option tamalean.sourceTableFuel : Nat := {
  defValue := 0
  descr := "the fuel of the search that drops a branch of a source table's entry (default 0: \
    only the steps that cost no fuel)"
}

/-- **The premise depth** when a table is computed: the protocol-fact premises with at most one
producer are solved through at most this many edges from the receiving step
(`Search.singleProducerMove?`).  Default `4`. -/
register_option tamalean.sourceTableDepth : Nat := {
  defValue := 4
  descr := "how many edges from the receiving step the protocol-fact premises with at most one \
    producer are solved through, when a source table is computed (default 4)"
}

namespace Tamalean.Core.Refutation.Interactive

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Lean Lean.Meta Lean.Elab Lean.Elab.Command Lean.Elab.Tactic

private unsafe def evalTableImpl (e : Expr) : MetaM (Except String (List Search.EntryData)) := do
  evalExpr (Except String (List Search.EntryData))
    (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``List #[mkConst ``Search.EntryData]]) e

@[implemented_by evalTableImpl]
private def evalTable (_e : Expr) : MetaM (Except String (List Search.EntryData)) :=
  return .error "not evaluated"

/-- What the commands know of the registry a table is for: the signature, the registry, what the
kernel checks a plan with (`CheckerArgs`), the criteria the table is certified over (`none`: over
every trace), and the set of traces the certificate is over, as a predicate. -/
private structure TableArgs where
  sig : Expr
  registry : Expr
  A : CheckerArgs
  criteria? : Option Expr
  NR : Expr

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
  let dtTy ← mkAppM `Tamalean.Core.GDetailedTrace #[T.sig]
  withLocalDeclD `dt dtTy fun dt => do
  withLocalDeclD `htr
    (← mkAppM `Tamalean.Core.GRuleRegistry.DetailedTraces #[T.registry, dt]) fun htr => do
  withLocalDeclD `hfu (← mkAppM `Tamalean.Core.GDetailedTrace.FreshUnique #[dt]) fun hfu => do
  let over (k : Array Expr → TermElabM (Option (Expr × Expr))) :
      TermElabM (Option (Expr × Expr)) :=
    match T.criteria? with
    | some R => do
        withLocalDeclD `hnonredundant
          (← mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R, dt]) fun hn => k #[hn]
    | none => k #[]
  over fun hns => do
    let realized := fun (l : Expr) =>
      mkAppN (mkConst `Tamalean.Core.Refutation.Checker.CtxRealized) #[T.sig, T.registry, dt, l]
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
              (mkConst `Tamalean.Core.Refutation.Leaf.ctxRealized_sublist)
              #[T.sig, T.registry, dt, part, leaf, hpart, h]))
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
  kernelMs : Nat
  leavesMs : Nat
  /-- Whether the kernel decided the entry is in the scope (`SourceEntry.scopeB`). -/
  inScope : Bool := true
  /-- Whether the table has the entry. -/
  kept : Bool := true

/-- **Emit one entry** `d` of a table as `name` (`T.entry<k>`), with its certificate
`name_checked`: the closed leaves first, each a theorem `name_closed<j>` or, where Lean's
automation does not close it, emitted open; then the entry, the plan checker's verdict on it from
its seeds and its goal (`name_checks`, which the kernel evaluates), and the certificate from
these.  `seedsHold` has, for each seed of the entry in its order, a proof that it holds on every
valid trace of the certificate's set, under every valuation (`SourceEntry.CheckedOn.seedsHold`):
the theorem of the lemma seeded (`ReusableLemma.seeded_holds`). -/
private def emitEntry (T : TableArgs) (sc : SymCtx) (cache : Leaf.Cache) (name : Name)
    (d : Search.EntryData) (seedsHold : Array Expr := #[]) : TermElabM EntryStats := do
  let sig := T.sig
  let cTy := mkApp (mkConst ``Constraint) sig
  let ctxTy := mkApp (mkConst ``Ctx) sig
  let suffixed := fun (s : String) => name.appendAfter s
  unless seedsHold.size == d.seeds.length do
    throwError "source_table: the entry of {d.text} has {d.seeds.length} seeds, and \
      {seedsHold.size} proofs that they hold"
  let goalCs ← d.goal.mapM fun c => constraintE sc T.registry c
  let goalE := listE cTy goalCs
  -- the seeds, as formula constraints in front of the goal, where the plan starts
  let seedCs ← d.seeds.mapM fun c => constraintE sc T.registry c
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
    let cs ← cs.mapM fun c => constraintE sc T.registry c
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
  let patTy := mkApp (mkConst ``GProtocolSignature.GTermPattern) sig
  let guardE ← match d.fresh with
    | some q => pure (mkApp2 (mkConst ``honestFreshGuard) sig (← patE sc q))
    | none =>
        pure (.lam `θ (← mkArrow (mkConst ``TermMetaId) patTy)
          (.lam `ctx ctxTy (mkConst ``Bool.true) .default) .default)
  let entryTy := mkApp (mkConst ``SourceEntry) sig
  withExporting <| addAndCompile (.defnDecl {
    name, levelParams := [], type := entryTy
    value := mkAppN (mkConst ``SourceEntry.mk) #[sig, goalE, planE, leavesE, guardE, seedsE]
    hints := .abbrev, safety := .safe })
  let entry := mkConst name
  -- the plan checker's verdict, on the literal start, plan and leaves: the kernel evaluates it
  let lhs := mkAppN (mkConst ``checkLeafPlan) #[sig, T.registry, T.A.E, T.A.D, startE, planE]
  let rhs := mkApp2 (mkConst ``Option.some [0]) (mkApp (mkConst ``List [0]) ctxTy)
    (listE ctxTy (leaves.toList.map (·.1)))
  let checks := suffixed "_checks"
  let t₂ ← IO.monoMsNow
  try
    withOptions (fun o => Elab.async.set (maxHeartbeats.set o 0) false) <|
      addDecl (.thmDecl { name := checks, levelParams := [], type := ← mkEq lhs rhs
                          value := ← mkEqRefl rhs })
  catch e =>
    throwError "source_table: the kernel does not confirm the plan of the entry of {d.text} \
      (`checkLeafPlan` does not return the leaves the unfolding gives); this is a bug of the \
      unfolding\n{e.toMessageData}"
  let t₃ ← IO.monoMsNow
  -- the certificate
  let certName := `Tamalean.Core.Refutation.Checker.SourceEntry.CheckedOn
  let partial_ := mkAppN (mkConst (certName ++ `mk))
    #[sig, T.registry, T.A.E, T.A.D, T.NR, entry, mkConst checks]
  let .forallE _ closedTy _ _ ← whnf (← inferType partial_)
    | throwError "source_table: unexpected type of `SourceEntry.CheckedOn.mk`"
  let closedPf ← forallBoundedTelescope closedTy (some 5) fun xs _ => do
    let #[l, hl, dt, hv, hn] := xs
      | throwError "source_table: unexpected statement of `SourceEntry.CheckedOn.closed`"
    let htr ← mkAppM ``And.left #[hv]
    let hfu ← mkAppM ``And.right #[hv]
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
    type := mkAppN (mkConst certName) #[sig, T.registry, T.A.E, T.A.D, T.NR, entry]
    value := mkApp2 partial_ closedPf seedsPf })
  return { text := d.text, nodes := d.nodes
           cases := (leaves.filter (!·.2)).size - opened.size
           proved := closedThms.size, opened := opened.toList
           kernelMs := t₃ - t₂, leavesMs := t₁ - t₀ }

/-- Whether the commands make a table for `registry`: its theory is a destructor layer over free
constructors (`GTheory.constructorStructural`), or it declares a model without its ground
equations whose theory is one (`GroundBase registry base`).  A ground layer adds no
deconstruction rule (the two registries have the same rules: `GroundBase.rules_eq`), so its
chains are the base's.  The certificate of a table needs nothing of the carrier. -/
def structuralOrGroundLayer (sig registry : Expr) : MetaM Bool := do
  let structural := fun (r : Expr) => do
    let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig r
    return (← kernelWhnf (mkApp2 (mkConst ``GTheory.constructorStructural) sig theory)).isConstOf
      ``Bool.true
  if ← structural registry then return true
  let base ← mkFreshExprMVar (mkApp (mkConst ``GRuleRegistry) sig)
  let some _ ← synthInstance? (mkApp3 (mkConst ``GroundBase) sig registry base) | return false
  structural (← instantiateMVars base)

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
      let R ← mkAppOptM `Tamalean.Core.HasRedundancyCriteria.criteria #[none, some registry, none]
      let pats ← mkAppM `Tamalean.Core.RedundancyCriteria.patterns #[R]
      let .app _ elemTy ← whnfR (← inferType pats) | return false
      let name ← withLocalDeclD `p elemTy fun p => do
        mkLambdaFVars #[p] (← mkAppM `Tamalean.Core.ForbiddenPattern.name #[p])
      evalStrings (← mkAppM ``List.map #[name, pats])
    catch _ => pure []
  return normalDeductionPatterns.all names.contains

/-- **The commands' core**: compute the table of `registry` and emit it as `name`, with its
certificates (see the header); with `overEveryTrace`, computed with the data of no criteria and
certified over every trace.  With `goals?`, the table has the entries of those goals, each the
`KU` of a pattern, refined by the lemmas of `lemmas?`, which hold on every trace, and of
`nrLemmas?`, which hold on the traces the criteria keep (see the header); with `premises`, the
entries of the registry's premise goals; `fuel?` is the fuel of the search that drops a branch,
else the option's. -/
def sourceTableCore (name : Name) (registryStx : Syntax) (overEveryTrace : Bool)
    (goals? lemmas? : Option Syntax := none) (fuel? : Option Nat := none)
    (nrLemmas? : Option Syntax := none) (premises : Bool := false) : CommandElabM Unit := do
  let t₀ ← IO.monoMsNow
  -- for the measurements every declaration is checked by the kernel before the next is made, so
  -- that the times are of the whole work
  let measured := tamalean.sourceTableStats.get (← getOptions)
  let sync := fun (o : Options) => if measured then Elab.async.set o false else o
  let (stats, unfoldMs) ← liftTermElabM <| withOptions sync do
    let registry ← instantiateMVars (← Term.elabTerm registryStx none)
    let regTy ← whnfR (← inferType registry)
    unless regTy.isAppOfArity ``GRuleRegistry 1 do
      throwError "source_table: expected a registry (`GRuleRegistry`), got{indentExpr registry}\n\
        of type{indentExpr regTy}"
    let sig := regTy.appArg!
    unless (← getEnv).contains `Tamalean.Core.Refutation.Checker.SourceEntry.CheckedOn do
      throwError "source_table: the certificate of a table entry (`SourceEntry.CheckedOn`) is \
        not imported (`import Tamalean.Core`)"
    -- over a theory with deconstruction rules of its own, a table only where the criteria end
    -- the chains; a table of premise goals has no chain
    let theory := mkApp2 (mkConst ``GRuleRegistry.theory) sig registry
    unless premises || (← structuralOrGroundLayer sig registry) do
      unless !overEveryTrace && (← normalDeductionAmong registry) do
        throwError "source_table: no table for this registry: its theory is no destructor layer \
          over free constructors (`GTheory.constructorStructural` is false), as with an \
          equational builtin, nor a ground layer over one (`GroundBase`), and normal deduction \
          is not among the criteria the table is computed with.  The deconstruction rules such \
          a theory brings apply to every term it does not tell apart, so the chains of an entry \
          multiply up to the search's bound on their steps, and the table is too large to use; \
          normal deduction ends them."
    let criteria? ← if overEveryTrace then pure none else do
      let R ← try
          mkAppOptM `Tamalean.Core.HasRedundancyCriteria.criteria #[none, some registry, none]
        catch _ =>
          throwError "source_table: the registry has no redundancy criteria \
            (`HasRedundancyCriteria`); `source_table_all_traces` computes its table over every \
            trace"
      pure (some R)
    let A ← checkerArgs sig registry criteria?
    let NR ← match criteria? with
      | some R => mkAppM `Tamalean.Core.RedundancyCriteria.NonRedundant #[R]
      | none => do
          let dtTy ← mkAppM `Tamalean.Core.GDetailedTrace #[sig]
          pure (.lam `dt dtTy (mkConst ``True) .default)
    let T : TableArgs := { sig, registry, A, criteria?, NR }
    let fuel := mkNatLit (fuel?.getD (tamalean.sourceTableFuel.get (← getOptions)))
    let depth := mkNatLit (tamalean.sourceTableDepth.get (← getOptions))
    -- the lemmas the entries are refined by, each with its certificate: those of `with` over
    -- every trace, then those of `with_nonredundant` over the traces the criteria keep
    let lemmaTy ← mkAppM ``List #[← mkAppM ``ReusableLemma #[registry]]
    let elabList := fun (stx? : Option Syntax) => do
      let e ← match stx? with
        | some stx => instantiateMVars (← Term.elabTermEnsuringType stx lemmaTy)
        | none => mkListLit (← mkAppM ``ReusableLemma #[registry]) []
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let allE ← elabList lemmas?
    let nrE ← elabList nrLemmas?
    let lemmasE ← mkAppM ``List.append #[allE, nrE]
    let nAll := (← peelList allE).size
    let lemmas := (← peelList allE) ++ (← peelList nrE)
    let certs ← lemmas.mapIdxM fun i L =>
      if i < nAll then (lemmaCertificate L : MetaM Expr)
      else match criteria? with
        | some R => lemmaCertificateOn R L
        | none => throwError "source_table: the lemmas of `with_nonredundant` hold on the \
            traces the criteria keep, and this table is over every trace"
    -- the unfolding runs compiled, here in the elaborator
    let D ← withSearchOptions A.D
    let refined := lemmas?.isSome || nrLemmas?.isSome
    let tableE ← match goals? with
      | none =>
          if premises then mkAppM ``Search.unfoldPremiseTableData #[registry, D, fuel, depth]
          else if refined then
            mkAppM ``Search.unfoldRefinedTableData #[registry, D, lemmasE, fuel, depth]
          else mkAppM ``Search.unfoldTableData #[registry, D, fuel, depth]
      | some stx => do
          let patTy := mkApp (mkConst ``GProtocolSignature.GTermPattern) sig
          let goals ← Term.elabTermEnsuringType stx (mkApp (mkConst ``List [0]) patTy)
          Term.synthesizeSyntheticMVarsNoPostponing
          mkAppM ``Search.unfoldGoalsData
            #[registry, D, ← instantiateMVars goals, lemmasE, fuel, depth]
    let tu₀ ← IO.monoMsNow
    let table ← match ← evalTable tableE with
      | .ok t => pure t
      | .error e => throwError "source_table: {e}"
    let tu₁ ← IO.monoMsNow
    let sc ← mkSymCtx "source_table" sig registry
    let cache ← Leaf.Cache.new
    let mut stats : Array EntryStats := #[]
    let mut kept : Array Nat := #[]
    -- the kernel decides whether an entry is in the completeness statements' scope
    -- (`SourceEntry.scopeB`, in the proof library); an entry that is not stays in a table of goals
    -- asked for, and in the table of a model outside the scope by its carrier
    -- (`GTheory.scopeCarrierB` false); it is left out of the table of a model whose carrier is in
    -- the scope, so that that table is of the scope
    let scopeB := "Tamalean.Core.Refutation.Checker.SourceEntry.scopeB".toName
    let checkScope := (← getEnv).contains scopeB
    let carrierB := "Tamalean.Core.GTheory.scopeCarrierB".toName
    let keepOutside ← if goals?.isSome || premises || refined then pure true
      else if (← getEnv).contains carrierB then do
        let v ← kernelWhnf (mkAppN (mkConst carrierB) #[sig, theory])
        pure (v.isConstOf ``Bool.false)
      else pure false
    for d in table, k in [0:table.length] do
      let entryName := name ++ Name.mkSimple s!"entry{k}"
      -- each seed holds: the seeded lemma's certificate (`ReusableLemma.seeded_holds`, or
      -- `seeded_holdsOn` for a lemma of `with_nonredundant`)
      let seedsHold ← d.seedLemmas.toArray.mapM fun (i, offM, offT) => do
        let some L := lemmas[i]? | throwError "source_table: a seed without its lemma"
        if i < nAll then
          mkAppOptM `Tamalean.Core.ReusableLemma.seeded_holds
            #[sig, registry, L, certs[i]!, mkNatLit offM, mkNatLit offT, NR]
        else
          mkAppOptM `Tamalean.Core.ReusableLemma.seeded_holdsOn
            #[sig, registry, L, NR, certs[i]!, mkNatLit offM, mkNatLit offT]
      let st ← emitEntry T sc cache entryName d seedsHold
      let inScope ← if checkScope then do
          let v ← kernelWhnf (mkAppN (mkConst scopeB) #[sig, theory, mkConst entryName])
          pure (v.isConstOf ``Bool.true)
        else pure true
      if inScope || keepOutside then kept := kept.push k
      -- the mark of an entry the table keeps outside the scope
      unless inScope || !keepOutside do
        addDocStringCore entryName s!"An entry of the table `{name}` outside the completeness \
          statements' scope (`SourceEntry.scopeB` is false): {if goals?.isSome || premises || refined
            then "a table of goals asked for, of premise goals, or refined by lemmas, keeps every \
              entry" else
            "the model's carrier is outside the scope (`GTheory.scopeCarrierB` is false), and \
            its own table keeps such entries"}."
      stats := stats.push { st with inScope, kept := inScope || keepOutside }
    -- the table, and the certificate of each of its entries
    let entryTy := mkApp (mkConst ``SourceEntry) sig
    let entries := kept.map fun k => mkConst (name ++ Name.mkSimple s!"entry{k}")
    withExporting <| addAndCompile (.defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``List [0]) entryTy
      value := listE entryTy entries.toList, hints := .abbrev, safety := .safe })
    let P ← withLocalDeclD `e entryTy fun e => do
      mkLambdaFVars #[e]
        (mkAppN (mkConst `Tamalean.Core.Refutation.Checker.SourceEntry.CheckedOn)
          #[sig, registry, A.E, A.D, NR, e])
    let all ← mkMemForallOf entryTy P entries
      (kept.map fun k => mkConst (name ++ Name.mkSimple s!"entry{k}_checked"))
    addDecl (.thmDecl {
      name := name ++ `checked, levelParams := []
      type := ← withLocalDeclD `e entryTy fun e => do
        let mem ← mkAppM ``Membership.mem #[mkConst name, e]
        mkForallFVars #[e] (← mkArrow mem (P.beta #[e]))
      value := all })
    return (stats, tu₁ - tu₀)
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
        plan checked by the kernel in {s.kernelMs} ms" ++
        (if s.inScope then "" else if s.kept then ", outside the scope"
          else ", left out: not in the scope")
    let sum := fun (f : EntryStats → Nat) => stats.foldl (fun n s => n + f s) 0
    logInfo m!"source_table: {Search.plural stats.size "entry" "entries"}, \
      {sum (·.cases)} cases, {sum (·.proved)} closed leaves proved, \
      {sum (·.opened.length)} emitted open, over \
      {if overEveryTrace then "every trace" else "non-redundant traces"}; the unfolding \
      {unfoldMs} ms, the kernel's plan checks {sum (·.kernelMs)} ms, the closed leaves \
      {sum (·.leavesMs)} ms, the command {t₁ - t₀} ms\n{"\n".intercalate lines}"

/-- `source_table T for registry` — compute the source table of `registry` with its redundancy
criteria and emit it as `T`, a list of entries `T.entry<k>` (`SourceEntry`), with the certificate
of each entry over the traces the criteria keep (`T.entry<k>_checked`, `T.checked`): the kernel
evaluates the plan checker on each entry's plan, with the reflected closer of each leaf the
search judged closed, and a leaf only a test of a theory closes is a theorem proved in Lean's
context, or, where Lean's automation does not close it, emitted open and reported.

`source_table T for registry goals [q₁, …] with [L₁, …] with_nonredundant [M₁, …] fuel n` — the
table of the goals `KU(q₁)`, … alone (`Search.patternGoal`: the goal of a fresh name for a
metavariable), each refined by the proved lemmas `L₁`, … (`ReusableLemma`, each with its
certificate, as `certify`'s `with` clause takes them) and `M₁`, …, which hold on the traces the
criteria keep (`ReusableLemma.HoldsOn`, as `certify`'s `with_nonredundant` clause takes them: a
sources lemma about `KU`, say), with the fuel `n` for the search that drops a branch.  Each entry
starts from its goal with the lemmas seeded in front (`SourceEntry.seeds`), its partial
deconstructions refined by their instances (`Search.refineMove?`), and its certificate cites each
lemma's (`ReusableLemma.seeded_holds`, `ReusableLemma.seeded_holdsOn`).  Such a table has an entry for every goal asked for, in the
completeness statements' scope or not.

`source_table T for registry with [L₁, …] with_nonredundant [M₁, …] fuel n` — without `goals`, the
whole table (`Search.tableGoals`), each entry refined so (`Search.unfoldRefinedTableData`), with an
entry for every goal: Tamarin's refined sources.  Over a theory with deconstruction rules of its own (an
equational builtin) the command makes a table only where normal deduction is among the criteria
(`normalDeductionAmong`), which ends the chains; the model's table then keeps its entries outside
the scope, since the model is outside it by its carrier (see the header).

`source_table T for registry premises` — the table of the registry's premise goals
(`Search.premiseGoals`): the entry of every premise of a rule that is a protocol fact, each kept,
none in the completeness statements' scope.  Registered as premise sources with
`SourceEntry.graphSourcesWithPremises`, certified by `SourceEntry.graphSourcesWithPremisesExtendOn`.
-/
syntax (name := sourceTableStx) "source_table " ident " for " term:max
  (&" goals " term:max)? (" with " term:max)? (&" with_nonredundant " term:max)? (&" premises")?
    (&" fuel " num)? : command

/-- `source_table_all_traces T for registry` — `source_table` with the data of no criteria: the
table over every trace, certified there.  Refused over a theory with deconstruction rules of its
own.  It seeds no lemma, as `certify_all_traces` seeds none that holds on the traces the criteria
keep only.  With `premises`, the table of the premise goals over every trace. -/
syntax (name := sourceTableAllTracesStx) "source_table_all_traces " ident " for " term:max
  (&" premises")? : command

elab_rules : command
  | `(command| source_table $T:ident for $registry
        $[goals $goals?]? $[with $lemmas?]? $[with_nonredundant $nrLemmas?]? $[premises%$p]?
        $[fuel $fuel?]?) => do
      if goals?.isSome && p.isSome then
        throwError "source_table: a table is of the goals asked for (`goals`) or of the \
          premise goals (`premises`), not both"
      if p.isSome && (lemmas?.isSome || nrLemmas?.isSome) then
        throwError "source_table: a table of premise goals is refined by no lemma (`with`, \
          `with_nonredundant`): its entries follow protocol facts, and have no partial \
          deconstruction to refine"
      sourceTableCore ((← getCurrNamespace) ++ T.getId) registry false goals? lemmas?
        (fuel?.map (·.getNat)) nrLemmas? (premises := p.isSome)
  | `(command| source_table_all_traces $T:ident for $registry:term $[premises%$p]?) => do
      sourceTableCore ((← getCurrNamespace) ++ T.getId) registry true (premises := p.isSome)

end Tamalean.Core.Refutation.Interactive
