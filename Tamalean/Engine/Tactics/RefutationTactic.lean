module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Engine.Proof.Checker.RedundancyChecker
public import Tamalean.Engine.Textbook.RenamingInvariance
public import Tamalean.Engine.Search.Seed
public meta import Tamalean.Engine.Proof.Checker.RefutationChecker
public meta import Tamalean.Engine.Normalized.LawfulCarrier
public meta import Tamalean.Engine.Proof.Checker.RedundancyChecker
public meta import Tamalean.Engine.Textbook.RenamingInvariance
public meta import Tamalean.Engine.Search.Seed

/-!
# Entering a property goal: the seed of a refutation

The tactics that refute a goal (`check`, `check_open_partial`, `refute_enter`, `certify`,
`certify_all_traces`, in `RefutationInteractive.lean`) start here: the goal is entered over
non-redundant traces, or over every trace (see "The traces a goal is entered over"), by the seed
of its lemma (`enterSeed`): `Seed.seedOf φ`, which the kernel evaluates, with the theorem that a
trace realizes it where it violates the lemma (`Seed.holdsNonRedundant_of_seedOf`).  A refutation
of the seed closes the goal.  A lemma whose formula is not closed, mentions a Lean local variable
or a metavariable, or whose seed the kernel does not evaluate is refused (`seedOfStatement`).

The seed names the lemma's variables as `seedOf` does: the message variables of the universal
prefix are the metas `?0, ?1, …` in the order they are quantified, and the slots are the
observations' time points, then the others; a plan or a step given by hand names them so.

The checker and the search read the registry's graph sources, its source tables among them, and
the handwritten graph sources of a `using` clause in front of them (`RefutationInteractive.lean`).
-/

public meta section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine
open Lean Lean.Meta Lean.Elab.Tactic Lean.Elab.Term

/-- **The registry's normalizer**, the instance of `RegistryCarrier registry` in scope: the
argument that follows the registry in every engine function and theorem about it.  The terms the
tactics build with explicit argument lists pass it. -/
def carrierE (registry : Expr) : MetaM Expr := do
  synthInstance (← mkAppM ``RegistryCarrier #[registry])

/-- **The signature of a registry and the destructors it is over**: the arguments of its type,
`@GRuleRegistry sig inst`.  The terms the tactics build with explicit argument lists pass both, the
destructors (`Destructors`) right after the signature. -/
def registrySigInst (registry : Expr) : MetaM (Expr × Expr) := do
  let ty ← whnfR (← inferType registry)
  unless ty.isAppOfArity ``GRuleRegistry 2 do
    throwError "expected a registry, a `GRuleRegistry`, got a term of type{indentExpr ty}"
  return (ty.appFn!.appArg!, ty.appArg!)

/-- The destructors of the signature of the registry `registry` (`registrySigInst`). -/
def destructorsE (registry : Expr) : MetaM Expr :=
  return (← registrySigInst registry).2

/-- `mkAppM c args`, with the instance arguments after the last of `args` synthesized too, which
`mkAppM` leaves out: the carrier of a registry, after the registry, where the registry is the last
explicit argument (`RegistryEvidence registry`, `registry.theory`). -/
def mkAppMI (c : Name) (args : Array Expr) : MetaM Expr := do
  let mut e ← mkAppM c args
  repeat
    let .forallE _ d _ .instImplicit ← whnf (← inferType e) | break
    e := mkApp e (← synthInstance d)
  return e

/-- Run a `MetaM` action with the elaborator limits lifted: plan-spine
evaluation is the same computation the kernel performs for `check`'s `decide`,
so heartbeats are not a meaningful budget for it.  (`withOptions` cannot do
this — both limits are cached in `Core.Context` when elaboration starts.) -/
def unlimited (act : MetaM α) : MetaM α :=
  withTheReader Core.Context
    (fun ctx => { ctx with maxHeartbeats := 0, maxRecDepth := 10000 }) act

/-- Weak-head normalization through the **kernel's** reducer.  The Meta
evaluator allocates (and caches) an `Expr` per reduction step, which on
checker-evaluation workloads costs gigabytes; the kernel runs the same
computation in native code.  Falls back to the Meta evaluator only if the
kernel raises (e.g. an over-deep recursion it cannot resume).

The evaluation is not charged to the elaborator's heartbeats, as the kernel's check of a
declaration a tactic adds is not (`Leaf.mkAuxTheoremOwnBudget`): Lean counts the kernel's
allocations on the thread's counter, which the kernel itself does not limit, so the counter is put
back to where it was.  Otherwise a terminating evaluation made a later step of the tactic fail at
`maxHeartbeats`: the step cases of WireGuard's `sources`, evaluated to literal contexts when
`certify by_induction` enters them (`literalCtx`), took more heartbeats than the default
200,000. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  let heartbeats ← IO.getNumHeartbeats
  try
    match Kernel.whnf (← getEnv) (← getLCtx) e with
    | .ok e' => pure e'
    | .error _ => unlimited <| whnf e
  finally IO.setNumHeartbeats heartbeats

/-! ## The traces a goal is entered over

`certify` and the tactics that take a plan or a step by hand (`check`, `check_open_partial`,
`refute_enter` and the step tactics) refute a goal on the traces the model's
redundancy criteria `R` keep, with `checkLeafPlan` (`checkTree_sound`) and the hypothesis
`hnonredundant : R.NonRedundant dt` in scope (`checkerGoal`, `enterSeed`):

* a goal stated over non-redundant traces (`ModuloTheory.HoldsNonRedundant`,
  `TraceFormula.HoldsNonRedundant`) is entered as it is;
* a lemma over every trace, modulo the equations (`ModuloTheory.Holds`) or over normalized traces
  (`TraceFormula.Holds`), is entered through the bridge (`ModuloTheory.holds_iff_holdsNonRedundant`,
  `RedundancyCriteria.holds_iff`, proved for all criteria), which applies when the registry has a
  `HasRedundancyCriteria` instance and the formula is bridgeable (`TraceFormula.bridgeableB`: no
  `KU` action, time-guarded, closed).  `bridge?` decides it, and produces the evidence the bridge
  takes;
* where the bridge does not apply, the entry fails, before any search, and says why and what to
  do (`bridgeRejection`): state the lemma over non-redundant traces, or prove it over every trace,
  with `certify_all_traces` or by hand from `refute_enter`.

`refute_enter` does not fail there: it enters the lemma over every trace, as a lemma over the
traces no criteria keep (`RedundancyCriteria.holds_iff_none`, `enterOverNoCriteria`), and says so
in an info line; `refute_enter all_traces` enters it so even where the bridge applies
(`AllTracesEntry`).  The hypothesis in scope is then
`hnonredundant : RedundancyCriteria.none.NonRedundant dt`, which every trace has, and the step
tactics, `certify_leaf` and `refute` work there with the data of no criteria, and read only the graph sources certified over every trace (`isNoCriteria`),
as `certify_all_traces` does.

`certify_all_traces` is `certify` over the traces no criteria keep: it enters a lemma over every
trace as `refute_enter all_traces` does, with no info line (`AllTracesEntry.noCriteria`), and
takes a lemma over every trace only.

A lemma stated against the **textbook attacker** (`ModuloTheory.Holds registry.textbook φ`, or
`TraceFormula.Holds` over it), as the model's bridge gives a lemma of a model, is first
taken to the registry's normalized traces, by every tactic that enters a goal (`enterTextbook`):
through `TextbookAttacker.holds_iff` (`holdsNormalized_iff` over normalized traces), which applies
when the model has the requirements of the bridge (a `TextbookRequirements` instance, which the
frontend declares) and the formula is stuck-invariant. Where it does not apply, the entry fails
before any search and names the part that fails (`textbookRejection`).

Which traces a goal is refuted over follows from the tactic, never from a plan. -/

/-- A property goal's statement, as the tactics read it. -/
inductive PropertyStatement where
  /-- `ModuloTheory.Holds registry φ`: over every trace, modulo the equations.  The registry is
  `none` for a `TraceFormula.HoldsE` whose equations are not a registry's. -/
  | holds (registry : Option Expr) (φ : Expr)
  /-- `TraceFormula.Holds registry φ`: over every normalized trace. -/
  | holdsNormalized (registry φ : Expr)
  /-- `TraceFormula.HoldsNonRedundant registry R φ` (`ModuloTheory.HoldsNonRedundant registry φ`
  is it for the instance's criteria): over the traces the criteria `R` keep. -/
  | holdsNonRedundant (registry R φ : Expr)
  /-- Anything else. -/
  | other

/-- Unfold the head of a statement until it is one of `PropertyStatement`'s, or a lemma of a model
(`model.Holds φ`, `model.Sat ψ`, which the tactics take through the model's bridge first), or
nothing unfolds. -/
partial def exposeStatement (e : Expr) : MetaM Expr := do
  if [`Tamalean.Engine.ModuloTheory.Holds, `Tamalean.Spec.TraceFormula.HoldsE,
      `Tamalean.Spec.TraceFormula.Holds, `Tamalean.Engine.ModuloTheory.HoldsNonRedundant,
      `Tamalean.Spec.TraceFormula.HoldsNonRedundant, `Tamalean.Spec.Model.Holds,
      `Tamalean.Spec.Model.Sat].any
      e.isAppOf then
    return e
  match ← unfoldDefinition? e with
  | some e' => exposeStatement e'
  | none => return e

/-- The registry whose equations `E` is (`ModuloTheory.equations registry`), if it is one. -/
private def registryOfEquations? (E : Expr) : Option Expr :=
  if E.isAppOfArity ``Tamalean.Engine.ModuloTheory.equations 4 then some E.getAppArgs[2]! else none

/-- The criteria of a registry's `HasRedundancyCriteria` instance `inst`. -/
private def criteriaOf (registry inst : Expr) : MetaM Expr :=
  mkAppOptM `Tamalean.Metatheory.HasRedundancyCriteria.criteria
    #[none, none, some registry, none, some inst]

/-- The criteria a model declares (its registry's `HasRedundancyCriteria` instance), if it
declares any. -/
def modelCriteria? (registry : Expr) : MetaM (Option Expr) := do
  let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.HasRedundancyCriteria #[registry])
    | return none
  return some (← criteriaOf registry inst)

/-- The data the checker over non-redundant traces reads from the criteria `R`
(`RedundancyCriteria.checkerData`), with their evidence, which instance search finds. -/
def criteriaData (R : Expr) : MetaM Expr :=
  -- the evidence is the last argument: `mkAppOptM` synthesizes it
  mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.checkerData #[none, none, none, none, some R, none]

/-- Read a goal's statement. -/
def readStatement (t : Expr) : MetaM PropertyStatement := do
  let t ← exposeStatement (← instantiateMVars t)
  let args := t.getAppArgs
  -- the arguments after the signature: its destructors (`Destructors`), then the registry
  if t.isAppOfArity `Tamalean.Engine.ModuloTheory.Holds 5 then
    return .holds (some args[2]!) args[4]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsE 4 then
    return .holds (registryOfEquations? args[2]!) args[3]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.Holds 5 then
    return .holdsNormalized args[2]! args[4]!
  if t.isAppOfArity `Tamalean.Engine.ModuloTheory.HoldsNonRedundant 8 then
    return .holdsNonRedundant args[2]! (← criteriaOf args[2]! args[6]!) args[7]!
  if t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6 then
    return .holdsNonRedundant args[2]! args[4]! args[5]!
  return .other

/-- The formula evaluates to a bridgeable one (`TraceFormula.bridgeableB`), in the kernel. -/
def bridgeable (φ : Expr) : MetaM Bool := do
  return (← kernelWhnf (← mkAppM ``TraceFormula.bridgeableB #[φ])).isConstOf ``Bool.true

/-- The bridge from a lemma over every trace of a registry, with formula `φ`, to the traces the
model's criteria keep, with the evidence it takes. -/
structure BridgeEvidence where
  /-- The registry's `HasRedundancyCriteria` instance. -/
  inst : Expr
  /-- Its criteria. -/
  criteria : Expr
  /-- `hb : φ.bridgeableB = true`, by `rfl`, which the kernel checks. -/
  hb : Expr

/-- Why the bridge does not take a lemma over every trace to non-redundant traces. -/
inductive BridgeObstacle where
  /-- The model declares no redundancy criteria. -/
  | noCriteria
  /-- The formula is not bridgeable; `why` names the condition it fails. -/
  | formula (why : String)

/-- The first condition of the bridge that the formula `φ`, which is not bridgeable, fails. -/
def notBridgeable (φ : Expr) : MetaM String := do
  let isTrue := fun (e : Expr) => do return (← kernelWhnf e).isConstOf ``Bool.true
  if ← isTrue (← mkAppM ``TraceFormula.mentionsKU #[φ]) then return "its formula mentions `KU`"
  let nnf ← mkAppM ``TraceFormula.toNNF #[mkConst ``Bool.true, φ]
  unless ← isTrue (← mkAppM ``NNFFormula.timeGuarded #[nnf]) do
    return "its formula has a time point that no action or equality with a guarded time point \
      guards"
  return "its formula is not closed"

/-- **The proof that the formula `φ` is bridgeable**, `hb : φ.bridgeableB = true` by `rfl`,
which the kernel checks; or the first condition of the bridge it fails (`notBridgeable`). -/
def bridgeableProof? (φ : Expr) : MetaM (Except String Expr) := do
  unless ← bridgeable φ do return .error (← notBridgeable φ)
  let hbTy ← mkEq (← mkAppM ``TraceFormula.bridgeableB #[φ]) (mkConst ``Bool.true)
  return .ok (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) hbTy)

/-- **The gate of the bridge**, for a lemma over every trace of `registry` with formula `φ`: the
evidence the bridge takes, or why it does not apply: the registry has no `HasRedundancyCriteria`
instance, or `φ` is not bridgeable.  The bridge is proved for all criteria, so the instance's
criteria are not inspected.  Every entry of a lemma over every trace goes through it. -/
def bridge? (registry φ : Expr) : MetaM (Except BridgeObstacle BridgeEvidence) := do
  let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.HasRedundancyCriteria #[registry])
    | return .error .noCriteria
  match ← bridgeableProof? φ with
  | .error why => return .error (.formula why)
  | .ok hb => return .ok { inst, criteria := ← criteriaOf registry inst, hb }

/-- **The error of an entry the bridge does not apply to**: `tactic` works over non-redundant
traces only, the bridge does not take the lemma there, and there are two ways forward: state the
lemma over non-redundant traces, or prove it over every trace, with `certify_all_traces` or by
hand from `refute_enter`, which enters it there (`AllTracesEntry.fallback`). -/
def bridgeRejection (tactic : String) : BridgeObstacle → MessageData
  | .formula why =>
      m!"{tactic}: this lemma is stated over every trace, and the bridge to non-redundant \
        traces does not apply to it: {why}.\n\
        `{tactic}` works over non-redundant traces only.  Either state the lemma over them, as \
        `ModuloTheory.HoldsNonRedundant registry φ` (Tamarin's reading of it), or prove it over \
        every trace, with `certify_all_traces` or by hand from `refute_enter`, which enters it \
        there."
  | .noCriteria =>
      m!"{tactic}: this lemma is stated over every trace, and the bridge to non-redundant \
        traces does not apply to it: the model has no redundancy criteria (its registry has no \
        `HasRedundancyCriteria` instance).\n\
        `{tactic}` works over non-redundant traces only.  Either declare the model's criteria, \
        or state the lemma over the traces explicit criteria `R` keep, as \
        `TraceFormula.HoldsNonRedundant registry R φ`, or prove it over every trace, with \
        `certify_all_traces` or by hand from `refute_enter`, which enters it there."

/-- Close `g` by `h.mpr ?new`, for `h : A ↔ B` whose `A` is `g`'s statement; return `?new : B`. -/
private def replaceByMpr (g : MVarId) (h : Expr) : MetaM MVarId := do
  let ty ← whnfR (← inferType h)
  let some (a, b) := ty.app2? ``Iff | throwError "check: expected an equivalence{indentExpr ty}"
  unless ← isDefEq (← g.getType) a do
    throwError "check: the goal is not the statement{indentExpr a}"
  let g' ← mkFreshExprSyntheticOpaqueMVar b (← g.getTag)
  g.assign (← mkAppM ``Iff.mpr #[h, g'])
  return g'.mvarId!

/-! ### Restrictions -/

/-- The statements under restrictions (`Tamalean/Metatheory/NonRedundant/Restrictions.lean`), each with
the theorem that states it as the statement of one formula without them, and whether that formula
is `restricted` (all-traces) rather than `admitted` (exists-trace). -/
private def underStatements : List (Name × Name × Bool) :=
  [(`Tamalean.Engine.ModuloTheory.HoldsUnder, `Tamalean.Engine.ModuloTheory.holdsUnder_iff, true),
   (`Tamalean.Engine.ModuloTheory.SatUnder, `Tamalean.Engine.ModuloTheory.satUnder_iff, false),
   (`Tamalean.Spec.TraceFormula.HoldsUnder,
    `Tamalean.Spec.TraceFormula.holdsUnder_iff, true),
   (`Tamalean.Spec.TraceFormula.SatUnder,
    `Tamalean.Spec.TraceFormula.satUnder_iff, false),
   (`Tamalean.Spec.TraceFormula.HoldsNonRedundantUnder,
    `Tamalean.Spec.TraceFormula.holdsNonRedundantUnder_iff, true),
   (`Tamalean.Spec.TraceFormula.SatNonRedundantUnder,
    `Tamalean.Spec.TraceFormula.satNonRedundantUnder_iff, false)]

/-- The elements of a list, unfolding definitions until it is a literal, or `none`. -/
private partial def listElems? (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    return (← listElems? e.appArg!).map (e.appFn!.appArg! :: ·)
  return none

/-- The conjunction of the restrictions `Rs`, as `TraceFormula.conj` builds it. -/
private def conjFormula (sig : Expr) : List Expr → Expr
  | [] => mkApp (mkConst ``TraceFormula.tt) sig
  | [r] => r
  | r :: rs => mkApp3 (mkConst ``TraceFormula.and) sig r (conjFormula sig rs)

/-- The formula `TraceFormula.restricted Rs φ` (`restricted`) or `TraceFormula.admitted Rs φ`,
written out over the elements `Rs` of the restrictions' list: `φ` for none, else their
conjunction implying `φ`, or conjoined with it. -/
private def underFormula (sig : Expr) (restricted : Bool) (Rs : List Expr) (φ : Expr) : Expr :=
  if Rs.isEmpty then φ
  else mkApp3 (mkConst (if restricted then ``TraceFormula.imp else ``TraceFormula.and)) sig
    (conjFormula sig Rs) φ

/-- The statements of one formula over a registry's normalized traces, which a lemma of a model
with restrictions is through its model's bridge, with its formula under them
(`TraceFormula.restricted`, `TraceFormula.admitted`). -/
private def formulaStatements : List Name :=
  [`Tamalean.Spec.TraceFormula.Holds, `Tamalean.Spec.TraceFormula.Sat,
   `Tamalean.Spec.TraceFormula.HoldsNonRedundant, `Tamalean.Spec.TraceFormula.SatNonRedundant]

/-- Unfold the head of a statement until it is one of `underStatements`' or `formulaStatements`'
(or nothing unfolds). -/
private partial def exposeUnder (e : Expr) : MetaM Expr := do
  if underStatements.any (e.isAppOf ·.1) || formulaStatements.any e.isAppOf then return e
  match ← unfoldDefinition? e with
  | some e' => exposeUnder e'
  | none => return e

/-- What `enterRestrictions` reads of a statement under restrictions: whether it is negated, the
equivalence that states it as the statement of one formula, that statement, whether the formula
is `restricted` (all-traces), the signature, the restrictions' elements and the formula. -/
private structure UnderParts where
  neg : Bool
  iff : Expr
  stmt : Expr
  restricted : Bool
  sig : Expr
  Rs : List Expr
  φ : Expr

/-- The parts of the goal `g` as a statement under restrictions (`UnderParts`); `none` for every
other goal. -/
private def underParts? (g : MVarId) : MetaM (Option UnderParts) := do
  let t ← instantiateMVars (← g.getType)
  let (neg, s) := if t.isAppOfArity ``Not 1 then (true, t.appArg!) else (false, t)
  let s ← exposeUnder s
  -- a statement of one formula, under restrictions: `(φ.restricted Rs).Holds registry`, say
  if formulaStatements.any s.isAppOf then
    let f ← instantiateMVars s.appArg!
    let restricted := f.isAppOf `Tamalean.Spec.TraceFormula.restricted
    unless restricted || f.isAppOf `Tamalean.Spec.TraceFormula.admitted do return none
    let args := f.getAppArgs
    let some Rs ← listElems? args[args.size - 2]!
      | throwError "the restrictions of this statement are not a list the tactics can read\
          {indentExpr args[args.size - 2]!}"
    return some { neg, iff := ← mkAppM ``Iff.refl #[s], stmt := s, restricted, sig := args[0]!,
                  Rs, φ := args[args.size - 1]! }
  let some (_, thm, restricted) := underStatements.find? (s.isAppOf ·.1) | return none
  let h ← mkConstWithFreshMVarLevels thm
  let (args, _, ty) ← forallMetaTelescopeReducing (← inferType h)
  let some (a, b) := ty.app2? ``Iff | throwError "check: expected an equivalence{indentExpr ty}"
  unless ← isDefEq a s do throwError "check: the goal is not the statement{indentExpr a}"
  let iff ← instantiateMVars (mkAppN h args)
  let b ← instantiateMVars b
  -- the formula, the last argument of the statement, written out over the restrictions
  let some Rs ← listElems? (← instantiateMVars args[args.size - 2]!)
    | throwError "the restrictions of this statement are not a list the tactics can read\
        {indentExpr args[args.size - 2]!}"
  let sig ← instantiateMVars args[0]!
  let φ ← instantiateMVars args[args.size - 1]!
  return some { neg, iff, stmt := b, restricted, sig, Rs, φ }

/-- **Take a statement under restrictions, or its negation, to the statement of one formula**:
`ModuloTheory.HoldsUnder registry Rs φ` becomes `ModuloTheory.Holds registry (φ.restricted Rs)`
through `ModuloTheory.holdsUnder_iff`, and so for each statement of `underStatements`, with the
formula written out over the restrictions, which are its antecedent, or conjuncts (`underFormula`;
the goal changes by unfolding only).  A statement of one formula under restrictions
(`formulaStatements`, as a lemma of a model with restrictions is through its bridge) has its
formula written out so.  Every tactic then reads the restrictions as part of the
lemma: formulas of its seed, and evaluated by the kernel's check of a trace.  Every other goal
is returned as it is. -/
def enterRestrictions (g : MVarId) : MetaM MVarId := do
  let some { neg, iff, stmt := b, restricted, sig, Rs, φ } ← underParts? g | return g
  let b := mkApp b.appFn! (underFormula sig restricted Rs φ)
  let g' ← mkFreshExprSyntheticOpaqueMVar (if neg then mkNot b else b) (← g.getTag)
  g.assign (← if neg then mkAppM ``mt #[← mkAppM ``Iff.mp #[iff], g']
    else mkAppM ``Iff.mpr #[iff, g'])
  return g'.mvarId!

/-- **The restrictions of an all-traces lemma under restrictions**, as `enterRestrictions` writes
them out: the signature, the restrictions' elements and the formula, for the goal `g`, a statement
`HoldsUnder registry Rs φ` (or one of its forms over normalized or non-redundant traces), not
negated; `none` for every other goal.  `certify` reads them before it enters the goal, to enter it
with the hypothesis that they hold on the trace (`enterSeed`). -/
def restrictionsOfLemma? (g : MVarId) : MetaM (Option (Expr × List Expr × Expr)) := do
  let some p ← underParts? g | return none
  if p.neg || !p.restricted then return none
  return some (p.sig, p.Rs, p.φ)

/-! ### The stuck-invariant formulas -/

/-- The kernel evaluates the Boolean `e` to `true`. -/
private def kernelTrue (e : Expr) : MetaM Bool := do
  return (← kernelWhnf e).isConstOf ``Bool.true

/-- The string literal a closed expression reduces to in the kernel, if it reduces to one. -/
private def kernelString? (e : Expr) : MetaM (Option String) := do
  match ← kernelWhnf e with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- The names of the destructors the formula `φ` applies (`TraceFormula.destructorNames`), as the
kernel evaluates them, at most `fuel` of them; one it does not reduce to a name is left out. -/
private partial def destructorNames (φ : Expr) (fuel : Nat := 16) : MetaM (List String) := do
  let rec go (l : Expr) (acc : Array String) (fuel : Nat) : MetaM (Array String) := do
    if fuel == 0 then return acc
    match_expr ← kernelWhnf l with
    | List.cons _ hd tl =>
        let acc := match ← kernelString? hd with
          | some s => acc.push s
          | none => acc
        go tl acc (fuel - 1)
    | _ => return acc
  try
    return (← go (← mkAppM `Tamalean.Spec.TraceFormula.destructorNames #[φ]) #[]
      fuel).toList
  catch _ => return []

/-- The first condition of a bridge that takes stuck-invariant formulas
(`TraceFormula.stuckInvariantB`) that the formula `φ`, which is not, fails, for a lemma stated
against `attacker`: one of the bridge to non-redundant traces (`notBridgeable`), with `false`,
then a destructor in a term, then a quantifier over public names, with `true`. -/
def stuckInvariantFailure (φ : Expr) (attacker : String) : MetaM (String × Bool) := do
  unless ← kernelTrue (← mkAppM ``TraceFormula.bridgeableB #[φ]) do
    return (← notBridgeable φ, false)
  unless ← kernelTrue (← mkAppM ``TraceFormula.constructorOnly #[φ]) do
    let names := (← destructorNames φ).map (s!"`{·}`")
    let which := match names with
      | [] => "a destructor"
      | [n] => s!"the destructor {n}"
      | ns => s!"the destructors {", ".intercalate ns}"
    return (s!"a term of its formula applies {which}, and against {attacker} such a term can be \
      stuck", true)
  return ("its formula has a message quantifier over public names (`$x`), which tells a stuck \
    term from the public name the bridge swaps it with", true)

/-! ### The textbook attacker -/

/-- The registry whose textbook registry `registry` is (`GRuleRegistry.textbook base`, whose last
argument is the `ModuloTheory` instance of `base`), looking through reducible definitions, or
`none`. -/
def textbookRegistryBase? (registry : Expr) : MetaM (Option Expr) := do
  let r ← whnfR (← instantiateMVars registry)
  if r.isAppOfArity `Tamalean.Engine.GRuleRegistry.textbook 4 then
    return some r.appFn!.appArg!
  return none

/-- Why the bridge from the textbook attacker to the split attacker's traces does not take a
lemma. -/
inductive TextbookObstacle where
  /-- The model has no requirements for it; `why` says why (the frontend's diagnostic). -/
  | model (why : String)
  /-- The formula is not stuck-invariant; `why` names the condition it fails.  `bridgeable`: it
  fails only on a destructor or on a quantifier over public names. -/
  | formula (why : String) (bridgeable : Bool)

/-- What the obstacle says. -/
def TextbookObstacle.why : TextbookObstacle → String
  | .model why | .formula why _ => why

/-- Why the model has no requirements for the bridge from its textbook attacker: the frontend's
diagnostic (`TextbookDiagnostic`), or else that its registry has no instance. -/
def missingTextbookRequirements (base : Expr) : MetaM String := do
  if let some inst ← synthInstance? (← mkAppMI `Tamalean.Metatheory.TextbookDiagnostic #[base]) then
    if let some why ← kernelString?
        (← mkAppOptM `Tamalean.Metatheory.TextbookDiagnostic.why
          #[none, none, some base, none, some inst]) then
      return why
  return "the model has no requirements for it (its registry has no `TextbookRequirements` \
    instance, which the frontend declares for every model that meets them)"

/-- The model's `TextbookRequirements` instance, if it has one (and a `ModuloTheory` instance,
which the class takes). -/
def textbookRequirements? (base : Expr) : MetaM (Option Expr) := do
  -- the class's instance arguments come after the registry: `mkAppOptM` synthesizes them
  try
    synthInstance?
      (← mkAppOptM `Tamalean.Metatheory.TextbookRequirements #[none, none, some base, none, none, none])
  catch _ => return none

/-- **The gate of the bridge from the textbook attacker to the split attacker's traces**, for a
lemma against the textbook attacker of `base` with formula `φ`: the proof the bridge takes,
`φ.stuckInvariantB = true` by `rfl`, which the kernel checks (the model's requirements are its
`TextbookRequirements` instance, which the bridge's theorems find), or why it does not apply.  The
model is asked first: without requirements it takes no lemma at all. -/
def textbookBridge? (base φ : Expr) : MetaM (Except TextbookObstacle Expr) := do
  let some _ ← textbookRequirements? base
    | return .error (.model (← missingTextbookRequirements base))
  let stuckInvariant ← mkAppM ``TraceFormula.stuckInvariantB #[φ]
  unless ← kernelTrue stuckInvariant do
    let (why, bridgeable) ← stuckInvariantFailure φ "the textbook attacker"
    return .error (.formula why bridgeable)
  return .ok (← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq stuckInvariant (mkConst ``Bool.true)))

/-- **The error of an entry the bridge from the textbook attacker does not apply to**, for
`tactic`, with the ways forward: a lemma the bridge does not take is stated below the textbook
attacker, over the split attacker's non-redundant traces (where Tamarin's lemmas on `KU` belong)
or over every trace of the split attacker. -/
def textbookRejection (tactic : String) (o : TextbookObstacle) : MessageData :=
  let head := m!"{tactic}: this lemma is stated against the textbook attacker \
    (`registry.textbook`), and the bridge to the split attacker's traces, where `{tactic}` \
    works, does not apply to it: {o.why}.\n"
  match o with
  | .model _ => head ++ m!"State the lemma over the split attacker's traces \
      (`TraceFormula.Holds registry φ`), and prove it there with `{tactic}`."
  | .formula _ true => head ++ m!"Tamarin's wellformedness check rejects such a lemma too."
  | .formula _ false => head ++ m!"State the lemma below the textbook attacker: over the split \
      attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a \
      lemma on `KU` belongs, or over every trace of the split attacker \
      (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`."

/-- **Take a lemma against the textbook attacker to the split attacker's traces**:
`ModuloTheory.Holds registry.textbook φ` becomes `TraceFormula.Holds registry φ` through
`TextbookAttacker.holds_iff`, and `TraceFormula.Holds registry.textbook φ` becomes the same
through `TextbookAttacker.holdsNormalized_iff`, where the gate lets it (`textbookBridge?`); where
it does not, the goal is refused (`textbookRejection`).  Every other goal is returned as it
is. -/
def enterTextbook (tactic : String) (g : MVarId) : MetaM MVarId := do
  let (registry, φ, normalized) ← match ← readStatement (← g.getType) with
    | .holds (some registry) φ => pure (registry, φ, false)
    | .holdsNormalized registry φ => pure (registry, φ, true)
    | _ => return g
  let some base ← textbookRegistryBase? registry | return g
  match ← textbookBridge? base φ with
  | .error o => throwError (textbookRejection tactic o)
  | .ok hφ =>
      let thm := if normalized then `Tamalean.Metatheory.TextbookAttacker.holdsNormalized_iff
        else `Tamalean.Metatheory.TextbookAttacker.holds_iff
      replaceByMpr g
        (← mkAppOptM thm #[none, none, some base, none, none, none, some φ, none, some hφ])

/-- **How an entry over non-redundant traces takes a lemma over every trace.** -/
inductive AllTracesEntry where
  /-- Through the bridge to the model's criteria, or not at all (`bridgeRejection`): `certify`,
  `check`, `check_open_partial`. -/
  | refuse
  /-- Through the bridge, and where it does not apply, over every trace (`enterOverNoCriteria`),
  with an info line that says so: `refute_enter`. -/
  | fallback
  /-- Over every trace, even where the bridge applies: `refute_enter all_traces`. -/
  | force
  /-- Over every trace, with no info line: `certify_all_traces`, which is `certify` over the
  traces no criteria keep. -/
  | noCriteria
  deriving BEq, Inhabited

/-- **Enter a lemma over every trace as one over the traces no criteria keep**, which are every
trace: `φ.Holds registry` becomes `φ.HoldsNonRedundant registry RedundancyCriteria.none` through
`RedundancyCriteria.holds_iff_none`, after `ModuloTheory.holds_iff` for a statement modulo the
equations (`normalized = false`).  The step tactics then work on it as on any goal over
non-redundant traces, with the data of no criteria, and read the sources certified over every
trace only (`isNoCriteria`). -/
def enterOverNoCriteria (g : MVarId) (registry φ : Expr) (normalized : Bool) : MetaM MVarId := do
  let g ← if normalized then pure g else
    replaceByMpr g (← mkAppOptM `Tamalean.Engine.ModuloTheory.holds_iff
      #[none, none, some registry, none, none, none, some φ])
  replaceByMpr g (← mkAppOptM `Tamalean.Metatheory.RedundancyCriteria.holds_iff_none
    #[none, none, some registry, none, some φ])

/-- The criteria `R` are no criteria (`RedundancyCriteria.none`): a goal over the traces they keep
is one over every trace, which `refute_enter` enters so (`enterOverNoCriteria`).  The step
tactics read only the graph sources certified over every trace there, as `certify_all_traces`
does. -/
def isNoCriteria (R : Expr) : MetaM Bool := do
  let R ← instantiateMVars R
  return R.isAppOf `Tamalean.Metatheory.RedundancyCriteria.none ||
    (← whnfR R).isAppOf `Tamalean.Metatheory.RedundancyCriteria.none

/-- A lemma over every trace of `registry`, with formula `φ`, to the checker's statement over
non-redundant traces, as `entry` says (`AllTracesEntry`): through the bridge, whose theorem `iff`
builds from the evidence of its gate, or over every trace (`enterOverNoCriteria`). -/
private def acrossBridge (tactic : String) (entry : AllTracesEntry) (g : MVarId)
    (registry φ : Expr) (normalized : Bool) (iff : BridgeEvidence → MetaM Expr) : MetaM MVarId := do
  if entry == .force || entry == .noCriteria then
    if entry == .force then
      logInfo m!"{tactic}: entered over every trace (`all_traces`): the step tactics work with \
        the data of no redundancy criteria and the sources certified over every trace."
    return ← enterOverNoCriteria g registry φ normalized
  match ← bridge? registry φ with
  | .ok b => replaceByMpr g (← iff b)
  | .error why =>
      unless entry == .fallback do throwError (bridgeRejection tactic why)
      let why := match why with
        | .noCriteria => "the model has no redundancy criteria"
        | .formula why => why
      logInfo m!"{tactic}: entered over every trace, since the bridge to non-redundant traces \
        does not apply ({why}): the step tactics work with the data of no redundancy criteria \
        and the sources certified over every trace."
      enterOverNoCriteria g registry φ normalized

/-- Move a goal stated over non-redundant traces, or over every trace, to the checker's statement
over non-redundant traces, `φ.HoldsNonRedundant registry R`.  A lemma over every trace crosses the
bridge, through its gate (`bridge?`), or is rejected (`bridgeRejection`), or, as `entry` says,
is entered over every trace (`acrossBridge`); `tactic` names the tactic in the error. -/
private def nonRedundantTarget (tactic : String) (entry : AllTracesEntry) (g : MVarId) :
    PropertyStatement → MetaM MVarId
  | .holds (some registry) φ => do
      -- the bridge: `ModuloTheory.Holds registry φ ↔ φ.HoldsNonRedundant registry R`, with the
      -- evidence its gate produced
      acrossBridge tactic entry g registry φ false fun b =>
        mkAppOptM `Tamalean.Engine.ModuloTheory.holds_iff_holdsNonRedundant
          #[none, none, some registry, none, none, none, some b.inst, some φ, some b.hb]
  | .holdsNormalized registry φ => do
      -- the same bridge from the normalized statement: `φ.Holds registry ↔ …`
      acrossBridge tactic entry g registry φ true fun b =>
        mkAppM `Tamalean.Metatheory.RedundancyCriteria.holds_iff #[b.criteria, b.hb]
  | .holdsNonRedundant registry R φ => do
      if entry == .force then
        throwError "{tactic} all_traces: this goal is stated over the traces some redundancy \
          criteria keep, not over every trace; enter it without `all_traces`"
      g.replaceTargetDefEq
        (← mkAppM `Tamalean.Spec.TraceFormula.HoldsNonRedundant #[registry, R, φ])
  | .holds none _ =>
      throwError "{tactic}: this lemma is stated modulo equations that are not a registry's \
        (`ModuloTheory.equations registry`), and `{tactic}` works over the non-redundant traces \
        of a registry"
  | .other =>
      throwError "{tactic}: this goal is not a lemma the tactic reads: a lemma over every trace \
        (`ModuloTheory.Holds registry φ`, `TraceFormula.Holds registry φ`) or over non-redundant \
        traces (`ModuloTheory.HoldsNonRedundant registry φ`, \
        `TraceFormula.HoldsNonRedundant registry R φ`)"

/-- The proof of `registry.ValidTrace dt` from the trace hypotheses `htr` and `hfu`. -/
def mkValidTrace (registry dt : Expr) (htr hfu : FVarId) : MetaM Expr := do
  mkExpectedTypeHint (← mkAppM ``And.intro #[.fvar htr, .fvar hfu])
    (← mkAppM `Tamalean.Engine.GRuleRegistry.ValidTrace #[registry, dt])

/-- **The checker's statement of a property goal**, for `tactic`: `φ.HoldsNonRedundant registry
R`, a statement over non-redundant traces as it is, a lemma over every trace through the bridge,
where it applies, and an error that says what to do where it does not, or over the traces no
criteria keep, as `entry` says (see "The traces a goal is entered over").  A lemma against the
textbook attacker is taken to the registry's normalized traces first (`enterTextbook`), and a
lemma under restrictions is first the lemma of one formula (`enterRestrictions`). -/
def checkerGoal (tactic : String) (g : MVarId) (entry : AllTracesEntry := .refuse) :
    Lean.Elab.Tactic.TacticM MVarId := do
  let g ← enterRestrictions g
  let g ← enterTextbook tactic g
  -- a goal stated by name (the `abbrev` a `.spthy` lemma becomes) is first unfolded to the
  -- statement it names, so that the rewrite finds it
  let g ← if entry == .noCriteria then
      g.replaceTargetDefEq (← exposeStatement (← instantiateMVars (← g.getType)))
    else pure g
  nonRedundantTarget tactic entry g (← readStatement (← g.getType))

/-- The hypothesis `hn : R.NonRedundant dt` among `fvars`, with its criteria `R`: the hypotheses
of a goal entered over non-redundant traces. -/
def nonRedundantHyp? (fvars : Array FVarId) : MetaM (Option (Expr × FVarId)) := do
  for f in fvars do
    let ty ← instantiateMVars (← f.getType)
    if ty.isAppOfArity `Tamalean.Metatheory.RedundancyCriteria.NonRedundant 6 then
      return some (ty.getAppArgs[4]!, f)
  return none

/-- `e` with each argument whose type is not the type its head's binder states ascribed that type
(`mkExpectedTypeHint`).  Instance search unifies an argument with an instance's binder at the
binder's type, and unfolds no definition there: the fresh-names requirements a model without
theory symbols passes to `Builtin.criteria`, `.ofConstruction c`, have the type the binder states,
`R.deduction.deduction`, only once the definition of `R` is unfolded. -/
def ascribeArgs (e : Expr) : MetaM Expr := do
  let mut fty ← inferType e.getAppFn
  let mut args := #[]
  for a in e.getAppArgs do
    let .forallE _ d b _ ← whnf fty | return e
    let a' ← if (← instantiateMVars (← inferType a)) == d then pure a else mkExpectedTypeHint a d
    args := args.push a'
    fty := b.instantiate1 a
  return mkAppN e.getAppFn args

/-- An instance of the certificate class `cls` for `e`, or for `e` with its head unfolded: a
certificate instance names the data it certifies (a model's list of sources, a lemma's
constructor), while the tactics may hold the data under another name (`DefaultGraphSources.sources`
names its instance's list, a constant names its value).  Each round unfolds the head of `e` once
(a class projection of an instance, else a definition), at most `fuel` times, and tries `e` as it
is and with its arguments at the types its head's binders state (`ascribeArgs`).  `pre` are the
arguments the class takes before `e` (the traces a certificate over a set of traces is
about). -/
partial def findCertificate (cls : Name) (e : Expr) (fuel : Nat := 8) (pre : Array Expr := #[]) :
    MetaM (Option Expr) := do
  let inst? ← synthInstance? (← mkAppM cls (pre.push e))
  let inst? ← if inst?.isSome then pure inst? else do
    let e' ← ascribeArgs e
    if e' == e then pure none else synthInstance? (← mkAppM cls (pre.push e'))
  if inst?.isSome || fuel == 0 then return inst?
  let proj? ← unfoldProjInst? e
  let next? ← if proj?.isSome then pure (proj?.map (·.headBeta)) else unfoldDefinition? e
  next?.elim (pure none) fun e' => findCertificate cls e' (fuel - 1) pre

/-- The lists a list is appended from: `l₁`, …, `lₙ` for `l₁ ++ … ++ lₙ`. -/
partial def appendParts (e : Expr) : Array Expr :=
  if e.isAppOfArity ``HAppend.hAppend 6 then
    appendParts e.getAppArgs[4]! ++ appendParts e.getAppArgs[5]!
  else #[e]

/-!
## Reading literal terms back
-/

/-- Peel a `List` literal spine, whnf-ing each cons cell. -/
partial def peelList (e : Expr) (acc : Array Expr := #[]) :
    MetaM (Array Expr) := do
  let e ← kernelWhnf e
  match_expr e with
  | List.nil _ => return acc
  | List.cons _ hd tl => peelList tl (acc.push hd)
  | _ => throwError "list evaluation stuck at{indentExpr e}"

/-- Normalize a constructor tree through the kernel: whnf the head, then
recurse into the constructor's *fields* (parameters — e.g. the signature —
and proof fields stay untouched). -/
partial def kernelNormalize (e : Expr) : MetaM Expr := do
  let e ← kernelWhnf e
  let fn := e.getAppFn
  let .const n _ := fn | return e
  let some (.ctorInfo ci) := (← getEnv).find? n | return e
  let args := e.getAppArgs
  let mut newArgs := args
  for i in [ci.numParams : args.size] do
    unless ← isProof args[i]! do
      newArgs := newArgs.set! i (← kernelNormalize args[i]!)
  return mkAppN fn newArgs

/-- Reduce one leaf constraint to the constructor form the step tactics and the leaf
tactics read (`Leaf.realizeLeaf` states its meaning from it).  The rule of a node is exempt: it
is an opaque atom to the leaf automation, and normalizing it would inflate every occurrence into
a full rule literal. -/
private def literalConstraint (c : Expr) : MetaM Expr := do
  let c ← kernelWhnf c
  match_expr c with
  | Constraint.node sig slot n =>
      let n ← kernelWhnf n
      let n ← match_expr n with
        | Node.mk sig' lr inst => pure (mkAppN n.getAppFn #[sig', lr, ← kernelNormalize inst])
        | _ => pure n
      return mkAppN c.getAppFn #[sig, ← kernelNormalize slot, n]
  | _ => kernelNormalize c

/-- Rebuild a context as a literal list of reduced constraints. -/
def literalCtx (sig ctx : Expr) : MetaM Expr := do
  let cons ← peelList ctx
  let cons ← cons.mapM literalConstraint
  let cTy ← mkAppM ``Constraint #[sig]
  mkListLit cTy cons.toList

/-- **The seed of the lemma of a checker's statement** `φ.HoldsNonRedundant registry R`
(`checkerGoal`), as the kernel evaluates `Seed.seedOf φ` (`literalCtx`), with the statement's
registry and the theorem that enters the statement by it: `Seed.holdsNonRedundant_of_seedOf`,
applied to the proof that `φ`'s negation normal form is closed, which the kernel checks by
evaluation.  A formula that mentions a local variable or a metavariable, that is not closed, or
whose seed the kernel does not evaluate to a literal list is refused, as `tactic`'s. -/
def seedOfStatement (tactic : String) (t : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let t ← instantiateMVars t
  unless t.isAppOfArity `Tamalean.Spec.TraceFormula.HoldsNonRedundant 6 do
    throwError "{tactic}: expected a statement over non-redundant traces{indentExpr t}"
  let (sig, registry, R, φ) := (t.getArg! 0, t.getArg! 2, t.getArg! 4, t.getArg! 5)
  if φ.hasFVar || φ.hasExprMVar then
    throwError "{tactic}: the lemma's formula mentions a local variable or a metavariable, and \
      the tactic enters a lemma by the seed of its formula, which must be a closed term (state \
      the lemma for the formula of each instance, or introduce nothing before the \
      tactic){indentExpr φ}"
  let thm := `Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_of_seedOf
  unless (← getEnv).contains thm do
    throwError "{tactic}: the theorem that enters a lemma by its seed, `{thm}`, is not in scope \
      (it is in `Tamalean.Metatheory.Search.SeedSound`)"
  let nnf ← mkAppOptM ``TraceFormula.toNNF #[some sig, some (mkConst ``Bool.true), some φ]
  let closed ← mkAppOptM ``NNFFormula.closed #[some sig, some nnf]
  unless (← kernelWhnf closed).isConstOf ``Bool.true do
    throwError "{tactic}: the lemma's formula is not closed: a variable occurs in it outside the \
      quantifiers that bind it{indentExpr φ}"
  let seed ← try literalCtx sig (← mkAppOptM ``Seed.seedOf #[some sig, some φ])
    catch e => throwError "{tactic}: the kernel does not evaluate the seed of the lemma \
      (`Seed.seedOf`) to a literal list: {e.toMessageData}"
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq closed (mkConst ``Bool.true))
  let entry ← mkAppOptM thm #[some sig, none, some registry, none, some R, some φ, some hc]
  return (registry, R, seed, entry)

/-- **Enter a checker's statement `gc` by the seed of its lemma**, with the theorem `entry` that
`seedOfStatement` gives: `gc` is closed by it, and the goal left is `CtxRealized registry dt seed →
False`, with the trace's hypotheses `dt`, `htr`, `hfu` and `hnonredundant` in scope, where
`seed` is a literal the kernel evaluates `seedOf φ` to. -/
def enterBySeedOf (gc : MVarId) (entry registry seed : Expr) :
    MetaM MVarId := do
  let .forallE _ hTy _ _ ← whnf (← inferType entry)
    | throwError "check: unexpected shape of the entry{indentExpr entry}"
  let h ← mkFreshExprSyntheticOpaqueMVar hTy (← gc.getTag)
  gc.assign (mkApp entry h)
  -- exactly the trace binders: `dt`, `htr`, `hfu`, and `hnonredundant`
  let (fvars, g) ← h.mvarId!.introN 3
  let g := (← g.intro `hnonredundant).2
  g.withContext do
    let leafTy ← mkArrow
      (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, .fvar fvars[0]!, seed])
      (mkConst ``False)
    g.replaceTargetDefEq leafTy

/-- **Whether the registry has a source table refined under restrictions**
(`DefaultGraphSourcesUnderRestrictions`, which `source_table with` registers for lemmas under
restrictions): only then does `certify` enter a goal under restrictions with the hypothesis that
they hold on its trace, so that the entry of every other goal is as it was. -/
def hasRestrictedTable (registry : Expr) : MetaM Bool := do
  let cls := `Tamalean.Metatheory.Refutation.Checker.DefaultGraphSourcesUnderRestrictions
  unless (← getEnv).contains cls do return false
  try
    let ty ← mkAppOptM cls #[none, none, some registry, none]
    return (← synthInstance? ty).isSome
  catch _ => return false

/-- **Enter a goal under restrictions by its seed, with the restrictions on its trace**: for the
checker's statement `gc`, `(φ.restricted Rs).HoldsNonRedundant registry R` with the formula written
out over the elements `Rs` (`enterRestrictions`), through
`Seed.holdsNonRedundant_restricted_of_seedOf`.  The goal left is `CtxRealized registry dt seed →
False`, as `enterBySeedOf` leaves it, with `hrestrictions : registry.RestrictionsHold Rs dt` in
scope after `hnonredundant`: a trace that realizes the seed satisfies the restrictions.  `none`
where the registry has no table refined under restrictions (`hasRestrictedTable`), or where the
theorem does not apply; the caller then enters the goal by its seed alone (`enterBySeedOf`). -/
def enterBySeedOfRestricted? (gc : MVarId) (registry R : Expr)
    (restricted? : Option (Expr × List Expr × Expr)) (seed : Expr) : MetaM (Option MVarId) := do
  let some (sig, Rs, φ) := restricted? | return none
  let thm := `Tamalean.Metatheory.Refutation.Seed.holdsNonRedundant_restricted_of_seedOf
  unless (← getEnv).contains thm do return none
  unless ← hasRestrictedTable registry do return none
  let RsE ← mkListLit (mkApp (mkConst ``TraceFormula) sig) Rs
  let ψ := mkApp3 (mkConst `Tamalean.Spec.TraceFormula.restricted) sig RsE φ
  let nnf ← mkAppOptM ``TraceFormula.toNNF #[some sig, some (mkConst ``Bool.true), some ψ]
  let closed ← mkAppOptM ``NNFFormula.closed #[some sig, some nnf]
  unless (← kernelWhnf closed).isConstOf ``Bool.true do return none
  let hc ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq closed (mkConst ``Bool.true))
  let entry ←
    mkAppOptM thm #[some sig, none, some registry, none, some R, some RsE, some φ, some hc]
  let .forallE _ hTy body _ ← whnf (← inferType entry)
    | throwError "check: unexpected shape of the entry{indentExpr entry}"
  -- the entry proves the checker's statement: its formula is `φ.restricted Rs`, written out
  unless ← isDefEq body (← gc.getType) do return none
  let h ← mkFreshExprSyntheticOpaqueMVar hTy (← gc.getTag)
  gc.assign (mkApp entry h)
  -- the trace binders `dt`, `htr`, `hfu`, `hnonredundant`, and `hrestrictions`
  let (fvars, g) ← h.mvarId!.introN 3
  let (_, g) ← g.intro `hnonredundant
  let (_, g) ← g.intro `hrestrictions
  g.withContext do
    let leafTy ← mkArrow
      (← mkAppM `Tamalean.Metatheory.Refutation.Checker.CtxRealized #[registry, .fvar fvars[0]!, seed])
      (mkConst ``False)
    return some (← g.replaceTargetDefEq leafTy)

/-- **Enter a goal and its seed**: the goal left is `CtxRealized registry dt seed → False`, with the
trace's hypotheses and `hnonredundant` in scope, over the traces the criteria `entry` gives keep
(`checkerGoal`): `certify_all_traces` enters a lemma over every trace as one over the traces no
criteria keep (`AllTracesEntry.noCriteria`).  Nothing is checked: the seed is the goal, which a
plan closes (`checkTree_sound`).

The seed is the seed of the lemma, `Seed.seedOf φ`, as the kernel evaluates it, and the entry is
the theorem that a trace realizes it where it violates the lemma
(`Seed.holdsNonRedundant_of_seedOf`); a lemma it does not apply to is refused
(`seedOfStatement`).

`restricted?` holds the restrictions of a lemma under restrictions, read before they were written
into its formula (`restrictionsOfLemma?`): where the registry has a table refined under
restrictions, the goal is entered with the hypothesis that they hold on the trace
(`enterBySeedOfRestricted?`). -/
def enterSeed (tactic : String) (entry : AllTracesEntry := .refuse)
    (restricted? : Option (Expr × List Expr × Expr) := none) :
    Lean.Elab.Tactic.TacticM Unit := do
  let gc ← checkerGoal tactic (← getMainGoal) entry
  -- over the traces no criteria keep there is no table refined under restrictions to read
  let restricted? := if entry == .noCriteria then none else restricted?
  let (registry, R, seed, thm) ← seedOfStatement tactic (← gc.getType)
  if let some g ← enterBySeedOfRestricted? gc registry R restricted? seed then
    Lean.Elab.Tactic.setGoals [g]
    return
  Lean.Elab.Tactic.setGoals [← enterBySeedOf gc thm registry seed]

end Tamalean.Engine.Refutation.Checker

/-! ## The goals the step tactics work on

`refute_enter` leaves goals `CtxRealized registry dt ctx → False` with the hypothesis
`hnonredundant : R.NonRedundant dt` in scope; the step tactics, the leaf tactics and `certify`
read them so. -/

namespace Tamalean.Engine.Refutation.Interactive

open Lean Lean.Meta Tamalean.Engine.Refutation.Checker

/-- The criteria `R` and the hypothesis `hnonredundant : R.NonRedundant dt` of an interactive
goal: `refute_enter` enters every goal over non-redundant traces, and the step tactics check
their reductions and plans over them.  A goal without the hypothesis is not one they work on. -/
def recoverNonRedundantHyp : MetaM (Expr × FVarId) := do
  let mut fvars := #[]
  for ldecl in (← getLCtx) do
    unless ldecl.isImplementationDetail do fvars := fvars.push ldecl.fvarId
  let some found ← nonRedundantHyp? fvars
    | throwError "no `NonRedundant` hypothesis in scope: the step tactics work over \
        non-redundant traces, on a goal `refute_enter` produced"
  return found

/-- Read `(sig, registry, dt, ctx)` out of an interactive goal of the shape
`⊢ CtxRealized registry dt ctx → False`. -/
def parseInteractiveGoal (g : MVarId) : MetaM (Expr × Expr × Expr × Expr) := do
  let tgt ← whnfR (← g.getType)
  let .forallE _ dom body _ := tgt
    | throwError "expected a goal `CtxRealized … → False`, got{indentExpr tgt}"
  unless body.isConstOf ``False do
    throwError "expected the goal's codomain to be `False`, got{indentExpr tgt}"
  -- `CtxRealized` is the proof library's, so it is named by its literal name
  let dom := (← whnfR dom).cleanupAnnotations
  if dom.isAppOfArity `Tamalean.Metatheory.Refutation.Checker.CtxRealized 6 then
    let args := dom.getAppArgs
    return (args[0]!, args[2]!, args[4]!, args[5]!)
  throwError "expected the goal's hypothesis to be `CtxRealized …`, got{indentExpr dom}"

/-- The constraints `cs` that `keep` keeps, as a literal list, with the proof that it is a
sublist of the literal list of `cs` (`List.Sublist`, built constructor by constructor, so the
kernel checks it by matching). -/
def sublistE (cTy : Expr) (cs : List Expr) (keep : List Bool) : MetaM (Expr × Expr) := do
  let mut sub := mkApp (mkConst ``List.nil [Level.zero]) cTy
  let mut full := mkApp (mkConst ``List.nil [Level.zero]) cTy
  let mut pf := mkApp (mkConst ``List.Sublist.slnil [Level.zero]) cTy
  for (c, k) in (cs.zip keep).reverse do
    let full' := mkApp3 (mkConst ``List.cons [Level.zero]) cTy c full
    if k then
      pf := mkAppN (mkConst ``List.Sublist.cons_cons [Level.zero]) #[cTy, sub, full, c, pf]
      sub := mkApp3 (mkConst ``List.cons [Level.zero]) cTy c sub
    else
      pf := mkAppN (mkConst ``List.Sublist.cons [Level.zero]) #[cTy, sub, full, c, pf]
    full := full'
  return (sub, pf)

end Tamalean.Engine.Refutation.Interactive
