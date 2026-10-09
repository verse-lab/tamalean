import Tamalean.Engine.Proof.Constraints.ClashCloser
import Tamalean.Engine.Proof.Constraints.TimeGuard
import Tamalean.Engine.Proof.Constraints.SlotClasses
import Tamalean.Engine.Proof.Constraints.OccursCheck
import Tamalean.Engine.Proof.Constraints.AtomPartition
import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Engine.Normalized.FormulaInst
import Tamalean.Engine.Proof.Checker.Instantiate
import Tamalean.Engine.Proof.Invariants.KuLog
import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Proof.Uniqueness.LinearCollision
import Tamalean.Engine.Proof.Checker.Refutation
import Tamalean.Engine.Proof.Checker.NodeEq
import Tamalean.Engine.Proof.Checker.Edges
import Tamalean.Engine.Proof.Checker.Exploit
import Tamalean.Engine.Proof.Checker.KdChains
import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Normalized.RegistryEvidence
import Tamalean.Engine.Syntax.Formula
import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Engine.Theory.DestructorConservative

/-!
# `checkPlan`: verified, decidable refutation-plan checkers (Phase B core)

This is the verified-*function* counterpart of the `replay` tactic.  Where `replay`
interprets a `Plan` interactively (using the proof context and automation, with no
acceptance guarantee), the functions here decide the **static validity** of a plan
shape as a `Bool` over patterns + registry, and a one-time soundness lemma lifts
`= true` to the property over any valid trace.  The hard, context-and-automation
reasoning lives *once* in the soundness lemma; per-use it is `Bool` evaluation plus
the lemma — the path to a provable acceptance contract (`checkPlan_complete`).

We build it shape-by-shape, factoring out the reusable soundness.  First: the
depth-0 **collision** shape (`consumes` + `consumes` + `freshUnique` + `contra`),
which the recursive `checkPlan` will dispatch to and the tactic can call directly.

**Nodes.**  A reduction that adds a step adds it as a node (`Constraint.node`): its rule and the
instance the reduction found (`matchedRuleBody` here; `stepRecord` and `recvRecord` for the steps
of a chain, `coerceAtSlot` for a `coerce` the criteria order).  Its side conditions and its
actions stand next to it, as the reductions read them most.  No reduction but `nodeEq` reads a
node as such.  Each reads the context through its expansion (`Ctx.expand`, every node replaced by
its loose record) wherever it reads what a node records: a step's rule (`ruleAt`), its premises
(`premiseAt`, `frPremise`, `factInState`), its conclusions (`conclusionAt`), its actions
(observations) and its side conditions (sort conditions).  What a node never records (equations,
orderings, the formulas the reductions open or instantiate, chains) it reads off the context
itself, which the expansion leaves as it is.  Every case extends the context itself, with fresh
slots and metavariables above its ceilings, so a node stays a node.  The soundness of reading
through the expansion is the expansion's (`Ctx.expand_holds`).  `nodeEq` reads nodes, and reads
the context.

The proofs about these definitions are in `RefutationCheckerSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- Replace the metavariable `a` by `b`. -/
def metaSubst1 (a b : TermMetaId) : TermMetaId → Sig.GTermPattern :=
  fun m => if m = a then .metaVar b else .metaVar m

/-- The copy of a consumption constraint (`frPremise`, `premiseAt`) mentioning `a`, with `a`
replaced by `b`.  Reachable facts (`factInState`) are not copied: a copy would be chased
again as if it were a new fact. -/
def copyWith (a b : TermMetaId) : Constraint Sig → Option (Constraint Sig)
  | .frPremise n s => if a ∈ n.metas then some (.frPremise (n.subst (metaSubst1 a b)) s) else none
  | .premiseAt F s => if a ∈ F.metas then some (.premiseAt (F.subst (metaSubst1 a b)) s) else none
  | _ => none

/-- The copy of a consumption constraint (`frPremise`, `premiseAt`) mentioning a
metavariable the assignment moves, with every metavariable replaced by its representative. -/
def copyAssigned (A : List (TermMetaId × TermMetaId)) : Constraint Sig → Option (Constraint Sig)
  | .frPremise n s =>
      if n.metas.any (fun m => decide (repOf A m ≠ m))
      then some (.frPremise (n.subst (assignSubst A)) s) else none
  | .premiseAt F s =>
      if F.metas.any (fun m => decide (repOf A m ≠ m))
      then some (.premiseAt (F.subst (assignSubst A)) s) else none
  | _ => none

/-! ## The sharp-branch gates

A branch that projects the matcher's bindings into the rule body — instead of freshening
every rule parameter and carrying per-argument equations — is sound as soon as evaluation
and *normalized* evaluation agree on the two patterns involved.  That does not need the
normalizer to be the identity everywhere; it needs

* the carrier to be the identity on **destructor-free** terms (`constructorStructural`);
* the registry to be **variable-originating and constructor-only** (`groundedB`), so a step's
  normalized valuation is destructor-free at every meta a conclusion or an action can mention; and
* the **query** to be constructor-built, so its occurrence in the trace pins its own
  metavariables to destructor-free normal forms;

**or**, pattern-locally (`CertCheck`'s third disjunct — the route the anchored `KD` source
takes with `DerivedSources.anchoredGateAlong`): the query and the registry patterns with
its head are built from symbols the carrier is argument-wise at, with normal-form concrete
subterms (`argwiseNormal`).  On a carrier that genuinely normalizes
(`constructorStructural = false`) the first two disjuncts refuse *every* query; the third
admits `Gen(?0, ?1)`, `K(?1)`, `!Exp(?6, ?3)` — every pattern that mentions no symbol the
carrier normalizes at — already at the default `argwise`, the carrier's own, which is where
the reduction checker evaluates the gates and whose law is the theory's `argwise_sound`
field (`GTheory.argwiseFuncs_self`).

Everything the soundness proofs need is *derived* from the gate being `true`; the one
hypothesis a theorem below grows is the carrier law at the chosen `argwise`, trivial at
the default. -/

/-- The sharp-branch gate for an action query.  Definitionally `certActionGate`
(`certActionGate_eq`). -/
def sharpActionGate (registry : GRuleRegistry Sig) (A : GActionPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedB && A.constructorOnly)
    || (A.argwiseNormal registry.theory.normTerm argwise
          && registry.actionsArgwiseNormal argwise A)

/-- The sharp-branch gate for a fact query.  Definitionally `certFactGate`
(`sharpFactGate_eq`), which `lineageCoverCheck` also consumes. -/
def sharpFactGate (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedB && F.constructorOnly)
    || (F.argwiseNormal registry.theory.normTerm argwise
          && registry.conclusionsArgwiseNormal argwise F)

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The head symbol of a pattern is one `argwise` admits.  A metavariable or a concrete
term has no head to decompose an equation at. -/
def headArgwise (argwise : Sig.FunSym → Bool) : Sig.GTermPattern → Bool
  | .func f _ => argwise f
  | _ => false

/-- The sharp-branch gate for decomposing a term equation: normalization must be
argument-wise at the common head symbol.  The pattern-local disjunct asks exactly that —
`argwise` at the head — since the decomposition (`sharpTermGate_decompose`) reads nothing
else; the two sides share the head by the reduction's own check. -/
def sharpTermGate (registry : GRuleRegistry Sig) (lhs : Sig.GTermPattern)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && lhs.constructorOnly)
    || headArgwise argwise lhs

/-!
## The **structural** checker: recursion on the `Plan` tree

The functions below
**recurse on the `Plan` datatype**, dispatching per node/constructor.  Validity is
tracked by a reified **constraint context** (`Ctx`): each `Reduction` consumes a
context and yields one refined context per case (the `consumes`/`freshUnique`
primitives, reified); each `Closer` decides inconsistency of a context.

A `Constraint` is a *syntactic* token whose meaning (`Constraint.holds`) is the
corresponding `Prop` about the trace, under the framework's two valuations: a
`TermValuation` (`tv`, resolving term metas) and a `TimeValuation` (`iv`, mapping
the plan's abstract step *slots* — `TimeMetaId`s — to concrete trace indices), and the
trace's provider assignment `π` (which earlier conclusion supplies each premise).  A
context is *realised* (`CtxRealized`) when some single pair `(tv, iv)`, with a provider
assignment of the trace, makes every constraint hold; the soundness lemma threads that one
pair through the reductions, exactly mirroring how the hand proof reuses `i`/`j` (and the
terms) across `consumes`/`freshUnique`/`contra`, and passes `π` on unchanged.
-/

/-- The state-facing branch of `consumes`: for a non-`Fr` premise `L`, find an
`observed A slot`, check the generic action-to-premise bridge, and add
`factInState L slot`.  The offset bounds the existing context as well as `A` and
`L`, so the soundness proof may extend the term valuation with the emitting
step's hidden parameters while preserving every old constraint. -/
def checkConsumesStateReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat) : Option (List (Ctx Sig)) :=
  match (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot =>
    if decide (metaCeil A.metas ≤ off)
        && decide (metaCeil L.metas ≤ off)
        && decide (ctxTermCeil ctx ≤ off)
        && actionConsumesFactCheckCS registry A L off then
      some [Constraint.factInState L slot :: ctx]
    else none

/-- The `consumes A L off` reduction needs an `observed A slot` already in
`ctx`.  The established `Fr` behavior remains linear: it adds
`frPremise nPat slot` via `actionConsumesFactU_sound`.  Every other fact uses
the persistent/full-state bridge `actionConsumes_state` and adds
`factInState L slot`. -/
def checkConsumesReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (L : GFactPattern Sig) (off : Nat) : Option (List (Ctx Sig)) :=
  match L with
  | .Fr nPat =>
      -- find an `observed A slot` in `ctx`, reuse its slot
      match (ctx.expand.filterMap fun c => match c with
              | .formula (.atom true (.action A' slot)) =>
                  if A' = A then some slot else none
              | _ => none).head? with
      | none => none
      | some slot =>
        if decide (metaCeil A.metas ≤ off)
            && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
            && (GFactPattern.Fr nPat).isLinear
            && actionConsumesFactCheckCS registry A (.Fr nPat) off then
          some [Constraint.frPremise nPat slot :: ctx]
        else none
  | _ => checkConsumesStateReduction registry ctx A L off

/-! A focused computation: the built-in `isend` rule consumes `KU(m)` when it
emits `K(m)`, so non-linear `consumes` adds the corresponding reachable-state
constraint. -/

/-- All unordered pairs of a slot list. -/
def slotPairs : List TimeMetaId → List (TimeMetaId × TimeMetaId)
  | [] => []
  | s :: rest => rest.map (fun t => (s, t)) ++ slotPairs rest

/-- `n'` names the same nonce as `nPat`: syntactically, or — under a carrier whose
constructors are not structural, where equations are kept rather than substituted — after
substituting the context's definitions into both. -/
def sameNonce (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (nPat n' : Sig.GTermPattern) :
    Bool :=
  decide (n' = nPat) || (!registry.theory.constructorStructural &&
    let defs := ctxDefs registry.theory ctx
    decide (resolveN defs (defs.length + 1) n' = resolveN defs (defs.length + 1) nPat))

/-- The `freshUnique nPat` reduction: adds the `eqIdx` of **every distinct pair** of
slots consuming `Fr nPat` (`fresh_consumed_unique`, pairwise; the patterns compared by
`sameNonce`) — the whole equivalence class in one application, so no pair-selection
policy exists to miss the link a later `stepActionEq`/closer needs. -/
def checkFreshUniqueReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  if E.frFromFresh then
    if ((slotPairs (ctx.expand.filterMap fun c => match c with
          | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
          | _ => none)).filter (fun p => p.1 != p.2)).isEmpty then none
    else
      some [((slotPairs (ctx.expand.filterMap fun c => match c with
          | .frPremise n' slot => if sameNonce registry ctx nPat n' then some slot else none
          | _ => none)).filter (fun p => p.1 != p.2)).map
        (fun p => Constraint.eqIdx p.1 p.2) ++ ctx]
  else none

/-- **The record of one matched rule firing at `p`**: the step as a node, the instance of `lr`
the bindings `σ` give, with the parameters they leave unbound renamed above `off`
(`Node.ofSubst`), followed by its side conditions and its actions, in the rule's order.  Its
premises and conclusions are the node's: a reader reads them, its rule too, through the
context's expansion (`Ctx.expand`), where they stand as the reductions recorded them before
nodes (the premises in the state and as premises of the step, an `Fr` premise as consumed).
Shared between the producer and action-origin reductions. -/
def matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  .node p (Node.ofSubst lr (σ.toSubstOffset off)) ::
    (lr.rule.sideConditions.map (fun c => .termCondition (c.subst (σ.toSubstOffset off))) ++
      lr.rule.actions.map (fun ap => Constraint.observed (ap.subst (σ.toSubstOffset off)) p))

/-- The per-argument equations imposed when two action patterns denote the same
ground action.  The action analogue of `sourceFactEquations`. -/
def actionArgEquations : GActionPattern Sig → GActionPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => some [(a, b)]
  | .ProtoAction s as, .ProtoAction t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

/-- Conditional evidence for an emitter that cannot be projected by the
directional matcher.  Rule parameters are shifted into a fresh namespace and
argument equations retain the relation between the emitted action and query. -/
def actionConditionalBody (lr : GLawfulProtocolRule Sig)
    (source query : GActionPattern Sig) (off : Nat) (slot : TimeMetaId) : Ctx Sig :=
  let empty : Bindings Sig := []
  let shiftedSource := source.subst (empty.toSubstOffset off)
  let equations := (actionArgEquations shiftedSource query).getD []
  matchedRuleBody lr empty off slot ++
    equations.map (fun equation => Constraint.eqTerm equation.1 equation.2)

/-- The candidate **emitter** branches for `actionOrigin A` reusing the observed
`slot`.  Each non-clashing action `ap` contributes a branch.  When syntactic
projection matching is valid, its bindings instantiate the rule evidence;
otherwise the rule parameters are freshened and per-argument equations relate
`ap` to `A`.  The actual emitter cannot clash with `A`, so it is among these
candidates. -/
def actionOriginBranches (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig) (A : GActionPattern Sig) (slot : TimeMetaId) : List (Ctx Sig) :=
  let off := max (metaCeil A.metas) (ctxTermCeil ctx)
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if registry.theory.clashAction ap A then none
      else some <|
        withExploit registry
          (match if sharpActionGate registry A then matchActionPat ap A [] else none with
            | some σ => matchedRuleBody lr σ off slot
            | none => actionConditionalBody lr ap A off slot) (ctxSlotCeil ctx)
        ++ ctx

/-- The `actionOrigin A` reduction: needs an `observed A slot`; branches over the
emitter rules (`actionOriginBranches`). -/
def checkActionOriginReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig)
    (A : GActionPattern Sig) : Option (List (Ctx Sig)) :=
  match (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot => some (actionOriginBranches registry ctx A slot)

/-- The `actionOriginAt A slot` reduction: needs `observed A slot` in the context. -/
def checkActionOriginAtReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig)
    (A : GActionPattern Sig) (slot : TimeMetaId) : Option (List (Ctx Sig)) :=
  if ctx.expand.contains (Constraint.observed A slot) then
    some (actionOriginBranches registry ctx A slot)
  else none

/-- **The cases of `solveAction s A` at a slot with the node `n`**: one per action of the node
that does not clash with `A`, with the equations of the two's arguments that are not trivial.
Tamarin unifies an action goal at a node with a rule with one of the node's actions
(`solveAction`, `Theory/Constraint/Solver/Goals.hs`). -/
def nodeActionBranches (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Node Sig)
    (A : GActionPattern Sig) : List (Ctx Sig) :=
  n.actions.filterMap fun a =>
    if registry.theory.clashAction a A then none
    else (actionArgEquations a A).map fun eqs =>
      (eqs.filter fun e => e.1 != e.2).map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx

/-- **The `solveAction s A` reduction**: needs `observed A s` in the context's expansion.  At a
slot where the context records a node, the cases are the node's actions that can be `A`
(`nodeActionBranches`); at a slot without one, the rules' (`actionOriginBranches`). -/
def checkSolveActionReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig) (s : TimeMetaId) (A : GActionPattern Sig) : Option (List (Ctx Sig)) :=
  if ctx.expand.contains (Constraint.observed A s) then
    match (nodesAt ctx s).head? with
    | some n => some (nodeActionBranches registry ctx n A)
    | none => some (actionOriginBranches registry ctx A s)
  else none

/-- Conditional evidence for a non-projectable producer.  Every source-rule
parameter is shifted into a fresh namespace, and equalities retain the relation
between its structured conclusion and the open query. -/
def producerConditionalBody (lr : GLawfulProtocolRule Sig)
    (source query : GFactPattern Sig) (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  let empty : Bindings Sig := []
  let shiftedSource := source.subst (empty.toSubstOffset off)
  let equations := (sourceFactEquations shiftedSource query).getD []
  matchedRuleBody lr empty off p ++
    equations.map (fun equation => Constraint.eqTerm equation.1 equation.2)

/-- The consuming slot of a `producer F` query: the first `factInState F slot`
in the context.  Deterministic, so the soundness proof can destruct the same
occurrence the checker selected. -/
def consumedSlot? (F : GFactPattern Sig) (ctx : Ctx Sig) : Option TimeMetaId :=
  (ctx.filterMap fun c => match c with
    | .factInState F' slot => if F' = F then some slot else none
    | _ => none).head?

/-- The candidate **producer** branches for `producer F` consuming a `factInState
F slot`. Each rule in the resolved source set with a conclusion
`fp` matching `F` (bindings `σ`) becomes one branch: a fresh slot `p`
(`ctxSlotCeil ctx`) names the producing step, which `Sources.producer` places
strictly before the consuming step (`ltIdx p slot`).  The rule's substituted
actions are surfaced as observations, and its substituted premises as facts
available before `p`, following the rule identity and side conditions (with an
additional linear view for `Fr`).  If directional projection matching fails, the
rule parameters are freshened and argument equations relate the structured
conclusion to the open query. -/
def producerBranches (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) : List (Ctx Sig) :=
  let off := max (metaCeil F.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  (registry.resolveSources refs F).rules.flatMap fun lr =>
    lr.rule.conclusions.filterMap fun fp =>
      if registry.theory.clashFact fp F then none
      else some <|
        Constraint.ltIdx p slot ::
        withExploit registry
          (match if sharpFactGate registry F then matchFactPat fp F [] else none with
            | some σ => matchedRuleBody lr σ off p
            | none => producerConditionalBody lr fp F off p) (ctxSlotCeil ctx + 1)
        ++ ctx

/-! Focused producer computations: ordinary premises become `factInState`, and
fresh premises additionally retain their linear view. -/

/-- Materialize the OR of refined source cases.  `FactSourceCase.materialize` owns
the constraint construction, so a refinement can contribute only conjunctive
reachable ingredient facts — each placed strictly before the consuming
`querySlot` via an `ltIdx` edge. -/
def refinedSourceBranches (ctx : Ctx Sig) (querySlot : TimeMetaId)
    (cases : List (FactSourceCase Sig)) : List (Ctx Sig) :=
  cases.map (fun sourceCase => sourceCase.materialize querySlot ctx)

/-- **The cases of `producer F`** for the query `factInState F slot` of `ctx`: a resolved AND-OR
refinement's finite source cases, when it gives some for `ctx`, read through its expansion
(`Ctx.sourceView`); otherwise the immediate rules selected by `resolveSources refs F`
(`producerBranches`). -/
def producerCases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) : List (Ctx Sig) :=
  match (registry.resolveSources refs F).refined with
  | some refined =>
      match refined.alternatives ctx.sourceView with
      | some cases => refinedSourceBranches ctx slot cases
      | none => producerBranches registry refs ctx F slot
  | none => producerBranches registry refs ctx F slot

/-- The `producer F` reduction needs an exact `factInState F slot`, the first of the context's
expansion (`Ctx.expand`): one of the context, or of the loose record of one of its nodes.  Its
cases are `producerCases`. -/
def checkProducerReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) : Option (List (Ctx Sig)) :=
  match consumedSlot? F ctx.expand with
  | some slot => some (producerCases registry refs ctx F slot)
  | none => none

/-- The `producerAt F slot` reduction: `producer F` for the occurrence `factInState F slot` of
the context's expansion, whichever of the occurrences of `F` it is.  The cases are those of
`checkProducerReduction`, with `slot` as the consuming slot: every fact the context places in a
state has them. -/
def checkProducerAtReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) : Option (List (Ctx Sig)) :=
  if ctx.expand.contains (Constraint.factInState F slot) then
    some (producerCases registry refs ctx F slot)
  else none

/-- **The cases of `solvePremise t l`**, for the premise `P` at position `l` of the node at `t`:
one per rule of the registry and conclusion `fp` of it, at position `k`, that does not clash with
`P`.  A fresh slot `p` (`ctxSlotCeil ctx`) names the providing step, which concludes `fp` at
position `k`; the case records its node, side conditions and actions as `producer`'s cases do
(`matchedRuleBody` where `fp` matches onto `P`, else `producerConditionalBody` with the equations
of the two), and the edge from conclusion `k` of `#p` to premise `l` of `#t`, which orders `#p`
before `#t`. -/
def solvePremiseBranches (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig) (P : GFactPattern Sig) (t : TimeMetaId) (l : Nat) : List (Ctx Sig) :=
  let off := max (metaCeil P.metas) (ctxTermCeil ctx)
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.zipIdx.filterMap fun (fp, k) =>
      if registry.theory.clashFact fp P then none
      else some <|
        Constraint.edge p k t l ::
        withExploit registry
          (match if sharpFactGate registry P then matchFactPat fp P [] else none with
            | some σ => matchedRuleBody lr σ off p
            | none => producerConditionalBody lr fp P off p) (ctxSlotCeil ctx + 1)
        ++ ctx

/-- **The `solvePremise t l` reduction**: the first node the context records at `t` has a
premise at position `l`; its cases are `solvePremiseBranches`. -/
def checkSolvePremiseReduction (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) : Option (List (Ctx Sig)) :=
  match (nodesAt ctx t).head? with
  | some n =>
      match n.premise? l with
      | some P => some (solvePremiseBranches registry ctx P t l)
      | none => none
  | none => none

/-- Open a positive existential action at a fresh time slot.  Only the canonical
NNF shape `exT bound (atom true (action A bound))` is accepted.  The original
formula remains in the context; the new observation records its witness in the
same single formula representation used by every trace-level constraint. -/
def checkOpenExistsAction (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .exT bound (.atom true (.action A bodySlot)) =>
        if bodySlot = bound then
          let witnessSlot : TimeMetaId := ⟨ctxSlotCeil ctx⟩
          some [Constraint.observed A witnessSlot :: ctx]
        else none
    | _ => none
  else none

/-- Decompose one NNF connective.  Conjunction adds both children to one case;
disjunction creates one case per child.  Atoms and quantifiers require different
reductions and are rejected here. -/
def checkDecomposeFormula (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .and left right => some [[.formula left, .formula right] ++ ctx]
    | .or left right => some [[.formula left] ++ ctx, [.formula right] ++ ctx]
    | _ => none
  else none

/-- A rule emits at most one action pattern compatible with either query: the
non-clashing action lists agree and have at most one element. -/
def uniqueEmitterPair (registry : GRuleRegistry Sig) (r : GLawfulProtocolRule Sig)
    (A₁ A₂ : GActionPattern Sig) : Bool :=
  let l₁ := r.rule.actions.filter (fun ap => !registry.theory.clashAction ap A₁)
  let l₂ := r.rule.actions.filter (fun ap => !registry.theory.clashAction ap A₂)
  decide (l₁.length ≤ 1) && decide (l₁ = l₂)

/-- The `stepActionEq A₁ A₂` reduction: two observed actions at the same (or
provably `tEq`-equal) slot, emitted by a rule with a unique non-clashing action
pattern for both, evaluate identically — adds their per-argument `eqTerm`
equations to the context. -/
def checkStepActionEqReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (A₁ A₂ : GActionPattern Sig) : Option (List (Ctx Sig)) :=
  match (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A₁ then some slot else none
          | _ => none).head?,
        (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A₂ then some slot else none
          | _ => none).head? with
  | some s, some t =>
      if decide (s = t) || ctx.contains (.formula (.atom true (.tEq s t)))
          || ctx.contains (.formula (.atom true (.tEq t s))) then
        match (ctx.expand.filterMap fun c => match c with
                | .ruleAt r u => if u = s ∨ u = t then some (r, u) else none
                | _ => none).head? with
        | some (r, _) =>
            if uniqueEmitterPair registry r A₁ A₂ then
              match actionArgEquations A₁ A₂ with
              | some equations =>
                  some [equations.map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
              | none => none
            else none
        | none => none
      else none
  | _, _ => none

/-- The `rewriteObserved A src dst` reduction: an observed action plus a context
equation (either orientation) yields the observation with `src` replaced by
`dst` — a pure, evaluation-preserving rewrite. -/
def checkRewriteObservedReduction (ctx : Ctx Sig) (A : GActionPattern Sig)
    (src dst : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  match (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot =>
      if ctx.contains (Constraint.eqTerm src dst)
          || ctx.contains (Constraint.eqTerm dst src) then
        some [Constraint.observed (A.replaceP src dst) slot :: ctx]
      else none

/-- The `rewriteFact F src dst` reduction: a reachable fact plus a context
equation (either orientation) yields the same state query with `src` replaced
by `dst`.  The replacement is sound modulo the registry theory because facts
are interpreted only after normalization. -/
def checkRewriteFactReduction (ctx : Ctx Sig) (F : GFactPattern Sig)
    (src dst : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  match consumedSlot? F ctx.expand with
  | none => none
  | some slot =>
      if ctx.contains (Constraint.eqTerm src dst)
          || ctx.contains (Constraint.eqTerm dst src) then
        some [Constraint.factInState (F.replaceP src dst) slot :: ctx]
      else none

/-- The equation `lhs = rhs` of the context, read after the context's definitions are
substituted into its sides (`ctxDefs`): two applications of one symbol, at which the gate
allows a decomposition, give the equations of their arguments; and when one of the substituted
sides is a metavariable, the equation of the two is added.  That one needs no gate: it holds
as the context's equation does, and the context's definitions then read it as the definition
of that metavariable, which the equation as recorded could not be, its own metavariable having
a definition already. -/
def decomposeResolved (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (lhs rhs : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  if ctx.contains (Constraint.eqTerm lhs rhs) || ctx.contains (Constraint.eqTerm rhs lhs) then
    let defs := ctxDefs registry.theory ctx
    match resolveN defs (defs.length + 1) lhs, resolveN defs (defs.length + 1) rhs with
    | .func f as, .func g bs =>
        if sharpTermGate registry (.func f as) && decide (f = g ∧ as.length = bs.length) then
          some [(as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
        else none
    | .metaVar a, r => some [Constraint.eqTerm (.metaVar a) r :: ctx]
    | l, .metaVar b => some [Constraint.eqTerm l (.metaVar b) :: ctx]
    | _, _ => none
  else none

/-- The `decomposeTermEq lhs rhs` reduction: a context equation between two
same-headed function applications yields the per-argument equations.  An equation one side of
which the context records as no application is read after the context's definitions are
substituted (`decomposeResolved`): Tamarin keeps its equations solved, so every equation it
decomposes is one between substituted sides. -/
def checkDecomposeTermEqReduction (registry : GRuleRegistry Sig)
    (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) :
    Option (List (Ctx Sig)) :=
  match lhs, rhs with
  | .func f as, .func g bs =>
      if sharpTermGate registry (.func f as) &&
          (ctx.contains (Constraint.eqTerm (.func f as) (.func g bs))
          || ctx.contains (Constraint.eqTerm (.func g bs) (.func f as))) then
        if f = g ∧ as.length = bs.length then
          some [(as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
        else none
      else none
  | _, _ => decomposeResolved registry ctx lhs rhs

/-- The body of an openable time existential: a conjunction of signed atoms. -/
def conjSignedAtoms : NNFFormula Sig → Option (List (Bool × FormulaAtom Sig))
  | .atom b a => some [(b, a)]
  | .and l r =>
      match conjSignedAtoms l, conjSignedAtoms r with
      | some ls, some rs => some (ls ++ rs)
      | _, _ => none
  | _ => none

/-- The `openExistsFormula` reduction: open a positive `∃ #i. ⋀ atoms` at a
fresh witness slot, adding every signed atom with the bound slot renamed; any other body is
added whole, with the bound slot renamed (`openExistsGeneral`). -/
def checkOpenExistsFormula (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .exT bound body =>
        match conjSignedAtoms body with
        | some atoms =>
            let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
            some [atoms.map (fun sa =>
              Constraint.formula (.atom sa.1 (sa.2.renameSlot bound p))) ++ ctx]
        | none => openExistsGeneral ctx bound body
    | _ => none
  else none

/-- The `chainUnique A nPat chain off` reduction: two observations of `A`
collide through a certified linear lineage bottoming at `Fr nPat`
(`chainCollision_sound`) — adds their `eqIdx`. -/
def checkChainUniqueReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (ctx : Ctx Sig) (A : GActionPattern Sig) (nPat : Sig.GTermPattern)
    (chain : List (GFactPattern Sig)) (off : Nat) : Option (List (Ctx Sig)) :=
  if E.frFromFresh
      && decide (metaCeil A.metas ≤ off)
      && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
      && chainLinks registry nPat chain
      && actionConsumesFactCheckCS registry A (chainTop nPat chain) off then
    match (ctx.expand.filterMap fun c => match c with
            | .formula (.atom true (.action A' slot)) =>
                if A' = A then some slot else none
            | _ => none) with
    | s :: rest =>
      match (rest.filter (· ≠ s)).head? with
      | none => none
      | some t => some [Constraint.eqIdx s t :: ctx]
    | [] => none
  else none

/-- The `splitEq a b` reduction: `?a = ?b` (with the restated facts), or `?a ≠ ?b`. -/
def checkSplitEqReduction (ctx : Ctx Sig) (a b : TermMetaId) : Option (List (Ctx Sig)) :=
  if a = b then none
  else some [(Constraint.eqTerm (.metaVar a) (.metaVar b) :: ctx.expand.filterMap (copyWith a b))
      ++ ctx,
             .formula (.atom false (.mEq (.metaVar a) (.metaVar b))) :: ctx]

/-- The case of `splitAtoms` for one identification: its equations, the consumption
constraints restated over the representatives (read off the context's expansion), and the
distinctness of its classes. -/
def assignmentBranch (ctx : Ctx Sig) (A : List (TermMetaId × TermMetaId)) : Ctx Sig :=
  let reps := repsOf A
  ((A.filter fun p => decide (p.1 ≠ p.2)).map fun p =>
      Constraint.eqTerm (.metaVar p.1) (.metaVar p.2))
  ++ ctx.expand.filterMap (copyAssigned A)
  ++ (reps.flatMap fun a => (reps.filter fun b => decide (a.val < b.val)).map fun b =>
      Constraint.formula (.atom false (.mEq (.metaVar a) (.metaVar b))))
  ++ ctx

/-- The `splitAtoms l r` reduction: one case per identification of the nonces of the
context's equation `l = r` (after substituting the definitions) that fits it. -/
def checkSplitAtomsReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  if (ctxEqPairs registry.theory ctx).any (fun p => decide (p = (l, r))) then
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    (fittingAssignments registry.theory defs n (negEqs ctx) (freshMetasR defs n ctx.expand)
      (resolveN defs n l) (resolveN defs n r)).map (·.map (assignmentBranch ctx))
  else none

/-- The rule the context records at `slot` (its first `ruleAt … slot`). -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (ctx.filterMap fun c => match c with
    | .ruleAt R s => if s = slot then some R else none
    | _ => none).head?

/-- The `conclusionEq F G s t` reduction. -/
def checkConclusionEqReduction (ctx : Ctx Sig) (F G : GFactPattern Sig) (s t : TimeMetaId) :
    Option (List (Ctx Sig)) :=
  if ctx.expand.contains (.conclusionAt F s) && ctx.expand.contains (.conclusionAt G t)
      && (decide (s = t) || ctx.contains (Constraint.eqIdx s t)) then
    match ruleAtSlot? ctx.expand s, sourceFactEquations F G with
    | some R, some eqs =>
        if (R.rule.conclusions.filter fun fp => (sourceFactEquations fp F).isSome).length = 1
        then some [(eqs.map fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
        else none
    | _, _ => none
  else none

/-! ## Two instances of one rule at one step

A context records a step's rule (`ruleAt`) and what the instance that introduced the step gives:
its premises (`premiseAt`, `frPremise`), its actions (observations) and, for a protocol rule,
its conclusions (`conclusionAt`).  It records that each is a premise, an action or a conclusion of
the step, not which one.  When two slots are one time point, the step there has one instance,
and what the two slots record are facts of it.  Two of them are one fact when the rule has one
pattern only that either can be an instance of: then both are that pattern's instance.  A rule
with two premises that no clash tells apart (two `Fr`, say) gives no equation between such
premises; its parameters are equated through the facts in which they also occur. -/

/-- The premises the context records at `slot`: its `premiseAt`, and its `frPremise` as `Fr`. -/
def premisesAtSlot (ctx : Ctx Sig) (slot : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .premiseAt F s => if s = slot then some F else none
    | .frPremise n s => if s = slot then some (.Fr n) else none
    | _ => none

/-- The conclusions the context records at `slot`. -/
def conclusionsAtSlot (ctx : Ctx Sig) (slot : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .conclusionAt F s => if s = slot then some F else none
    | _ => none

/-- The actions the context observes at `slot`. -/
def actionsAtSlot (ctx : Ctx Sig) (slot : TimeMetaId) : List (GActionPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action A s)) => if s = slot then some A else none
    | _ => none

/-- `x` and `y` can only be instances of one and the same pattern of `pats`: the patterns that
`clash` does not rule out are the same for both, and at most one (`uniqueEmitterPair`, for any
kind of pattern). -/
def onePattern {α β : Type} [DecidableEq α] (clash : α → β → Bool) (pats : List α)
    (x y : β) : Bool :=
  let l₁ := pats.filter fun p => !clash p x
  let l₂ := pats.filter fun p => !clash p y
  decide (l₁.length ≤ 1) && decide (l₁ = l₂)

/-- The equations between the facts `xs` and `ys` recorded at two slots of one step, which
has one instance of a rule with the fact patterns `pats`. -/
def instanceFactEquations (T : GTheory Sig) (pats : List (GFactPattern Sig)) (same : Bool)
    (xs ys : List (GFactPattern Sig)) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  (instancePairs same xs ys).flatMap fun p =>
    if decide (p.1 ≠ p.2) && onePattern T.clashFact pats p.1 p.2 then
      (sourceFactEquations p.1 p.2).getD []
    else []

/-- `instanceFactEquations`, for the actions observed at the two slots. -/
def instanceActionEquations (T : GTheory Sig) (pats : List (GActionPattern Sig)) (same : Bool)
    (xs ys : List (GActionPattern Sig)) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  (instancePairs same xs ys).flatMap fun p =>
    if decide (p.1 ≠ p.2) && onePattern T.clashAction pats p.1 p.2 then
      (actionArgEquations p.1 p.2).getD []
    else []

/-- The equations between what the context records at `s` and at `t`, two slots of one step
that fires `R`: between its premises, its actions and its conclusions.  Each equation once, and
none between a term and itself: a parameter of the rule occurs in several of its facts. -/
def instanceEquations (registry : GRuleRegistry Sig) (R : GLawfulProtocolRule Sig)
    (ctx : Ctx Sig) (s t : TimeMetaId) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  let same := decide (s = t)
  ((instanceFactEquations registry.theory R.rule.premises same
      (premisesAtSlot ctx s) (premisesAtSlot ctx t)
    ++ instanceActionEquations registry.theory R.rule.actions same
      (actionsAtSlot ctx s) (actionsAtSlot ctx t)
    ++ instanceFactEquations registry.theory R.rule.conclusions same
      (conclusionsAtSlot ctx s) (conclusionsAtSlot ctx t)).filter
        fun e => decide (e.1 ≠ e.2)).eraseDups

/-- The `instanceEq s t` reduction: `s` and `t` are one slot, or two of one class of the
context's slot equations, and the context records a rule at one of them; adds the equations
between what it records at the two (`instanceEquations`). -/
def checkInstanceEqReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (s t : TimeMetaId) : Option (List (Ctx Sig)) :=
  if decide (s = t) ||
      (let cls := slotClasses ctx; classRep cls s.val == classRep cls t.val) then
    match (ruleAtSlot? ctx.expand s).orElse fun _ => ruleAtSlot? ctx.expand t with
    | some R =>
        some [(instanceEquations registry R ctx.expand s t).map
          (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
    | none => none
  else none

/-- The `splitNotBefore i j` reduction: the context has `¬(#i < #j)`; then `#i = #j`, or
`#j < #i`. -/
def checkSplitNotBeforeReduction (ctx : Ctx Sig) (i j : TimeMetaId) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula (.atom false (.tLt i j))) then
    some [Constraint.eqIdx i j :: ctx, Constraint.ltIdx j i :: ctx]
  else none

/-- The `instantiate φ σ ρ` reduction: `φ` is in the context; its leading universals are
instantiated at `σ`/`ρ`, and the disjuncts the context does not refute are added
(`instantiateE`), closing the branch when none remain.  No observation is required: a guard
the context does not refute stays in the residual.  `φ`'s binders were moved above the
context's variables when it was seeded (`ReusableLemma.seed`), so the substitution is
normally capture-free; it is checked. -/
def checkInstantiateReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (φ : NNFFormula Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (List (Ctx Sig)) :=
  if ctx.contains (.formula φ) then
    let defs := ctxDefs registry.theory ctx
    match instantiateE registry defs (defs.length + 1) ctx.expand φ σ ρ with
    | some .ff => some []
    | some ψ => some [.formula ψ :: ctx]
    | none => none
  else none

/-- Rename the bound `x` to `?k`. -/
def openMsgSubst (x k : TermMetaId) : TermMetaId → Sig.GTermPattern :=
  fun y => if y = x then .metaVar k else .metaVar y

/-- The sort of an opened variable `?k`, as side conditions. -/
def sortConditions (s : VarSort) (k : TermMetaId) : List (Constraint Sig) :=
  match s with
  | .msg => []
  | .fresh => [.termCondition (.isFresh (.metaVar k))]
  | .pub => [.termCondition (.isConst (.metaVar k))]

/-- The `openExistsMsg` reduction: open the context's `∃x. ψ` at the fresh `?k`, adding
`ψ[x := ?k]` and `?k`'s sort. -/
def checkOpenExistsMsg (ctx : Ctx Sig) (φ : NNFFormula Sig) : Option (List (Ctx Sig)) :=
  if ctx.contains (.formula φ) then
    match φ with
    | .exM s x body =>
        let k : TermMetaId := ⟨ctxTermCeil ctx⟩
        if body.captureFree (openMsgSubst x k) id then
          some [.formula (body.subst (openMsgSubst x k) id) :: sortConditions s k ++ ctx]
        else none
    | _ => none
  else none

/-- Premise slots whose consumed fact is an instance of `top` that fixes every metavariable
of `top` below `off`. -/
def collideSlots (top : GFactPattern Sig) (off : Nat) (ctx : Ctx Sig) : List TimeMetaId :=
  ctx.filterMap fun c => match c with
    | .premiseAt F s =>
        match matchFactPat top F [] with
        | some σ =>
            if top.metas.all (fun m => decide (off ≤ m.val) || decide (σ.toSubst m = .metaVar m))
            then some s else none
        | none => none
    | _ => none

/-- The `consumerCollide nPat chain off` reduction. -/
def checkConsumerCollideReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) (chain : List (GFactPattern Sig)) (off : Nat) :
    Option (List (Ctx Sig)) :=
  if E.frFromFresh && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
      && chainLinks registry nPat chain then
    match collideSlots (chainTop nPat chain) off ctx.expand with
    | s :: rest =>
        match (rest.filter (· ≠ s)).head? with
        | some t => some [Constraint.eqIdx s t :: ctx]
        | none => none
    | [] => none
  else none

/-- Reify one **reduction** step by **dispatching to the per-kind checker**.  Each
arm produces one refined context per case, or `none` (rejecting — sound, as
rejection carries no obligation).  The per-kind soundness lemmas
(`checkConsumes…`/`actionOrigin_sound`/`producer_sound` and the inline
`freshUnique`) mirror this split.

The arms that need a fact about the registry's rules read it from the registry's evidence `E`
(`RegistryEvidence`), which a model decides once: `kuLog`, `kuFact`, `inLog`, the uniqueness of
fresh names (`freshUnique`, `chainUnique`, `consumerCollide`) and where a `KD` comes from
(`kdSource`). -/
def checkReduction (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Ctx Sig))
  | .consumes A L off => checkConsumesReduction registry ctx A L off
  | .freshUnique nPat => checkFreshUniqueReduction registry ctx nPat
  | .actionOrigin A => checkActionOriginReduction registry ctx A
  | .actionOriginAt A slot => checkActionOriginAtReduction registry ctx A slot
  | .splitEq a b => checkSplitEqReduction ctx a b
  | .consumerCollide nPat chain off => checkConsumerCollideReduction registry ctx nPat chain off
  | .splitAtoms l r => checkSplitAtomsReduction registry ctx l r
  | .conclusionEq F G s t => checkConclusionEqReduction ctx F G s t
  | .instantiate φ σ ρ => checkInstantiateReduction registry ctx φ σ ρ
  | .openExistsMsg φ => checkOpenExistsMsg ctx φ
  | .kuLog t s => checkKuLogReduction registry ctx t s
  | .kuFact t j => checkKuFactReduction registry ctx t j
  | .inLog t s => checkInLogReduction registry ctx t s
  | .producer F => checkProducerReduction registry refs ctx F
  | .openExistsAction phi => checkOpenExistsAction ctx phi
  | .decomposeFormula phi => checkDecomposeFormula ctx phi
  | .stepActionEq A₁ A₂ => checkStepActionEqReduction registry ctx A₁ A₂
  | .rewriteObserved A src dst => checkRewriteObservedReduction ctx A src dst
  | .rewriteFact F src dst => checkRewriteFactReduction ctx F src dst
  | .decomposeTermEq lhs rhs => checkDecomposeTermEqReduction registry ctx lhs rhs
  | .openExistsFormula phi => checkOpenExistsFormula ctx phi
  | .chainUnique A nPat chain off =>
      checkChainUniqueReduction registry ctx A nPat chain off
  | .producerAt F slot => checkProducerAtReduction registry refs ctx F slot
  | .instanceEq s t => checkInstanceEqReduction registry ctx s t
  | .nodeEq s t => checkNodeEqReduction ctx s t
  | .solvePremise t l => checkSolvePremiseReduction registry ctx t l
  | .edgeUnique e₁ e₂ => checkEdgeUniqueReduction ctx e₁ e₂
  | .solveAction s A => checkSolveActionReduction registry ctx s A
  | .splitNotBefore i j => checkSplitNotBeforeReduction ctx i j
  -- sound only on non-redundant traces (`checkReductionR`)
  | .kuImplicit _ _ => none
  | .kuUnique _ _ _ => none
  | .kdUnique _ _ _ => none
  | .kdBeforeKu _ _ _ => none
  -- where a `KD` comes from, and one step of a chain (`KdChains.lean`)
  | .kdSource u s => checkKdSourceReduction registry ctx u s
  | .chainStep t c u s => checkChainStepReduction registry ctx t c u s
  -- the variants of an application, and decomposition under irreducibility (`Irreducible.lean`)
  | .variants l r => checkVariantsReduction registry ctx l r
  | .irreducibleEq l r p q => checkIrreducibleEqReduction registry ctx l r p q

/-- A message-universal negative action can refute an observed action when the
negative pattern uses no term meta other than its bound message variable and
matching that variable against the observed pattern succeeds. -/
def allMActionMatches (x : TermMetaId)
    (Aneg A : GActionPattern Sig) : Bool :=
  Aneg.metas.all (fun id => decide (id = x)) &&
    (matchActionPat Aneg A []).isSome

/-- Check whether one constraint universally forbids the observed action `A`.
Besides the existing time-universal form, this recognizes the message/time
universal form generated by negating `∃ X #i. A(X) @ #i`. -/
def checkUniversalNegativeAction (A : GActionPattern Sig) :
    Constraint Sig → Bool
  | .formula (.allT bound (.atom false (.action Aneg bodySlot))) =>
      decide (Aneg = A ∧ bodySlot = bound)
  | .formula (.allM .msg x
      (.allT bound (.atom false (.action Aneg bodySlot)))) =>
      decide (bodySlot = bound) && allMActionMatches x Aneg A
  | _ => false

/-- Whether a term pattern is visibly a function application. -/
def isFunctionPattern : Sig.GTermPattern → Bool
  | .func _ _ => true
  | .metaVar _ | .concrete _ => false

/-- Whether a term pattern is visibly an application of a **declared non-destructor**.

Strictly stronger than `isFunctionPattern`, and exactly the head condition under which a
`ConstructorStructural` carrier still validates the freshness law "a function application
never normalizes to a fresh atom": at a non-destructor head the normal form is *that same
head* applied to the normalized arguments, which is not an atom.  Only the **head**
matters — the arguments may well contain destructors — so there is no side condition to
discharge about them.  (This is `GTheory.ConstructorStructural.freshSafeOnConstructors`
of `FreshSafeOnConstructors.lean`, reproved here from `argwise` so that the checker keeps its
current import set.) -/
def isConstructorFunctionPattern : Sig.GTermPattern → Bool
  | .func f _ => !Sig.isDestructor f
  | .metaVar _ | .concrete _ => false

/-- **The gated "this side is a function application" test.**  It fires when the pattern
is a function application *and* one of the two flags supplies the freshness law for it:

* `fs` — the unconditional law `GTheory.FreshSafe`, at every head; or
* `cs` — a `ConstructorStructural` carrier, which supplies the law at a **declared
  non-destructor head only** (`isConstructorFunctionPattern_norm_not_fresh`).

Written as `(fs || _) && isFunctionPattern t`, never as a separate top-level disjunct:
at `fs = true` the `||` iota-reduces and the test collapses *definitionally* to
`isFunctionPattern t`, which is what keeps `checkCloserF_true` and the D3 tripwires
`rfl`.  The `cs` half is conjoined with the head test precisely because it must not
widen the disjunct at a destructor head — `extract(sign(~n, k))` really does normalize
to a fresh atom, and `ClosureRegression.old_closer_unsound` is the standing witness. -/
def freshClashPattern (fs cs : Bool) (t : Sig.GTermPattern) : Bool :=
  (fs || (cs && isConstructorFunctionPattern t)) && isFunctionPattern t

/-- A positive message equation contradicts `isFresh fresh` when its other side
is visibly a function application.  Both equality orientations are accepted. -/
def checkFreshFunctionEquality (fresh : Sig.GTermPattern) :
    Constraint Sig → Bool
  | .formula (.atom true (.mEq lhs rhs)) =>
      (decide (lhs = fresh) && isFunctionPattern rhs) ||
        (decide (rhs = fresh) && isFunctionPattern lhs)
  | _ => false

/-- `checkFreshFunctionEquality` with the freshness law's two providers as flags: each
side of the equation is tested by `freshClashPattern` instead of by `isFunctionPattern`.
At `fs = true` it is definitionally `checkFreshFunctionEquality`, for every `cs`. -/
def checkFreshFunctionEqualityF (fs cs : Bool) (fresh : Sig.GTermPattern) :
    Constraint Sig → Bool
  | .formula (.atom true (.mEq lhs rhs)) =>
      (decide (lhs = fresh) && freshClashPattern fs cs rhs) ||
        (decide (rhs = fresh) && freshClashPattern fs cs lhs)
  | _ => false

/-- The ground-witness pattern with which a message-universal negative action is
instantiated to meet an observed action: every meta of `Aneg` must be its bound
variable, and matching against the observed pattern must succeed.  Used by the
or-shaped universal-negative closer, where BOTH disjuncts must be met by the
same witness. -/
def witnessOf (x : TermMetaId) (Aneg A : GActionPattern Sig) :
    Option Sig.GTermPattern :=
  if Aneg.metas.all (fun id => decide (id = x)) then
    (matchActionPat Aneg A []).map (fun σ => σ.toSubst x)
  else none

/-- One constraint closes an or-shaped message/time-universal negative escape
`∀X ∀#r. ¬P(X)@#r ∨ ¬Q(X)@slot₂` — the NNF of a conjunctive escape
`∃X #r. P(X)@#r ∧ Q(X)@slot₂` whose second conjunct sits at the free slot
`slot₂` — when the context observes `P` at any slot and `Q` at `slot₂`, both
with the same syntactic witness for `X`. -/
def checkUniversalNegativeOrEscape (ctx : Ctx Sig) :
    Constraint Sig → Bool
  | .formula (.allM .msg x (.allT bound (.or
      (.atom false (.action Aneg₁ slot₁))
      (.atom false (.action Aneg₂ slot₂))))) =>
      decide (slot₁ = bound) && decide (slot₂ ≠ bound) &&
        ctx.any fun c => match c with
          | .formula (.atom true (.action A₁ _)) =>
              match witnessOf x Aneg₁ A₁ with
              | none => false
              | some w =>
                  ctx.any fun d => match d with
                    | .formula (.atom true (.action A₂ s₂)) =>
                        decide (s₂ = slot₂) && decide (witnessOf x Aneg₂ A₂ = some w)
                    | _ => false
          | _ => false
  | _ => false

/-- Two different rule identities assigned to time slots known equal are
inconsistent.  Both orientations of the equality endpoints are accepted. -/
def checkRuleMismatchAtEqualSlots (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.tEq left right)) =>
        ctx.any fun d => match d with
          | .ruleAt rule ruleSlot =>
              ctx.any fun e => match e with
                | .ruleAt other otherSlot =>
                    decide
                      (((ruleSlot = left ∧ otherSlot = right) ∨
                        (ruleSlot = right ∧ otherSlot = left)) ∧
                        other ≠ rule)
                | _ => false
          | _ => false
    | _ => false

/-- The two universal-negative action shapes `checkUniversalNegativeAction` recognizes: a cheap
shape test, so the closer pairs only these constraints with the observed actions. -/
def isUnivNegShape : Constraint Sig → Bool
  | .formula (.allT _ (.atom false (.action _ _))) => true
  | .formula (.allM .msg _ (.allT _ (.atom false (.action _ _)))) => true
  | _ => false

/-- Reify the sole closer over the single NNF representation: complementary
signed atoms close directly; a positive action atom also closes against a
universally quantified negative action, optionally underneath one message
universal whose bound variable accounts for every meta in the negative action;
two distinct rules cannot both have fired at the same trace slot; and a fresh
term cannot equal a function application.  Rule mismatch also closes when the
two symbolic slots are related by a positive time equality. -/
def checkCloser (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      (ctx.any fun c => match c with
        | .formula (.atom false atom) => ctx.contains (.formula (.atom true atom))
        | _ => false)
      || (ctx.any fun d => isUnivNegShape d && ctx.any fun c => match c with
        | .formula (.atom true (.action A _)) => checkUniversalNegativeAction A d
        | _ => false)
      || (ctx.any fun c => match c with
        | .ruleAt rule slot =>
            ctx.any fun d => match d with
              | .ruleAt other otherSlot =>
                  decide (otherSlot = slot ∧ other ≠ rule)
              | _ => false
        | _ => false)
      || (ctx.any fun c => match c with
        | .termCondition (.isFresh fresh) =>
            ctx.any (checkFreshFunctionEquality fresh)
        | _ => false)
      || checkRuleMismatchAtEqualSlots ctx
      || ctx.any (checkUniversalNegativeOrEscape ctx)
      || (ctx.any fun c => match c with
        | .termCondition (.isFresh fresh) => isFunctionPattern fresh
        | _ => false)

/-- `checkCloser` with disjuncts 4 and 7 — the two that rest on the freshness law "a
function application never normalizes to a fresh atom" — gated by the **two** flags that
can supply that law:

* `fs` = `GTheory.FreshSafe`, the law at *every* head.  The plan checker runs it at
  `fs := registry.theory.freshSafe`, so under a theory with unit laws or destructor
  equations it switches off.
* `cs` = `GTheory.ConstructorStructural`, which supplies the law at a **declared
  non-destructor head only**: there the normal form is that same head applied to the
  normalized arguments, hence never an atom.  The head alone decides it — nothing is
  assumed about the arguments — so there is no side condition at the call site.  The plan
  checker runs it at `cs := registry.theory.constructorStructural`.

The `cs` half sits *inside* each disjunct (in `freshClashPattern` /
`checkFreshFunctionEqualityF`), conjoined with the head test, and never as an eighth
top-level disjunct: it must not fire at a destructor head, where the law is plainly false
(`extract(sign(~n, k))` normalizes to `~n`; `ClosureRegression.old_closer_unsound` is the
standing witness), and the `(fs || _) && _` shape is what keeps `fs = true` reducing away
by iota.

At `fs = true` it is definitionally `checkCloser`, for every `cs` (`checkCloserF_true`). -/
def checkCloserF (fs : Bool) (ctx : Ctx Sig) (closer : Closer) (cs : Bool := false) : Bool :=
  match closer with
  | .contra =>
      (ctx.any fun c => match c with
        | .formula (.atom false atom) => ctx.contains (.formula (.atom true atom))
        | _ => false)
      || (ctx.any fun d => isUnivNegShape d && ctx.any fun c => match c with
        | .formula (.atom true (.action A _)) => checkUniversalNegativeAction A d
        | _ => false)
      || (ctx.any fun c => match c with
        | .ruleAt rule slot =>
            ctx.any fun d => match d with
              | .ruleAt other otherSlot =>
                  decide (otherSlot = slot ∧ other ≠ rule)
              | _ => false
        | _ => false)
      || (ctx.any fun c => match c with
        | .termCondition (.isFresh fresh) =>
            ctx.any (checkFreshFunctionEqualityF fs cs fresh)
        | _ => false)
      || checkRuleMismatchAtEqualSlots ctx
      || ctx.any (checkUniversalNegativeOrEscape ctx)
      || (ctx.any fun c => match c with
        | .termCondition (.isFresh fresh) => freshClashPattern fs cs fresh
        | _ => false)

/-- The closer **the plan checker actually runs**: `checkCloser`'s theory-blind logical
disjuncts, plus the six disjuncts that need the registry — a retained equation refuted
modulo the registry's equational theory (`clashEquation`), a contradiction that appears
once the branch's equations are substituted and open terms are compared modulo the theory
(`openContra`), a term that cannot have the shape its sort or an equation requires
(`sortedClash`), an equation that pairwise-distinct fresh names cannot satisfy
(`atomDistinctClash`), an action the context orders before a time the property rules it
out (`timeGuardClash`), and an equation of a metavariable with a term that has it strictly
inside (`occursClash`) — and the four on time points: a negated ordering atom the context's
ordering refutes (`orderClash`), a cycle among the context's orderings (`cyclicOrder`), a
negated equality of two slots the context's equalities identify (`slotEqClash`), and a slot
the context orders strictly between two it says no step lies between (`adjacentClash`); and,
last, the one on the normal-form condition: an irreducible application that the context equates
with a term of another head or says is a name, or an irreducible application whose arguments
are those of a variant that rewrites it (`irreducibleClash`).

It is a separate definition rather than an eighth disjunct of `checkCloser` because
`checkCloser` is registry-free by type, and that type is depended on by the untrusted
search and by the interactive tactics' `mkAppM`.  Keeping `checkCloser` fixed also keeps
the change *additive*: branch pruning (`checkReductionPruned`) stays syntactic, so no
stored plan changes shape, while `checkPlan` accepts strictly more leaves.  Under the free
theory `clashEquation` is `GTermPattern.clash` on
equations that projection matching has already consumed, so nothing is paid there;
`openContra` first checks for a same-headed action pair or a negated equation, and on the
free theory's search contexts that check almost always fails after four linear scans.

The disjuncts after `orderClash` come last, and none of them is part of branch pruning.  A
disjunct is evaluated only when every one before it is false, so a leaf that an older closer
closes pays nothing for them: the certified proofs of MinimalPSK and of Diffie–Hellman take
the same number of instructions with them as without, to within half a percent (counted for
the whole check of the file, the search included, which runs them at every node).  In the
pruning filter each would run on every branch of every reduction, in the kernel.  Measured
there on the same proofs, in the same count: the slot-equality test alone, one scan of the
context, 4% and 15% more; the cycle test 16% and 19%; the occurs check 1% and 13%; the three
together 20% and 31%. -/
def checkCloserT (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      checkCloserF registry.theory.freshSafe ctx .contra registry.theory.constructorStructural
        || clashEquation registry ctx
        || openContra registry ctx
        || sortedClash registry ctx
        || atomDistinctClash registry ctx
        || timeGuardClash registry ctx
        || orderClash ctx
        || cyclicOrder ctx
        || slotEqClash ctx
        || adjacentClash ctx
        || occursClash registry ctx
        || irreducibleClash registry ctx

/-! Focused computation checks for the two logical forms above. -/

/-- `checkReduction` with the trivially-contradictory branches removed: a branch the
syntactic contra closer already discharges, on its expansion (`Ctx.expand`), needs no sub-plan —
the checker infers it.  This is the branch list `checkPlan` pairs sub-plans against. -/
def checkReductionPruned (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (List (Ctx Sig)) :=
  (checkReduction registry refs ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.expand .contra
        registry.theory.constructorStructural))

/-!
The **structural** plan checker recurses on the `Plan` tree, dispatching per
constructor.  At a `reduce` node it runs `checkReduction` then recurses on the
sub-plans against the produced contexts (one per case, via the mutually-recursive
`checkPlanList`); at a `close` leaf it runs `checkCloser`.  The nested recursion
through `cases : List (Plan Sig)` is made structural by the companion list
function, which recurses on `cases` directly (so each sub-`plan` is a subterm).
-/

mutual
/-- The structural plan checker (see the note above). `refs` supplies optional
source-refinement schemas; an empty list uses conservative raw sources. -/
def checkPlan (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close c => checkCloserT registry ctx.expand c
  | .reduce r cases =>
      match checkReductionPruned registry refs ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanList registry refs ctxs cases
/-- Companion of `checkPlan`: zip the per-case contexts `ctxs` against the
sub-plans `cases` (recursing structurally on `cases`) and check each pair. -/
def checkPlanList (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) :
    List (Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ctx :: ctxs, plan :: plans =>
      checkPlan registry refs ctx plan && checkPlanList registry refs ctxs plans
end

/-- Decode the slot chosen by the `observed A ·` scan: it comes from an
`observed A slot ∈ ctx`. -/
theorem observed_slot_mem {ctx : Ctx Sig} {A : GActionPattern Sig}
    {slot : TimeMetaId}
    (hhd : (ctx.filterMap fun c => match c with
        | .formula (.atom true (.action A' s)) => if A' = A then some s else none
        | _ => none).head? = some slot) :
    Constraint.observed A slot ∈ ctx := by
  have hmem := List.mem_of_mem_head? hhd
  rw [List.mem_filterMap] at hmem
  obtain ⟨c0, hc0mem, hc0eq⟩ := hmem
  cases c0 with
  | formula phi =>
    cases phi with
    | atom polarity atom =>
      cases polarity with
      | false => simp at hc0eq
      | true =>
        cases atom with
        | action A' s' =>
          by_cases hA : A' = A
          · subst hA; simp only [ite_true, Option.some.injEq] at hc0eq
            subst hc0eq; exact hc0mem
          · simp only [ite_eq_right hA] at hc0eq; exact absurd hc0eq (by simp)
        | tLt _ _ | tEq _ _ | mEq _ _ => simp at hc0eq
    | tt | ff | and _ _ | or _ _ | allM _ _ _ | exM _ _ _ | allT _ _ | exT _ _ =>
        simp at hc0eq
  | frPremise _ _ => simp at hc0eq
  | factInState _ _ => simp at hc0eq
  | premiseAt _ _ => simp at hc0eq
  | termCondition _ => simp at hc0eq
  | ruleAt _ _ | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | irreducible _ => simp at hc0eq

/-- Decode the rule/slot pair chosen by the `ruleAt` scan of `stepActionEq`. -/
theorem ruleAt_pair_mem {ctx : Ctx Sig} {s t : TimeMetaId}
    {r : GLawfulProtocolRule Sig} {u : TimeMetaId}
    (hhd : (ctx.filterMap fun c => match c with
        | .ruleAt r' u' => if u' = s ∨ u' = t then some (r', u') else none
        | _ => none).head? = some (r, u)) :
    Constraint.ruleAt r u ∈ ctx ∧ (u = s ∨ u = t) := by
  have hmem := List.mem_of_mem_head? hhd
  rw [List.mem_filterMap] at hmem
  obtain ⟨c0, hc0mem, hc0eq⟩ := hmem
  cases c0 with
  | formula _ => simp at hc0eq
  | frPremise _ _ => simp at hc0eq
  | factInState _ _ => simp at hc0eq
  | premiseAt _ _ => simp at hc0eq
  | termCondition _ => simp at hc0eq
  | conclusionAt _ _ | kdChain _ _ _ _ | node _ _ | edge _ _ _ _ | irreducible _ => simp at hc0eq
  | ruleAt r' u' =>
    have hc0eq' : (if u' = s ∨ u' = t then
        some ((r', u') : GLawfulProtocolRule Sig × TimeMetaId) else none) = some (r, u) :=
      hc0eq
    by_cases hu : u' = s ∨ u' = t
    · rw [ite_eq_left hu] at hc0eq'
      simp only [Option.some.injEq, Prod.mk.injEq] at hc0eq'
      obtain ⟨rfl, rfl⟩ := hc0eq'
      exact ⟨hc0mem, hu⟩
    · rw [ite_eq_right hu] at hc0eq'
      exact absurd hc0eq' (by simp)

end Tamalean.Core.Refutation.Checker
