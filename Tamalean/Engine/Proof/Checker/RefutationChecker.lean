module

public import Tamalean.Engine.Proof.Constraints.ClashCloser
public import Tamalean.Engine.Proof.Constraints.TimeGuard
public import Tamalean.Engine.Proof.Constraints.SlotClasses
public import Tamalean.Engine.Proof.Constraints.OccursCheck
public import Tamalean.Engine.Proof.Constraints.AtomPartition
public import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Engine.Proof.Constraints.FreshTwice
public import Tamalean.Engine.Normalized.FormulaInst
public import Tamalean.Engine.Proof.Checker.Instantiate
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
public import Tamalean.Engine.Proof.Sources.ConsumeBridge
public import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Normalized.Freshness
public import Tamalean.Engine.Proof.Uniqueness.LinearCollision
public import Tamalean.Engine.Proof.Uniqueness.Injective
public import Tamalean.Engine.Proof.Uniqueness.InjectiveMono
public import Tamalean.Engine.Proof.Checker.Refutation
public import Tamalean.Engine.Proof.Checker.NodeEq
public import Tamalean.Engine.Proof.Checker.Edges
public import Tamalean.Engine.Proof.Checker.Exploit
public import Tamalean.Engine.Proof.Checker.KdChains
public import Tamalean.Engine.Proof.Checker.NodeBinding
public import Tamalean.Engine.Proof.Checker.Substitute
public import Tamalean.Engine.Proof.Checker.SubstituteSlot
public import Tamalean.Engine.Proof.Checker.SolveFor
public import Tamalean.Engine.Proof.Checker.GroupAtoms
public import Tamalean.Engine.Proof.Checker.GroupMoves
public import Tamalean.Engine.Proof.Checker.DefVariants
public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Normalized.RegistryEvidence
public import Tamalean.Engine.Syntax.Formula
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
depth-0 **collision** shape (`solveAction` + `solveAction` + `freshUnique` + `contra`),
which the recursive `checkPlan` will dispatch to and the tactic can call directly.

**Nodes.**  A reduction that adds a step adds it as a node (`Constraint.node`): its rule and the
instance the reduction found (`matchedRuleBody` here; `stepRecord` for the steps of a chain,
`coerceAtSlot` for a `coerce` the criteria order).  Its side conditions and its
actions stand next to it, as the reductions read them most.  No reduction but `nodeEq` reads a
node as such.  A step's rule, premises and conclusions are its node's, whatever its rule, which
the reductions read off the context's nodes (`Node.freshTaken`, `Node.consumed`,
`Ctx.hasPremise`, `Ctx.hasConclusion`), as Tamarin reads them off a node's rule instance.  Each
reads the context through its expansion (`Ctx.expand`, every node dropped) wherever it reads what
a node records next to it: its actions (observations) and its side conditions (sort
conditions).  What a node never records (equations,
orderings, the formulas the reductions open or instantiate, chains) it reads off the context
itself, which the expansion leaves as it is.  Every case extends the context itself, with fresh
slots and metavariables from its supply, so a node stays a node; the case of `substitute` is
the context itself with a metavariable replaced, a node's instance included
(`Substitute.lean`).  The soundness of reading
through the expansion is the expansion's (`Ctx.expand_holds`).  `nodeEq` reads nodes, and reads
the context.

**New names.**  A reduction is given the supply of its context (`Supply`, `Constraint.lean`), and
no reduction scans the context for the next free name: one that needs a new slot or metavariable
takes it from the supply (`next.slot`, `next.term`).  Each of its cases is a context with its
supply.  A case that adds constraints (`Supply.case`) has the supply raised above the names of
what it adds, whether the reduction took them from the supply or its plan named them
(`instantiate`'s bindings, a source's cases).  So the supply only grows down a plan,
and a name that leaves the context (`solveFor` drops the equation it solves) is not taken again.
`checkReductionFrom` is the dispatch with a supply, which a plan threads from its root
(`checkLeafPlanFrom`); `checkReduction` is one reduction on a context by itself, from its
ceilings.

The proofs about these definitions are in `RefutationCheckerSound.lean`, those about the
syntactic closer (`checkCloserF`) in `SyntacticCloserSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Decomposing an equation

The equation of two applications of one symbol is the equations of their arguments where the
carrier normalizes argument-wise at that symbol.  `decomposeTermEq` asks it of the equation it
decomposes (`sharpTermGate`); the reductions that add a node ask it of every symbol at which they
decompose the equation of the node's pattern with its goal (`GTheory.splitsPair`, in `unifyTerm`,
`NodeBinding.lean`).  Neither asks anything of the patterns as wholes, nor of the registry. -/

/-- The head symbol of a pattern is one `argwise` admits.  A metavariable or a name has no
head to decompose an equation at. -/
def headArgwise (argwise : Sig.FunSym → Bool) : Sig.GTermPattern → Bool
  | .func f _ => argwise f
  | _ => false

/-- The head symbol of a pattern keeps its arguments at the pattern's arity
(`GTheory.keepsArgs`, at the declared arity). -/
def headKeepsArgs (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .func f as => T.keepsArgs f && as.length == Sig.funArity f
  | _ => false

/-- The sharp-branch gate for decomposing a term equation: normalization must be
argument-wise at the common head symbol.  The pattern-local disjuncts ask exactly that —
`argwise` at the head, or `keepsArgs` at the declared arity — since the decomposition
(`sharpTermGate_decompose`) reads nothing else; the two sides share the head and the arity by the
reduction's own check. -/
def sharpTermGate (registry : GRuleRegistry Sig) [RegistryCarrier registry] (lhs : Sig.GTermPattern)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && lhs.constructorOnly)
    || headArgwise argwise lhs || headKeepsArgs registry.theory lhs

/-!
## The **structural** checker: recursion on the `Plan` tree

The functions below
**recurse on the `Plan` datatype**, dispatching per node/constructor.  Validity is
tracked by a reified **constraint context** (`Ctx`): each `Reduction` consumes a
context and yields one refined context per case (the `solveAction`/`freshUnique`
primitives, reified); each `Closer` decides inconsistency of a context.

A `Constraint` is a *syntactic* token whose meaning (`Constraint.holds`) is the
corresponding `Prop` about the trace, under the framework's two valuations: a
`TermValuation` (`tv`, resolving term metas) and a `TimeValuation` (`iv`, mapping
the plan's abstract step *slots* — `TimeMetaId`s — to concrete trace indices), and the
trace's provider assignment `π` (which earlier conclusion supplies each premise).  A
context is *realised* (`CtxRealized`) when some single pair `(tv, iv)`, with a provider
assignment of the trace, makes every constraint hold; the soundness lemma threads that one
pair through the reductions, exactly mirroring how the hand proof reuses `i`/`j` (and the
terms) across `solveAction`/`freshUnique`/`contra`, and passes `π` on unchanged.
-/

/-- All unordered pairs of a slot list. -/
def slotPairs : List TimeMetaId → List (TimeMetaId × TimeMetaId)
  | [] => []
  | s :: rest => rest.map (fun t => (s, t)) ++ slotPairs rest

/-- `n'` names the same nonce as `nPat`: syntactically, or — under a carrier whose
constructors are not structural, where equations are kept rather than substituted — after
substituting the context's definitions into both. -/
def sameNonce (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (nPat n' : Sig.GTermPattern) :
    Bool :=
  decide (n' = nPat) || (!registry.theory.constructorStructural &&
    let defs := ctxDefs registry.theory ctx
    decide (resolveN defs (defs.length + 1) n' = resolveN defs (defs.length + 1) nPat))

/-- **The slots of the steps that take the fresh name `nPat`**: those of the context's nodes with
an `Fr` premise (`Node.freshTaken`) whose pattern names the same nonce (`sameNonce`,
`takingSlots_eq`).  The definitions, and `nPat` after them, are computed once, not for each
premise: the test of a premise reads them as values. -/
def takingSlots (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) :
    List TimeMetaId :=
  let structural := registry.theory.constructorStructural
  let defs := if structural then [] else ctxDefs registry.theory ctx
  let n := defs.length + 1
  let r := resolveN defs n nPat
  ctx.flatMap fun c => match c with
    | .node slot nd => nd.freshTaken.filterMap fun n' =>
        if decide (n' = nPat) || (!structural && decide (resolveN defs n n' = r)) then some slot
        else none
    | _ => []

/-- `takingSlots`, with each premise compared by `sameNonce`. -/
theorem takingSlots_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) :
    takingSlots registry ctx nPat = ctx.flatMap fun c => match c with
      | .node slot n =>
          n.freshTaken.filterMap fun n' =>
            if sameNonce registry ctx nPat n' then some slot else none
      | _ => [] := by
  unfold takingSlots sameNonce
  cases registry.theory.constructorStructural <;> simp

/-- **The fresh names a node generates**: the term of each built-in `Fresh` action of its rule,
under the node's instance.  A step of `fr`, `[] --[Fresh(~x)]-> [Fr(~x)]`, generates its
parameter; no protocol rule logs the built-in action (`GProtocolRule.actionsProtocolOnly`). -/
def Node.freshGenerated (n : Node Sig) : List Sig.GTermPattern :=
  n.rule.rule.actions.filterMap fun A => match A with
    | .Fresh t => some (t.subst n.σ)
    | _ => none

/-- The fresh names the context's nodes generate (`Node.freshGenerated`), each with the slot of
its node.  Read off the context itself: its expansion records a node without its instance. -/
def freshGenerations (ctx : Ctx Sig) : List (Sig.GTermPattern × TimeMetaId) :=
  ctx.flatMap fun c => match c with
    | .node s n => n.freshGenerated.map fun t => (t, s)
    | _ => []

/-- **The slots of the steps that generate the fresh name `nPat`**: those of the context's nodes
that log the built-in `Fresh(n')` (`freshGenerations`), for an `n'` that is `nPat` after the
context's definitions (`ctxDefs`), as the solved check compares the names its steps generate.
The definitions are computed only where two nodes generate a name. -/
def generatingSlots (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (nPat : Sig.GTermPattern) :
    List TimeMetaId :=
  let gens := freshGenerations ctx
  if gens.length < 2 then [] else
  let defs := ctxDefs registry.theory ctx
  let r := resolveN defs (defs.length + 1) nPat
  gens.filterMap fun (t, s) => if resolveN defs (defs.length + 1) t = r then some s else none

/-- **The pairs of slots `freshUnique nPat` equates**: every two distinct slots of steps that
take the name (`takingSlots`), on a registry whose evidence records that only `fr` concludes
`Fr`; and every two distinct slots of steps that generate it (`generatingSlots`). -/
def freshPairs (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (ctx : Ctx Sig)
    (nPat : Sig.GTermPattern) : List (TimeMetaId × TimeMetaId) :=
  ((if E.frFromFresh then slotPairs (takingSlots registry ctx nPat) else []) ++
    slotPairs (generatingSlots registry ctx nPat)).filter fun p => p.1 != p.2

/-- **The `freshUnique nPat` reduction**: one case, which adds the `eqIdx` of **every pair**
`freshPairs` gives — the whole class of the steps that take the name, and that of the steps that
generate it, in one application, so no pair-selection policy exists to miss the link a later
reduction or closer needs.  Two steps that take `Fr nPat` are one (`fresh_consumed_unique`), and
two steps that log the built-in `Fresh(nPat)` are one (trace validity,
`GDetailedTrace.FreshUnique`): a name is generated once, by one step of `fr`, as Tamarin's
constraint rule DG4 says of the instances of its Fresh rule (`enforceNodeUniqueness`). -/
def checkFreshUniqueReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (nPat : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  match freshPairs registry ctx nPat with
  | [] => none
  | ps => some [next.case registry.theory (ps.map fun p => Constraint.eqIdx p.1 p.2) ctx]

/-- **The record of one rule firing at `p`**: the step as a node, the instance of `lr` the
bindings `σ` give, with the parameters they leave unbound renamed above `off`
(`Node.ofSubst`), followed by its side conditions and its actions, in the rule's order.  Its
rule, premises and conclusions are the node's: a reader reads the rule and the premises off the
node, and a protocol rule's conclusions through the context's expansion (`Ctx.expand`), where
they stand as the reductions recorded them before nodes.  Shared between the reductions that add
a step for a fact or an action. -/
def matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  .node p (Node.ofSubst lr (σ.toSubstOffset off)) ::
    (lr.rule.sideConditions.map (fun c => .termCondition (c.subst (σ.toSubstOffset off))) ++
      lr.rule.actions.map (fun ap => Constraint.observed (ap.subst (σ.toSubstOffset off)) p))

/-- **The record of the node a reduction adds for a goal**, from the unification `u` of the
rule's pattern with the goal (`unifyFact`, `unifyAction`): the node of the instance the
unification found, with its side conditions and actions (`matchedRuleBody`), and the equations
the unification kept (`Unified.equations`).  A parameter the unification bound stands in the
instance as the goal's pattern; only an equation it could not turn into a binding is recorded:
one that defines a metavariable of the context, or one below a symbol the carrier does not
normalize argument-wise at. -/
def unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig)
    (off : Nat) (p : TimeMetaId) : Ctx Sig :=
  matchedRuleBody lr u.1 off p ++ u.equations off

/-- The argument equalities imposed when two fact patterns denote the same ground fact.
Callers keep source and query metavariables in disjoint namespaces before invoking this function.

Two fact patterns that denote one ground fact have equal arguments, position by position.
The reduction that identifies two nodes of one step adds these equations, parameter by parameter
(`nodeEq`).  A producer's conclusion against the fact it produces is another matter: there
the rule's pattern is unified with the fact (`unifyFact`, `NodeBinding.lean`), which binds the
rule's parameters where it can and keeps an equation only where it cannot, as for an open
query `Out ?m` facing a structured conclusion `Out (senc psk body)`. -/
def sourceFactEquations : GFactPattern Sig → GFactPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b | .K a, .K b => some [(a, b)]
  | .ProtoFact s as, .ProtoFact t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

/-- The per-argument equations imposed when two action patterns denote the same
ground action.  The action analogue of `sourceFactEquations`. -/
def actionArgEquations : GActionPattern Sig → GActionPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => some [(a, b)]
  | .ProtoAction s as, .ProtoAction t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

/-- The candidate **emitter** branches for the observation of `A` at `slot`, a slot without a
node (`solveAction`).  Each action `ap` of a rule that does not clash with `A` contributes a
branch: the rule's node at `slot`, from the unification of `ap` with `A` (`unifiedRuleBody`).
The actual emitter's action is `A`, so it does not clash with `A` and unifies with it: it is
among these candidates. -/
def actionOriginBranches (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (A : GActionPattern Sig) (slot : TimeMetaId) :
    List (Supply × Ctx Sig) :=
  let off := max (metaCeil A.metas) next.term
  registry.rules.flatMap fun lr =>
    lr.rule.actions.filterMap fun ap =>
      if registry.theory.clashAction ap A then none
      else (unifyAction registry.theory (sortedParams lr) ap A).map fun u =>
        next.case registry.theory
          (withExploit registry (unifiedRuleBody lr u off slot) next.slot) ctx

/-- **The cases of `solveAction s A` at a slot with the node `n`**: one per action of the node
that does not clash with `A`, with the equations of the two's arguments that are not trivial.
Tamarin unifies an action goal at a node with a rule with one of the node's actions
(`solveAction`, `Theory/Constraint/Solver/Goals.hs`). -/
def nodeActionBranches (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (n : Node Sig) (A : GActionPattern Sig) : List (Supply × Ctx Sig) :=
  (n.actionsN registry.theory).filterMap fun a =>
    if registry.theory.clashAction a A then none
    else (actionArgEquations a A).map fun eqs =>
      next.case registry.theory
        ((eqs.filter fun e => e.1 != e.2).map (fun e => Constraint.eqTerm e.1 e.2)) ctx

/-- **The `solveAction s A` reduction**: needs `observed A s` in the context's expansion.  At a
slot where the context records a node, the cases are the node's actions that can be `A`
(`nodeActionBranches`); at a slot without one, the rules' (`actionOriginBranches`). -/
def checkSolveActionReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (A : GActionPattern Sig) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.expand.contains (Constraint.observed A s) then
    match (nodesAt ctx s).head? with
    | some n => some (nodeActionBranches registry next ctx n A)
    | none => some (actionOriginBranches registry next ctx A s)
  else none

/-- **The cases of `solvePremise t l`**, for the premise `P` at position `l` of the node at `t`:
one per rule of the registry and conclusion `fp` of it, at position `k`, that does not clash with
`P`.  A fresh slot `p` (the supply's next) names the providing step, which concludes `fp` at
position `k`; the case records its node, its side conditions and actions, and its premises
exploited (`withExploit`), from the unification of `fp` with `P` (`unifiedRuleBody`), and the edge from conclusion `k` of
`#p` to premise `l` of `#t`, which orders `#p` before `#t`. -/
def solvePremiseBranches (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (P : GFactPattern Sig) (t : TimeMetaId) (l : Nat) :
    List (Supply × Ctx Sig) :=
  let off := max (metaCeil P.metas) next.term
  let p : TimeMetaId := ⟨next.slot⟩
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.zipIdx.filterMap fun (fp, k) =>
      if registry.theory.clashFact fp P then none
      else (unifyFact registry.theory (sortedParams lr) fp P).map fun u =>
        next.case registry.theory (Constraint.edge p k t l ::
          withExploit registry (unifiedRuleBody lr u off p) (next.slot + 1)) ctx

/-- **The `solvePremise t l` reduction**: the first node the context records at `t` has a
premise at position `l`; its cases are `solvePremiseBranches`.  A `KD` premise has one case
instead when only `irecv` and deconstruction rules conclude `KD`
(`RegistryEvidence.kdFromOutputs`): the step that received an output, and the chain from its
`KD` conclusion to the premise (`kdPremiseBranch`). -/
def checkSolvePremiseReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    Option (List (Supply × Ctx Sig)) :=
  match (nodesAt ctx t).head? with
  | some n =>
      match n.premiseN? registry.theory l with
      | some P =>
          if E.kdFromOutputs && (DeconstructionFirst.kdArg? P).isSome then
            some [kdPremiseBranch registry.theory next ctx t l]
          else some (solvePremiseBranches registry next ctx P t l)
      | none => none
  | none => none

/-- Open a positive existential action at a fresh time slot, the next of the supply.  Only the
canonical NNF shape `exT bound (atom true (action A bound))` is accepted.  The original
formula remains in the context; the new observation records its witness in the
same single formula representation used by every trace-level constraint. -/
def checkOpenExistsAction (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .exT bound (.atom true (.action A bodySlot)) =>
        if bodySlot = bound then
          let witnessSlot : TimeMetaId := ⟨next.slot⟩
          some [next.case T [Constraint.observed A witnessSlot, .solved phi] ctx]
        else none
    | _ => none
  else none

/-- Decompose one NNF connective.  Conjunction adds both children to one case;
disjunction creates one case per child.  Atoms and quantifiers require different
reductions and are rejected here. -/
def checkDecomposeFormula (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (phi : NNFFormula Sig) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .and left right => some [next.case T [.formula left, .formula right] ctx]
    | .or left right => some [next.case T [.formula left] ctx, next.case T [.formula right] ctx]
    | _ => none
  else none

/-- The `rewriteObserved A src dst` reduction: an observed action plus a context
equation (either orientation) yields the observation with `src` replaced by
`dst` — a pure, evaluation-preserving rewrite. -/
def checkRewriteObservedReduction (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (src dst : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  match (ctx.expand.filterMap fun c => match c with
          | .formula (.atom true (.action A' slot)) =>
              if A' = A then some slot else none
          | _ => none).head? with
  | none => none
  | some slot =>
      if ctx.contains (Constraint.eqTerm src dst)
          || ctx.contains (Constraint.eqTerm dst src) then
        some [next.case T [Constraint.observed (A.replaceP src dst) slot] ctx]
      else none

/-- The equation `lhs = rhs` of the context, read after the context's definitions are
substituted into its sides (`ctxDefs`): two applications of one symbol, at which the gate
allows a decomposition, give the equations of their arguments; and when one of the substituted
sides is a metavariable, the equation of the two is added.  That one needs no gate: it holds
as the context's equation does, and the context's definitions then read it as the definition
of that metavariable, which the equation as recorded could not be, its own metavariable having
a definition already. -/
def decomposeResolved (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (lhs rhs : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (Constraint.eqTerm lhs rhs) || ctx.contains (Constraint.eqTerm rhs lhs) then
    let defs := ctxDefs registry.theory ctx
    match resolveN defs (defs.length + 1) lhs, resolveN defs (defs.length + 1) rhs with
    | .func f as, .func g bs =>
        if sharpTermGate registry (.func f as) && decide (f = g ∧ as.length = bs.length) then
          some [next.case registry.theory
            ((as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
        else none
    | .metaVar a, r => some [next.case registry.theory [Constraint.eqTerm (.metaVar a) r] ctx]
    | l, .metaVar b => some [next.case registry.theory [Constraint.eqTerm l (.metaVar b)] ctx]
    | _, _ => none
  else none

/-- The `decomposeTermEq lhs rhs` reduction: a context equation between two
same-headed function applications yields the per-argument equations.  An equation one side of
which the context records as no application is read after the context's definitions are
substituted (`decomposeResolved`): Tamarin keeps its equations solved, so every equation it
decomposes is one between substituted sides. -/
def checkDecomposeTermEqReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply)
    (ctx : Ctx Sig) (lhs rhs : Sig.GTermPattern) :
    Option (List (Supply × Ctx Sig)) :=
  match lhs, rhs with
  | .func f as, .func g bs =>
      if sharpTermGate registry (.func f as) &&
          (ctx.contains (Constraint.eqTerm (.func f as) (.func g bs))
          || ctx.contains (Constraint.eqTerm (.func g bs) (.func f as))) then
        if f = g ∧ as.length = bs.length then
          some [next.case registry.theory
            ((as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
        else none
      else none
  | _, _ => decomposeResolved registry next ctx lhs rhs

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
def checkOpenExistsFormula (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig)
    (phi : NNFFormula Sig) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula phi) then
    match phi with
    | .exT bound body =>
        match conjSignedAtoms body with
        | some atoms =>
            let p : TimeMetaId := ⟨next.slot⟩
            some [next.case T (atoms.map (fun sa =>
              Constraint.formula (.atom sa.1 (sa.2.renameSlot bound p))) ++ [.solved phi]) ctx]
        | none => openExistsGeneral T next ctx bound body
    | _ => none
  else none

/-- The `chainUnique A nPat chain off` reduction: two observations of `A`
collide through a certified linear lineage bottoming at `Fr nPat`
(`chainCollision_sound`) — adds their `eqIdx`. -/
def checkChainUniqueReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (A : GActionPattern Sig) (nPat : Sig.GTermPattern)
    (chain : List (GFactPattern Sig)) (off : Nat) : Option (List (Supply × Ctx Sig)) :=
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
      | some t => some [next.case registry.theory [Constraint.eqIdx s t] ctx]
    | [] => none
  else none

/-- The `splitEq a b` reduction: `?a = ?b`, or `?a ≠ ?b`. -/
def checkSplitEqReduction (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (a b : TermMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if a = b then none
  else some
    [next.case T [Constraint.eqTerm (.metaVar a) (.metaVar b)] ctx,
     next.case T [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx]

/-- The equation of two atoms of one class of an identification, with the names put back
(`nameOf`), a metavariable first. -/
def atomEq (tbl : List (TermMetaId × Sig.GTermPattern)) (p : TermMetaId × TermMetaId) :
    Sig.GTermPattern × Sig.GTermPattern :=
  if tbl.any (fun e => decide (e.1 = p.1)) then (nameOf tbl p.2, nameOf tbl p.1)
  else (nameOf tbl p.1, nameOf tbl p.2)

/-- The case of `splitAtoms` for one identification: its equations, and the distinctness of its
classes, with the names put back (`nameOf`); two names are distinct already. -/
def assignmentBranch (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig)
    (tbl : List (TermMetaId × Sig.GTermPattern)) (A : List (TermMetaId × TermMetaId)) :
    Supply × Ctx Sig :=
  let reps := repsOf A
  next.case T
    (((A.filter fun p => decide (p.1 ≠ p.2)).map fun p =>
        Constraint.eqTerm (atomEq tbl p).1 (atomEq tbl p).2)
    ++ ((reps.filter fun a => !tbl.any fun e => decide (e.1 = a)).flatMap fun a =>
        (reps.filter fun b => decide (a.val < b.val)).map fun b =>
        Constraint.formula (.atom false (.mEq (.metaVar a) (nameOf tbl b)))))
    ctx

/-- The `splitAtoms l r` reduction on the context's equation `l = r` (after substituting the
definitions): one case per identification of its atoms that fits it, where its metavariables all
denote fresh or public names (`fittingAssignments`); otherwise, at a union, one case per
distribution of the elements of one side over the parts of the other (`unionSplit`), with its
equations. -/
def checkSplitAtomsReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  if (ctxEqPairs registry.theory ctx).any (fun p => decide (p = (l, r))) then
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    let fresh := freshMetasR defs n ctx.expand
    let pub := pubMetasR defs n ctx.expand
    match fittingAssignments registry.theory defs n (negEqs ctx) fresh pub
      (resolveN defs n l) (resolveN defs n r) with
    | some (tbl, As) => some (As.map (assignmentBranch registry.theory next ctx tbl))
    | none => (unionSplit registry.theory fresh pub
        (resolveN defs n l) (resolveN defs n r)).map
        (·.map fun E => next.case registry.theory (E.map fun e => Constraint.eqTerm e.1 e.2) ctx)
  else none

/-- The rule of the first node the context records at `slot`. -/
def ruleAtSlot? (ctx : Ctx Sig) (slot : TimeMetaId) : Option (GLawfulProtocolRule Sig) :=
  (nodesAt ctx slot).head?.map (·.rule)

/-- The `splitNotBefore i j` reduction: the context has `¬(#i < #j)`; then `#i = #j`, or
`#j < #i`.  Where the context records nodes of different rules at the two slots
(`nodesApart`), the two are no one time point, and the first case is dropped.  Where the
ordering with the last position puts `#i` at or before `#j` (`atOrBeforeLast`, on the context
with its nodes, `Ctx.sourceView`), `#j < #i` is false, and the second case is dropped: a slot of
the trace and a last slot `L` give `¬(#i < L)` the one case `#i = L`, as Tamarin's insertion of
`last(#i)` equates `#i` with the last node (`insertLast`,
`Theory/Constraint/Solver/Reduction.hs:406-411`). -/
def checkSplitNotBeforeReduction (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig)
    (i j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula (.atom false (.tLt i j))) then
    if atOrBeforeLast ctx.sourceView i j then
      if nodesApart ctx i j then some [] else some [next.case T [Constraint.eqIdx i j] ctx]
    else if nodesApart ctx i j then some [next.case T [Constraint.ltIdx j i] ctx]
    else some [next.case T [Constraint.eqIdx i j] ctx, next.case T [Constraint.ltIdx j i] ctx]
  else none

/-- The facts an edge carries, as the nodes at its two ends record them: conclusion `k` of a node
at `s`, premise `l` of a node at `t`. -/
def edgeFacts (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    List (GFactPattern Sig) :=
  (nodesAt ctx s).filterMap (·.conclusion? k) ++ (nodesAt ctx t).filterMap (·.premise? l)

/-- The edge `s,k → t,l` carries an instance of an injective fact `f(u, …)` (`injectiveFactB`) of
which a node at `j` has a premise or a conclusion with the same first argument `u`. -/
def injectiveEdgeB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) (j : TimeMetaId) : Bool :=
  (edgeFacts ctx s k t l).any fun P => match P with
    | .ProtoFact f (u :: _) =>
        injectiveFactB registry f && (nodesAt ctx j).any fun n =>
          (n.premises ++ n.conclusions).any (·.firstArgOf f == some u)
    | _ => false

/-- **The node at `j` is not the step at the edge's premise end**: for an edge fact `f(u, …)` of an
injective `f`, a node at `j` has a premise `f(u, …)` at another position than `l`, or the premise
`Fr(u)`.  The step at `#t` takes the edge's instance at `l`, which is in the state until then, so
it takes neither a second instance with the first argument `u` nor the fresh name `u`
(`injective_edge_end`).  A node at `j` whose instances with the first argument `u` are the
premise at `l` and conclusions can be that step: the loop step that takes the edge's instance and
renews it. -/
def injectiveEndApartB (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) (j : TimeMetaId) : Bool :=
  (edgeFacts ctx s k t l).any fun P => match P with
    | .ProtoFact f (u :: _) =>
        injectiveFactB registry f && (nodesAt ctx j).any fun n =>
          n.premises.contains (.Fr u) ||
            (List.range n.premises.length).any fun l' =>
              l' != l && (n.premises[l']?).bind (·.firstArgOf f) == some u
    | _ => false

/-- The `injectiveEdge s k t l j` reduction: the context has the edge `s,k → t,l`, which carries
an injective fact `f(u, …)` of which the node at `j` has an instance with first argument `u`
(`injectiveEdgeB`), and fresh names are consumed once (`RegistryEvidence.frFromFresh`); no step
strictly between `#s` and `#t` has one, so `#j < #s`, `#j = #s`, `#j = #t` or `#t < #j`, without
an equality where the context records nodes of different rules at the two slots (`nodesApart`),
and without `#j = #t` where the node at `j` has a fact the step at `#t` cannot have beside the
edge's premise (`injectiveEndApartB`).  The second drop serves Tamarin's contradiction where
`#t` is the last position (`isLast se k`, `Contradictions.hs:208`): with `#j` after `#s` and `#t`
last, the cases `#j < #s`, `#j = #s` and `#t < #j` close, and `#j = #t` closes where the node at
`#j` cannot be the step at `#t`. -/
def checkInjectiveEdgeReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig)
    (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) (j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if E.frFromFresh && ctx.contains (.edge s k t l) && injectiveEdgeB registry ctx s k t l j then
    let T := registry.theory
    some ((if nodesApart ctx j s then [] else [next.case T [Constraint.eqIdx j s] ctx]) ++
      [next.case T [Constraint.ltIdx j s] ctx] ++
      (if nodesApart ctx j t || injectiveEndApartB registry ctx s k t l j then []
        else [next.case T [Constraint.eqIdx j t] ctx]) ++
      [next.case T [Constraint.ltIdx t j] ctx])
  else none

/-- The premise `l` of a node at `s`, for each node there. -/
def nodePremisesAt (ctx : Ctx Sig) (s : TimeMetaId) (l : Nat) : List (GFactPattern Sig) :=
  (nodesAt ctx s).filterMap (·.premise? l)

/-- **What two premises of an injective fact at a monotonic position give**: the premises `l` of a
node at `i` and `l'` of a node at `j` are `f(u, …)` with one first-argument pattern `u`, with the
arguments `s`, `t` at `p`; then `s = t` where `p` is constant, `#i = #j` where it strictly increases
and `s`, `t` are one pattern, and `#i < #j` where it increases and `s` occurs strictly inside `t`
through argument-wise symbols, the first that applies. -/
def injectiveMonoCase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (i : TimeMetaId) (l : Nat)
    (j : TimeMetaId) (l' : Nat) (p : Nat) : Option (Constraint Sig) :=
  (nodePremisesAt ctx i l).findSome? fun P => (nodePremisesAt ctx j l').findSome? fun Q =>
    match P, Q with
    | .ProtoFact f (u :: as), .ProtoFact g (v :: bs) =>
        if g = f ∧ v = u then
          match (u :: as)[p]?, (v :: bs)[p]? with
          | some s, some t =>
              if injectiveMonotoneB registry f p .constant then some (Constraint.eqTerm s t)
              else if injectiveMonotoneB registry f p .strict && s == t then
                some (Constraint.eqIdx i j)
              else if (injectiveMonotoneB registry f p .increasing ||
                  injectiveMonotoneB registry f p .strict) &&
                  GTermPattern.argwiseSub registry.theory s t then
                some (Constraint.ltIdx i j)
              else none
          | _, _ => none
        else none
    | _, _ => none

/-- The `injectiveMono i l j l' p` reduction: one case, which adds what `injectiveMonoCase` gives,
where fresh names are consumed once (`RegistryEvidence.frFromFresh`). -/
def checkInjectiveMonoReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (i : TimeMetaId) (l : Nat) (j : TimeMetaId) (l' : Nat)
    (p : Nat) : Option (List (Supply × Ctx Sig)) :=
  if E.frFromFresh then
    (injectiveMonoCase registry ctx i l j l' p).map fun c => [next.case registry.theory [c] ctx]
  else none

/-- The `instantiate φ σ ρ` reduction: `φ` is in the context; its leading universals are
instantiated at `σ`/`ρ`, and the disjuncts the context does not refute are added
(`instantiateE`), closing the branch when none remain.  No observation is required: a guard
the context does not refute stays in the residual.  `φ`'s binders were moved above the
context's variables when it was seeded (`ReusableLemma.seed`), so the substitution is
normally capture-free; where it is not, the binders are renamed apart. -/
def checkInstantiateReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (φ : NNFFormula Sig) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula φ) then
    let defs := ctxDefs registry.theory ctx
    match instantiateE registry defs (defs.length + 1) ctx.expand φ σ ρ with
    | some .ff => some []
    | some ψ => some [next.case registry.theory [.formula ψ] ctx]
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

/-- The `openExistsMsg` reduction: open the context's `∃x. ψ` at the fresh `?k`, the next
metavariable of the supply, adding `ψ[x := ?k]` and `?k`'s sort. -/
def checkOpenExistsMsg (T : GTheory Sig) (next : Supply) (ctx : Ctx Sig) (φ : NNFFormula Sig) :
    Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.formula φ) then
    match φ with
    | .exM s x body =>
        let k : TermMetaId := ⟨next.term⟩
        if body.captureFree (openMsgSubst x k) id then
          some [next.case T (.formula (body.subst (openMsgSubst x k) id) :: sortConditions s k ++
            [.solved φ]) ctx]
        else none
    | _ => none
  else none

/-- **The formula `φ` of the context has its parts, or an instance, in the context**: the test the
check read openedness by before an opened existential was recorded (`openedIn`).  A conjunction has
both parts in the context, a
disjunction one, an existential an instance, at a slot or a metavariable of the context (as
`checkDecomposeFormula`, `checkOpenExistsFormula` and `checkOpenExistsMsg` add them).  An
existential counts as opened only at an instance whose substitution is capture-free
(`NNFFormula.captureFree`: the name substituted in is bound nowhere inside the body), as the
checker's openings ask (`checkOpenExistsMsg`, `openExistsGeneral`); an instance at a
conjunction of atoms has no binder to capture it.  An atom and a universal are other
conditions'.

**An instance in normal form.**  The checker writes what an opening adds in normal form under
the carrier `T` (`Supply.case`, `Constraint.toNormal`), while a formula keeps the spelling of a
term that mentions a variable it binds: the instance of `∃x. Got(exp(exp('g', x), one))` at `?1`
is written `Got('g'^?1)`.  So an instance counts as the context has it as given or in normal form
(`Ctx.containsNormal`).  The parts of a conjunction or a disjunction in normal form are in normal
form themselves (`Constraint.toNormal_formula_parts`), and are read as given.

**An existential of a message whose witness the context defines.**  A substitution
(`Reduction.substitute`) replaces the witness `?k` of an instance by the term `t` that the
context's equation `?k = t` defines it as, and leaves that equation as it is.  The instance is
then the body at `t`, which is opened as well: for an existential of the sort `msg`, which puts no
sort condition on its witness, an instance at a side of one of the context's equations counts
too. -/
def openedByInstance (T : GTheory Sig) (ctx : Ctx Sig) (slots : List TimeMetaId) :
    NNFFormula Sig → Bool
  | .ff => false
  | .and a b => ctx.contains (.formula a) && ctx.contains (.formula b)
  | .or a b => ctx.contains (.formula a) || ctx.contains (.formula b)
  | .exT bound body =>
      match conjSignedAtoms body with
      | some atoms => slots.any fun p => atoms.all fun sa =>
          ctx.containsNormal T (.formula (.atom sa.1 (sa.2.renameSlot bound p)))
      | none => slots.any fun p =>
          ctx.containsNormal T (.formula (body.subst (fun y => .metaVar y)
            fun j => if j = bound then p else j)) &&
          body.captureFree (fun y => .metaVar y) (fun j => if j = bound then p else j)
  | .exM s x body =>
      ((List.range (ctxTermCeil ctx)).any fun k =>
        ctx.containsNormal T (.formula (body.subst (openMsgSubst x ⟨k⟩) id)) &&
          (sortConditions s ⟨k⟩).all ctx.contains && body.captureFree (openMsgSubst x ⟨k⟩) id) ||
        match s with
        | .msg => ctx.any fun c => match c with
            | .formula (.atom true (.mEq a b)) => [a, b].any fun t =>
                ctx.containsNormal T (.formula (body.subst (substAt x t) id)) &&
                  body.captureFree (substAt x t) id
            | _ => false
        | _ => false
  | _ => true

/-- **The formula `φ` of the context is opened**: a conjunction has both parts in the context, a
disjunction one, as `checkDecomposeFormula` adds them; an existential is recorded as solved
(`Constraint.solved`), as the context now holds it, as given or in normal form
(`Ctx.containsNormal`).  Every opening records the existential it opens
(`checkOpenExistsMsg`, `checkOpenExistsFormula`, `checkOpenExistsAction`), and a substitution
rewrites the record as it rewrites the existential, so the record goes on naming it.  Tamarin
marks an existential as solved when it opens it and never opens a solved one again
(`insertFormula`, case S_∃, `Theory/Constraint/Solver/Reduction.hs`): opening it again would
introduce a fresh witness each time.  `⊥` is never opened; an atom and a universal are other
conditions'. -/
def openedIn (T : GTheory Sig) (ctx : Ctx Sig) (_slots : List TimeMetaId) :
    NNFFormula Sig → Bool
  | .ff => false
  | .and a b => ctx.contains (.formula a) && ctx.contains (.formula b)
  | .or a b => ctx.contains (.formula a) || ctx.contains (.formula b)
  | .exT bound body => ctx.containsNormal T (.solved (.exT bound body))
  | .exM s x body => ctx.containsNormal T (.solved (.exM s x body))
  | _ => true

/-- The slots of the context's nodes with a premise taken from the state (`Node.consumed`) that is
an instance of `top` that fixes every metavariable of `top` below `off`. -/
def collideSlots (top : GFactPattern Sig) (off : Nat) (ctx : Ctx Sig) : List TimeMetaId :=
  ctx.flatMap fun c => match c with
    | .node s n => n.consumed.filterMap fun F =>
        match matchFactPat top F [] with
        | some σ =>
            if top.metas.all (fun m => decide (off ≤ m.val) || decide (σ.toSubst m = .metaVar m))
            then some s else none
        | none => none
    | _ => []

/-- The `consumerCollide nPat chain off` reduction. -/
def checkConsumerCollideReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (nPat : Sig.GTermPattern) (chain : List (GFactPattern Sig))
    (off : Nat) : Option (List (Supply × Ctx Sig)) :=
  if E.frFromFresh && decide (metaCeil (GFactPattern.Fr nPat).metas ≤ off)
      && chainLinks registry nPat chain then
    match collideSlots (chainTop nPat chain) off ctx with
    | s :: rest =>
        match (rest.filter (· ≠ s)).head? with
        | some t => some [next.case registry.theory [Constraint.eqIdx s t] ctx]
        | none => none
    | [] => none
  else none

/-- Reify one **reduction** step by **dispatching to the per-kind checker**, with the supply
`next` of the context.  Each arm produces one refined context per case, with its supply, or
`none` (rejecting — sound, as rejection carries no obligation).  The per-kind soundness lemmas
(`checkReductionFrom_sound`) mirror this split.

The arms that need a fact about the registry's rules read it from the registry's evidence `E`
(`RegistryEvidence`), which a model decides once: the uniqueness of fresh names (`freshUnique`,
`chainUnique`, `consumerCollide`), where a `KD` premise comes from (`solvePremise`), and the
exploitation of a new node's premises (`withExploit`). -/
def checkReductionFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Supply × Ctx Sig))
  | .freshUnique nPat => checkFreshUniqueReduction registry next ctx nPat
  | .splitEq a b => checkSplitEqReduction registry.theory next ctx a b
  | .consumerCollide nPat chain off =>
      checkConsumerCollideReduction registry next ctx nPat chain off
  | .splitAtoms l r => checkSplitAtomsReduction registry next ctx l r
  | .instantiate φ σ ρ => checkInstantiateReduction registry next ctx φ σ ρ
  | .openExistsMsg φ => checkOpenExistsMsg registry.theory next ctx φ
  | .openExistsAction phi => checkOpenExistsAction registry.theory next ctx phi
  | .decomposeFormula phi => checkDecomposeFormula registry.theory next ctx phi
  | .rewriteObserved A src dst => checkRewriteObservedReduction registry.theory next ctx A src dst
  | .decomposeTermEq lhs rhs => checkDecomposeTermEqReduction registry next ctx lhs rhs
  | .openExistsFormula phi => checkOpenExistsFormula registry.theory next ctx phi
  | .chainUnique A nPat chain off =>
      checkChainUniqueReduction registry next ctx A nPat chain off
  | .nodeEq s t => checkNodeEqReduction registry.theory next ctx s t
  | .solvePremise t l => checkSolvePremiseReduction registry next ctx t l
  | .edgeUnique e₁ e₂ => checkEdgeUniqueReduction registry.theory next ctx e₁ e₂
  | .solveAction s A => checkSolveActionReduction registry next ctx s A
  | .splitNotBefore i j => checkSplitNotBeforeReduction registry.theory next ctx i j
  | .injectiveEdge s k t l j => checkInjectiveEdgeReduction registry next ctx s k t l j
  | .injectiveMono i l j l' p => checkInjectiveMonoReduction registry next ctx i l j l' p
  -- sound only on non-redundant traces (`checkReductionR`)
  | .kuImplicit _ _ => none
  | .kuUnique _ _ _ => none
  | .kdUnique _ _ _ => none
  | .kdBeforeKu _ _ _ => none
  | .constructionNormal _ => none
  -- one link of a chain (`KdChains.lean`)
  | .chainStep s k t l => checkChainStepAtReduction registry next ctx s k t l
  -- the variants of an application, and decomposition under irreducibility (`Irreducible.lean`)
  | .variants l r => checkVariantsReduction registry next ctx l r
  | .irreducibleEq l r p q => checkIrreducibleEqReduction registry next ctx l r p q
  -- a definition of the context, substituted (`Substitute.lean`)
  | .substitute x t pos => checkSubstituteReduction registry next ctx x t pos
  -- a time equation of the context, substituted (`SubstituteSlot.lean`)
  | .substituteSlot s t => checkSubstituteSlotReduction next ctx s t
  -- an equation in a group, solved for a metavariable (`SolveFor.lean`)
  | .solveFor l r x t => checkSolveForReduction registry next ctx l r x t
  -- two atoms of an equation in a group, equal or apart (`GroupAtoms.lean`)
  | .splitGroupAtoms l r u v => checkSplitGroupAtomsReduction registry next ctx l r u v
  -- the naming of a sorted group term, a change of variables and a root in a group
  -- (`GroupMoves.lean`)
  | .nameTerm c => checkNameTermReduction registry next ctx c
  | .changeVar x f s => checkChangeVarReduction registry next ctx x f s
  | .root l r a b g => checkRootReduction registry next ctx l r a b g
  -- the variants of a definition and of a sorted term, which they replace (`DefVariants.lean`)
  | .defVariants x t => checkDefVariantsReduction registry next ctx x t
  | .sortVariants c => checkSortVariantsReduction registry next ctx c

/-- **One reduction on a context by itself**: `checkReductionFrom` from the context's ceilings
(`Supply.ofCtx`), the cases without their supplies.  What a step tactic and a test check; a plan
carries the supply down from its root (`checkLeafPlanFrom`). -/
def checkReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (List (Ctx Sig)) :=
  (checkReductionFrom registry (Supply.ofCtx ctx) ctx r).map caseCtxs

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
  | .metaVar _ | .fresh _ | .const _ => false

/-- Whether a term pattern is visibly an application of a **declared non-destructor**.

Strictly stronger than `isFunctionPattern`, and exactly the head condition under which a
`ConstructorStructural` carrier still validates the freshness law "a function application
never normalizes to a fresh atom": at a non-destructor head the normal form is *that same
head* applied to the normalized arguments, which is not an atom.  Only the **head**
matters — the arguments may well contain destructors — so there is no side condition to
discharge about them.  (This is the freshness law `GTheory.FreshSafeOnConstructors` of a
`ConstructorStructural` carrier, reproved here from `argwise` so that the checker keeps its
current import set.) -/
def isConstructorFunctionPattern : Sig.GTermPattern → Bool
  | .func f _ => !Sig.isDestructor f
  | .metaVar _ | .fresh _ | .const _ => false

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

/-- **Two nodes of different rules at time slots known equal are inconsistent**: a time equality
of the context with a node at its left slot and a node of another rule at its right slot
(`nodesAt`), which covers both orientations of the equality.  The test pairs only the nodes at the
equality's two slots, not every two constraints of the context, in compiled code and in the kernel
alike. -/
def checkRuleMismatchAtEqualSlots (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.tEq left right)) =>
        (nodesAt ctx left).any fun n => (nodesAt ctx right).any fun m => decide (m.rule ≠ n.rule)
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
two nodes of distinct rules cannot both have fired at the same trace slot; and a fresh
term cannot equal a function application.  Rule mismatch also closes when the
two symbolic slots are related by a positive time equality.  It reads the nodes of what it is
given: a caller gives it a context's expansion followed by its nodes (`Ctx.sourceView`). -/
def checkCloser (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      (ctx.any fun c => match c with
        | .formula (.atom false atom) => ctx.contains (.formula (.atom true atom))
        | _ => false)
      || (ctx.any fun d => isUnivNegShape d && ctx.any fun c => match c with
        | .formula (.atom true (.action A _)) => checkUniversalNegativeAction A d
        | _ => false)
      || (ctx.any fun c => match c with
        | .node slot n =>
            ctx.any fun d => match d with
              | .node otherSlot m =>
                  decide (otherSlot = slot ∧ m.rule ≠ n.rule)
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
        | .node slot n =>
            ctx.any fun d => match d with
              | .node otherSlot m =>
                  decide (otherSlot = slot ∧ m.rule ≠ n.rule)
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
about the same number of instructions with them as without (counted for
the whole check of the file, the search included, which runs them at every node).  In the
pruning filter each would run on every branch of every reduction, in the kernel.  Measured
there on the same proofs, in the same count, each costs more: the slot-equality test alone (one
scan of the context), the cycle test and the occurs check.

It is given the context itself: `checkCloser`'s disjuncts read the context's expansion followed by
its nodes (`Ctx.sourceView`), whose rules they compare, and every other one the expansion. -/
def checkCloserT (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Closer → Bool
  | .contra =>
      let ex := ctx.expand
      checkCloserF registry.theory.freshSafe ctx.sourceView .contra
          registry.theory.constructorStructural
        || clashEquation registry ex
        || openContra registry ex
        || sortedClash registry ex
        || atomDistinctClash registry ex
        || timeGuardClash registry ex
        || orderClash ex
        || cyclicOrder ex
        || slotEqClash ex
        || adjacentClash ex
        || occursClash registry ex
        || irreducibleClash registry ex

/-! Focused computation checks for the two logical forms above. -/

/-- `checkReductionFrom` with the trivially-contradictory branches removed: a branch the
syntactic contra closer already discharges, on its expansion and nodes (`Ctx.sourceView`), needs
no sub-plan —
the checker infers it.  This is the branch list `checkPlanFrom` pairs sub-plans against. -/
def checkReductionPrunedFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFrom registry next ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.2.sourceView .contra
        registry.theory.constructorStructural))

/-- `checkReduction` with the trivially-contradictory branches removed, for a context by itself:
the contexts of `checkReductionPrunedFrom`'s cases, from the context's ceilings. -/
def checkReductionPruned (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (List (Ctx Sig)) :=
  (checkReduction registry ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.sourceView .contra
        registry.theory.constructorStructural))

/-!
The **structural** plan checker recurses on the `Plan` tree, dispatching per
constructor.  At a `reduce` node it runs `checkReductionFrom` then recurses on the
sub-plans against the produced contexts, each with its supply (one per case, via the
mutually-recursive `checkPlanListFrom`); at a `close` leaf it runs `checkCloser`.  The nested
recursion through `cases : List (Plan Sig)` is made structural by the companion list
function, which recurses on `cases` directly (so each sub-`plan` is a subterm).
-/

mutual
/-- The structural plan checker (see the note above), with the supply `next` of the context. -/
def checkPlanFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close c => checkCloserT registry ctx c
  | .reduce r cases =>
      match checkReductionPrunedFrom registry next ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanListFrom registry ctxs cases
/-- Companion of `checkPlanFrom`: zip the per-case contexts `ctxs`, with their supplies, against
the sub-plans `cases` (recursing structurally on `cases`) and check each pair. -/
def checkPlanListFrom (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      checkPlanFrom registry c.1 c.2 plan && checkPlanListFrom registry ctxs plans
end

/-- The structural plan checker on a context by itself: `checkPlanFrom`, from the context's
ceilings. -/
def checkPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (ctx : Ctx Sig) (plan : Plan Sig) : Bool :=
  checkPlanFrom registry (Supply.ofCtx ctx) ctx plan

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
  | termCondition _ => simp at hc0eq
  | node _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ | solved _ =>
      simp at hc0eq

end Tamalean.Engine.Refutation.Checker
