module

import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Normalized.NodeNormal

/-!
# Forbidden patterns: the step shapes

What a forbidden pattern of a criterion on steps reads off a context: the premise and conclusion
patterns of its nodes at a slot (`premisesAt`, `conclusionsAt`), and the step shapes the patterns
are given by (`StepShape`).

A pattern reads the context's nodes and expansion (`Ctx.expand`): a step that a node records reads
as its rule, its premises (`Node.premises`, in the state at its slot) and its conclusions
(`Node.conclusions`), whatever its rule, as Tamarin reads a node's facts off its rule instance.
On a context without nodes the expansion is the context.

A context keeps its equations and does not substitute them, so a pattern it records can stand for
more than it shows: `KD(?x)` with `?x = <a, b>` among the equations is `KD` of a pair.  A shape
that depends on what a term is reads it after the context's definitions (`ResolvedStepShape`,
checked by `resolvedStepCheck`): it is given their substitution, read in normal form (`ctxDefs`,
`resolveNorm`), and applies it where its test needs it.  A shape of facts is read the same way
(`ResolvedFactShape`, `resolvedFactCheck`), on the premises and the conclusions of the context's
nodes, and is also told which metavariables the context makes public constants (`constMetas`),
which stand for no fresh name.

A shape of the term an attacker's step logs, the `KU` that stands next to its node, is read off
that action (`SortedTermShape`, checked by `resolvedLogCheck`), after the context's
definitions, and off the terms its equations equate the logged term with; it is told which terms
the context sorts (`sortedTerms`), which stand for a fresh name or a public constant.

A node says which pattern stands at which parameter of its rule, which its facts do not: a shape
that depends on the argument at a position reads the context's nodes
(`ResolvedNodeShape`, checked by `resolvedNodeCheck`), after the context's definitions and with
the test of the terms it sorts.  A shape of two steps that an edge links, the conclusion of one
supplying a premise of the other, reads the edge and the two steps' rules (`EdgeShape`, checked
by `edgeCheck`).

The proofs about these definitions are in `RedundancyPatternsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core.Refutation.Checker

/-- **A pattern's check in a box**: a value of a structure, not a function.  A module that reads
the checks off patterns (`RedundancyCriteria.checkerData`, `ForbiddenPattern.any`) maps each to
its box: mapped to the function itself, the compiler eta-expands the mapping into a lambda of that
module taking the context too, and every check the search calls would be a closure of that
lambda, interpreted where the module is not precompiled.  The engine unboxes them
(`PatternCheck.runs`, `anyCheck`). -/
structure PatternCheck (Sig : GProtocolSignature) where
  run : Ctx Sig → Bool
  /-- The same check, given the nodes at each slot (`SlotNodes`). -/
  runAt : SlotNodes Sig → Ctx Sig → Bool := SlotNodes.ignore run

/-- The checks in the boxes, read by the engine's compiled code. -/
@[noinline] def PatternCheck.runs {Sig : GProtocolSignature} (cs : List (PatternCheck Sig)) :
    List (Ctx Sig → Bool) :=
  cs.map (·.run)

@[simp] theorem PatternCheck.runs_eq {Sig : GProtocolSignature} (cs : List (PatternCheck Sig)) :
    PatternCheck.runs cs = cs.map (·.run) := rfl

/-- The checks given the nodes at each slot, in the boxes, read by the engine's compiled code. -/
@[noinline] def PatternCheck.runsAt {Sig : GProtocolSignature} (cs : List (PatternCheck Sig)) :
    List (SlotNodes Sig → Ctx Sig → Bool) :=
  cs.map (·.runAt)

@[simp] theorem PatternCheck.runsAt_eq {Sig : GProtocolSignature} (cs : List (PatternCheck Sig)) :
    PatternCheck.runsAt cs = cs.map (·.runAt) := rfl

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig} [RegistryCarrier registry]

namespace ForbiddenPattern

/-- The premise patterns a context's nodes at slot `j` take from the state (`Node.consumed`): all
but their fresh names. -/
def premisesAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.flatMap fun c => match c with
    | .node j' n => if j' = j then n.consumed else []
    | _ => []

/-- The conclusion patterns of a context's nodes at slot `j` (`Node.conclusions`), whatever their
rule. -/
def conclusionsAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.flatMap fun c => match c with
    | .node j' n => if j' = j then n.conclusions else []
    | _ => []

/-- `premisesAt`, from the nodes at the slot (`SlotNodes`). -/
def premisesIn (f : SlotNodes Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  (f.nodesAt j).flatMap (·.consumed)

/-- `conclusionsAt`, from the nodes at the slot (`SlotNodes`). -/
def conclusionsIn (f : SlotNodes Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  (f.nodesAt j).flatMap (·.conclusions)

/-- A shape of steps: a rule, with premise and conclusion patterns. -/
abbrev StepShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig → List (GFactPattern Sig) → List (GFactPattern Sig) → Bool

/-- A shape of steps read after a context's definitions: it is given their substitution, to apply
to the terms its test depends on. -/
abbrev ResolvedStepShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → StepShape Sig

/-- **The check of a forbidden step read after the context's definitions**: the context has a
node at a slot whose rule, with the premises its nodes there take (`premisesAt`) and their
conclusions (`conclusionsAt`), has a shape `bad` accepts under the substitution of the context's
definitions.  The definitions are computed when `bad` first applies the
substitution, and once. -/
@[noinline] def resolvedStepCheck (T : GTheory Sig) (bad : ResolvedStepShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  ctx.any fun c => match c with
    | .node j n =>
        bad (fun p => resolveNorm T defs.get p) n.rule (premisesAt ctx j)
          (conclusionsAt ctx j)
    | _ => false

/-- **`resolvedStepCheck`, the nodes at a slot looked up** (`SlotNodes`). -/
@[noinline] def resolvedStepCheckAt (T : GTheory Sig) (bad : ResolvedStepShape Sig)
    (f : SlotNodes Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  ctx.any fun c => match c with
    | .node j n =>
        bad (fun p => resolveNorm T defs.get p) n.rule (premisesIn f j) (conclusionsIn f j)
    | _ => false

/-- The metavariables a context makes public constants: those with a condition `isConst ?m`, as
a rule's public parameter `$A` has. -/
def constMetas (ctx : Ctx Sig) : List TermMetaId :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isConst (.metaVar m)) => some m
    | _ => none

/-- A shape of facts read after a context's definitions: it is given their substitution, to apply
to the terms its test depends on, and the test of the metavariables that stand for public
constants. -/
abbrev ResolvedFactShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → (TermMetaId → Bool) → GFactPattern Sig → Bool

/-- **The check of a forbidden fact read after the context's definitions**: a node of the context
has as a premise, in the state at its slot, or as a conclusion, whatever its rule, a fact `bad`
accepts, under the substitution of the context's definitions and with the test of its
public-sorted metavariables (`constMetas`, and what the definitions rename them to,
`closeUnderDefs`).  Each is computed when `bad` first reads it, and once. -/
@[noinline] def resolvedFactCheck (T : GTheory Sig) (bad : ResolvedFactShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  let pub : Thunk (List TermMetaId) := Thunk.mk fun _ =>
    closeUnderDefs defs.get (defs.get.length + 1) (constMetas ex)
  let ok := fun F => bad (fun p => resolveNorm T defs.get p)
    (fun m => pub.get.contains m) F
  ctx.any fun c => match c with
    | .node _ n => n.premises.any ok || n.conclusions.any ok
    | _ => false

/-- The terms whose `KU` a context logs at slot `j` (`KU t @ #j` observed). -/
def loggedKUAt (ctx : Ctx Sig) (j : TimeMetaId) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.action (.KU t) s)) => if s = j then some t else none
    | _ => none

/-- The terms a context sorts: those with a condition `isFresh` or `isConst`, each of which
stands for a fresh name or for a public constant. -/
def sortedTerms (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .termCondition (.isFresh p) => some p
    | .termCondition (.isConst p) => some p
    | _ => none

/-- A shape of terms read after a context's definitions: it is given the test of the terms the
context sorts, which stand for a fresh name or a public constant. -/
abbrev SortedTermShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Bool) → Sig.GTermPattern → Bool

/-- **The check of a forbidden logged term read after the context's definitions**: the context has
a node of a rule `rule` accepts, and logs at its slot the `KU` of
a term (`KU t @ #j`) that `bad` accepts after the substitution of the context's definitions, or
that a positive equation of the context (`ctxEqPairs`) equates with a term `bad` accepts, both
sides after the substitution.  `bad` is given the test of the terms the context sorts
(`sortedTerms`), after the substitution too.  The definitions are computed for a step of such a
rule that logs a `KU` only, and once. -/
@[noinline] def resolvedLogCheck (T : GTheory Sig) (rule : GLawfulProtocolRule Sig → Bool)
    (bad : SortedTermShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  let res := fun p => resolveNorm T defs.get p
  let sorted : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (sortedTerms ex).map res
  let eqs : Thunk (List (Sig.GTermPattern × Sig.GTermPattern)) :=
    Thunk.mk fun _ => (ctxEqPairs T ex).map fun e => (res e.1, res e.2)
  let off := fun p => bad (fun q => sorted.get.contains q) p
  ctx.any fun c => match c with
    | .node j n =>
        rule n.rule && (loggedKUAt ex j).any fun t =>
          off (res t) || eqs.get.any fun e =>
            (decide (e.1 = res t) && off e.2) || (decide (e.2 = res t) && off e.1)
    | _ => false

/-- **`resolvedLogCheck`, the terms logged at a slot looked up** (`SlotNodes.loggedKU`). -/
@[noinline] def resolvedLogCheckAt (T : GTheory Sig) (rule : GLawfulProtocolRule Sig → Bool)
    (bad : SortedTermShape Sig) (f : SlotNodes Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  let res := fun p => resolveNorm T defs.get p
  let sorted : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (sortedTerms ex).map res
  let eqs : Thunk (List (Sig.GTermPattern × Sig.GTermPattern)) :=
    Thunk.mk fun _ => (ctxEqPairs T ex).map fun e => (res e.1, res e.2)
  let off := fun p => bad (fun q => sorted.get.contains q) p
  ctx.any fun c => match c with
    | .node j n =>
        rule n.rule && (f.loggedKU j).any fun t =>
          off (res t) || eqs.get.any fun e =>
            (decide (e.1 = res t) && off e.2) || (decide (e.2 = res t) && off e.1)
    | _ => false

/-- A shape of nodes read after a context's definitions: it is given their substitution, to apply
to the patterns its test depends on, and the test of the terms the context sorts. -/
abbrev ResolvedNodeShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → (Sig.GTermPattern → Bool) → Node Sig → Bool

/-- **The check of a forbidden node read after the context's definitions**: the context has a
node `bad` accepts, under the substitution of the context's definitions and with the test of the
terms it sorts (`sortedTerms`), after the substitution too.  The node's instance says which
pattern stands at which parameter of its rule.  The definitions and the sorted terms are
computed when `bad` first reads them, and once. -/
@[noinline] def resolvedNodeCheck (T : GTheory Sig) (bad : ResolvedNodeShape Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs T ctx.expand
  let res := fun p => resolveNorm T defs.get p
  let sorted : Thunk (List Sig.GTermPattern) := Thunk.mk fun _ => (sortedTerms ctx).map res
  ctx.any fun c => match c with
    | .node _ n => bad res (fun q => sorted.get.contains q) n
    | _ => false

/-- A shape of edges: the rule of the step an edge leaves, with the position of the conclusion,
and the rule of the step it enters, with the position of the premise. -/
abbrev EdgeShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig × Nat → GLawfulProtocolRule Sig × Nat → Bool

/-- **The check of a forbidden edge**: the context has an edge (`edge s k t l`) between two steps
it has nodes of (at `s` and at `t`), whose rules, with the positions of the conclusion and of the
premise, `bad` accepts. -/
@[noinline] def edgeCheck (bad : EdgeShape Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .edge s k t l => ctx.any fun c₁ => match c₁ with
        | .node s' n₁ => s' == s && ctx.any fun c₂ => match c₂ with
            | .node t' n₂ => t' == t && bad (n₁.rule, k) (n₂.rule, l)
            | _ => false
        | _ => false
    | _ => false

/-- **The check of a forbidden step**: the context has a node whose rule, with the premises and
conclusions of the context's nodes at its slot, `bad` accepts. -/
@[noinline] def stepCheck (bad : StepShape Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .node j n => bad n.rule (premisesAt ctx j) (conclusionsAt ctx j)
    | _ => false

/-- **`edgeCheck`, the nodes at the two ends looked up** (`SlotNodes`). -/
@[noinline] def edgeCheckAt (bad : EdgeShape Sig) (f : SlotNodes Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .edge s k t l => (f.nodesAt s).any fun n₁ => (f.nodesAt t).any fun n₂ =>
        bad (n₁.rule, k) (n₂.rule, l)
    | _ => false

/-- **`stepCheck`, the nodes at a slot looked up** (`SlotNodes`). -/
@[noinline] def stepCheckAt (bad : StepShape Sig) (f : SlotNodes Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .node j n => bad n.rule (premisesIn f j) (conclusionsIn f j)
    | _ => false

/-- **The check of a forbidden fact**: the context has a node with a premise `bad` accepts. -/
@[noinline] def factCheck (bad : GFactPattern Sig → Bool) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .node _ n => n.premises.any bad
    | _ => false

/-- A shape of ordered pairs of steps: each step's rule, premises and conclusions. -/
abbrev PairShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) →
    GLawfulProtocolRule Sig × List (GFactPattern Sig) × List (GFactPattern Sig) → Bool

/-- **The check of a forbidden pair of steps**: the context orders two slots (`i < j` in its
expansion) at which it has nodes whose steps `bad` accepts together, the earlier first. -/
@[noinline] def pairCheck (bad : PairShape Sig) (ctx : Ctx Sig) : Bool :=
  ctx.expand.any fun c => match c with
    | .formula (.atom true (.tLt i j)) => ctx.any fun c₁ => match c₁ with
        | .node i' n₁ => i' == i && ctx.any fun c₂ => match c₂ with
            | .node j' n₂ => j' == j &&
                bad (n₁.rule, premisesAt ctx i, conclusionsAt ctx i)
                  (n₂.rule, premisesAt ctx j, conclusionsAt ctx j)
            | _ => false
        | _ => false
    | _ => false

/-- **`pairCheck`, the nodes at the two slots looked up** (`SlotNodes`). -/
@[noinline] def pairCheckAt (bad : PairShape Sig) (f : SlotNodes Sig) (ctx : Ctx Sig) : Bool :=
  ctx.expand.any fun c => match c with
    | .formula (.atom true (.tLt i j)) =>
        (f.nodesAt i).any fun n₁ => (f.nodesAt j).any fun n₂ =>
          bad (n₁.rule, premisesIn f i, conclusionsIn f i)
            (n₂.rule, premisesIn f j, conclusionsIn f j)
    | _ => false

/-- **The check of several patterns**: one of `checks` accepts the context.  The checks come
boxed (`PatternCheck`), as a module that is not precompiled reads them off its patterns. -/
@[noinline] def anyCheck (checks : List (PatternCheck Sig)) (ctx : Ctx Sig) : Bool :=
  checks.any (·.run ctx)

/-- `anyCheck`, each check given the nodes at each slot (`PatternCheck.runAt`). -/
@[noinline] def anyCheckAt (checks : List (PatternCheck Sig)) (f : SlotNodes Sig) (ctx : Ctx Sig) :
    Bool :=
  checks.any (·.runAt f ctx)

end ForbiddenPattern

end Tamalean.Core
