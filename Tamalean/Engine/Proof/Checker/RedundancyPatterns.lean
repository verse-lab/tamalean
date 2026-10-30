import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Engine.Proof.Constraints.OpenEquality

/-!
# Forbidden patterns: the step shapes

What a forbidden pattern of a criterion on steps reads off a context: the premise and conclusion
patterns it records at a slot (`premisesAt`, `conclusionsAt`), and the step shapes the patterns are
given by (`StepShape`).

A pattern reads the context's nodes and expansion (`Ctx.expand`): a step that a node records reads
as its rule and its premises (`Node.premises`, in the state at its slot), and the conclusions the
expansion records at its slot: a protocol rule's, and those a chain's step has next to its node.
On a context without nodes the expansion is the context.

A context keeps its equations and does not substitute them, so a pattern it records can stand for
more than it shows: `KD(?x)` with `?x = <a, b>` among the equations is `KD` of a pair.  A shape
that depends on what a term is reads it after the context's definitions (`ResolvedStepShape`,
checked by `resolvedStepCheck`): it is given their substitution (`ctxDefs`, `resolveN`), and
applies it where its test needs it.  A shape of facts is read the same way
(`ResolvedFactShape`, `resolvedFactCheck`), on the facts a context places in a state and on those
it records as a conclusion of a step, and is also told which metavariables the context makes
public constants (`constMetas`), which stand for no fresh name.

An attacker's step records no conclusion: what a context has of one is its rule, its premises and
the `KU` it logs, which stands next to its node.  A shape of the term such a step logs is read
off that action (`SortedTermShape`, checked by `resolvedLogCheck`), after the context's
definitions, and off the terms its equations equate the logged term with; it is told which terms
the context sorts (`sortedTerms`), which stand for a fresh name or a public constant.

A node says which pattern stands at which parameter of its rule, which its loose record does not:
a shape that depends on the argument at a position reads the context's nodes
(`ResolvedNodeShape`, checked by `resolvedNodeCheck`), after the context's definitions and with
the test of the terms it sorts.  A shape of two steps that an edge links, the conclusion of one
supplying a premise of the other, reads the edge and the two steps' rules (`EdgeShape`, checked
by `edgeCheck`).

The proofs about these definitions are in `RedundancyPatternsSound.lean`.
-/

namespace Tamalean.Core

open Refutation.Checker

variable {Sig : GProtocolSignature} {registry : GRuleRegistry Sig}

namespace ForbiddenPattern

/-- The premise patterns a context's nodes at slot `j` take from the state (`Node.consumed`): all
but their fresh names. -/
def premisesAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.flatMap fun c => match c with
    | .node j' n => if j' = j then n.consumed else []
    | _ => []

/-- The conclusion patterns a context records at slot `j` (`conclusionAt C j`). -/
def conclusionsAt (ctx : Ctx Sig) (j : TimeMetaId) : List (GFactPattern Sig) :=
  ctx.filterMap fun c => match c with
    | .conclusionAt C j' => if j' = j then some C else none
    | _ => none

/-- A shape of steps: a rule, with premise and conclusion patterns. -/
abbrev StepShape (Sig : GProtocolSignature) :=
  GLawfulProtocolRule Sig → List (GFactPattern Sig) → List (GFactPattern Sig) → Bool

/-- A shape of steps read after a context's definitions: it is given their substitution, to apply
to the terms its test depends on. -/
abbrev ResolvedStepShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → StepShape Sig

/-- **The check of a forbidden step read after the context's definitions**: the context has a
node at a slot whose rule, with the premises its nodes there take (`premisesAt`) and the
conclusions its expansion records at the slot, has a shape `bad` accepts under the substitution
of the context's definitions.  The definitions are computed when `bad` first applies the
substitution, and once. -/
def resolvedStepCheck (T : GTheory Sig) (bad : ResolvedStepShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  ctx.any fun c => match c with
    | .node j n =>
        bad (fun p => resolveN defs.get (defs.get.length + 1) p) n.rule (premisesAt ctx j)
          (conclusionsAt ex j)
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
has as a premise, in the state at its slot, or the context's expansion records as a conclusion of
a step (`conclusionAt F j`), a fact `bad` accepts, under the substitution of the context's
definitions and with the test of its public-sorted metavariables (`constMetas`, and what the
definitions rename them to, `closeUnderDefs`).  Each is computed when `bad` first reads it, and
once. -/
def resolvedFactCheck (T : GTheory Sig) (bad : ResolvedFactShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  let pub : Thunk (List TermMetaId) := Thunk.mk fun _ =>
    closeUnderDefs defs.get (defs.get.length + 1) (constMetas ex)
  let ok := fun F => bad (fun p => resolveN defs.get (defs.get.length + 1) p)
    (fun m => pub.get.contains m) F
  (ctx.any fun c => match c with
    | .node _ n => n.premises.any ok
    | _ => false) ||
  ex.any fun c => match c with
    | .conclusionAt F _ => ok F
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
def resolvedLogCheck (T : GTheory Sig) (rule : GLawfulProtocolRule Sig → Bool)
    (bad : SortedTermShape Sig) (ctx : Ctx Sig) : Bool :=
  let ex := ctx.expand
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) := Thunk.mk fun _ => ctxDefs T ex
  let res := fun p => resolveN defs.get (defs.get.length + 1) p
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

/-- A shape of nodes read after a context's definitions: it is given their substitution, to apply
to the patterns its test depends on, and the test of the terms the context sorts. -/
abbrev ResolvedNodeShape (Sig : GProtocolSignature) :=
  (Sig.GTermPattern → Sig.GTermPattern) → (Sig.GTermPattern → Bool) → Node Sig → Bool

/-- **The check of a forbidden node read after the context's definitions**: the context has a
node `bad` accepts, under the substitution of the context's definitions and with the test of the
terms it sorts (`sortedTerms`), after the substitution too.  The node's instance says which
pattern stands at which parameter of its rule.  The definitions and the sorted terms are
computed when `bad` first reads them, and once. -/
def resolvedNodeCheck (T : GTheory Sig) (bad : ResolvedNodeShape Sig) (ctx : Ctx Sig) : Bool :=
  let defs : Thunk (List (TermMetaId × Sig.GTermPattern)) :=
    Thunk.mk fun _ => ctxDefs T ctx.expand
  let res := fun p => resolveN defs.get (defs.get.length + 1) p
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
def edgeCheck (bad : EdgeShape Sig) (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .edge s k t l => ctx.any fun c₁ => match c₁ with
        | .node s' n₁ => s' == s && ctx.any fun c₂ => match c₂ with
            | .node t' n₂ => t' == t && bad (n₁.rule, k) (n₂.rule, l)
            | _ => false
        | _ => false
    | _ => false

end ForbiddenPattern

end Tamalean.Core
