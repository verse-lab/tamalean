import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Normalized.Node
import Tamalean.Engine.Syntax.Formula

/-!
# Reified refutation constraints

This module contains the single constraint representation shared by refutation
plans, source analyses, and the verified checker, and what a constraint means on a trace
(`Constraint.holds`, and `CtxRealized` for a context).  It deliberately sits below `SourceSets`
and `RefutationChecker`: a certified source refinement may therefore describe a context
reduction without introducing a parallel `SourceAnalysis` layer or a second logical language.
It needs only the formulas and traces of layer 2, so it sits in that layer, below the
redundancy criteria, whose forbidden patterns are properties of contexts (`ForbiddenPattern`).

The ceilings of a context, from which reductions take fresh slots and metas, are in
`Constraint.lean`.

The proofs about these definitions are in `ConstraintLanguageSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

-- The derived equality test compares the two constraints' constructors first, and their
-- arguments only when it is the same one (`deriving`'s construction for a type of ten
-- constructors or more).  The default for a smaller type is one match on every pair of
-- constructors, a term that grows with the square of their number and that the kernel unfolds
-- whole at each comparison, as every membership test on a context makes them.
set_option deriving.decEq.linear_construction_threshold 0 in
/-- A reified hypothesis about the trace, parameterised over abstract step slots.
Trace-level propositions use NNF; the remaining constructors expose semantic
facts needed by protocol and source reductions. -/
inductive Constraint (Sig : GProtocolSignature) where
  | formula (phi : NNFFormula Sig)
  | frPremise (nPat : Sig.GTermPattern) (slot : TimeMetaId)
  | factInState (F : GFactPattern Sig) (slot : TimeMetaId)
  | premiseAt (F : GFactPattern Sig) (slot : TimeMetaId)
  | termCondition (c : GTermCondition Sig.toGTermSignature)
  | ruleAt (rule : GLawfulProtocolRule Sig) (slot : TimeMetaId)
  /-- `F` is a conclusion of the step at `slot`.  Recorded for every conclusion of a rule
  instance the producer and action-origin reductions introduce, so that two instances
  later identified as the same step (`conclusionEq`) can be merged. -/
  | conclusionAt (F : GFactPattern Sig) (slot : TimeMetaId)
  /-- **A chain of deconstruction steps**: the step at `src` concludes `KD start`, and `KD goal`
  is obtained from it by deconstruction steps, each of which reads the `KD` that the step before
  it concluded, the last of them before `stop` (`DeconChain`); with no such step, `goal` is
  `start` and `src` is before `stop`.  Tamarin's chain goal (`ChainG`), which relates a `KD`
  conclusion to a `KD` premise.  The reduction `Reduction.kdSource` introduces one for a `KD` in
  a state, and `Reduction.chainStep` unfolds its first step. -/
  | kdChain (start : Sig.GTermPattern) (src : TimeMetaId) (goal : Sig.GTermPattern)
      (stop : TimeMetaId)
  /-- **A node**: the step at `slot` fires `n.rule`, with a valuation that agrees with `n`'s
  pattern at every parameter of the rule, up to the normalizer.  Its premises, conclusions,
  actions and side conditions are read off the rule's lists through the instance (`Node`).
  Tamarin's node of a constraint system (`sNodes`), with its rule instance. -/
  | node (slot : TimeMetaId) (n : Node Sig)
  /-- **The normal-form condition**: the instance of `p`, under the valuation with its values
  normalized first, is already a normal form of the registry's theory.  Tamarin's condition N1,
  that every rule instance of a constraint system is in normal form, as a constraint of the
  branch that relies on it: here the semantics normalizes, so irreducibility is not a global
  invariant.  The split on the variants of an exponentiation adds it
  (`Reduction.expVariants`); an equation between two irreducible applications of one symbol
  decomposes into its arguments (`Reduction.irreducibleEq`), and a leaf that equates an
  irreducible application with a term whose normal form has another head is closed in Lean's
  context, where the constraint is the hypothesis that the instance is its own normal form
  (`Leaf.realC`).  It holds of every pattern under the free theory. -/
  | irreducible (p : Sig.GTermPattern)
  deriving DecidableEq

namespace Constraint

variable {Sig : GProtocolSignature}

/-- Common trace constraints are abbreviations in the single NNF representation. -/
def observed (A : GActionPattern Sig) (slot : TimeMetaId) : Constraint Sig :=
  .formula (.atom true (.action A slot))

def noAction (A : GActionPattern Sig) : Constraint Sig :=
  let bound : TimeMetaId := ⟨0⟩
  .formula (.allT bound (.atom false (.action A bound)))

def eqIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom true (.tEq s t))
  else .formula (.atom true (.tEq t s))

def neIdx (s t : TimeMetaId) : Constraint Sig :=
  if s.val ≤ t.val then .formula (.atom false (.tEq s t))
  else .formula (.atom false (.tEq t s))

/-- A strict index ordering `s < t`.  Unlike `eqIdx`/`neIdx` the slot order is
meaningful, so there is no canonicalization. -/
def ltIdx (s t : TimeMetaId) : Constraint Sig :=
  .formula (.atom true (.tLt s t))

/-- A conditional free-term equation.  Producer splitting uses this when a
structured conclusion can equal an open query but directional projection
matching cannot instantiate the query metavariables. -/
def eqTerm (a b : Sig.GTermPattern) : Constraint Sig :=
  .formula (.atom true (.mEq a b))

def termMetas : Constraint Sig → List TermMetaId
  | .formula phi => phi.termMetas
  | .frPremise n _ => n.metas
  | .factInState F _ => F.metas
  | .premiseAt F _ => F.metas
  | .termCondition c => c.metas
  | .ruleAt _ _ => []
  | .conclusionAt F _ => F.metas
  | .kdChain t _ u _ => t.metas ++ u.metas
  | .node _ n => n.metas
  | .irreducible p => p.metas

def timeMetas : Constraint Sig → List TimeMetaId
  | .formula phi => phi.timeMetas
  | .frPremise _ s | .factInState _ s | .premiseAt _ s => [s]
  | .termCondition _ => []
  | .ruleAt _ s => [s]
  | .conclusionAt _ s => [s]
  | .kdChain _ c _ s => [c, s]
  | .node s _ => [s]
  | .irreducible _ => []

end Constraint

abbrev Ctx (Sig : GProtocolSignature) := List (Constraint Sig)

/-! ## The expansion of a node into loose constraints

Before nodes, a context recorded a step by loose constraints: its rule (`ruleAt`), its side
conditions, its actions (observations), each premise as a fact in the state there and as a
premise of the step (`factInState` and `premiseAt`, or `frPremise` for `Fr`), and its conclusions
(`conclusionAt`).  `Node.record` is that record of a node, and `Ctx.expand` replaces every node
of a context by it.  A reader of loose constraints that reads `ctx.expand` sees the steps that
nodes record as it sees the others: a realized context realizes its expansion
(`Ctx.expand_holds`, in `NodeSound.lean`), and the expansion of a context without nodes is the
context. -/

namespace Node

/-- The loose record of a node's premise `F` at `slot`: `F` in the state there, and `F` a premise
of the step (`frPremise` for an `Fr` premise, which the step consumes). -/
def recordPremise (slot : TimeMetaId) : GFactPattern Sig → Ctx Sig
  | .Fr t => [.factInState (.Fr t) slot, .frPremise t slot]
  | F => [.factInState F slot, .premiseAt F slot]

/-- **The loose record of a node** at `slot`: its rule, its side conditions, its actions, its
premises (`recordPremise`) and its conclusions, in that order, as the reductions that add a rule
instance record one (`matchedRuleBody`, and `stepRecord` for the steps of a chain). -/
def record (n : Node Sig) (slot : TimeMetaId) : Ctx Sig :=
  .ruleAt n.rule slot ::
    (n.sides.map .termCondition ++ n.actions.map (Constraint.observed · slot) ++
      n.premises.flatMap (recordPremise slot) ++ n.conclusions.map (.conclusionAt · slot))

end Node

/-- The constraint is a node. -/
def Constraint.isNode : Constraint Sig → Bool
  | .node _ _ => true
  | _ => false

/-- **The expansion of a context**: every node replaced by its loose record (`Node.record`), every
other constraint kept. -/
def Ctx.expand (ctx : Ctx Sig) : Ctx Sig :=
  ctx.flatMap fun c => match c with
    | .node s n => n.record s
    | c => [c]

end Tamalean.Core.Refutation.Checker
