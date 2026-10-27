import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Normalized.Node
import Tamalean.Engine.Syntax.Formula
import Tamalean.Engine.Syntax.Shape

/-!
# Reified refutation constraints

This module contains the single constraint representation shared by refutation
plans, source analyses, and the verified checker, and what a constraint means on a trace
(`Constraint.holds`, and `CtxRealized` for a context).  It deliberately sits below the sources
and `RefutationChecker`: a certified source may therefore describe a context reduction without
introducing a parallel `SourceAnalysis` layer or a second logical language.
It needs only the formulas and traces of layer 2, so it sits in that layer, below the
redundancy criteria, whose forbidden patterns are properties of contexts (`ForbiddenPattern`).

The ceilings of a context, and the supply from which reductions take fresh slots and metas, are
in `Constraint.lean`.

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
  /-- The step at `slot` fires `rule`: how the expansion of a context reads a node
  (`Node.record`, `Ctx.expand`).  A context records a step as a node, with its instance; no
  reduction adds a `ruleAt` to a context, and the scope asks a seed to have none
  (`Ctx.noRuleB`). -/
  | ruleAt (rule : GLawfulProtocolRule Sig) (slot : TimeMetaId)
  /-- `F` is a conclusion of the step at `slot`: how the expansion reads a protocol rule's node
  (`Node.record`); a chain's step records an attacker step's next to its node (`stepRecord`),
  for the merges and the ordering of a deconstruction before a construction to read. -/
  | conclusionAt (F : GFactPattern Sig) (slot : TimeMetaId)
  /-- **A node**: the step at `slot` fires `n.rule`, with a valuation that agrees with `n`'s
  pattern at every parameter of the rule, up to the normalizer.  Its premises, conclusions,
  actions and side conditions are read off the rule's lists through the instance (`Node`).
  Tamarin's node of a constraint system (`sNodes`), with its rule instance. -/
  | node (slot : TimeMetaId) (n : Node Sig)
  /-- **An edge**: conclusion `k` of the step at `src` supplies premise `l` of the step at `tgt`,
  as the trace's provider assignment says (`Providers`): the two facts are one, and the source is
  earlier.  Positions are those of the rules' own lists, so the facts are read off the nodes at
  the two slots.  Tamarin's edge (`Edge`, `sEdges`).  `Reduction.solvePremise` adds one with the
  node of the providing step, and `Reduction.edgeUnique` merges what two edges make one: two into
  one premise come from one conclusion, and two out of one linear conclusion go to one premise. -/
  | edge (src : TimeMetaId) (k : Nat) (tgt : TimeMetaId) (l : Nat)
  /-- **A chain of deconstruction steps, by positions**: the `KD` conclusion `k` of the step at
  `src` reaches the `KD` premise `l` of the step at `tgt` through edges and deconstruction steps:
  it supplies that premise, or it supplies the `KD` premise of a later deconstruction step, from
  whose conclusion the chain goes on (`DeconPath`).  Every link is an edge, as the trace's
  provider assignment says.  Tamarin's chain goal (`ChainG`), between a conclusion and a premise
  of two nodes.  `Reduction.solvePremise` adds one for a `KD` premise, from the conclusion of a
  new step that receives an output, and `Reduction.chainStep` unfolds its first link: an edge
  that ends it, or a deconstruction step. -/
  | chain (src : TimeMetaId) (k : Nat) (tgt : TimeMetaId) (l : Nat)
  /-- **The normal-form condition**: the instance of `p`, under the valuation with its values
  normalized first, is already a normal form of the registry's theory.  Tamarin's condition N1,
  that every rule instance of a constraint system is in normal form, as a constraint of the
  branch that relies on it: here the semantics normalizes, so irreducibility is not a global
  invariant.  The split on the variants of an application adds it
  (`Reduction.variants`); an equation between two irreducible applications of one symbol
  decomposes into its arguments (`Reduction.irreducibleEq`), and a leaf that equates an
  irreducible application with a term whose normal form has another head is closed in Lean's
  context, where the constraint is the hypothesis that the instance is its own normal form
  (`Leaf.realC`).  It holds of every pattern under the free theory. -/
  | irreducible (p : Sig.GTermPattern)
  /-- **The normal-form condition up to the arrangement of AC factors**: the instance of `p`,
  under the valuation with its values normalized first, has for its normal form its own
  canonical arrangement (`GTheory.acCanon`: the factors of the theory's AC symbols flattened and
  sorted).  It ignores the order and the bracketing of an AC symbol's factors, as Tamarin's
  condition N1 does: Tamarin keeps AC applications flattened and sorted (`fAppAC`), and calls a
  term normal when no rewrite rule applies to it modulo AC.  A product of two normal forms in
  which nothing cancels meets it, though the normalizer may rearrange its factors, so it is the
  condition the construction node of `mult` gets (`Reduction.constructionNormal`).  An
  application under it has a normal form headed by its symbol, which the closer by heads reads
  (`Checker.irreducibleHead`).  An irreducible pattern meets it, and over a carrier without AC
  symbols, whose canonicalization is the identity, it says what `irreducible` says. -/
  | irreducibleAC (p : Sig.GTermPattern)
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

/-- No step lies strictly between `s` and `t`: `∀#k. ¬(#s < #k) ∨ ¬(#k < #t)`, the bound `k`
distinct from both.  The ordering reasoning (`before`, `adjEdges`) reads it off as `#x ≤ #s` for
every `#x < #t` of the context, and `#t ≤ #y` for every `#s < #y`. -/
def adjacent (s t k : TimeMetaId) : Constraint Sig :=
  .formula (.allT k (.or (.atom false (.tLt s k)) (.atom false (.tLt k t))))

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
  | .node _ n => n.metas
  | .edge _ _ _ _ => []
  | .chain _ _ _ _ => []
  | .irreducible p => p.metas
  | .irreducibleAC p => p.metas

def timeMetas : Constraint Sig → List TimeMetaId
  | .formula phi => phi.timeMetas
  | .frPremise _ s | .factInState _ s | .premiseAt _ s => [s]
  | .termCondition _ => []
  | .ruleAt _ s => [s]
  | .conclusionAt _ s => [s]
  | .node s _ => [s]
  | .edge s _ t _ => [s, t]
  | .chain s _ t _ => [s, t]
  | .irreducible _ => []
  | .irreducibleAC _ => []

end Constraint

abbrev Ctx (Sig : GProtocolSignature) := List (Constraint Sig)

/-! ## The expansion of a node into loose constraints

The readers of a context read a step by loose constraints: its rule (`ruleAt`), its side
conditions, its actions (observations), each premise as a fact in the state there and as a
premise of the step (`factInState` and `premiseAt`, or `frPremise` for `Fr`), and, for a protocol
rule, its conclusions (`conclusionAt`).  A context records the step as a node; the side
conditions and the actions stand next to it: every reduction that adds a node adds them too, as
Tamarin keeps a node's action atoms.  `Node.record` is the rest, the record of a node's rule,
premises and conclusions, and `Ctx.expand` replaces every node of a context by it.  So the
expansion and the context differ in the steps: the context has a node, with its instance, where
the expansion has its rule and its facts, without the instance.  A reader of loose constraints
that reads `ctx.expand` sees the steps that nodes record as it sees the others: a realized context
realizes its expansion (`Ctx.expand_holds`, in `NodeSound.lean`), and the expansion of a context
without nodes is the context. -/

namespace Node

/-- The loose record of a node's premise `F` at `slot`: `F` in the state there, and `F` a premise
of the step (`frPremise` for an `Fr` premise, which the step consumes). -/
def recordPremise (slot : TimeMetaId) : GFactPattern Sig → Ctx Sig
  | .Fr t => [.factInState (.Fr t) slot, .frPremise t slot]
  | F => [.factInState F slot, .premiseAt F slot]

/-- The conclusions a node's loose record has: a protocol rule's.  The attacker's steps are not
merged by what they conclude, and recording theirs would only grow every context; a reduction
that reads an attacker step's conclusions records them next to its node (`stepRecord`, for the
steps of a chain). -/
def recordedConclusions (n : Node Sig) : List (GFactPattern Sig) :=
  if n.rule.role = .attacker then [] else n.conclusions

/-- **The loose record of a node** at `slot`: its rule, its premises (`recordPremise`) and its
recorded conclusions (`recordedConclusions`), in that order.  Its side conditions and its actions
are not in it: they stand next to the node, as sort conditions and observations
(`matchedRuleBody`). -/
def record (n : Node Sig) (slot : TimeMetaId) : Ctx Sig :=
  .ruleAt n.rule slot ::
    (n.premises.flatMap (recordPremise slot) ++ n.recordedConclusions.map (.conclusionAt · slot))

end Node

/-- **A node with its side conditions and actions**, the constraints of a step a reduction adds:
the node at `p`, its side conditions as sort conditions, its actions as observations at `p`. -/
def nodeBody (n : Node Sig) (p : TimeMetaId) : Ctx Sig :=
  .node p n :: (n.sides.map .termCondition ++ n.actions.map (Constraint.observed · p))

/-- The constraint is a node. -/
def Constraint.isNode : Constraint Sig → Bool
  | .node _ _ => true
  | _ => false

/-- The loose reading of a constraint (`Ctx.expand`): a node is its loose record, an edge or a
chain is itself and the ordering of its two steps, which every reader of orderings reads (Tamarin
orders the two ends of a chain as those of an edge, `rawEdgeRel`), and every other constraint is
itself. -/
def Constraint.expandOne : Constraint Sig → Ctx Sig
  | .node s n => n.record s
  | .edge s k t l => [.edge s k t l, .ltIdx s t]
  | .chain s k t l => [.chain s k t l, .ltIdx s t]
  | c => [c]

/-- **The expansion of a context**: every node replaced by its loose record (`Node.record`), every
edge and every chain followed by the ordering it implies, every other constraint kept
(`Ctx.expand_eq_flatMap`).  A context without nodes is its own expansion, and is returned as it
is, not copied: the checker's readers read every context through it, and the test is one pass
over the context where the copy is one pass and a list.  So the expansion of an expansion is
itself: it has no node.  A reduction adds an edge or a chain only with a node (`solvePremise`,
`chainStep`), so every context with one has a node. -/
def Ctx.expand (ctx : Ctx Sig) : Ctx Sig :=
  if ctx.any Constraint.isNode then ctx.flatMap Constraint.expandOne else ctx

/-- **The context a source reads** where it looks for a step (the exposure source's cases,
`ExposureCover.graphCases`, and the guard of a fresh name's entry, `honestFreshGuard`): its
expansion, followed by its nodes.  A source reads loose records, a step's rule and its premises,
so it reads the expansion.  The nodes stay so that the context it reads has every constraint of the
context, and its ceilings: the cases it gives extend the context itself.  A context without
nodes is given as it is. -/
def Ctx.sourceView (ctx : Ctx Sig) : Ctx Sig :=
  if ctx.any Constraint.isNode then ctx.expand ++ ctx.filter Constraint.isNode else ctx

/-! ## Contexts without destructors

A context applies no destructor symbol when no pattern of it does: a fact's, a sort condition's,
a chain's, a formula's, a node's instance, and the rule of a node.
Over a structural carrier such a pattern is a normal form whatever its metavariables stand for,
so two of them are equal modulo the theory exactly when they are equal.  The completeness
statements are for searches that start from such a context (`Search.SolvedCheckFragment`); a
lemma that applies a destructor, `fst(x)` say, is not in their scope. -/

/-- The rule applies no destructor symbol: in its facts and actions
(`GProtocolRule.constructorOnly`), and in its side conditions. -/
def ruleConstructorOnly (lr : GLawfulProtocolRule Sig) : Bool :=
  lr.rule.constructorOnly && lr.rule.sideConditions.all GTermCondition.constructorOnly

/-- The node applies no destructor symbol: its rule (`ruleConstructorOnly`), and the pattern of
each of its parameters. -/
def Node.constructorOnly (n : Node Sig) : Bool :=
  ruleConstructorOnly n.rule && n.inst.all GTermPattern.constructorOnly

/-- **The constraint applies no destructor symbol**, in any pattern it has. -/
def Constraint.constructorOnly : Constraint Sig → Bool
  | .formula φ => φ.constructorOnly
  | .frPremise n _ => n.constructorOnly
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.constructorOnly
  | .termCondition c => c.constructorOnly
  | .ruleAt R _ => ruleConstructorOnly R
  | .node _ n => n.constructorOnly
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.constructorOnly

/-- **The context applies no destructor symbol** (`Constraint.constructorOnly`).  The check the
completeness statements ask of the context a search starts from, the lemma's seed. -/
def Ctx.constructorOnlyB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.constructorOnly

/-! ## Contexts at their symbols' arities

A pattern is well formed when every application in it is at its symbol's declared arity
(`GTermPattern.wellFormed`), a fact or an action when it is at its symbol's arity with well-formed
arguments (`GFactPattern.wellFormed`, `GActionPattern.wellFormed`).  A rule of a registry is well
formed by its validity (`GProtocolRule.wellFormed`, part of `GLawfulProtocolRule.valid`), so a node
is when the patterns of its instance are.  The completeness statements are for a seed that is
well formed, and every context the checker reaches from it is (`Search.Reached.wellFormed`). -/

/-- The patterns of the node's instance are well formed: its rule is, by its validity. -/
def Node.wellFormed (n : Node Sig) : Bool :=
  n.inst.all GTermPattern.wellFormed

/-- **Every application of the constraint is at its symbol's arity**, in any pattern, fact or
action it has, a node's instance included. -/
def Constraint.wellFormed : Constraint Sig → Bool
  | .formula φ => φ.wellFormed
  | .frPremise n _ => n.wellFormed
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.wellFormed
  | .termCondition c => c.wellFormed
  | .ruleAt _ _ => true
  | .node _ n => n.wellFormed
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.wellFormed

/-- **Every application of the context is at its symbol's arity** (`Constraint.wellFormed`).  The
check the completeness statements ask of the context a search starts from, the lemma's seed. -/
def Ctx.wellFormedB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.wellFormed


/-! ## Contexts that pass a shape test

A constraint passes a shape test (`ShapeTest`) when every pattern, fact, action and rule it has
passes it (`Constraint.passes`), a node when its rule and the patterns of its instance do; a
context passes it when every constraint does (`Passes`).  Every context the checker reaches from a
seed that passes the tests of the scope passes them (`Search.Reached.invariant`'s field `shape`). -/

/-- **The node passes the test**: its rule, and the pattern of each of its parameters. -/
def Node.passes (P : ShapeTest Sig) (n : Node Sig) : Bool :=
  n.rule.rule.passes P && n.inst.all (GTermPattern.passes P)

/-- **The constraint passes the test**, in every pattern, fact, action and rule it has. -/
def Constraint.passes (P : ShapeTest Sig) : Constraint Sig → Bool
  | .formula φ => φ.passes P
  | .frPremise n _ => n.passes P
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => F.passes P
  | .termCondition c => c.passes P
  | .ruleAt R _ => R.rule.passes P
  | .node _ n => n.passes P
  | .edge .. | .chain .. => true
  | .irreducible p | .irreducibleAC p => p.passes P

/-- **Every constraint of `X` passes the test.** -/
def Passes (P : ShapeTest Sig) (X : Ctx Sig) : Prop := ∀ c ∈ X, c.passes P = true

/-- **A node passes the test of destructors** when it applies none (`Node.constructorOnly`). -/
theorem Node.passes_noDestructor (n : Node Sig) : n.passes .noDestructor = n.constructorOnly := by
  simp only [Node.passes, Node.constructorOnly, ruleConstructorOnly,
    GProtocolRule.passes_noDestructor]
  rw [List.all_congr_mem fun p _ => GTermPattern.passes_noDestructor p]

/-- **A constraint passes the test of destructors** when it applies none
(`Constraint.constructorOnly`). -/
theorem Constraint.passes_noDestructor (c : Constraint Sig) :
    c.passes .noDestructor = c.constructorOnly := by
  cases c with
  | formula φ => exact NNFFormula.passes_noDestructor φ
  | frPremise n _ | irreducible n | irreducibleAC n => exact GTermPattern.passes_noDestructor n
  | factInState F _ | premiseAt F _ | conclusionAt F _ => exact GFactPattern.passes_noDestructor F
  | termCondition c => exact GTermCondition.passes_noDestructor c
  | ruleAt R _ =>
      simp only [Constraint.passes, Constraint.constructorOnly, ruleConstructorOnly,
        GProtocolRule.passes_noDestructor]
  | node _ n => exact Node.passes_noDestructor n
  | edge _ _ _ _ | chain _ _ _ _ => rfl

/-- **A node passes the test of arities** when the patterns of its instance do
(`Node.wellFormed`): its rule does by its validity. -/
theorem Node.passes_wellFormed (n : Node Sig) : n.passes .wellFormed = n.wellFormed := by
  simp only [Node.passes, Node.wellFormed, GLawfulProtocolRule.passes_wellFormed, Bool.true_and]
  exact List.all_congr_mem fun p _ => GTermPattern.passes_wellFormed p

/-- **A constraint passes the test of arities** when every application of it is at its arity
(`Constraint.wellFormed`): the rule of a node or a step does by its validity. -/
theorem Constraint.passes_wellFormed (c : Constraint Sig) :
    c.passes .wellFormed = c.wellFormed := by
  cases c with
  | formula φ => exact NNFFormula.passes_wellFormed φ
  | frPremise n _ | irreducible n | irreducibleAC n => exact GTermPattern.passes_wellFormed n
  | factInState F _ | premiseAt F _ | conclusionAt F _ => exact GFactPattern.passes_wellFormed F
  | termCondition c => exact GTermCondition.passes_wellFormed c
  | ruleAt R _ => exact GLawfulProtocolRule.passes_wellFormed R
  | node _ n => exact Node.passes_wellFormed n
  | edge _ _ _ _ | chain _ _ _ _ => rfl

theorem Node.passes_inf {P Q : ShapeTest Sig} (n : Node Sig) :
    n.passes (P.inf Q) = (n.passes P && n.passes Q) := by
  simp only [Node.passes, GProtocolRule.passes_inf]
  rw [List.all_eq_and fun p _ => GTermPattern.passes_inf p]
  cases n.rule.rule.passes P <;> cases n.rule.rule.passes Q <;> simp

theorem Constraint.passes_inf {P Q : ShapeTest Sig} (c : Constraint Sig) :
    c.passes (P.inf Q) = (c.passes P && c.passes Q) := by
  cases c with
  | formula φ => exact NNFFormula.passes_inf φ
  | frPremise n _ | irreducible n | irreducibleAC n => exact GTermPattern.passes_inf n
  | factInState F _ | premiseAt F _ | conclusionAt F _ => exact GFactPattern.passes_inf F
  | termCondition c => exact GTermCondition.passes_inf c
  | ruleAt R _ => exact GProtocolRule.passes_inf R.rule
  | node _ n => exact Node.passes_inf n
  | edge _ _ _ _ | chain _ _ _ _ => rfl

end Tamalean.Core.Refutation.Checker
