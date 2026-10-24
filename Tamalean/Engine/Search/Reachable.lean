import Tamalean.Engine.Search.SolvedCheck
import Tamalean.Engine.Search.Driver

/-!
# The leaves the search reaches, and those the checker reaches

`certify` runs one greedy search (`goGreedyMin`).  At a context it does not close at once (its
leaf test, a forbidden pattern of the criteria, the closing suffix: `searchCloses`), it takes the
first move `acceptedMoves` offers, records it in its path's bookkeeping (`Memo.step`), and goes
to every case of the move, each with the case's supply (`searchStep`).  Its fuel and its budget
of open leaves cut it short.

`SearchReachable` states those steps as an inductive predicate: the leaves the search reaches
from a context, on any path and whatever its fuel, each as an open leaf records it (`OpenLeaf`:
its supply, its path's bookkeeping, and its path, from which the solved check recovers its
certificate).  The statements on where the search ends, that a solved leaf yields an attack and
that every other leaf it leaves open has a move, are over these leaves
(`Tamalean/Core/Search/Completeness.lean`).  The leaves the search fails with are among them
(`synthPlanE_leaves`, in `Tamalean/Core/Search/Driver.lean`).

`Reached` is wider: the contexts that reductions the plan checker accepts reach from a seed, in
any order, with any supply and any case (`checkReductionFromG`: the data's graph sources first at
`solveAction` and `solvePremise`, then the table and the rules).  The search's moves are such
reductions, and so are a plan's, written by hand or not, and a step tactic's where its data has
no graph source.  The invariant the solved check rests on is stated over these contexts, so that
it covers every leaf the check is asked of.

The second half of the module has the checks of the scope the statements are for, most of
which a report reads (`Search.scopeNotes`): a seed and a leaf record every step as a node
(`Ctx.noRuleB`),
a seed has no constraint but formulas (`Ctx.formulasOnlyB`), their universals are guarded by
actions other than `KU` and `Fresh` (`Ctx.guardedUniversalsB`), their existentials and universals
are guarded as the witness evaluator reads them (`Ctx.guardedExistentialsB`,
`Ctx.decidedUniversalsB`), no public name of a context or of a registry's rules has a prime
(`Ctx.unprimedNamesB`, `GRuleRegistry.unprimedNamesB`), and a model's registry has the
attacker's rules the checker and the source cases build nodes of
(`GRuleRegistry.attackerRulesB`), side conditions on variables only
(`GRuleRegistry.sidesOnVariablesB`), and no rule that logs a `KU` or a `K` together with another
action (`GRuleRegistry.attackerActionsAloneB`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The search closes the leaf at once**: by its leaf test (`leafCloses`), by a forbidden
pattern of the criteria (`patternCloses`), or by the closing suffix (`tryCloseSuffixMin`), the
three tests the search's step makes (`searchStep`), in this order, before it asks for a move.
`next` is the supply of `ctx`. -/
def searchCloses (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Bool :=
  leafCloses registry ctx || patternCloses D ctx ||
    (tryCloseSuffixMin registry refs D next ctx).isSome

/-- **The leaves the search reaches from the context `ctx₀`**, with the sources `refs` and the
criteria's data `D`: the root, with the ceilings of `ctx₀` for its supply, the empty
bookkeeping and no path, as `synthPlanE` starts; and every case of the move the search takes at
a leaf it reaches and does not close at once (`searchCloses`), the head of `acceptedMoves`, with
the case's supply, the bookkeeping updated by the move (`Memo.step`) with the explanation the case
adds to the certificate (`Memo.withCase`), and the path extended by
the step, the index of the case and the number of cases, as `combineBranches` records them.  The
fuel is not counted: a leaf is reached when some fuel reaches it.  An open leaf's `fuelOut` and
`unexplored` say why the driver stopped there, and nothing below reads them. -/
inductive SearchReachable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : OpenLeaf Sig → Prop where
  /-- The root: the context, its ceilings for its supply, the empty bookkeeping, no path. -/
  | root : SearchReachable registry refs D ctx₀
      { next := Supply.ofCtx ctx₀, ctx := ctx₀, memo := {}, fuelOut := false }
  /-- The case `c`, the `k`-th, of the move `r` the search takes at the leaf `l`. -/
  | step {l : OpenLeaf Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {k : Nat}
      {c : Supply × Ctx Sig} :
      SearchReachable registry refs D ctx₀ l →
      searchCloses registry refs D l.next l.ctx = false →
      (acceptedMoves registry refs D l.ctx l.memo l.next).head? = some (r, cases) →
      cases[k]? = some c →
      SearchReachable registry refs D ctx₀
        { next := c.1, ctx := c.2,
          memo := (Memo.step registry refs D l.ctx l.memo r l.next).withCase
            (SolvedForm.caseExplanation registry refs l.next l.ctx r k),
          fuelOut := false, path := l.path ++ [⟨l.next, l.ctx, r, k, cases.length⟩] }

/-- **The contexts the checker reaches from the seed `ctx₀`**, with the registry's evidence, the
sources `refs` and the criteria's data `D` (the data of no criteria for a statement over every
trace): the seed, and every case of a reduction the plan checker accepts at a context it reaches
(`checkReductionFromG`), in any order, whose data apply no destructor
(`Reduction.dataConstructorOnly`: the bindings of an instance, the target of a rewriting), have
no public name with a prime (`Reduction.dataUnprimed`) and have every application at its
symbol's arity (`Reduction.dataWellFormed`), from a supply that bounds the
context (`Supply.Bounds`: above its metavariables and its slots, so the names a case takes are
new).  What the search reaches (`SearchReachable.reached`: its moves have such data where the
context has no name with a prime), the leaves of a plan whose data are such, checked with data
that has no graph source (`checkLeafPlanFrom_reached`), and a step tactic's cases
(`checkReductionR`) are such contexts: the search and the plan checker carry a bounding supply
down from the root's ceilings.  A plan whose data fail one of these tests is checked, and sound,
all the same: the completeness statements are not about its leaves. -/
inductive Reached (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx₀ : Ctx Sig) :
    Ctx Sig → Prop where
  /-- The seed. -/
  | seed : Reached registry refs D ctx₀ ctx₀
  /-- A case of a reduction the checker accepts at a context reached, whose data apply no
  destructor, have no name with a prime and have every application at its arity, from a supply
  that bounds the context. -/
  | step {ctx : Ctx Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig} :
      Reached registry refs D ctx₀ ctx → r.dataConstructorOnly = true → r.dataUnprimed = true →
      r.dataWellFormed = true → next.Bounds ctx →
      checkReductionFromG registry refs D next ctx r = some cases → c ∈ cases →
      Reached registry refs D ctx₀ c.2

mutual
/-- **The data of every reduction of the plan apply no destructor**
(`Reduction.dataConstructorOnly`): a plan whose leaves the completeness statements are about
(`checkLeafPlanFrom_reached`). -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataConstructorOnly : LeafPlan Sig → Bool
  | .leaf _ => true
  | .reduce r ps => r.dataConstructorOnly && LeafPlan.dataConstructorOnlyList ps
/-- `LeafPlan.dataConstructorOnly` of every plan of the list. -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataConstructorOnlyList : List (LeafPlan Sig) → Bool
  | [] => true
  | p :: ps => p.dataConstructorOnly && LeafPlan.dataConstructorOnlyList ps
end

mutual
/-- **No public name of the data of any reduction of the plan has a prime**
(`Reduction.dataUnprimed`): a plan whose leaves the completeness statements are about
(`checkLeafPlanFrom_reached`). -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataUnprimed : LeafPlan Sig → Bool
  | .leaf _ => true
  | .reduce r ps => r.dataUnprimed && LeafPlan.dataUnprimedList ps
/-- `LeafPlan.dataUnprimed` of every plan of the list. -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataUnprimedList : List (LeafPlan Sig) → Bool
  | [] => true
  | p :: ps => p.dataUnprimed && LeafPlan.dataUnprimedList ps
end

mutual
/-- **Every application of the data of every reduction of the plan is at its symbol's arity**
(`Reduction.dataWellFormed`): a plan whose leaves the completeness statements are about
(`checkLeafPlanFrom_reached`). -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataWellFormed : LeafPlan Sig → Bool
  | .leaf _ => true
  | .reduce r ps => r.dataWellFormed && LeafPlan.dataWellFormedList ps
/-- `LeafPlan.dataWellFormed` of every plan of the list. -/
def _root_.Tamalean.Core.Refutation.LeafPlan.dataWellFormedList : List (LeafPlan Sig) → Bool
  | [] => true
  | p :: ps => p.dataWellFormed && LeafPlan.dataWellFormedList ps
end

/-! ## The scope's checks on a context and a registry -/

/-- The constraint is a step's rule, as a context records it loosely (`ruleAt`). -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.isRuleAt : Constraint Sig → Bool
  | .ruleAt _ _ => true
  | _ => false

/-- **The context records every step as a node**: no constraint is a step's rule recorded
loosely (`ruleAt`).  Every `ruleAt` of its expansion is then a node's (`Ctx.expand`). -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.noRuleB (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => !c.isRuleAt

/-- The constraint is a formula. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.isFormula : Constraint Sig → Bool
  | .formula _ => true
  | _ => false

/-- **The context has no constraint but formulas**: the lemma's negation and the seeded lemmas,
as `enterSeed` builds a seed.  So it has no node, no edge, no step recorded loosely and no
normal-form condition. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.formulasOnlyB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormula

/-- The constraint is a formula or a sort condition. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.isFormulaOrSort : Constraint Sig → Bool
  | .formula _ | .termCondition _ => true
  | _ => false

/-- **The context has no constraint but formulas and sort conditions**: the goal of a source
table's entry, which for a fresh name is `KU(?0)` with `isFresh ?0`.  Like a context of formulas
only, it has no node, no edge, no step recorded loosely and no normal-form condition. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.formulasAndSortsB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormulaOrSort

/-- A context of formulas only has no constraint but formulas and sort conditions. -/
theorem formulasAndSortsB_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    ctx.formulasAndSortsB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormula, Constraint.isFormulaOrSort]

/-- **The data's graph sources are the entries of a source table, and it has no table of its
own**: the data a model's tables reach the search with (`SourceEntry.graphSources`, as the
frontend registers them), with goals of formulas and sort conditions only, so that each entry
gives, as a graph source, the cases it gives (`graphActionCases?_graphSources`). -/
structure GraphTable (D : CriteriaData Sig) (table : List (Checker.SourceEntry Sig)) : Prop where
  /-- No table on the table path. -/
  noTable : D.table = []
  /-- The graph sources are the table's entries. -/
  sources : D.graphSources = Checker.SourceEntry.graphSources table
  /-- Each entry's goal has no constraint but formulas and sort conditions. -/
  goals : ∀ e ∈ table, e.goal.formulasAndSortsB = true

/-- **A universal the check decides**: guarded (`guardedOf`) by actions other than `KU` and the
built-in `Fresh`, which steps the construction adds log; or, unguarded, a statement that no step
lies between two slots (`isAdjacency`), which the layout reads. -/
def universalDecided (φ : NNFFormula Sig) : Bool :=
  match guardedOf φ with
  | some g => g.guards.all fun (G, _) => match G with
      | .KU _ | .Fresh _ => false
      | _ => true
  | none => SolvedForm.isAdjacency φ

/-- Every universal of the formula is one the check decides (`universalDecided`), tested at the
head of each prefix of universals (`inPrefix` says the formula continues one), in every part a
reduction can open. -/
def universalsDecided : Bool → NNFFormula Sig → Bool
  | _, .tt | _, .ff | _, .atom _ _ => true
  | _, .and a b | _, .or a b => universalsDecided false a && universalsDecided false b
  | _, .exM _ _ b | _, .exT _ b => universalsDecided false b
  | inPrefix, .allM s x b =>
      (inPrefix || universalDecided (.allM s x b)) && universalsDecided true b
  | inPrefix, .allT i b => (inPrefix || universalDecided (.allT i b)) && universalsDecided true b

/-- **Every universal of the context is one the check decides**, in every formula and every part
of it: guarded by actions other than `KU` and `Fresh`, or a statement that no step lies between
two slots (`universalDecided`). -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.guardedUniversalsB (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula φ => universalsDecided false φ
    | _ => true

/-- Every existential of the formula is one the witness evaluator decides, in every part of it:
its variable has the positive guards the evaluator reads its candidates from
(`TraceEval.posGuards`, `TraceEval.posTimeGuards`), an action in which it occurs, an equation
whose other side is fixed further out, or one through a variable bound inside it.  These guards
read the formula alone, not a valuation, so the test is the evaluator's own. -/
def existentialsDecided (T : GTheory Sig) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => existentialsDecided T a && existentialsDecided T b
  | .allM _ _ b | .allT _ b => existentialsDecided T b
  | .exM _ x b => (TraceEval.posGuards T x [] b).isSome && existentialsDecided T b
  | .exT i b => (TraceEval.posTimeGuards i [] b).isSome && existentialsDecided T b

/-- **Every existential of the context is one the witness evaluator decides**, with the theory
`T`, in every formula and every part of it (`existentialsDecided`). -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.guardedExistentialsB (T : GTheory Sig)
    (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula φ => existentialsDecided T φ
    | _ => true

/-- Every universal of the formula is one the witness evaluator decides, in every part of it:
its variable has the negative guards the evaluator reads its candidates from
(`TraceEval.negGuards`, `TraceEval.negTimeGuards`), an action in which it occurs at an
argument-wise position, an equation whose other side is fixed further out, or one through a
variable bound inside it.  The dual of `existentialsDecided`; the check reads a universal's guards
otherwise (`universalDecided`). -/
def universalsEvaluated (T : GTheory Sig) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => universalsEvaluated T a && universalsEvaluated T b
  | .exM _ _ b | .exT _ b => universalsEvaluated T b
  | .allM _ x b => (TraceEval.negGuards T x [] b).isSome && universalsEvaluated T b
  | .allT i b => (TraceEval.negTimeGuards i [] b).isSome && universalsEvaluated T b

/-- **Every universal of the context is one the witness evaluator decides**, with the theory
`T`, in every formula and every part of it (`universalsEvaluated`). -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.decidedUniversalsB (T : GTheory Sig)
    (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula φ => universalsEvaluated T φ
    | _ => true

/-- **Every concrete term of the context passes the test** (`GTermPattern.allConcrete`), in any
pattern of its constraints (`SolvedForm.constraintArgs`): what the scope of the completeness
statements asks of a seed, for the two tests below. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.allConcreteB (test : Sig.GTerm → Bool)
    (ctx : Ctx Sig) : Bool :=
  (ctx.flatMap SolvedForm.constraintArgs).all (GTermPattern.allConcrete test)

/-- **Every concrete term of a rule of the registry passes the test**
(`GTermPattern.allConcrete`), in its premises, actions and conclusions (`SolvedForm.ruleArgs`):
what the scope of the completeness statements asks of a model, for the two tests below. -/
def _root_.Tamalean.Core.GRuleRegistry.allConcreteB (test : Sig.GTerm → Bool)
    (registry : GRuleRegistry Sig) : Bool :=
  (registry.rules.flatMap SolvedForm.ruleArgs).all (GTermPattern.allConcrete test)

/-- **No public name of the context has a prime** (`unprimedName`), in any pattern of its
constraints (`Ctx.allConcreteB` for `GTerm.unprimed`).  No quoted name of Tamarin has one: its
lexer reads `'…'` up to the next prime or newline.  The construction gives the public variables a
leaf leaves open names with primes (`SolvedForm.publicName`), so that these names are none the
leaf mentions. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.unprimedNamesB (ctx : Ctx Sig) : Bool :=
  (ctx.flatMap SolvedForm.constraintArgs).all GTermPattern.unprimed

/-- **No public name of a rule of the registry has a prime** (`unprimedName`), in its premises,
actions and conclusions (`GRuleRegistry.allConcreteB` for `GTerm.unprimed`), as no quoted name of
Tamarin has: so the names the construction gives the public variables a leaf leaves open
(`SolvedForm.publicName`) are none the rules mention. -/
def _root_.Tamalean.Core.GRuleRegistry.unprimedNamesB (registry : GRuleRegistry Sig) : Bool :=
  (registry.rules.flatMap SolvedForm.ruleArgs).all GTermPattern.unprimed

/-- **Every rule of the registry that logs a `KU` or a `K` logs no other action**, as Tamarin's
reserved names make it: no protocol rule may log `K` or `KU`
(`GProtocolRule.actionsProtocolOnly`), and each of the attacker's rules logs one action.  So a
step at a class of a solved leaf without a node, whose action the leaf observes as a `KU` or a
`K`, logs that action alone. -/
def _root_.Tamalean.Core.GRuleRegistry.attackerActionsAloneB (registry : GRuleRegistry Sig) :
    Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap => match ap with
    | .KU _ | .K _ => lr.rule.actions.length == 1
    | _ => true

/-- The side condition is a sort condition on a variable: `isFresh ?x` or `isConst ?x`. -/
def _root_.Tamalean.Core.GTermCondition.onVariable :
    GTermCondition Sig.toGTermSignature → Bool
  | .isFresh (.metaVar _) | .isConst (.metaVar _) => true
  | _ => false

/-- **Every side condition of a rule of the registry is a sort condition on a variable**
(`GTermCondition.onVariable`), as the frontend writes the sorts of a rule's variables.  A
rewriting of a node's instance then rewrites its side conditions as the sort conditions the
context records of them. -/
def _root_.Tamalean.Core.GRuleRegistry.sidesOnVariablesB (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.sideConditions.all GTermCondition.onVariable

/-- **The registry has the attacker's rules the checker and the source cases build nodes of**:
`fr` and `isend` (for an `Fr` and an `In` premise, `exploitPremises`), `irecv` (the first step of
a chain, `stepRecord`) and `coerce` (`coerceAtSlot`); and also the construction rule `ku_f` of
every constructor `f` (`AttackerRules.kuApplyRules`), whose node a source case records for the
step that builds its fact (`FactSourceCase.built`).  Every registry the frontend builds has
them. -/
def _root_.Tamalean.Core.GRuleRegistry.attackerRulesB (registry : GRuleRegistry Sig) : Bool :=
  decide (AttackerRules.fr Sig ∈ registry.rules)
    && decide (AttackerRules.isend Sig ∈ registry.rules)
    && decide (AttackerRules.irecv Sig ∈ registry.rules)
    && decide (AttackerRules.coerce Sig ∈ registry.rules)
    && (AttackerRules.kuApplyRules Sig).all fun lr => decide (lr ∈ registry.rules)

end Tamalean.Core.Refutation.Search
