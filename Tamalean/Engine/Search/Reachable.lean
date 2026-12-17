module

public import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Engine.Search.Driver

/-!
# The leaves the search reaches, and those the checker reaches

`certify` runs one greedy search (`synthPlanE`, by steps: `Step.lean`).  At the start of a step,
at a context it does not close at once (its leaf test, a forbidden pattern of the criteria, the
closing suffix: `searchCloses`), it takes a move `acceptedMoves` offers, the one its heuristic
picks (`pickedMove?`, `searchStep`); inside the step, the moves of the simplification tiers, the
substitutions of a round and the unification of the step's own equations, each a move
`acceptedMoves` offers there or a substitution of a round, with no test in between, as Tamarin's
simplifier runs.  It records each move in its path's bookkeeping (`Memo.step`), and goes to every
case of the move, each with the case's supply.  Its fuel and its budget of open leaves cut it
short.

`SearchReachable` states those steps as an inductive predicate: the leaves the search reaches
from a context, on any path and whatever its fuel, each as an open leaf records it (`OpenLeaf`:
its supply, its path's bookkeeping, and its path, from which the solved check recovers its
certificate).  The statements on where the search ends, that a solved leaf yields an attack and
that every other leaf it leaves open has a move, are over these leaves
(`Tamalean/Metatheory/Search/Completeness.lean`).  The leaves the search fails with are among them
(`synthPlanE_leaves`, in `Tamalean/Metatheory/Search/Driver.lean`).

`Reached` is wider: the contexts that reductions the plan checker accepts reach from a seed, in
any order, with any supply and any case (`checkReductionFromG`: the data's graph sources first at
`solveAction` and `solvePremise`, a model's source table among them, then the rules).  The search's moves are such
reductions, and so are a plan's, written by hand or not, and a step tactic's where its data has
no graph source.  The invariant the solved check rests on is stated over these contexts, so that
it covers every leaf the check is asked of.

The second half of the module has the checks of the scope the statements are for, which
`certify` reads of a lemma's seed before it searches (`Ctx.seedScopeB`, `Search.seedIssues`), and
some of which a report reads (`Search.scopeNotes`): a seed has no constraint but formulas, and the
last position of an induction's step case (`Ctx.formulasAndLastB`), their universals are guarded by
actions other than the built-in `Fresh` (`Ctx.guardedUniversalsB`), their existentials and
universals are guarded as the witness evaluator reads them (`Ctx.guardedExistentialsB`,
`Ctx.decidedUniversalsB`), no public name of a context or of a registry's rules has a prime
(`Ctx.unprimedNamesB`, `GRuleRegistry.unprimedNamesB`), and a model's registry has the
attacker's rules the checker and the source cases build nodes of
(`GRuleRegistry.attackerRulesB`), side conditions on variables only
(`GRuleRegistry.sidesOnVariablesB`), and no rule that logs a `KU` or a `K` together with another
action (`GRuleRegistry.attackerActionsAloneB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The search closes the leaf at once**: by its leaf test (`leafCloses`), by a forbidden
pattern of the criteria (`patternCloses`), or by the closing suffix (`closingSuffix`), the
three tests the search's step makes (`searchStep`), in this order, before it asks for a move.
`next` is the supply of `ctx`. -/
def searchCloses (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Bool :=
  leafCloses registry ctx || patternCloses D ctx ||
    (closingSuffix registry D next ctx).isSome

/-- **The leaves the search reaches from the context `ctx₀`**, with the criteria's data `D`: the root, with the ceilings of `ctx₀` for its supply, the empty
bookkeeping and no path, as `synthPlanE` starts; and every case of a move the search may take at
a leaf it reaches, any member of `acceptedMoves`, with the case's supply, the bookkeeping updated
by the move (`Memo.step`) with the case's own equations among the source cases' (`Memo.atCase`),
and the path extended by the step, the index of the case and the number of cases, as
`combineBranches` records them.  The search asks the whole
contradiction test once per step, where the step's simplification ends, as Tamarin's step does
(`isFinished`), and before each move inside a step only the leaf test and the forbidden patterns
(`Red.applyInside`), so a leaf reached here may be one the search would close at once
(`searchCloses`); the model asks neither, so it is wider than the search.  The statements about a
leaf the search leaves open ask that it does not.  The search takes the one its heuristic picks (`pickedMove?`,
`CriteriaData.heuristic`); any member is a step here, so the statements over these leaves hold
whatever the heuristic.  Inside a round of substitutions the search substitutes one definition
after another (`substRound`): a substitution of any equation of a leaf it reaches, as the
substitution tier takes it, is a step here too, whatever the tiers before it offer
(`substitute`).  The fuel is not counted: a leaf is reached when some fuel reaches it.  An open
leaf's `fuelOut` and `unexplored` say why the driver stopped there, and nothing below reads
them. -/
inductive SearchReachable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : OpenLeaf Sig → Prop where
  /-- The root: the context, its ceilings for its supply, the empty bookkeeping, no path. -/
  | root : SearchReachable registry D ctx₀
      { next := Supply.ofCtx ctx₀, ctx := ctx₀, memo := {}, fuelOut := false }
  /-- The case `c`, the `k`-th, of a move `r` the search may take at the leaf `l`: any accepted
  move, whatever the heuristic puts first, at a leaf the search may close at once or not. -/
  | step {l : OpenLeaf Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {k : Nat}
      {c : Supply × Ctx Sig} :
      SearchReachable registry D ctx₀ l →
      (r, cases) ∈ acceptedMoves registry D l.ctx l.memo l.next →
      cases[k]? = some c →
      SearchReachable registry D ctx₀
        { next := c.1, ctx := c.2,
          memo :=
            Memo.atCase registry D l.next l.ctx (Memo.step registry D l.ctx l.memo r l.next) r c,
          fuelOut := false, path := l.path ++ [⟨l.next, l.ctx, r, k, cases.length⟩] }
  /-- The case `c`, the `k`-th, of a substitution of a round at the leaf `l`: the substitution
  tier's move for any equation `?x = t` of the leaf (`RoundMove`), whichever definition the tier
  takes first there, and whatever the leaf test says of the leaf: the model is wider than the round
  (`substRound`), which asks the leaf test before each substitution (`Red.applyInside`). -/
  | substitute {l : OpenLeaf Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} {k : Nat}
      {c : Supply × Ctx Sig} :
      SearchReachable registry D ctx₀ l →
      RoundMove registry l.next l.ctx (r, cases) →
      cases[k]? = some c →
      SearchReachable registry D ctx₀
        { next := c.1, ctx := c.2,
          memo :=
            Memo.atCase registry D l.next l.ctx (Memo.step registry D l.ctx l.memo r l.next) r c,
          fuelOut := false, path := l.path ++ [⟨l.next, l.ctx, r, k, cases.length⟩] }

/-- **The contexts the checker reaches from the seed `ctx₀`**, with the registry's evidence and
the criteria's data `D` (the data of no criteria for a statement over every
trace): the seed, and every case of a reduction the plan checker accepts at a context it reaches
(`checkReductionFromG`), in any order, whose data pass the shape tests of the scope
(`Reduction.dataPasses`, `ShapeTest.scope`: the bindings of an instance, the term an equation of
a group is solved for and the sides of a split by variants apply no destructor, have every
application at its symbol's arity and no public name with a prime), from a supply that bounds the
context (`Supply.Bounds`: above its metavariables and its slots, so the names a case takes are
new).  What the search reaches (`SearchReachable.reached`: its moves have such data where the
context has no name with a prime), the leaves of a plan whose data are such, checked with data
that has no graph source (`checkLeafPlanFrom_reached`), and a step tactic's cases
(`checkReductionR`) are such contexts: the search and the plan checker carry a bounding supply
down from the root's ceilings.  A plan whose data fail one of these tests is checked, and sound,
all the same: the completeness statements are not about its leaves. -/
inductive Reached (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) :
    Ctx Sig → Prop where
  /-- The seed. -/
  | seed : Reached registry D ctx₀ ctx₀
  /-- A case of a reduction the checker accepts at a context reached, whose data pass the shape
  tests of the scope, from a supply that bounds the context. -/
  | step {ctx : Ctx Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig} :
      Reached registry D ctx₀ ctx → r.dataPasses ShapeTest.scope = true → next.Bounds ctx →
      checkReductionFromG registry D next ctx r = some cases → c ∈ cases →
      Reached registry D ctx₀ c.2

mutual
/-- **The data of every reduction of the plan pass the test** (`Reduction.dataPasses`): at the
scope's tests, a plan whose leaves the completeness statements are about
(`checkLeafPlanFrom_reached`). -/
def _root_.Tamalean.Engine.Refutation.LeafPlan.dataPasses (P : ShapeTest Sig) : LeafPlan Sig → Bool
  | .leaf _ => true
  | .reduce r ps => r.dataPasses P && LeafPlan.dataPassesList P ps
/-- `LeafPlan.dataPasses` of every plan of the list. -/
def _root_.Tamalean.Engine.Refutation.LeafPlan.dataPassesList (P : ShapeTest Sig) :
    List (LeafPlan Sig) → Bool
  | [] => true
  | p :: ps => p.dataPasses P && LeafPlan.dataPassesList P ps
end

/-! ## The scope's checks on a context and a registry -/

/-- The constraint is a formula. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.isFormula : Constraint Sig → Bool
  | .formula _ => true
  | _ => false

/-- **The context has no constraint but formulas**: the lemma's negation and the seeded lemmas,
as `enterSeed` builds a seed.  So it has no node, no edge and no normal-form condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.formulasOnlyB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormula

/-- The constraint is a formula or a sort condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.isFormulaOrSort : Constraint Sig → Bool
  | .formula _ | .termCondition _ => true
  | _ => false

/-- **The context has no constraint but formulas and sort conditions**: the goal of a source
table's entry, which for a fresh name is `KU(?0)` with `isFresh ?0`.  Like a context of formulas
only, it has no node, no edge and no normal-form condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.formulasAndSortsB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormulaOrSort

/-- A context of formulas only has no constraint but formulas and sort conditions. -/
theorem formulasAndSortsB_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    ctx.formulasAndSortsB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormula, Constraint.isFormulaOrSort]

/-- The constraint is a formula, a sort condition or a normal-form condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.isFormulaSortOrNormal :
    Constraint Sig → Bool
  | .formula _ | .termCondition _ | .irreducible _ | .irreducibleAC _ => true
  | _ => false

/-- **The context has no constraint but formulas, sort conditions and normal-form conditions**:
the goal of a source table's entry, `KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))` for an
exponentiation.  It has no node, no edge and no chain. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.formulasSortsAndNormalB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormulaSortOrNormal

/-- A context of formulas and sort conditions has no constraint but formulas, sort conditions and
normal-form conditions. -/
theorem formulasSortsAndNormalB_of_formulasAndSortsB {ctx : Ctx Sig}
    (h : ctx.formulasAndSortsB = true) : ctx.formulasSortsAndNormalB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormulaOrSort, Constraint.isFormulaSortOrNormal]

/-- The constraint is a last position (`Constraint.last`), which only the step case of an
induction has. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.isLast : Constraint Sig → Bool
  | .last _ => true
  | _ => false

/-- **The context has no constraint but formulas and last positions**: the seed of a lemma, as
`enterSeed` builds it, or the step case of an induction (`Induction.stepCases`), which has its
last position next to its formulas.  So it has no node, no edge and no normal-form condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.formulasAndLastB (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => c.isFormula || c.isLast

/-- The constraint is a formula, a sort condition or a last position. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.isFormulaSortOrLast (c : Constraint Sig) :
    Bool :=
  c.isFormulaOrSort || c.isLast

/-- **The context has no constraint but formulas, sort conditions and last positions**: a seed
(`Ctx.formulasAndLastB`), or the goal of a source table's entry (`Ctx.formulasAndSortsB`).  It has
no node, no edge, no chain and no normal-form condition. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.formulasSortsAndLastB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.isFormulaSortOrLast

/-- A context of formulas only has no constraint but formulas and last positions. -/
theorem formulasAndLastB_of_formulasOnlyB {ctx : Ctx Sig} (h : ctx.formulasOnlyB = true) :
    ctx.formulasAndLastB = true :=
  List.all_eq_true.mpr fun c hc => by simp [List.all_eq_true.mp h c hc]

/-- A context of formulas and sort conditions has no constraint but formulas, sort conditions and
last positions. -/
theorem formulasSortsAndLastB_of_formulasAndSortsB {ctx : Ctx Sig}
    (h : ctx.formulasAndSortsB = true) : ctx.formulasSortsAndLastB = true :=
  List.all_eq_true.mpr fun c hc => by
    simp [Constraint.isFormulaSortOrLast, List.all_eq_true.mp h c hc]

/-- A context of formulas and last positions has no constraint but formulas, sort conditions and
last positions. -/
theorem formulasSortsAndLastB_of_formulasAndLastB {ctx : Ctx Sig}
    (h : ctx.formulasAndLastB = true) : ctx.formulasSortsAndLastB = true :=
  List.all_eq_true.mpr fun c hc => by
    have := List.all_eq_true.mp h c hc
    cases c <;> simp_all [Constraint.isFormula, Constraint.isLast, Constraint.isFormulaSortOrLast,
      Constraint.isFormulaOrSort]

/-- **The context without its last positions** (`Constraint.last`): what the trace read off a
solved leaf realizes.  That trace need not end at the leaf's last position, and violates the
lemma whatever its length. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.withoutLast (ctx : Ctx Sig) : Ctx Sig :=
  ctx.filter fun c => !c.isLast

theorem _root_.Tamalean.Engine.Refutation.Checker.Ctx.mem_withoutLast {ctx : Ctx Sig}
    {c : Constraint Sig} : c ∈ ctx.withoutLast ↔ c ∈ ctx ∧ c.isLast = false := by
  simp [Ctx.withoutLast]

/-- **An action source each of whose cases records a step at its goal's slot**: it solves no
premise, its goal has no constraint but formulas, sort conditions and normal-form conditions, so
that a case leaves out none of its leaf's nodes, edges and chains, and every case it gives
contains a node at the slot of the goal's action, as each case of a precomputed source of Tamarin
does.  So a case at an action
goal adds the step that the goal lacks (`accept_solveAction_table`).  An entry of a source table
of the scope is one, and so is every source whose cases keep the invariant
(`GraphSource.KeepsInvariant`). -/
structure _root_.Tamalean.Engine.Refutation.Checker.GraphSource.RecordsGoalStep
    (g : Checker.GraphSource Sig) : Prop where
  /-- It is an action source: its goal starts with an action, and it solves no premise. -/
  action : g.premise = none
  /-- Its goal has no constraint but formulas, sort conditions and normal-form conditions. -/
  goal : g.goal.formulasSortsAndNormalB = true
  /-- Every case it gives contains a node at the slot of the goal's action. -/
  step : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, ∀ A s, g.goalAction? = some (A, s) →
    ∃ n, Constraint.node s n ∈ leaf

/-- **A universal the check decides**: guarded (`guardedOf`) by actions other than the built-in
`Fresh`, which the `fr` steps the construction adds in front of the leaf's steps log; or,
unguarded, a statement that no step lies between two slots (`isAdjacency`), which the layout
reads.  A `KU` guard is one: the trace read off a solved leaf logs a `KU` only at a slot where the
leaf observes it, as Tamarin reads a guard against every action of a system, `KU` among them
(`impliedFormulas`, `Theory/Constraint/System.hs`). -/
def universalDecided (φ : NNFFormula Sig) : Bool :=
  match guardedOf φ with
  | some g => g.guards.all fun (G, _) => match G with
      | .Fresh _ => false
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
of it: guarded by actions other than the built-in `Fresh`, or a statement that no step lies
between two slots (`universalDecided`). -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.guardedUniversalsB (ctx : Ctx Sig) : Bool :=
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
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.guardedExistentialsB (T : GTheory Sig)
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
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.decidedUniversalsB (T : GTheory Sig)
    (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula φ => universalsEvaluated T φ
    | _ => true

/-! ### The binders of a universal at argument-wise positions of its guards

The saturation reads a guarded universal's instances by matching its action guards one at a time,
in the formula's order, and then its equation guards, in passes (`findGuardMatch`,
`matchEqGuards`).  Modulo the theory, a guard binds a binder
it is the first to mention at the binder's value only where the binder sits below symbols at which
the carrier normalizes argument-wise: below a product, `B(x*y)` binds `x` and `y` to the factors
the observation writes, and a later guard can need other factors of the same product.  The scope
asks that every binder sit so in the guard that binds it (`Guarded.argwiseB`). -/

/-- **The symbols at which the carrier normalizes argument-wise**: every constructor of a
structural carrier, and the carrier's gate (`GTheory.argwise`).  The same test as
`GTheory.argwiseAt`. -/
def argwiseGate (T : GTheory Sig) (f : Sig.FunSym) : Bool :=
  (T.constructorStructural && !Sig.isDestructor f) || T.argwise f

mutual

/-- **No variable of `vars` occurs in the pattern below a symbol at which `arg` fails.** -/
def varsArgwise (arg : Sig.FunSym → Bool) (vars : List TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f ps =>
      if arg f then varsArgwiseList arg vars ps
      else (GTermPattern.func f ps).metas.all fun v => !vars.contains v

/-- `varsArgwise` of every pattern of the list. -/
def varsArgwiseList (arg : Sig.FunSym → Bool) (vars : List TermMetaId) :
    List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => varsArgwise arg vars p && varsArgwiseList arg vars ps

end

/-- **The action guards bind their binders at argument-wise positions**, in the order the
saturation matches them (`findGuardMatch`): each binder of `xs` that no guard before it mentions
(`B`, the binders bound so far) sits in the guard only below symbols at which `arg` holds
(`varsArgwise`).  Gives the binders bound after the guards. -/
def actsArgwise (arg : Sig.FunSym → Bool) (xs : List TermMetaId) :
    List (GActionPattern Sig × TimeMetaId) → List TermMetaId → Bool × List TermMetaId
  | [], B => (true, B)
  | (G, _) :: gs, B =>
      let r := actsArgwise arg xs gs (B ++ G.metas.filter xs.contains)
      (G.termArgs.all (varsArgwise arg (xs.filter fun x => !B.contains x)) && r.1, r.2)

/-- **One equation guard read from the binders `B` and the slot binders `S` bound so far**, as the
saturation reads it (`matchEqGuard`): at `s = t` one side of which has a binder of `xs` outside
`B`, the binders of that side outside `B` sit there only below symbols at which `arg` holds, and
they are bound after it; `none` where both sides have one, and the guard waits.  A time equality
binds a slot binder once the other slot is fixed. -/
def eqArgwise? (arg : Sig.FunSym → Bool) (xs : List TermMetaId) (is : List TimeMetaId)
    (B : List TermMetaId) (S : List TimeMetaId) :
    FormulaAtom Sig → Option (Bool × List TermMetaId × List TimeMetaId)
  | .mEq s t =>
      let unfixed := fun (p : Sig.GTermPattern) =>
        p.metas.any fun y => xs.contains y && !B.contains y
      if !unfixed s && !unfixed t then some (true, B, S)
      else if unfixed s && unfixed t then none
      else
        let pat := if unfixed s then s else t
        some (varsArgwise arg (xs.filter fun x => !B.contains x) pat,
          B ++ pat.metas.filter xs.contains, S)
  | .tEq i j =>
      let fixed := fun (k : TimeMetaId) => !is.contains k || S.contains k
      if fixed i && fixed j then some (true, B, S)
      else if fixed i then some (true, B, j :: S)
      else if fixed j then some (true, B, i :: S)
      else none
  | _ => some (true, B, S)

/-- **One pass over the equation guards**, as the saturation's (`matchEqGuardsPass`): whether the
guards it reads bind their binders at argument-wise positions, the guards it leaves to a later
pass, and the binders and slot binders bound after it. -/
def eqsArgwisePass (arg : Sig.FunSym → Bool) (xs : List TermMetaId) (is : List TimeMetaId) :
    List (FormulaAtom Sig) → List TermMetaId → List TimeMetaId →
      Bool × List (FormulaAtom Sig) × List TermMetaId × List TimeMetaId
  | [], B, S => (true, [], B, S)
  | e :: es, B, S =>
      match eqArgwise? arg xs is B S e with
      | none =>
          let r := eqsArgwisePass arg xs is es B S
          (r.1, e :: r.2.1, r.2.2)
      | some (ok, B', S') =>
          let r := eqsArgwisePass arg xs is es B' S'
          (ok && r.1, r.2.1, r.2.2)

/-- **The passes over the equation guards**, as the saturation's (`matchEqGuardsFrom`): every pass
binds the binders it reads at argument-wise positions.  Where a pass reads none of the guards left,
the saturation finds no match, and nothing is asked. -/
def eqsArgwise (arg : Sig.FunSym → Bool) (xs : List TermMetaId) (is : List TimeMetaId) :
    Nat → List (FormulaAtom Sig) → List TermMetaId → List TimeMetaId → Bool
  | 0, _, _, _ => true
  | fuel + 1, es, B, S =>
      let r := eqsArgwisePass arg xs is es B S
      r.1 && (r.2.1.isEmpty || !decide (r.2.1.length < es.length) ||
        eqsArgwise arg xs is fuel r.2.1 r.2.2.1 r.2.2.2)

/-- **Every binder of the guarded universal sits at argument-wise positions of the guard that binds
it**, in the order the saturation reads the guards: the action guards first, from no binder bound,
each binder in the first action guard that mentions it (`actsArgwise`), then the equation guards,
in passes (`eqsArgwise`), each binder in the side the saturation matches to bind it.  A binder a
guard before it binds may sit anywhere: in `∀x y. ¬B(x) ∨ ¬C(y) ∨ ¬D(x*y) ∨ …` the guard `D(x*y)`
binds nothing.  In `∀x y. ¬B(x*y) ∨ ¬C(x) ∨ ¬D(y) ∨ …` the guard `B(x*y)` binds `x` and `y` below
a product, and the universal is outside. -/
def _root_.Tamalean.Engine.Refutation.Search.Guarded.argwiseB (arg : Sig.FunSym → Bool)
    (g : Guarded Sig) : Bool :=
  let r := actsArgwise arg g.xs g.guards []
  r.1 && eqsArgwise arg g.xs g.is (g.eqs.length + 1) g.eqs r.2 (g.guards.map (·.2))

/-- Every universal of the formula binds its binders at argument-wise positions of its guards
(`Guarded.argwiseB`), tested at the head of each prefix of universals (`inPrefix` says the formula
continues one), as `universalsDecided` tests them, in every part a reduction can open. -/
def guardsArgwiseIn (arg : Sig.FunSym → Bool) : Bool → NNFFormula Sig → Bool
  | _, .tt | _, .ff | _, .atom _ _ => true
  | _, .and a b | _, .or a b => guardsArgwiseIn arg false a && guardsArgwiseIn arg false b
  | _, .exM _ _ b | _, .exT _ b => guardsArgwiseIn arg false b
  | inPrefix, .allM s x b =>
      (inPrefix || (guardedOf (.allM s x b)).all (·.argwiseB arg)) && guardsArgwiseIn arg true b
  | inPrefix, .allT i b =>
      (inPrefix || (guardedOf (.allT i b)).all (·.argwiseB arg)) && guardsArgwiseIn arg true b

/-- **Every universal of the context binds its binders at argument-wise positions of its guards**,
in every formula and every part of it (`guardsArgwiseIn`), the argument-wise symbols being the
carrier's (`argwiseGate`): a binder a guard is the first to bind sits there below no product, no
exponentiation, no inverse, no xor and no head of a ground equation.  Below such a symbol the
saturation, which matches the guards one at a time, can bind it at another value than the one a
later guard needs (`Guarded.argwiseB`). -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.guardsArgwiseB (T : GTheory Sig)
    (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => match c with
    | .formula φ => guardsArgwiseIn (argwiseGate T) false φ
    | _ => true

/-- **Every binder of the formula occurs free in its body**: the variable of each quantifier is a
free variable of the quantifier's body. -/
def _root_.Tamalean.Engine.NNFFormula.bindersOccur : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.bindersOccur && b.bindersOccur
  | .allM _ x b | .exM _ x b => b.freeTermMetas.contains x && b.bindersOccur
  | .allT i b | .exT i b => b.freeTimeMetas.contains i && b.bindersOccur

/-- The constraint is no formula, or a formula whose binders occur. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.bindersOK : Constraint Sig → Bool
  | .formula φ => φ.bindersOccur
  | _ => true

/-- **Every binder of the context's formulas occurs in its body** (`NNFFormula.bindersOccur`).
A guarded formula has this property: Tamarin asks every bound variable to occur in a guard. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.bindersOccurB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.bindersOK

/-- **No public name of the context has a prime** (`unprimedName`), in any pattern of its
constraints (`SolvedForm.constraintArgs`, `ShapeTest.concrete` for `GTerm.unprimed`).  No quoted
name of Tamarin has one: its lexer reads `'…'` up to the next prime or newline.  The construction
gives the public variables a leaf leaves open names with primes (`SolvedForm.publicName`), so that
these names are none the leaf mentions. -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.unprimedNamesB (ctx : Ctx Sig) : Bool :=
  (ctx.flatMap SolvedForm.constraintArgs).all (GTermPattern.passes (.concrete GTerm.unprimed))

/-- **The checks the scope asks of a seed** (`SeedScope`, in `Metatheory/Search/Completeness.lean`), as
one Boolean the kernel evaluates: among them, that no public name of the seed has a prime
(`Ctx.unprimedNamesB`), so that the names the construction gives open public variables are none
of the lemma's, and that every application of it is at its symbol's arity (`Ctx.wellFormedB`).
The statements ask them of the seed in normal form, which the search starts from
(`SeedScope.of_seedScopeB`); `certify` evaluates them there before it searches, and warns where
one fails (`Search.scopeMessages`). -/
def _root_.Tamalean.Engine.Refutation.Checker.Ctx.seedScopeB (T : GTheory Sig)
    (ctx : Ctx Sig) : Bool :=
  ctx.formulasAndLastB && ctx.constructorOnlyB && ctx.guardedUniversalsB &&
    ctx.guardedExistentialsB T && ctx.decidedUniversalsB T && ctx.guardsArgwiseB T &&
    ctx.bindersOccurB && ctx.unprimedNamesB && ctx.wellFormedB

/-- **No public name of a rule of the registry has a prime** (`unprimedName`), in its premises,
actions and conclusions (`SolvedForm.ruleArgs`, `ShapeTest.concrete` for `GTerm.unprimed`), as no
quoted name of Tamarin has: so the names the construction gives the public variables a leaf
leaves open (`SolvedForm.publicName`) are none the rules mention. -/
def _root_.Tamalean.Engine.GRuleRegistry.unprimedNamesB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  (registry.rules.flatMap SolvedForm.ruleArgs).all (GTermPattern.passes (.concrete GTerm.unprimed))

/-- **Every rule of the registry that logs a `KU` or a `K` logs no other action**, as Tamarin's
reserved names make it: no protocol rule may log `K` or `KU`
(`GProtocolRule.actionsProtocolOnly`), and each of the attacker's rules logs one action.  So a
step at a class of a solved leaf without a node, whose action the leaf observes as a `KU` or a
`K`, logs that action alone. -/
def _root_.Tamalean.Engine.GRuleRegistry.attackerActionsAloneB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap => match ap with
    | .KU _ | .K _ => lr.rule.actions.length == 1
    | _ => true

/-- **Every side condition of a rule of the registry is a sort condition on a variable**
(`GTermCondition.onVariable`), as Tamarin writes the sorts of a rule's variables.  A
substitution into a node's instance then rewrites its side conditions as the sort conditions the
context records of them.  Every protocol rule has it by its validity
(`GProtocolRule.sidesOnVariables`), so an attacker rule is the only one that can fail it. -/
def _root_.Tamalean.Engine.GRuleRegistry.sidesOnVariablesB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr => lr.rule.sideConditions.all GTermCondition.onVariable

/-- **The registry has the attacker's rules the checker and the source cases build nodes of**:
`fr` and `isend` (for an `Fr` and an `In` premise, `exploitPremises`), `irecv` (the first step of
a chain, `stepRecord`) and `coerce` (`coerceAtSlot`); and also the construction rule `ku_f` of
every constructor `f` (`AttackerRules.kuApplyRules`), whose node a graph source's case may
record.  Every registry the frontend builds has them. -/
def _root_.Tamalean.Engine.GRuleRegistry.attackerRulesB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  decide (TextbookAttacker.fr Sig ∈ registry.rules)
    && decide (AttackerRules.isend Sig ∈ registry.rules)
    && decide (AttackerRules.irecv Sig ∈ registry.rules)
    && decide (AttackerRules.coerce Sig ∈ registry.rules)
    && (AttackerRules.kuApplyRules Sig).all fun lr => decide (lr ∈ registry.rules)

/-- **The registry has the attacker's rules that derive a name**: `pub`, for a public name, and
`gen_fresh`, for a fresh one. -/
def _root_.Tamalean.Engine.GRuleRegistry.nameRulesB (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  decide (AttackerRules.pub Sig ∈ registry.rules) &&
    decide (AttackerRules.genFresh Sig ∈ registry.rules)

end Tamalean.Engine.Refutation.Search
