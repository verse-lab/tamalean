module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Proof.Checker.Heuristic
public import Tamalean.Engine.Normalized.NodeNormal
public import Tamalean.Engine.Proof.Sources.SourceCases
public import Tamalean.Engine.Proof.Sources.GraphSources
import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Proof.Checker.LeafView
public import Tamalean.Engine.Theory.ACNormalize
import Tamalean.Engine.Proof.Invariants.KnowledgeInvariant
public import Tamalean.Engine.Proof.Constraints.GroupSplit

/-!
# The reductions over non-redundant traces

`checkReduction` takes a reduction step on every valid trace (`checkReductionFrom_soundOn`).  On the
traces a model's redundancy criteria keep more is sound: what a criterion rules out can be used to
split or order a branch, as Tamarin's constraint solver does (eager pair splitting, the merges of
repeated knowledge, the ordering of deconstruction before construction).  `checkReductionR` is the
reduction step that may do so, which the plan checker `checkLeafPlan` takes
(`LeafPlanChecker.lean`).  It takes the data it reads from the model's criteria `R`
(`CriteriaData`, read off by `RedundancyCriteria.checkerData`), which the kernel evaluates when it
checks a plan, and its soundness (`checkReductionFromR_caseExtends`) takes the criteria themselves, with the
hypothesis `hn : R.NonRedundant dt`.

It is `checkReduction` but at the reductions that need non-redundant traces
(`Reduction.needsNonRedundant`).

**The reductions that need non-redundant traces** are fixed reduction kinds, each accepted only
for criteria that have the evidence its soundness needs.  The evidence is the checker's, not the
criteria's (which know no checker): `ReductionEvidence R`, a class indexed by the criteria, which
every criteria have (`ReductionEvidence.none`, enabling nothing) and a model registers for its
own (the frontend does, `Builtin.evidence`, `Builtin.unionEvidence`).  There are five such
reductions, and with the data of no criteria the checker rejects them, and three more whose cases
change with the evidence (the chain step and the solutions of a goal by a new node, below):

* eager splitting of a transparent constructor application (`Reduction.kuImplicit`,
  `checkKuImplicitReduction`), Tamarin's `insertAction`, for the heads the evidence names
  (`ReductionEvidence.transparent`); its soundness is the evidence's certificate,
  `TransparentSplit` for each head (`ReductionEvidenceSound`, `checkKuImplicitReduction_sound`).
  The same reduction splits a logged `KU` of a union into the `KU` of its elements
  (`checkKuUnionReduction`), as `insertAction` does, for the union symbols the evidence names
  (`ReductionEvidence.unions`), sound by the certificate's `UnionSplit`
  (`checkKuUnionReduction_sound`); and a logged `KU` of a product or an inverse into the `KU` of
  its atoms (`checkKuGroupReduction`), for the groups the evidence names
  (`ReductionEvidence.splitGroups`), sound by the certificate's `ProductSplitSound`
  (`checkKuGroupReduction_sound`);
* the merges of two slots that log one `KU` (`Reduction.kuUnique`) or conclude one `KD`
  (`Reduction.kdUnique`), Tamarin's constraint rules N5↑ and N5↓, when the evidence enables them
  (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`); their soundness is the
  certificate's `KUUnique` and `KDUnique` (`checkKuUniqueReduction_sound`,
  `checkKdUniqueReduction_sound`);
* the ordering of a deconstruction before a construction of one term (`Reduction.kdBeforeKu`,
  `checkKdBeforeKuReduction`), Tamarin's constraint rule N6, when the evidence enables it
  (`ReductionEvidence.kdBeforeKu`); its soundness is the certificate's `KDBeforeKU`
  (`checkKdBeforeKuReduction_sound`);
* the normal-form condition on a construction node (`Reduction.constructionNormal`,
  `checkConstructionNormalReduction`), Tamarin's normal-form condition N1 for the instances of a
  construction rule, at the symbols the evidence names: strict (`irreducible`) at those of
  `ReductionEvidence.constructionNormal`, up to the arrangement of AC factors (`irreducibleAC`) at
  those of `ReductionEvidence.constructionNormalAC`; its soundness is the certificate's
  `ConstructionIrreducible` and `ConstructionIrreducibleAC` (`constructionNormal_extends`).

The chain step (`Reduction.chainStep`, `checkChainStepR`) has the plain checker's cases, but at
the union deconstruction of a union symbol the evidence names (`ReductionEvidence.unions`): there
it takes one element out of the union, one case per element, as Tamarin's chain step at a union
does (`chainStepAtBranchesR`); its soundness is the certificate's `UnionSplit`, which includes
one element out (`checkChainStepR_extends`).  With no union symbol it is the plain chain step
(`checkChainStepR_nil`).

The solutions of a goal by a new node (`Reduction.solveAction`, `Reduction.solvePremise`) have the
plain checker's cases, each with the normal-form condition of the node it inserts where that node
is of the construction rule of a symbol of `ReductionEvidence.constructionNormal` that heads a
normal-form pattern of one of the carrier's tables (`withConstructionNormal`): Tamarin's node
satisfies N1 from its insertion.  Its soundness is the certificate's `ConstructionIrreducible`, as
for `constructionNormal` (`withConstructionNormal_extends`).  With no such symbol they are the
plain checker's reductions.

The reductions take the registry's evidence (`RegistryEvidence`): the facts about the registry's
rules that a model decides once, and that reductions sound on every trace need.  Among those
reductions are where a `KD` premise comes from (`Reduction.solvePremise` on a `KD` premise) and
one link of a chain (`Reduction.chainStep`); what closes a chain's branches is often the
criteria, whose merges and ordering read the steps a chain adds.

**Graph sources.**  The plan checker takes `checkReductionFromG`: `solveAction` at a slot without a
node and `solvePremise` take the cases of the first graph source of the data that applies
(`CriteriaData.graphSources`, `graphActionCases?`, `graphPremiseCases?`), as Tamarin's
`solveWithSource` solves a goal by a precomputed source before the rules, and every other
reduction, and these where no source applies, are `checkReductionFromR`'s: the rules.  A model's
source table reaches the checker so, its entries as graph sources (`SourceEntry.graphSources`).
With no graph source the two are one (`checkReductionFromG_of_nil`).

**The search's judgement.**  `checkReductionPrunedR`, `checkCloserR` and `checkPlanR` are the
search's: it builds its plans with them, run compiled, dropping the cases the syntactic closer
closes and closing a leaf by the leaf closer or a forbidden pattern of the criteria.  The kernel
evaluates none of them, and no proof reads them: the tactics give the search's plan an explicit
leaf for every case (`Search.leafPlanOf`) and check that.

The proofs about these definitions are in `RedundancyCheckerSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The reduction is one whose cases over non-redundant traces (`checkPlanR`) are not those of the
plain checker: eager splitting (`kuImplicit`), the merges (`kuUnique`, `kdUnique`),
deconstruction before construction (`kdBeforeKu`) and construction nodes in normal form
(`constructionNormal`), which the plain checker rejects, the chain step (`chainStep`), whose
step at a union takes one element out there (`checkChainStepR`), and the solutions of a goal by a
new node (`solveAction`, `solvePremise`), whose cases have the normal-form condition of a
construction node they insert (`withConstructionNormal`).  They are sound only on non-redundant
traces. -/
def Reduction.needsNonRedundant : Reduction Sig → Bool
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _
  | .constructionNormal _ | .chainStep _ _ _ _ | .solveAction _ _ | .solvePremise _ _ => true
  | _ => false

end Tamalean.Engine.Refutation

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## What the checker reads from the criteria -/

/-- **The data the checker over non-redundant traces reads from a model's criteria**: the checks of
their forbidden patterns (`ForbiddenPattern.check`), the transparent heads, with their arity,
and the union symbols that their evidence names (`ReductionEvidence.transparent`,
`ReductionEvidence.unions`), the merges and the ordering their
evidence enables (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`,
`ReductionEvidence.kdBeforeKu`), and whether they include the fresh-names criterion
(`ReductionEvidence.freshNames`).  The checker and the search take
this data, not the criteria, which describe traces; `RedundancyCriteria.checkerData` reads it off
the criteria and their evidence, and the soundness of the checker takes the criteria.  The facts
about the registry's rules are not the criteria's: they are the registry's evidence
(`RegistryEvidence`), which both checkers take.

The data also carries **graph sources** (`graphSources`), which the plan checker reads first: a
model's source table reaches it so, each entry as a graph source (`SourceEntry.graphSources`).
The criteria's own data has none (`RedundancyCriteria.checkerData`), so an entry, checked with it,
reads no source; a plan that uses some is checked with the data and the sources
(`CriteriaData.withGraphSources`), and its soundness takes their certificates. -/
structure CriteriaData (Sig : GProtocolSignature) where
  /-- The forbidden patterns' checks, each given a view of the leaf (`LeafView`) and the context:
  a context one of them accepts, given its own view (`LeafView.of`), is closed. -/
  patterns : List (LeafView Sig → Ctx Sig → Bool) := []
  /-- The heads, with their arity, whose logged `KU` the checker splits into the arguments'. -/
  transparent : List (Sig.FunSym × Nat) := []
  /-- The checker merges two slots logging one `KU`. -/
  kuUnique : Bool := false
  /-- The checker merges two slots concluding one `KD`. -/
  kdUnique : Bool := false
  /-- The checker orders a deconstruction before a construction of one term. -/
  kdBeforeKu : Bool := false
  /-- The criteria keep no step that concludes `KD` of a term without a fresh name (the fresh-names
  criterion).  No reduction reads it: what checks a concrete trace does (the check of the trace
  read off a leaf, `SolvedForm.traceFailure`). -/
  freshNames : Bool := false
  /-- The union symbols whose logged `KU` the checker splits into the elements', and whose
  union deconstruction takes one element out in a chain step (`checkChainStepR`). -/
  unions : List Sig.FunSym := []
  /-- The groups whose products' and inverses' logged `KU` the checker splits into the `KU` of
  their atoms (the product split). -/
  splitGroups : List (SymbolGroup Sig.toGTermSignature) := []
  /-- The search substitutes a definition of the context as soon as it has one
  (`Reduction.substitute`, `Search.substitutionMove?`), as Tamarin applies the substitution of
  its equation store, where it would otherwise restate observations along the equation.  It
  does so for every model.  No checker reads it, and the reduction is a plan's to use under any
  theory; `false` keeps the search that restates observations along an equation, for
  measurements (`tamalean.certifySubstitution`). -/
  eagerSubstitution : Bool := true
  /-- The symbols whose construction nodes the checker marks irreducible
  (`Reduction.constructionNormal`). -/
  constructionNormal : List Sig.FunSym := []
  /-- The symbols whose construction nodes the checker marks irreducible up to the arrangement of
  AC factors (`Reduction.constructionNormal`, `Constraint.irreducibleAC`). -/
  constructionNormalAC : List Sig.FunSym := []
  /-- The graph sources whose cases the plan checker's `solveAction` and `solvePremise` take
  first, where one applies (`checkReductionFromG`), before the rules'.  The criteria's own data
  has none (`RedundancyCriteria.checkerData`); a model's source table reaches the checker here
  (`SourceEntry.graphSources`).  A plan checked with some is proved by
  `checkTree_sound`, which takes their certificates. -/
  graphSources : List (GraphSource Sig) := []
  /-- The order in which the search takes its moves (`Refutation.Heuristic`), the search's own by
  default.  No checker reads it, and the completeness statements hold whatever it is
  (`Search.SearchReachable`). -/
  heuristic : Heuristic Sig := .searchOrder
  /-- The formulas of the context the search starts from that are the induction hypotheses of a
  step case (`certify by_induction`, `Induction.hypothesesIn`), none otherwise.  The search
  records what their instances add, and a heuristic sees which moves work on it
  (`Candidate.hypothesis`).  No checker reads it. -/
  hypotheses : List (NNFFormula Sig) := []
  /-- The search settles the plan it hands up from a step: it leaves out the steps of a chain of
  one-case steps that the plan below the chain does not need (`Search.settleChain`), and reads
  the closer of each leaf for that (`Search.FoundPlan.withHints`).  No checker reads it, and a
  plan settling leaves is one the search keeps either way; `false` hands up the plan as the
  search found it, every step kept, for measurements (`tamalean.check`). -/
  settle : Bool := true
  /-- The search explores the later cases of a step as a task of Lean's thread pool while it
  explores the first, where this is more than `1` (`Search.goUntilTreeCases`); `1` explores them
  one after another.  The plan and the leaves are the same either way: a case's search does not
  depend on another's, but for the budget of open leaves, and the later cases' result is taken
  only where the case before them left the budget as it found it.  No checker reads it
  (`tamalean.searchThreads`). -/
  searchThreads : Nat := 1
  /-- The search starts tasks only at the cases of a step taken at most this many steps that cost
  fuel below the root (`Memo.depth`), so that each task has a subtree of some size
  (`tamalean.searchTaskDepth`).  No checker reads it. -/
  searchTaskDepth : Nat := 12

/-- The same data without the forbidden patterns: what the plan search checks with, which closes
its leaves by the checker's own closer and never by a pattern. -/
@[no_expose] def CriteriaData.withoutPatterns (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with patterns := [] }

/-- The same data without `eagerSubstitution`: the search that restates observations along an
equation instead of substituting definitions, for measurements (`tamalean.certifySubstitution`). -/
def CriteriaData.withoutEagerSubstitution (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with eagerSubstitution := false }

/-- The same data without `settle`: the search that hands up the plan as it found it, every step
kept, for measurements (`tamalean.check`). -/
def CriteriaData.withoutSettling (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with settle := false }

/-- The same data with the search's cases explored on `n` threads and tasks started down to the
depth `d` (`searchThreads`, `searchTaskDepth`), for `tamalean.searchThreads`. -/
def CriteriaData.withSearchThreads (D : CriteriaData Sig) (n d : Nat) : CriteriaData Sig :=
  { D with searchThreads := n, searchTaskDepth := d }

/-- The same data with the heuristic `h`: what the search runs with under `certify … ranked_by h`,
or a model's `DefaultHeuristic`. -/
def CriteriaData.withHeuristic (D : CriteriaData Sig) (h : Heuristic Sig) : CriteriaData Sig :=
  { D with heuristic := h }

/-- The same data with the induction hypotheses `H`: what the search for a step case runs with. -/
def CriteriaData.withHypotheses (D : CriteriaData Sig) (H : List (NNFFormula Sig)) :
    CriteriaData Sig :=
  { D with hypotheses := H }

/-- The same data with the graph sources `S`: what a plan that uses them is checked with. -/
def CriteriaData.withGraphSources (D : CriteriaData Sig) (S : List (GraphSource Sig)) :
    CriteriaData Sig :=
  { D with graphSources := S }

/-! ## Reading a context after its definitions

The checker keeps the equations of a context and does not substitute them, so a context can
record one message under several patterns: `KU(?x)` logged at one slot and `KU(h(?y))` at
another, with `?x = h(?y)` among its equations.  Tamarin substitutes the equations it has solved
before its simplifier compares anything (`substSystem`, `Theory/Constraint/Solver/Simplify.hs`).
A reduction below therefore takes the `KU` and the `KD` it is about as the context records them
when it has them under the reduction's own pattern, and otherwise compares the patterns after
the context's definitions are substituted (`ctxDefs`, `resolveN`), which every realization of
the context satisfies (`resolveN_sound`).  The definitions are computed in the second case
only, and once.

Each reduction below reads the context's expansion (`Ctx.expand`), so that a step a node records
is read with what stands next to the node: its `KU` actions and its side conditions; a step's
premises, in the state before it, and its conclusions are its node's (`Ctx.hasPremise`,
`Ctx.hasConclusion`), whatever its rule, as Tamarin reads them off the node's rule instance.  The
case it adds extends the context itself.  On a context without nodes the expansion is the
context. -/

/-- The context logs at `#j` the `KU` of a pattern that `res` takes to `t`. -/
def logsKUAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (j : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.action (.KU a) s)) => decide (s = j) && decide (res a = t)
    | _ => false

/-- The context has at `#i` a step that concludes `KD` of a pattern that `res` takes to `t`: a
node at `#i` has it as a conclusion, whatever its rule. -/
def concludesKDAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .node s n => decide (s = i) && n.conclusions.any fun F => match F with
        | .KD a => decide (res a = t)
        | _ => false
    | _ => false

/-- The context has in the state at `#i` the `KD` of a pattern that `res` takes to `t`: a node at
`#i` has it as a premise. -/
def holdsKDAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .node s n => decide (s = i) && n.premises.any fun F => match F with
        | .KD a => decide (res a = t)
        | _ => false
    | _ => false

/-! ## Eager splitting of transparent constructor applications -/

/-- The constraints eager splitting adds for the arguments `as` of a `KU` logged at `#j`, the
first of them numbered `k`: `KU aₘ` logged at the fresh slot `#(c + k + m)`, before `#j`. -/
def kuImplicitAdded (c : Nat) (j : TimeMetaId) : Nat → List Sig.GTermPattern → Ctx Sig
  | _, [] => []
  | k, a :: as => Constraint.observed (.KU a) ⟨c + k⟩ :: Constraint.ltIdx ⟨c + k⟩ j ::
      kuImplicitAdded c j (k + 1) as

/-- **The `kuImplicit t j` reduction**: the context's logged `KU (f(a₁, …, aₙ))` at `#j`, for a
head `f` of arity `n` the evidence `transparent` names and at which the registry's normalizer is
argument-wise, had each `KU aₖ` logged at a fresh slot before `#j`: one branch, which adds
`[KU aₖ @ #(c+k), #(c+k) < #j]ₖ`.  The logging is of `f(a₁, …, aₙ)` as recorded, or of a pattern
that is it after the context's definitions (`KU(?x)` with `?x = f(a₁, …, aₙ)` among the
equations).  Tamarin's `insertAction` (`requiresKU`, `Theory/Constraint/Solver/Reduction.hs`). -/
def checkKuImplicitReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (transparent : List (Sig.FunSym × Nat)) (next : Supply) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (j : TimeMetaId) : Option (List (Supply × Ctx Sig)) :=
  match t with
  | .func f as =>
      if transparent.any (fun p => p.1 == f && p.2 == as.length) && registry.theory.argwise f &&
          (ctx.expand.contains (Constraint.observed (.KU (.func f as)) j) ||
            (let defs := ctxDefs registry.theory ctx.expand
              let res := resolveN defs (defs.length + 1)
              logsKUAfter res ctx.expand (res (.func f as)) j)) then
        some [next.case registry.theory (kuImplicitAdded next.slot j 0 as) ctx]
      else none
  | _ => none

/-! ## Eager splitting of a union

Tamarin's `insertAction` splits the `KU` action of a union as it splits a pair's: the `KU` of
every argument of the flattened union is logged at an earlier node (`requiresKU`), and the
union's own `KU` is never solved as a goal (`openGoals`).  On the traces where the elements of a
union are known before it (`ElementsFirst`, the redundancy criterion for unions) that is sound
for every argument that is an *element*, a term that is no union itself.

A union is associative and commutative, so the elements of an instance are not the two arguments
of the pattern: they are the elements of the normal forms of the pattern's parts under nested
unions (`unionPatternParts`).  The reduction adds the `KU` of each part that denotes an element
under every valuation (`elementPattern`).  A message variable without a sort may stand for a
union, whose own `KU` need not be logged, so it is no such part:
`KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j & j < i` is false over the non-redundant traces, as its instance
at `x = 'x' ++ 'y'`, `y = 'z'` is (`Tamalean/Test/Redundancy/UnionElements.lean`). -/

/-- `t` is an application of the union symbol `u` to two arguments. -/
def isUnion (u : Sig.FunSym) : Sig.GTerm → Bool
  | .func f [_, _] => decide (f = u)
  | _ => false

/-- **The elements of the union `t`**: its flattened arguments at `u` (`AC.bag`), when `t` is an
application of `u`; none for any other term.  For a normal form these are the elements of the
multiset, none of them a union. -/
def unionElements (u : Sig.FunSym) (t : Sig.GTerm) : List Sig.GTerm :=
  if isUnion u t then AC.bag u t else []

/-- The parts of a pattern under nested applications of the union symbol `u`, on both sides: the
elements of an instance's normal form are the elements of the normal forms of its parts. -/
def unionPatternParts (u : Sig.FunSym) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] =>
      if f = u then unionPatternParts u a ++ unionPatternParts u b else [.func f [a, b]]
  | p => [p]

/-- **The pattern denotes an element**: under every valuation that realizes the context `ctx`
its normal form is no application of `u`.  That holds of a term the context gives a sort (a
fresh name or a public name), of a name, and of an application of another symbol at which the
normalizer is argument-wise.  A metavariable without a sort may stand for a union. -/
def elementPattern (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (u : Sig.FunSym) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : Bool :=
  ctx.contains (.termCondition (.isFresh p)) || ctx.contains (.termCondition (.isConst p)) ||
    match p with
    | .func f _ => decide (f ≠ u) && registry.theory.argwise f
    | .fresh _ | .const _ => true
    | .metaVar _ => false

/-- **The `kuImplicit t j` reduction at a union**: the context's logged `KU (u(a, b))` at `#j`,
for a union symbol `u` the evidence `unions` names, had the `KU` of each of its parts that
denotes an element logged at a fresh slot before `#j`: one branch, which adds
`[KU pₖ @ #(c+k), #(c+k) < #j]ₖ`.  The logging is of `u(a, b)` as recorded, or of a pattern that
is it after the context's definitions (`KU(?x)` with `?x = u(a, b)` among the equations, or
`KU(u(?x, b))` with `?x = a`), as for a transparent application.  Tamarin's `insertAction` at a
union. -/
def checkKuUnionReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (unions : List Sig.FunSym)
    (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  match t with
  | .func u [a, b] =>
      if unions.contains u &&
          (ctx.expand.contains (Constraint.observed (.KU (.func u [a, b])) j) ||
            (let defs := ctxDefs registry.theory ctx.expand
              let res := resolveN defs (defs.length + 1)
              logsKUAfter res ctx.expand (res (.func u [a, b])) j)) then
        some [next.case registry.theory (kuImplicitAdded next.slot j 0
          ((unionPatternParts u (.func u [a, b])).filter
            (elementPattern registry u ctx.expand))) ctx]
      else none
  | _ => none

/-! ## The chain step at a union: one element out

Tamarin extends a chain from the `KD` of a union `a₁ ++ … ++ aₙ` by one instance of the union
deconstruction per flattened argument, `[KD(a₁ ++ … ++ aₙ)] --> [KD(aₖ)]` (`solveChain`,
`mkDUnionRule args`, `lib/theory/src/Theory/Constraint/Solver/Goals.hs`:306-318).  Tamalean's
union deconstruction (`AttackerRules.kdUnionRule`) concludes any part of a union, and the chain
step over every trace (`chainStepAtBranches`) has one case for it, whose premise `x₀ ++ x₁` is
equated with the chain's start as a whole: it stands for every split of the union.  On the traces
where the union deconstruction concludes an element (*one element out*, `OneElementOut`, which the
evidence of a union symbol certifies), the step at the union deconstruction of a union symbol the
evidence names has one case per part `p` of the start under its nested unions
(`unionPatternParts`):

* where `p` denotes an element (`elementPattern`), the step concludes `p`;
* where `p` may be a union (a message variable without a sort), two cases: the step concludes
  `p`, an element then, or an element `x₀` of it, `p = x₀ ++ x₂`.

In each case the step's second part `x₁` is the rest of the start, the union of its other parts,
so that the step reads the start, as Tamarin's `[KD(a₁ ++ … ++ aₙ)] --> [KD(aₖ)]` does.  Tamarin
counts a message variable among the flattened arguments as an element (`LIMITATIONS.md`, §3); the
second case is the variable made explicit.  A part is concluded whole only where the
start has two parts at least: the premise of the union deconstruction is a union, and an element
is none.  Each case is a unification of the rule's premise `x₀ ++ x₁` with the start
(`takeOutUnifiers`), so it has the form of every case of a chain step that goes into a step
(`chainLinkCase`): the edge into the step, its node, the equations, and the chain from its
conclusion. -/

/-- **The union symbol of `unions` whose union deconstruction the rule is**, if any. -/
def unionDeconstructionOf? (unions : List Sig.FunSym) (lr : GLawfulProtocolRule Sig) :
    Option Sig.FunSym :=
  unions.find? fun u => decide (lr.rule = AttackerRules.kdUnionRule Sig u)

/-- **The union of the patterns `ps`**, `p₁ ++ (p₂ ++ (… ++ pₙ))`, and the one pattern of a list
of one. -/
def unionOfParts (u : Sig.FunSym) : List Sig.GTermPattern → Sig.GTermPattern
  | [] => .func u []
  | [p] => p
  | p :: q :: ps => .func u [p, unionOfParts u (q :: ps)]

/-- **The ways the union deconstruction at `u` takes one element out of the start `w`**, as
unifications of its premise `x₀ ++ x₁` with `w`, each with `x₁` the rest of the start, so that the
premise is the start's union of parts again, and with the premise's equation with `w` kept; for
each part `p` of `w` (`unionPatternParts`):

* `x₀` bound to `p`, where `w` has two parts at least;
* where `p` may be a union (no `elementPattern`): `x₀` new, with `p = x₀ ++ x₂` for a new `x₂`,
  and `x₁` the union of `x₂` and the other parts.  Where `p` is `w` itself, the premise's equation
  with `w` says it already.  A part with a metavariable at or above `bound` (the supply's, above
  every metavariable of a context it bounds) is not equated with `x₀ ++ x₂`, whose `x₂` would not
  be new to it.

The rest of the start is in the context's names (a binding is not renamed): `x₂` is the
metavariable `bound + 2`, as the case's renaming of the rule's parameters above the supply names
it (`Bindings.toSubstOffset`). -/
def takeOutUnifiers (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (u : Sig.FunSym) (ctx : Ctx Sig) (bound : Nat)
    (w : Sig.GTermPattern) : List (Unified Sig) :=
  let premise : Sig.GTermPattern := .func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩]
  let parts := unionPatternParts u w
  parts.flatMap fun p =>
    (if 2 ≤ parts.length then
      [([(⟨0⟩, p), (⟨1⟩, unionOfParts u (parts.erase p))], [(premise, w)])] else []) ++
    (if elementPattern registry u ctx p then []
      else if p ≠ w ∧ p.metas.all (·.val < bound) then
        [([(⟨1⟩, unionOfParts u (.metaVar ⟨bound + 2⟩ :: parts.erase p))],
          [(.func u [.metaVar ⟨0⟩, .metaVar ⟨2⟩], p), (premise, w)])]
      else [([], [(premise, w)])])

/-- **The cases of a chain's first link into a step of the rule `lr`**, from the chain's start
`w` after the context's definitions, over the traces the criteria keep: at the union
deconstruction of a union symbol of `unions`, one case per way it takes an element out of `w`
(`takeOutUnifiers`); at any other deconstruction rule, the cases of `chainStepAtBranches`, one per
`KD` premise whose unification with `w` the theory does not rule out. -/
def chainLinkCasesR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (unions : List Sig.FunSym) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) (w : Sig.GTermPattern) (lr : GLawfulProtocolRule Sig) :
    List (Supply × Ctx Sig) :=
  match unionDeconstructionOf? unions lr with
  | some u =>
      if registry.theory.clashTerm (.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) w then []
      else (takeOutUnifiers registry u ctx.expand next.term w).map
        (chainLinkCase registry next ctx s k t l lr 0)
  | none =>
      if lr.rule.isDeconstruction then
        lr.rule.premises.zipIdx.filterMap fun (P, kd) =>
          match P with
          | .KD carrier =>
              if registry.theory.clashTerm carrier w then none
              else (unifyTerm registry.theory (sortedParams lr) carrier w ([], [])).map
                (chainLinkCase registry next ctx s k t l lr kd)
          | _ => none
      else []

/-- **The cases of one link of a chain over the traces the criteria keep**: those of
`chainStepAtBranches`, the chain's end and a step of each deconstruction rule, but at the union
deconstruction of a union symbol of `unions`, whose cases take one element out of the start
(`chainLinkCasesR`).  With no union symbol they are `chainStepAtBranches`' cases
(`chainStepAtBranchesR_nil`). -/
def chainStepAtBranchesR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (unions : List Sig.FunSym) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) (a b : Sig.GTermPattern) : List (Supply × Ctx Sig) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  (match unifyParts registry.theory (res a) (res b) with
    | some eqs =>
        [next.case registry.theory
          (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
    | none => []) ++
  registry.rules.flatMap (chainLinkCasesR registry unions next ctx s k t l (res a))

/-- **The `chainStep s k t l` reduction over the traces the criteria keep**, for the union symbols
`unions` of their evidence: `checkChainStepAtReduction` with the cases `chainStepAtBranchesR`, in
which the step at a union takes one element out, as Tamarin's chain step at a union does. -/
def checkChainStepR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (unions : List Sig.FunSym) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat)
    (t : TimeMetaId) (l : Nat) : Option (List (Supply × Ctx Sig)) :=
  if ctx.contains (.chain s k t l) then
    match ((nodesAt ctx s).head?).bind (·.conclusionN? registry.theory k),
        ((nodesAt ctx t).head?).bind (·.premiseN? registry.theory l) with
    | some (.KD a), some (.KD b) =>
        some (chainStepAtBranchesR registry unions next ctx s k t l a b)
    | _, _ => none
  else none

/-- **With no union symbol the chain step is the plain one.** -/
theorem chainStepAtBranchesR_nil (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
    (a b : Sig.GTermPattern) :
    chainStepAtBranchesR registry [] next ctx s k t l a b =
      chainStepAtBranches registry next ctx s k t l a b := rfl

theorem checkChainStepR_nil (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    checkChainStepR registry [] next ctx s k t l =
      checkChainStepAtReduction registry next ctx s k t l := rfl

/-- **The ways one element comes out**: for a part `p` of the start, `x₀` bound to `p` and `x₁` to
the other parts; or `x₁` bound to `x₂` and the other parts, with `p = x₀ ++ x₂`; or nothing but
the premise's equation with the start, which every way keeps. -/
theorem mem_takeOutUnifiers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym} {ctx : Ctx Sig}
    {bound : Nat} {w : Sig.GTermPattern} {f : Unified Sig}
    (h : f ∈ takeOutUnifiers registry u ctx bound w) :
    ∃ p ∈ unionPatternParts u w,
      (2 ≤ (unionPatternParts u w).length ∧
        f = ([(⟨0⟩, p), (⟨1⟩, unionOfParts u ((unionPatternParts u w).erase p))],
          [(.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)])) ∨
      f = ([(⟨1⟩, unionOfParts u (.metaVar ⟨bound + 2⟩ :: (unionPatternParts u w).erase p))],
        [(.func u [.metaVar ⟨0⟩, .metaVar ⟨2⟩], p), (.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)]) ∨
      f = ([], [(.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w)]) := by
  unfold takeOutUnifiers at h
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
  refine ⟨p, hp, ?_⟩
  rcases List.mem_append.mp h with h | h
  · split at h
    · rename_i h2
      exact .inl ⟨h2, List.mem_singleton.mp h⟩
    · cases h
  · split at h
    · cases h
    · split at h
      · exact .inr (.inl (List.mem_singleton.mp h))
      · exact .inr (.inr (List.mem_singleton.mp h))

/-- Every way keeps the equation of the union deconstruction's premise with the start. -/
theorem premise_mem_of_mem_takeOutUnifiers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {u : Sig.FunSym}
    {ctx : Ctx Sig} {bound : Nat} {w : Sig.GTermPattern} {f : Unified Sig}
    (h : f ∈ takeOutUnifiers registry u ctx bound w) :
    (.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩], w) ∈ f.2 := by
  obtain ⟨p, -, ⟨-, rfl⟩ | rfl | rfl⟩ := mem_takeOutUnifiers h <;> simp

/-- The union deconstruction is a deconstruction rule. -/
theorem kdUnionRule_isDeconstruction (u : Sig.FunSym) :
    (AttackerRules.kdUnionRule Sig u).isDeconstruction = true := by
  simp [GProtocolRule.isDeconstruction, DeconstructionFirst.destruction?,
    AttackerRules.kdUnionRule, DeconstructionFirst.kdArg?, DeconstructionFirst.kuArg?]

theorem unionDeconstructionOf?_some {unions : List Sig.FunSym} {lr : GLawfulProtocolRule Sig}
    {u : Sig.FunSym} (h : unionDeconstructionOf? unions lr = some u) :
    u ∈ unions ∧ lr.rule = AttackerRules.kdUnionRule Sig u := by
  unfold unionDeconstructionOf? at h
  have hf := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hf⟩

/-- **What a case of the chain step over non-redundant traces is**: the chain's end, with the
equations between the parts of its two `KD`s, or a case into a step of a deconstruction rule of
the registry at a `KD` premise of it (`chainLinkCase`), whose premise the theory does not tell apart
from the chain's start after the context's definitions, and whose unification with it is the plain
checker's (`unifyTerm`) or, at the union deconstruction of a union symbol of `unions`, one that
takes an element out (`takeOutUnifiers`). -/
theorem mem_chainStepAtBranchesR {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {unions : List Sig.FunSym} {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {a b : Sig.GTermPattern} {c : Supply × Ctx Sig}
    (hc : c ∈ chainStepAtBranchesR registry unions next ctx s k t l a b) :
    (∃ eqs, unifyParts registry.theory
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a)
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b) =
          some eqs ∧
        c = next.case registry.theory
          (Constraint.edge s k t l :: eqs.map (fun e => Constraint.eqTerm e.1 e.2)) ctx) ∨
    ∃ lr ∈ registry.rules, ∃ (kd : Nat) (carrier : Sig.GTermPattern) (found : Unified Sig),
      lr.rule.isDeconstruction = true ∧ lr.rule.premises[kd]? = some (.KD carrier) ∧
      registry.theory.clashTerm carrier
        (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a) =
          false ∧
      (unifyTerm registry.theory (sortedParams lr) carrier
          (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a)
          ([], []) = some found ∨
        ∃ u, lr.rule = AttackerRules.kdUnionRule Sig u ∧
          carrier = .func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩] ∧
          found ∈ takeOutUnifiers registry u ctx.expand next.term
            (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
              a)) ∧
      c = chainLinkCase registry next ctx s k t l lr kd found := by
  unfold chainStepAtBranchesR at hc
  rcases List.mem_append.mp hc with hc | hc
  · left
    split at hc
    · rename_i eqs heqs
      exact ⟨eqs, heqs, List.mem_singleton.mp hc⟩
    · cases hc
  · right
    obtain ⟨lr, hlr, hc⟩ := List.mem_flatMap.mp hc
    unfold chainLinkCasesR at hc
    split at hc
    · rename_i u hU
      have hrule := (unionDeconstructionOf?_some hU).2
      split at hc
      · cases hc
      · rename_i hno
        obtain ⟨found, hf, rfl⟩ := List.mem_map.mp hc
        refine ⟨lr, hlr, 0, _, found, by rw [hrule]; exact kdUnionRule_isDeconstruction u,
          by rw [hrule]; rfl, by simpa using hno, .inr ⟨u, hrule, rfl, hf⟩, rfl⟩
    · split at hc
      · rename_i hdec
        obtain ⟨⟨P, kd⟩, hPkd, hP⟩ := List.mem_filterMap.mp hc
        dsimp only at hP
        split at hP
        · rename_i carrier
          split at hP
          · cases hP
          · rename_i hno
            obtain ⟨found, hfound, rfl⟩ := Option.map_eq_some_iff.mp hP
            exact ⟨lr, hlr, kd, carrier, found, hdec, List.mk_mem_zipIdx_iff_getElem?.mp hPkd,
              by simpa using hno, .inl hfound, rfl⟩
        · cases hP
      · cases hc

/-! ## Eager splitting of a product or an inverse

Tamarin's `insertAction` splits the `KU` action of a product into the `KU` of its factors, and
that of an inverse into the `KU` of its argument; neither is ever solved as a goal (`openGoals`),
and no `coerce` concludes one (`illegalCoerce`).  On the traces where the atoms of a product or an
inverse are known before it (`GroupSplit.criterion`, the product split), that is sound for every
atom that survives in the term's normal form.  A pattern stands for the normal forms of its
instances, in which written atoms may cancel; the reduction adds the `KU` of the atoms that
survive in every instance that realizes the context (`splitPatternAtoms`), and none where it can
not tell. -/

/-- **The `kuImplicit t j` reduction at a product or an inverse**: the context's logged `KU t` at
`#j`, for `t` headed by a group the evidence names (`splitGroups`), under a carrier that records
groups, had the `KU` of each atom of `t` that survives in every instance (`splitPatternAtoms`)
logged at a fresh slot before `#j`: one branch, which adds `[KU uₖ @ #(c+k), #(c+k) < #j]ₖ`.  The
logging is of `t` as recorded, or of a pattern that is it after the context's definitions.
Tamarin's `insertAction` at a product and at an inverse. -/
def checkKuGroupReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (groups : List (SymbolGroup Sig.toGTermSignature)) (next : Supply) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (j : TimeMetaId) : Option (List (Supply × Ctx Sig)) :=
  if registry.theory.groups.isEmpty then none else
  match groups.find? (groupHeadedP · t) with
  | none => none
  | some G =>
      if ctx.expand.contains (Constraint.observed (.KU t) j) ||
          (let defs := ctxDefs registry.theory ctx.expand
            let res := resolveN defs (defs.length + 1)
            logsKUAfter res ctx.expand (res t) j) then
        match splitPatternAtoms registry G ctx t with
        | [] => none
        | atoms => some [next.case registry.theory (kuImplicitAdded next.slot j 0 atoms) ctx]
      else none

/-! ## The merges of repeated knowledge

Tamarin's simplifier identifies two nodes with a `KU` action of one term, and two nodes with a
`KD` conclusion of one term (`enforceNodeUniqueness`, `Theory/Constraint/Solver/Simplify.hs`, the
constraint rules N5↑ and N5↓): on the traces where the attacker derives each piece of knowledge
once, they are one step.  Here the merge adds the equality of the two slots, which the closers and
the ordering reasoning read (`before` follows it). -/

/-- **The `kuUnique t i j` reduction**, when `enabled`: the context's `KU t` logged at `#i` and at
`#j`, two distinct slots, was logged by one step: one branch, which adds `#i = #j`.  The two
loggings are of `t` as recorded, or of patterns that are `t` after the context's definitions, read
in normal form (`resolveNorm`). -/
def checkKuUniqueReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (enabled : Bool) (next : Supply)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if enabled && decide (i ≠ j) &&
      ((ctx.expand.contains (Constraint.observed (.KU t) i)
          && ctx.expand.contains (Constraint.observed (.KU t) j)) ||
        (let defs := ctxDefs registry.theory ctx.expand
          let res := resolveNorm registry.theory defs
          logsKUAfter res ctx.expand (res t) i && logsKUAfter res ctx.expand (res t) j)) then
    some [next.case registry.theory [Constraint.eqIdx i j] ctx]
  else none

/-- **The `kdUnique t i j` reduction**, when `enabled`: the steps at `#i` and at `#j`, two distinct
slots, both conclude `KD t`, so they are one step: one branch, which adds `#i = #j`.  The two
conclusions are of `t` as recorded, or of patterns that are `t` after the context's
definitions, read in normal form (`resolveNorm`). -/
def checkKdUniqueReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (enabled : Bool) (next : Supply)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if enabled && decide (i ≠ j) &&
      ((ctx.hasConclusion (.KD t) i && ctx.hasConclusion (.KD t) j) ||
        (let defs := ctxDefs registry.theory ctx.expand
          let res := resolveNorm registry.theory defs
          concludesKDAfter res ctx (res t) i && concludesKDAfter res ctx (res t) j)) then
    some [next.case registry.theory [Constraint.eqIdx i j] ctx]
  else none

/-! ## Deconstruction before construction

Tamarin's simplifier orders a node concluding `KD m` before a node with the action `KU m`
(`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs`, the constraint rule N6): on the
traces where the attacker deconstructs a message before he constructs it, that is the order they
come in.  The reduction adds it from a conclusion `KD t` of a node (as `#i < #j`).  When `t` is an
application of a symbol the normalizer keeps argument-wise and not of a transparent head of the
evidence, it adds that the step at `#j` is a `coerce`, which solves the `KU`; so it does from
`KD t` in the state at a slot, and then that `coerce` is all it adds: its premise is `KD t` in the
state at `#j`.  Tamarin solves a `KU` by `coerce` by adding the node
`[KD(t)] --[KU(t)]-> [KU(t)]`, whose premise `KD(t)` becomes a goal, and has no fact in a state
that no step takes. -/

/-- `t` is an application whose every instance is an application of the same symbol, with the
same number of arguments, which is not one of the heads `heads`. -/
def nonTransparentHead (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (Sig.FunSym × Nat)) :
    Sig.GTermPattern → Bool
  | .func f ps => registry.theory.argwise f && !heads.contains (f, ps.length)
  | _ => false

/-- The constraint that the step at `#j` is a `coerce` of `t`, as a node, when `t` is no
transparent application. -/
def coerceAtSlot (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : Ctx Sig :=
  if nonTransparentHead registry heads t then
    [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t)]
  else []

/-- `kdBeforeKu t i j` for a `KU` the context's expansion logs at `#j` and a `KD` a node at `#i`
concludes, under patterns that are `t` after its definitions, the `KD` read in normal form
(`resolveNorm`), the `KU` as the definitions leave it, since the case adds the `coerce` of `t`.  A
`KD` in a state gives the case only for a term of a `coerce` (`nonTransparentHead`): the `coerce`
at `#j`. -/
def kdBeforeKuAfter (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (Sig.FunSym × Nat))
    (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  let defs := ctxDefs registry.theory ctx.expand
  let res := resolveN defs (defs.length + 1)
  let resN := resolveNorm registry.theory defs
  if logsKUAfter res ctx.expand (res t) j then
    if concludesKDAfter resN ctx (resN t) i then
      some [next.case registry.theory (Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ctx]
    else if nonTransparentHead registry heads t && holdsKDAfter resN ctx (resN t) i then
      some [next.case registry.theory (coerceAtSlot registry heads t j) ctx]
    else none
  else none

/-- **The `kdBeforeKu t i j` reduction**, when `enabled`: the context's `KU t` logged at `#j`
comes after the `KD t` concluded at `#i` (`#i < #j`), and the step at `#j` is a `coerce` when `t`
is no transparent application; or, for a `KD t` in the state at `#i` and `t` an application of a
non-transparent head (`nonTransparentHead`), the step at `#j` is a `coerce`, whose premise is
`KD t` in the state at `#j`.  The `KU` and the `KD` are of `t` as recorded, or of patterns that are
`t` after the context's definitions (`kdBeforeKuAfter`). -/
def checkKdBeforeKuReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (enabled : Bool)
    (heads : List (Sig.FunSym × Nat)) (next : Supply) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (i j : TimeMetaId) : Option (List (Supply × Ctx Sig)) :=
  if enabled then
    if ctx.expand.contains (Constraint.observed (.KU t) j) then
      if ctx.hasConclusion (.KD t) i then
        some [next.case registry.theory
          (Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ctx]
      else if nonTransparentHead registry heads t && ctx.hasPremise (.KD t) i then
        some [next.case registry.theory (coerceAtSlot registry heads t j) ctx]
      else kdBeforeKuAfter registry heads next ctx t i j
    else kdBeforeKuAfter registry heads next ctx t i j
  else none

/-! ## Construction nodes in normal form

Tamarin instantiates the attacker's construction rules in normal form only (its normal-form
condition N1): a `c_exp` node concludes an exponentiation that nothing rewrites, and a `c_mult`
node a product that nothing rewrites modulo AC.  Here a node of `ku_g` stands for a step whose
valuation applies `g` to normal forms, and the step concludes the normal form of that application,
which need not be an application of `g` (`exp(b, one)` is `b`).  On the traces normal deduction
keeps, a construction at `exp` or `inv` is its own normal form, and one at `mult` is its own
normal form up to the arrangement of its factors (`NormalApplication`): the normalizer sorts the
factors of the product.  The reduction says so of a node, as a normal-form condition the closers
read (`irreducibleHead`): strict at the symbols of the first kind, up to the arrangement of AC
factors at those of the second (`Constraint.irreducibleAC`). -/

/-- **The symbol among `syms` whose construction rule (`ku_g`) the rule is.** -/
def constructionSymbol? (syms : List Sig.FunSym) (r : GProtocolRule Sig) : Option Sig.FunSym :=
  match r.conclusions with
  | [.KU (.func g _)] =>
      if syms.contains g && decide (r = AttackerRules.kuApplyRule Sig g) then some g else none
  | _ => none

/-- The argument patterns of a node of `ku_g`: its parameters `0, …, n − 1`. -/
def constructionArgPats (n : Node Sig) (g : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity g)).map fun k => n.σ ⟨k⟩

/-- **The normal-form condition a construction node's conclusion gets**, for the symbols `syms`
whose constructions are their own normal forms and `symsAC` whose constructions are their own
normal forms up to the arrangement of AC factors: `irreducible (g(args))` at a symbol of the
first list, `irreducibleAC (g(args))` at one of the second only. -/
def constructionCondition (syms : List Sig.FunSym) (g : Sig.FunSym)
    (args : List Sig.GTermPattern) : Constraint Sig :=
  if syms.contains g then .irreducible (.func g args) else .irreducibleAC (.func g args)

/-- **The normal-form condition of a construction node at `s`**: for the first node the context
records at `s` that is of the construction rule of a symbol `g` among `syms` or `symsAC`, with
argument patterns `args` whose instances are normal forms under normal values (`evalNormal`),
the condition its conclusion gets (`constructionCondition`): `irreducible (g(args))` where `g` is
among `syms`, and `irreducibleAC (g(args))` where it is among `symsAC` only. -/
@[nospecialize] def constructionNormalAt? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (syms symsAC : List Sig.FunSym)
    (ctx : Ctx Sig) (s : TimeMetaId) : Option (Constraint Sig) :=
  ctx.findSome? fun c => match c with
    | .node t n =>
        if t = s then
          match constructionSymbol? (syms ++ symsAC) n.rule.rule with
          | some g =>
              if (constructionArgPats n g).all (evalNormal registry.theory) then
                some (constructionCondition syms g (constructionArgPats n g))
              else none
          | none => none
        else none
    | _ => none

/-- **The `constructionNormal s` reduction**, for the symbols `syms` and `symsAC` the evidence
names, over a carrier with a table of variants or a recorded group (Diffie–Hellman's, xor's):
the node of `ku_g` the context records at `s` concludes an irreducible application of `g`, or one
up to the arrangement of AC factors (`constructionNormalAt?`): one case, which adds that
condition.  A carrier with neither has no normal-form condition in any context
(`NormalConditions.noNormalForm`), and this keeps it so.  The gate is the scope's, not
soundness's: the case holds on the traces the evidence's certificate covers, whatever the carrier
(`constructionNormal_extends`). -/
def checkConstructionNormalReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (syms symsAC : List Sig.FunSym) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if registry.theory.variants.isEmpty && registry.theory.groups.isEmpty then none else
  (constructionNormalAt? registry syms symsAC ctx s).map fun c =>
    [next.case registry.theory [c] ctx]

/-! ## A construction node inserted with its normal-form condition

Tamarin keeps every term of a constraint system in normal form (its normal-form condition N1): a
node it inserts is a rule instance in normal form, and a unifier that would make a node's term
reducible is dropped at once (`substCreatesNonNormalTerms`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`, in `solveTermEqs`,
`lib/theory/src/Theory/Constraint/Solver/Reduction.hs:741`), as is a system with such a term
(`NonNormalTerms`, `Contradictions.hs:100`).  Here a node's normal-form condition is a constraint
the closers read after the context's definitions (`irreducibleClash`), so it must be there before
a substitution rewrites the node's arguments: afterwards the arguments are no longer normal under
normal values (`evalNormal`), and `constructionNormal` no longer applies.  So the reductions over
non-redundant traces that insert a node for a goal, `solveAction` and `solvePremise`, add the
condition in the same case, as Tamarin's node has it from its insertion: where the first node a
case records at the step's slot is of the construction rule of a symbol the criteria's data name
(`CriteriaData.constructionNormal`) that heads a normal-form pattern of one of the carrier's
tables (`GTheory.tableNormalHeadB`: Diffie–Hellman's `exp`), the case gets the condition
`constructionNormal` adds there (`withConstructionNormal`).  At the other symbols the data name
(`inv`, and the products up to the arrangement of their factors) a condition is outside what the
statements about the leaves the search leaves open cover (`SearchReachable.normalOrigins`): there
the search marks a node only in a plan that closes the leaf (`constructionNormalCandidates`). -/

/-- **The symbol heads a normal-form pattern of a case of one of the carrier's tables**:
Diffie–Hellman's `exp`, whose cases say that `exp(?0, ?1)` is irreducible. -/
def _root_.Tamalean.Engine.GTheory.tableNormalHeadB (T : GTheory Sig) (f : Sig.FunSym) : Bool :=
  T.variants.any fun V => V.cases.any fun c => c.normal.any fun p => match p with
    | .func g _ => decide (g = f)
    | _ => false

/-- **The first node the context records at `s`**: where a reduction inserts a node, the node it
inserts, which the case has in front of the context. -/
def firstNodeAt? (ctx : Ctx Sig) (s : TimeMetaId) : Option (Node Sig) :=
  ctx.findSome? fun c => match c with
    | .node t n => if t = s then some n else none
    | _ => none

/-- **The normal-form condition of the node at `s`, where a reduction inserts it**: where the first
node the context records at `s` (`firstNodeAt?`) is of the construction rule of a symbol `g` among
`syms` that heads a normal-form pattern of one of the carrier's tables
(`GTheory.tableNormalHeadB`), with argument patterns whose instances are normal forms under normal
values (`evalNormal`), `irreducible (g(args))`, the condition `constructionNormal` adds there; none
where the context has it already. -/
def insertedCondition? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (syms : List Sig.FunSym) (ctx : Ctx Sig)
    (s : TimeMetaId) : Option (Constraint Sig) :=
  match firstNodeAt? ctx s with
  | some n =>
      match constructionSymbol? syms n.rule.rule with
      | some g =>
          if registry.theory.tableNormalHeadB g
              && (constructionArgPats n g).all (evalNormal registry.theory) then
            if ctx.contains (.irreducible (.func g (constructionArgPats n g))) then none
            else some (.irreducible (.func g (constructionArgPats n g)))
          else none
      | none => none
  | none => none

/-- **A case with the normal-form condition of the node inserted at `s`**: the condition in front
of the case's context, with the case's supply raised above it, as `constructionNormal` adds it
there (`insertedCondition?`); the case as it is where there is none. -/
def withConstructionNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (syms : List Sig.FunSym)
    (s : TimeMetaId) (c : Supply × Ctx Sig) : Supply × Ctx Sig :=
  match insertedCondition? registry syms c.2 s with
  | some d => c.1.case registry.theory [d] c.2
  | none => c

/-! ## The checker -/

/-- One reduction over the traces the criteria keep, with their data `D` and the supply `next`
of the context: eager splitting for the heads and the union symbols it names, the merges and the
ordering it enables, the normal-form condition on the construction nodes of the symbols it names,
the chain step with one element out at the union symbols it names, `solveAction` and
`solvePremise` with the normal-form condition of the construction node they insert at a table's
head (`withConstructionNormal`, at the action's slot and at the slot of the providing step), every
other reduction by `checkReductionFrom`, with the registry's evidence.

**The hook for reductions that need non-redundant traces.**  Such a reduction gets an arm here,
before the fallback.  Its evidence is the criteria's `ReductionEvidence`, which the data carries:
the arm accepts the reduction only for what the evidence covers, and its soundness arm in
`checkReductionFromR_caseExtends` uses the evidence's proof with `hn`. -/
def checkReductionFromR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Reduction Sig → Option (List (Supply × Ctx Sig))
  | .kuImplicit t j =>
      (checkKuImplicitReduction registry D.transparent next ctx t j).orElse fun _ =>
        (checkKuUnionReduction registry D.unions next ctx t j).orElse fun _ =>
          checkKuGroupReduction registry D.splitGroups next ctx t j
  | .kuUnique t i j => checkKuUniqueReduction registry D.kuUnique next ctx t i j
  | .kdUnique t i j => checkKdUniqueReduction registry D.kdUnique next ctx t i j
  | .kdBeforeKu t i j =>
      checkKdBeforeKuReduction registry D.kdBeforeKu D.transparent next ctx t i j
  | .constructionNormal s =>
      checkConstructionNormalReduction registry D.constructionNormal D.constructionNormalAC next
        ctx s
  | .chainStep s k t l => checkChainStepR registry D.unions next ctx s k t l
  | .solveAction s A =>
      (checkReductionFrom registry next ctx (.solveAction s A)).map
        (·.map (withConstructionNormal registry D.constructionNormal s))
  | .solvePremise t l =>
      (checkReductionFrom registry next ctx (.solvePremise t l)).map
        (·.map (withConstructionNormal registry D.constructionNormal ⟨next.slot⟩))
  | r => checkReductionFrom registry next ctx r

/-- **One reduction of a plan over the traces the criteria keep, with graph sources first**:
`solveAction` at a slot without a node takes the cases of the first graph source of the data
that applies at the action (`graphActionCases?`), and `solvePremise` those of the first that
applies at the premise (`graphPremiseCases?`), as Tamarin's `solveWithSource` solves a goal by a
precomputed source before the rules; where none applies, and for every other reduction,
`checkReductionFromR`: the rules.  The plan checker takes it
(`checkLeafPlanFrom`); with no graph source it is `checkReductionFromR`
(`checkReductionFromG_of_nil`). -/
def checkReductionFromG (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Reduction Sig → Option (List (Supply × Ctx Sig))
  | .solveAction s A => (graphActionCases? registry D.graphSources next ctx s A).orElse fun _ =>
      checkReductionFromR registry D next ctx (.solveAction s A)
  | .solvePremise t l => (graphPremiseCases? registry D.graphSources next ctx t l).orElse fun _ =>
      checkReductionFromR registry D next ctx (.solvePremise t l)
  | r => checkReductionFromR registry D next ctx r

/-- **A reduction other than `solveAction` and `solvePremise` reads no graph source.** -/
theorem checkReductionFromG_of_ne {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} (h₁ : ∀ s A, r ≠ .solveAction s A)
    (h₂ : ∀ t l, r ≠ .solvePremise t l) :
    checkReductionFromG registry D next ctx r =
      checkReductionFromR registry D next ctx r := by
  cases r <;> first | rfl | exact absurd rfl (h₁ _ _) | exact absurd rfl (h₂ _ _)

/-- **With no graph source, a plan's reduction is `checkReductionFromR`'s**: what the search
judges its moves with, and what the contexts the checker reaches are stated with
(`Search.Reached`). -/
theorem checkReductionFromG_of_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} (hS : D.graphSources = [])
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) :
    checkReductionFromG registry D next ctx r =
      checkReductionFromR registry D next ctx r := by
  cases r with
  | solveAction s A =>
      show (graphActionCases? registry D.graphSources next ctx s A).orElse _ = _
      rw [hS]; rfl
  | solvePremise t l =>
      show (graphPremiseCases? registry D.graphSources next ctx t l).orElse _ = _
      rw [hS]; rfl
  | _ => rfl

/-- **One reduction over the traces the criteria keep, on a context by itself**:
`checkReductionFromR` from the context's ceilings (`Supply.ofCtx`), the cases without their
supplies.  A plan carries the supply down from its root (`checkLeafPlanFrom`). -/
def checkReductionR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionFromR registry D (Supply.ofCtx ctx) ctx r).map caseCtxs

/-- **One reduction over the traces the criteria keep, with graph sources first, on a context by
itself**: `checkReductionFromG` from the context's ceilings, the cases without their supplies.
What a step tactic computes its cases with, with the registry's graph sources, as `certify`
reads them. -/
def checkReductionG (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionFromG registry D (Supply.ofCtx ctx) ctx r).map caseCtxs

/-- `checkReductionFromR` with the cases the syntactic closer closes removed, on their
expansions and nodes (`Ctx.sourceView`), as `checkReductionPrunedFrom` removes them and the search prunes them
(`Search.prunedCasesR`).  The kernel does not run it. -/
def checkReductionPrunedFromR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFromR registry D next ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.2.sourceView .contra
        registry.theory.constructorStructural))

/-- `checkReductionR` with the cases the syntactic closer closes removed, for a context by
itself: the contexts of `checkReductionPrunedFromR`'s cases, from the context's ceilings. -/
def checkReductionPrunedR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionR registry D ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.sourceView .contra
        registry.theory.constructorStructural))

/-- The leaf closer over the traces the criteria keep, with their data `D`: `checkCloserT`, or
one of the criteria's forbidden patterns.

**The hook for forbidden patterns.**  A criterion that rules out a pattern of steps outright (a
deconstruction of a message without fresh names, say) contributes a decidable check of the context
(`ForbiddenPattern.check`), a disjunct next to `checkCloserT`, with its proof that no
non-redundant trace realizes a context it accepts (`ForbiddenPattern.sound`).  The search judges
leaves closed by it; the kernel runs a pattern only as the reflected closer a leaf's hint names
(`NamedCloser.pattern`).  The leaf closer and a pattern are given the context itself, whose
expansion or whose nodes they read; a pattern is given the context's view too (`LeafView.of`). -/
def checkCloserR (registry : GRuleRegistry Sig) [RegistryCarrier registry] (D : CriteriaData Sig)
    (ctx : Ctx Sig) : Bool :=
  checkCloserT registry ctx .contra || D.patterns.any fun p => p (LeafView.of ctx) ctx

mutual
/-- A plan judgement over non-redundant traces: `checkPlanFrom`, with
`checkReductionPrunedFromR` and `checkCloserR`, as the search's (`Search.planChecksR`). -/
def checkPlanFromR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close .contra => checkCloserR registry D ctx
  | .reduce r cases =>
      match checkReductionPrunedFromR registry D next ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanListFromR registry D ctxs cases
/-- Companion of `checkPlanFromR`, as `checkPlanListFrom` is of `checkPlanFrom`. -/
def checkPlanListFromR (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      checkPlanFromR registry D c.1 c.2 plan && checkPlanListFromR registry D ctxs plans
end

/-- The plan judgement over non-redundant traces on a context by itself: `checkPlanFromR`, from
the context's ceilings. -/
def checkPlanR (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) : Bool :=
  checkPlanFromR registry D (Supply.ofCtx ctx) ctx plan

end Tamalean.Engine.Refutation.Checker
