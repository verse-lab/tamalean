module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Engine.Proof.Checker.Heuristic
public import Tamalean.Engine.Normalized.NodeNormal
public import Tamalean.Engine.Proof.Sources.SourceCases
public import Tamalean.Engine.Proof.Sources.GraphSources
import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.ModuloTheory
public import Tamalean.Engine.Normalized.ConstraintLanguage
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
checks a plan, and its soundness (`checkReductionR_sound`) takes the criteria themselves, with the
hypothesis `hn : R.NonRedundant dt`.

It is `checkReduction` but at the reductions that need non-redundant traces
(`Reduction.needsNonRedundant`).

**The reductions that need non-redundant traces** are fixed reduction kinds, each accepted only
for criteria that have the evidence its soundness needs.  The evidence is the checker's, not the
criteria's (which know no checker): `ReductionEvidence R`, a class indexed by the criteria, which
every criteria have (`ReductionEvidence.none`, enabling nothing) and a model registers for its
own (the frontend does, `Builtin.evidence`, `Builtin.unionEvidence`).  There are five such
reductions, and with the data of no criteria the checker rejects them:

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

namespace Tamalean.Core.Refutation

variable {Sig : GProtocolSignature}

/-- The reduction is one the plain checker rejects and the checker over non-redundant traces
(`checkPlanR`) handles: eager splitting (`kuImplicit`), the merges (`kuUnique`, `kdUnique`),
deconstruction before construction (`kdBeforeKu`) and construction nodes in normal form
(`constructionNormal`), which are sound only on non-redundant traces. -/
def Reduction.needsNonRedundant : Reduction Sig → Bool
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _
  | .constructionNormal _ => true
  | _ => false

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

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
  /-- The forbidden patterns' checks: a context one of them accepts is closed. -/
  patterns : List (Ctx Sig → Bool) := []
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
  /-- The union symbols whose logged `KU` the checker splits into the elements'. -/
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
  `checkLeafPlan_sound_graph`, which takes their certificates. -/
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

/-- The same data without the forbidden patterns: what the plan search checks with, which closes
its leaves by the checker's own closer and never by a pattern. -/
@[no_expose] def CriteriaData.withoutPatterns (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with patterns := [] }

/-- The same data without `eagerSubstitution`: the search that restates observations along an
equation instead of substituting definitions, for measurements (`tamalean.certifySubstitution`). -/
def CriteriaData.withoutEagerSubstitution (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with eagerSubstitution := false }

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
def checkKuImplicitReduction (registry : GRuleRegistry Sig)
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
union, whose own `KU` need not be logged, so it is no such part.  Tamarin splits on it all the
same, and so verifies `KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j` while it falsifies the instance at
`x = 'a' ++ 'b'`, `y = 'c'` (`Tamalean/Test/Redundancy/UnionElements.lean` has both verdicts). -/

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
def elementPattern (registry : GRuleRegistry Sig) (u : Sig.FunSym) (ctx : Ctx Sig)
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
def checkKuUnionReduction (registry : GRuleRegistry Sig) (unions : List Sig.FunSym)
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
def checkKuGroupReduction (registry : GRuleRegistry Sig)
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
def checkKuUniqueReduction (registry : GRuleRegistry Sig) (enabled : Bool) (next : Supply)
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
def checkKdUniqueReduction (registry : GRuleRegistry Sig) (enabled : Bool) (next : Supply)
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
def nonTransparentHead (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat)) :
    Sig.GTermPattern → Bool
  | .func f ps => registry.theory.argwise f && !heads.contains (f, ps.length)
  | _ => false

/-- The constraint that the step at `#j` is a `coerce` of `t`, as a node, when `t` is no
transparent application. -/
def coerceAtSlot (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : Ctx Sig :=
  if nonTransparentHead registry heads t then
    [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t)]
  else []

/-- `kdBeforeKu t i j` for a `KU` the context's expansion logs at `#j` and a `KD` a node at `#i`
concludes, under patterns that are `t` after its definitions, the `KD` read in normal form
(`resolveNorm`), the `KU` as the definitions leave it, since the case adds the `coerce` of `t`.  A
`KD` in a state gives the case only for a term of a `coerce` (`nonTransparentHead`): the `coerce`
at `#j`. -/
def kdBeforeKuAfter (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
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
def checkKdBeforeKuReduction (registry : GRuleRegistry Sig) (enabled : Bool)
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
def constructionNormalAt? (registry : GRuleRegistry Sig) (syms symsAC : List Sig.FunSym)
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
(`Invariant.noNormalForm`), and this keeps it so.  The gate is the scope's, not soundness's: the
case holds on the traces the evidence's certificate covers, whatever the carrier
(`constructionNormal_extends`). -/
def checkConstructionNormalReduction (registry : GRuleRegistry Sig)
    (syms symsAC : List Sig.FunSym) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId) :
    Option (List (Supply × Ctx Sig)) :=
  if registry.theory.variants.isEmpty && registry.theory.groups.isEmpty then none else
  (constructionNormalAt? registry syms symsAC ctx s).map fun c =>
    [next.case registry.theory [c] ctx]

/-! ## The checker -/

/-- One reduction over the traces the criteria keep, with their data `D` and the supply `next`
of the context: eager splitting for the heads and the union symbols it names, the merges and the
ordering it enables, the normal-form condition on the construction nodes of the symbols it names,
every other reduction by `checkReductionFrom`, with the registry's evidence.

**The hook for reductions that need non-redundant traces.**  Such a reduction gets an arm here,
before the fallback.  Its evidence is the criteria's `ReductionEvidence`, which the data carries:
the arm accepts the reduction only for what the evidence covers, and its soundness arm in
`checkReductionR_sound` uses the evidence's proof with `hn`. -/
def checkReductionFromR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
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
  | r => checkReductionFrom registry next ctx r

/-- **One reduction of a plan over the traces the criteria keep, with graph sources first**:
`solveAction` at a slot without a node takes the cases of the first graph source of the data
that applies at the action (`graphActionCases?`), and `solvePremise` those of the first that
applies at the premise (`graphPremiseCases?`), as Tamarin's `solveWithSource` solves a goal by a
precomputed source before the rules; where none applies, and for every other reduction,
`checkReductionFromR`: the rules.  The plan checker takes it
(`checkLeafPlanFrom`); with no graph source it is `checkReductionFromR`
(`checkReductionFromG_of_nil`). -/
def checkReductionFromG (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) : Reduction Sig → Option (List (Supply × Ctx Sig))
  | .solveAction s A => (graphActionCases? registry D.graphSources next ctx s A).orElse fun _ =>
      checkReductionFromR registry D next ctx (.solveAction s A)
  | .solvePremise t l => (graphPremiseCases? registry D.graphSources next ctx t l).orElse fun _ =>
      checkReductionFromR registry D next ctx (.solvePremise t l)
  | r => checkReductionFromR registry D next ctx r

/-- **A reduction other than `solveAction` and `solvePremise` reads no graph source.** -/
theorem checkReductionFromG_of_ne {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig} (h₁ : ∀ s A, r ≠ .solveAction s A)
    (h₂ : ∀ t l, r ≠ .solvePremise t l) :
    checkReductionFromG registry D next ctx r =
      checkReductionFromR registry D next ctx r := by
  cases r <;> first | rfl | exact absurd rfl (h₁ _ _) | exact absurd rfl (h₂ _ _)

/-- **With no graph source, a plan's reduction is `checkReductionFromR`'s**: what the search
judges its moves with, and what the contexts the checker reaches are stated with
(`Search.Reached`). -/
theorem checkReductionFromG_of_nil {registry : GRuleRegistry Sig} [RegistryEvidence registry]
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
supplies.  What a step tactic checks (`checkReductionR_step`); a plan carries the supply down
from its root (`checkLeafPlanFrom`). -/
def checkReductionR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionFromR registry D (Supply.ofCtx ctx) ctx r).map caseCtxs

/-- **One reduction over the traces the criteria keep, with graph sources first, on a context by
itself**: `checkReductionFromG` from the context's ceilings, the cases without their supplies.
What a step tactic checks, with the registry's graph sources, as `certify` reads them
(`checkReductionG_step`). -/
def checkReductionG (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionFromG registry D (Supply.ofCtx ctx) ctx r).map caseCtxs

/-- `checkReductionFromR` with the cases the syntactic closer closes removed, on their
expansions and nodes (`Ctx.sourceView`), as `checkReductionPrunedFrom` removes them and the search prunes them
(`Search.prunedCasesR`).  The kernel does not run it. -/
def checkReductionPrunedFromR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply)
    (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Supply × Ctx Sig)) :=
  (checkReductionFromR registry D next ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br.2.sourceView .contra
        registry.theory.constructorStructural))

/-- `checkReductionR` with the cases the syntactic closer closes removed, for a context by
itself: the contexts of `checkReductionPrunedFromR`'s cases, from the context's ceilings. -/
def checkReductionPrunedR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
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
expansion or whose nodes they read. -/
def checkCloserR (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) : Bool :=
  checkCloserT registry ctx .contra || D.patterns.any fun p => p ctx

mutual
/-- A plan judgement over non-redundant traces: `checkPlanFrom`, with
`checkReductionPrunedFromR` and `checkCloserR`, as the search's (`Search.planChecksR`). -/
def checkPlanFromR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (next : Supply) (ctx : Ctx Sig) : Plan Sig → Bool
  | .close .contra => checkCloserR registry D ctx
  | .reduce r cases =>
      match checkReductionPrunedFromR registry D next ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanListFromR registry D ctxs cases
/-- Companion of `checkPlanFromR`, as `checkPlanListFrom` is of `checkPlanFrom`. -/
def checkPlanListFromR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) :
    List (Supply × Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: ctxs, plan :: plans =>
      checkPlanFromR registry D c.1 c.2 plan && checkPlanListFromR registry D ctxs plans
end

/-- The plan judgement over non-redundant traces on a context by itself: `checkPlanFromR`, from
the context's ceilings. -/
def checkPlanR (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : Plan Sig) : Bool :=
  checkPlanFromR registry D (Supply.ofCtx ctx) ctx plan

end Tamalean.Core.Refutation.Checker
