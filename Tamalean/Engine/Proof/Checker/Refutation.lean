module

import Tamalean.Engine.Proof.Matching.CertCheck
import Tamalean.Engine.Proof.Constraints.Constraint
import Tamalean.Engine.Proof.Matching.MatchSound
import Tamalean.Engine.Proof.Sources.ConsumeBridge
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Formula
public import Tamalean.Engine.Syntax.Rule

/-!
# Refutation plans: a generic constraint-refutation framework

Tamarin proves a ∀-trace property `φ` by **refuting `¬φ`**: it negates the
property, seeds a *constraint system* with the resulting hypotheses, applies sound
**reduction rules** that refine/case-split the system, and **closes every branch
by contradiction**.  This module is the verified-checker side of that, generic
over the property — not specialised to secrecy.

## Constraints = reified hypotheses

The structural checker uses one `Constraint` datatype. Arbitrary trace logic is
stored solely as an `NNFFormula`; `observed`, `noAction`, `eqIdx`, and `neIdx` are
abbreviations for that constructor. Additional constructors expose semantic
facts needed by proof search: reachable facts, fresh premises, rule identity,
and side conditions. `Constraint.holds` gives every token its Lean proposition,
and a single term/time valuation realises an entire branch context.

## Reductions (verified) — "hypotheses ⟹ finite case-split"

Each reduction is one of the **already-verified primitives**, read as: given some
hypotheses, produce a finite disjunction of refined hypothesis-sets.
* `solvePremise t l` — Tamarin's `solvePremise`: premise `l` of the node at `t` was concluded by
  an earlier step, one case per rule and conclusion that can be it, with the edge between them.
  The rule's conclusion is unified with the premise (`unifyFact`, `NodeBinding.lean`): its
  parameters that face a part of the premise are bound to it, and the equations the unification
  keeps are constraints of the case.  The node's premises are exploited at once (`withExploit`:
  a `KU` premise logged before the step, an `In` premise with its `isend` step, an `Fr` premise
  with its `fr` step).
* `solveAction s A` — Tamarin's `solveAction`, from `actionAtIdx_origin`: `A@i` was emitted by
  step `i`.  At a slot without a node, the step is one of a rule that can log `A`; at a node, the
  action is one of the node's.
* `freshUnique n`   — `fresh_consumed_unique`: the two steps that consume `Fr n`
  coincide, *adding* `#i = #j` (`contra`/`omega` then refutes it against `#i ≠ #j`); and so do
  two steps of `fr` that generate `n` (trace validity, `GDetailedTrace.FreshUnique`).
* *(extensible: add a constructor + its replay-dispatch, no framework change.)*

The generic message-deduction rule-out lemmas already exist.  A protocol may package a proved
transitive analysis as a graph source (`GraphSource`), whose cases the checker reads at
`solveAction` and `solvePremise`, instead of emitting an unbounded plan tree.

## Closer (verified) — "the accumulated hypotheses are inconsistent ⟹ `False`"

There is exactly **one** `Closer` constructor: `contra`. The syntactic checker
(`checkCloserF`) recognizes complementary signed NNF atoms, an observed action against
a universal negative action, incompatible rule identities at equal slots, and a fresh
term equated with a function application.  The closer the plan checker runs,
`checkCloserT`, adds tests that need the registry's equational theory: an equation
refuted modulo the theory, a contradiction once the context's equations are substituted
and open terms compared modulo the theory, a sort or head clash, an equation distinct
fresh names cannot satisfy, an action ordered before a time guard's bound, and an equation
of a metavariable with a term that has it strictly inside (the occurs check); and tests
of the context's time points: a negated ordering the context's ordering refutes, a cycle
among its orderings, a negated equality of two slots its equalities identify, and a slot
ordered between two that no step lies between.  The interactive replay tactic additionally
tries `omega`/`simp_all`, but that does not enlarge `checkPlan` acceptance.

Message-deduction rule-outs are exposed by fact-surfacing reductions that add
side conditions, equations, or fresh-premise facts; `contra` only recognizes
the resulting inconsistency.

The rule of thumb: a verified lemma concluding `False` directly is the only thing that
would be a closer, and most such lemmas decompose into a fact-surfacing reduction plus
`contra`.  The theory-aware tests above are the exception: each decides a contradiction
already present among the context's constraints modulo the theory, with nothing to
surface.  `contra` does not pin the exact contradiction proof in the plan, but it is
kernel-checked regardless, and the solver only emits it where it has already found the
inconsistency.

## Plan = a tree; replay = the checker

A `Plan` is a tree: internal nodes apply a `Reduction` (with one sub-plan per
case), leaves apply a `Closer`.  The **replay** tactic
interprets a plan against the `False` goal: at each node it applies the reduction
theorem and case-splits, recursing on the sub-plans; at each leaf it discharges with
the closer.  Replaying a plan yields a **kernel-checked** proof — the plan itself
is untrusted.

Termination is immediate: the replay recurses **structurally on the finite `Plan`
tree** — each reduction expands a node into its (structurally smaller) sub-plans.
A reduction need not change the step index; it just applies an unconditionally-sound
theorem and recurses. A finite tree of sound steps yields a finite, sound
`False`-derivation, so no step-index well-foundedness is needed (that was
`Covered_sound`'s concern as a fuel-recursive *predicate*, not the replay's).

## Phase A = the solver (untrusted, compiled)

The constraint solver explores the reduction tree — backward reasoning, source /
case-distinction resolution, message-deduction normal forms, freshness/typing —
and emits a `Plan`.  Being untrusted, it may use any heuristics; soundness is
entirely Phase B's.

## How the supported properties map

* **Reachability** `A@i ⟹ Ex #j. C@j`: negate to `A@i ∧ ∀j ¬C@j`; reduce `A`
  backward (`solveAction`, `solvePremise`) until a step emits `C`, then a leaf
  contradicts `∀j ¬C@j`.
* **Collision** `A@i & B@j ⟹ #i = #j`: negate to `… ∧ #i ≠ #j`; `solveAction` on `A`
  and `B` (two steps taking `Fr n`), `freshUnique n` adds `#i = #j`, then `contra` closes it
  against `#i ≠ #j`.  The depth-`k` lineage is iterated `solvePremise` reductions
  before the `freshUnique`.
* **Secrecy** `Secret(s)@i ⟹ ¬K(s) | Reveal`: negate, open the positive
  knowledge witness, and solve `K(s)`: its sending step takes `KU(s)`.  A certified
  graph source can collapse the transitive KU/KD chase into finite cases;
  the remaining ordinary plan reductions then establish and contradict the
  negated escape.

The framework is unchanged across these; only the plans (and the solver's search)
differ.  This file fixes the **datatypes** (the Phase-A→B contract); the replay
checker and the solver build against them.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation

variable {Sig : GProtocolSignature}

/-- The sole leaf closer. The verified Boolean checker recognizes a deliberately
small collection of generic contradictory constraint shapes; new semantic
information is surfaced by reductions rather than encoded as bespoke closers. -/
inductive Closer where
  | contra

/-- A reduction: refines the hypotheses by a verified primitive, yielding a finite
list of cases (each a refined hypothesis-set).  Extensible. -/
inductive Reduction (Sig : GProtocolSignature) where
  /-- `fresh_consumed_unique` on `Fr nPat`: the two steps consuming `Fr nPat`
  coincide — *adds* the index equality `#i = #j` to the context.  The `contra`
  closer then refutes it against `#i ≠ #j`.  The steps of `fr` that generate `nPat`, which log
  the built-in `Fresh(nPat)`, coincide too (`GDetailedTrace.FreshUnique`): it adds their index
  equalities as well. -/
  | freshUnique (nPat : Sig.GTermPattern)
  /-- Open a positive existential action formula
  `∃ #i. A @ #i`.  The checker verifies this exact shape and introduces the
  witnessed observation at a fresh time slot, and records the existential as opened
  (`Constraint.solved`). -/
  | openExistsAction (formula : NNFFormula Sig)
  /-- Decompose one NNF conjunction/disjunction.  The checker determines from
  the formula shape whether this yields one conjunctive case or two branches. -/
  | decomposeFormula (formula : NNFFormula Sig)
  /-- Rewrite an observed action along a context equation `eqTerm src dst`
  (either orientation): adds the observation with `src` replaced by `dst`. -/
  | rewriteObserved (A : GActionPattern Sig) (src dst : Sig.GTermPattern)
  /-- Decompose one context equation between two same-headed function
  applications into their per-argument equations.  When a side of the equation is no
  application as the context records it, the sides are read after the context's definitions are
  substituted (`ctxDefs`): two applications of one symbol are decomposed, and when one of the
  two is then a metavariable, the equation of the substituted sides is added, which defines
  it. -/
  | decomposeTermEq (lhs rhs : Sig.GTermPattern)
  /-- Open a positive time existential whose body is a conjunction of signed
  atoms, introducing every atom at a fresh witness slot; any other body is added whole.  The case
  records the existential as opened (`Constraint.solved`). -/
  | openExistsFormula (formula : NNFFormula Sig)
  /-- Two observations of `A` collide through a certified linear lineage
  bottoming at `Fr nPat` (`chainCollision_sound`) — *adds* their `eqIdx`. -/
  | chainUnique (A : GActionPattern Sig) (nPat : Sig.GTermPattern)
      (chain : List (GFactPattern Sig)) (off : Nat)
  /-- Case split on whether two metavariables denote equal terms (modulo the theory). -/
  | splitEq (a b : TermMetaId)
  /-- Two steps consuming the top of a certified linear lineage chain that bottoms at
  `Fr nPat` coincide (`chainConsumersCollide`), read off two premises of nodes taken from the
  state that are instances of the chain top agreeing below `off` — *adds* their `eqIdx`. -/
  | consumerCollide (nPat : Sig.GTermPattern) (chain : List (GFactPattern Sig)) (off : Nat)
  /-- Split the equation `l = r` of the context on its solutions modulo the theory.  Where its
  metavariables all denote fresh names, on the ways to identify them: one case per identification
  under which the two sides are equal modulo the theory (none: the equation is contradictory),
  each adding the identifying equations and the distinctness of the classes
  (`fittingAssignments_sound`).  Otherwise, where one side is an application of a union the carrier
  records (`GTheory.unions`) and the other's parts at it are one element each, on the ways to
  distribute those over the parts of the first, each adding the equations of the parts with their
  shares (`unionSplit_complete`). -/
  | splitAtoms (l r : Sig.GTermPattern)
  /-- Instantiate the leading universals of the context formula `φ` (a seeded lemma, or any
  universal of the context) at the bindings `σ`/`ρ`, drop the disjuncts the context refutes,
  and add the rest; close the branch if none remain (`instantiateE`).  A guard `¬G@#i` of a
  theorem is dropped when the bindings make it the negation of an observation. -/
  | instantiate (φ : NNFFormula Sig) (σ : List (TermMetaId × Sig.GTermPattern))
      (ρ : List (TimeMetaId × TimeMetaId))
  /-- Open a message existential `∃x. ψ` of the context at a fresh metavariable `?k`:
  adds `ψ[x := ?k]`, and `?k`'s sort as a side condition when it is fresh or public, and records
  the existential as opened (`Constraint.solved`), as Tamarin marks it solved.  Goals never
  produce one; the conclusions of instantiated lemmas do (Tamarin's `S_∃`). -/
  | openExistsMsg (φ : NNFFormula Sig)
  /-- **Eager splitting of a transparent constructor application**: the context's logged
  `KU (f(a₁, …, aₙ))` at `#j` had each `KU aₖ` logged at a fresh slot before `#j`.  Tamarin's
  `insertAction` (`Theory/Constraint/Solver/Reduction.hs`) adds these actions as soon as a `KU`
  action of a pair appears (`requiresKU`), and never solves the pair's own `KU` as a goal
  (`openGoals`, `Goals.hs`).  It is sound only on the traces a model's redundancy criteria keep,
  where no pair is coerced from deconstruction knowledge (Tamarin's normal-form condition N2):
  the checker over every trace rejects it, and the checker over non-redundant traces accepts it
  for the heads the criteria's evidence names (`ReductionEvidence.transparent`).  At a union
  symbol the evidence names (`ReductionEvidence.unions`) the same reduction adds the `KU` of
  the union's elements, as `insertAction` does for a union (`checkKuUnionReduction`). -/
  | kuImplicit (t : Sig.GTermPattern) (j : TimeMetaId)
  /-- **The merge of two logged `KU` of one term**: the context's `KU t` logged at `#i` and at
  `#j` was logged by one step, so `#i = #j`.  Tamarin's simplifier merges the two nodes
  (`enforceNodeUniqueness`, `Theory/Constraint/Solver/Simplify.hs`, the constraint rule N5↑).
  It is sound only on the traces a model's redundancy criteria keep, where the attacker derives
  each `KU` fact once (Tamarin's normal-form condition N5↑): the checker over every trace rejects
  it, and the checker over non-redundant traces accepts it when the criteria's evidence enables it
  (`ReductionEvidence.kuUnique`). -/
  | kuUnique (t : Sig.GTermPattern) (i j : TimeMetaId)
  /-- **The merge of two conclusions `KD` of one term**: the steps at `#i` and at `#j` both
  conclude `KD t`, so they are one step, `#i = #j` (Tamarin's constraint rule N5↓, in
  `enforceNodeUniqueness`).  Sound only on non-redundant traces, where the attacker derives each
  `KD` fact once (N5↓); enabled by `ReductionEvidence.kdUnique`. -/
  | kdUnique (t : Sig.GTermPattern) (i j : TimeMetaId)
  /-- **Deconstruction before construction of one term**: the context's `KU t` logged at `#j`,
  with `KD t` concluded by the step at `#i` (a conclusion of a node there), comes after that
  `KD t`: `#i < #j`.
  When `t` is an application of a symbol the normalizer keeps argument-wise and not of a
  transparent head of the evidence, the step at `#j` is a `coerce` (a node of `coerce` at `#j`);
  so it is too when `KD t` is in the state at `#i` (a premise of a node there), and the
  `coerce`'s premise is `KD t` in the state at `#j`.  Tamarin's simplifier adds
  the ordering (`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs`, the constraint
  rule N6).  It is sound only on the traces a model's redundancy criteria keep, where the attacker
  deconstructs a message before he constructs it (Tamarin's normal-form condition N6): the
  checker over every trace rejects it, and the checker over non-redundant traces accepts it when
  the criteria's evidence enables it (`ReductionEvidence.kdBeforeKu`). -/
  | kdBeforeKu (t : Sig.GTermPattern) (i j : TimeMetaId)
  /-- **Case split on a negated ordering** `¬(#i < #j)` of the context: `#i = #j`, or `#j < #i`.
  Tamarin's constraint rule `S_{¬,⋖}` (`insertFormula`, `Reduction.hs`), which replaces the
  negated atom by the disjunction of the two.  Where the context records nodes of different rules
  at `#i` and `#j` (`nodesApart`), there is no first case: the only case is `#j < #i`.  Tamarin's
  simplifier evaluates the equation of two such nodes to false (`partialAtomValuation`, through
  `evalFormulaAtoms`, `Theory/Constraint/Solver/Simplify.hs`), which leaves the ordering.  Where
  the ordering with the last position puts `#i` at or before `#j` (`atOrBeforeLast`), there is no
  second case: the induction hypothesis's `last(#i)`, written `¬(#i < L)`, has the one case
  `#i = L` for a slot `#i` of the trace, as Tamarin equates `#i` with the last node when it inserts
  `last(#i)` (`insertLast`, `Reduction.hs:406-411`) and evaluates `L < #i` to false
  (`Simplify.hs:381`).  Sound on every trace. -/
  | splitNotBefore (i j : TimeMetaId)
  /-- **An edge of an injective fact and a step with an instance of one first term**: the
  context's edge from conclusion `k` at `#s` to premise `l` at `#t` carries `f(u, …)`, `f` has
  injective instances (`injectiveFactB`), and the node at `#j` has a premise or a conclusion
  `f(u, …)`.  No step strictly between `#s` and `#t` has one, so the cases are `#j < #s`,
  `#j = #s`, `#j = #t` and `#t < #j`, without an equality where the context records nodes of
  different rules at the two slots, and without `#j = #t` where the node at `#j` has a second
  premise `f(u, …)` or the premise `Fr(u)`, which the step at `#t` cannot have beside the edge's.
  Tamarin's contradiction to injective fact instances (`nonInjectiveFactInstances`,
  `Contradictions.hs:185-210`), where the leaf test closes every case (also where `#t` is the last
  position, Tamarin's `isLast se k`), and the ordering its simplifier adds (`Simplify.hs:643-692`),
  where one case is left.  Sound on every trace. -/
  | injectiveEdge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) (j : TimeMetaId)
  /-- **Two premises of an injective fact with one first argument, at a monotonic position**: the
  nodes at `#i` and `#j` have premises `f(u, …)` at `l` and `l'`, of one injective fact `f` and one
  first-argument pattern `u`, with the arguments `s` and `t` at position `p`.  One case: `s = t` where
  `p` is constant (`injectiveMonotoneB`), `#i = #j` where it strictly increases and `s`, `t` are one
  pattern, `#i < #j` where it increases and `s` occurs strictly inside `t` through argument-wise
  symbols.  Tamarin's equations and orderings from the monotonic positions of injective facts
  (`simpInjectiveFactEqMon`, `Simplify.hs:539-628`, its (1), (2), (3)).  Sound on every trace. -/
  | injectiveMono (i : TimeMetaId) (l : Nat) (j : TimeMetaId) (l' : Nat) (p : Nat)
  /-- **Two nodes at one time point**: the slots `s` and `t` are one time point of the context
  (`s = t`, or its `#a = #b` atoms identify them), and the context records a node at each
  (`Constraint.node`).  A step fires one instance of one rule, so every node at `s` and every
  node at `t` have one rule and equal parameters: no case if two of them have different rules,
  and otherwise one case, which adds the equations of their parameters' patterns.  Tamarin
  unifies the rule instances of two nodes it identifies (`setNodes`, `solveRuleEqs` in
  `Theory/Constraint/Solver/Reduction.hs`).  Sound on every trace. -/
  | nodeEq (s t : TimeMetaId)
  /-- **Solve a premise by an edge**: premise `l` of the node the context records at `t` is
  supplied by a conclusion of an earlier step, the one the trace's provider assignment names.
  One case per rule of the registry and conclusion `k` of it that does not clash with the
  premise: a node of the rule at a fresh slot `#p`, with its side conditions and actions, the
  edge from conclusion `k` of `#p` to premise `l` of `#t` (`Constraint.edge`), and, where the
  conclusion is not matched onto the premise, the equations of the two.  Tamarin's
  `solvePremise` (`Theory/Constraint/Solver/Goals.hs`) for a premise goal (`PremiseG`).  A `KD`
  premise has one case instead, when only `irecv` and deconstruction rules conclude `KD`
  (`RegistryEvidence.kdFromOutputs`), as in Tamarin: a node of `irecv` at a fresh slot, which
  receives a fresh message, its `Out` premise a goal, and the chain from its `KD` conclusion to
  the premise (`Constraint.chain`).  Sound on every trace. -/
  | solvePremise (t : TimeMetaId) (l : Nat)
  /-- **Edge uniqueness**, on two edges of the context, each given by its source slot and
  conclusion index and its target slot and premise index: two edges into one premise come from
  one conclusion (DG2₁, for every premise), and two edges out of one linear conclusion go to one
  premise (DG3).  No case where the indices differ, else one with the equality of the other two
  slots.  Tamarin's `enforceEdgeUniqueness` (`Theory/Constraint/Solver/Simplify.hs`).  Sound on
  every trace. -/
  | edgeUnique (e₁ e₂ : TimeMetaId × Nat × TimeMetaId × Nat)
  /-- **Solve an action** observed at `s`, Tamarin's `solveAction`
  (`Theory/Constraint/Solver/Goals.hs`), with its two arms.  At a slot with no node: the step
  there is one of a rule that can log `A`, one case per such action of a rule (its node, with
  its premises exploited, `actionAtIdx_origin`).  At a slot with a node: the
  action is one of the node's, one case per action of the node that can be `A`, with the
  equations of their arguments.  Sound on every trace. -/
  | solveAction (s : TimeMetaId) (A : GActionPattern Sig)
  /-- **The variants of an application**: the context's equation between `l` and `r`, in either
  order, or `r` is `l` itself (the application split where it stands), whose side `l` resolves
  to an application `f(args)` of a symbol with a table of variants in the carrier
  (`GTheory.variants`), split on the table's cases: each instantiated at new metavariables, with
  the equations of `args` with its argument patterns, its side equations, its normal-form
  conditions (`Constraint.irreducible`), and the equation of its result with `r`.
  Tamarin's variants with its normal-form condition N1 (`Theory/Tools/RuleVariants.hs`), as a case
  split of the equation.  The cases cover every solution by the table's law
  (`SymbolVariants.Cover`); the kernel never checks that a case is satisfiable.  Sound on every
  trace. -/
  | variants (l r : Sig.GTermPattern)
  /-- **Decomposition under irreducibility**: the context's equation `l = r`, whose sides
  denote the same terms as the irreducible applications `p` and `q` of one symbol
  (`Constraint.irreducible`): their arguments are equal.  Tamarin decomposes equations between
  normal forms modulo AC; here the normal-form condition is a constraint.  Sound on every
  trace. -/
  | irreducibleEq (l r p q : Sig.GTermPattern)
  /-- **Substitute a definition**: the context has the equation of the metavariable `?x` with
  `t`, in either orientation, and `?x` does not occur in `t`.  One case: the context with `?x`
  replaced by `t` in every other constraint; the defining equation stays.  A normal-form
  condition has `?x` replaced only when the instance of `t` is a normal form, and a formula in
  which the replacement would be captured by a binder is left as it is
  (`Checker.Constraint.substitute`).  Tamarin applies the substitution of its equation store to
  the rest of the constraint system (`substSystem`, `Theory/Constraint/Solver/Reduction.hs`).
  The plan names where the context has the equation (`pos`, a position in the context): the
  checker looks there first, and through the context only where that position does not hold
  it.  The case is the same whatever the position (`checkSubstituteReduction_pos`); a wrong one
  costs only time.  Sound on every trace, for every carrier. -/
  | substitute (x : TermMetaId) (t : Sig.GTermPattern) (pos : Nat := 0)
  /-- **Solve an equation in a group for a metavariable**: the context has the equation `l = r`,
  in either orientation, `?x` does not occur in `t`, and `?x · t⁻¹` and `l · r⁻¹` are equal modulo
  the theory in a group the carrier records (`GTheory.groups`), compared as open terms (`openEq`).
  One case: the context with the equation replaced by the definition `?x = t`, which implies it
  back (`Checker.checkSolveForReduction`).  A metavariable with coefficient `-1` in `l · r⁻¹` is
  solved from the equation named the other way round.  Tamarin unifies an equation between
  exponents modulo AC after its variants; in a group the unifier is this one definition.  Sound
  on every trace, for every carrier and every group it records with its law. -/
  | solveFor (l r : Sig.GTermPattern) (x : TermMetaId) (t : Sig.GTermPattern)
  /-- **Two atoms of an equation in a group are equal or apart**: the context has the equation
  `l = r`, in either orientation, and `u` and `v` are two different atoms of its sides after the
  context's definitions, in a group the carrier records (`SymbolGroup.atomsP`).  Two cases: they
  are equal, with the equations of their arguments where both are applications of one symbol the
  carrier normalizes argument-wise, and their equation otherwise; or they are apart, with the
  negated equation (`Checker.checkSplitGroupAtomsReduction`).  `h(?0) = h(?3)·~a·~b⁻¹` gets
  `?0 = ?3` in one case and `h(?0) ≠ h(?3)` in the other.  Tamarin's unification modulo AC
  identifies atoms of the two sides implicitly.  Sound on every trace, by excluded middle; the
  checker refuses it under a carrier without groups. -/
  | splitGroupAtoms (l r u v : Sig.GTermPattern)
  /-- **Name a sorted group term**: the context has the sort condition `c` on an application of a
  symbol of a group the carrier records.  One case: the condition on `?k`, the next metavariable
  of the supply, instead, with the equation of the term with `?k`
  (`Checker.checkNameTermReduction`): `isFresh(?x·?y)` becomes `isFresh(?k)` and `?x·?y = ?k`,
  which `solveFor` then solves.  Sound on every trace, for every carrier. -/
  | nameTerm (c : GTermCondition Sig.toGTermSignature)
  /-- **Change a variable in a group**: `f` is the operation of a group the carrier records.  One
  case: the context with the definition `?x = f(?k, s)`, at `?k` the next metavariable of the
  supply, which every value of `?x` meets with `?k = ?x · s⁻¹` (`Checker.checkChangeVarReduction`).
  A step of Euclid's algorithm on the coefficients of an equation in the group: `?x = ?k·?y⁻¹`
  takes `?x·?x·?y·?y·?y = ~a` to `?k·?k·?y = ~a`, which `solveFor` solves for `?y`.  Tamarin meets
  no such equation: it unifies exponents modulo AC after the variants of the rules.  Sound on every
  trace, for every carrier and every group it records with its law. -/
  | changeVar (x : TermMetaId) (f : Sig.FunSym) (s : Sig.GTermPattern)
  /-- **The root of an equation in a group**: the context has the equation `l = r`, in either
  orientation, `g` is positive, and `l · r⁻¹` and `(a · b⁻¹)ᵍ` are equal modulo the theory in a
  group the carrier records as torsion-free (`GTheory.torsionFree`), compared as open terms
  (`openEq`).  One case: the context with the equation replaced by `a = b`, which implies it back
  (`Checker.checkRootReduction`): `?x·?x = ~a·~a` becomes `?x = ~a`.  Sound on every trace, for
  every carrier and every torsion-free group it records. -/
  | root (l r a b : Sig.GTermPattern) (g : Nat)
  /-- **Cancel a factor in a commutative ring**: the context has the equation `l = r`, in either
  orientation, and in a ring the carrier records (`GTheory.rings`), `c` is never zero
  (`Checker.neverZero`) and `l` and `c·a`, and `r` and `c·b`, are equal modulo the theory,
  compared as open terms.  One case: the context with the equation replaced by `a = b`, which
  implies it back (`Checker.checkCancelReduction`): `~b·?y = ~a·~b` becomes `?y = ~a`.  Tamarin
  finds that solution by unifying the products modulo AC.  Sound on every trace, for every
  carrier and every ring it records with cancellation. -/
  | cancel (l r c a b : Sig.GTermPattern)
  /-- **The variants of a definition**: the context has the equation of the metavariable `?x`
  with `t`, in either orientation, and `t` resolves, by the definitions of the context without
  that equation, to an application `f(args)` of a symbol with a table of variants in the carrier
  (`GTheory.variants`).  One case per variant, as `variants`
  splits an equation, with the equation of the variant's result with `?x`; and **without the
  definition**, which the case replaces (`Checker.checkDefVariantsReduction`).  For a
  metavariable whose normal form a sort condition or a normal-form condition asks for: after the
  split it is defined by the variant's result, where `variants` would leave it defined as the
  application.  The cases cover every solution by the table's law (`SymbolVariants.Cover`).
  Sound on every trace, for every carrier and every table it records with its law. -/
  | defVariants (x : TermMetaId) (t : Sig.GTermPattern)
  /-- **The variants of a sorted term**: the context has the sort condition `c`, on a term that
  resolves to an application `f(args)` of a symbol with a table of variants in the carrier.  One
  case per variant, as `variants` splits an equation, with the condition on the variant's result;
  and **without the condition**, which the case replaces (`Checker.checkSortVariantsReduction`).
  The table is the symbol's table for sort conditions where it has one (`Checker.sortTableOf`).
  For a sort condition on an application, which a source case leaves where it instantiates a
  rule's fresh or public parameter with one.  The cases cover every solution by the table's law
  (`SymbolVariants.Cover`).  Sound on every trace, for every carrier and every table it records
  with its law. -/
  | sortVariants (c : GTermCondition Sig.toGTermSignature)
  /-- **One link of a chain, by positions**: the context's chain from the `KD` conclusion `k` of
  the node at `s` to the `KD` premise `l` of the node at `t` (`Constraint.chain`) ends there, an
  edge between the two, with the equations of their terms; or its first link goes into the `KD`
  premise of a step of one of the registry's deconstruction rules, at a fresh slot, from whose
  conclusion the chain goes on.  One case for the first, and one per deconstruction rule whose
  `KD` premise the theory does not tell apart from the chain's start: the step's node, unified
  with the start, its `KU` premises logged before it, the edge into its `KD` premise and the
  remaining chain.  Tamarin's `solveChain` (`Theory/Constraint/Solver/Goals.hs`).  Sound on
  every trace, with no fact about the registry. -/
  | chainStep (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- **A construction node in normal form**: the context records at `s` a node of the
  construction rule `ku_g` of a symbol `g` whose constructions are their own normal forms on the
  traces a model's criteria keep (`ReductionEvidence.constructionNormal`: under normal
  deduction, `exp` and `inv`), or their own normal forms up to the arrangement of AC factors
  (`ReductionEvidence.constructionNormalAC`: under normal deduction, `mult`, whose normal form
  sorts the factors of the product).  One case, which adds `irreducible (g(a₁, …, aₙ))` for the
  node's argument patterns, or `irreducibleAC (g(a₁, …, aₙ))` at a symbol of the second kind.
  Tamarin instantiates a construction rule in normal form only, modulo AC (its normal-form
  condition N1); here the criteria keep the traces whose constructions at those symbols are
  normal applications (`NormalApplication`).  Accepted over a carrier with a table of variants,
  whose closers read the condition (`Checker.irreducibleHead`), and where the node's argument
  patterns have normal-form instances under normal values (`evalNormal`).  Sound only on
  non-redundant traces (`Checker.checkConstructionNormalReduction`). -/
  | constructionNormal (s : TimeMetaId)
  /-- **Substitute a slot**: the context has the time equation `#s = #t`, in either order.  One
  case: the context with `t` renamed to `s` in every other constraint, and every constraint the
  renaming changed dropped where it is now a copy of one further back: two nodes of one instance
  at `s` become one, and so do their edges and observations.  The equation goes where no other
  constraint names `t`, as Tamarin keeps no equation for a node id it has substituted; a solution
  of the case is then one of the context once `t` has the time point of `s`
  (`Checker.checkSubstituteSlotReduction`).
  Tamarin applies a node equation as a substitution to the whole constraint system, where two
  nodes at one id become one (`solveNodeIdEqs`, `substSystem`, `setNodes`,
  `Theory/Constraint/Solver/Reduction.hs`).  Sound on every trace. -/
  | substituteSlot (s t : TimeMetaId)

/-- A **refutation plan** as the search builds it and as a plan is written by hand: a tree whose
internal nodes apply a `Reduction` (one sub-plan per case it does not close at once) and whose
leaves apply a `Closer`.  Untrusted: the tactics give it an explicit leaf for every case and a
hint at each (`LeafPlan`, `Search.leafPlanOf`), which is what the kernel checks. -/
inductive Plan (Sig : GProtocolSignature) : Type where
  | close (c : Closer)
  | reduce (r : Reduction Sig) (cases : List (Plan Sig))

/-- **A reflected closer, by name**: a certified Boolean test the checker runs on a leaf a plan
closes by it (`checkLeafPlan`), and nothing else.  One for each test the search judges a leaf
closed by (`Search.leafCloses`, `Search.patternCloses`):

* the syntactic closer (`syntactic`, for `checkCloserF`): complementary atoms, an observed action
  against a time-universal negative one, two rules at one slot, a fresh name equated with an
  application;
* the comparisons of terms modulo the registry's equational theory (`clashEquation`,
  `openContra`, `atomDistinct`, for `atomDistinctClash`), and the clashes of sorts and heads
  (`sortedClash`);
* the tests on time points: an action before the bound of a time-guarded negative universal
  (`timeGuard`, for `timeGuardClash`), a negated ordering the orderings imply (`order`, for
  `orderClash`), a cycle among the orderings (`cyclic`, for `cyclicOrder`), a negated equality of
  slots of one class (`slotEq`, for `slotEqClash`), a slot between two adjacent ones (`adjacent`,
  for `adjacentClash`);
* the occurs check (`occurs`, for `occursClash`) and a sort condition no term meets
  (`sortConflict`);
* a fresh name taken twice, by one step or by two steps of different rules (`freshTwice`, for
  `freshTwiceClash`), and `pattern k`, the `k`-th forbidden pattern of the criteria;
* an irreducible application equated with a term of another head or a sorted name
  (`irreducibleHead`), decided by heads and sorts;
* a sort condition on an application whose variants all have a head (`variantSort`, for
  `variantSortClash`);
* the three tests that fire only over a theory with a table of variants or a group: an
  irreducible application its normal form or a rewriting case of its table refutes
  (`irreducible`, for `irreducibleClash`), a group term whose degree no term it is equated with or
  sorted as has (`groupConflict`), and an equation whose sides count an atom differently where
  every other atom is apart from it, inside it on a path the counts see through, or counted too
  often to make up the difference (`atomConflict`), sound by the carrier's laws of its tables and
  groups;
* an equation one side of which keeps a name, at a sum that never cancels, that the other side's
  normal form does not have (`sumAtom`, for `sumAtomClash`), sound by the carrier's law of its
  sums;
* the test that fires only where the context has a last position (`Constraint.last`): a step of
  the trace after it, or a negated ordering that the ordering with it refutes (`last`, for
  `lastClash`, with the context's nodes). -/
inductive NamedCloser where
  | syntactic
  | clashEquation
  | openContra
  | sortedClash
  | atomDistinct
  | timeGuard
  | order
  | cyclic
  | slotEq
  | adjacent
  | occurs
  | sortConflict
  | freshTwice
  | pattern (k : Nat)
  | irreducibleHead
  | variantSort
  | irreducible
  | groupConflict
  | atomConflict
  | sumAtom
  | last
  deriving @[expose] DecidableEq, Inhabited, Repr

/-- How a leaf of a `LeafPlan` is closed: **in Lean's context** (`lean`), where the leaf is an
obligation `CtxRealized registry dt leaf → False` that the tactic closes with Lean's automation
on the leaf's constraints as hypotheses (a leaf of a plan by hand that no test of the search
closes); or by **one named reflected closer** on the leaf's
constraints at the positions `keep` (`closer`), which the kernel evaluates on those alone.  The
search names the few constraints the closer needs (`Search.leafKeep`): a closer that holds of
some of a leaf's constraints closes the leaf, since a realization of the leaf realizes them. -/
inductive LeafHint where
  | lean
  | closer (c : NamedCloser) (keep : List Nat)
  deriving @[expose] DecidableEq, Inhabited, Repr

/-- **A plan with an explicit leaf for every branch**, each with its hint.  Its reductions are
checked unpruned (`checkReductionR`): every case a reduction yields has a sub-plan, and a case
that is closed at once is a `leaf`.  Emitted by the search for `certify` (`Search.leafPlanOf`),
checked by `checkLeafPlan`. -/
inductive LeafPlan (Sig : GProtocolSignature) : Type where
  | leaf (h : LeafHint)
  | reduce (r : Reduction Sig) (cases : List (LeafPlan Sig))

end Tamalean.Engine.Refutation
