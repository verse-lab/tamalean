# Tamalean architecture summary (for technical review)

A snapshot of the current design of the refutation-plan prover: the embedding
of the property language, where the proof search lives, what is deep vs shallow,
what is trusted, and a performance analysis. Written to sanity-check the design
with a Lean expert. Performance is a first-class criterion here.

## 1. Three layers

```
  Property: ModuloTheory.Holds registry.withDestructorConstructions φ
        │                                       -- statement over E-classes, against the
        │                                       -- attacker that applies every function symbol
        │  the bridge to the registry's attacker, holds_iff, then reflect (tactic, one-time)
        ▼
  Refutation Plan  +  Ctx (List Constraint)     -- DEEP (reified data)
        │  checkLeafPlan        (computes its leaves, or rejects)
        │  checkLeafPlan_sound  (one lemma, lifts to False given the leaves)
        │  leaves: the reflected closer of the test that closes each
        │          (omega/grind in Lean's context for a theory's two tests)
        ▼
  Lean kernel proof                             -- trusted
```

A module whose definitions the search, the checker or the tactics run is in the precompiled engine library, `Tamalean/Engine/`; the theorems about them are in a companion `<Module>Sound.lean` in the same folder of the proof library, `Tamalean/Core/`. The list names such a pair by its engine file.

- **`Tamalean/Engine/Proof/Checker/Refutation.lean`** — the datatypes: `Reduction`, `Closer`, `Plan`, and the plans with an explicit leaf for every case, each hinted (`LeafPlan`, `LeafHint`, `NamedCloser`).
- **`Tamalean/Engine/Proof/Checker/LeafPlanChecker.lean`** — `checkLeafPlan`, the plan checker, which every plan-taking tactic uses: the reductions unpruned, a leaf hinted to Lean's context returned as an obligation, a leaf hinted to a named closer (`NamedCloser`: one per test of the search, the two of a theory with a table of variants or a group excepted, each the search's definition and sound by that test's theorem, `NamedCloser.check_sound`) closed by that test on the constraints at the positions the hint names (`Ctx.atPositions`), which it reads through their expansion (`Ctx.expand`); the supply of new slots and metavariables carried down the plan from the root's ceilings (`checkLeafPlanFrom`, `Supply`), so that the kernel scans no context for a free name while it checks a plan; `checkLeafPlan_sound` over non-redundant traces, `checkLeafPlan_sound_all` over every trace; in the form that extends the valuation, for sources certified in that form, `checkLeafPlan_extends` and `checkLeafPlan_extends_all` (from valuations under which the root holds, a leaf holds under valuations that agree with them below the root's ceilings), with a leaf renamed at a use holding together with the using context (`checkLeafPlan_rename`, `Rename.lean`); and `checkReductionR_step`, one reduction with every case a goal, for the step tactics.
- **`Tamalean/Engine/Proof/Checker/RefutationChecker.lean`** — `checkReductionFrom` (the successor contexts of a context with its supply of new names, each with its own, or a rejection; `checkReduction` is one reduction on a context by itself, from its ceilings), proved sound in the form that extends the valuation (`checkReductionFrom_caseExtends`: one case has a supply at least the context's, which bounds the case, and holds under valuations that agree, below the context's supply, with those under which the context holds; `Tamalean/Core/Proof/Constraints/Extending.lean`), with `checkReductionFrom_soundOn`, that a realized context has a realized case, as its corollary; and `checkCloser`/`checkPlan`, the search's judgement of a plan by its closers (untrusted: the kernel evaluates the syntactic closer only where a leaf names it, `NamedCloser.syntactic`, sound by `checkCloserF_contra_sound`).
- **`Tamalean/Engine/Tactics/RefutationTactic.lean`** — the tactic bridge that enters a goal over non-redundant traces (through the bridge to them, for a lemma over every trace, or refusing it where the bridge does not apply; a lemma against the full attacker first through the bridge to the registry's attacker, `enterFullAttacker`), reflects it and seeds a context (`reflectSeed`); and the entry over every trace of `certify_all_traces`.
- **`Tamalean/Core/NonRedundant/Redundancy.lean`, `Tamalean/Engine/Proof/Checker/RedundancyChecker.lean`** — a model's redundancy criteria (`RedundancyCriteria`, built from `RedundancyStep`s), the statements over the traces they keep (`TraceFormula.HoldsNonRedundant`, `ModuloTheory.HoldsNonRedundant`), the bridge to them for all criteria (`RedundancyCriteria.holds_iff`, `sat_iff`), and the reductions over non-redundant traces (`checkReductionR`, `checkReductionR_sound`, with the search's walk of a plan over them, `checkPlanR`), whose reductions for the criteria (the eager split, the merges, the ordering) take the `KU` and the `KD` they are about under the reduction's pattern, or under patterns that are it after the context's definitions (`logsKUAfter`, `resolveN`).
- **`Tamalean/Engine/Proof/Constraints/Irreducible.lean`, `Tamalean/Engine/Theory/Variants.lean`** — the first step of unification modulo Diffie–Hellman, as checked reductions that know no theory. The constraint `Constraint.irreducible p` is Tamarin's normal-form condition N1 for a branch: the instance of `p`, with the valuation's values normalized first, is a normal form. A carrier records tables of variants (`GTheory.variants`, `SymbolVariants`: for a symbol, cases with argument patterns, side equations, normal-form patterns and a result), each with two laws (`SymbolVariants.Cover`: every application to normal forms is an instance of a case, at normal-form values; `SymbolVariants.Rewrites`: a case that does not keep the application rewrites it); a rewrite theory states the covering law in every closed set of normal forms, and the layer of a model's equations, destructor and ground ones, keeps both (`Core/Theory/VariantsSound.lean`). Two reductions: `variants` (an equation whose side resolves to an application of a symbol with a table, or such an application where it stands, split on the table's cases at new metavariables, a case left out when an argument's equation with its pattern clashes; Tamarin's variants with N1) and `irreducibleEq` (an equation between two irreducible applications of one symbol: their arguments are equal). The kernel checks that the cases cover every solution, never that a case is a unifier; termination is not proved. Diffie–Hellman's table for `exp` has five cases, proved in `Theories/DHGroup/NormalizeSpec.lean` (`expVariants`, `top_expVariants`). A leaf whose irreducible application cannot be one is closed in Lean's context, with the Diffie–Hellman group's lemma set. The closers that compare heads read the tables too: an application normalizes as a case's result does, so its root is one the results of the cases its arguments allow may have (`Checker.tableMayHead`, in `SortedClash.lean`): `verify(…)`, at the head of a ground equation, is `verify(…)` or `true()`, and `'g'^x` is `'g'` or an exponentiation.
- **`Tamalean/Engine/Proof/Checker/DefVariants.lean`** — the split on the variants of a symbol, taken to a term whose normal form a constraint asks for: `defVariants x t` (the definition `?x = t` of a metavariable that is sorted, or that an irreducible pattern mentions) and `sortVariants c` (a sort condition on an application, which a source case leaves). Each case replaces the constraint by the one on the variant's result, where `variants` keeps its equation and every reader would still resolve `?x` to the application. Sound by the table's covering law (`Core/Proof/Checker/DefVariantsSound.lean`, from `variants_extends`); that a case implies the constraint it drops is a property of a table whose cases are instances of the theory's equations. The search takes them where it has no move on an equation (`Search.evaluationMoves`): a fresh name equated with a tower `('g'^~a)^?y` is `DH-neutral`, `'g'` or an irreducible exponentiation, none of which is a fresh name.
- **`Tamalean/Engine/Proof/Checker/SolveFor.lean`, `Tamalean/Engine/Theory/Groups.lean`** — the next step: an equation in a group, solved for a metavariable of coefficient `1` or `-1`. A carrier records groups at symbols (`GTheory.groups`, `SymbolGroup`: an operation, an inverse or none where every element is its own, a unit), each with its law (`SymbolGroup.Law`: `a·a⁻¹ = 1`, `(a·b⁻¹)·b = a`, `1·a = a` up to the normalizer), which the layer of a model's equations keeps, being coarser, and its degree law (`SymbolGroup.DegreeLaw`, below), which it keeps as they normalize the group's symbols as the theory does (`Core/Theory/GroupsSound.lean`). One reduction: `solveFor l r x t` (the context's equation `l = r`, `?x` not in `t`, and `?x·t⁻¹` equal to `l·r⁻¹` modulo the theory as open terms, `openEq`; the equation replaced by the definition `?x = t`, which implies it back). Diffie–Hellman records its exponents (`expGroup`, `expGroup_law`, by coefficients, `expGroup_degreeLaw`), and xor its sums, with no inverse symbol (`xorGroup`, `xorGroup_law`, from its equations, `xorGroup_degreeLaw`), so the equation a chain through `d_xor` leaves at its end, `~r ⊕ ?k = h(…)`, is solved for `?k`; multiset union, which has neither inverses nor a unit, records none. The search reads the solution off the normalizer and never solves for a sorted metavariable. Other coefficients (changes of variables, roots) are not implemented, nor is an equation between sums solved that has no metavariable among its summands; a leaf without a solution is refuted in Lean's context by the coefficients of the exponents, or by the multiplicities of the summands. A group term that faces a term of another degree (its atoms of a kind counted with their signs, `SymbolGroup.degree`, kept by normalizing, `SymbolGroup.DegreeLaw`) is none: the search judges such a leaf closed (`groupConflict`), and the theory's lemmas on degrees close it. The search also counts atoms one by one (`atomConflict`, by the coefficient law, `SymbolGroup.CoeffLaw`, the per-atom form of the degree law, which gives it): for an atom of an equation, the other atoms apart from it (by a negated equation, the clash test, their heads or their sorts) count it `0` times and every other term some integer number of times, so the leaf closes where the greatest common divisor of those terms' counts and the group's modulus does not divide the difference of the atom's counts on the two sides (`?x·?x = ~a`: `2` does not divide `1`); a term sorted as a name counts itself once.
- **`Tamalean/Engine/Proof/Checker/NodeBinding.lean`** — the unification of a new node with its goal (`unifyTerm`, `unifyFact`, `unifyAction`): Tamarin's unification of a rule instance with the goal it solves (`solvePremise`, `solveAction`, `solveChain`), as far as it is valid for every carrier. A parameter of the rule that faces a pattern of the goal is bound to it, which needs nothing of the theory; two applications of one symbol are unified argument by argument where the carrier normalizes argument-wise at the symbol (`GTheory.splitsAt`), so modulo Diffie–Hellman `exp(?y, ?z) = exp('g', ~a)` is kept whole; any other pair is kept as an equation, a parameter with a sort that faces an application too; a parameter that faces two patterns the theory tells apart closes the case. What it finds (`Unified`: the bindings and the equations kept) gives the node's instance, with the parameters left unbound renamed above the context's metavariables, and the equations of the case (`Unified.equations`). It loses no case and finds only what holds, for every carrier (`unifyTerm_sound`), and a pattern with its bound parameters replaced keeps its value up to the normalizer (`Unified.subst_term`, from the congruence of normalization). The reductions that add a node for a goal use it (`unifiedRuleBody`, `chainStepAtBranches`, `chainStepBranches`); nothing is substituted in the rest of the context, where an equation that defines one of its metavariables is read by the context's definitions.
- **`Tamalean/Engine/Proof/Checker/Substitute.lean`** — the substitution of a definition, as Tamarin applies the substitution of its equation store to the constraint system (`substSystem`). The reduction `substitute x t` applies where the context has the equation of the metavariable `?x` with `t`, in either orientation, as a constraint or below symbols at which the carrier normalizes argument-wise (one of `ctxEqPairs`, where the context's definitions are read from), and `?x` does not occur in `t`. Its one case is the context with `?x` replaced by `t` in every other constraint (`Constraint.substitute`): facts, sort conditions, chains, formulas, and the instances of nodes (`Node.subst`), whose premises stay the positions an edge names. The defining equation stays, so the case says exactly what the context says, of the same valuations (`checkSubstituteReduction_iff`), and soundness (`checkSubstituteReduction_sound`) needs nothing of the theory: every constraint is read up to the normalizer, and a pattern with a metavariable replaced by a pattern of its value keeps its value up to the normalizer. Two kinds of constraint may be left as they are, which soundness allows: the normal-form condition, which is about the pattern as written, has `?x` replaced only when the instance of `t` under normal forms is a normal form (`evalNormal`); and a formula in which a binder would capture the replacement (`NNFFormula.captureFree`). The search takes the reduction eagerly, before any other move, for every model (`CriteriaData.eagerSubstitution`, which the option `tamalean.certifySubstitution` turns off for measurements); every checker accepts it under any theory. The case writes every constraint it changes in normal form (`Constraint.substituteNormal`); the head of a term whose normal form the checker declines (`normNodeTerm`) stays as written, and can still be reducible.
- **`Tamalean/Engine/Proof/Checker/KdChains.lean`, `Tamalean/Core/Normalized/DeconChain.lean`** — chains of deconstruction steps, Tamarin's chain goals. The constraint `Constraint.chain s k t l` relates the `KD` conclusion `k` of the step at `#s` to the `KD` premise `l` of the step at `#t`, and means a path of edges under the trace's provider assignment through deconstruction steps (`DeconPath`); `solvePremise` on a `KD` premise adds one from a new node of `irecv` (`kdPremiseBranch`), and `chainStep s k t l` unfolds its first link, an edge that ends it or a deconstruction rule's node with the edge into its `KD` premise (`chainStepAtBranches`). Both are sound on every trace, in the extending form (`kdPremiseBranch_extends`, from `deconPath_of_premise`; `chainStepAtBranches_extends`), and the search takes both for the attacker facts no source abstracts (`Search.rawAttackerMoves`, `Search.chainMoves`), with the chain goals first. A chain's step is a step of the context, recorded from the rule's instance by one function (`stepRecord`), with its key's `KU` logged before it (the exploitation of its premises), so the merges, the ordering, the fresh-names pattern and the cycle closer read it, and the search has the moves for such a step (the merge, and the ordering for every term). The case of a `KD` premise rests on a fact about the registry, that only `irecv` and deconstruction rules conclude `KD` (`kdFromOutputs`), which the kernel decides once per model and the registry's evidence records (`RegistryEvidence.kdFromOutputs`); `chainStep` rests on none.
- **`Tamalean/Engine/Proof/Constraints/ImpossibleChain.lean`, `Tamalean/Core/Proof/Constraints/ImpossibleChainSound.lean`** — Tamarin's impossible chain (`hasImpossibleChain`): a leaf with a chain whose end, after the context's definitions, is an application of an argument-wise symbol that no deconstruction reaches from the chain's start is closed (`impossibleChain`, reading `chainMayReach` with a table of heads). It is sound for a table with the carrier's law and its chain law (`HeadTable.ChainLaw`: a chain ends at a root that sits at an open position of its start), which a registry whose deconstruction rules conclude open subterms has on every trace with the table that opens every position (`chainLaw_of_subterms`), and a registry over Diffie–Hellman has on the traces that meet normal deduction with the table that closes the exponent (`DHGroup.DeductionRequirements.chainLaw`). The table reaches the checker as the requirements' `chains` (`DeductionOrder.Requirements.chains`, which the frontend fills where the kernel confirms the check of the rules), and the closer as the last forbidden pattern of the built-in criteria (`ChainHeads.pattern`, `DeductionOrder.chainPatterns`); a model over xor or multiset union has no table.
- **`Tamalean/Core/FullAttacker/`** — the full attacker, the attacker that also applies destructors: a registry's rules followed by the construction rule of every destructor symbol (`GRuleRegistry.withDestructorConstructions`, Tamarin's `c_sdec`, `c_fst`, …), over the registry's theory and equations (its `ModuloTheory` instance), and the inclusion of the registry's traces in its traces (`Inclusion.lean`: lemmas transfer from it, witnesses and attacks to it, for every formula). The bridge back, for the stuck-invariant formulas (`stuckInvariantB`) on a model meeting `DestructorConstructions.Requirements` (decided per model by the kernel; models without an equational builtin, with or without ground equations, and models over multiset union, over xor and over Diffie-Hellman): the swap of a trace's stuck terms with stand-ins, followed by normalization, a renaming of normal forms when the builtin's normalization commutes with the swap (`Swap.lean`), under which such a formula keeps its value (`RenamingInvarianceSound.lean`); where the attacker's knowledge comes from (`Requirements.lean`, `KUOrigin`; under a theory whose constructions cancel, through its deconstruction rules, `Origin.lean`); the simulation of a trace of the full registry by one of the registry (`Simulation.lean`: rule steps at the swapped valuation, `pub` of a stuck term's stand-in, the walk down a reducing destructor's equation); and the statements (`Bridge.lean`: `ModuloTheory.holds_withDestructorConstructions_iff`, `ModuloTheory.sat_withDestructorConstructions_iff`). The tactics take a lemma stated against the full attacker to the registry's attacker through the bridge, with the model's requirements from their instance (`Instance.lean`: `FullAttackerRequirements`, which the frontend declares for every model it generates that meets them, or the reason it has none, `FullAttackerDiagnostic`), and refuse it, naming the part that fails, where the bridge does not apply; a trace against the registry's attacker lifts by the inclusion. The frontend states a model's lemmas against the full attacker (`tamarinProperty`, the `.spthy` reader), and a lemma proved against it is reused as the lemma it gives against the registry's attacker (`ReusableLemma.ofFullAttacker`).
- **`Tamalean/Engine/NonRedundant/GuardedInvariance.lean`** — the bridge's side condition (`bridgeableB`) and Tamarin's Lemma 19: a bridgeable formula reads a trace only through its `kuFreeLabels` (`TraceFormula.evalT_congr_kuFreeLabels`).
- **`Tamalean/Core/NonRedundant/Merges.lean`** — the merges, Tamarin's normal-form conditions N5↑ and N5↓ (`MergedBy`: no step derives a `KU` or a `KD` fact an earlier step concluded), their redundancy elimination (`mergeEliminate`, which drops the repeated derivations), and what they give on a trace (`kuLogged_unique`, `kdConcluded_unique`: on a non-redundant trace two steps logging one `KU`, or concluding one `KD`, are one step).
- **`Tamalean/Core/NonRedundant/DeconstructionFirst.lean`** — deconstruction before construction, Tamarin's normal-form condition N6 (`DeconstructionFirst`: no step concludes `KD t` after a step concluding `KU t`, and a `KU t` after a `KD t` is a `coerce` unless `t` is transparent), the second pass of the built-in criteria's elimination (`coerceKnown`, which turns construction after deconstruction into `coerce`; the first pass is `DeductionOrder`'s, `RedundancyDeductionOrder.lean`), a check of a registry (`DeconstructionFirst.okB` and `DeconstructionFirst.Requirements`, decided by the kernel per model, with the closed walks down every equation, `walkClosed`), which the completeness statements read, and what the criterion gives on a trace (`kdBeforeKu_of_criterion`).
- **`Tamalean/Engine/Proof/Checker/RedundancyPairing.lean`, `RedundancyPairingSound.lean`, `RedundancyBuiltin.lean`** — pairing, Tamarin's normal-form condition N2, for transparent constructors such as `pair` (`pairingCriterion`: no `coerce` of a transparent application), its redundancy elimination (`pairingEliminate`, which derives the coerced application from its components), the forbidden pattern `illegalCoerce` (a `coerce` of a transparent application, read after the context's definitions off the step's recorded conclusion or premise), and the proof that eager splitting needs (`transparentSplit`, for models whose normalizer brings no argument-wise head to the root, `GTheory.KeepsArgwiseRoots` in `Theory/RootHeads.lean`, and `transparentSplit_normal` with normal construction); `RedundancyBuiltin.lean` keeps what the built-in criteria and the union criteria share (`MergeFacts`, what the merges' evidence needs of a registry).
- **`Tamalean/Core/Proof/Checker/RedundancyNormal.lean`** — normal construction, the part of Tamarin's normal-form condition N1 that concerns construction steps, for a theory whose constructions can cancel to a pair (`normalConstructionCriterion`: no construction at a symbol of the theory concludes a layer atom of its premises), its redundancy elimination (`normalEliminate`: the theory's deconstruction rules replay the constructions back to a coerced term, `kdRoute`, then `coerce`; or the step is dropped when the layer atom is known by construction), the forbidden pattern `kuOffLayer` (a construction that logs the `KU` of a term off the theory's layer: one the context sorts, a constant, an application of a constructor outside the theory), what it needs of a registry (`NormalConstruction.Requirements`, decided by the kernel per model, with the theory's layer-atom law; the frontend declares the package for models over Diffie-Hellman or xor), and the evidence for eager splitting it gives (`transparentSplit_normal`).
- **`Tamalean/Engine/Proof/Checker/RedundancyCommutative.lean`, `Tamalean/Core/Proof/Checker/RedundancyCommutativeSound.lean`** — deconstruction at the first argument of a commutative symbol, for the symbols the carrier records as commutative (`GTheory.commutative`, a rewrite theory's associative-commutative symbols): no step of the attacker's deconstruction rule at the second argument (`CommutativeDeconstruction.criterion`), its redundancy elimination (`CommutativeDeconstruction.eliminate`: such a step becomes the rule at the first argument with the arguments' values swapped, the same transition), what it keeps of each criterion before it in the built-in set (`normalConstructionCriterion_map`, `pairingCriterion_map`), the forbidden pattern `kdSecondArgument`, and the criterion as a step on top of earlier ones (`CommutativeDeconstruction.step`), which the built-in criteria use (`Builtin.deductionCriteria`).
- **`Tamalean/Core/Proof/Checker/RedundancyDeduction.lean`, `RedundancyDeductionSimulation.lean`** — normal deduction at a theory's symbols, a criterion of the models whose theory supplies its requirements (`normalDeduction`, generic in a theory's tests `TheoryDeduction`: constructions that do not cancel, deconstructions the theory admits, no deconstruction of a declared symbol after another), and its elimination with its theorems (`NormalDeduction.eliminate`: a simulation of the attacker step by step that keeps what is known, as `KU` or as `KD`, `Answers`, relative to the theory's closure `TheoryClosure`; `eliminate_valid`, `eliminate_criterion`, `kuFreeLabels_eliminate`); `RedundancyDeductionCriteria.lean` puts it among a model's criteria, right after normal construction (`NormalDeduction.step`, `Builtin.deductionCriteria`), with the proofs that pairing's and the commutative elimination keep it and its forbidden patterns `kdUnadmittedRule`, `kdUnadmittedPremise`, `kdTwice` and `kuCancels`; for Diffie-Hellman the tests, the closures, the tests on patterns and the requirements, which the frontend emits, are in `Tamalean/Theories/DHGroup/Deduction.lean`, `DeductionClosure.lean`, `DeductionPatterns.lean` and `NormalDeduction.lean`.
- **`Tamalean/Core/Proof/Checker/RedundancyDeductionOrder.lean`** — deconstruction before construction (`DeconstructionFirst`, Tamarin's N6) for a model with normal deduction: its elimination builds the counterpart step by step, keeping every fact that is no `KD` and each `KD` as `KD` or `KU` (`AnswersKU`); a `KD` whose `KU` came first is dropped, a destruction that read it moves down the walk (`rebaseOnto`), a deconstruction at a theory symbol that read it is answered by the theory's block (`OrderClosure`; Diffie-Hellman's in `Tamalean/Theories/DHGroup/DeductionOrder.lean`), and a transparent application's `KU` is derived by projecting only what the run does not know (`kuFromKD`); then `coerceKnown`. The criteria with it on top (`Builtin.deductionOrderCriteria`) and the checker's evidence for the ordering (`Builtin.deductionOrderEvidence`).
- **`Tamalean/Core/Proof/Checker/RedundancyUnion.lean`** — union elements, the redundancy criterion of a union symbol such as multiset union: Tamarin's condition on the `KU` of a union, which its `insertAction` enforces (`ElementsFirst`: a step that logs `KU` of a union comes after steps that log the `KU` of each of its elements), its redundancy elimination (`unionEliminate`: each `coerce` of a union is replaced by a derivation that makes its elements known first, `unionDeriveKU`, and the merges' eliminations run again), what it needs of a registry (`UnionElements.Requirements`, decided by the kernel per model, with the carrier's law for the union, `GTheory.UnionCarrier` in `Theory/UnionNormalForm.lean`; the frontend declares the package for models over multiset union, as `Builtin.unionCriteria`, on top of pairing and the merges), and the checker's evidence (`Builtin.unionEvidence`, with its certificate): eager splitting of a logged `KU` of a union into its elements' (`checkKuUnionReduction`, the `Reduction.kuImplicit` reduction at a union).
- **`Tamalean/Engine/Proof/Checker/RedundancyFresh.lean`** — fresh names, Tamarin's forbidden-`KD` condition (`freshNamesCriterion`: no step concludes `KD` of a term without a fresh name), its redundancy elimination (`freshEliminate`: a `coerce` of such a term becomes its construction from public names, `constructKU`, and every other step that reads or concludes such a `KD` is removed), what it needs of a registry (`FreshNames.Requirements`, decided by the kernel per model; the frontend declares the package for the models that pass, those without an equational builtin or ground equations), and the forbidden pattern `kdFresh` (`KD`, in a state or as the recorded conclusion of a step, of a term no instance of which has a fresh name: a ground one, or one that after the context's definitions has no fresh name and public-sorted variables only).
- **`Tamalean/Engine/Proof/Checker/RedundancyPatterns.lean`** — forbidden patterns (`ForbiddenPattern`, a context no non-redundant trace realizes, which the plan checker closes at a leaf hinted to it, `NamedCloser.pattern`) for criteria on single steps, facts and ordered pairs of steps (`ofStep`, `ofFact`, `ofPair`), and for a step or a fact whose shape is read after the context's definitions (`ofStepResolved`, `ofFactResolved`: the shape is given the substitution of the definitions, and the test of the context's public-sorted metavariables, and applies them where its test needs them; a fact is read in a state and as a conclusion of a step, and its author proves that no step concludes it), and for a term whose `KU` a step logs (`ofLoggedResolved`: an attacker's step records no conclusion).
- **`Tamalean/Core/NonRedundant/TraceSurgery.lean`** — the lemmas redundancy eliminations are proved with: rewriting a trace step by step and the simulation lemma for its runs (`GSteps.rewrite`), removal, insertion and replacement of steps, `kuFreeLabels` of rewritten traces, fresh-name uniqueness from `kuFreeLabels`, and the criterion shapes (`StepLocal`, `PairwiseOrdered`, `ConclusionOnly`) with what each pass keeps.
- **`Tamalean/Engine/Search/RefutationSearch.lean`** — the untrusted synthesizer that *constructs* a `Plan`: its move generators and the readers of a context; a search that fails returns the leaves it could not close, with their paths.
- **`Tamalean/Engine/Search/Driver.lean`** — the synthesizer's driver, above the goal reader (`Goals.lean`): the tiers that rank the generators' moves (`rankedMoves`), the fuel, and the search's step at a leaf as its model reads it (`searchStep`).
- **`Tamalean/Engine/Search/Step.lean`** — the greedy search that emits a minimal plan, by steps shaped like Tamarin's (`step`: the contradiction test, the ranked goals, the first goal's move and the simplification of its cases: substitutions in rounds as Tamarin's simplifier takes them (`substRound`), a round taken as one move with its bookkeeping updated once (`roundGo`), and the unification of the step's own equations (`unifyMove?`), none of it charged fuel, with the leaf test asked before each of its moves (`Red.applyInside`) and the whole contradiction test where it ends, as Tamarin's `isFinished`; as a tree of checker reductions, `Steps`), parametric in what the search carries from one step to the next (`StateSpec`) (`goUntil`, `synthPlanE`).
- **`Tamalean/Engine/Search/LeafHints.lean`** — the plan the tactics hand the kernel: the search's plan, or one written by hand, with an explicit leaf for every case (`leafPlanOf`), and the oracle that hints each leaf (`leafHint`): by the first reflected closer, in the search's order, that closes it, on the constraints it needs, which the hint names by position (`closerPositions`); every test of the search is a reflected closer, so the search's plan hands no leaf to Lean's context; and the part of a leaf its proof in Lean's context reads (`leafKeep`).
- **`Tamalean/Engine/Search/SolvedCheck.lean`** — when an open leaf is *solved*: `SolvedForm.firstFailure` tests thirteen conditions on a leaf's context, read after its definitions and between the classes of its slots, and on its certificate (the instances of its steps, which its nodes give), in a fixed order, and returns the first that fails as data (`SolvedForm.Failure`, one constructor for each way a condition fails); `solvedB` says that none does. The conditions are Tamarin's notion of a solved constraint system, as far as a context records it: equations and sorts, the classes of the slots and the instances of the steps, the layout, supplies, observed actions, attacker facts, formulas, the four redundancy criteria, and that the trace read off the leaf's graph replays, generates each fresh name once, meets the criteria and keeps the leaf's statements that no step lies between two slots (`traceFailure`). A chain that has not ended and was not unfolded fails the condition on attacker facts (`openChainAt`), but, where the criteria order deconstruction before construction, one that starts at a message variable, whose start the condition on that criterion reports as a `KD` of a message variable, as Tamarin's forbidden chain. Two edges that edge uniqueness makes one fail the condition on supplies. Total and structural, so the kernel evaluates it. Nothing is proved about the check itself yet: it is the definition that the solved-form theorem (a solved leaf has a valid non-redundant trace that realizes it) and progress (a leaf that is neither solved nor closed has a move the checker accepts) will be stated on. Of the first, the last step is proved (`Builtin.realized_of_realizesB`, `Tamalean/Core/Search/SolvedFormSound.lean`): a trace that replays, generates each fresh name once, passes the built-in criteria and realizes the leaf's context under the valuations the construction recorded is a valid non-redundant trace that realizes the leaf; that the construction's trace passes these checks on a solved leaf is what `Tamalean/Test/Search/SolvedCheck.lean` tests, by the kernel, on every open leaf of the corpus.
- **`Tamalean/Engine/Search/SolvedForm.lean`** — what the construction of a trace and the solved check share: the redundancy criteria decided on a witness (`Witness.nonRedundantB`), the certificate of a leaf (its nodes' instances), the valuation of its metavariables, the classes of its slots and their depth-first order (`layoutOrder`).
- **`Tamalean/Engine/Search/Layout.lean`** — the construction of a trace from an open leaf, untrusted and total: the trace read off the leaf's graph (`SolvedForm.laidTrace`), as Meier's and Schmidt's theses read a trace off a solved constraint system. Each class of slots is one step at a position of its own: a class with a node its node's step, a class without one that observes a `KU` the attacker's derivation of it (`pub`, `gen_fresh` after an `fr` in front, the construction rule) or a copy of a node step that logs it, a class with neither a dummy `fr` of a name of its own; the classes in the depth-first order of the orderings of the leaf's expansion. `SolvedForm.laidRealization` says how the trace realizes the leaf (`Witness.Realization`): the value of each metavariable, the time point of each slot (its class's position), and the providers read off the edges. `SolvedForm.build` and `buildRealized`, which `certify` and the tests call, return them. Nothing is searched for.
- **`Tamalean/Engine/Search/Elimination.lean`** — the trace `certify` reports: the trace built from a leaf, run through the redundancy elimination of the criteria the statement is over, or the model's for a lemma over every trace (`eliminateWitness`; the elimination is the proof library's, passed in by the tactic, by name), and reported instead where that changes it and the Boolean the kernel evaluates is true on the result; otherwise the trace as built, with why where the result is rejected.
- **`Tamalean/Engine/Normalized/ConstraintEval.lean`** — a constraint decided on a witness under given valuations (`Constraint.holdsB`), as `Constraint.holds` states it: a formula by the witness evaluator `evalG` (and the statement that no step lies between two slots by what it says), a fact in a state on the state the replay reaches, what a step has on the step, a chain between two positions by a walk back from its end along the provider assignment (`Witness.pathB`); `Witness.realizesB` for a context. Sound (`Constraint.holds_of_holdsB`, `ctxRealized_of_realizesB`, `Tamalean/Core/Normalized/ConstraintEvalSound.lean`), and not complete: a formula `evalG` does not decide is not found to hold.
- **`Tamalean/Engine/Search/Goals.lean`** — the open goals of a leaf (`SolvedForm.openGoals`), read as the solved check reads a leaf: through its expansion, after its definitions, between the classes of its slots, with its nodes' instances. A reader for each kind of goal (the constraint graph, supplies, observed actions, attacker facts, formulas, the normal forms of the criteria) lists every goal of its kind, in the order the check finds them; the check reports the first of each (`Goal.failure`), and the search is to take its moves from the same goals. The check's other conditions (equations and sorts, the steps' instances, the trace) are not goals. `Tamalean/Core/Search/GoalReader.lean` proves that each condition that reads goals equals its search for a first failure, the form the proofs read, and that a solved leaf has no open goal.
- **`Tamalean/Engine/Search/SearchGoals.lean`** — why a search fails, built on the solved check: a leaf is solved, or its report names the first condition it fails and what the search has for it: out of fuel, a gate that withholds the move (a missing source, a bound), a move the checker accepts and the search does not propose, or none, and then the search is *stuck*, with the reason where that is a known gap or the leaf is outside the fragment the check is designed for. The goal table of a leaf, computed by running the move generators' own gates (Tamarin's `openGoals`), says which gate withholds a move, and orders the leaves a trace is built from. Reports come with the path to the leaf and the leaf drawn by `RefutationGraph.lean`, the visualizer's graph model.
- **`Tamalean/Engine/Tactics/RefutationInteractive.lean`** — `certify` (and `certify_leaf` for one leaf), the search tactic: it runs the synthesizer compiled, over non-redundant traces, hands the kernel only the plan it found, with an explicit leaf for every case, each closed by the reflected closer of its test, and closes in Lean's context the leaves the search hints there, those of a theory's two tests without one (`closeWithLeafPlan`); `certify_all_traces`, the same over every trace, which only proves; the tactics that take a plan by hand (`check`, `check_open`, `check_open_partial`); and the step tactics (`chase`, `refute`, `rstep`, …), which work over non-redundant traces, keep every case of a reduction and close at once those the search's syntactic closer judges closed, by that reflected closer (`NamedCloser.closes`).
- **`Tamalean/Engine/Tactics/LeafAutomation.lean`, `Tamalean/Core/Proof/Leaves/`** — a leaf in Lean's context: `Leaf.ctxRealized_elim` turns a leaf `CtxRealized registry dt ctx → False` into its constraints as hypotheses over a valuation of normal forms, in one step for every context; the prelude (`realize`) states them as terms, unfolded, and the kernel checks the unfolding; `grind_leaf` then runs `omega` and `grind` restricted to the translation lemmas (the attribute `tamalean_leaf`) and the lemma set of the registry's theory (`Leaf.LeafTheory`, which the frontend emits for a model over `diffie-hellman`, `multiset` or `xor`; `Tamalean/Theories/DHGroup/Leaves.lean`, `Tamalean/Theories/Multiset/Leaves.lean`, `Tamalean/Theories/Xor/Leaves.lean`), with pinned limits; every tactic closes the leaves of its plans in Lean's context so.

## 2. Embedding: property modulo E, deep proof

**The property is a deep formula, read modulo the theory.** A user writes
`tamarinProperty All A B s #i. Secret(A,B,s)@i ==> (¬∃#j. K(s)@j) ∨ …`,
which elaborates to `ModuloTheory.Holds registry.withDestructorConstructions φ`:
`φ` is a deep `TraceFormula`, `registry.withDestructorConstructions` is the model's
full registry, whose attacker applies every function symbol, destructors included,
as Tamarin's does, and `Holds` reads `φ` over `E`-classes of its traces, with no
normalizer in the statement (`DSL.lean`, `ModuloTheory.lean`,
`FullAttacker/Registry.lean`). The `.spthy` reader states a file's lemmas the same
way. The tactics take the statement to the registry's attacker, where the search
and the checker work, with `ModuloTheory.holds_withDestructorConstructions_iff`
(the model's requirements from the instance the frontend declares, the formula's
side condition by evaluation; a lemma it does not take, such as one on `KU`, is
refused, and is stated explicitly against the registry's attacker), and
rewrite it with `ModuloTheory.holds_iff`, which spends the registry's
faithfulness to `E`, into the checker's reading and unfold that into an
ordinary Lean `Prop` over `registry.actionAtIdx dt (…) i`, real `∀/∃/∧/∨/¬`,
real `Nat` timepoints.

**Redundancy criteria are an add-on for proof search.** A model may declare
classes of attacker derivations it rules out because an equivalent derivation
always remains (`RedundancyCriteria`, `Redundancy.lean`); the traces they keep are
its *non-redundant* traces. Each criterion (`RedundancyStep`) ships a redundancy
elimination with trace-level facts only: it keeps the trace valid, establishes the
criterion, keeps the earlier criteria, and keeps the labels that are not `KU`
actions. For a *bridgeable* formula — no `KU` action, every time quantifier
guarded, closed (`TraceFormula.bridgeableB`) — that is to make holding on every
trace and on every non-redundant trace the same (Tamarin's Lemma 19), so that the
tactics may refute such a lemma over non-redundant traces, where the search and the
checker may use what the criteria rule out (the search's `checkPlanR`, which accepts
every plan `checkPlan` accepts, also closes a leaf by a forbidden pattern of the criteria, splits a
logged `KU` of a pair into its components' and of a union into its elements', merges
two slots that log one `KU` or
conclude one `KD`, and orders a deconstruction before a construction of one term, when
the checker has the evidence for the criteria, `ReductionEvidence`, `Reduction.kuImplicit`,
`Reduction.kuUnique`, `Reduction.kdUnique`, `Reduction.kdBeforeKu`; their proofs are the
evidence's certificate, `ReductionEvidenceSound`). The bridge is proved for all criteria
(`RedundancyCriteria.holds_iff`, from Lemma 19 in `GuardedInvariance.lean`), and
the tactics cross it for every model's criteria. Every generated model registers
one set of built-in criteria (`Builtin.criteria`): normal construction,
normal deduction, pairing, with eager splitting, the merges, deconstruction at the first
argument of a commutative symbol (no step of the rule at the second argument of `mult` or
`⊕`, which does what the rule at the first does, so a chain step has no case for it), and
deconstruction before construction with fresh names; the criteria about a theory never apply
to a model without its symbols. A model that fails a requirement of the set gets an error from
the frontend and no criteria. The one exception is a model over multiset union, which registers
union elements on pairing and the merges (`Builtin.unionCriteria`), until deconstruction before
construction is proved under a union: the elements of a known union are known before it, and
`certify`'s search splits a logged `KU` of a union into its elements' as soon as it appears.
Such a model's default sources
are the exposure analysis's (`ExposureCover.lean`), which the frontend registers: the
analysis follows a name through the attacker's union deconstruction by the converse of the
carrier's exposure law at a union (`Exposure.UnionExposure`). The
soundness of
a lemma over every trace never depends on the criteria.

**Which traces a tactic works over follows from the tactic.** `certify` and the
tactics that work by hand (`check`, `check_open`, `check_open_partial`,
`refute_enter` and the step tactics) search and check over non-redundant traces
only: a statement over them (`ModuloTheory.HoldsNonRedundant`) is entered as it
is, and a lemma over every trace through the bridge, so its proof goes through
the bridge and `checkLeafPlan_sound` (a plan) or `checkReductionR_step` (a step)
whatever the plan uses. `certify` searches over
those traces, merging repeated knowledge, ordering deconstruction before
construction and splitting pairs eagerly as Tamarin does, and closing a leaf by a
forbidden pattern of the criteria. Where the bridge does not apply (a lemma that
mentions `KU`, has a time point that no action or equality with a guarded time
point guards, or is not closed), these tactics refuse the goal before any search,
and name the reason and two ways forward: state the lemma over the model's non-redundant traces, Tamalean's
counterpart of Tamarin's reading of it, or prove it over every trace with `certify_all_traces`.
That tactic runs the same search without criteria and has the kernel check its
plan with `checkLeafPlan` and no criteria (`checkLeafPlan_sound_all`); it only proves, and builds no trace, and its
search stops at the first leaf with no move, which its report names. A lemma stated against
the full attacker (`registry.withDestructorConstructions`) is taken to the
registry's attacker before any of this, by every tactic, through the bridge to it,
or refused with the part of its side condition or of the model's requirements that
fails (`LIMITATIONS.md` §3). A goal that a trace
proves (`Sat`, `¬ Holds`, and their counterparts over non-redundant traces) is
`certify`'s: the trace is searched for over non-redundant traces, and a
non-redundant trace is a trace, so such a goal may mention `KU`.

**So do the sources a tactic may use.** A source says where a fact can come
from, and its certificate says that its cases cover every producer: on every
valid trace (`CertifiedGraphSources`), or on the valid traces a model's criteria
keep (`CertifiedGraphSourcesOn R.NonRedundant`, `GraphSourcesSound.lean`), where a
source may leave out the cases the criteria rule out. `checkLeafPlan_sound_graph` takes
the second, which the first gives, so `certify` and the tactics that work by
hand use sources of either kind, a model's `DefaultGraphSourcesUnderCriteria` before
its `DefaultGraphSources`. `checkLeafPlan_sound_all_graph` takes the first, so
`certify_all_traces` uses the `DefaultGraphSources` alone and refuses a source
certified under the criteria only.

**The proof is deep (reified data), checked by reflection.** Inside the `check`
tactic the negated consequent of the unfolded `Prop` is *reflected once* into a
deep `TraceFormula` (`reflectFormula`), normalised to NNF, and seeded — together
with the reflected antecedent observations — as a `Ctx = List (Constraint Sig)`.
A faithfulness bridge (`proveFormulaEvalIff` : the reflection evaluates back to
the shallow Prop) is proved by `simp` at reflection time. From that point on
**all proof structure is deep data**: a `Plan` is a finite tree whose internal
nodes are `Reduction`s and whose leaves are explicit, each hinted (`LeafPlan`), and
`checkLeafPlan` walks it, returning the leaves hinted to Lean's context as
obligations. `checkLeafPlan_sound` (one lemma) turns `checkLeafPlan … = some leaves`
on a *realised* seed, with each leaf refuted, into `False`. So the spine of the
proof is **proof-by-reflection over a deeply-embedded proof object**, discharged by
the kernel's evaluation of `checkLeafPlan` (`decide`) + `checkLeafPlan_sound`, which
closes each leaf of `certify`'s plans by the reflected closer of its test, and the
leaves hinted to Lean's context are proved there, by `omega` and `grind`, one
auxiliary theorem each. The kernel keeps what it evaluates until the end of the declaration
it checks, so a plan of more nodes than `tamalean.kernelPieceNodes` (200) is checked in pieces:
whole cases of its reductions are cut out, each checked in an auxiliary theorem of its own from
the supply and the context the checker reaches it with, written out (`checkLeafPlanFrom`), and
the case is a leaf of the plan above it, closed by that theorem
(`checkLeafPlanPiece_sound_relaxed`: the pieces are checked without the rule that a marking of a
construction node closes its branch, so a case below a marking may be cut out); what the kernel
keeps for each declaration's check then grows with its piece only. (The opt-in development mode
`tamalean.nativeCheck` has compiled code evaluate the plan check instead, as `native_decide`
does.) Every tactic that
takes a plan does so, over non-redundant traces with the reductions the criteria
add, and over every trace for `certify_all_traces` (`checkLeafPlan_sound_all`); a
step tactic re-derives its one reduction (`checkReductionR_step`).

**The traces are Tamarin's, with two documented differences about fresh names**
(`LIMITATIONS.md` §3.1). The attacker's `fr` rule logs a built-in action
(`[] --[Fresh(~x)]-> [Fr(~x)]`, where Tamarin's logs none), and trace validity
(`GDetailedTrace.FreshUnique`: a name is generated at most once) is stated on that label,
where Tamarin's DG4 states it on rule instances. Refinement proofs need both on the
observable trace. On every registry that passes the check `frFromFreshB` the two readings
coincide (`GRuleRegistry.freshUnique_iff_freshInstanceUnique`). Every registry the frontend
builds passes it (`GRuleRegistry.frFromFresh_of_default`), so, as far as fresh names go, no
case-study statement means anything other than what it means in Tamarin, and the reasoning about `Fr` facts
(`Freshness.lean`) uses DG4 as a theorem. In a refutation context the action shows up as
the observation that every `fr` step the chase adds carries, printed `FreshBuiltin(…)`.

**The attacker lacks one kind of Tamarin's rules**: a construction rule for a destructor
symbol (Tamarin's `c_sdec`, `c_fst`, …), with which Tamarin's attacker builds stuck terms such
as `sdec(m, k)` for an `m` that is no encryption under `k`. The attacker that has them is a
model's full registry (`GRuleRegistry.withDestructorConstructions`,
`Tamalean/Core/FullAttacker/`): every trace of the model is one of its traces, so a lemma that
holds against it holds against the model's attacker, and a witness or an attack on the model is
one on it, for every formula (`Inclusion.lean`). Conversely, a stuck-invariant lemma (no `KU`
action, guarded time quantifiers, constructor-only patterns, no quantifier over public names)
holds against it exactly when it holds against the model's attacker, and the same for witnesses,
on a model that meets `DestructorConstructions.Requirements`, decided per model by the kernel
(`ModuloTheory.holds_withDestructorConstructions_iff`, `Bridge.lean`): MinimalPSK and
`minimal.spthy` and a model with `builtins: signing` do, and models without an equational builtin
can, with or without ground equations; so do models over multiset union, over xor and over Diffie-Hellman. For those, the statements are Tamarin's in this respect too
(`LIMITATIONS.md` §3), and the tactics prove a lemma stated against the full attacker through the
bridge, with the requirements the frontend declares as an instance. The frontend states a model's
lemmas against it (`tamarinProperty`, the `.spthy` reader), so that is what the theorems of the
examples and the case studies are about; a lemma on `KU`, which the bridge does not take, is
stated explicitly against the model's attacker (MinimalPSK's three lemmas on the payloads the
attacker knows, `dh.spthy`'s sources lemma `types`).

Why the statement is modulo `E` and the proof deep: the statement is what the
theorem means, so no normalizer may occur in it; the proof steps are deep so
that (a) acceptance is a decidable Bool with a single soundness theorem (no
per-step tactic trust), and (b) an untrusted synthesizer can search the exact
same object the kernel will check.

## 3. The deep proof steps (refutation plans)

`Reduction` is the reified vocabulary of *sound trace-metatheory primitives*:
`freshUnique` (fresh-value uniqueness: the steps that take one name are one, and so are
the steps of `fr` that generate it), `chainUnique`/`consumerCollide`
(linear-lineage collision), `solvePremise`/`edgeUnique` (a premise solved by an
edge from the step that supplies it, or by the case of a graph source
where one applies; two edges into one premise, or out of one
linear conclusion, made one), `solveAction` (an action solved at its slot: by the
rules that can log it, or by a graph source or a source table's entry where one applies, or, at a node, by the node's actions; Tamarin's `solveAction`),
`splitEq`/`splitAtoms` (case splits on equality
modulo the theory), `nodeEq` (two rule instances
that are one step: two nodes, parameter by parameter), `splitNotBefore` (the case split of a negated ordering),
`instantiate` (a seeded lemma's, or any context universal's, leading
universals at bindings the plan supplies),
`rewriteObserved`, `decomposeTermEq` (also on the sides of an
equation after the context's definitions are substituted),
`variants`/`irreducibleEq` (an equation solved by the variants of a symbol in
the carrier's table, Diffie–Hellman's `exp`: with the normal-form condition as
the constraint `Constraint.irreducible`, and the decomposition of an equation
between two irreducible applications),
`defVariants`/`sortVariants` (the same split on a definition or on a sort
condition on an application, which the cases replace),
`substitute` (a definition `?x = t` of the context applied to every other
constraint, the defining equation staying; Tamarin's `substSystem`),
`decompose/openExists…` (logical bookkeeping), and `solvePremise` on a `KD` premise and
`chainStep` (where a `KD` premise comes from: the reception of an output and a chain of
deconstruction steps, each a step of the context; the search takes both for an attacker fact
no source abstracts). Those that rest on a
fact about the registry's rules (the uniqueness of
fresh names, `solvePremise` on a `KD` premise, the exploitation of a new node's premises) read it from the registry's evidence (`RegistryEvidence`),
which the frontend decides once per model. For each, `checkReduction registry ctx r :
Option (List (Ctx Sig))` **computes the successor contexts** — including all
fresh metavariables and time slots — or rejects. The fresh names come from a supply (`Supply`:
the next metavariable and the next slot), which only grows: `checkReductionFrom registry
next ctx r : Option (List (Supply × Ctx Sig))` takes the supply of its context and gives each
case its own, the plan checker carries it down a plan from the ceilings of the plan's root
(`checkLeafPlanFrom`), and `checkReduction` starts from the ceilings of its context. Every
reduction that adds a step adds it as a
node (`Constraint.node`: its rule and instance), with its side conditions and actions next to
it. A node added for a goal has the instance that the unification of the rule's pattern with
the goal gives (`unifyTerm`, `NodeBinding.lean`): a parameter that faces a part of the goal is
that part, the equation of two applications is decomposed only where the carrier normalizes
argument-wise, and only the equations the unification keeps are recorded. A node's premises are
exploited, as Tamarin inserts a node (`withExploit`, `Exploit.lean`; sound by
`withExploit_extends`, which extends the valuation at the new slots only): a `KU` premise is
logged before the step, an `In` premise gets the `isend` step that sent it, with its edge and its
own `KU` logged before it, and an `Fr` premise the `fr` step that generated it, with its edge,
under the registry's evidence (`kuLogged`, `inOnlyFromSend`, `frOnlyFromFr`). What a node records, a step's rule, premises and conclusions, each reads off the node, whatever its
rule, and the rest off the context's expansion (`Ctx.expand`, which drops the nodes; sound by
`Ctx.expand_holds`),
and every case extends the context itself (that of `substitute` is the context with a
metavariable replaced). The search judges a leaf closed by
its closers, run compiled and untrusted: `checkCloser` recognises a
small set of contradictory shapes (complementary atoms, universal-negative vs
observation, rule mismatch at equal slots, fresh = function, the or-escape);
`checkCloserT` adds shapes decided modulo the equational theory
(`clashEquation`, `openContra`, `sortedClash`, `atomDistinctClash`, the
occurs check `occursClash`, below the symbols at which the theory normalizes
argument-wise and the applications the context says are irreducible, and `irreducibleClash`, an irreducible application that cannot
be one) and ordering contradictions: a time-guarded universal against an observation
ordered before its guard (`timeGuardClash`), `¬(#a < #b)` against an
ordering that proves `#a < #b` (`orderClash`), a cycle among the `<` atoms,
taken between the classes of the slots that the `=` atoms identify
(`cyclicOrder`, Tamarin's `Cyclic`), `¬(#a = #b)` for two slots of one
class (`slotEqClash`), and a slot ordered strictly between two that no step
lies between (`adjacentClash`).

`checkLeafPlan`/`checkLeafPlan_sound` and the leaves' proofs are the whole
trusted surface on this layer. Each new reasoning primitive is: one verified
lemma + one `checkReduction` arm + one soundness arm. Adding a primitive never
enlarges the closers the kernel evaluates or the trust story.

A `LeafPlan` has an explicit leaf for every case of every reduction, so no
closer runs on a case that is not a leaf, and each leaf has a hint the search
decides (`Search.leafHint`): by one named closer on the constraints at the
positions the hint names, which is all the kernel evaluates there
(`checkLeafPlan`, `checkLeafPlan_sound`), or in Lean's context, where the leaf's
constraints become hypotheses (`Leaf.ctxRealized_elim`) and `omega`, then `grind`
with the translation lemmas, close them. The search judges a leaf closed by its
tests, run compiled, and every test has a named closer, the search's own
definition with its soundness theorem, but the two of a theory with a table of
variants or a group (the irreducibility test beyond heads, the group
conflict): the hint sends a leaf to the first named closer that closes it,
under every theory, and to Lean's context only a leaf of those two. A plan
written by hand gets its leaves the same way; one the search does not judge
closed goes to Lean's context too (`check_open`). Every leaf of the plans of
MinimalPSK and of the Diffie–Hellman case study goes to a named closer
(`LIMITATIONS.md` §4.1).

## 4. What is left to tactics (the shallow parts)

Three distinct shallow roles, none of which is the "real" proof search:

1. **The reflection bridge** (`RefutationTactic.lean`):
   rewrite a `tamarinProperty` with the bridge from the full attacker to the
   registry's, then with the bridge to non-redundant traces (or, for
   `certify_all_traces`, with `holds_iff` alone), intros, unfold, reflect the
   goal, build the seed `Ctx` + realisation witness, `mkDecideProof`
   the `checkLeafPlan … = some leaves` equation, apply `checkLeafPlan_sound`, wrap in
   `Classical.byContradiction`. This is glue, not search — it is linear in the
   goal, and it is the same for every property.
2. **Leaf discharge in Lean's context** (`grind_leaf`, `check_open`, and every
   plan-taking tactic at a leaf of a plan by hand that no test of the search closes):
   per leaf hinted there, state the constraints as hypotheses over a valuation of normal forms
   (one lemma, `Leaf.ctxRealized_elim`; the kernel checks the unfolding, no
   `simp` runs) and run `omega`, then `grind` restricted to the translation
   lemmas, under pinned limits. Shallow Lean-context reasoning, deliberately
   confined to the leaves.
3. **The synthesizer** (`RefutationSearch.lean`, `Driver.lean`): the *untrusted* backward
   search that constructs a `Plan`. It searches **in the checker's own state
   space** — a context with its supply of new names, as the plan checker carries it down a
   plan; `checkReductionFrom` is the transition (`checkReductionFromR` over
   non-redundant traces, which also splits pairs, merges repeated knowledge and orders
   deconstruction before construction),
   `checkCloserT` the leaf test (and, for `certify` over non-redundant traces, the
   criteria's forbidden patterns: `checkCloserR`) —
   so the reductions of any plan it emits are ones the kernel's checker
   accepts, by construction, and its leaves are those the search judges closed. It contributes
   only *choice*: a move ranking, and a driver that runs one greedy search,
   once — it commits to the first applicable move, only the checker's case
   splits branch, nothing is undone and nothing is retried. For every model
   it first substitutes a definition the
   context has (`substitutionMove?`, the reduction `substitute`), as Tamarin's
   simplifier applies its substitution before anything else, in rounds: the
   definitions after it, one after another, with no test in between (`substRound`), taken as
   one move whose bookkeeping is updated once, where the round ends (`roundGo`), with its
   bookkeeping following (`Memo.substitute`): what a path has chased stays
   chased under the new spelling, and a premise an edge solves stays solved.
   A substitution is dropped from the plan where the steps below it check on
   the context as it was, spelled as before it (`respell`), so a plan keeps
   only the substitutions its steps need. Before every other move
   it identifies two steps that consume one fresh name, and two steps of `fr`
   that generate one (`freshUnique`, then `nodeEq` for the equations between
   the two rule instances), as Tamarin's simplifier enforces the uniqueness of
   `Fr` facts (DG4, DG3) and unifies the instances of the nodes it merges, and a step
   that takes one fresh name twice, or two steps of different rules that take one,
   is a closed leaf (`freshTwiceClash`);
   it merges two slots logging one `KU`, orders a `KD` before a logged `KU` of
   one message at every slot (for a `KD` that a step concludes, of every message,
   a variable too), and splits a logged `KU` of a pair over
   non-redundant traces, as Tamarin's simplifier and its `insertAction` do
   (`eagerMoves`: the terms are compared after the context's definitions, as
   Tamarin compares them after its substitution), and
   instantiates the context's guarded universals — the
   negated goal's and those of lemmas seeded with `certify … with [lemmas]` (or a
   model's `DefaultLemmas`) — as Tamarin's simplifier does. It solves a
   premise at its position in a node (`solvePremise`), and a logged `KU` by its
   origin (`solveAction`), as Tamarin solves its goals; it restates no fact
   along an equation and chases no fact outside a node. Where no other move
   is accepted, it takes the moves a leaf still needs to be a trace: an
   equation solved on its substituted sides, the origin of an action observed
   at a step that is none of its instance's, the split of a negated ordering
   left open, and the solution of a premise position that no step
   supplies. This is the "shallow proof
   search": it produces a certificate, it is never itself part of the trusted
   proof.

Correctness rests only on `checkLeafPlan_sound` (`checkLeafPlan_sound_all`, for
`certify_all_traces`) and `checkReductionR_step` + the reduction lemmas (+ for a `tamarinProperty`, the
bridge from the full attacker, the
faithfulness proof `holds_iff` spends, and, except for `certify_all_traces`, the
bridge to non-redundant traces) + the Lean kernel. The search, the reflection `simp`s (re-checked by the kernel), and the
leaf tactics (emit kernel proofs) add nothing to the TCB: every tactic puts
only the search's answer, a literal plan or reduction, into the proof, so no
search code appears in any proof term. All shipped theorems are axiom-clean:
`propext`, `Classical.choice`, `Quot.sound`. The one exception is opt-in: with
`set_option tamalean.nativeCheck true` (a development mode, off by default),
the tactics that close a goal with a plan have compiled code check it instead
of the kernel, so the proof trusts the Lean compiler — `#print axioms` lists a
`native_decide` axiom, and every use logs a warning. No shipped theorem uses it: CI
checks the axioms of every declaration (`scripts/guards/AxiomGate.lean`) and rejects the
option outside its own test. What a theorem means rests, besides, on the definitions it is
stated with (the trace semantics modulo the theory's equations, the attacker's rules, each
builtin's equations), and, for a model the frontend reads, on the frontend's translation of the
model and its lemmas into Lean, which no theorem relates to the `.spthy` text.

## 5. Performance analysis

The headline puzzle — *"synthesis is multiple seconds despite not being
kernel-checked"* — resolves cleanly once the costs are separated. Measured on
`minimal.spthy`, weak nonce secrecy, 74-node plan:

| Component | Time | Kind |
|---|---|---|
| Greedy search (interpreted, produces the 74-node plan) | **< 1 ms** | untrusted |
| `checkPlan` on the plan (interpreted) | **< 1 ms** | — |
| `native_decide` on `checkPlan … = true` (compile + run) | **~2.7 s** | ahead-of-time **C compilation** of the checker; run is < 1 ms |
| Lean process + library import (per standalone invocation) | **~2.4 s** | fixed overhead |
| `check`/`check_open` tactic (kernel `decide` of `checkPlan`) | ~7 s / ~20 s | kernel reduction |

*Since this was measured,* the search, the checker and the tactics have been compiled to
native code (the library `Tamalean.Engine`, with `precompileModules`): under `lake build`, `lake lean` and the editor the search
and the checker run natively rather than interpreted (plain `lake env lean`
still interprets them). On the heaviest DH file the search went from about 35 s
to about 4 s; kernel checking is unchanged, and loading the native library adds
about 1.5 s of import time per file. A model's own definitions are in its file and stay
interpreted; the comparison of two of its symbols, which the search makes at almost every step,
ran in the interpreter too until the frontend gave the model's signature a compiled one
(`Engine/Syntax/EnumDecEq.lean`). With the same plans, the 109 files of the test suite that run
a search took 821 s instead of 844 s in all (`dh.spthy`'s security lemmas 15.4 s instead of
17.3 s, `Test/Attacker/XorGap.lean` 4.1 s instead of 5.5 s); where the search dominates, as for a
lemma of a WireGuard model (not in this repository) at fuel 26 with source tables, it took 24 s
instead of 86 s. `check_open`'s leaves no longer run `simp`: on
the hand plan of `Tamalean/Test/Checker/CheckVsCheckOpen.lean` a leaf took 0.40 s of
`simp`, and its realization, `omega` and the kernel's check of its theorem now take
about 20 ms; on a leaf of `certify`'s MinimalPSK plans, `grind` takes about 24 ms
(`Tamalean/Test/Tactics/GrindLeaves.lean` times them). Since `certify`'s plans have an explicit
leaf for every case (§3), the kernel no longer runs the syntactic closer on every case of every
reduction, nor the chain of closers at a leaf: on `Examples/Minimal/CertifiedProofs.lean` its
check takes 3.9 to 4.3 s instead of 15.2 to 15.4 s, and the file 151 to 153 G instructions
instead of 224 G; on `dh.spthy`'s security lemmas 5.6 to 6.6 s instead of 27.8 to 29.2 s, and 279
to 283 G instead of 407 to 408 G (against `main` at `f9ef0ab`, three runs each; the seconds on a
machine shared with other work, the instructions within 1%). The leaves closed in Lean's
context cost `grind` about 23 ms each on MinimalPSK and 34 to 39 ms on DH, from the constraints a
closer reads; with every leaf closed by its reflected closer instead the two files took 154 G and
211 G (a measurement option, removed with the generic closers' kernel versions). Since every
tactic hands the kernel such plans, the three lemmas over every trace of `CertifiedProofs.lean`
(`certify_all_traces`) no longer run the closers in the kernel either; the two files cost the
same within the precision of these measurements (151 to 152 G and 3.9 to 4.3 s; 279 G and 5.7 to
6.1 s).

**So the search is not the bottleneck — it is sub-millisecond.** The
multi-second cost is entirely in *turning a found plan into a kernel-checked
proof*:

- `native_decide` recompiles the verified checker (and its transitive deps) to
  C on each use; that compilation, not execution, is the ~2.7 s. (Measured
  again with the core compiled to native code: compiled checking of `certify`'s
  nonce-secrecy plan, through `tamalean.nativeCheck`, takes about 25 ms
  including compilation, against 10.9–11.5 s in the kernel.)
- `decide` (the `check` tactic, as it was) instead reduced `checkPlan` in the **kernel**,
  which for the larger plans is the ~7–22 s we see; a prior session showed the
  *Meta*-level evaluator is far worse (gigabytes), so the checker is walked via
  `Kernel.whnf` where a tactic must inspect it.
- Either way the cost is inherent to **foundational** verification: a trusted
  proof must re-run `checkPlan` in a trusted evaluator. This is precisely the
  Yolo "lazy proof reconstruction" tradeoff — the fast (untrusted) phase is
  cheap; the certificate check is the price of soundness.

Two separate performance issues, both understood:

1. **DFS blow-up.** When the greedy pass failed to close a goal, the
   iterative-deepening DFS fallback backtracked over a large space and could
   run for minutes. This was a *heuristic* failure, not a checker cost — see
   §6. The fallback has since been deleted: the search is one greedy pass, run
   once, with no restarts and no backtracking, so a goal it cannot close fails
   after that one pass.
2. **`native_decide` compile overhead** dominated the acid tests (the Phase A
   `native_decide` checks of synthesized plans, since deleted: `certify`
   superseded them). Every tactic now works the way this called for, as
   `certify` does: the plan is searched by compiled code in the elaborator
   (`evalExpr`) and only the final plan check (`checkLeafPlan`) and the leaves' proofs are
   kernel-checked. No tactic uses
   `native_decide`, except in the opt-in development mode `tamalean.nativeCheck`.

Questions we would value an expert view on:
- *(Settled.)* Is `native_decide` vs kernel `decide` the right default for
  shipping these proofs, given the checker is a large computable function? The
  kernel checks every shipped proof; `tamalean.nativeCheck` offers compiled
  checking only as a development mode, for iterating on a slow proof.
- Is proof-by-reflection at *plan* granularity the right altitude, versus
  replaying reductions as tactics (cheaper per feature, no decidable
  acceptance, corpus-wide sensitivity to tactic drift)?
- Can the checker be structured for cheaper kernel reduction (it is written to
  be `whnf`-friendly, but is large)?

## 6. Open frontier

The synthesizer (`certify`) now closes every trace lemma of `minimal.spthy`
that holds, full nonce secrecy and the agreement lemmas included
(`Tamalean/Examples/Minimal/CertifiedProofs.lean`, and on the model read from the
file, `Tamalean/Test/Spthy/MinimalSpthy.lean`, over the sources the frontend derives
from the registry; three lemmas on `KU` there are proved over every trace by
`certify_all_traces`), the five security lemmas of
`dh.spthy` over Tamarin's full DH theory (`Tamalean/Examples/DH/Lemmas.lean`),
and LAK06's `helpingSecrecy` over xor (`Tamalean.Examples.Xor`). The frontier this
section used to record — the or-escape closer needing the reveal-side psk
unified with the antecedent psk, which the greedy pass of the time could not
do — is behind it. Its search stops at the first open leaf it reaches for
want of a move, not of fuel, whose trace (`SolvedForm.build`) the compiled
witness check accepts, as Tamarin stops at its first solved constraint
system, and `certify` reports that trace as an attack once the kernel has
run the witness check on it (which leaves are *solved*, so that the
construction succeeds on them, is the solved check's to say,
`SolvedCheck.lean`; the kernel's check of the trace is what makes an attack;
the construction also records how its trace realizes the leaf, which a proved
evaluator decides, `ConstraintEval.lean`); it proves an exists-trace lemma, or the negation
of a lemma, by such a trace, over every trace or over non-redundant traces:
`minimal.spthy`'s `executable` is proved so, by the 17-step happy path that
`certify` builds (two steps that take one fresh name are identified as soon as
both are there, so no leaf keeps them apart). Over an equational builtin it
does not find Tamarin's attack on the xor pair-gap model yet
(`Tamalean/Test/Attacker/XorGap.lean`: the attacker cancels a summand he knows
and projects); it builds two witnesses: of a one-time pad over xor whose
steps exchange protocol facts only, once the equation between its ciphertext and
the pattern that reads it is solved (`Tamalean/Test/Spthy/XorPad.lean`), and of
`dh.spthy`'s `exec` (`Tamalean/Examples/DH/Lemmas.lean`). The
other traces over Diffie-Hellman and xor are still
written out by hand and checked in the kernel by `witness`: their leaves stop at
`KU` of a hash; so are those over multiset union (`LIMITATIONS.md` §6). A model
with attacker facts no source abstracts (asymmetric decryption, an equation with
a right-hand side below its carrier's root, a received message sent on) has them
solved as Tamarin does, by the rules and by chain goals the search unfolds, where it
has no other move: `certify` proves the secrecy lemmas of two such
models and finds the attacks of two more (`Tamalean/Test/Checker/Chains.lean`, with the plans
written by hand; `LIMITATIONS.md` §3.2). Proved by hand:
`dh.spthy`'s sources lemma `types` (induction
over the trace) and LAK06's `noninjectiveagreementTAG` (an invariant proof). Termination
itself is solved the Tamarin way: by *source precision*
(deconstruction-complete refinements), not by the heuristic.
