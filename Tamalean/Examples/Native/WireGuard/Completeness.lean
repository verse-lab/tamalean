module

public import Tamalean.Examples.Native.WireGuard.Sources
public import Tamalean.Core.Search.CompletenessInduction
meta import Tamalean.Examples.Native.WireGuard.Sources
meta import Tamalean.Core.Search.CompletenessInduction

/-!
# WireGuard in the completeness statements, modulo the carrier's gaps

The completeness statements take what they read of the carrier as its certificate
(`CarrierCertificate`): four laws the frontend proves for every model, WireGuard's included, and
the gaps (`CarrierGaps`), each the conclusion that a step of the proofs draws from a fact of the
carrier that holds on a structural carrier and is false over Diffie–Hellman.  This file states the
certificate of WireGuard's carrier modulo the gaps (`carrierCertificate`), shows the kernel's
counterexample to each fact the proofs of the gaps read today, states what the progress cases at
the ground equation's heads read of the carrier (`groundHeads`), so that the gap on equations
names only those at Diffie–Hellman's heads and the cases the ground heads leave
(`equationResidual_cases`), shows that on its data the realization of a solved leaf is no
assumption (`not_realizedResidual`; over any data only where the data split a head at which the
carrier is not argument-wise, `realizedResidual_split`), and applies the statements to the lemmas
`certify` proves with no lemma seeded: `certify_proves_lemma` to `first_message_exec`,
`certify_never_stuck_cases` to the step cases of `sources`, `loop_induction_resp` and
`loop_induction_init`, and `certify_proves_lemma_cases` to the two loop lemmas (`sources`, a lemma
about `KU`, is not stated against the full attacker), each with every other hypothesis decided by
the kernel or one of the model's declarations.  `auth_resp`, `auth_init` and `forward_secrecy`,
which `certify` proves with the two loop lemmas seeded, are not stated here yet.

**The data.**  The statements are about the search with the built-in criteria and the entries of
the model's raw source table that are in the scope (`scopeTable`: all 14 of its entries, those of
`exp` and `verify` among them, whose goals say that the application is irreducible;
`ModelScope.graphSources`), and, for the lemmas `certify` proves after `sources`, the entries of the
table refined by `sources` that are in the scope (`refinedScopeTable`: all 14, each seeded with
`sources`); each followed by the model's table of premise goals, whose 27 entries the scope admits
as premise sources (`registry_premiseTableScope`, `GraphScope.ofTables`).  `certify` runs the proofs
of `Lemmas.lean` with the whole refined table and the table of premise goals.

**`sources`.**  Its step cases negate `Ex #k. KU(x) @ #k & #k < #i`, a universal guarded by `KU`,
which the seed's part of the scope admits (`SeedScope.guarded`); the kernel decides each of their
checks.  The data `certify` proves `sources` with is in the scope: the model's raw table, every
entry of which is, and the table of premise goals.
-/

@[expose] public section

namespace Tamalean.Examples.Native.WireGuard.Completeness

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search Tamalean.Examples.Native.WireGuard

/-! ## The certificate of WireGuard's carrier, modulo its gaps -/

/-- **WireGuard's carrier has the certificate modulo its gaps**: the laws of its tables of
variants, its shape law, its genericity, that its normal forms invent no name, and that it keeps a
normal application under renaming at the heads of its tables' normal-form patterns, where it has a
table, which the frontend proves (`registry_tableLaws`, `registry_searchFacts`, `registry_generic`,
`registry_namesKept`, `registry_tableHeads`, `registry_tableHeadsTabled`), and the gaps `gaps`. -/
theorem carrierCertificate (gaps : CarrierGaps registry) : CarrierCertificate registry :=
  { gaps with
    tables := registry_tableLaws
    search := registry_searchFacts
    generic := registry_generic
    names := registry_namesKept
    heads := registry_tableHeads
    tabled := registry_tableHeadsTabled }

/-! ## The counterexamples to the facts the proofs of the gaps read today

Each fact holds on a structural carrier, which the proofs of the gaps read there
(`CarrierCertificate.of_structural`), and fails on WireGuard's carrier. -/

/-- The term `g`. -/
def g : protocolSig.GTerm := .const "g"
/-- The term `exp(g, ~0)`. -/
def gx : protocolSig.GTerm := .func .exp [g, .fresh 0]

/-- The carrier is not structural (`GTheory.constructorStructural`, so the scope asks that every
`Fr` takes a name or a variable, `GRuleRegistry.frTakesAtomB`), and has tables of variants and a
group, so a context the checker reaches may have normal-form conditions
(`NormalConditions.noNormalForm`, read by `CarrierGaps.realized` and `reducible`). -/
example : registry.theory.constructorStructural = false ∧ registry.theory.variants ≠ [] ∧
    registry.theory.groups ≠ [] := by
  refine ⟨by decide +kernel, fun h => ?_, fun h => ?_⟩ <;> revert h <;> decide +kernel

/-- Normal forms do not commute with the renaming from the check's names to the construction's
(the normal-form part of `CarrierGaps.realized`): the check gives the leaf's open variables fresh
names in the order of the variables, the construction a public name to one the leaf sorts public
(`SolvedForm.openNames`), and the order of a product's factors puts every fresh name before every
public name (`TermOrder.cmp`).  So `mult(~0, ~1)` is a normal form, and its renaming
`mult('A'', ~5)` is not. -/
example : registry.theory.normTerm (.func .mult [.fresh 0, .fresh 1]) =
      .func .mult [.fresh 0, .fresh 1] ∧
    registry.theory.normTerm (.func .mult [.const "A'", .fresh 5]) =
      .func .mult [.fresh 5, .const "A'"] := by
  decide +kernel

/-- So the carrier does not keep a normal application of `mult` under renaming
(`Normalization.RenamingKeeps` with the identity, which the realization of a condition
`irreducible` reads, `SolvedForm.SolvedPre.holdsB_irreducible`): renaming `~0` into `A'` and `~1`
into `~5` turns the normal form `mult(~0, ~1)` into an application that is not one.  The search
marks a construction of `mult` irreducible only up to the arrangement of its factors
(`irreducibleAC`), which reads the law up to that arrangement. -/
example : ¬ Normalization.RenamingKeeps registry.theory.normTerm id
    (.mult : protocolSig.FunSym) := fun h => by
  have := h (fun k => if k = 0 then .const "A'" else .fresh (k + 4))
    (fun k k' hk => by
      by_cases h1 : k = 0 <;> by_cases h2 : k' = 0 <;> simp_all)
    (fun k => by by_cases h1 : k = 0 <;> simp [h1])
    [.fresh 0, .fresh 1] (by decide) (fun _ _ _ hc => by simp [SolvedForm.termConsts] at hc)
    (by decide +kernel)
  revert this
  decide +kernel

/-- Normalization does not commute with `exp` (`TermFacts.constructorsNormal`):
`exp(exp(g, ~0), one)` normalizes to `exp(g, ~0)`, not to `exp` of its arguments' normal forms. -/
example : registry.theory.normTerm (.func .exp [gx, .func .one []]) = gx := by decide +kernel

example : ¬ registry.theory.NormArgwiseOnConstructors := fun h => by
  have := h .exp rfl [gx, .func .one []]
  revert this
  decide +kernel

/-- The carrier is not argument-wise at Diffie–Hellman's heads, nor at the ground equation's
(`TermFacts.argwise`). -/
example : registry.theory.argwise .exp = false ∧ registry.theory.argwise .mult = false ∧
    registry.theory.argwise .verify = false ∧ registry.theory.argwise .«true» = false := by
  decide +kernel

/-- The pattern `exp(exp(g, ?0), ?1)`. -/
def pa : protocolSig.GTermPattern :=
  .func .exp [.func .exp [.const "g", .metaVar ⟨0⟩], .metaVar ⟨1⟩]
/-- The pattern `exp(exp(g, ?1), ?0)`. -/
def pb : protocolSig.GTermPattern :=
  .func .exp [.func .exp [.const "g", .metaVar ⟨1⟩], .metaVar ⟨0⟩]
/-- The valuation `?i ↦ ~i`. -/
def θ : protocolSig.TermValuation := fun m => .fresh m.1

/-- Two patterns the check equates need not be one pattern, nor have one value: in the empty
context the check equates `exp(exp(g, ?0), ?1)` and `exp(exp(g, ?1), ?0)`, equal as open terms
modulo Diffie–Hellman, both passing the scope's shape tests, and under `?i ↦ ~i` they are two
terms; their normal forms are one, as for every carrier at the construction's valuation
(`SolvedForm.normTerm_eval_eq_of_equated`).  So the walk behind a `KD` of a message variable
follows a variable through normal forms (`VariableWalk`, `Carries`), and needs only that
normalization invents no name (`registry_namesKept`). -/
example : equated registry (ctxDefs registry.theory []) ((ctxDefs registry.theory []).length + 1)
      pa pb = true ∧
    pa.passes ShapeTest.scope = true ∧ pb.passes ShapeTest.scope = true ∧
    (resolveN (ctxDefs registry.theory []) ((ctxDefs registry.theory []).length + 1) pa).eval θ ≠
      (resolveN (ctxDefs registry.theory []) ((ctxDefs registry.theory []).length + 1) pb).eval θ ∧
    registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory []) ((ctxDefs registry.theory []).length + 1) pa).eval θ) =
      registry.theory.normTerm
        ((resolveN (ctxDefs registry.theory []) ((ctxDefs registry.theory []).length + 1) pb).eval θ) := by
  decide +kernel

/-- The carrier lacks the construction's facts (`SolvedForm.TermFacts`), since normalization does
not commute with `exp` (above): a leaf of WireGuard that fails only the trace check is a residual
case of `CarrierGaps.trace` (`TraceResidual`) wherever the trace read off it fails deconstruction
before construction at a fresh name by a construction that may collapse to the name
(`deconstructionFirst`, `Witness.nameCollapsePairB`).  It never fails pairing
(`not_coerceCollapsed`), the `KD` merge (`OpenReachable.kdMerged_of_trace`), fresh names
(`OpenReachable.kdFreshNamed_of_trace`), nor deconstruction before construction elsewhere
(`SolvedForm.SolvedLaid.deconstructionFirst_of_names`), below. -/
example : ¬ SolvedForm.TermFacts registry := fun h => by
  have := h.constructorsNormal .exp rfl [gx, .func .one []]
  revert this
  decide +kernel

/-- Diffie–Hellman's own deconstruction rules fail deconstruction before construction's check of
one rule (`DeconstructionFirst.ruleOkB`), which the completeness statements do not read: the proof
of the criteria on the trace read off a leaf reads normal deduction's requirements, which admit
these rules as the deconstruction rules of the theory's symbols `exp`, `mult` and `inv`
(`SolvedForm.kd_reader_of_termFacts`).  A carrier with the construction's facts has no such
symbol, so the rules are part of the case `TraceResidual.deconstructionFirst`, where one reads a
`KD` whose value is a fresh name and concludes the `KD` of another term. -/
example : (registry.rules.filter fun lr => !DeconstructionFirst.ruleOkB registry.rules lr).map
    (·.name) = ["d_exp_0", "d_exp_1", "d_mult_0", "d_mult_1", "d_inv_0"] := by
  decide +kernel

/-- **Pairing over WireGuard's carrier is no residual case** (`not_coerceCollapsed`), though an
application of `exp`, at which the carrier is not argument-wise, can normalize to a pair:
`exp(<'a', 'b'>, one)` normalizes to `<'a', 'b'>`.  A `coerce` whose premise resolves to such an
application would conclude a pair on the trace while the forbidden pattern of pairing read the
head `exp` (`CoerceCollapsed`).  No leaf the completeness statements read has one: the forbidden
pattern reads a variable premise in normal form after the definitions, and a leaf without a move
has its application premises in normal form and as the definitions resolve them
(`SolvedForm.SolvedLaid.not_collapsed`). -/
example : registry.theory.normTerm
      (.func .exp [.func .pair [.const "a", .const "b"], .func .one []]) =
    .func .pair [.const "a", .const "b"] := by
  decide +kernel

/-- The node of a `coerce` whose premise is `?k`. -/
def coerceAt (k : Nat) : Checker.Node protocolSig :=
  { rule := AttackerRules.coerce protocolSig, inst := [.metaVar ⟨k⟩] }

/-- **The forbidden pattern of pairing reads a variable premise with its value's head**: at
`coerce(?2)` with `?2 = exp(?3, ?4)` and `?3 = exp(<?0, ?1>, inv(?4))`, the premise resolves to
`exp(exp(<?0, ?1>, inv(?4)), ?4)`, whose normal form `<?0, ?1>` the pattern reads, so it closes
the leaf (`illegalCoerceShape`, `resolveNorm`). -/
example : ForbiddenPattern.resolvedStepCheck registry.theory
    (illegalCoerceShape registry [registryPairingHead])
    [.node ⟨0⟩ (coerceAt 2),
      .eqTerm (.metaVar ⟨2⟩) (.func .exp [.metaVar ⟨3⟩, .metaVar ⟨4⟩]),
      .eqTerm (.metaVar ⟨3⟩) (.func .exp [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func .inv [.metaVar ⟨4⟩]])] = true := by
  decide +kernel

/-- **A premise `exp(<?0, ?1>, ?2)` with `?2` defined by `?3·inv(?3)` is no leaf's**: such an
application premise would collapse to a pair, but the
checker writes every equation in normal form (`Constraint.toNormal`), which makes that definition
`?2 = one`; the search substitutes it, and the node, written in normal form too, reads `<?0, ?1>`,
which the forbidden pattern of pairing reads. -/
example : (Constraint.eqTerm (.metaVar ⟨2⟩)
      (.func .mult [.metaVar ⟨3⟩, .func .inv [.metaVar ⟨3⟩]]) :
        Constraint protocolSig).toNormal registry.theory =
      (Constraint.eqTerm (.metaVar ⟨2⟩) (.func .one []) : Constraint protocolSig) ∧
    normNodeTerm registry.theory (.func .exp [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func .one []]) = .func .pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩] := by
  decide +kernel

/-- The node of an `irecv` whose message is `?k`. -/
def irecvAt (k : Nat) : Checker.Node protocolSig :=
  { rule := AttackerRules.irecv protocolSig, inst := [.metaVar ⟨k⟩] }

/-- Two `irecv` nodes, of `?2` and of `?0`, with `?2 = exp(?3, ?4)` and `?3 = exp(?0, inv(?4))`. -/
def kdMergeCtx : Ctx protocolSig :=
  [.node ⟨0⟩ (irecvAt 2), .node ⟨1⟩ (irecvAt 0),
    .eqTerm (.metaVar ⟨2⟩) (.func .exp [.metaVar ⟨3⟩, .metaVar ⟨4⟩]),
    .eqTerm (.metaVar ⟨3⟩) (.func .exp [.metaVar ⟨0⟩, .func .inv [.metaVar ⟨4⟩]])]

/-- **The `KD` merge over WireGuard's carrier is no residual case**
(`OpenReachable.kdMerged_of_trace`), though normalization does not commute with `exp`: the merges
compare the nodes' conclusions `KD` after the definitions in normal form (`concludedKD`), as the
trace's values are, and two conclusions of one value have one open normal form
(`SolvedForm.SolvedLaid.normRes_eq_of_kd`).  At `irecv(?2)` and `irecv(?0)`, with
`?2 = exp(?3, ?4)` and `?3 = exp(?0, inv(?4))`, the conclusion `KD(?2)` resolves to
`exp(exp(?0, inv(?4)), ?4)`, which is not `?0`, but whose normal form is: the merges read both
conclusions as `?0` and merge the two slots. -/
example : (Resolved.of registry (readCtx kdMergeCtx)).res (.metaVar ⟨2⟩) ≠ .metaVar ⟨0⟩ ∧
    (concludedKD (Resolved.of registry (readCtx kdMergeCtx)) kdMergeCtx).map (·.1) =
      [.metaVar ⟨0⟩, .metaVar ⟨0⟩] ∧
    mergePairs (readCtx kdMergeCtx)
        (concludedKD (Resolved.of registry (readCtx kdMergeCtx)) kdMergeCtx) =
      [(.metaVar ⟨2⟩, ⟨0⟩, ⟨1⟩)] := by
  decide +kernel

/-- A `coerce` of `?2`, with `?2 = exp(?3, inv(?4))` and `?3 = exp('g', ?4)`. -/
def freshNamesCtx : Ctx protocolSig :=
  [.node ⟨0⟩ (coerceAt 2),
    .eqTerm (.metaVar ⟨2⟩) (.func .exp [.metaVar ⟨3⟩, .func .inv [.metaVar ⟨4⟩]]),
    .eqTerm (.metaVar ⟨3⟩) (.func .exp [.const "g", .metaVar ⟨4⟩])]

/-- **Fresh names over WireGuard's carrier are no residual case**
(`OpenReachable.kdFreshNamed_of_trace`), though normalization does not commute with `exp`: the
forbidden pattern of fresh names reads a premise `KD` in open normal form after the definitions,
which has no fresh name where the value has none, and whose variables the leaf then sorts public
(`SolvedForm.normPat_freshFree_of_eval`).  At `coerce(?2)` with `?2 = exp(?3, inv(?4))` and
`?3 = exp('g', ?4)`, the premise resolves to `exp(exp('g', ?4), inv(?4))`, which has the variable
`?4`, to which the construction gives a fresh name, but the pattern reads its normal form `'g'`,
so it closes the leaf (`kdFreshShape`, `resolveNorm`). -/
example : (Resolved.of registry (readCtx freshNamesCtx)).res (.metaVar ⟨2⟩) =
      .func .exp [.func .exp [.const "g", .metaVar ⟨4⟩], .func .inv [.metaVar ⟨4⟩]] ∧
    ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape freshNamesCtx = true := by
  decide +kernel

/-! ## What the progress cases at the ground equation's heads read

WireGuard's carrier is the layer of its destructor equations and its ground equation
`verify(k, n, a, aead(k, n, p, a)) = true` over its builtin's rewrite theory.  The frontend proves
that it has what the progress cases at `verify` and `true` read (`registry_groundHeads`,
`GroundHeads`), as for every model with ground equations over a base whose normalizing
constructor makes no application heavier: the base's heads are its symbols at which it is not
argument-wise, the destructor equations are at destructors with variable right-hand sides, and
the ground rule passes the test `GroundHeads.rulesB` (`verify` at its arity, the nullary `true`,
and the plaintext `p` named only inside `aead(k, n, p, a)`), which the kernel decides.  So the
progress cases at the ground heads hold over WireGuard's carrier, where the base's progress cases
answer the equations at its own heads (`groundEquation_of_noMove`): the progress statement reads
them (`equation_residual`), and the gap `CarrierGaps.equation` names on WireGuard only an
equation at Diffie–Hellman's heads, a case the moves and closers at the ground heads leave, and a
sorted metavariable whose sort condition is a residual case (`equationResidual_cases`, below the
tables' argument patterns, which it reads).  Over
every carrier, a sort condition at any head is closed, or the leaf has a move, outside the residual
cases the gap `CarrierGaps.sort` names (`sort_residual`, `SortResidual`); the last of them, a head
with arguments with neither a table nor a group, does not occur over WireGuard's carrier, nor
does a group off the arities 2 and 1, which leaves a group definition unsolved (below).  The
exponents' group is torsion-free (below), so a group definition whose unsorted metavariables have
coefficients other than `±1` is a residual case only where the search has no linear move on it
(`GroupUnsolved.coefficients`), and such a leaf can have no move at all (`oddLeaf`, below).
At `exp`, an equation with a side that no irreducible pattern denotes is no residual case where
each case of the side's table that the arguments do not prune names something new or asks an
equation the leaf lacks, as the split of the side by its variants is then a move
(`VariantSideLeft`; `exp(?0, ~1) = exp('g', ~2)` and `exp(?0, ?1·?2) = exp('g', ~2)`, below);
nor one whose table has such a case whose equations the leaf has already, which then fail and
are smaller (`exp(?0, ?1·?2)` with `?1·?2 = one`): every argument
pattern of the tables without a metavariable is a constant in open normal form
(`tablesClosedArgs`, `variantSideKept_closedArgs`, below); and every case of `exp`'s table
names something new whatever the arguments or rewrites each application it is the case of, so
nothing is left of the split of an exponentiation no irreducible pattern denotes and the path has
not split (`expCasesSettled`, `not_variantSideKept_exp`, below).  A leaf can have no move at
Diffie–Hellman's heads, with a metavariable inside a marked exponentiation below a product that
is also the other side (`occursProdLeaf`, below). -/

/-- **WireGuard's carrier has what the progress cases at the ground equation's heads read**
(`GroundHeads.of_addGroundB`, emitted by the frontend), with the builtin's five symbols as the
base's heads, neither of the ground equation's heads among them. -/
theorem groundHeads : GroundHeads registry.theory groundRules
    fun f => decide (f ∈ [Fun.exp, .mult, .inv, .one, .DH_neutral]) := by
  have hB : (fun f => !(Theories.DHGroup.rtheory theorySymbols :
      RTheory protocolSig.toGTermSignature).isOpaque f) =
      fun f => decide (f ∈ [Fun.exp, .mult, .inv, .one, .DH_neutral]) :=
    funext fun f => by cases f <;> decide +kernel
  exact hB ▸ registry_groundHeads

/-- The pattern `verify(?1, ?2, <?0, ?3>, ?4)`. -/
def verifyPair : protocolSig.GTermPattern :=
  .func .verify [.metaVar ⟨1⟩, .metaVar ⟨2⟩, .func .pair [.metaVar ⟨0⟩, .metaVar ⟨3⟩],
    .metaVar ⟨4⟩]

/-- The context `irreducible R`, `?0 = R`. -/
def occursLeaf (R : protocolSig.GTermPattern) : Ctx protocolSig :=
  [.irreducible R, .eqTerm (.metaVar ⟨0⟩) R]

/-- **A metavariable below an application of `verify` the leaf marks irreducible is no residual
case at the ground heads** (`GroundResidual.occursUnmarked`): in
`?0 = verify(?1, ?2, <?0, ?3>, ?4)` with the application irreducible, `?0` is below `verify`, at
which the carrier is not argument-wise, so the occurs check below argument-wise heads only does
not fire (`occursPair`), and the search does not split the side, which the leaf's irreducible
pattern denotes (`irreducibleCover`); the occurs check that looks inside marked applications
closes the leaf (`occursClash`, `leafCloses_of_occursPairIn`). -/
example : occursPair registry.theory.argwise (.metaVar ⟨0⟩) verifyPair = false ∧
    (irreducibleCover registry.theory (irreducibles (occursLeaf verifyPair))
      (resolvedIn registry (occursLeaf verifyPair)) verifyPair).isSome = true ∧
    occursClash registry (readCtx (occursLeaf verifyPair)) = true := by
  decide +kernel

/-- The pattern `exp(?0, ?3)`. -/
def expArg : protocolSig.GTermPattern :=
  .func .exp [.metaVar ⟨0⟩, .metaVar ⟨3⟩]

/-- The pattern `<?1, exp(?0, ?3)>`. -/
def pairExp : protocolSig.GTermPattern :=
  .func .pair [.metaVar ⟨1⟩, expArg]

/-- The context `?0 = <?1, exp(?0, ?3)>`. -/
def pairExpLeaf : Ctx protocolSig :=
  [.eqTerm (.metaVar ⟨0⟩) pairExp]

/-- **`?0 = <?1, exp(?0, ?3)>` is no residual case at the ground heads**
(`GroundResidual.occursUnmarked`).  Its normal-form conditions are as the search writes them in
every leaf it reaches (`NormalConditions`, kept by `Invariant.normalConditions`): it has none.
The occurs check follows `?0` below the pair, at which the carrier is argument-wise, and stops at
`exp(?0, ?3)`, which is neither argument-wise nor marked (`occursSplitTargets`), so the closer
does not fire (`occursClash`); each of `exp`'s five cases names something new
(`variantCaseNews`). -/
example : NormalConditions registry.theory pairExpLeaf ∧
    occursClash registry (readCtx pairExpLeaf) = false ∧
    occursSplitTargets registry.theory.argwise
      ((irreducibleApps (readCtx pairExpLeaf)).map (resolvedIn registry pairExpLeaf)) ⟨0⟩
      pairExp = [expArg] ∧
    (variantsOf registry.theory .exp 2).any (fun V =>
      V.cases.all (variantCaseNews registry.theory .exp [.metaVar ⟨0⟩, .metaVar ⟨3⟩])) = true := by
  refine ⟨fun c hc => ?_, by decide +kernel⟩
  simp only [pairExpLeaf, List.mem_singleton] at hc
  subst hc
  rfl

/-- **So the leaf has a move** (`acceptedMoves`): the search proposes the split of `exp(?0, ?3)`
where it stands (`occursSplit_mem_variantEquationMoves`) and accepts it (`searchAccept`,
`acceptedMoves_ne_nil_of_variantEquation`). -/
example : acceptedMoves registry {} pairExpLeaf {} ≠ [] := by
  have hacc : (searchAccept registry {} (Supply.ofCtx pairExpLeaf) pairExpLeaf
      (.variants expArg expArg)).isSome = true := by
    decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hacc
  refine acceptedMoves_ne_nil_of_variantEquation (occursSplit_mem_variantEquationMoves (x := ⟨0⟩)
    (R := pairExp) (g := .exp) (as := [.metaVar ⟨0⟩, .metaVar ⟨3⟩]) ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
    (fun _ h => by cases h) ?_) hm
  all_goals decide +kernel

/-- The context `?0 = <?1, inv(?0)>`. -/
def pairInvLeaf : Ctx protocolSig :=
  [.eqTerm (.metaVar ⟨0⟩) (.func .pair [.metaVar ⟨1⟩, .func .inv [.metaVar ⟨0⟩]])]

/-- **What is left of `GroundResidual.occursUnmarked`: a head without a table on the way.**  In
`?0 = <?1, inv(?0)>`, whose normal-form conditions are as the search writes them (it has none),
the occurs check stops at `inv(?0)`, which is neither argument-wise nor marked, and `inv` has no
table at arity one, so the search has no split there (`variantEquationMoves`); the leaf has no
move. -/
example : NormalConditions registry.theory pairInvLeaf ∧
    occursClash registry (readCtx pairInvLeaf) = false ∧
    (variantsOf registry.theory .inv 1).isNone = true ∧
    (variantEquationMoves registry pairInvLeaf {}).isEmpty = true := by
  refine ⟨fun c hc => ?_, by decide +kernel⟩
  simp only [pairInvLeaf, List.mem_singleton] at hc
  subst hc
  rfl

/-- The pattern `exp(?0, ?1)`. -/
def exp01 : protocolSig.GTermPattern :=
  .func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- The pattern `exp(?2, ?3)`. -/
def exp23 : protocolSig.GTermPattern :=
  .func .exp [.metaVar ⟨2⟩, .metaVar ⟨3⟩]

/-- The context with `exp(?0, ?1)` and `exp(?2, ?3)` irreducible and `exp(?0, ?1) = exp(?2, ?3)`:
the case of the two splits of the equation by the variants of its sides that keeps both
applications. -/
def markedLeaf : Ctx protocolSig :=
  [.irreducible exp01, .irreducible exp23, .eqTerm exp01 exp23]

/-- **Two exponentiations the leaf marks irreducible are no residual case at Diffie–Hellman's
heads** (`BaseEquation.step`).  The equation fails, the checker does not decompose it, as the
carrier is not argument-wise at `exp`, and the closers leave the leaf open (so the heads do not
clash, `leafCloses_of_headsClash`): the gap named it before.  But each side is an application the
leaf marks irreducible, read against the other (`MarkedSide`). -/
example : equated registry (ctxDefs registry.theory (readCtx markedLeaf))
      ((ctxDefs registry.theory (readCtx markedLeaf)).length + 1) exp01 exp23 = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx markedLeaf) markedLeaf exp01 exp23 =
      none ∧
    leafCloses registry markedLeaf = false ∧
    MarkedSide registry markedLeaf exp01 exp23 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, Fun.exp, [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
    by decide +kernel, by decide +kernel, by decide +kernel,
    .inr (.inr ⟨Fun.exp, [.metaVar ⟨2⟩, .metaVar ⟨3⟩], by decide +kernel, by decide +kernel⟩)⟩

/-- **So the leaf has a move** (`acceptedMoves`): the search proposes the decomposition of the two
applications (`irreducibleEq_mem_variantEquationMoves`) and accepts it (`searchAccept`). -/
example : acceptedMoves registry {} markedLeaf {} ≠ [] := by
  have hacc : (searchAccept registry {} (Supply.ofCtx markedLeaf) markedLeaf
      (.irreducibleEq exp01 exp23 exp01 exp23)).isSome = true := by
    decide +kernel
  have htab : (variantsOf registry.theory .exp 2).isSome = true := by decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hacc
  refine acceptedMoves_ne_nil_of_variantEquation (irreducibleEq_mem_variantEquationMoves
    (f := Fun.exp) (is := [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (js := [.metaVar ⟨2⟩, .metaVar ⟨3⟩])
    ?_ ?_ (fun h => by simp [variantsOf, h] at htab) ?_ ?_ rfl) hm
  all_goals decide +kernel

/-- The pattern `<?2, ?3>`. -/
def pair23 : protocolSig.GTermPattern :=
  .func .pair [.metaVar ⟨2⟩, .metaVar ⟨3⟩]

/-- The context with `exp(?0, ?1)` irreducible and `exp(?0, ?1) = <?2, ?3>`. -/
def markedPairLeaf : Ctx protocolSig :=
  [.irreducible exp01, .eqTerm exp01 pair23]

/-- **An exponentiation the leaf marks irreducible against a pair is no residual case at
Diffie–Hellman's heads either**: the heads do not clash as `sortedClash` reads them, since
`exp(?0, ?1)` may normalize to a pair (`?1 = one`), so the gap named it before; but the leaf marks
it irreducible, which the closer of irreducible applications reads (`MarkedSide`,
`irreducibleClash`). -/
example : mayBeHeaded registry.theory [] .pair exp01 = true ∧
    MarkedSide registry markedPairLeaf exp01 pair23 ∧
    leafCloses registry markedPairLeaf = true := by
  have hpair : registry.theory.argwise .pair = true := by decide +kernel
  exact ⟨by decide +kernel, ⟨Fun.exp, [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide +kernel,
    by decide +kernel, by decide +kernel, .inl fun _ => by simp [mayBeHeaded, pair23, hpair]⟩,
    by decide +kernel⟩

/-- The pattern `exp(g, ?0)`. -/
def expG0 : protocolSig.GTermPattern :=
  .func .exp [.const "g", .metaVar ⟨0⟩]

/-- **A metavariable inside an exponentiation the leaf marks irreducible is no residual case at
Diffie–Hellman's heads** (`BaseEquation.occurs`): in `?0 = exp(g, ?0)` with the application
irreducible, `?0` is below `exp`, at which the carrier is not argument-wise, so the occurs check
below argument-wise heads only does not fire (`occursPair`), but the one that looks inside marked
applications closes the leaf (`occursClash`, `leafCloses_of_occursPairIn`). -/
example : occursPair registry.theory.argwise (.metaVar ⟨0⟩) expG0 = false ∧
    occursClash registry (readCtx (occursLeaf expG0)) = true := by
  decide +kernel

/-- The arguments `?0`, `~1`. -/
def expArgs : List protocolSig.GTermPattern := [.metaVar ⟨0⟩, .fresh 1]

/-- The pattern `exp(?0, ~1)`. -/
def exp0f1 : protocolSig.GTermPattern :=
  .func .exp expArgs

/-- The pattern `exp('g', ~2)`. -/
def expG2 : protocolSig.GTermPattern :=
  .func .exp [.const "g", .fresh 2]

/-- The context with `exp(?0, ~1) = exp('g', ~2)`, neither side marked irreducible. -/
def unmarkedLeaf : Ctx protocolSig :=
  [.eqTerm exp0f1 expG2]

/-- **Two exponentiations no irreducible pattern denotes are no residual case at Diffie–Hellman's
heads** (`BaseEquation.step`).  `exp(?0, ~1) = exp('g', ~2)` fails, the checker does not decompose
it, as the carrier is not argument-wise at `exp`, and the closers leave the leaf open; the leaf
marks neither side, so neither is a `MarkedSide`, and the gap named the equation before.  But the
split of `exp(?0, ~1)` by its variants is a move (`VariantSideLeft`,
`variantSideLeft_of_noMove`): the case that needs `~1` to be `one` is pruned, and each other case
names something new, the condition on the application or what `?0` is. -/
example : equated registry (ctxDefs registry.theory (readCtx unmarkedLeaf))
      ((ctxDefs registry.theory (readCtx unmarkedLeaf)).length + 1) exp0f1 expG2 = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx unmarkedLeaf) unmarkedLeaf exp0f1 expG2 =
      none ∧
    leafCloses registry unmarkedLeaf = false ∧
    ¬ VariantSideLeft registry unmarkedLeaf {} exp0f1 expG2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show (variantsOf registry.theory .exp 2).isSome = true by decide +kernel)
  obtain ⟨c, hc, hpr, hn, -⟩ := h .exp expArgs V rfl hV (by decide +kernel) (fun h => by cases h)
  have hall : (variantsOf registry.theory .exp 2).all
      (fun V => V.cases.all fun c => variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory unmarkedLeaf)
          ((ctxDefs registry.theory unmarkedLeaf).length + 1) (atomMetas unmarkedLeaf))
        expArgs c || variantCaseNews registry.theory .exp expArgs c) = true := by
    decide +kernel
  rw [hV] at hall
  have := List.all_eq_true.mp hall c hc
  rw [hpr, hn] at this
  cases this

/-- **So the leaf has a move** (`acceptedMoves`): the search proposes the split of `exp(?0, ~1)`
by its variants (`variants_mem_variantEquationMoves`) and accepts it (`searchAccept`). -/
example : acceptedMoves registry {} unmarkedLeaf {} ≠ [] := by
  have hacc : (searchAccept registry {} (Supply.ofCtx unmarkedLeaf) unmarkedLeaf
      (.variants exp0f1 expG2)).isSome = true := by
    decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hacc
  refine acceptedMoves_ne_nil_of_variantEquation (variants_mem_variantEquationMoves
    (f := .exp) (as := expArgs) ?_ ?_ ?_ ?_ ?_ ?_ ?_) hm
  all_goals decide +kernel

/-- The arguments `?0`, `?1·?2`. -/
def prodArgs : List protocolSig.GTermPattern :=
  [.metaVar ⟨0⟩, .func .mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]]

/-- The pattern `exp(?0, ?1·?2)`. -/
def expProd : protocolSig.GTermPattern :=
  .func .exp prodArgs

/-- The context with `exp(?0, ?1·?2) = exp('g', ~2)`. -/
def prodLeaf : Ctx protocolSig :=
  [.eqTerm expProd expG2]

/-- **An exponentiation whose table has a case that names nothing new is no residual case either,
where the case asks an equation the leaf lacks.**  In `exp(?0, ?1·?2) = exp('g', ~2)`, the case of
`exp`'s table where the exponent is `one` is not pruned and names nothing new
(`variantCaseNews`), but it asks `?1·?2 = one`, an equation of an argument with a pattern of no
metavariable, which the leaf does not have: so the case adds a constraint the leaf lacks
(`progresses_variantClosedArg`), and the split of `exp(?0, ?1·?2)` is a move. -/
example : ¬ VariantSideLeft registry prodLeaf {} expProd expG2 := by
  intro h
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show (variantsOf registry.theory .exp 2).isSome = true by decide +kernel)
  obtain ⟨c, hc, hpr, hn, hq⟩ := h .exp prodArgs V rfl hV (by decide +kernel) (fun h => by cases h)
  have hall : (variantsOf registry.theory .exp 2).all
      (fun V => V.cases.all fun c => variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory prodLeaf)
          ((ctxDefs registry.theory prodLeaf).length + 1) (atomMetas prodLeaf)) prodArgs c ||
        variantCaseNews registry.theory .exp prodArgs c ||
        (prodArgs.zip c.args).any fun aq => aq.2.metas.isEmpty && !decide (aq.1 = aq.2) &&
          !decide ((Constraint.eqTerm aq.1 aq.2).toNormal registry.theory ∈ readCtx prodLeaf)) =
        true := by
    decide +kernel
  rw [hV] at hall
  have := List.all_eq_true.mp hall c hc
  rw [hpr, hn, Bool.false_or, Bool.false_or] at this
  obtain ⟨⟨a, q⟩, haq, hc'⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.isEmpty_iff] at hc'
  exact hc'.2 (hq a q haq hc'.1.1 hc'.1.2)

/-- The context with `exp(?0, ?1·?2) = exp('g', ~2)` and `?1·?2 = one`. -/
def prodOneLeaf : Ctx protocolSig :=
  [.eqTerm expProd expG2, .eqTerm (.func .mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]) (.func .one [])]

/-- **A case that names nothing new, whose equations the leaf has already.**  With `?1·?2 = one` in
the leaf, the case of `exp(?0, ?1·?2)` where the exponent is `one` adds nothing, so the split is
left (`VariantSideLeft`).  But the leaf's `?1·?2 = one` fails and is smaller, so the proof answers
it first: this is no residual case (`VariantSideKept`, below). -/
example : VariantSideLeft registry prodOneLeaf {} expProd expG2 := by
  intro f as V hs hV _ _
  obtain ⟨rfl, rfl⟩ : f = .exp ∧ as = prodArgs := by
    simp only [expProd, GTermPattern.func.injEq] at hs
    exact ⟨hs.1.symm, hs.2.symm⟩
  change variantsOf registry.theory .exp 2 = some V at hV
  have hany : (variantsOf registry.theory .exp 2).any
      (fun V => V.cases.any fun c => !variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory prodOneLeaf)
          ((ctxDefs registry.theory prodOneLeaf).length + 1) (atomMetas prodOneLeaf)) prodArgs c &&
        !variantCaseNews registry.theory .exp prodArgs c &&
        (prodArgs.zip c.args).all fun aq => !aq.2.metas.isEmpty || decide (aq.1 = aq.2) ||
          decide ((Constraint.eqTerm aq.1 aq.2).toNormal registry.theory ∈
            readCtx prodOneLeaf)) = true := by
    decide +kernel
  rw [hV] at hany
  obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcd
  refine ⟨c, hc, hcd.1.1, hcd.1.2, fun a q haq hq hne => ?_⟩
  have := List.all_eq_true.mp hcd.2 (a, q) haq
  simpa [hq, hne] using this

/-- **Every argument pattern of the carrier's tables without a metavariable is a constant in open
normal form** (`normalConstant`): `one` and `DH_neutral`, by the kernel. -/
theorem tablesClosedArgs : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ q ∈ c.args,
    q.metas = [] → normalConstant registry.theory q = true := by
  decide +kernel

/-- **So where `VariantSideKept` holds on this carrier, its case asks no equation of an
argument**: where it asks one with a pattern of no metavariable, the pattern is the argument,
since every such pattern of the tables is a constant in open normal form (`tablesClosedArgs`). -/
theorem variantSideKept_closedArgs {ctx : Ctx protocolSig} {memo : Memo protocolSig}
    {s o : protocolSig.GTermPattern} (h : VariantSideKept registry ctx memo s o) :
    ∀ f as V, s = .func f as → variantsOf registry.theory f as.length = some V →
      irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx) s = none →
      (s, o) ∉ memo.variantSplit →
      ∃ c ∈ V.cases, variantPruned registry.theory
          (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
            (atomMetas ctx)) as c = false ∧
        variantCaseNews registry.theory f as c = false ∧
        ∀ a q, (a, q) ∈ as.zip c.args → q.metas = [] → a = q := by
  intro f as V hs hV hcov hmemo
  obtain ⟨c, hc, hpr, hn, -, hall⟩ := h f as V hs hV hcov hmemo
  refine ⟨c, hc, hpr, hn, fun a q haq hq => ?_⟩
  by_contra hne
  have hVm : V ∈ registry.theory.variants := by
    unfold variantsOf at hV
    exact List.mem_of_find?_eq_some hV
  have hk := tablesClosedArgs V hVm c hc q (List.of_mem_zip haq).2 hq
  rw [(hall a q haq hq hne).2] at hk
  cases hk

/-- **The split of `exp(?0, ?1·?2)` against `exp('g', ~2)` is no residual case, even with
`?1·?2 = one` in the leaf** (`VariantSideKept`): each case of `exp`'s table that the arguments do
not prune names something new or asks an equation of an argument with a constant, `one` or
`DH_neutral`, that differs from the argument. -/
example : ¬ VariantSideKept registry prodOneLeaf {} expProd expG2 := by
  intro h
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show (variantsOf registry.theory .exp 2).isSome = true by decide +kernel)
  obtain ⟨c, hc, hpr, hn, hq⟩ := variantSideKept_closedArgs h .exp prodArgs V rfl hV
    (by decide +kernel) (fun h => by cases h)
  have hall : (variantsOf registry.theory .exp 2).all
      (fun V => V.cases.all fun c => variantPruned registry.theory
        (closeUnderDefs (ctxDefs registry.theory prodOneLeaf)
          ((ctxDefs registry.theory prodOneLeaf).length + 1) (atomMetas prodOneLeaf)) prodArgs c ||
        variantCaseNews registry.theory .exp prodArgs c ||
        (prodArgs.zip c.args).any fun aq => aq.2.metas.isEmpty && !decide (aq.1 = aq.2)) =
        true := by
    decide +kernel
  rw [hV] at hall
  have := List.all_eq_true.mp hall c hc
  rw [hpr, hn, Bool.false_or, Bool.false_or] at this
  obtain ⟨⟨a, q⟩, haq, hc'⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.isEmpty_iff] at hc'
  exact hc'.2 (hq a q haq hc'.1)

/-- **Every case of the table of `exp` is settled** (`caseSettled`), by the kernel: the two cases
of a tower of exponentiations and the case that keeps the application name something new whatever
the arguments, and `exp(?0, one)` and `exp(DH_neutral, ?1)` rewrite each application they are the
case of. -/
theorem expCasesSettled : ∀ V ∈ registry.theory.variants, V.sym = .exp →
    ∀ c ∈ V.cases, caseSettled registry.theory .exp V.arity c = true := by
  decide +kernel

/-- **So nothing is left of the split of an exponentiation** (`VariantSideKept`) that no
irreducible pattern of the leaf denotes and the path has not split: what is left is a case that is
not settled, and every case of the table is (`expCasesSettled`).  The two clauses `VariantSideKept`
of a residual case of `base` (`BaseEquation`) are empty at such a side on this carrier. -/
theorem not_variantSideKept_exp {ctx : Ctx protocolSig} {memo : Memo protocolSig}
    {as : List protocolSig.GTermPattern} {o : protocolSig.GTermPattern}
    {V : SymbolVariants protocolSig.toGTermSignature}
    (hV : variantsOf registry.theory .exp as.length = some V)
    (hcov : irreducibleCover registry.theory (irreducibles ctx) (resolvedIn registry ctx)
      (.func .exp as) = none)
    (hmemo : (.func .exp as, o) ∉ memo.variantSplit)
    (h : VariantSideKept registry ctx memo (.func .exp as) o) : False := by
  obtain ⟨c, hc, -, -, hs, -⟩ := h .exp as V rfl hV hcov hmemo
  unfold variantsOf at hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  have := expCasesSettled V (List.mem_of_find?_eq_some hV) hVf.1 c hc
  rw [hVf.2, hs] at this
  cases this

/-- **Nor of `exp(?0, ~1)` against `exp('g', ~2)`** (`not_variantSideKept_exp`). -/
example : ¬ VariantSideKept registry unmarkedLeaf {} exp0f1 expG2 := by
  intro h
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp
    (show (variantsOf registry.theory .exp 2).isSome = true by decide +kernel)
  exact not_variantSideKept_exp (as := expArgs) hV (by decide +kernel) (fun h => by cases h) h

/-- The pattern `?1·?2`. -/
def mult12 : protocolSig.GTermPattern :=
  .func .mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]

/-- The context with `exp(?0, ?1·?2)` irreducible and `exp(?0, ?1·?2) = ?1·?2`. -/
def occursProdLeaf : Ctx protocolSig :=
  [.irreducible expProd, .eqTerm expProd mult12]

/-- **A residual case of `base` where the search has no move: a metavariable inside a marked
exponentiation, below a product that is also the other side.**  In `exp(?0, ?1·?2) = ?1·?2` with
`exp(?0, ?1·?2)` irreducible, the exponentiation is an atom of the group equation, and `?1` and
`?2` occur inside it.  The solve for `?1` or `?2` is skipped, as the solution would mention the
metavariable; no count reads inside the atom; the side is marked, so it is not split by its
variants; and `?1·?2` is no side the closer of irreducible applications reads.  The equation has
no solution, as `?1·?2` would be a proper part of its own value, but `certify` stops at such a
leaf on a small Diffie–Hellman model, for a lemma that holds (`'g'^(x*y) = x*y ==> F`).  The
kernel checks that the leaf is open; that it has no move
is checked by evaluation (`#guard`), as the kernel does not reduce the search's moves on it. -/
example : leafCloses registry occursProdLeaf = false := by decide +kernel

-- no move, by evaluation (the kernel does not reduce the search's moves on this leaf)
#guard (acceptedMoves registry {} occursProdLeaf {}).isEmpty

/-- The exponents' group: `mult`, `inv`, `one`. -/
def exponents : SymbolGroup protocolSig.toGTermSignature := ⟨.mult, some .inv, .one⟩

/-- The carrier records one group, the exponents'. -/
theorem groups_eq : registry.theory.groups = [exponents] := rfl

/-- The pattern `?0·~1`. -/
def mult0f1 : protocolSig.GTermPattern :=
  .func .mult [.metaVar ⟨0⟩, .fresh 1]

/-- The context with `?0·~1 = ~2`. -/
def solveLeaf : Ctx protocolSig :=
  [.eqTerm mult0f1 (.fresh 2)]

/-- **An equation in the exponents with a metavariable of coefficient `1` is no residual case at
Diffie–Hellman's heads** (`BaseEquation.step`).  `?0·~1 = ~2` fails, the checker does not
decompose it, as the carrier is not argument-wise at `mult`, and the closers leave the leaf open
(so the heads do not clash): the gap named it before.  But the search's moves in the group do not
leave it (`GroupLeft`): `?0` cancels from the normal form of `?0·~2·(?0·~1)⁻¹`. -/
example : equated registry (ctxDefs registry.theory (readCtx solveLeaf))
      ((ctxDefs registry.theory (readCtx solveLeaf)).length + 1) mult0f1 (.fresh 2) = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx solveLeaf) solveLeaf mult0f1 (.fresh 2) =
      none ∧
    leafCloses registry solveLeaf = false ∧
    ¬ GroupLeft registry solveLeaf {} mult0f1 (.fresh 2) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := (h.2.2.2 exponents (by rw [groups_eq]; exact List.mem_singleton_self _)
    (by decide +kernel) (by decide +kernel) (fun i hi => by cases hi; decide +kernel)).1 ⟨0⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-- **So the leaf has a move**: the search's solution for `?0` (`groupSolveMove?`, the solution
`?0 = ~2·~1⁻¹`). -/
example : acceptedMoves registry {} solveLeaf {} ≠ [] := by
  intro h
  rw [AttackerMoves.acceptedMoves_eq_rankedMoves] at h
  have hs : (groupSolveMove? registry solveLeaf (Supply.ofCtx solveLeaf)).isSome = true := by
    decide +kernel
  rw [groupSolveMove?_eq_none_of_rankedMoves h] at hs
  cases hs

/-- The pattern `?0·?0`. -/
def mult00 : protocolSig.GTermPattern :=
  .func .mult [.metaVar ⟨0⟩, .metaVar ⟨0⟩]

/-- The pattern `~1·~1`. -/
def multf1f1 : protocolSig.GTermPattern :=
  .func .mult [.fresh 1, .fresh 1]

/-- The context with `?0·?0 = ~1·~1`. -/
def rootLeaf : Ctx protocolSig :=
  [.eqTerm mult00 multf1f1]

/-- **Nor is an equation whose linear move is a root**: in `?0·?0 = ~1·~1`, no metavariable has
coefficient `1` or `-1`, but `?0`'s, `2`, divides `~1`'s, and the exponents' group is torsion-free,
so the search has the root `?0 = ~1` (`linearMove`); the gap named the equation before. -/
example : equated registry (ctxDefs registry.theory (readCtx rootLeaf))
      ((ctxDefs registry.theory (readCtx rootLeaf)).length + 1) mult00 multf1f1 = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx rootLeaf) rootLeaf mult00 multf1f1 =
      none ∧
    leafCloses registry rootLeaf = false ∧
    ¬ GroupLeft registry rootLeaf {} mult00 multf1f1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := (h.2.2.2 exponents (by rw [groups_eq]; exact List.mem_singleton_self _)
    (by decide +kernel) (by decide +kernel) (fun i hi => by cases hi; decide +kernel)).2
    (by decide +kernel)
  revert this
  decide +kernel

/-- **So the leaf has a move**: the root, among the linear moves and namings (`nameTermMove?`). -/
example : acceptedMoves registry {} rootLeaf {} ≠ [] := by
  intro h
  rw [AttackerMoves.acceptedMoves_eq_rankedMoves] at h
  have hs : (nameTermMove? registry rootLeaf (Supply.ofCtx rootLeaf)).isSome = true := by
    decide +kernel
  rw [nameTermMove?_eq_none_of_rankedMoves h] at hs
  cases hs

/-- The context with `?0 = ?0·?0`. -/
def selfLeaf : Ctx protocolSig :=
  [.eqTerm (.metaVar ⟨0⟩) mult00]

/-- **Nor is a metavariable whose term in the group has it inside, where the search solves for
it** (`BaseEquation.occurs`): in `?0 = ?0·?0`, `?0` is below `mult`, at which the carrier is not
argument-wise, so the occurs check does not fire and the gap named the equation before; but `?0`
has coefficient `-1` in `?0·(?0·?0)⁻¹`, and the search solves for it, `?0 = one`, whose case
replaces the equation by another, since `?0·?0` mentions `?0` and `one` does not. -/
example : occursPairIn registry.theory.argwise
      ((irreducibleApps (readCtx selfLeaf)).map (resolvedIn registry selfLeaf)) (.metaVar ⟨0⟩)
      mult00 = false ∧
    equated registry (ctxDefs registry.theory (readCtx selfLeaf))
      ((ctxDefs registry.theory (readCtx selfLeaf)).length + 1) (.metaVar ⟨0⟩) mult00 = false ∧
    resolvedIn registry selfLeaf (.metaVar ⟨0⟩) = .metaVar ⟨0⟩ ∧
    resolvedIn registry selfLeaf mult00 = mult00 ∧
    leafCloses registry selfLeaf = false ∧
    ¬ GroupLeft registry selfLeaf {} (.metaVar ⟨0⟩) mult00 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, fun h => ?_⟩
  have := (h.2.2.2 exponents (by rw [groups_eq]; exact List.mem_singleton_self _)
    (by decide +kernel) (by decide +kernel) (fun i hi => by cases hi; decide +kernel)).1 ⟨0⟩
    (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-- **So the leaf has a move**: the search's solution for `?0` (`groupSolveMove?`). -/
example : acceptedMoves registry {} selfLeaf {} ≠ [] := by
  intro h
  rw [AttackerMoves.acceptedMoves_eq_rankedMoves] at h
  have hs : (groupSolveMove? registry selfLeaf (Supply.ofCtx selfLeaf)).isSome = true := by
    decide +kernel
  rw [groupSolveMove?_eq_none_of_rankedMoves h] at hs
  cases hs

/-- The pattern `inv(?0)`. -/
def inv0 : protocolSig.GTermPattern :=
  .func .inv [.metaVar ⟨0⟩]

/-- The context with `?0 = inv(?0)`. -/
def invLeaf : Ctx protocolSig :=
  [.eqTerm (.metaVar ⟨0⟩) inv0]

/-- **Nor is a metavariable whose term in the group has it inside, where the search's linear move
is a root** (`BaseEquation.occurs`): in `?0 = inv(?0)`, `?0` is below `inv`, at which the carrier
is not argument-wise, so the occurs check does not fire; `?0` has coefficient `2` in
`?0·inv(?0)⁻¹`, so the search solves for no metavariable, and the gap named the equation before.
But the exponents' group is torsion-free, and the search has the root `?0 = one` (`linearMove`),
whose case replaces the equation by another, since `one` does not mention `?0`
(`not_mem_metas_of_linearMove_root`). -/
example : occursPairIn registry.theory.argwise
      ((irreducibleApps (readCtx invLeaf)).map (resolvedIn registry invLeaf)) (.metaVar ⟨0⟩)
      inv0 = false ∧
    equated registry (ctxDefs registry.theory (readCtx invLeaf))
      ((ctxDefs registry.theory (readCtx invLeaf)).length + 1) (.metaVar ⟨0⟩) inv0 = false ∧
    resolvedIn registry invLeaf (.metaVar ⟨0⟩) = .metaVar ⟨0⟩ ∧
    resolvedIn registry invLeaf inv0 = inv0 ∧
    leafCloses registry invLeaf = false ∧
    groupSolutions registry.theory (groupSorted registry invLeaf) exponents (.metaVar ⟨0⟩) inv0 =
      [] ∧
    ¬ GroupLeft registry invLeaf {} (.metaVar ⟨0⟩) inv0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := (h.2.2.2 exponents (by rw [groups_eq]; exact List.mem_singleton_self _)
    (by decide +kernel) (by decide +kernel) (fun i hi => by cases hi; decide +kernel)).2
    (by decide +kernel)
  revert this
  decide +kernel

/-- **So the leaf has a move**: the root, among the linear moves and namings (`nameTermMove?`). -/
example : acceptedMoves registry {} invLeaf {} ≠ [] := by
  intro h
  rw [AttackerMoves.acceptedMoves_eq_rankedMoves] at h
  have hs : (nameTermMove? registry invLeaf (Supply.ofCtx invLeaf)).isSome = true := by
    decide +kernel
  rw [nameTermMove?_eq_none_of_rankedMoves h] at hs
  cases hs

/-- The context with `?0·?0 = ~1`. -/
def countLeaf : Ctx protocolSig :=
  [.eqTerm mult00 (.fresh 1)]

/-- **Nor is an equation the counting closers refute** (`CountedApart`): `?0·?0 = ~1` fails, the
checker does not decompose it and its heads do not clash, so the gap named it before; but it
counts `~1` once on the right and `?0` twice on the left, and `2` does not divide `1`, so the
count test closes the leaf (`atomConflict`). -/
example : equated registry (ctxDefs registry.theory (readCtx countLeaf))
      ((ctxDefs registry.theory (readCtx countLeaf)).length + 1) mult00 (.fresh 1) = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx countLeaf) countLeaf mult00 (.fresh 1) =
      none ∧
    HeadsClash registry countLeaf mult00 (.fresh 1) = false ∧
    CountedApart registry (readCtx countLeaf) mult00 (.fresh 1) ∧
    leafCloses registry countLeaf = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨exponents, by rw [groups_eq]; exact List.mem_singleton_self _, .inr (by decide +kernel)⟩,
    by decide +kernel⟩

/-- The pattern `?0·?0·?2`. -/
def mult002 : protocolSig.GTermPattern :=
  .func .mult [mult00, .metaVar ⟨2⟩]

/-- The context with `?0·?0·?2 = ~1` and `?2` sorted fresh. -/
def splitLeaf : Ctx protocolSig :=
  [.eqTerm mult002 (.fresh 1), .termCondition (.isFresh (.metaVar ⟨2⟩))]

/-- **Nor is an equation with a sorted metavariable and a name of its sort among its atoms, which
the leaf neither equates nor keeps apart** (`AtomsSettled`): in `?0·?0·?2 = ~1` with `?2` sorted
fresh, `?2` is no metavariable the search solves for, `?0` has coefficient `2`, which does not
divide `~1`'s, and the counts do not refute the equation, as `?2` may be `~1`; so the gap named it
before.  But `?2` and `~1` are fresh, not equal open terms, not apart in the leaf, and the path has
not split them. -/
example : equated registry (ctxDefs registry.theory (readCtx splitLeaf))
      ((ctxDefs registry.theory (readCtx splitLeaf)).length + 1) mult002 (.fresh 1) = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx splitLeaf) splitLeaf mult002 (.fresh 1) =
      none ∧
    leafCloses registry splitLeaf = false ∧
    ¬ GroupLeft registry splitLeaf {} mult002 (.fresh 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  have := h.2.1 exponents (by rw [groups_eq]; exact List.mem_singleton_self _) (by decide +kernel)
    (.metaVar ⟨2⟩) (by decide +kernel) (.fresh 1) (by decide +kernel) (fun h => by cases h)
    ⟨⟨2⟩, rfl⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-- **So the leaf has a move**: the split of `?2` and `~1` into equal or apart
(`atomsSettled_of_noMove`, `splitGroupAtoms`), whose equal case leaves `?0·?0 = one` and whose
apart case the count of `~1` closes. -/
example : acceptedMoves registry {} splitLeaf {} ≠ [] := by
  intro h
  have := atomsSettled_of_noMove h (l := mult002) (r := .fresh 1) (List.mem_cons_self ..)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) exponents
    (by rw [groups_eq]; exact List.mem_singleton_self _) (by decide +kernel)
    (.metaVar ⟨2⟩) (by decide +kernel) (.fresh 1) (by decide +kernel) (fun h => by cases h)
    ⟨⟨2⟩, rfl⟩ (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel

/-- The pattern `h(?0)`. -/
def hash0 : protocolSig.GTermPattern := .func .h [.metaVar ⟨0⟩]

/-- The pattern `h(?1)`. -/
def hash1 : protocolSig.GTermPattern := .func .h [.metaVar ⟨1⟩]

/-- The pattern `h(?0)·?2·?2`. -/
def multHash022 : protocolSig.GTermPattern :=
  .func .mult [.func .mult [hash0, .metaVar ⟨2⟩], .metaVar ⟨2⟩]

/-- The context with `h(?0)·?2·?2 = h(?1)`. -/
def appLeaf : Ctx protocolSig :=
  [.eqTerm multHash022 hash1]

/-- **Nor is an equation in the exponents with two atoms that are applications of one
argument-wise symbol, which the leaf neither equates nor keeps apart** (`AppsSettled`): in
`h(?0)·?2·?2 = h(?1)`, `?0` and `?1` are inside atoms and `?2` has coefficient `2`, so the
search solves for no metavariable, and the counts do not refute the equation, as `h(?0)` may
be `h(?1)`; so the gap named it before.  But `h(?0)` and `h(?1)` are not equal open
terms, not apart in the leaf, and the path has not split them; and the leaf fails no equation
smaller than this one, its only one (`SmallerFails`). -/
example : equated registry (ctxDefs registry.theory (readCtx appLeaf))
      ((ctxDefs registry.theory (readCtx appLeaf)).length + 1) multHash022 hash1 = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx appLeaf) appLeaf multHash022 hash1 =
      none ∧
    leafCloses registry appLeaf = false ∧
    ¬ GroupLeft registry appLeaf {} multHash022 hash1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  rcases h.2.2.1 with h | ⟨p, q, hpq, -, hs⟩
  · have := h exponents (by rw [groups_eq]; exact List.mem_singleton_self _) (by decide +kernel)
      (by decide +kernel) (fun i hi => by cases hi; decide +kernel) (by decide +kernel) hash0
      (by decide +kernel) hash1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    revert this
    decide +kernel
  · have hread : readCtx appLeaf = [.eqTerm multHash022 hash1] := by decide +kernel
    rw [hread, List.mem_singleton] at hpq
    simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.mEq.injEq, true_and] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    rw [show resolvedIn registry appLeaf multHash022 = multHash022 by decide +kernel,
      show resolvedIn registry appLeaf hash1 = hash1 by decide +kernel] at hs
    exact Nat.lt_irrefl _ hs

/-- **So the leaf has a move**: the split of `h(?0)` and `h(?1)` into equal or apart
(`equalCaseHeld_of_noMove`, `splitGroupAtoms`), whose equal case adds `?0 = ?1`, which the leaf
lacks. -/
example : acceptedMoves registry {} appLeaf {} ≠ [] := by
  intro h
  have := equalCaseHeld_of_noMove h (G := exponents)
    (by rw [groups_eq]; exact List.mem_singleton_self _) (l := multHash022) (r := hash1)
    (List.mem_cons_self ..) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := hash0) (b := hash1) (i := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold EqualCaseHeld at this
  revert this
  decide +kernel

/-- **No sort condition of a WireGuard leaf is a residual case at another head**
(`SortResidual.otherHead`): every constructor with arguments at which WireGuard's carrier is not
argument-wise has a table the search splits on (`exp`), is a symbol of the exponents' group
(`mult`, `inv`), or has a head in every case of its table (`verify`, whose cases are `true()` and
the application itself). -/
example : ∀ f : Fun, protocolSig.isDestructor f = false → registry.theory.argwise f = false →
    protocolSig.funArity f ≠ 0 →
    (splitVariantsOf registry.theory f (protocolSig.funArity f)).isSome = true ∨
      registry.theory.groups.any (·.headed (.func f [])) = true ∨
      (variantsOf registry.theory f (protocolSig.funArity f)).any (fun V =>
        V.cases.all fun v => (variantArgHead registry.theory v v.result).isSome) = true := by
  intro f
  cases f <;> decide +kernel

/-- **No sort condition of a WireGuard leaf is a residual case for the arities of its group**
(`GroupUnsolved.arity`): the exponents' group has a binary operation and a unary inverse. -/
example : ∀ G ∈ registry.theory.groups, protocolSig.funArity G.op = 2 ∧
    ∀ i, G.inv = some i → protocolSig.funArity i = 1 := by
  decide +kernel

/-- **The exponents' group is torsion-free**, through the layers of the model's equations
(`GTheory.torsionFree`): the search's linear moves apply to it, so a residual case
`GroupUnsolved.coefficients` on WireGuard is one where the search has no linear move on the
equation (`linearMove`), not one where no unsorted metavariable has coefficient `±1`. -/
example : registry.theory.groups.map registry.theory.torsionFree = [true] := by
  decide +kernel

/-- The context with `isFresh(?1)`, `isFresh(?2)` and `?1·(?0·?0) = ?2`. -/
def oddLeaf : Ctx protocolSig :=
  [.termCondition (.isFresh (.metaVar ⟨1⟩)), .termCondition (.isFresh (.metaVar ⟨2⟩)),
    .eqTerm (.func .mult [.metaVar ⟨1⟩, mult00]) (.metaVar ⟨2⟩)]

/-- **A residual case of `GroupUnsolved.coefficients` where the search has no move.**  In
`isFresh(?1)`, `isFresh(?2)` with `?1·(?0·?0) = ?2`, the equation is the definition of `?2`, which
the leaf sorts fresh: `?0` is the only unsorted metavariable, its coefficient `2` divides no other
atom's, so the search has neither a solution for it nor a linear move, and the definition resolves
both sides to one term, so neither the splits of two atoms (`groupAtomMoves`) nor the counting
closers read it.  The leaf is open and has no move, though it has a solution, `?2 = ?1` and
`?0 = one`, which the split of `?1` and `?2` into equal or apart would find.  So the gap
`CarrierGaps.sort` is assumed here at a leaf without a move: `certify` stops at such a leaf on a
small Diffie–Hellman model, for a lemma that holds.  The kernel checks that the leaf is open; that
it has no move is checked by evaluation (`#guard`), as the kernel does not reduce the search's
moves on it. -/
example : leafCloses registry oddLeaf = false := by decide +kernel

-- no move, by evaluation (the kernel does not reduce the search's moves on this leaf)
#guard (acceptedMoves registry {} oddLeaf {}).isEmpty

/-- Why the base's heads are excluded from the clash of the ground equation's constant
(`GroundHeads.rhsClash`): `true = exp(?0, ?1)` holds at `?0 = true`, `?1 = one`, so the carrier
does not clash the two, and the equation is the base's to answer. -/
example : registry.theory.normTerm (.func .exp [.func .«true» [], .func .one []]) =
      .func .«true» [] ∧
    registry.theory.clashTerm (.func .«true» []) (.func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) =
      false := by
  decide +kernel

/-! ## The model's part of the scope -/

/-- **The entries of the model's raw source table that are in the scope** (`SourceEntry.scopeB`):
the table keeps the others too, as the carrier fails the source table's carrier test
(`GTheory.scopeCarrierB`). -/
abbrev scopeTable : List (SourceEntry protocolSig) :=
  registry_sourceTable.filter (·.scopeB registry.theory)

/-- Every entry of the raw table is in the scope: the goals of `exp` and `verify` say that the
application is irreducible, `KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))`, a condition as the
checker writes it (`Constraint.normalShapedB`). -/
example : registry.theory.scopeCarrierB = false ∧ registry_sourceTable.length = 14 ∧
    scopeTable.length = 14 := by
  decide +kernel

/-- The data `certify` runs with on WireGuard, with the entries of its source table in the scope
and the entries of its table of premise goals as graph sources (`builtinData`): the built-in
criteria's own data, over Diffie–Hellman. -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  registryDeductionFresh scopeTable registry_premiseTable

/-- They are the data of the model's criteria, as the frontend registers them
(`HasRedundancyCriteria`), with the raw table's entries in the scope. -/
example : D = (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
    (SourceEntry.graphSources scopeTable ++
      SourceEntry.graphSourcesWithPremises registry_premiseTable) :=
  rfl

/-- The steps `irecv` with `KD(exp(~0, ~1))`, then `ku_exp` with `KU(exp(~0, ~1))`. -/
abbrev kdThenKuExp : List (Witness.StepView protocolSig) :=
  Witness.views registry (Witness.ofNamed registry
    [("irecv", [.func .exp [.fresh 0, .fresh 1]]), ("ku_exp", [.fresh 0, .fresh 1])])

/-- **A construction of an application of `exp` after its deconstruction passes deconstruction
before construction** (`Witness.deconstructionFirstPairB`): the criterion asks for a `coerce` after
a `KD` of the same term only at the applications where the carrier is argument-wise, where the
checker adds one (`coerceAtSlot`), and WireGuard's carrier is not argument-wise at `exp`.  Asking
for it at every application fails these steps, so a leaf whose trace failed the criterion only
there was a residual case of `CarrierGaps.trace`. -/
example :
    Witness.pairwiseOrderedB
        (Witness.deconstructionFirstPairB D.transparent registry.theory.argwise) kdThenKuExp =
      true ∧
    Witness.pairwiseOrderedB (Witness.deconstructionFirstPairB D.transparent fun _ => true)
      kdThenKuExp = false := by
  decide +kernel

/-- The steps `irecv` with `KD(h(~0, ~1))`, then `ku_h` with `KU(h(~0, ~1))`. -/
abbrev kdThenKuH : List (Witness.StepView protocolSig) :=
  Witness.views registry (Witness.ofNamed registry
    [("irecv", [.func .h [.fresh 0, .fresh 1]]), ("ku_h", [.fresh 0, .fresh 1])])

/-- The steps `irecv` with `KD(~0)`, then `gen_fresh` with `KU(~0)`. -/
abbrev kdThenKuName : List (Witness.StepView protocolSig) :=
  Witness.views registry (Witness.ofNamed registry [("irecv", [.fresh 0]), ("gen_fresh", [.fresh 0])])

/-- The steps `irecv` with `KD(~0)`, then `ku_exp` of `exp(~0, ~1)` and `inv(~1)`, whose `KU` of
`exp(exp(~0, ~1), inv(~1))` normalizes to `KU(~0)`. -/
abbrev kdThenKuCollapse : List (Witness.StepView protocolSig) :=
  Witness.views registry (Witness.ofNamed registry
    [("irecv", [.fresh 0]), ("ku_exp", [.func .exp [.fresh 0, .fresh 1], .func .inv [.fresh 1]])])

/-- **A trace that fails deconstruction before construction only at an application is no residual
case** (`TraceResidual.deconstructionFirst`): the construction of `h(~0, ~1)` by `ku_h` after its
deconstruction fails the criterion, since the carrier is argument-wise at `h`, where the checker
asks for a `coerce`, but it is no `KU` of a fresh name (`Witness.nameCoercedPairB`).  A leaf
without a move has no such trace: the ordering move puts a `coerce` at the slot of the `KU`
(`SolvedForm.SolvedLaid.coerce_of_ku_kd_argwise`).  What is left is a `KU` of a fresh name after
its `KD`, by a step that is no `coerce`, as `gen_fresh` after `irecv` of `~0`. -/
example :
    Witness.pairwiseOrderedB
        (Witness.deconstructionFirstPairB D.transparent registry.theory.argwise) kdThenKuH =
      false ∧
    Witness.pairwiseOrderedB Witness.nameCoercedPairB kdThenKuH = true ∧
    Witness.pairwiseOrderedB Witness.nameCoercedPairB kdThenKuName = false := by
  decide +kernel

/-- **WireGuard's rules conclude only the fresh names of their premises**
(`GRuleRegistry.argwiseBoundB`, `ModelScope.bound`), so on a trace that replays, `gen_fresh` after
the `KD` of its name is no step: the name was drawn at or before the `KD`
(`fresh_drawn_conclusion`).  What is left of the residual case is a construction at a symbol where
the carrier is not argument-wise, whose application normalizes to the name
(`Witness.nameCollapsePairB`, `Witness.nameCoercedPairB_of_collapse`): `ku_exp` of `exp(~0, ~1)`
and `inv(~1)` after `irecv` of `~0`. -/
example :
    registry.argwiseBoundB = true ∧
    Witness.pairwiseOrderedB (Witness.nameCollapsePairB registry.theory.argwiseAt) kdThenKuName =
      true ∧
    Witness.pairwiseOrderedB Witness.nameCoercedPairB kdThenKuCollapse = false ∧
    Witness.pairwiseOrderedB (Witness.nameCollapsePairB registry.theory.argwiseAt)
      kdThenKuCollapse = false := by
  decide +kernel

/-- WireGuard's evidence is the checks' own record (`RegistryEvidence.ofSplit_eq_ofChecks`, which
the frontend emits as `registryEvidence_eq`). -/
theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

/-- Each entry of the table in the scope is one of the raw table's, which `source_table`
certified. -/
theorem scopeTable_checked :
    ∀ e ∈ scopeTable, e.CheckedOn registry
      (HasRedundancyCriteria.criteria (registry := registry)).checkerData
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun e he => registry_sourceTable.checked e (List.mem_filter.mp he).1

/-- **The table of the entries in the scope is a table of the scope** (`TableScope.of_scopeB`). -/
theorem tableScope : TableScope registry (D.withGraphSources []) scopeTable :=
  TableScope.of_scopeB evidence_eq rfl (fun e he => (scopeTable_checked e he).checks)
    registry_facts.kuLogged (List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2)
    (List.all_eq_true.mpr fun e he => List.all_eq_true.mp
      (show registry_sourceTable.all (·.closed.isEmpty) = true by decide +kernel) e
      (List.mem_filter.mp he).1)

/-- WireGuard's rules pass the shape tests of the scope: the facts about its rules are the
frontend's (`registry_facts`), and the kernel decides that no public name has a prime. -/
theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals are certified as premise sources over the traces
the criteria keep. -/
theorem premiseSources :
    ∀ g ∈ SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸
    SourceEntry.graphSourcesWithPremisesExtendOn registry _ registry_premiseTable.checked

/-- **WireGuard's model is in the model's part of the scope**, modulo the carrier's gaps: rules
without destructors whose side conditions are on variables, and Tamarin's intruder, which every
registry the frontend builds has (`registry_facts`, `RegistryFacts.ofSplit`); the entries of its
table in the scope and of its table of premise goals as its graph sources, symbol tables with every
fact and action symbol, and no public name with a prime, which the kernel decides.  The premise
entries keep the invariant where every context the checker reaches keeps it, which the carrier's
certificate states (`GraphScope.ofTables`, `CarrierGaps.invariant`). -/
theorem modelScope (gaps : CarrierGaps registry) : ModelScope registry D :=
  { registry_facts with
    graphSources := ⟨scopeTable, tableScope, .ofTables rfl registry_premiseTableScope
      (carrierCertificate gaps).invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **Every leaf WireGuard's search reaches and leaves open has its normal-form conditions at heads
where the carrier keeps a normal application under renaming** (`OpenReachable.normalHeadsKept`),
from every seed of the scope, over the laws the frontend proves of its carrier
(`registry_tableLaws`, `registry_searchFacts`, `registry_tableHeads`): its graph sources, the
entries of its source table in the scope and of its table of premise goals, bring theirs at such
heads by their certificates, as the scope asks of every source.  So the normal-form part of the
realization of a solved leaf needs no gap. -/
theorem normalHeadsKept {ctx₀ : Ctx protocolSig} {l : OpenLeaf protocolSig}
    (S : AnyCriteriaScope registry D ctx₀) (hl : OpenReachable registry D ctx₀ l) :
    SolvedForm.NormalHeadsKept registry l.ctx :=
  OpenReachable.normalHeadsKept registry_tableLaws registry_searchFacts registry_tableHeads S hl

/-! ## The normal-form conditions the gap `reducible` names

Every normal-form condition of a leaf the search reaches is `irreducible` at the head of a
normal-form pattern of one of the carrier's tables, or at a head a graph source brings of its own
(`OpenReachable.normalOrigins`), and every such head has a table at its arity (the certificate's
`tabled`, which the frontend proves for every model: `registry_tableHeadsTabled`); the entries of
WireGuard's tables bring none.  So over WireGuard's data the gap
`CarrierGaps.reducible` is asked only at the cases eager substitution leaves
(`SubstitutedResidual`), and of these only at a sorted metavariable whose sort condition is a
residual case of the sort conditions (`reducibleResidual_sort`). -/

/-- **Over WireGuard's data a residual case of a normal-form condition is one eager substitution
leaves** (`ReducibleResidual.substituted_of_tables`): neither a condition up to the arrangement of
AC factors nor one at a symbol without a table occurs. -/
theorem reducibleResidual_substituted {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry D.graphSources ctx) : SubstitutedResidual registry ctx :=
  ReducibleResidual.substituted_of_tables (D := D) registry_tableLaws tableScope
    registry_premiseTableScope rfl h

/-- Why an argument's resolution need not be a normal form where the definitions are substituted
(the residual case `unnormal` asks it): the checker writes `?2 = ?3·~4` in normal form, its
metavariables read as names after the condition's, but the check reads `?3` as a name above every
name of the condition, and a product orders its factors by their names, so `?3·~4` read so is no
normal form. -/
example : normPat registry.theory (.func .mult [.metaVar ⟨3⟩, .fresh 4]) =
      .func .mult [.metaVar ⟨3⟩, .fresh 4] ∧
    registry.theory.normTerm (.func .mult [.fresh 8, .fresh 4]) =
      .func .mult [.fresh 4, .fresh 8] := by
  decide +kernel

/-- Why that is no residual case: at `irreducible (exp(?1, ?2))` with `irreducible (exp('g', ?0))`,
`?1 = exp('g', ?0)` and `?2 = ?3·~4`, the case of a tower of exponentiations, which the check's
values take, has the argument patterns `exp(?0, ?1)` and `?2`, and matches the resolved arguments
`exp('g', ?0)` and `?3·~4` as they stand (`ResolvedCase`), whatever order the check's names give
the factors of `?3·~4`.  So the closer of irreducible applications reads a case that rewrites the
application (`rewritingVariant`), and closes the leaf, as the proof now reads
(`reducible_residual`). -/
example : rewritingVariant registry.theory [] [.func .exp [.const "g", .metaVar ⟨0⟩]] .exp
    [.func .exp [.const "g", .metaVar ⟨0⟩], .func .mult [.metaVar ⟨3⟩, .fresh 4]] = true := by
  decide +kernel

/-- The argument patterns of the cases of WireGuard's tables, those of `exp` and of `verify`: they
are metavariables, `one`, `DH-neutral`, `exp(?0, ?1)` and `aead(?0, ?1, ?3, ?2)`, and apply
neither `mult` nor `inv`. -/
example : (registry.theory.variants.flatMap fun V => V.cases.flatMap (·.args)).eraseDups =
    [.metaVar ⟨0⟩, .func .one [], .func .DH_neutral [], .metaVar ⟨1⟩,
      .func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩,
      .func .aead [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨3⟩, .metaVar ⟨2⟩], .metaVar ⟨3⟩] := by
  decide +kernel

/-- **Every argument pattern of the cases of WireGuard's tables is at heads where the carrier keeps
a normal application under renaming** (`headsKept`): `one` and `DH-neutral` are nullary, the
carrier is argument-wise at `aead`, and `exp` is the head of the normal-form pattern of its own
table, where the certificate's law `GTheory.TableHeadsKept` says so. -/
theorem tablesHeadsKept : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ q ∈ c.args,
    headsKept registry.theory q = true := by
  have h : (registry.theory.variants.all fun V => V.cases.all fun c =>
      c.args.all (headsKept registry.theory)) = true := by
    decide +kernel
  simpa only [List.all_eq_true] using h

/-- **On WireGuard's data a residual case of a normal-form condition is one of the sort
conditions**: eager substitution leaves only a sorted metavariable defined by an application
(`SubstitutedResidual.sorted`), since the residual case `unnormal` asks for an argument pattern of
a table that is not at heads that renaming keeps, and WireGuard's tables have none
(`tablesHeadsKept`, `SubstitutedResidual.sortResidual_of_headsKept`). -/
theorem reducibleResidual_sort {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry D.graphSources ctx) :
    ∃ c, Constraint.termCondition c ∈ ctx ∧ SortResidual registry ctx c :=
  (reducibleResidual_substituted h).sortResidual_of_headsKept tablesHeadsKept

/-- **The equations the gap `CarrierGaps.equation` names on WireGuard** (`EquationResidual`): an
equation that fails at one of Diffie–Hellman's heads (`BaseEquation`), since a residual case
`base` fails at one of the base's heads in WireGuard's description too (`groundHeads`); a case the
moves and closers at the ground heads leave (`GroundResidual`); or a sorted metavariable whose
sort condition is a residual case (`SortResidual`), which a side an irreducible pattern denotes
only modulo the theory is too (`EquationResidual.coveredModulo`): the residual case of the
normal-form conditions it leaves is one of the sort conditions on WireGuard
(`SubstitutedResidual.sortResidual_of_headsKept`, `tablesHeadsKept`).  A leaf whose equations fail
at `verify`, at `true` or at an argument-wise head is no case `base`, nor one whose equation at
Diffie–Hellman's heads has a side the leaf marks irreducible that the closers or the search's
decomposition read against the other (`MarkedSide`; `markedLeaf`, `markedPairLeaf` above), nor
one whose equation in the exponents the search's moves or the counting closers answer
(`GroupLeft`; `solveLeaf`, `rootLeaf`, `selfLeaf`, `invLeaf`, `countLeaf`, `splitLeaf`, `appLeaf`
above). -/
theorem equationResidual_cases {l : OpenLeaf protocolSig} (h : EquationResidual registry l) :
    BaseEquation registry (fun f => decide (f ∈ [Fun.exp, .mult, .inv, .one, .DH_neutral])) l ∨
      GroundResidual registry l.ctx l.memo ∨
      ∃ c, Constraint.termCondition c ∈ readCtx l.ctx ∧ SortResidual registry l.ctx c := by
  cases h with
  | sorted _ _ _ c _ _ _ hc _ _ hs => exact .inr (.inr ⟨c, hc, hs⟩)
  | base h => exact .inl (h _ _ groundHeads)
  | ground h => exact .inr (.inl h)
  | coveredModulo _ _ _ _ h =>
      obtain ⟨c, hc, hs⟩ := h.sortResidual_of_headsKept tablesHeadsKept
      exact .inr (.inr ⟨c, Ctx.mem_expand_of_mem hc rfl, hs⟩)

/-- **Why a side an irreducible pattern denotes only modulo the theory needs a definition the
search has not substituted** (`EquationResidual.coveredModulo`): with `?2 = exp(?3, ?4)` and
`?3 = exp(?5, inv(?4))`, an irreducible pattern with `?2` resolves to one with
`exp(exp(?5, inv(?4)), ?4)`, which is no open normal form.  Where `?3` is unsorted, the search
substitutes its definition into `?2`'s equation, which the checker writes in normal form,
`?2 = ?5`, so a leaf without a move has no such pair of definitions
(`sortedResidual_or_substituted`). -/
example : (Constraint.eqTerm (.metaVar ⟨2⟩)
      (.func .exp [.func .exp [.metaVar ⟨5⟩, .func .inv [.metaVar ⟨4⟩]], .metaVar ⟨4⟩]) :
        Constraint protocolSig).toNormal registry.theory =
      (Constraint.eqTerm (.metaVar ⟨2⟩) (.metaVar ⟨5⟩) : Constraint protocolSig) := by
  decide +kernel

/-- **WireGuard's criteria are in the scope**: the built-in criteria over Diffie–Hellman, with their
forbidden patterns, and a search that substitutes definitions as soon as it has them. -/
theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] registryDeductionOrder registryDeductionFresh :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- **On WireGuard's data, the realization of a solved leaf is no assumption**: no residual case
of `CarrierGaps.realized` occurs, since its carrier has the construction laws, which the frontend's
requirements of fresh names carry (`registryDeductionFresh`), and its criteria split only `pair`,
at which the carrier is argument-wise (`CriteriaScope.not_realizedResidual`).  The trace read off
a solved leaf realizes it over the laws the frontend proves (`CarrierCertificate.builtRealized`). -/
theorem not_realizedResidual : ¬ RealizedResidual registry D :=
  criteriaScope.not_realizedResidual

/-- **WireGuard's carrier has the construction laws** (`GTheory.ConstructionLaws`), which the
frontend's requirements of fresh names carry (`registryDeductionFresh`): normalization keeps a
term without destructors at its arities and invents no fresh name.  So the residual case `laws`
of `CarrierGaps.realized` does not occur on it, over any criteria data. -/
theorem constructionLaws : registry.theory.ConstructionLaws :=
  registryDeductionFresh.construction.laws

/-- **Over any criteria data, a residual case of the realization on this carrier is one whose data
split a head at which the carrier is not argument-wise** (`RealizedResidual.split`): the case
`laws` does not occur (`constructionLaws`).  The scope over any criteria (`AnyCriteriaScope`)
admits such data, written by hand with `exp` among their transparent heads; the criteria's own
data never have them (`not_realizedResidual`). -/
theorem realizedResidual_split {D' : CriteriaData protocolSig} (h : RealizedResidual registry D') :
    ∃ f n, (D'.transparent.contains (f, n) || D'.unions.contains f) = true ∧
      protocolSig.isDestructor f = false ∧ registry.theory.argwise f = false := by
  cases h with
  | laws hL => exact absurd constructionLaws hL
  | split hf hd ha => exact ⟨_, _, hf, hd, ha⟩

/-! ## `first_message_exec`, by `certify_proves_lemma` -/

/-- **The formula of an exists-trace lemma of the file** (`ModuloTheory.Sat` over the full
attacker), read off its statement by unification. -/
abbrev satFormula (φ : TraceFormula protocolSig) {P : Prop}
    (_ : P = ModuloTheory.Sat registry.withDestructorConstructions φ) : TraceFormula protocolSig :=
  φ

/-- **The formula of an all-traces lemma of the file** (`ModuloTheory.Holds` over the full
attacker), read off its statement by unification. -/
abbrev holdsFormula (φ : TraceFormula protocolSig) {P : Prop}
    (_ : P = ModuloTheory.Holds registry.withDestructorConstructions φ) : TraceFormula protocolSig :=
  φ

/-- The formula of `lemma first_message_exec: exists-trace`. -/
abbrev firstMessageExecFormula : TraceFormula protocolSig :=
  satFormula _ (P := Lemmas.first_message_exec) rfl

/-- **The negation of `first_message_exec` is a lemma of the scope** (`LemmaScope`), with no
reused lemma, modulo the carrier's gaps: `certify` proves an exists-trace lemma by a trace that
violates its negation.  The kernel decides the lemma's part. -/
theorem firstMessageExecScope (gaps : CarrierGaps registry) :
    LemmaScope registry D firstMessageExecFormula.neg [] [registryPairingHead]
      registryDeductionOrder registryDeductionFresh where
  model := modelScope gaps
  carrier := carrierCertificate gaps
  criteria := criteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified :=
    ⟨scopeTable, tableScope, .ofTables rfl (.unseeded (by decide +kernel)) premiseSources⟩

/-- **`certify`, ranked by WireGuard's oracle, proves the negation of `first_message_exec` against
the full attacker, reports a trace that violates it, or runs out of fuel**, whatever the fuel,
modulo the carrier's gaps (`certify_proves_lemma`): no other hypothesis is left but the kernel's
decisions and the model's declarations. -/
example (gaps : CarrierGaps registry) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts (firstMessageExecScope gaps) (by decide +kernel)
    (by simp) (heuristic := oracle) fuel "" true "attack" []

/-! ## The loop lemmas, by `certify_never_stuck_cases` -/

/-- The formula of `lemma loop_induction_resp`. -/
abbrev loopRespFormula : TraceFormula protocolSig :=
  holdsFormula _ (P := Lemmas.loop_induction_resp) rfl

/-- The formula of `lemma loop_induction_init`. -/
abbrev loopInitFormula : TraceFormula protocolSig :=
  holdsFormula _ (P := Lemmas.loop_induction_init) rfl

/-- The data of the step cases: the model's criteria with the entries of its table in the
scope and of its table of premise goals. -/
abbrev Dc := (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
  (SourceEntry.graphSources scopeTable ++
    SourceEntry.graphSourcesWithPremises registry_premiseTable)

/-- **The step cases of a loop lemma are in the scope** (`CasesScope`), modulo the carrier's gaps:
the kernel decides the lemma's part. -/
theorem casesScope (gaps : CarrierGaps registry) (φ : TraceFormula protocolSig)
    (hready : Induction.casesReady [] φ = true)
    (hcases : (Induction.stepCases [] φ).all (fun ctx =>
      ((Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
        registry.theory).seedScopeB registry.theory) = true)
    (hneg : TraceEval.decidesB registry.theory ((φ.restricted []).toNNF false) = true) :
    CasesScope registry Dc [] φ [] [registryPairingHead] registryDeductionOrder
      registryDeductionFresh where
  model := modelScope gaps
  carrier := carrierCertificate gaps
  criteria := criteriaScope
  ready := hready
  cases := List.all_eq_true.mp hcases
  negationDecided := hneg

/-- The model's criteria keep the prefixes of the traces they keep, as the induction needs. -/
instance prefixClosed : (Builtin.criteria registry [registryPairingHead] registryDeductionOrder
    registryDeductionFresh).PrefixClosed :=
  inferInstance

/-- The entries of the table in the scope are certified as graph sources. -/
theorem tableSources :
    ∀ g ∈ SourceEntry.graphSources scopeTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸ SourceEntry.graphSourcesExtendOn registry _ scopeTable_checked

/-- The entries of the table in the scope and of the table of premise goals are certified as graph
sources. -/
theorem scopeSources :
    ∀ g ∈ SourceEntry.graphSources scopeTable ++
        SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact tableSources g h
    · exact premiseSources g h

/-- **`certify by_induction`, ranked by WireGuard's oracle, proves `loop_induction_resp` over the
traces the criteria keep, or each step case gives a trace that violates it or runs out of fuel**,
whatever the fuel and the induction hypotheses marked, modulo the carrier's gaps
(`certify_never_stuck_cases`). -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_never_stuck_cases
    (casesScope gaps loopRespFormula (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simp) HasRedundancyCriteria.criteria (hR := prefixClosed) scopeSources rfl oracle H
    fuel "" true "attack" []

/-- **The same for `loop_induction_init`.** -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_never_stuck_cases
    (casesScope gaps loopInitFormula (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simp) HasRedundancyCriteria.criteria (hR := prefixClosed) scopeSources rfl oracle H
    fuel "" true "attack" []

/-! ## `sources`, by `certify_never_stuck_cases` -/

/-- **`certify by_induction`, ranked by WireGuard's oracle, proves `sources` over the traces the
criteria keep, or each step case gives a trace that violates it or runs out of fuel**, whatever the
fuel and the induction hypotheses marked, modulo the carrier's gaps (`certify_never_stuck_cases`).
Each of its five step cases negates `Ex #k. KU(x) @ #k & #k < #i`, a universal guarded by `KU`,
which the seed's part of the scope admits (`SeedScope.guarded`), as Tamarin admits any action as a
guard.  The data is the table of the entries in the scope, every entry of the raw table that
`certify` proves `sources` with, and the table of premise goals. -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_never_stuck_cases
    (casesScope gaps sourcesFormula (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by simp) HasRedundancyCriteria.criteria (hR := prefixClosed) scopeSources rfl oracle H
    fuel "" true "attack" []

/-! ## The loop lemmas as the `.spthy` file states them, by `certify_proves_lemma_cases` -/

/-- **Plans for every step case of `loop_induction_resp`, ranked by WireGuard's oracle, prove the
lemma as the `.spthy` file states it, against the full attacker over every trace; and each step
case has such a plan, a trace that violates it, or runs out of fuel**, modulo the carrier's gaps
(`certify_proves_lemma_cases`), with the data `certify` builds from the entries of the table in the
scope (`D`, which is `Dc`). -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
    (casesScope gaps loopRespFormula (by decide +kernel) (by decide +kernel) (by decide +kernel))
    ⟨scopeTable, tableScope, .ofTables rfl (.unseeded (by decide +kernel)) premiseSources⟩
    (by decide +kernel) (by simp)
    (heuristic := oracle) (hypotheses := H) fuel "" true "attack" []

/-- **The same for `loop_induction_init`.** -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
    (casesScope gaps loopInitFormula (by decide +kernel) (by decide +kernel) (by decide +kernel))
    ⟨scopeTable, tableScope, .ofTables rfl (.unseeded (by decide +kernel)) premiseSources⟩
    (by decide +kernel) (by simp)
    (heuristic := oracle) (hypotheses := H) fuel "" true "attack" []

/-- **`sources` is not stated against the full attacker**: it has `KU` actions, so it is not
bridgeable (`TraceFormula.bridgeableB`), and `certify_proves_lemma_cases`, whose bridge to the full
attacker reads no `KU`, does not apply; `sources` is stated over the model's non-redundant traces,
Tamarin's reading of a lemma about `KU` (`WireGuard.sources`), which `certify_never_stuck_cases`
covers above.  Its other conditions of the bridge hold. -/
example : (sourcesFormula.restricted []).bridgeableB = false ∧
    (sourcesFormula.restricted []).constructorOnly = true ∧
    (sourcesFormula.restricted []).quantifiesPub = false := by
  decide +kernel

/-! ## After `sources`: the table refined by it

`certify` proves `loop_induction_resp`, `loop_induction_init`, `first_message_exec`, `auth_resp`
and `auth_init` after the line `source_table with [sources]` (`Sources.lean`), with the table
refined by `sources` and the table of premise goals as its graph sources. All fourteen of the
refined table's entries are in the scope (`SourceEntry.scopeB`), each seeded with `sources`, which
holds on the traces the criteria keep by the table's certificate (`SeedsCertified.ofChecked`). The
statements below are about the data with those entries. -/

/-- **The entries of the refined table that are in the scope** (`SourceEntry.scopeB`): every one,
those of `exp` and `verify`, whose goals have a normal-form condition, among them. -/
abbrev refinedScopeTable : List (SourceEntry protocolSig) :=
  registry_refinedTable.filter (·.scopeB registry.theory)

/-- The data `certify` runs with after `sources`, with the entries of the refined table in the
scope and of the table of premise goals as graph sources (`builtinData`). -/
abbrev Dr := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  registryDeductionFresh refinedScopeTable registry_premiseTable

/-- Each entry of the refined table in the scope is one of the refined table's, which
`source_table with [sources]` certified, citing `sources`. -/
theorem refinedScopeTable_checked :
    ∀ e ∈ refinedScopeTable, e.CheckedOn registry
      (HasRedundancyCriteria.criteria (registry := registry)).checkerData
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun e he => registry_refinedTable.checked e (List.mem_filter.mp he).1

/-- **The entries of the refined table in the scope are a table of the scope**
(`TableScope.of_scopeB`): each entry's plan check from its start, `sources` in front of its goal,
is the certificate's first part. -/
theorem refinedTableScope : TableScope registry (Dr.withGraphSources []) refinedScopeTable :=
  TableScope.of_scopeB evidence_eq rfl (fun e he => (refinedScopeTable_checked e he).checks)
    registry_facts.kuLogged (List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2)
    (List.all_eq_true.mpr fun e he => List.all_eq_true.mp
      (show registry_refinedTable.all (·.closed.isEmpty) = true by decide +kernel) e
      (List.mem_filter.mp he).1)

/-- **WireGuard's model, with the entries of its refined table in the scope and of its table of
premise goals as its graph sources, is in the model's part of the scope**, modulo the carrier's
gaps. -/
theorem refinedModelScope (gaps : CarrierGaps registry) : ModelScope registry Dr :=
  { registry_facts with
    graphSources := ⟨refinedScopeTable, refinedTableScope, .ofTables rfl
      registry_premiseTableScope (carrierCertificate gaps).invariant rulesPass
      registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **Over the data with the refined table, too, a residual case of a normal-form condition is one
eager substitution leaves.** -/
theorem refinedReducibleResidual_substituted {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry Dr.graphSources ctx) : SubstitutedResidual registry ctx :=
  ReducibleResidual.substituted_of_tables (D := Dr) registry_tableLaws refinedTableScope
    registry_premiseTableScope rfl h

/-- WireGuard's criteria, with the refined table, are in the scope. -/
theorem refinedCriteriaScope :
    CriteriaScope registry Dr [registryPairingHead] registryDeductionOrder registryDeductionFresh :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- On WireGuard's data with the refined table too, the realization of a solved leaf is no
assumption (`not_realizedResidual`). -/
theorem refined_not_realizedResidual : ¬ RealizedResidual registry Dr :=
  refinedCriteriaScope.not_realizedResidual

/-- The entries of the refined table in the scope, with their seeds, and the entries of the table
of premise goals are certified over the traces the criteria keep: by their plan checks, and
`sources` by the table's certificate. -/
theorem refinedSourcesCertified :
    ∃ T, TableScope registry (Dr.withGraphSources []) T ∧
      SourcesCertified registry Dr T (Builtin.criteria registry [registryPairingHead]
        registryDeductionOrder registryDeductionFresh).NonRedundant :=
  ⟨refinedScopeTable, refinedTableScope,
    .ofTables rfl (.ofChecked refinedScopeTable_checked) premiseSources⟩

/-- **The negation of `first_message_exec` is a lemma of the scope with the refined table**
(`LemmaScope`), modulo the carrier's gaps. -/
theorem firstMessageExecRefinedScope (gaps : CarrierGaps registry) :
    LemmaScope registry Dr firstMessageExecFormula.neg [] [registryPairingHead]
      registryDeductionOrder registryDeductionFresh where
  model := refinedModelScope gaps
  carrier := carrierCertificate gaps
  criteria := refinedCriteriaScope
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified := refinedSourcesCertified

/-- **`certify`, ranked by WireGuard's oracle, with the entries of the refined table in the scope,
proves the negation of `first_message_exec` against the full attacker, reports a trace that
violates it, or runs out of fuel**, whatever the fuel, modulo the carrier's gaps
(`certify_proves_lemma`). -/
example (gaps : CarrierGaps registry) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts (firstMessageExecRefinedScope gaps) (by decide +kernel)
    (by simp) (heuristic := oracle) fuel "" true "attack" []

/-- **The step cases of a loop lemma are in the scope with the refined table** (`CasesScope`),
modulo the carrier's gaps. -/
theorem refinedCasesScope (gaps : CarrierGaps registry) (φ : TraceFormula protocolSig)
    (hready : Induction.casesReady [] φ = true)
    (hcases : (Induction.stepCases [] φ).all (fun ctx =>
      ((Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
        registry.theory).seedScopeB registry.theory) = true)
    (hneg : TraceEval.decidesB registry.theory ((φ.restricted []).toNNF false) = true) :
    CasesScope registry Dr [] φ [] [registryPairingHead] registryDeductionOrder
      registryDeductionFresh where
  model := refinedModelScope gaps
  carrier := carrierCertificate gaps
  criteria := refinedCriteriaScope
  ready := hready
  cases := List.all_eq_true.mp hcases
  negationDecided := hneg

/-- **Plans for every step case of `loop_induction_resp`, ranked by WireGuard's oracle, with the
entries of the refined table in the scope, prove the lemma as the `.spthy` file states it, against
the full attacker over every trace; and each step case has such a plan, a trace that violates it,
or runs out of fuel**, modulo the carrier's gaps (`certify_proves_lemma_cases`). -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
    (refinedCasesScope gaps loopRespFormula (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    refinedSourcesCertified (by decide +kernel) (by simp)
    (heuristic := oracle) (hypotheses := H) fuel "" true "attack" []

/-- **The same for `loop_induction_init`.** -/
example (gaps : CarrierGaps registry) (H : Ctx protocolSig → List (NNFFormula protocolSig))
    (fuel : Nat) :=
  certify_proves_lemma_cases registry_mergeFacts
    (refinedCasesScope gaps loopInitFormula (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    refinedSourcesCertified (by decide +kernel) (by simp)
    (heuristic := oracle) (hypotheses := H) fuel "" true "attack" []

end Tamalean.Examples.Native.WireGuard.Completeness
