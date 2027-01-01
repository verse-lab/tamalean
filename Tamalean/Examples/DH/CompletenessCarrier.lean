module

public import Tamalean.Examples.DH.Model
public import Tamalean.Metatheory.Search.CompletenessInduction
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Metatheory.Search.CompletenessInduction

/-!
# The Diffie–Hellman carrier with a ground equation in the completeness statements

DH (`dh.spthy`) and WireGuard have carriers of one shape: Tamarin's Diffie–Hellman theory, a layer
of destructor equations and one ground equation `verify(…) = true`.  The completeness statements
read such a carrier through its certificate modulo its gaps (`CarrierCertificate`, `CarrierGaps`).
This file shows, once, over DH's carrier, the kernel's counterexample to each fact the proofs of
the gaps read on a structural carrier, and the leaves where the search's moves and closers now
answer what a gap named before.  The two models' completeness examples
(`DH/Completeness.lean`, `Native/WireGuard/Completeness.lean`) state what their own carriers have
of the ground equation's heads and the residual cases their gaps leave, which these leaves show.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DH.CompletenessCarrier

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search Tamalean.Examples.DH.Dh

/-! ## The counterexamples to the facts the proofs of the gaps read today

Each fact holds on a structural carrier, which the proofs of the gaps read there
(`CarrierCertificate.of_structural`), and fails on this one. -/

/-- The term `g`. -/
def g : protocolSig.GTerm := .const "g"
/-- The term `exp(g, ~0)`. -/
def gx : protocolSig.GTerm := .func Fun.exp [g, .fresh 0]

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
example : registry.theory.normTerm (.func Fun.mult [.fresh 0, .fresh 1]) =
      .func Fun.mult [.fresh 0, .fresh 1] ∧
    registry.theory.normTerm (.func Fun.mult [.const "A'", .fresh 5]) =
      .func Fun.mult [.fresh 5, .const "A'"] := by
  decide +kernel

/-- So the carrier does not keep a normal application of `mult` under renaming
(`Normalization.RenamingKeeps` with the identity, which the realization of a condition
`irreducible` reads, `SolvedForm.SolvedPre.holdsB_irreducible`): renaming `~0` into `A'` and `~1`
into `~5` turns the normal form `mult(~0, ~1)` into an application that is not one.  The search
marks a construction of `mult` irreducible only up to the arrangement of its factors
(`irreducibleAC`), which reads the law up to that arrangement. -/
example : ¬ Normalization.RenamingKeeps registry.theory.normTerm id
    (Fun.mult : protocolSig.FunSym) := fun h => by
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
example : registry.theory.normTerm (.func Fun.exp [gx, .func Fun.one []]) = gx := by decide +kernel

example : ¬ registry.theory.NormArgwiseOnConstructors := fun h => by
  have := h Fun.exp rfl [gx, .func Fun.one []]
  revert this
  decide +kernel

/-- The carrier is argument-wise neither at Diffie–Hellman's heads nor at the ground equation's;
it is at the free constructors. -/
example : [Fun.exp, .mult, .inv, .one, .DH_neutral, .verify, .«true»].all
      (registry.theory.argwise · = false) = true ∧
    [Fun.sign, .pk, .format].all (registry.theory.argwise · = true) = true := by
  decide +kernel

/-- The pattern `exp(exp(g, ?0), ?1)`. -/
def pa : protocolSig.GTermPattern :=
  .func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨0⟩], .metaVar ⟨1⟩]
/-- The pattern `exp(exp(g, ?1), ?0)`. -/
def pb : protocolSig.GTermPattern :=
  .func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨1⟩], .metaVar ⟨0⟩]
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
not commute with `exp` (above): a leaf that fails only the trace check is a residual
case of `CarrierGaps.trace` (`TraceResidual`) wherever the trace read off it fails deconstruction
before construction at a fresh name by a construction that may collapse to the name
(`deconstructionFirst`, `Witness.nameCollapsePairB`).  It never fails pairing
(`not_coerceCollapsed`), the `KD` merge (`OpenReachable.kdMerged_of_trace`), fresh names
(`OpenReachable.kdFreshNamed_of_trace`), nor deconstruction before construction elsewhere
(`SolvedForm.SolvedLaid.deconstructionFirst_of_names`), below. -/
example : ¬ SolvedForm.TermFacts registry := fun h => by
  have := h.constructorsNormal Fun.exp rfl [gx, .func Fun.one []]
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

/-- **Pairing over the carrier is no residual case** (`not_coerceCollapsed`), though an
application of `exp`, at which the carrier is not argument-wise, can normalize to a pair:
`exp(<'a', 'b'>, one)` normalizes to `<'a', 'b'>`.  A `coerce` whose premise resolves to such an
application would conclude a pair on the trace while the forbidden pattern of pairing read the
head `exp` (`CoerceCollapsed`).  No leaf the completeness statements read has one: the forbidden
pattern reads a variable premise in normal form after the definitions, and a leaf without a move
has its application premises in normal form and as the definitions resolve them
(`SolvedForm.SolvedLaid.not_collapsed`). -/
example : registry.theory.normTerm
      (.func Fun.exp [.func Fun.pair [.const "a", .const "b"], .func Fun.one []]) =
    .func Fun.pair [.const "a", .const "b"] := by
  decide +kernel

/-- The node of a `coerce` whose premise is `?k`. -/
def coerceAt (k : Nat) : Checker.Node protocolSig :=
  { rule := AttackerRules.coerce protocolSig, inst := [.metaVar ⟨k⟩] }

/-- A `coerce` of `?2`, with `?2 = exp(?3, ?4)` and `?3 = exp(<?0, ?1>, inv(?4))`. -/
def coercePairCtx : Ctx protocolSig :=
  [.node ⟨0⟩ (coerceAt 2),
    .eqTerm (.metaVar ⟨2⟩) (.func Fun.exp [.metaVar ⟨3⟩, .metaVar ⟨4⟩]),
    .eqTerm (.metaVar ⟨3⟩) (.func Fun.exp [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func Fun.inv [.metaVar ⟨4⟩]])]

/-- **The forbidden pattern of pairing reads a variable premise with its value's head**: at
`coerce(?2)` with `?2 = exp(?3, ?4)` and `?3 = exp(<?0, ?1>, inv(?4))`, the premise resolves to
`exp(exp(<?0, ?1>, inv(?4)), ?4)`, whose normal form `<?0, ?1>` the pattern reads, so it closes
the leaf (`illegalCoerceShape`, `resolveNorm`). -/
example : ForbiddenPattern.resolvedStepCheck registry.theory
    (illegalCoerceShape registry [registryPairingHead]) (.of coercePairCtx) coercePairCtx =
      true := by
  decide +kernel

/-- **A premise `exp(<?0, ?1>, ?2)` with `?2` defined by `?3·inv(?3)` is no leaf's**: such an
application premise would collapse to a pair, but the
checker writes every equation in normal form (`Constraint.toNormal`), which makes that definition
`?2 = one`; the search substitutes it, and the node, written in normal form too, reads `<?0, ?1>`,
which the forbidden pattern of pairing reads. -/
example : (Constraint.eqTerm (.metaVar ⟨2⟩)
      (.func Fun.mult [.metaVar ⟨3⟩, .func Fun.inv [.metaVar ⟨3⟩]]) :
        Constraint protocolSig).toNormal registry.theory =
      (Constraint.eqTerm (.metaVar ⟨2⟩) (.func Fun.one []) : Constraint protocolSig) ∧
    normNodeTerm registry.theory (.func Fun.exp [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func Fun.one []]) = .func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩] := by
  decide +kernel

/-- The node of an `irecv` whose message is `?k`. -/
def irecvAt (k : Nat) : Checker.Node protocolSig :=
  { rule := AttackerRules.irecv protocolSig, inst := [.metaVar ⟨k⟩] }

/-- Two `irecv` nodes, of `?2` and of `?0`, with `?2 = exp(?3, ?4)` and `?3 = exp(?0, inv(?4))`. -/
def kdMergeCtx : Ctx protocolSig :=
  [.node ⟨0⟩ (irecvAt 2), .node ⟨1⟩ (irecvAt 0),
    .eqTerm (.metaVar ⟨2⟩) (.func Fun.exp [.metaVar ⟨3⟩, .metaVar ⟨4⟩]),
    .eqTerm (.metaVar ⟨3⟩) (.func Fun.exp [.metaVar ⟨0⟩, .func Fun.inv [.metaVar ⟨4⟩]])]

/-- **The `KD` merge over the carrier is no residual case**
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
    .eqTerm (.metaVar ⟨2⟩) (.func Fun.exp [.metaVar ⟨3⟩, .func Fun.inv [.metaVar ⟨4⟩]]),
    .eqTerm (.metaVar ⟨3⟩) (.func Fun.exp [.const "g", .metaVar ⟨4⟩])]

/-- **Fresh names over the carrier are no residual case**
(`OpenReachable.kdFreshNamed_of_trace`), though normalization does not commute with `exp`: the
forbidden pattern of fresh names reads a premise `KD` in open normal form after the definitions,
which has no fresh name where the value has none, and whose variables the leaf then sorts public
(`SolvedForm.normPat_freshFree_of_eval`).  At `coerce(?2)` with `?2 = exp(?3, inv(?4))` and
`?3 = exp('g', ?4)`, the premise resolves to `exp(exp('g', ?4), inv(?4))`, which has the variable
`?4`, to which the construction gives a fresh name, but the pattern reads its normal form `'g'`,
so it closes the leaf (`kdFreshShape`, `resolveNorm`). -/
example : (Resolved.of registry (readCtx freshNamesCtx)).res (.metaVar ⟨2⟩) =
      .func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨4⟩], .func Fun.inv [.metaVar ⟨4⟩]] ∧
    ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape (.of freshNamesCtx)
      freshNamesCtx = true := by
  decide +kernel

/-! ## The equations and sort conditions the gaps no longer name -/

/-- The pattern `verify(<?0, ?3>, ?4)`. -/
def verifyPair : protocolSig.GTermPattern :=
  .func Fun.verify [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨3⟩], .metaVar ⟨4⟩]

/-- The context `irreducible R`, `?0 = R`. -/
def occursLeaf (R : protocolSig.GTermPattern) : Ctx protocolSig :=
  [.irreducible R, .eqTerm (.metaVar ⟨0⟩) R]

/-- **The occurs check on the model** (`GroundResidual.occursUnmarked`): in
`?0 = verify(<?0, ?3>, ?4)` with the application irreducible the occurs check that looks inside
marked applications closes the leaf (`occursClash`). -/
example : occursPair registry.theory.argwise (.metaVar ⟨0⟩) verifyPair = false ∧
    (irreducibleCover registry.theory (irreducibles (occursLeaf verifyPair))
      (resolvedIn registry (occursLeaf verifyPair)) verifyPair).isSome = true ∧
    occursClash registry (readCtx (occursLeaf verifyPair)) = true := by
  decide +kernel

/-- The pattern `exp(?0, ?3)`. -/
def expArg : protocolSig.GTermPattern :=
  .func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨3⟩]

/-- The pattern `<?1, exp(?0, ?3)>`. -/
def pairExp : protocolSig.GTermPattern :=
  .func Fun.pair [.metaVar ⟨1⟩, expArg]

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
    (variantsOf registry.theory Fun.exp 2).any (fun V =>
      V.cases.all (variantCaseNews registry.theory Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨3⟩])) = true := by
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
    (R := pairExp) (g := Fun.exp) (as := [.metaVar ⟨0⟩, .metaVar ⟨3⟩]) ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_
    (fun _ h => by cases h) ?_ (fun a => AttackerMoves.splitBounded_of_noKeep ?_ a _)) hm
  all_goals decide +kernel

/-- The context `?0 = <?1, inv(?0)>`. -/
def pairInvLeaf : Ctx protocolSig :=
  [.eqTerm (.metaVar ⟨0⟩) (.func Fun.pair [.metaVar ⟨1⟩, .func Fun.inv [.metaVar ⟨0⟩]])]

/-- **What is left of `GroundResidual.occursUnmarked`: a head without a table on the way.**  In
`?0 = <?1, inv(?0)>`, whose normal-form conditions are as the search writes them (it has none),
the occurs check stops at `inv(?0)`, which is neither argument-wise nor marked, and `inv` has no
table at arity one, so the search has no split there (`variantEquationMoves`); the leaf has no
move. -/
example : NormalConditions registry.theory pairInvLeaf ∧
    occursClash registry (readCtx pairInvLeaf) = false ∧
    (variantsOf registry.theory Fun.inv 1).isNone = true ∧
    (variantEquationMoves registry pairInvLeaf {}).isEmpty = true := by
  refine ⟨fun c hc => ?_, by decide +kernel⟩
  simp only [pairInvLeaf, List.mem_singleton] at hc
  subst hc
  rfl

/-- The pattern `exp(?0, ?1)`. -/
def exp01 : protocolSig.GTermPattern :=
  .func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- The pattern `exp(?2, ?3)`. -/
def exp23 : protocolSig.GTermPattern :=
  .func Fun.exp [.metaVar ⟨2⟩, .metaVar ⟨3⟩]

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
  have htab : (variantsOf registry.theory Fun.exp 2).isSome = true := by decide +kernel
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hacc
  refine acceptedMoves_ne_nil_of_variantEquation (irreducibleEq_mem_variantEquationMoves
    (f := Fun.exp) (is := [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) (js := [.metaVar ⟨2⟩, .metaVar ⟨3⟩])
    ?_ ?_ (fun h => by simp [variantsOf, h] at htab) ?_ ?_ rfl ?_) hm
  all_goals decide +kernel

/-- The pattern `<?2, ?3>`. -/
def pair23 : protocolSig.GTermPattern :=
  .func Fun.pair [.metaVar ⟨2⟩, .metaVar ⟨3⟩]

/-- The context with `exp(?0, ?1)` irreducible and `exp(?0, ?1) = <?2, ?3>`. -/
def markedPairLeaf : Ctx protocolSig :=
  [.irreducible exp01, .eqTerm exp01 pair23]

/-- **An exponentiation the leaf marks irreducible against a pair is no residual case at
the Diffie–Hellman heads either**: the heads do not clash as `sortedClash` reads them, since
`exp(?0, ?1)` may normalize to a pair (`?1 = one`), so the gap named it before; but the leaf marks
it irreducible, which the closer of irreducible applications reads (`MarkedSide`,
`irreducibleClash`). -/
example : mayBeHeaded registry.theory [] Fun.pair exp01 = true ∧
    MarkedSide registry markedPairLeaf exp01 pair23 ∧
    leafCloses registry markedPairLeaf = true := by
  have hpair : registry.theory.argwise Fun.pair = true := by decide +kernel
  exact ⟨by decide +kernel, ⟨Fun.exp, [.metaVar ⟨0⟩, .metaVar ⟨1⟩], by decide +kernel,
    by decide +kernel, by decide +kernel, .inl fun _ => by simp [mayBeHeaded, pair23, hpair]; decide⟩,
    by decide +kernel⟩

/-- The pattern `exp('g', ?0)`. -/
def expG0 : protocolSig.GTermPattern :=
  .func Fun.exp [.const "g", .metaVar ⟨0⟩]

/-- **A metavariable inside an exponentiation the leaf marks irreducible is no residual case at
the Diffie–Hellman heads** (`BaseEquation.occurs`): in `?0 = exp('g', ?0)` with the application
irreducible, `?0` is below `exp`, at which the carrier is not argument-wise, so the occurs check
below argument-wise heads only does not fire (`occursPair`), but the one that looks inside marked
applications closes the leaf (`occursClash`, `leafCloses_of_occursPairIn`). -/
example : occursPair registry.theory.argwise (.metaVar ⟨0⟩) expG0 = false ∧
    occursClash registry (readCtx (occursLeaf expG0)) = true := by
  decide +kernel

/-- The exponents' group: `mult`, `inv`, `one`. -/
def exponents : SymbolGroup protocolSig.toGTermSignature := ⟨Fun.mult, some Fun.inv, Fun.one, []⟩

/-- The carrier records one group, the exponents'. -/
theorem groups_eq : registry.theory.groups = [exponents] := rfl

/-- The pattern `?0·~1`. -/
def mult0f1 : protocolSig.GTermPattern :=
  .func Fun.mult [.metaVar ⟨0⟩, .fresh 1]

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
  .func Fun.mult [.metaVar ⟨0⟩, .metaVar ⟨0⟩]

/-- The pattern `~1·~1`. -/
def multf1f1 : protocolSig.GTermPattern :=
  .func Fun.mult [.fresh 1, .fresh 1]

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
  .func Fun.inv [.metaVar ⟨0⟩]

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
  .func Fun.mult [mult00, .metaVar ⟨2⟩]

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

/-- The pattern `pk(?0)`. -/
def pk0 : protocolSig.GTermPattern := .func Fun.pk [.metaVar ⟨0⟩]

/-- The pattern `pk(?1)`. -/
def pk1 : protocolSig.GTermPattern := .func Fun.pk [.metaVar ⟨1⟩]

/-- The pattern `pk(?0)·?2·?2`. -/
def multPk022 : protocolSig.GTermPattern :=
  .func Fun.mult [.func Fun.mult [pk0, .metaVar ⟨2⟩], .metaVar ⟨2⟩]

/-- The context with `pk(?0)·?2·?2 = pk(?1)`. -/
def appLeaf : Ctx protocolSig :=
  [.eqTerm multPk022 pk1]

/-- **Nor is an equation in the exponents with two atoms that are applications of one
argument-wise symbol, which the leaf neither equates nor keeps apart** (`AppsSettled`): in
`pk(?0)·?2·?2 = pk(?1)`, `?0` and `?1` are inside atoms and `?2` has coefficient `2`, so the
search solves for no metavariable, and the counts do not refute the equation, as `pk(?0)` may
be `pk(?1)`; so the gap named it before.  But `pk(?0)` and `pk(?1)` are not equal open
terms, not apart in the leaf, and the path has not split them; and the leaf fails no equation
smaller than this one, its only one (`SmallerFails`). -/
example : equated registry (ctxDefs registry.theory (readCtx appLeaf))
      ((ctxDefs registry.theory (readCtx appLeaf)).length + 1) multPk022 pk1 = false ∧
    checkDecomposeTermEqReduction registry (Supply.ofCtx appLeaf) appLeaf multPk022 pk1 =
      none ∧
    leafCloses registry appLeaf = false ∧
    ¬ GroupLeft registry appLeaf {} multPk022 pk1 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, fun h => ?_⟩
  rcases h.2.2.1 with h | ⟨p, q, hpq, -, hs⟩
  · have := h exponents (by rw [groups_eq]; exact List.mem_singleton_self _) (by decide +kernel)
      (by decide +kernel) (fun i hi => by cases hi; decide +kernel) (by decide +kernel) pk0
      (by decide +kernel) pk1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    revert this
    decide +kernel
  · have hread : readCtx appLeaf = [.eqTerm multPk022 pk1] := by decide +kernel
    rw [hread, List.mem_singleton] at hpq
    simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.mEq.injEq, true_and] at hpq
    obtain ⟨rfl, rfl⟩ := hpq
    rw [show resolvedIn registry appLeaf multPk022 = multPk022 by decide +kernel,
      show resolvedIn registry appLeaf pk1 = pk1 by decide +kernel] at hs
    exact Nat.lt_irrefl _ hs

/-- **So the leaf has a move**: the split of `pk(?0)` and `pk(?1)` into equal or apart
(`equalCaseHeld_of_noMove`, `splitGroupAtoms`), whose equal case adds `?0 = ?1`, which the leaf
lacks. -/
example : acceptedMoves registry {} appLeaf {} ≠ [] := by
  intro h
  have := equalCaseHeld_of_noMove h (G := exponents)
    (by rw [groups_eq]; exact List.mem_singleton_self _) (l := multPk022) (r := pk1)
    (List.mem_cons_self ..) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (a := pk0) (b := pk1) (i := 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  unfold EqualCaseHeld at this
  revert this
  decide +kernel


/-- Why the base's heads are excluded from the clash of the ground equation's constant
(`GroundHeads.rhsClash`): `true = exp(?0, ?1)` holds at `?0 = true`, `?1 = one`, so the carrier
does not clash the two, and the equation is the base's to answer. -/
example : registry.theory.normTerm (.func Fun.exp [.func Fun.«true» [], .func Fun.one []]) =
      .func Fun.«true» [] ∧
    registry.theory.clashTerm (.func Fun.«true» []) (.func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) =
      false := by
  decide +kernel


end Tamalean.Examples.DH.CompletenessCarrier
