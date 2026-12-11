module

public import Tamalean.Examples.DH.Types
public import Tamalean.Core.Search.CompletenessInduction
meta import Tamalean.Examples.DH.Types
meta import Tamalean.Core.Search.CompletenessInduction

/-!
# Signed Diffie–Hellman in the completeness statements, modulo the carrier's gaps

The completeness statements take what they read of the carrier as its certificate
(`CarrierCertificate`): the laws the frontend proves for every model, `dh.spthy`'s included, and
the gaps (`CarrierGaps`).  This file states the certificate of the model's carrier modulo the gaps
(`carrierCertificate`), puts the model, its criteria and its tables in the scope, and applies the
statements to the seven lemmas of the file: `certify_never_stuck_cases` to the step cases of
`types`, and `certify_proves_lemma` to the other six with the table refined by `types`, each with
every other hypothesis decided by the kernel or one of the model's declarations, as
`Examples/Native/WireGuard/Completeness.lean` does for WireGuard.

**The carrier and its residual cases.**  The carrier has WireGuard's shape: Tamarin's
Diffie–Hellman theory, a layer of destructor equations (`extract`, the five `exᵢ`, implicit
pairing's two) and one ground equation, `verify(sign(m, k), pk(k)) = true`.  The residual cases of
the gaps that it reaches are WireGuard's:

* `realized`: none on the model's data (`not_realizedResidual`, `refined_not_realizedResidual`);
  over any criteria data only `split`, data written by hand that split a head at which the carrier
  is not argument-wise, as the carrier has the construction laws (`constructionLaws`,
  `realizedResidual_split`);
* `equation`: `base`, an equation that fails at `exp`, `mult`, `inv`, `one` or `DH-neutral`
  (`equationResidual_cases`), though no longer between two exponentiations the leaf marks
  irreducible, nor between a marked exponentiation and a pair, nor between exponentiations no
  irreducible pattern denotes where the split of a side by its variants is a move
  (`exp(?0, ~1) = exp('g', ~2)`), nor one in the exponents that the search solves for a
  metavariable (`?0·~1 = ~2`, `?0 = ?0·?0`), that has a root (`?0·?0 = ~1·~1`, `?0 = inv(?0)`),
  that the counting closers refute (`?0·?0 = ~1`), where the search splits a sorted metavariable
  and a name of its sort (`?0·?0·?2 = ~1` with `?2` sorted fresh), or where it splits two public
  keys (`pk(?0)·?2·?2 = pk(?1)`), nor at an exponentiation whose table has a case that names
  nothing new but asks an equation the leaf lacks (`exp(?0, ?1·?2) = exp('g', ~2)`) (below);
  nor where the leaf has that equation already (`?1·?2 = one`), which then fails and is smaller:
  every argument pattern of the tables without a metavariable is a constant in open normal form
  (`tablesClosedArgs`, `variantSideKept_closedArgs`, below); and every case of `exp`'s table names
  something new whatever the arguments or rewrites each application it is the case of, so nothing
  is left of the split of an exponentiation no irreducible pattern denotes and the path has not
  split (`expCasesSettled`, `not_variantSideKept_exp`, below); a leaf can have no move there, with a
  metavariable inside a marked exponentiation below a product that is also the other side
  (`occursProdLeaf`, below); `ground`, the cases the
  moves and closers at `verify` and `true` leave (`GroundResidual`), among them
  `?0 = <?1, inv(?0)>`, though no longer `?0 = <?1, exp(?0, ?3)>` (below); `sorted` and
  `coveredModulo`, through the residual cases of `sort`;
* `sort`: a sorted metavariable defined by a group term the search does not solve
  (`GroupUnsolved`: `coefficients`, only where the search has no linear move on the equation,
  since the exponents' group is torsion-free, below), where a leaf can have no move at all
  (`oddLeaf`, below); not `arity` nor `otherHead`, which the kernel excludes (below);
* `reducible`: only the residual cases of `sort` (`reducibleResidual_sort`): eager substitution
  leaves only its own cases (`reducibleResidual_substituted`), and their `unnormal` case does not
  occur, since every argument pattern of the model's tables is at heads that renaming keeps
  (`tablesHeadsKept`);
* `trace`: every case of `TraceResidual`, since the carrier lacks the construction's facts
  (below), with Diffie–Hellman's deconstruction rules `d_exp_0`, `d_exp_1`, `d_mult_0`,
  `d_mult_1` and `d_inv_0` in the case of deconstruction before construction, which is left only
  at a `KU` of a fresh name after its `KD` from a step that is no `coerce`.

**The data.**  `types` is proved over the model's raw table with every entry in the scope
(`scopeTable`, 6 entries) and its table of premise goals (9 entries, `premiseTableScope`); the
other six lemmas over the table refined by `types` (`refinedScopeTable`, 6 entries, each seeded
with `types`) and the table of premise goals, as `Lemmas.lean` proves them.  The statements hold
for every heuristic, the one `certify` runs with among them.
-/

@[expose] public section

namespace Tamalean.Examples.DH.Completeness

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search Tamalean.Examples.DH.Dh

/-! ## The certificate of the carrier, modulo its gaps -/

/-- **The model's carrier has the certificate modulo its gaps**: the laws the frontend proves
(`registry_tableLaws`, `registry_searchFacts`, `registry_generic`, `registry_namesKept`,
`registry_tableHeads`, `registry_tableHeadsTabled`), and the gaps `gaps`. -/
theorem carrierCertificate (gaps : CarrierGaps registry) : CarrierCertificate registry :=
  { gaps with
    tables := registry_tableLaws
    search := registry_searchFacts
    generic := registry_generic
    names := registry_namesKept
    heads := registry_tableHeads
    tabled := registry_tableHeadsTabled }

/-! ## What the carrier lacks: the facts the proofs of the gaps read on a structural carrier -/

/-- The term `exp('g', ~0)`. -/
def gx : protocolSig.GTerm := .func .exp [.const "g", .fresh 0]

/-- The carrier lacks the construction's facts (`SolvedForm.TermFacts`): normalization does not
commute with `exp`, as `exp(exp('g', ~0), one)` normalizes to `exp('g', ~0)`.  So a leaf that
fails only the trace check is a residual case of `CarrierGaps.trace` at each criterion the trace
read off it fails (`TraceResidual`). -/
example : ¬ SolvedForm.TermFacts registry := fun h => by
  have := h.constructorsNormal .exp rfl [gx, .func .one []]
  revert this
  decide +kernel

/-- The carrier is argument-wise neither at Diffie–Hellman's heads nor at the ground equation's;
it is at the free constructors. -/
example : [Fun.exp, .mult, .inv, .one, .DH_neutral, .verify, .«true»].all
      (registry.theory.argwise · = false) = true ∧
    [Fun.sign, .pk, .format].all (registry.theory.argwise · = true) = true := by
  decide +kernel

/-- Diffie–Hellman's own deconstruction rules fail deconstruction before construction's check of
one rule (`DeconstructionFirst.ruleOkB`), as on WireGuard, which the completeness statements do
not read.  The case `TraceResidual.deconstructionFirst` is a construction instead, whose
application normalizes to a fresh name the attacker has as `KD` (`Witness.nameCollapsePairB`):
`ku_exp` of `exp(~n, c)` and `inv(c)`. -/
example : (registry.rules.filter fun lr => !DeconstructionFirst.ruleOkB registry.rules lr).map
    (·.name) = ["d_exp_0", "d_exp_1", "d_mult_0", "d_mult_1", "d_inv_0"] := by
  decide +kernel

/-! ## The equations and sort conditions the gaps name -/

/-- **The carrier has what the progress cases at the ground equation's heads read**
(`GroundHeads`, emitted by the frontend), with the builtin's five symbols as the base's heads. -/
theorem groundHeads : GroundHeads registry.theory groundRules
    fun f => decide (f ∈ [Fun.exp, .mult, .inv, .one, .DH_neutral]) := by
  have hB : (fun f => !(Theories.DHGroup.rtheory theorySymbols :
      RTheory protocolSig.toGTermSignature).isOpaque f) =
      fun f => decide (f ∈ [Fun.exp, .mult, .inv, .one, .DH_neutral]) :=
    funext fun f => by cases f <;> decide +kernel
  exact hB ▸ registry_groundHeads

/-- **Every argument pattern of the cases of the model's tables is at heads where the carrier keeps
a normal application under renaming** (`headsKept`): `one` and `DH-neutral` are nullary, the
carrier is argument-wise at `sign` and `pk`, and `exp` is the head of the normal-form pattern of its
own table, where the certificate's law `GTheory.TableHeadsKept` says so. -/
theorem tablesHeadsKept : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, ∀ q ∈ c.args,
    headsKept registry.theory q = true := by
  have h : (registry.theory.variants.all fun V => V.cases.all fun c =>
      c.args.all (headsKept registry.theory)) = true := by
    decide +kernel
  simpa only [List.all_eq_true] using h

/-- **The equations the gap `CarrierGaps.equation` names on the model**: an equation that fails
at one of Diffie–Hellman's heads, a case the moves and closers at `verify` and `true` leave, or a
sorted metavariable whose sort condition is a residual case, which a side an irreducible pattern
denotes only modulo the theory is too (`EquationResidual.coveredModulo`): the residual case of the
normal-form conditions it leaves is one of the sort conditions on the model
(`SubstitutedResidual.sortResidual_of_headsKept`, `tablesHeadsKept`). -/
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

/-- The pattern `verify(<?0, ?3>, ?4)`. -/
def verifyPair : protocolSig.GTermPattern :=
  .func .verify [.func .pair [.metaVar ⟨0⟩, .metaVar ⟨3⟩], .metaVar ⟨4⟩]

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
the Diffie–Hellman heads either**: the heads do not clash as `sortedClash` reads them, since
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

/-- The pattern `exp('g', ?0)`. -/
def expG0 : protocolSig.GTermPattern :=
  .func .exp [.const "g", .metaVar ⟨0⟩]

/-- **A metavariable inside an exponentiation the leaf marks irreducible is no residual case at
the Diffie–Hellman heads** (`BaseEquation.occurs`): in `?0 = exp('g', ?0)` with the application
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

/-- The pattern `pk(?0)`. -/
def pk0 : protocolSig.GTermPattern := .func .pk [.metaVar ⟨0⟩]

/-- The pattern `pk(?1)`. -/
def pk1 : protocolSig.GTermPattern := .func .pk [.metaVar ⟨1⟩]

/-- The pattern `pk(?0)·?2·?2`. -/
def multPk022 : protocolSig.GTermPattern :=
  .func .mult [.func .mult [pk0, .metaVar ⟨2⟩], .metaVar ⟨2⟩]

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

/-- **No sort condition is a residual case at another head** (`SortResidual.otherHead`): every
constructor with arguments at which the carrier is not argument-wise has a table the search splits
on (`exp`), is a symbol of the exponents' group (`mult`, `inv`), or has a head in every case of its
table (`verify`). -/
example : ∀ f : Fun, protocolSig.isDestructor f = false → registry.theory.argwise f = false →
    protocolSig.funArity f ≠ 0 →
    (splitVariantsOf registry.theory f (protocolSig.funArity f)).isSome = true ∨
      registry.theory.groups.any (·.headed (.func f [])) = true ∨
      (variantsOf registry.theory f (protocolSig.funArity f)).any (fun V =>
        V.cases.all fun v => (variantArgHead registry.theory v v.result).isSome) = true := by
  intro f
  cases f <;> decide +kernel

/-- **Nor for the arities of its group** (`GroupUnsolved.arity`). -/
example : ∀ G ∈ registry.theory.groups, protocolSig.funArity G.op = 2 ∧
    ∀ i, G.inv = some i → protocolSig.funArity i = 1 := by
  decide +kernel

/-- **The exponents' group is torsion-free** (`GTheory.torsionFree`), so the search's linear moves
apply to it (`GroupUnsolved.coefficients`). -/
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

/-! ## The model's part of the scope -/

/-- **The model's table of premise goals is one of the completeness statements' scope**
(`PremiseTableScope`): the kernel decides that each of its 9 entries passes the test of a premise
entry. -/
theorem premiseTableScope :
    PremiseTableScope registry (HasRedundancyCriteria.criteria (registry := registry)).checkerData
      registry_premiseTable :=
  ⟨registry_facts.kuLogged, rfl, by decide +kernel⟩

/-- **The entries of the model's raw source table that are in the scope**: all 6. -/
abbrev scopeTable : List (SourceEntry protocolSig) :=
  registry_sourceTable.filter (·.scopeB registry.theory)

example : registry.theory.scopeCarrierB = false ∧ registry_sourceTable.length = 6 ∧
    scopeTable.length = 6 ∧ registry_premiseTable.length = 9 := by
  decide +kernel

/-- The data `certify` proves `types` with: the built-in criteria's data, with the raw table's
entries in the scope and the table of premise goals (`builtinData`). -/
abbrev D := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  registryDeductionFresh scopeTable registry_premiseTable

/-- The model's evidence is the checks' own record. -/
theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

/-- Each entry of the table in the scope is one of the raw table's, which `source_table`
certified. -/
theorem scopeTable_checked :
    ∀ e ∈ scopeTable, e.CheckedOn registry
      (HasRedundancyCriteria.criteria (registry := registry)).checkerData
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun e he => registry_sourceTable.checked e (List.mem_filter.mp he).1

/-- **The table of the entries in the scope is a table of the scope.** -/
theorem tableScope : TableScope registry (D.withGraphSources []) scopeTable :=
  TableScope.of_scopeB evidence_eq rfl (fun e he => (scopeTable_checked e he).checks)
    registry_facts.kuLogged (List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2)
    (List.all_eq_true.mpr fun e he => List.all_eq_true.mp
      (show registry_sourceTable.all (·.closed.isEmpty) = true by decide +kernel) e
      (List.mem_filter.mp he).1)

/-- The model's rules pass the shape tests of the scope. -/
theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals are certified as premise sources over the traces
the criteria keep. -/
theorem premiseSources :
    ∀ g ∈ SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  evidence_eq ▸
    SourceEntry.graphSourcesWithPremisesExtendOn registry _ registry_premiseTable.checked

/-- **The model is in the model's part of the scope**, modulo the carrier's gaps. -/
theorem modelScope (gaps : CarrierGaps registry) : ModelScope registry D :=
  { registry_facts with
    graphSources := ⟨scopeTable, tableScope, .ofTables rfl premiseTableScope
      (carrierCertificate gaps).invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **Over the model's data a residual case of a normal-form condition is one eager substitution
leaves** (`ReducibleResidual.substituted_of_tables`). -/
theorem reducibleResidual_substituted {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry D.graphSources ctx) : SubstitutedResidual registry ctx :=
  ReducibleResidual.substituted_of_tables (D := D) registry_tableLaws tableScope
    premiseTableScope rfl h

/-- The argument patterns of the cases of the model's tables, `exp`'s and `verify`'s, apply
neither `mult` nor `inv`: the residual case `SubstitutedResidual.unnormal` asks for a case whose
argument pattern reads the order of a product's factors. -/
example : (registry.theory.variants.flatMap fun V => V.cases.flatMap (·.args)).eraseDups =
    [.metaVar ⟨0⟩, .func .one [], .func .DH_neutral [], .metaVar ⟨1⟩,
      .func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩,
      .func .sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .func .pk [.metaVar ⟨1⟩]] := by
  decide +kernel

/-- **On the model's data a residual case of a normal-form condition is one of the sort
conditions**: eager substitution leaves only a sorted metavariable defined by an application
(`SubstitutedResidual.sorted`), since the residual case `unnormal` asks for an argument pattern of
a table that is not at heads that renaming keeps, and the model's tables have none
(`tablesHeadsKept`, `SubstitutedResidual.sortResidual_of_headsKept`). -/
theorem reducibleResidual_sort {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry D.graphSources ctx) :
    ∃ c, Constraint.termCondition c ∈ ctx ∧ SortResidual registry ctx c :=
  (reducibleResidual_substituted h).sortResidual_of_headsKept tablesHeadsKept

/-- **The model's criteria are in the scope.** -/
theorem criteriaScope :
    CriteriaScope registry D [registryPairingHead] registryDeductionOrder registryDeductionFresh :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- **On the model's data, the realization of a solved leaf is no assumption**
(`CriteriaScope.not_realizedResidual`). -/
theorem not_realizedResidual : ¬ RealizedResidual registry D :=
  criteriaScope.not_realizedResidual

/-- **The model's carrier has the construction laws** (`GTheory.ConstructionLaws`), which the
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

/-! ## `types`, by `certify_never_stuck_cases` -/

/-- The data of the step cases: the model's criteria with the entries of its table in the scope
and of its table of premise goals. -/
abbrev Dc := (HasRedundancyCriteria.criteria (registry := registry)).checkerData.withGraphSources
  (SourceEntry.graphSources scopeTable ++
    SourceEntry.graphSourcesWithPremises registry_premiseTable)

/-- **The step cases of a lemma proved by induction are in the scope** (`CasesScope`), modulo the
carrier's gaps. -/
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

/-- The entries of the table in the scope and of the table of premise goals are certified as graph
sources. -/
theorem scopeSources :
    ∀ g ∈ SourceEntry.graphSources scopeTable ++
        SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun g hg => by
    rcases List.mem_append.mp hg with h | h
    · exact evidence_eq ▸ SourceEntry.graphSourcesExtendOn registry _ scopeTable_checked g h
    · exact premiseSources g h

/-- **`certify by_induction` proves `types` over the traces the criteria keep, or each step case
gives a trace that violates it or runs out of fuel**, whatever the heuristic, the fuel and the
induction hypotheses marked, modulo the carrier's gaps (`certify_never_stuck_cases`).  The kernel
decides that its step cases are in the scope.  `types` has `KU` actions, so it is stated over the
model's non-redundant traces (`Types.types`), not against the full attacker. -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig)
    (H : Ctx protocolSig → List (NNFFormula protocolSig)) (fuel : Nat) :=
  certify_never_stuck_cases
    (casesScope gaps Types.typesFormula (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
    (by simp) HasRedundancyCriteria.criteria (hR := prefixClosed) scopeSources rfl heuristic H
    fuel "" true "attack" []

/-! ## The other six lemmas, with the table refined by `types` -/

/-- **The entries of the refined table that are in the scope**: all 6, each seeded with
`types`. -/
abbrev refinedScopeTable : List (SourceEntry protocolSig) :=
  registry_refinedTable.filter (·.scopeB registry.theory)

example : registry_refinedTable.length = 6 ∧ refinedScopeTable.length = 6 := by
  decide +kernel

/-- The data `certify` proves the six lemmas with (`builtinData`). -/
abbrev Dr := builtinData registry [registryPairingHead] registry_mergeFacts registryDeductionOrder
  registryDeductionFresh refinedScopeTable registry_premiseTable

/-- Each entry of the refined table in the scope is one of the refined table's, which
`source_table with [types]` certified, citing `types`. -/
theorem refinedScopeTable_checked :
    ∀ e ∈ refinedScopeTable, e.CheckedOn registry
      (HasRedundancyCriteria.criteria (registry := registry)).checkerData
      (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant :=
  fun e he => registry_refinedTable.checked e (List.mem_filter.mp he).1

/-- **The entries of the refined table in the scope are a table of the scope.** -/
theorem refinedTableScope : TableScope registry (Dr.withGraphSources []) refinedScopeTable :=
  TableScope.of_scopeB evidence_eq rfl (fun e he => (refinedScopeTable_checked e he).checks)
    registry_facts.kuLogged (List.all_eq_true.mpr fun _ he => (List.mem_filter.mp he).2)
    (List.all_eq_true.mpr fun e he => List.all_eq_true.mp
      (show registry_refinedTable.all (·.closed.isEmpty) = true by decide +kernel) e
      (List.mem_filter.mp he).1)

/-- **The model, with the refined table, is in the model's part of the scope**, modulo the
carrier's gaps. -/
theorem refinedModelScope (gaps : CarrierGaps registry) : ModelScope registry Dr :=
  { registry_facts with
    graphSources := ⟨refinedScopeTable, refinedTableScope, .ofTables rfl premiseTableScope
      (carrierCertificate gaps).invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- **With the refined table too, a residual case of a normal-form condition is one eager
substitution leaves.** -/
theorem refinedReducibleResidual_substituted {ctx : Ctx protocolSig}
    (h : ReducibleResidual registry Dr.graphSources ctx) : SubstitutedResidual registry ctx :=
  ReducibleResidual.substituted_of_tables (D := Dr) registry_tableLaws refinedTableScope
    premiseTableScope rfl h

/-- The model's criteria, with the refined table, are in the scope. -/
theorem refinedCriteriaScope :
    CriteriaScope registry Dr [registryPairingHead] registryDeductionOrder registryDeductionFresh :=
  (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _

/-- With the refined table too, the realization of a solved leaf is no assumption. -/
theorem refined_not_realizedResidual : ¬ RealizedResidual registry Dr :=
  refinedCriteriaScope.not_realizedResidual

/-- The entries of the refined table in the scope, with their seeds, and the entries of the table
of premise goals are certified over the traces the criteria keep: by their plan checks, and
`types` by the table's certificate. -/
theorem refinedSourcesCertified :
    ∃ T, TableScope registry (Dr.withGraphSources []) T ∧
      SourcesCertified registry Dr T (Builtin.criteria registry [registryPairingHead]
        registryDeductionOrder registryDeductionFresh).NonRedundant :=
  ⟨refinedScopeTable, refinedTableScope,
    .ofTables rfl (.ofChecked refinedScopeTable_checked) premiseSources⟩

/-- **A lemma whose formula passes the kernel's four checks is a lemma of the scope with the
refined table** (`LemmaScope`), with no reused lemma, modulo the carrier's gaps. -/
theorem refinedLemmaScope (gaps : CarrierGaps registry) (φ : TraceFormula protocolSig)
    (hclosed : (φ.toNNF true).closed = true)
    (hseed : ((Seed.certifySeed φ ([] : List (ReusableLemma registry))).toNormal
      registry.theory).seedScopeB registry.theory = true)
    (hneg : TraceEval.decidesB registry.theory (φ.toNNF false) = true)
    (hguarded : φ.guardedB = true) :
    LemmaScope registry Dr φ [] [registryPairingHead] registryDeductionOrder
      registryDeductionFresh where
  model := refinedModelScope gaps
  carrier := carrierCertificate gaps
  criteria := refinedCriteriaScope
  closed := hclosed
  seed := hseed
  negationDecided := hneg
  guarded := hguarded
  sourcesCertified := refinedSourcesCertified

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

/-- **`certify` proves the negation of `exec` against the full attacker, reports a trace that
violates it, or runs out of fuel**, whatever the heuristic and the fuel, modulo the carrier's gaps
(`certify_proves_lemma`): `exec` is exists-trace, which `certify` proves by such a trace. -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (satFormula _ (P := Lemmas.exec) rfl).neg (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

/-- **`certify` proves `ni_agreement_init` against the full attacker, reports a trace that violates
it, or runs out of fuel**, whatever the heuristic and the fuel, modulo the carrier's gaps. -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (holdsFormula _ (P := Lemmas.ni_agreement_init) rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

/-- **The same for `i_agreement_init`**, an injective agreement. -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (holdsFormula _ (P := Lemmas.i_agreement_init) rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

/-- **The same for `ni_agreement_resp`.** -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (holdsFormula _ (P := Lemmas.ni_agreement_resp) rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

/-- **The same for `i_agreement_resp`.** -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (holdsFormula _ (P := Lemmas.i_agreement_resp) rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

/-- **The same for `forward_secrecy`.** -/
example (gaps : CarrierGaps registry) (heuristic : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts
    (refinedLemmaScope gaps (holdsFormula _ (P := Lemmas.forward_secrecy) rfl)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by simp) (heuristic := heuristic) fuel "" true "attack" []

end Tamalean.Examples.DH.Completeness
