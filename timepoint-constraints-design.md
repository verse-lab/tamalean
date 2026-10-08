# Design: timepoint constraints (omega-centric)

Status: **complete for the refutation-plan prover** (2026-08-06).  Increments
1–4 were implemented on the certificate path (strict chase-rooted exposure,
`checkGoal_sound` threading, DSL + tactic, demo `running_implies_fresh_before`);
that path has since been deleted, and their lemmas and demo with it (decision 1).
Increment 5 (trichotomy + antecedent edges → joint conjunction) is **retracted**:
the sibling mechanism it was meant to enable is unsound regardless of ordering
(`j < i` does not give `j < tp` for the consumption point `tp`).

Status, 2026-10-07: the principle below, "the constraint store is the hypothesis
context, the solver is `omega`", is implemented for every leaf that is a Lean
goal.  `grind_leaf`, `check`, `check_open` and `check_open_partial`
(`Tamalean/Engine/Tactics/LeafAutomation.lean`) state a leaf's constraints as
hypotheses (`Leaf.ctxRealized_elim`): its time points are `Nat`s, an ordering is
`<`, an equation `=`, a negated one `¬ … = …`, an adjacency (no step strictly
between two slots) the arithmetic `b ≤ a + 1`, and a time-guarded universal a
`∀ k : Nat`.  Then `omega` runs, and `grind` after it.  On a prototype that made
every leaf of every plan `certify` finds a Lean goal (578 leaves), all 22 leaves
that the five closers on time points close first (`timeGuardClash` 18,
`orderClash` 3, `cyclicOrder` 1; `slotEqClash` and `adjacentClash` none) closed
so: `omega` the orderings and the cycle, `grind` the time-guarded universals,
with no lemma beyond the adjacency's arithmetic.  `certify` now closes the
leaves of its plans so too, wherever its search hints a leaf to Lean's context,
which it does for every leaf a closer on time points closes (`LIMITATIONS.md`
§4.1); so do `certify_all_traces`, the tactics that take a plan by hand, and the
step tactics.  Those closers stay as the search's judgement that a leaf is
closed only: the kernel no longer evaluates them, and their soundness proofs are
gone, except that of `before`, which the instantiation of a universal reads.

Two decisions supersede the remaining roadmap:

1. **The refutation-plan path is the sole prover.**
   `tamarin_check` and its certificate machinery (CheckerTactic.lean,
   Consequent.lean, CertCheckSound.lean) were frozen as legacy and have since
   been deleted; the plan search (`certify`) took over their role.
2. **Ordering is surfaced leaf-first on the plan path** (branch
   design3-hybrid-leaves): the `producer` reduction emits
   `Constraint.ltIdx p slot` (the previously discarded `p < i` from
   `Sources.producer`), and refined AND-OR source cases emit the same edges via
   the bounded contract `ReachableFactBefore` (`FactSourceCase.materializeFrom`
   interleaves `ltIdx ⟨nextSlot⟩ querySlot`).  No new closers and, at the time,
   no ordering vocabulary in the checker: the edges realize as `Nat` hypotheses at
   the hybrid (`check_open`) leaves and `omega`/`grind` close them — exactly the
   "constraint store = hypothesis context, solver = omega" principle below
   (since 2026-10-07 without `simp`, see the status above).
   Demos: `commit_implies_running_before`, `running_before_commit`,
   `commit_implies_fresh_before`, and the headline
   `noninjective_agreement_A_ordered`
   (`Commit@i ⟹ (∃j. Running@j ∧ j < i) ∨ escape`), axiom-clean. Since the
   checker orders slots itself (below), `certify` proves all four
   (`Tamalean/Test/Tactics/InteractiveRefutation.lean`,
   `Tamalean/Examples/Minimal/CertifiedProofs.lean`); a leaf that only `omega`
   closes, a disjunction of orderings its plan does not split, is in
   `Tamalean/Test/Checker/CheckVsCheckOpen.lean`.
   `certify` has no Lean leaves, so it later needed some ordering inside the
   checker after all: `before` (`TimeGuard.lean`) chains the context's `#a < #b`
   and `#a = #b` atoms, and the closer `timeGuardClash` uses it to refute a
   time-guarded universal such as `forward_secrecy`'s
   `∀ #j. ¬Corrupt(B)@#j ∨ ¬(#j < #i)` against a `Corrupt` observation ordered
   before `#i`. `before` also reads `Constraint.adjacent` (no step strictly
   between two slots), which `kuFact` records. The closer `orderClash` uses
   `before` too, to refute `¬(#a < #b)` when the context orders `#a` before
   `#b`. The closer `cyclicOrder` (`SlotClasses.lean`) finds a cycle among the
   `#a < #b` atoms, taken between the classes of the slots the `#a = #b` atoms
   identify, and `slotEqClash` a negated `#a = #b` inside one class.
   `adjacentClash` closes a branch that orders a slot strictly between two
   slots of a `Constraint.adjacent`.

## Guiding decision: use Lean, don't build a solver

Timepoints in the shallow embedding *are* `Nat` (trace positions), and a
timepoint constraint *is* an ordinary `Nat` proposition (`i < j`, `i = j`,
`i ≤ j`). Therefore:

* **The constraint store is the local hypothesis context.** Antecedent ordering
  constraints are introduced as plain `Nat` hypotheses; nothing custom.
* **The solver is `omega`.** It is complete and kernel-checked for linear order
  over `Nat`/`Int` — exactly the timepoint fragment Tamarin's constraint store
  handles for time. Transitivity, equality, combination of several constraints:
  all `omega`.
* **The proof-level case split is `Nat.lt_trichotomy` + `omega`.** Used only when
  the *proof* must branch; not a bespoke search.

We therefore **do not** introduce a `TimeConstraint` datatype, a constraint
store, or a closure procedure — that would reinvent `omega`.  (`certify`, which
has no Lean leaves, later needed a small closure inside the checker, `before` in
`TimeGuard.lean`, over `<`, `=` and adjacency atoms; see decision 2.)

## The one irreducible piece: surface what the search proves

*(This section and **Increments** describe the certificate path. Its lemmas —
`checkFactCert_sound`, `checkActionCert_sound`, `checkGoal_sound`, `TimeBound`
— were deleted with it. On the plan path the `producer` reduction surfaces the
same ordering as `ltIdx` edges; see decision 2.)*

`omega` can only combine ordering facts it is *given*. The single thing Lean
cannot synthesize is the ordering the backward search establishes about the
consequent witness. So the verified soundness lemmas must surface it as `Nat`
hypotheses. Two facts, both now provable from the certificate structure:

* `checkFactCert_sound` ⟹ witness `k < i` (a fact always has a producer strictly
  before the prefix end). **Done** — conclusion is `∃ k, k < i ∧ …`.
* `checkActionCert_sound` ⟹ witness `k ≤ i` (**done**), and `k < i` when the
  certificate is *chase-rooted* (every source is a `chase`, so the consequent
  cannot be emitted at the antecedent step `i`). This strict case is **step 1**.

Everything downstream — discharging a consequent `#k < #i`, combining it with an
antecedent `#j < #i`, trichotomy — is `omega` over those hypotheses plus the
context. No custom code.

### Boundary

`omega` covers linear arithmetic over `Nat`/`Int`, i.e. the whole
timepoint-ordering fragment — complete, no solver of our own. It does *not* cover
non-arithmetic constraints (term `=E`, subterm); those are a different mechanism
(`decide` / the term machinery), not this path. The deep `TraceFormula.tLt`/`tEq`
constructors are unchanged — metatheory data that already evaluates to
omega-friendly `Nat` props.

## Increments

1. **(this step) Strict exposure.** Add `ActionSource.isChase` and strengthen
   `checkActionCert_sound`'s conclusion to
   `∃ k, k ≤ i ∧ dt.actionAtIdx (C.eval qv) k ∧ (cert.all ActionSource.isChase = true → k < i)`.
   The `emit` branch discharges the implication vacuously (an `emit` source
   contradicts `allChase`); the `chase` branch already has `k < i`. No proof
   duplication, two call sites gain a trailing `_`. Re-run the axiom check.
2. **Thread `i` into `checkGoal_sound`** and have the `reach` leaf hand back the
   witness together with its `Nat` ordering hypotheses (`k ≤ i`, and `k < i`
   under `allChase`). `Goal.eval` of a constrained leaf becomes
   `∃ k, C@k ∧ <Nat ordering prop>`.
3. **DSL + tactic. (done)** Consequent `Ex #k. C@k & #k < #i` / `<=`. The
   `tamConseq` grammar made `Ex` a rightward-scoping binder with `A@#k` and
   `#k < #i` / `#k <= #i` as atoms (parenthesise to bound a quantifier). The
   tactic detects the `∧`-constraint in the `Ex` body and reflects it to the
   `reach` leaf's `TimeBound`. *Note:* for a consequent ordering relative to the
   antecedent root, no `omega` is needed — `checkGoal_sound` discharges the
   bounded leaf directly from the certificate's exposed `k < i`. `omega` was
   reserved for step 5 (retracted), where antecedent constraints and trichotomy
   were to be *combined*.
4. **Demo. (done; deleted with the certificate path)**
   `running_implies_fresh_before` : `Running@i ⟹ Ex #j. Fresh(n)@j & #j < #i`
   (the `Fresh` leaf is chase-rooted ⟹ strict). Verified, axiom-clean. On the
   plan path, `commit_implies_fresh_before` (`Tamalean/Test/Tactics/InteractiveRefutation.lean`)
   proves an ordered `Fresh` witness.
5. **(later) Trichotomy + antecedent edges → joint conjunction.** `rcases
   Nat.lt_trichotomy` in the tactic; the `j < i` branch was to make the
   joint-conjunction sibling mechanism temporally sound (retracted, see the
   status above).
