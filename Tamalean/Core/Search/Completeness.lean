import Tamalean.Core.Search.SolvedFormSound
import Tamalean.Core.Search.RealizationSound
import Tamalean.Core.Search.EagerMoves
import Tamalean.Core.Search.OrderMoves
import Tamalean.Core.Search.LayoutSound
import Tamalean.Core.Search.EquationMoves
import Tamalean.Core.Search.LooseSteps
import Tamalean.Core.Search.DestructorFreeLeaves

/-!
# Where the search ends: two statements, with their gaps as hypotheses

The aim is a `certify` that, on every model of the class it supports, ends in a proof the kernel
checks, an attack the kernel checks, or out of fuel: never at a leaf it has no move for, nor at a
solved leaf that gives no attack.  Two statements say so, over the leaves the search reaches
(`SearchReachable`) and leaves open (`OpenReachable`: it does not close them at once):

* **A solved leaf yields an attack** (`SearchReachable.attack_of_solved`).  At an open leaf that
  passes the solved check (`SolvedForm.leafFailure` is `none`), the construction builds a trace,
  the trace passes the witness check against the lemma's negation and the built-in criteria
  (`Witness.check`, `Witness.nonRedundantB`), the conjunction the kernel evaluates before
  `certify` reports an attack, and it is a valid trace the criteria keep that realizes the leaf
  (`Builtin.realized_of_realizesB`).  So the lemma is false over those traces
  (`SearchReachable.not_holds_of_solved`).
* **Progress** (`SearchReachable.move_of_unsolved`).  At an open leaf that fails the solved
  check, `acceptedMoves` offers a move, which the search takes (`HasMove`).

Both are stated over total functions only: the search's steps (`acceptedMoves`, `Memo.update`,
the closing tests), the solved check (`SolvedForm.leafFailure`, `firstFailure`), the
construction (`SolvedForm.build`, `buildRealized`) and the checks on a witness.  The driver,
`goGreedyMin`, is a `partial def` that a proof cannot unfold.

**The gaps.**  Neither statement is proved outright.  Each is proved from hypotheses, one for
each gap between what the code does and what the statement needs, collected in a structure
(`SolvedGaps`, `ProgressGaps`).  Each field's docstring starts with `TODO (completeness gap):`
and says what the gap is, the smallest model where it fails today, if one is known, and what
would discharge it.  A field is about one thing: one check of the trace built from a solved
leaf, or one way an open leaf fails the solved check (`SolvedForm.Failure`), and then that a
move answers it, that a closer of the search closes it (so that the leaf is not open), or that no
open leaf fails so.  A gap is closed by proving its field and removing it, which shows in the
statement.  The test `Tamalean/Test/Search/Completeness.lean` pins the number of fields and that
each is marked, and `LIMITATIONS.md` lists them.

**What is proved here.**  That the construction runs on a solved leaf
(`SolvedForm.built_of_leafFailure`): the last condition of the check runs it on the leaf's
expansion, which is the construction on the leaf.  That the trace it builds, from any leaf,
replays, generates each fresh name once and meets the built-in criteria
(`SolvedForm.sound_of_buildRealized`): the construction keeps them by design, an invariant its
state carries with its proof (`SolvedForm.Built.Sound`).  That where every slot of a solved leaf
has a time point, the trace realizes the leaf's rules, nodes, premises, conclusions, observed
actions, sort conditions, and facts in the state at a class with a step (`BuiltFromSolved.holdsB`, from
`RealizationSound.lean`): the construction records a time point only where it places the slot's
class, at the class's own step or, without one, at a step that logs the class's actions and
concludes what it records (`SolvedForm.Group.placedB`, carried by its state), and the solved
check's conditions on equations and sorts, classes and instances, the steps' instances and
observed actions relate the leaf's patterns to that step's values; and a solved leaf has no chain
between two terms.
That the path of every leaf the search
reaches replays into its certificate (`SearchReachable.certificate`), and that every explanation
of a certificate records a derivation where the model's sources are exact
(`SolvedForm.certificateOf_derivation`), both in `ReachableSound.lean`, from the fact that every
move the search takes is checked, with its pruned cases (`mem_acceptedMoves_pruned`).  Which
condition a failure of the check is of (`SolvedForm.firstFailure_condition`), so that no
condition fails for the lack of a certificate.
And three ways a leaf fails the check that a closer of the search answers, because the two read
the same constraints and the equations the check adds between the instances of one step are
term equations, which neither reads: a negated equality of two slots of one class
(`slotEqClash_of_sameSlot`), a slot between two that no step lies between
(`adjacentClash_of_between`), a negated ordering the context refutes
(`orderClash_of_notBefore`).  And a fourth, where the two read the same orderings by two
algorithms: orderings the layout's depth-first order does not follow have a cycle, which
`cyclicOrder` finds (`cyclicOrder_of_cycle`, from `LayoutSound.lean`).  And that no fact is
solved only by a source case without a derivation where every case the certificate records has
one (`SolvedForm.firstFailure_ne_inexact`), so that the gap there is the sources', not the
check's.
And three ways the search answers with a move: two rules at one class of slots, both steps
nodes, which the eager collision tier closes by `nodeEq` (`OpenReachable.move_of_twoRules`); a
negated ordering the leaf leaves undecided, which the completion moves split
(`acceptedMoves_ne_nil_of_notBefore`); and an action at a slot without a step, other than a `KU`
and a `K`, whose origin the chases take where the criteria's data has no source table
(`acceptedMoves_ne_nil_of_actionWithoutStep`), both in `ProgressMoves.lean`.
And that where the search has no move, the check reads the leaf as it is: the equations it adds
between the instances of one step are those `nodeEq` would add, at the rule's parameters, which
the search takes (`instanceEquations_eq_nil`).  So three more ways a leaf fails the check are
closed by what the search reads after the same definitions: a negated equation whose sides they
make one, by `openContra` under the open-comparison gate (`openContra_of_disequation`), and a
`coerce` of a transparent application and a `KD` of a term without a fresh name, by the
forbidden patterns of pairing and of fresh names (`patternCloses_of_coerceOfTransparent`,
`patternCloses_of_kdWithoutFreshName`).  And three ways the search answers with a move on the leaf
as it is: a pending merge, a pending eager split and a pending ordering of deconstruction before
construction, which the check proposes as the search does, and every one of which the search
accepts with progress (`hasMove_of_unmerged`, `hasMove_of_unsplit`, from `EagerMoves.lean`, and
`hasMove_of_unordered`, from `OrderMoves.lean`; a split under the resolved pattern needs that the
definitions leave it alone, `resolveN_ctxDefs_resolveN`, from `Resolution.lean`; an ordering
proposed under a pattern the checker reads as the move means it).  And two instances of one rule
at one class of slots, both nodes, have a move (`hasMove_of_twoInstances`): where the search has
no move, `nodeEq` has left their parameters equated, and the check compares them as `nodeEq` does,
modulo the theory where the carrier compares open terms (so does the construction, which takes
two steps whose values have one normal form for one step).  And an equation whose sides differ
after the definitions has a move, the decomposition of the smallest one that fails, or a closer
(`hasMove_of_equation`, from `EquationMoves.lean`), unless one of the leaf's is of a shape neither
reads (`EquationUnanswered`).  And an action observed at a step that no instance of its class
logs has a move, its origin, which the search reads as foreign as the check does, modulo the
theory (`hasMove_of_foreignAction`), unless a step of the class is recorded loosely, or the
search withholds the origin (`ForeignUnanswered`).  And a sort condition the leaf records, whose term the definitions make one of another
sort, is closed by `sortConflict` or `sortedClash` (`leafCloses_of_sort`), unless its term has a
head the carrier does not normalize argument-wise, or normalizes to a name of the sort; and a
step that is a node and takes one fresh name at two of its premises by `freshTwiceClash`
(`freshTwiceClash_of_freshTwice`).  And a fresh name that nodes of two classes take has a move,
`freshUnique`, under a structural carrier with the open-comparison gate
(`hasMove_of_freshTwice`): where the search has no move, it has restated every consumption
recorded under a metavariable the definitions rename (`splitEq`), down to the name.
And that the steps a leaf of the search records loosely, without a node, are the constructions
of source cases (`SearchReachable.looseSteps`, from `LooseSteps.lean`): every reduction adds a
step as a node, but a source case's building step, which is `ku_f` where the sources record
their steps, and at which the leaf observes the `KU` it logs.  A construction takes no fresh
name, so no step recorded loosely takes one twice (`not_freshTwice_of_loose`), and the steps that
take a fresh name are nodes (`takesAt_of_freshTwice`).  And two rules at one class of slots, one
of them recorded loosely, have a move where the criteria's data has no source table:
`instanceEq`, or the origin of the step recorded loosely, which puts a node at its slot
(`looseRuleMove?`, `hasMove_of_twoRules_lt`); and so have two instances of a construction at one
class of slots, both recorded loosely, that the check does not find equated: `instanceEq` on the
`KU` they log, unless the two differ only modulo the theory (`hasMove_of_twoLooseInstances`).
And that no leaf of a search from a seed without destructors applies one
(`SearchReachable.noDestructor`, from `DestructorFreeLeaves.lean`), on a model of the fragment
whose sources keep a context without destructors (`DestructorFreeSources`) and whose source
table's leaves apply none (`TableNoDestructor`): every reduction builds its cases from the
context's patterns, the registry's rules and new metavariables.  Over a structural carrier such
patterns are normal forms; the statements below do not read that yet.

**The fragment** (`SolvedCheckFragment`): a model without an equational builtin (its carrier's
constructors are structural, with no table of variants and no group) whose rules apply no
destructor, with the four built-in criteria, pairing, fresh names, the merges,
and deconstruction before construction, which its search runs with, forbidden patterns
included.  Its sources are the derived
default sources, or the raw sources with a source table; the lemma is bridgeable, does not
mention `KU` and applies no destructor.  Those two are not stated in Lean: the seed `ctx₀`, the
context the search starts from, is built by the tactic in `MetaM` (`enterSeed`), and the
statements take it as it is, with the lemmas seeded into it (`lemmas`) and the lemma `φ` whose
negation it is.  The gaps that depend on the sources or on the lemma say so.  That the lemma
applies no destructor is decided on the seed (`Ctx.constructorOnlyB`).  A lemma that does, such
as `All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)`, is outside the
fragment: its leaves keep `fst(⟨?1, ?2⟩)`, a term that is no normal form, which neither the
search nor the check resolves (`LIMITATIONS.md` §6.1, with the way to lift that).

**The sources record their attacker steps** (`StepRecordingSources`): every case of a source
records the steps of the derivation it stands for in the context it adds, the `KD` an
extraction's steps conclude and the rule of a construction, and no building step otherwise
(`FactSourceCase.RecordsSteps`).  `SearchReachable.attack_of_solved` and
`SearchReachable.move_of_unsolved` take it of the model's sources, as a requirement and not as a
gap: it is decided per model, as the sources' certificates are (the frontend registers it for
the derived default sources, `derivedDefaultSourcesStructural_recordsSteps`).  Without it a leaf
that records a derivation as state facts only can hide from the solved check a message the
attacker deconstructs and builds again.  The construction keeps the criteria all the same (it
puts a `coerce` in place of the construction, `SolvedForm.admission`), but its trace then need
not be the leaf's: the gaps on the built trace are claimed only for sources that record their
steps (`BuiltFromSolved`).

**The sources are exact** (`ExactSources`): every case of a refinement of the model's sources
records a derivation.  `SearchReachable.move_of_unsolved` takes it, as a requirement in the same
way: the frontend registers it for the derived default sources
(`derivedDefaultSourcesStructural_exact`), and the raw sources refine nothing.  Without it a fact
solved only by a case without a derivation fails the solved check with no move to answer it.
It takes two facts of the registry's evidence too, which the frontend decides for every model
(`emitRegistryEvidence`): that only `isend` concludes `In` (`inOnlyFromSendB`), without which the
checker does not send a received message whose `KD` a step concludes (`inLog`), which the
ordering needs; and that only `fr` concludes `Fr` (`frFromFreshB`), without which
`freshTwiceClash` does not close a step that takes one fresh name twice.  And two of the seed and
of the source table: that the seed records no step loosely, as a seed the bridge builds, of
observations and formulas, does not, and that the steps the table's leaves record loosely are
constructions (`TableLooseSteps`), which the empty table meets; so the leaves' loose steps are
constructions too.

**Outside the two statements.**  TODO (completeness gap): **the driver follows
`SearchReachable`**.  That `goGreedyMin`, with `acceptedMoves` nonempty at a leaf it does not
close, takes the head move and goes to each of its cases, with the memo and the path recorded as
`SearchReachable` records them, until its fuel or its budget of open leaves ends, is read in the
code and not proved; nor is it proved that the steps that cost no fuel (`Memo.freeStep`) come in
finite runs, so that every path that does not end spends fuel.  Discharged by a total driver,
or an equation lemma for the partial one, and a measure on the free steps.

**Other classes.**  The statements are for the fragment above.  Beyond it, the gaps change:
* *a ground equation* (`signing`, `revealing-signing`): the carrier is not structural, the model
  has no default sources, and its criteria are pairing, the merges and eager splitting only.
  The sort gap fails (a fresh key that the attacker's verification binds to `verify(…)`), the
  equation gap fails at a ground head (`verify(…) = sign(…)`), `protoChaseBound` withholds
  protocol facts, and the conditions on fresh names and on the order are not tested;
* *multiset union*: the criteria add union elements, which `Witness.nonRedundantB` does not
  decide; the exposure sources record no derivation (the `inexact` gap fails), an equation
  between two unions has no move, and `chainDepthBound` counts `d_mun`;
* *xor*: equations and sorts between sums, chains through `d_xor_0`, and the sources a model
  registers;
* *Diffie–Hellman*: equations and sorts over products, chains through `d_exp_0`, and sources
  whose cases record no derivation.  Being worked on separately.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The construction runs on a solved leaf -/

/-- The first of the tests is none when every one is. -/
theorem firstOf_cons_eq_none {α : Type} {t : Unit → Option α} {ts : List (Unit → Option α)} :
    firstOf (t :: ts) = none ↔ t () = none ∧ firstOf ts = none := by
  simp only [firstOf]
  split <;> simp_all

/-- No constraint of an expansion is a node. -/
theorem isNode_of_mem_readCtx {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c.isNode = false := by
  simp only [readCtx, Ctx.expand] at hc
  split at hc
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
    cases d with
    | node s n =>
        simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append,
          List.mem_flatMap, List.mem_map] at hd
        rcases hd with rfl | ⟨F, -, hF⟩ | ⟨F, -, rfl⟩
        · rfl
        · cases F <;> simp only [Node.recordPremise, List.mem_cons, List.not_mem_nil,
            or_false] at hF <;> rcases hF with rfl | rfl <;> rfl
        · rfl
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _ | ruleAt _ _
    | conclusionAt _ _ | kdChain _ _ _ _ | irreducible _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself: it has no node. -/
theorem readCtx_readCtx (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_readCtx hc

/-- An expansion adds no instance to a certificate: it has no node. -/
theorem Certificate.withNodes_readCtx (cert : Certificate Sig) (ctx : Ctx Sig) :
    cert.withNodes (readCtx ctx) = cert := by
  unfold Certificate.withNodes
  rw [List.filterMap_eq_nil_iff.mpr fun c hc => ?_]
  · simp
  · have := isNode_of_mem_readCtx hc
    cases c <;> simp_all [Constraint.isNode]

/-- **The construction on a context's expansion is the construction on the context**, with the
instances its nodes give: it reads the context through its expansion, and its nodes, itself. -/
theorem constructFrom_readCtx (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) (cert : Certificate Sig) :
    constructFrom registry D (readCtx ctx) (cert.withNodes ctx) =
      constructFrom registry D ctx cert := by
  -- the state's proof is about the context it reads, so the two are rewritten together
  have key : ∀ (a c : Ctx Sig) (b d : Certificate Sig), a = c → b = d →
      (constructRead registry D a b).map Subtype.val =
        (constructRead registry D c d).map Subtype.val := by
    rintro a c b d rfl rfl
    rfl
  exact key _ _ _ _ (readCtx_readCtx ctx) (Certificate.withNodes_readCtx _ _)

/-- **The construction runs on a solved leaf**: a leaf that passes the solved check gives a
trace (`build`), and the same trace with its realization (`buildRealized`).  The last condition
of the check is that the construction runs on the leaf's expansion, with the instances its
nodes give, which is the construction on the leaf (`constructFrom_readCtx`). -/
theorem built_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (h : leafFailure registry refs D lemmas l = none) :
    ∃ w rz, build registry refs D l = .ok w ∧
      buildRealized registry refs D l = .ok (w, rz) := by
  unfold leafFailure at h
  split at h
  · cases h
  · rename_i cert hc
    simp only [firstFailure, firstOf_cons_eq_none] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, hb, -⟩ := h
    split at hb
    · rename_i w hw
      simp only [buildFrom, constructFrom_readCtx] at hw
      cases hs : constructFrom registry D l.ctx cert with
      | error e => simp [hs, Except.map] at hw
      | ok s =>
          refine ⟨s.steps.reverse, s.realization registry l.ctx (valuation registry
            (instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) ++
              readCtx l.ctx)), ?_, ?_⟩
          · simp only [build, hc]
            exact (by simp [buildFrom, hs, Except.map] :
              buildFrom registry D l.ctx cert = .ok s.steps.reverse)
          · simp only [buildRealized, hc]
            have : buildRealizedFrom registry D l.ctx cert = .ok (s.steps.reverse,
                s.realization registry l.ctx (valuation registry
                  (instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) ++
                    readCtx l.ctx))) := by
              simp [buildRealizedFrom, hs, Except.map]
            exact this
    · cases hb

/-! ## Which condition a failure is of -/

/-- The first of the tests that fails is one of them. -/
theorem firstOf_eq_some {α : Type} {ts : List (Unit → Option α)} {a : α}
    (h : firstOf ts = some a) : ∃ t ∈ ts, t () = some a := by
  induction ts with
  | nil => cases h
  | cons t ts ih =>
      simp only [firstOf] at h
      split at h
      · rename_i b hb
        cases h
        exact ⟨t, List.mem_cons_self, hb⟩
      · obtain ⟨u, hu, hua⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, hua⟩

/-- The condition on equations and sorts fails with failures of its own. -/
theorem equationFailure_condition {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : equationFailure registry v ctx = some f) :
    f.condition = "equations and sorts" := by
  unfold equationFailure at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hc
  split at hc <;> (try split at hc) <;> cases hc <;> rfl

/-- The condition on classes and instances fails with failures of its own. -/
theorem classFailure_condition {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : classFailure registry v ctx = some f) :
    f.condition = "classes and instances" := by
  unfold classFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (try split at hc) <;> cases hc
    rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (try split at hc) <;> (try split at hc) <;> (try split at hc) <;>
      cases hc <;> rfl

/-- The condition on the layout fails with failures of its own. -/
theorem layoutFailure_condition {v : View Sig} {ctx : Ctx Sig} {f : Failure Sig}
    (h : layoutFailure v ctx = some f) : f.condition = "the layout" := by
  unfold layoutFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩ <;>
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (try split at hc) <;> cases hc
    rfl

/-- The condition on the steps' instances fails with failures of its own, or with a side
condition of a step's instance that is not met, a failure of the condition on sorts. -/
theorem instanceFailure_condition {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {f : Failure Sig} (h : instanceFailure registry v ctx cert = some f) :
    f.condition = "the steps' instances" ∨ f.condition = "equations and sorts" := by
  unfold instanceFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> cases hc
    exact .inl rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc <;> exact .inl rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.or_eq_some_iff] at hc
    rcases hc with hc | ⟨-, hc | ⟨-, hc⟩⟩ <;>
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hc
      (repeat' split at hc) <;> cases hc
      simp [Failure.condition]

/-- The condition on supplies fails with failures of its own. -/
theorem supplyFailure_condition {registry : GRuleRegistry Sig} {v : View Sig} {ctx raw : Ctx Sig}
    {f : Failure Sig} (h : supplyFailure registry v ctx raw = some f) :
    f.condition = "supplies" := by
  unfold supplyFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, rfl⟩ | ⟨-, h⟩
  · rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> cases hc
    rfl

/-- The condition on observed actions fails with failures of its own. -/
theorem actionFailure_condition {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : actionFailure registry v ctx = some f) :
    f.condition = "observed actions" := by
  unfold actionFailure at h
  obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
  split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl

/-- The condition on attacker facts fails with failures of its own. -/
theorem explainedFailure_condition {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {f : Failure Sig}
    (h : explainedFailure registry D v ctx cert = some f) : f.condition = "attacker facts" := by
  unfold explainedFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hc
    split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl

/-- The condition on formulas fails with failures of its own. -/
theorem formulaFailure_condition {registry : GRuleRegistry Sig} {lemmas : List (NNFFormula Sig)}
    {ctx : Ctx Sig} {next : Supply} {f : Failure Sig}
    (h : formulaFailure registry lemmas ctx next = some f) : f.condition = "formulas" := by
  unfold formulaFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, _, -, rfl⟩⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc
    rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl
  · rfl

/-- The condition of pairing fails with failures of its own. -/
theorem pairingFailure_condition {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : pairingFailure registry D v ctx r = some f) : f.condition = "pairing" := by
  unfold pairingFailure at h
  split at h
  · cases h
  · simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with h | ⟨-, _, -, rfl⟩
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
      split at hc <;> (repeat' split at hc) <;> try cases hc
      obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hc
      split at hc <;> cases hc
      rfl
    · rfl

/-- The condition of fresh names fails with failures of its own. -/
theorem freshNamesFailure_condition {D : CriteriaData Sig} {v : View Sig} {ctx : Ctx Sig}
    {f : Failure Sig} (h : freshNamesFailure D v ctx = some f) : f.condition = "fresh names" := by
  unfold freshNamesFailure at h
  split at h
  · cases h
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl

/-- The condition of the merges fails with failures of its own. -/
theorem mergeFailure_condition {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : mergeFailure registry D v ctx r = some f) : f.condition = "merges" := by
  unfold mergeFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, rfl⟩ | ⟨-, h⟩
  · rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> cases hc
    rfl

/-- The condition of deconstruction before construction fails with failures of its own. -/
theorem orderFailure_condition {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {r : Resolved Sig} {f : Failure Sig}
    (h : orderFailure registry D v ctx r = some f) :
    f.condition = "deconstruction before construction" := by
  unfold orderFailure at h
  split at h
  · cases h
  · simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
    rcases h with ⟨_, -, rfl⟩ | ⟨-, h⟩
    · rfl
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
      split at hc <;> (repeat' split at hc) <;> cases hc <;> rfl

/-- **Which condition a failure of the solved check is of**: none is the certificate's, which
only `leafFailure` reports; and a failure of the condition on classes and instances is that
condition's, on the context as the check reads it (its expansion with the equations that make
the instances of one step agree, `instanceEquations`, and the instances its nodes give), and so
is one of the layout, and one of the attacker facts.  Every other condition fails with failures
of its own (`Failure.condition`). -/
theorem firstFailure_condition {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f) :
    f.condition ≠ "the certificate" ∧
    (f.condition = "classes and instances" →
      classFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) = some f) ∧
    (f.condition = "the layout" →
      layoutFailure (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) = some f) ∧
    (f.condition = "attacker facts" →
      explainedFailure registry D (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
        (cert.withNodes ctx) = some f) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := equationFailure_condition htf
    simp [this]
  · have := classFailure_condition htf
    exact ⟨by simp [this], fun _ => htf, fun hc => by simp [this] at hc,
      fun hc => by simp [this] at hc⟩
  · have := layoutFailure_condition htf
    exact ⟨by simp [this], fun hc => by simp [this] at hc, fun _ => htf,
      fun hc => by simp [this] at hc⟩
  · rcases instanceFailure_condition htf with hc | hc <;> simp [hc]
  · have := supplyFailure_condition htf
    simp [this]
  · have := actionFailure_condition htf
    simp [this]
  · have := explainedFailure_condition htf
    exact ⟨by simp [this], fun hc => by simp [this] at hc, fun hc => by simp [this] at hc,
      fun _ => htf⟩
  · have := formulaFailure_condition htf
    simp [this]
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have := pairingFailure_condition huf
      simp [this]
    · have := freshNamesFailure_condition huf
      simp [this]
    · have := mergeFailure_condition huf
      simp [this]
    · have := orderFailure_condition huf
      simp [this]
  · simp only at htf
    split at htf <;> cases htf
    simp [Failure.condition]

/-- A leaf that fails the solved check for a reason other than its path has its certificate. -/
theorem firstFailure_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {f : Failure Sig}
    (h : leafFailure registry refs D lemmas l = some f) (hf : ∀ why, f ≠ .noCertificate why) :
    ∃ cert, firstFailure registry D lemmas l.ctx cert l.next = some f := by
  unfold leafFailure at h
  split at h
  · cases h
    exact absurd rfl (hf _)
  · exact ⟨_, h⟩

/-! ## What the equations between the instances of one step leave alone -/

/-- The equations between the instances of one step are term equations. -/
theorem eq_of_mem_instanceEquations {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : Constraint Sig}
    (hc : c ∈ instanceEquations registry ctx cert) : ∃ p q, c = Constraint.eqTerm p q := by
  unfold instanceEquations at hc
  obtain ⟨⟨n, i⟩, -, hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  split at hc
  · obtain ⟨x, -, hpq⟩ := List.mem_filterMap.mp hc
    split at hpq
    · cases hpq
    · cases hpq
      exact ⟨_, _, rfl⟩
  · cases hc

/-- A slot equality, a negated one, an ordering or a negated one of the context with the
equations between the instances of one step is the context's. -/
theorem mem_of_mem_instanceEquations_append {registry : GRuleRegistry Sig} {ctx rc : Ctx Sig}
    {cert : Certificate Sig} {c : Constraint Sig}
    (hc : c ∈ instanceEquations registry ctx cert ++ rc)
    (hne : ∀ p q, c ≠ Constraint.eqTerm p q) : c ∈ rc := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨p, q, rfl⟩ := eq_of_mem_instanceEquations hc
    exact absurd rfl (hne p q)
  · exact hc

/-- A `filterMap` that sends a term equation to `none` reads nothing of the equations between
the instances of one step. -/
theorem filterMap_instanceEquations_append {β : Type} {registry : GRuleRegistry Sig}
    {ctx rc : Ctx Sig} {cert : Certificate Sig} {g : Constraint Sig → Option β}
    (hg : ∀ p q, g (Constraint.eqTerm p q) = none) :
    (instanceEquations registry ctx cert ++ rc).filterMap g = rc.filterMap g := by
  rw [List.filterMap_append, List.filterMap_eq_nil_iff.mpr, List.nil_append]
  intro c hc
  obtain ⟨p, q, rfl⟩ := eq_of_mem_instanceEquations hc
  exact hg p q

/-- A fold that leaves its state alone at a term equation folds nothing over the equations
between the instances of one step. -/
theorem foldl_instanceEquations {β : Type} {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {g : β → Constraint Sig → β}
    (hg : ∀ b p q, g b (Constraint.eqTerm p q) = b) (b : β) :
    (instanceEquations registry ctx cert).foldl g b = b := by
  have h : ∀ (es : Ctx Sig) b, (∀ e ∈ es, ∃ p q, e = Constraint.eqTerm p q) →
      es.foldl g b = b := by
    intro es
    induction es with
    | nil => intro _ _; rfl
    | cons e es ih =>
        intro b hes
        obtain ⟨p, q, rfl⟩ := hes e List.mem_cons_self
        rw [List.foldl_cons, hg]
        exact ih b fun e he => hes e (List.mem_cons_of_mem _ he)
  exact h _ b fun _ he => eq_of_mem_instanceEquations he

/-- The classes of the slots ignore term equations. -/
theorem slotClasses_instanceEquations_append {registry : GRuleRegistry Sig} {ctx rc : Ctx Sig}
    {cert : Certificate Sig} :
    slotClasses (instanceEquations registry ctx cert ++ rc) = slotClasses rc := by
  unfold slotClasses
  rw [List.foldl_append, foldl_instanceEquations fun _ _ _ => rfl]

/-- The statements that no step lies between two slots ignore term equations. -/
theorem adjEdges_instanceEquations_append {registry : GRuleRegistry Sig} {ctx rc : Ctx Sig}
    {cert : Certificate Sig} :
    adjEdges (instanceEquations registry ctx cert ++ rc) = adjEdges rc :=
  filterMap_instanceEquations_append fun _ _ => rfl

/-- The ordering of the slots ignores term equations. -/
theorem before_instanceEquations_append {registry : GRuleRegistry Sig} {ctx rc : Ctx Sig}
    {cert : Certificate Sig} (a b : TimeMetaId) :
    before (instanceEquations registry ctx cert ++ rc) a b = before rc a b := by
  have hlt : ltEdges (instanceEquations registry ctx cert ++ rc) = ltEdges rc :=
    filterMap_instanceEquations_append fun _ _ => rfl
  have heq : eqEdges (instanceEquations registry ctx cert ++ rc) = eqEdges rc :=
    filterMap_instanceEquations_append fun _ _ => rfl
  simp only [before, hlt, heq, adjEdges_instanceEquations_append]

/-! ## Failures a closer of the search answers -/

/-- **A negated equality of two slots of one class is closed** (`slotEqClash`): the solved
check's condition on classes and the closer read the same negated equality and the same classes;
the equations between the instances of one step are term equations, which neither reads. -/
theorem slotEqClash_of_sameSlot {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : TimeMetaId} (h : firstFailure registry D lemmas ctx cert next = some (.sameSlot a b)) :
    slotEqClash (readCtx ctx) = true := by
  have h := (firstFailure_condition h).2.1 rfl
  unfold classFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf
    · rename_i a' b'
      split at hcf
      · rename_i hrep
        cases hcf
        refine List.any_eq_true.mpr ⟨_, mem_of_mem_instanceEquations_append hc ?_, ?_⟩
        · intro p q hpq
          cases hpq
        · simpa [View.rep, View.of, slotClasses_instanceEquations_append] using hrep
      · cases hcf
    · cases hcf
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> (repeat' split at hcf) <;> cases hcf

/-- **A slot between two slots no step lies between is closed** (`adjacentClash`): the layout's
condition and the closer read the same statements and the same ordering, which the equations
between the instances of one step leave alone. -/
theorem adjacentClash_of_between {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : TimeMetaId} (h : firstFailure registry D lemmas ctx cert next = some (.between a b)) :
    adjacentClash (readCtx ctx) = true := by
  have h := (firstFailure_condition h).2.2.1 rfl
  unfold layoutFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · obtain ⟨e, he, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf
    · rename_i hb
      cases hcf
      rw [adjEdges_instanceEquations_append] at he
      simp only [before_instanceEquations_append] at hb
      exact List.any_eq_true.mpr ⟨e, he, hb⟩
    · cases hcf

/-- **A negated ordering the context refutes is closed** (`orderClash`): the layout's condition
reads it as the closer does, and the equations between the instances of one step add no
negated ordering. -/
theorem orderClash_of_notBefore {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {i j : TimeMetaId} (h : firstFailure registry D lemmas ctx cert next = some (.notBefore i j))
    (hb : before (readCtx ctx) i j = true) : orderClash (readCtx ctx) = true := by
  have h := (firstFailure_condition h).2.2.1 rfl
  unfold layoutFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf
  · obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf
    · split at hcf
      · cases hcf
      · cases hcf
        refine List.any_eq_true.mpr ⟨_, mem_of_mem_instanceEquations_append hc ?_, hb⟩
        intro p q hpq
        cases hpq
    · cases hcf
  · obtain ⟨e, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf

/-- The orderings between the classes of the slots ignore term equations. -/
theorem classOrderings_instanceEquations_append {registry : GRuleRegistry Sig}
    {ctx rc : Ctx Sig} {cert : Certificate Sig} :
    classOrderings (instanceEquations registry ctx cert ++ rc) = classOrderings rc := by
  unfold classOrderings
  rw [slotClasses_instanceEquations_append]
  exact filterMap_instanceEquations_append fun _ _ => rfl

/-- The classes of the two slots of an ordering are among those the layout lays out. -/
theorem mem_classReps_of_classOrderings {ctx : Ctx Sig} {x y : Nat}
    (h : (x, y) ∈ classOrderings ctx) :
    x ∈ classReps ctx (slotClasses ctx) ∧ y ∈ classReps ctx (slotClasses ctx) := by
  unfold classOrderings at h
  obtain ⟨c, hc, hcxy⟩ := List.mem_filterMap.mp h
  split at hcxy
  · rename_i s t
    simp only [Option.some.injEq, Prod.mk.injEq] at hcxy
    obtain ⟨rfl, rfl⟩ := hcxy
    have hs : ∀ u ∈ [s.val, t.val],
        classRep (slotClasses ctx) u ∈ classReps ctx (slotClasses ctx) :=
      fun u hu => List.mem_mergeSort.mpr (List.mem_eraseDups.mpr (List.mem_map.mpr
        ⟨u, List.mem_flatMap.mpr ⟨_, hc, by simpa [constraintSlots] using hu⟩, rfl⟩))
    exact ⟨hs _ (by simp), hs _ (by simp)⟩
  · cases hcxy

/-- **Orderings with a cycle are closed** (`cyclicOrder`): an ordering the layout's depth-first
order does not follow lies on a cycle of the orderings (`reach_of_layoutOrder`), which the closer
finds (`cyclicCore_of_reach`); the equations between the instances of one step add no ordering. -/
theorem cyclicOrder_of_cycle {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : Nat} (h : firstFailure registry D lemmas ctx cert next = some (.cycle a b)) :
    cyclicOrder (readCtx ctx) = true := by
  have h := (firstFailure_condition h).2.2.1 rfl
  unfold layoutFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨⟨a', b'⟩, hab, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf
    · cases hcf
    · rename_i hlt
      have hab' := List.mem_eraseDups.mp hab
      obtain ⟨x, hx⟩ := reach_of_layoutOrder
        (fun x y hxy => mem_classReps_of_classOrderings (List.mem_eraseDups.mp hxy)) hab hlt
      have hx' : Relation.TransGen (Ordered (classOrderings (readCtx ctx))) x x := by
        refine Relation.TransGen.mono (fun u w huw => ?_) x x hx
        have := List.mem_eraseDups.mp huw
        rwa [classOrderings_instanceEquations_append] at this
      have := cyclicCore_of_reach hx'
      exact this
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · obtain ⟨e, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf

/-- **A negated ordering the check finds undecided, as the leaf records it**: the leaf has
`¬(#i < #j)`, keeps the two slots in two classes, and does not order `#j` before `#i`; the
equations between the instances of one step change neither. -/
theorem notBefore_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {i j : TimeMetaId} (h : firstFailure registry D lemmas ctx cert next = some (.notBefore i j)) :
    Constraint.formula (.atom false (.tLt i j)) ∈ ctx ∧
      classRep (slotClasses (readCtx ctx)) i.val ≠ classRep (slotClasses (readCtx ctx)) j.val ∧
      before (readCtx ctx) j i = false := by
  have h := (firstFailure_condition h).2.2.1 rfl
  unfold layoutFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf
  · obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf
    · rename_i i' j'
      split at hcf
      · cases hcf
      · rename_i hund
        simp only [Option.some.injEq, Failure.notBefore.injEq] at hcf
        obtain ⟨rfl, rfl⟩ := hcf
        have hc' := mem_of_mem_instanceEquations_append hc (fun p q hpq => by cases hpq)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hund
        refine ⟨formula_mem_of_mem_readCtx hc' (fun s t h => by cases h), ?_, ?_⟩
        · simpa [View.rep, View.of, slotClasses_instanceEquations_append] using hund.1
        · simpa [before_instanceEquations_append] using hund.2
    · cases hcf
  · obtain ⟨e, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> cases hcf

/-! ## An action observed at a slot without a step -/

/-- **A failure of the condition on observed actions is that condition's, and the leaf passed the
conditions on equations and sorts, on classes and instances, and on the steps' instances before
it.** -/
theorem actionFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "observed actions") :
    equationFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) = none ∧
    classFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) = none ∧
    instanceFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
        (cert.withNodes ctx) = none ∧
      actionFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) =
          some f := by
  have hcons : ∀ {α : Type} (t : Unit → Option α) (ts : List (Unit → Option α)),
      firstOf (t :: ts) = match t () with
        | some a => some a
        | none => firstOf ts := fun _ _ => rfl
  unfold firstFailure at h
  dsimp only at h
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    exact absurd ((equationFailure_condition h₁).symm.trans hc) (by decide)
  rename_i he
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    exact absurd ((classFailure_condition h₁).symm.trans hc) (by decide)
  rename_i hcl
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    exact absurd ((layoutFailure_condition h₁).symm.trans hc) (by decide)
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    rcases instanceFailure_condition h₁ with h' | h' <;>
      exact absurd (h'.symm.trans hc) (by decide)
  rename_i hi
  refine ⟨he, hcl, hi, ?_⟩
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    exact absurd ((supplyFailure_condition h₁).symm.trans hc) (by decide)
  rw [hcons] at h
  split at h
  · rename_i f₁ h₁
    cases h
    exact h₁
  -- a later condition fails with failures of its own
  exfalso
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact absurd ((explainedFailure_condition htf).symm.trans hc) (by decide)
  · exact absurd ((formulaFailure_condition htf).symm.trans hc) (by decide)
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact absurd ((pairingFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((freshNamesFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((mergeFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((orderFailure_condition huf).symm.trans hc) (by decide)
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- Every slot a context records a rule at is a step the check reads, in its slot's class. -/
theorem View.exists_mem_steps {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : Constraint.ruleAt R s ∈ ctx) :
    ∃ n, (classRep (slotClasses ctx) s.val, R, s, n) ∈ (View.of registry ctx cert).steps := by
  have key : ∀ (l : List (GLawfulProtocolRule Sig × TimeMetaId))
      (acc : List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig))),
      ((∀ x ∈ acc, x ∈ l.foldl (fun acc (lr, s) =>
          let k := acc.countP fun (lr', s', _) => s' == s && decide (lr' = lr)
          let recorded := cert.nodes.filter fun n => n.slot == s && decide (n.rule = lr)
          acc ++ [(lr, s, recorded[k]?.orElse fun _ => nodeAt ctx cert lr s)]) acc) ∧
        ∀ a ∈ l, ∃ n, (a.1, a.2, n) ∈ l.foldl (fun acc (lr, s) =>
          let k := acc.countP fun (lr', s', _) => s' == s && decide (lr' = lr)
          let recorded := cert.nodes.filter fun n => n.slot == s && decide (n.rule = lr)
          acc ++ [(lr, s, recorded[k]?.orElse fun _ => nodeAt ctx cert lr s)]) acc) := by
    intro l
    induction l with
    | nil => exact fun acc => ⟨fun _ hx => hx, nofun⟩
    | cons a l ih =>
        intro acc
        rw [List.foldl_cons]
        obtain ⟨h₁, h₂⟩ := ih (acc ++ [_])
        refine ⟨fun x hx => h₁ x (List.mem_append_left _ hx), fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨_, h₁ _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))⟩
        · exact h₂ b hb
  have hr : (R, s) ∈ (ruledSlots ctx).reverse :=
    List.mem_reverse.mpr (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  obtain ⟨n, hn⟩ := (key _ []).2 _ hr
  exact ⟨n, List.mem_map.mpr ⟨(R, s, n), List.mem_reverse.mpr hn, rfl⟩⟩

/-- **An action the check finds at a slot without a step, as the leaf records it**: the leaf
observes it, records no rule at the slot (every step passed the condition on instances, so a
rule there would be the slot's step), and it is neither a `KU` nor a `K`. -/
theorem actionWithoutStep_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {A : GActionPattern Sig} {s : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.actionWithoutStep A s)) :
    Constraint.observed A s ∈ readCtx ctx ∧ (∀ t, A ≠ .KU t) ∧ (∀ t, A ≠ .K t) ∧
      ∀ R, Constraint.ruleAt R s ∉ readCtx ctx := by
  obtain ⟨-, -, hi, ha⟩ := actionFailure_of_firstFailure h rfl
  -- every step has an instance
  unfold instanceFailure at hi
  simp only [Option.orElse] at hi
  split at hi
  · cases hi
  rename_i hnone
  have hinst := List.findSome?_eq_none_iff.mp hnone
  unfold actionFailure at ha
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some ha
  split at hcf
  · rename_i A' s'
    split at hcf
    · split at hcf <;> cases hcf
    · rename_i hstep
      cases A' with
      | KU _ | K _ => (repeat' split at hcf) <;> simp at hcf
      | _ =>
        simp only [Option.some.injEq, Failure.actionWithoutStep.injEq] at hcf
        obtain ⟨rfl, rfl⟩ := hcf
        refine ⟨mem_of_mem_instanceEquations_append hc (fun p q hpq => by cases hpq),
          fun _ => nofun, fun _ => nofun, fun R hR => ?_⟩
        -- a rule at the slot is a step of its class, which has an instance
        have hR' : Constraint.ruleAt R s' ∈
            instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx :=
          List.mem_append_right _ hR
        obtain ⟨n, hn⟩ := View.exists_mem_steps (registry := registry)
          (cert := cert.withNodes ctx) hR'
        unfold View.stepAt at hstep
        cases hf : (View.of registry (instanceEquations registry (readCtx ctx)
            (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).steps.find?
              (fun x => x.1 == View.rep
              (View.of registry (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
                readCtx ctx) (cert.withNodes ctx)) s') with
        | none =>
            have := List.find?_eq_none.mp hf _ hn
            simp [View.rep, View.of] at this
        | some y =>
            rw [hf] at hstep
            have hy := List.mem_of_find?_eq_some hf
            have := hinst y hy
            obtain ⟨r, R', s'', n'⟩ := y
            cases n' with
            | none => simp at this
            | some n' => cases hstep
  · split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · cases hcf

/-! ## A fact solved only by a case without a derivation -/

/-- Where every explanation of the certificate records a derivation, no fact stands solved only
by a case without one. -/
theorem recordedStanding_ne_inexact {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    {F : GFactPattern Sig} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    recordedStanding v ctx cert F ≠ .inexact c := by
  unfold recordedStanding
  split
  · nofun
  · dsimp only
    split
    · nofun
    · rename_i e es hfind hes
      have he : e ∈ cert.explanations.filter
          (fun e => v.resFact e.fact == F && e.recordedIn ctx) := by
        rw [hes]
        exact List.mem_cons_self
      have := List.find?_eq_none.mp hfind e he
      exact absurd (h e (List.mem_filter.mp he).1) this
    · nofun

/-- Where every explanation of the certificate records a derivation, no `KU` stands solved only
by a case without one: `kuStanding` returns what the leaf records, or trivial. -/
theorem kuStanding_ne_inexact {registry : GRuleRegistry Sig} {split : Sig.FunSym → Nat → Bool}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    ∀ fuel r, kuStanding registry split v ctx cert fuel r ≠ .inexact c
  | 0, _ => nofun
  | fuel + 1, r => by
      have hr := recordedStanding_ne_inexact (v := v) (ctx := ctx) (F := .KU r) (c := c) h
      unfold kuStanding
      split
      · nofun
      · split <;> (repeat' split) <;> first | exact hr | (intro he; cases he)

/-- **No attacker fact is solved only by a case without a derivation** where every explanation
of the certificate records one: the condition on attacker facts reads how each fact stands
(`recordedStanding`, `kuStanding`), and neither is then `inexact`. -/
theorem explainedFailure_ne_inexact {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig} {F : GFactPattern Sig}
    {s : TimeMetaId} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    explainedFailure registry D v ctx cert ≠ some (.inexact F s c) := by
  intro hf
  unfold explainedFailure at hf
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at hf
  rcases hf with hf | ⟨-, hf⟩
  · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hf
    split at hx <;> (repeat' split at hx) <;> (try cases hx) <;>
      first
      | exact absurd ‹kuStanding _ _ _ _ _ _ _ = _› (kuStanding_ne_inexact h _ _)
      | exact absurd ‹recordedStanding _ _ _ _ = _› (recordedStanding_ne_inexact h)
  · obtain ⟨x, -, hx⟩ := List.exists_of_findSome?_eq_some hf
    obtain ⟨y, -, hy⟩ := List.exists_of_findSome?_eq_some hx
    split at hy <;> (repeat' split at hy) <;> (try cases hy) <;>
      first
      | exact absurd ‹kuStanding _ _ _ _ _ _ _ = _› (kuStanding_ne_inexact h _ _)
      | exact absurd ‹recordedStanding _ _ _ _ = _› (recordedStanding_ne_inexact h)

/-- **No leaf fails the solved check for a fact solved only by a case without a derivation**
where every explanation of its certificate records one. -/
theorem firstFailure_ne_inexact {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {F : GFactPattern Sig} {s : TimeMetaId} {c : String}
    (h : ∀ e ∈ cert.explanations, e.case.derivation.isSome = true) :
    firstFailure registry D lemmas ctx cert next ≠ some (.inexact F s c) := fun hf =>
  explainedFailure_ne_inexact (cert := cert.withNodes ctx) h ((firstFailure_condition hf).2.2.2 rfl)

/-! ## Two rules at one class of slots, as the check reads them -/

/-- A fold that appends, at each element of `l`, what was in its state or what `P` holds of,
gives what was in its first state or what `P` holds of. -/
theorem mem_foldl_append {α β : Type} {P : β → Prop} {f : List β → α → List β} {l : List α}
    (hf : ∀ acc, ∀ a ∈ l, ∀ y ∈ f acc a, y ∈ acc ∨ P y) {acc : List β} {y : β}
    (hy : y ∈ l.foldl f acc) : y ∈ acc ∨ P y := by
  induction l generalizing acc with
  | nil => exact .inl hy
  | cons a l ih =>
      rcases ih (fun acc' a' ha' => hf acc' a' (List.mem_cons_of_mem _ ha')) hy with h | h
      · exact hf acc a List.mem_cons_self y h
      · exact .inr h

/-- **A step the check reads is a `ruleAt` of the context it reads**, with its slot's class. -/
theorem View.mem_steps {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    {r : Nat} {R : GLawfulProtocolRule Sig} {s : TimeMetaId} {n : Option (Node Sig)}
    (hx : (r, R, s, n) ∈ (View.of registry ctx cert).steps) :
    r = classRep (slotClasses ctx) s.val ∧ Constraint.ruleAt R s ∈ ctx := by
  simp only [View.of, List.mem_map] at hx
  obtain ⟨⟨lr, s', n'⟩, hy, hrs⟩ := hx
  simp only [Prod.mk.injEq] at hrs
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hrs
  refine ⟨rfl, ?_⟩
  unfold View.instances at hy
  rw [List.mem_reverse] at hy
  refine (mem_foldl_append
      (P := fun y : GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig) =>
        Constraint.ruleAt y.1 y.2.1 ∈ ctx) ?_ hy).elim (fun h => by cases h) id
  intro acc ⟨lr, u⟩ ha y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact .inl hy
  · right
    simp only [List.mem_reverse, ruledSlots, List.mem_filterMap] at ha
    obtain ⟨c, hc, hcs⟩ := ha
    split at hcs
    · simp only [Option.some.injEq, Prod.mk.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact hc
    · cases hcs

/-- **Two rules at one class, as the check reads them**: a leaf that fails the solved check with
two rules `R ≠ R'` at `#s` and `#t` records them there, in its expansion, and its slot equalities
make the two slots one class.  The equations between the instances of one step are term
equations, which neither reads. -/
theorem twoRules_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.twoRules R R' s t)) :
    R ≠ R' ∧ Constraint.ruleAt R s ∈ readCtx ctx ∧ Constraint.ruleAt R' t ∈ readCtx ctx ∧
      classRep (slotClasses (readCtx ctx)) s.val = classRep (slotClasses (readCtx ctx)) t.val := by
  have h := (firstFailure_condition h).2.1 rfl
  unfold classFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · obtain ⟨⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hcf
    split at hcf
    · cases hcf
    · rename_i hr
      split at hcf
      · rename_i hR
        simp only [Option.some.injEq, Failure.twoRules.injEq] at hcf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hcf
        obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
        obtain ⟨hr₁, hm₁⟩ := View.mem_steps h₁
        obtain ⟨hr₂, hm₂⟩ := View.mem_steps h₂
        have hne : ∀ (R : GLawfulProtocolRule Sig) u p q,
            Constraint.ruleAt R u ≠ Constraint.eqTerm p q := fun _ _ _ _ h => by cases h
        refine ⟨hR, mem_of_mem_instanceEquations_append hm₁ (hne _ _),
          mem_of_mem_instanceEquations_append hm₂ (hne _ _), ?_⟩
        rw [slotClasses_instanceEquations_append] at hr₁ hr₂
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
        rw [← hr₁, ← hr₂, hr]
      · split at hcf <;> (repeat' split at hcf) <;> cases hcf

/-! ## Failures a forbidden pattern or `openContra` answers, the leaf read as it is

Where the check reads the leaf as it is, without equations between the instances of one step
(`instanceEquations`, which add none where the search has no move:
`Search.instanceEquations_eq_nil`), it reads the definitions the search's closers read.  Then a
negated equation whose sides it reads as one is closed by `openContra`, and a `coerce` of a
transparent application, and a `KD` of a term without a fresh name, by the forbidden patterns of
pairing and of fresh names, which read the same facts after the same definitions. -/

/-- The certificate a path gives has no instance of its own: the instances are the leaf's
nodes' (`Certificate.withNodes`). -/
theorem certificateOf_nodes {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {leaf : Ctx Sig} :
    ∀ {path : List (PathStep Sig)} {cert : Certificate Sig},
      certificateOf registry refs leaf path = .ok cert → cert.nodes = []
  | [], cert, h => by
      simp only [certificateOf, Except.ok.injEq] at h
      subst h
      rfl
  | st :: rest, cert, h => by
      rw [certificateOf_cons] at h
      split at h
      · rename_i hc _
        cases h
        have := certificateOf_nodes hc
        exact this
      · rename_i hc _
        cases h
        have := certificateOf_nodes hc
        exact this
      · cases h
      · cases h

/-- The condition on the steps' instances fails with failures of its own, or with a side
condition of a step's instance that is not met. -/
theorem instanceFailure_cases {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {f : Failure Sig} (h : instanceFailure registry v ctx cert = some f) :
    f.condition = "the steps' instances" ∨ ∃ c, f = .sort c := by
  unfold instanceFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> cases hc
    exact .inl rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc <;> (repeat' split at hc) <;> cases hc <;> exact .inl rfl
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.or_eq_some_iff] at hc
    rcases hc with hc | ⟨-, hc | ⟨-, hc⟩⟩ <;>
    · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some hc
      (repeat' split at hc) <;> cases hc
      first | exact .inr ⟨_, rfl⟩ | exact .inl rfl

/-- **A failure of the condition on equations and sorts, other than a side condition of an
instance, is that condition's on the leaf's expansion**. -/
theorem equationFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "equations and sorts") (hs : ∀ c, f ≠ .sort c) :
    equationFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) = some f := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact htf
  · exact absurd ((classFailure_condition htf).symm.trans hc) (by decide)
  · exact absurd ((layoutFailure_condition htf).symm.trans hc) (by decide)
  · rcases instanceFailure_cases htf with h' | ⟨c, h'⟩
    · exact absurd (h'.symm.trans hc) (by decide)
    · exact absurd h' (hs c)
  · exact absurd ((supplyFailure_condition htf).symm.trans hc) (by decide)
  · exact absurd ((actionFailure_condition htf).symm.trans hc) (by decide)
  · exact absurd ((explainedFailure_condition htf).symm.trans hc) (by decide)
  · exact absurd ((formulaFailure_condition htf).symm.trans hc) (by decide)
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact absurd ((pairingFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((freshNamesFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((mergeFailure_condition huf).symm.trans hc) (by decide)
    · exact absurd ((orderFailure_condition huf).symm.trans hc) (by decide)
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- **A negated equation the check finds equal is the condition on equations'**. -/
theorem equationFailure_of_disequation {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : Sig.GTermPattern}
    (h : firstFailure registry D lemmas ctx cert next = some (.disequation a b)) :
    equationFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some (.disequation a b) :=
  equationFailure_of_firstFailure h rfl nofun

/-- **An equation the check finds unequal is the condition on equations'**. -/
theorem equationFailure_of_equation {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {a b : Sig.GTermPattern}
    (h : firstFailure registry D lemmas ctx cert next = some (.equation a b)) :
    equationFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) =
        some (.equation a b) :=
  equationFailure_of_firstFailure h rfl nofun

/-- **An equation the condition on equations and sorts finds unequal** is one of the context's,
whose sides the view's definitions leave apart, as the search reads them (`equated`). -/
theorem mem_of_equationFailure {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} (h : equationFailure registry v ctx = some (.equation a b)) :
    Constraint.eqTerm a b ∈ ctx ∧ equated registry v.defs (v.defs.length + 1) a b = false := by
  unfold equationFailure at h
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
  split at hcf
  · split at hcf
    · cases hcf
    · rename_i hne
      cases hcf
      exact ⟨hc, by simpa using hne⟩
  · split at hcf <;> cases hcf
  · split at hcf <;> cases hcf
  · dsimp only at hcf
    split at hcf <;> cases hcf
  · cases hcf

/-- `openEq` holds of the sides of an equation `equated` reads as one. -/
theorem openEq_of_equated {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {k : Nat} {a b : Sig.GTermPattern}
    (h : equated registry defs k a b = true) :
    openEq registry.theory (resolveN defs k a) (resolveN defs k b) = true := by
  unfold equated at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨-, h⟩
  · rw [h]
    simp [openEq]
  · exact h

/-- **A negated equation whose sides the check reads as one is closed** by `openContra`, which
reads the same definitions, under the open-comparison gate. -/
theorem openContra_of_disequation {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {a b : Sig.GTermPattern}
    (h : equationFailure registry (View.of registry ctx cert) ctx = some (.disequation a b))
    (ho : registry.theory.openSubst = true) : openContra registry ctx = true := by
  unfold equationFailure at h
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
  split at hcf
  · split at hcf <;> cases hcf
  · rename_i l r
    split at hcf
    · rename_i heq
      cases hcf
      have hneq : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
      unfold openContra
      simp only [openCandidates, ho, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      refine ⟨.inr (List.ne_nil_of_mem hneq), ?_⟩
      unfold openContraWith
      simp only [Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨(a, b), hneq, openEq_of_equated heq⟩
    · cases hcf
  · split at hcf <;> cases hcf
  · dsimp only at hcf
    split at hcf <;> cases hcf
  · cases hcf

/-- **A failure of pairing, or of fresh names, is that condition's**, on the context as the
check reads it. -/
theorem criteriaFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "pairing" ∨ f.condition = "fresh names") :
    (f.condition = "pairing" →
      pairingFailure registry D (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
        (Resolved.of registry (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
          readCtx ctx)) = some f) ∧
    (f.condition = "fresh names" →
      freshNamesFailure D (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
        (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) =
          some f) := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [equationFailure_condition htf] at hc; simp at hc
  · rw [classFailure_condition htf] at hc; simp at hc
  · rw [layoutFailure_condition htf] at hc; simp at hc
  · rcases instanceFailure_condition htf with h' | h' <;> rw [h'] at hc <;> simp at hc
  · rw [supplyFailure_condition htf] at hc; simp at hc
  · rw [actionFailure_condition htf] at hc; simp at hc
  · rw [explainedFailure_condition htf] at hc; simp at hc
  · rw [formulaFailure_condition htf] at hc; simp at hc
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · have := pairingFailure_condition huf
      exact ⟨fun _ => huf, fun h' => absurd (this.symm.trans h') (by decide)⟩
    · have := freshNamesFailure_condition huf
      exact ⟨fun h' => absurd (this.symm.trans h') (by decide), fun _ => huf⟩
    · rw [mergeFailure_condition huf] at hc; simp at hc
    · rw [orderFailure_condition huf] at hc; simp at hc
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- **A failure of the merges is that condition's**, on the context as the check reads it. -/
theorem mergeFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "merges") :
    mergeFailure registry D (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
      (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
      (Resolved.of registry (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
        readCtx ctx)) = some f := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [equationFailure_condition htf] at hc; simp at hc
  · rw [classFailure_condition htf] at hc; simp at hc
  · rw [layoutFailure_condition htf] at hc; simp at hc
  · rcases instanceFailure_condition htf with h' | h' <;> rw [h'] at hc <;> simp at hc
  · rw [supplyFailure_condition htf] at hc; simp at hc
  · rw [actionFailure_condition htf] at hc; simp at hc
  · rw [explainedFailure_condition htf] at hc; simp at hc
  · rw [formulaFailure_condition htf] at hc; simp at hc
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [pairingFailure_condition huf] at hc; simp at hc
    · rw [freshNamesFailure_condition huf] at hc; simp at hc
    · exact huf
    · rw [orderFailure_condition huf] at hc; simp at hc
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- **A failure of deconstruction before construction is that condition's**, on the context as
the check reads it. -/
theorem orderFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "deconstruction before construction") :
    orderFailure registry D (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
      (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
      (Resolved.of registry (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
        readCtx ctx)) = some f := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [equationFailure_condition htf] at hc; simp at hc
  · rw [classFailure_condition htf] at hc; simp at hc
  · rw [layoutFailure_condition htf] at hc; simp at hc
  · rcases instanceFailure_condition htf with h' | h' <;> rw [h'] at hc <;> simp at hc
  · rw [supplyFailure_condition htf] at hc; simp at hc
  · rw [actionFailure_condition htf] at hc; simp at hc
  · rw [explainedFailure_condition htf] at hc; simp at hc
  · rw [formulaFailure_condition htf] at hc; simp at hc
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [pairingFailure_condition huf] at hc; simp at hc
    · rw [freshNamesFailure_condition huf] at hc; simp at hc
    · rw [mergeFailure_condition huf] at hc; simp at hc
    · exact huf
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- **What the check reads as a transparent application, pairing's pattern does too**, where the
criteria's data names the pattern's heads. -/
theorem resolvesTransparent_of_transparentApp {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    {defs : List (TermMetaId × Sig.GTermPattern)} {k : Nat} {p : Sig.GTermPattern}
    (h : transparentApp registry D (resolveN defs k p) = true) :
    resolvesTransparent registry heads (resolveN defs k) p = true := by
  have key : ∀ q : Sig.GTermPattern, transparentApp registry D q = true →
      transparentPattern registry heads q = true := by
    intro q hq
    cases q with
    | func f as =>
        simp only [transparentApp, htr, List.any_map, Bool.and_eq_true] at hq
        simpa [transparentPattern, Function.comp_def] using hq.1
    | _ => simp [transparentApp] at hq
  cases p with
  | metaVar m => exact key _ h
  | concrete t => rw [resolveN_concrete] at h; simp [transparentApp] at h
  | func f as =>
      obtain ⟨bs, hb, hl⟩ := resolveN_func defs f k as
      rw [hb] at h
      have := key _ h
      simpa [resolvesTransparent, transparentPattern, hl] using this

/-- **A `coerce` of a transparent application the check reads is closed** by pairing's forbidden
pattern (`illegalCoerce`), which reads the `coerce` off the same expansion, after the same
definitions, where the criteria's data has the pattern. -/
theorem patternCloses_of_coerceOfTransparent {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {heads : List (TransparentHead registry)}
    (htr : D.transparent = heads.map fun h => (h.f, h.arity))
    (hpat : ForbiddenPattern.resolvedStepCheck registry.theory (illegalCoerceShape registry heads) ∈
      D.patterns)
    {ctx : Ctx Sig} {cert : Certificate Sig} {r : Resolved Sig} {p : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : pairingFailure registry D (View.of registry (readCtx ctx) cert) (readCtx ctx) r =
      some (.coerceOfTransparent p j)) :
    patternCloses D ctx = true := by
  unfold pairingFailure at h
  split at h
  · cases h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with h | ⟨-, _, -, h⟩
  swap
  · cases h
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
  split at hcf
  swap
  · cases hcf
  rename_i R j'
  split at hcf
  · cases hcf
  rename_i hR
  simp only [ne_eq, Decidable.not_not] at hR
  subst hR
  obtain ⟨q, hq, hqf⟩ := List.exists_of_findSome?_eq_some hcf
  split at hqf
  swap
  · cases hqf
  rename_i htq
  refine List.any_eq_true.mpr ⟨_, hpat, ?_⟩
  unfold ForbiddenPattern.resolvedStepCheck
  refine List.any_eq_true.mpr ⟨_, hc, ?_⟩
  have ht := resolvesTransparent_of_transparentApp htr htq
  simp only [illegalCoerceShape, decide_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨F, hF, hFq⟩ := List.mem_filterMap.mp hq
    cases F <;> simp only [reduceCtorEq, Option.some.injEq] at hFq
    subst hFq
    exact .inr ⟨_, hF, ht⟩
  · obtain ⟨F, hF, hFq⟩ := List.mem_filterMap.mp hq
    cases F <;> simp only [reduceCtorEq, Option.some.injEq] at hFq
    subst hFq
    exact .inl ⟨_, hF, ht⟩

/-- **A `KD` of a term without a fresh name the check reads is closed** by the fresh-names
criterion's forbidden pattern (`kdFresh`), which reads the same facts with the same shape test
(`kdFreshShape`), after the same definitions, where the criteria's data has the pattern. -/
theorem patternCloses_of_kdWithoutFreshName {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig}
    (hpat : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns)
    {ctx : Ctx Sig} {cert : Certificate Sig} {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : freshNamesFailure D (View.of registry (readCtx ctx) cert) (readCtx ctx) =
      some (.kdWithoutFreshName t s)) :
    patternCloses D ctx = true := by
  unfold freshNamesFailure at h
  split at h
  · cases h
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some h
  refine List.any_eq_true.mpr ⟨_, hpat, ?_⟩
  unfold ForbiddenPattern.resolvedFactCheck
  refine List.any_eq_true.mpr ⟨_, hc, ?_⟩
  split at hcf
  · split at hcf
    · rename_i hsh
      exact hsh
    · cases hcf
  · split at hcf
    · rename_i hsh
      exact hsh
    · cases hcf
  · cases hcf

end Tamalean.Core.Refutation.SolvedForm

/-! ## The fragment, and the leaves the statements are about -/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-- **The fragment the solved check is designed for**, of a model `registry` whose search runs
with the data `D`: the carrier's constructors are structural (no equational builtin: the free
symbols, pairing, and destructor equations only, such as those of `hashing`,
`symmetric-encryption`, `asymmetric-encryption`, and the model's own), with no table of
variants and no group, no rule of the registry applies a destructor (as rule validity asks of
protocol rules, and the frontend's attacker meets), and the criteria are the
four built-in ones: pairing on the transparent heads `heads`, fresh names (`fresh`), both
merges, and deconstruction before construction (`order`), without union elements and without
normal construction (`Builtin.criteria registry heads fresh order`).  `D` is their data, as
`RedundancyCriteria.checkerData` reads it off them (`SolvedCheckFragment.of_builtin`), with a
source table or not; the fields below are what the statements read of it, and the search does
not substitute definitions as soon as it has them (`CriteriaData.eagerSubstitution`), which only
the equational builtins switch on.  Its forbidden patterns include those of pairing and of fresh
names (`illegalCoerce`, `kdFresh`), with which the search closes a leaf.

The model's sources and the lemma are not stated here.  The sources are the derived default
sources, or the raw sources with a source table in `D`.  The lemma is bridgeable, does not
mention `KU` and applies no destructor, nor do the lemmas seeded with it; its seed, the context
the search starts from, is the tactic's, built in `MetaM` (`enterSeed`), so the statements take
the seed as it is, and the gaps that depend on the lemma or the sources say so.  That the seed
applies no destructor is decided on it (`Ctx.constructorOnlyB`): a lemma such as
`All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)` puts `fst(⟨?1, ?2⟩)`,
which is no normal form, into the leaves of its search, and is outside the fragment
(`LIMITATIONS.md` §6.1, with the way to lift that). -/
structure SolvedCheckFragment (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (heads : List (TransparentHead registry)) (fresh : Option (FreshNames.Requirements registry))
    (order : Option (DeconstructionFirst.Requirements registry)) : Prop where
  /-- No equational builtin: the carrier's constructors are structural. -/
  structural : registry.theory.constructorStructural = true
  /-- No table of variants: the checker splits no application on its variants. -/
  noVariants : registry.theory.variants = []
  /-- No group: the checker solves no equation in a group. -/
  noGroups : registry.theory.groups = []
  /-- No rule applies a destructor, in its facts and actions (`GRuleRegistry.constructorOnlyB`)
  and in its side conditions (`GRuleRegistry.sidesConstructorOnlyB`). -/
  constructorOnly : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true
  /-- The data's transparent heads are those of the criteria's pairing. -/
  transparent : D.transparent = heads.map fun h => (h.f, h.arity)
  /-- Pairing splits at least one head. -/
  pairing : heads ≠ []
  /-- The merge of two loggings of one `KU`. -/
  kuUnique : D.kuUnique = true
  /-- The merge of two conclusions of one `KD`. -/
  kdUnique : D.kdUnique = true
  /-- Fresh names, in the criteria and in their data. -/
  freshNames : fresh.isSome = true ∧ D.freshNames = true
  /-- Deconstruction before construction, in the criteria and in their data. -/
  kdBeforeKu : order.isSome = true ∧ D.kdBeforeKu = true
  /-- No union elements. -/
  unions : D.unions = []
  /-- No eager substitution of definitions. -/
  noEagerSubstitution : D.eagerSubstitution = false
  /-- Pairing's forbidden pattern, a `coerce` of a transparent application, among the data's. -/
  illegalCoerce : ForbiddenPattern.resolvedStepCheck registry.theory
    (illegalCoerceShape registry heads) ∈ D.patterns
  /-- The fresh-names criterion's forbidden pattern, a `KD` of a term without a fresh name,
  among the data's. -/
  kdFresh : ForbiddenPattern.resolvedFactCheck registry.theory kdFreshShape ∈ D.patterns

/-- A check of a forbidden pattern of criteria is one of the criteria extended. -/
theorem mem_patterns_extend_left {registry : GRuleRegistry Sig} {R : RedundancyCriteria registry}
    {S : RedundancyStep registry R.NonRedundant} {c : Ctx Sig → Bool}
    (h : c ∈ R.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩

/-- A check of a forbidden pattern of a step is one of the criteria the step extends. -/
theorem mem_patterns_extend_right {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} {S : RedundancyStep registry R.NonRedundant}
    {c : Ctx Sig → Bool} (h : c ∈ S.patterns.map fun p => p.check) :
    c ∈ (R.extend S).patterns.map fun p => p.check := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨_, List.mem_append_right _ hp, rfl⟩

/-- **The data of the four built-in criteria, on a structural carrier, are in the fragment**:
those a model of the frontend without an equational builtin declares, with their evidence
(`Builtin.evidence`), when its rules pass the requirements of fresh names and of deconstruction
before construction. -/
theorem SolvedCheckFragment.of_builtin {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} (hm : MergeFacts registry)
    (fresh : FreshNames.Requirements registry) (order : DeconstructionFirst.Requirements registry)
    (hs : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = [])
    (hco : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hh : heads ≠ []) :
    SolvedCheckFragment registry
      (@RedundancyCriteria.checkerData Sig registry
        (Builtin.criteria registry heads (some fresh) (some order))
        (Builtin.evidence registry heads hm (some fresh) (some order)))
      heads (some fresh) (some order) where
  structural := hs
  noVariants := hv
  noGroups := hg
  constructorOnly := hco
  transparent := rfl
  pairing := hh
  kuUnique := rfl
  kdUnique := rfl
  freshNames := ⟨rfl, rfl⟩
  kdBeforeKu := ⟨rfl, rfl⟩
  unions := rfl
  noEagerSubstitution := rfl
  illegalCoerce := by
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
      (mem_patterns_extend_left (mem_patterns_extend_right ?_))))
    simp [pairingStep, ForbiddenPattern.weaken, Core.illegalCoerce, ForbiddenPattern.ofStepResolved]
  kdFresh := by
    refine mem_patterns_extend_left (mem_patterns_extend_left (mem_patterns_extend_left
      (mem_patterns_extend_right ?_)))
    simp [freshNamesStep, Core.kdFresh, ForbiddenPattern.ofFactResolved]

/-- **A leaf the search reaches from `ctx₀` and leaves open**: it does not close it at once
(`searchCloses`), so it asks `acceptedMoves` for a move there, or, when there is none, reports
the leaf.  Every leaf `certify`'s search fails with is one, with its fuel left or not. -/
def OpenReachable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig) : Prop :=
  SearchReachable registry refs D ctx₀ l ∧ searchCloses registry refs D l.next l.ctx = false

/-! ## A solved leaf yields an attack -/

/-- **The trace built from a solved leaf**: the model's sources record their attacker steps
(`StepRecordingSources`), `l` is a leaf the search reaches from `ctx₀` and leaves open, it passes
the solved check with the seeded lemmas `lemmas`, and the construction builds the witness `w`
from it, with the realization `rz` (`SolvedForm.buildRealized`).

The requirement on the sources is here because the construction keeps the built-in criteria
whatever the leaf: where a step would break them, it reuses an earlier step, puts a `coerce` in
its place, or leaves it out (`SolvedForm.admission`), and the trace is then not the leaf's.
That the criteria keep every step of a solved leaf is what the solved check's conditions on the
merges and the ordering are for, which read the steps the sources record; for sources that do
not record them, the gaps on the built trace are not claimed. -/
def BuiltFromSolved (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig) (l : OpenLeaf Sig)
    (w : List (StepD Sig)) (rz : Realization Sig) : Prop :=
  StepRecordingSources refs ∧ OpenReachable registry refs D ctx₀ l ∧
    leafFailure registry refs D lemmas l = none ∧ buildRealized registry refs D l = .ok (w, rz)

/-- **The constraints whose realization on the trace built from a solved leaf is not proved**:
edges, chains between positions and normal-form conditions (`SolvedGaps.steps`). -/
def realizationGap : Constraint Sig → Bool
  | .edge .. | .chain .. | .irreducible _ => true
  | _ => false

/-- **The constraints of a leaf whose slots the realization must give time points**: every one but
a formula, and a formula that observes an action at a slot (`SolvedGaps.placed`). -/
def placesAtSlots : Constraint Sig → Bool
  | .formula (.atom true (.action _ _)) => true
  | .formula _ => false
  | _ => true

/-- **The trace built from a solved leaf, with what its realization reads**: the state the
construction ends with keeps its invariant for the leaf's classes, the leaf passes the conditions
of the solved check (`SolvedForm.SolvedBuilt`), the witness is the state's trace, and the
realization is the one the state records under the construction's valuation. -/
theorem BuiltFromSolved.solvedBuilt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz) :
    ∃ cert gs s, SolvedBuilt registry D l.ctx cert gs s ∧ w = s.steps.reverse ∧
      rz = s.realization registry l.ctx (valuation registry (leafRead registry l.ctx cert)) := by
  obtain ⟨-, -, hsolved, hbr⟩ := hB
  unfold buildRealized at hbr
  cases hc : certificate registry refs l with
  | error e => simp [hc, bind, Except.bind] at hbr
  | ok cert =>
      simp only [hc, bind, Except.bind] at hbr
      unfold buildRealizedFrom at hbr
      cases hs : constructFrom registry D l.ctx cert with
      | error e => simp [hs, Except.map] at hbr
      | ok s =>
          simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at hbr
          obtain ⟨rfl, rfl⟩ := hbr
          obtain ⟨gs, hgs, hsound⟩ := constructFrom_sound hs
          unfold leafFailure at hsolved
          rw [hc] at hsolved
          simp only [firstFailure, firstOf_cons_eq_none] at hsolved
          obtain ⟨he, hcl, -, hi, -, hact, hx, -⟩ := hsolved
          refine ⟨cert, gs, s, ⟨certificateOf_nodes hc, hgs, hsound, ?_, he, hcl, hi, hact, hx⟩,
            rfl, rfl⟩
          rw [slotClasses_instanceEquations_append, slotClasses_readCtx]

/-- **The trace built from a solved leaf realizes its constraints of steps and sorts**, under the
realization the construction records, where their slots have time points: a rule, a node, a
premise or a conclusion at a slot, an observed action, a fact in the state at a slot of a class
with a step, and a sort condition (`SolvedForm.SolvedBuilt`, `RealizationSound.lean`).  A solved
leaf has no chain between two terms. -/
theorem BuiltFromSolved.holdsB {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig} {w : List (StepD Sig)}
    {rz : Realization Sig} {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order)
    (hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz)
    (hplaced : ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas,
      t ∈ rz.times.map Prod.fst)
    {c : Constraint Sig} (hc : c ∈ l.ctx) (hk : placesAtSlots c = true)
    (hedge : realizationGap c = false)
    (hstate : ∀ F s, c = .factInState F s → ∃ R t, Constraint.ruleAt R t ∈ readCtx l.ctx ∧
      classRep (slotClasses l.ctx) t.val = classRep (slotClasses l.ctx) s.val) :
    c.holdsB registry w rz.tv rz.iv rz.π = true := by
  have hpl := hplaced c hc hk
  obtain ⟨cert, gs, s, h, rfl, rfl⟩ := hB.solvedBuilt
  have hp : ∀ t ∈ c.timeMetas, (classRep (slotClasses l.ctx) t.val,
      (s.realization registry l.ctx (valuation registry (leafRead registry l.ctx cert))).iv t) ∈
        s.points := fun t ht => Built.realization_iv s l.ctx _ (hpl t ht)
  have htv : ∀ m ∈ c.termMetas,
      (s.realization registry l.ctx (valuation registry (leafRead registry l.ctx cert))).tv m =
        valuation registry (leafRead registry l.ctx cert) m := fun m hm =>
    Built.realization_tv s l.ctx _ (List.mem_flatMap.mpr ⟨c, hc, hm⟩)
  cases c with
  | formula ψ =>
      cases ψ with
      | atom pos a =>
          cases pos <;> cases a <;> first
            | exact h.holdsB_action hc (hp _ (by simp [Constraint.timeMetas, NNFFormula.timeMetas,
                NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas]))
                (fun m hm => htv m (by simpa [Constraint.termMetas, NNFFormula.termMetas,
                  NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hm)) _
            | cases hk
      | _ => cases hk
  | frPremise u t => exact h.holdsB_frPremise hc (hp t (by simp [Constraint.timeMetas])) htv _
  | factInState F t =>
      obtain ⟨R, t', hR, hrep⟩ := hstate F t rfl
      exact h.holdsB_factInState hc (hp t (by simp [Constraint.timeMetas]))
        ⟨R, t', List.mem_append_right _ hR, hrep⟩ htv _
  | premiseAt F t => exact h.holdsB_premiseAt hc (hp t (by simp [Constraint.timeMetas])) htv _
  | termCondition c => exact h.holdsB_termCondition scope.structural hc htv _ _
  | ruleAt R t => exact h.holdsB_ruleAt hc (hp t (by simp [Constraint.timeMetas])) _ _
  | conclusionAt F t =>
      exact h.holdsB_conclusionAt hc (hp t (by simp [Constraint.timeMetas])) htv _
  | kdChain a u b v => exact absurd hc h.kdChain_not_mem
  | node t n => exact h.holdsB_node hc (hp t (by simp [Constraint.timeMetas])) htv _
  | edge => cases hedge
  | chain => cases hedge
  | irreducible => cases hedge

/-- **The gaps between a solved leaf and an attack**, for the search from `ctx₀` on a model of
the fragment (`scope`), with the seeded lemmas `lemmas`, refuting the lemma `φ` (`ctx₀` is the
seed of its negation).  Each field is a check of the trace the construction builds from a solved
leaf, on that trace: two of the five checks `Builtin.realized_of_realizesB` composes (the
construction keeps the other three by design, an invariant of its state: the trace replays,
generates each fresh name once and meets the built-in criteria,
`SolvedForm.sound_of_buildRealized`), the realization's split by the kind of constraint, and the
witness evaluator on the lemma's negation.  The realization at the leaf's steps and observed
actions is proved where their slots have time points (`BuiltFromSolved.holdsB`), so what is left
of it is that they have them (`placed`), the other formulas (`formulas`), the facts in a state at
a class without a step (`states`), and the edges, chains and normal-form conditions (`steps`).
Each is a gap, to be proved and removed. -/
structure SolvedGaps (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig)
    (φ : TraceFormula Sig) {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order) : Prop where
  /-- TODO (completeness gap): **the realization's providers are a provider assignment of the
  built trace** (`providersB`).  The construction picks them greedily (`SolvedForm.providersD`),
  the leaf's edges first.  No model is known where it fails.  Discharged by a proof that the
  greedy choice succeeds where the replay does. -/
  providers : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    providersB (traceOfD registry w) rz.π = true
  /-- TODO (completeness gap): **the built trace realizes the leaf's formulas other than its
  observed actions** under the realization (an observed action holds where its slot has a time
  point, `placed`): the witness evaluator decides each and finds it true (`Constraint.holdsB`,
  `TraceEval.evalG`).  The evaluator decides a message variable or a time point that an action
  or an equality guards, through variables and time points bound after it too
  (`TraceEval.posGuards`, `negGuards`, `posTimeGuards`, `negTimeGuards`).  Failed on
  `rule RA: [Fr(~a)] --[Act(~a)]-> []`, `rule RB: [Fr(~b)] --[Other(~b)]-> []`,
  `lemma: All a #i. Act(a) @ #i ==> (Ex y b #j. Other(b) @ #j & y = b)`, a false lemma whose
  one leaf is solved and keeps `∀ y b #j. ¬ Other(b) @ #j ∨ y ≠ b`, while the evaluator left
  `∀y` undecided, `b` being bound after it; no model is known where it fails since (`TimeEq` in
  `Tamalean/Test/Semantics/GuardedEqualities.lean`).  Discharged by a proof that every formula of
  a solved leaf is in the fragment the evaluator decides, and holds on the built trace. -/
  formulas : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∀ ψ, Constraint.formula ψ ∈ l.ctx → placesAtSlots (.formula ψ) = false →
      (Constraint.formula ψ).holdsB registry w rz.tv rz.iv rz.π = true
  /-- TODO (completeness gap): **every slot of the leaf's constraints other than formulas, and of
  its observed actions, has a time point** in the realization (`placesAtSlots`): the construction places each class of a solved leaf
  (`SolvedForm.Group.placedB`).  It records a class's time point only where the step there
  stands for the class: the class's own step, of its rule with its instance's values, or, for a
  class without a step, one that logs the class's actions and concludes what the class records.
  Where the trace had what a class's step concludes from another step (the assembly then adds no
  step, `known` and `reuse` in `assemble` and `emit`), or the criteria put a `coerce` in its
  place or left it out, the class gets none.  With time points, the leaf's rules, nodes,
  premises, conclusions, observed actions, sort conditions, and facts in the state at a class
  with a step, hold (`BuiltFromSolved.holdsB`).  No model is known where it fails: every solved leaf of the corpus
  realizes its leaf (`Tamalean/Test/Search/SolvedCheck.lean`).  Discharged by a proof that on a
  solved leaf the assembly adds each class's step as it is, or that the earlier step it finds is
  the class's own (the conditions on the merges and the layout). -/
  placed : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∀ c ∈ l.ctx, placesAtSlots c = true → ∀ t ∈ c.timeMetas, t ∈ rz.times.map Prod.fst
  /-- TODO (completeness gap): **the built trace has the leaf's facts in its states, at a class
  without a step**, at the time points the realization gives their slots (at a class with a step
  the fact is a premise of the step, which fires in the state before it: proved,
  `SolvedForm.SolvedBuilt.holdsB_factInState`).  A class that only places facts in a state gets
  a cut (`SolvedForm.Built.cut`), which need not be one at which the facts hold: a linear fact
  may be consumed before it, and the cut may be the position of the next step, which the leaf
  orders after it.  No model is known where it fails.  Discharged by a layout that places such
  a cut before the consumers, and a proof that it does. -/
  states : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∀ F s, Constraint.factInState F s ∈ l.ctx →
      (∀ R t, Constraint.ruleAt R t ∈ readCtx l.ctx →
        classRep (slotClasses l.ctx) t.val ≠ classRep (slotClasses l.ctx) s.val) →
      (Constraint.factInState F s).holdsB registry w rz.tv rz.iv rz.π = true
  /-- TODO (completeness gap): **the built trace realizes the leaf's edges, chains and
  normal-form conditions** under the realization (its other constraints but formulas hold where
  their slots have time points, `placed`).  That an edge's two facts are one is not a condition
  of the solved check: the search adds an edge with the unification that makes them one, which a
  proof would take from the leaf's path (`ReachableSound.lean`), and the realization's providers
  are coupled to it (`providers`).  A normal-form condition the check decides under a valuation
  that gives every open variable a fresh name (`equationFailure`), the realization under one
  that gives public variables public names.  No model is known where it fails.  Discharged by
  carrying the edges' unifications from the path, and the irreducibility under a renaming of
  names. -/
  steps : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    ∀ c ∈ l.ctx, realizationGap c = true →
      c.holdsB registry w rz.tv rz.iv rz.π = true
  /-- TODO (completeness gap): **the witness evaluator finds the lemma's negation true on the
  built trace** (`Witness.satisfiesB`), the last part of the witness check `certify` has the
  kernel run.  That the trace realizes the seed, the lemma's negation as constraints, does not
  give it: the evaluator decides a fragment of the formulas.  Failed on the model and lemma of
  `formulas`, and, on that model, on `All x y #i. Act(y) @ #i & x = y ==> Other(x) @ #i`, whose
  trace realizes its solved leaf, while the evaluator left `∃x` undecided, `y` being bound after
  it; no model is known where it fails since (both attacks in
  `Tamalean/Test/Semantics/GuardedEqualities.lean`).  Discharged by a proof that the lemma's
  negation is in the fragment the evaluator decides, and that a trace that realizes the seed
  satisfies it. -/
  violates : ∀ l w rz, BuiltFromSolved registry refs D lemmas ctx₀ l w rz →
    satisfiesB registry.theory (labelsD registry w) φ.neg = true

/-- **A solved leaf yields an attack.**  At a leaf the search reaches from `ctx₀`, the seed of
the negation of the lemma `φ`, and leaves open, and that passes the solved check, the
construction builds a trace and its realization (`SolvedForm.build`, `buildRealized`); the trace
passes the witness check against `φ`'s negation and the built-in criteria, the conjunction the
kernel evaluates before `certify` reports an attack; and it is a valid trace the criteria keep
that realizes the leaf (`Builtin.realized_of_realizesB`).

Proved from the gaps of `SolvedGaps`, each a check of the built trace, the fragment
(`SolvedCheckFragment`), and the requirement that the model's sources record their attacker
steps (`StepRecordingSources`); that the construction runs on a solved leaf is proved
(`SolvedForm.built_of_leafFailure`), and so is that its trace replays, generates each fresh name
once and meets the built-in criteria (`SolvedForm.sound_of_buildRealized`). -/
theorem SearchReachable.attack_of_solved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order)
    (hrecord : StepRecordingSources refs)
    (gaps : SolvedGaps registry refs D lemmas ctx₀ φ scope)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = none) :
    ∃ w rz, build registry refs D l = .ok w ∧ buildRealized registry refs D l = .ok (w, rz) ∧
      (check registry φ.neg w && nonRedundantB registry D w) = true ∧
      ∃ dt, registry.ValidTrace dt ∧
        (Builtin.criteria registry heads fresh order).NonRedundant dt ∧
        CtxRealized registry dt l.ctx := by
  obtain ⟨w, rz, hb, hbr⟩ := built_of_leafFailure hsolved
  have hB : BuiltFromSolved registry refs D lemmas ctx₀ l w rz :=
    ⟨hrecord, ⟨hl, hopen⟩, hsolved, hbr⟩
  obtain ⟨_, s, hs, hw⟩ := sound_of_buildRealized hbr
  have hreplay : (replayD registry w).isSome = true := by rw [hw, hs.replays]; rfl
  have hfresh : freshUniqueB (labelsD registry w) = true := hw ▸ hs.freshUnique
  have hn : nonRedundantB registry D w = true := hw ▸ hs.nonRedundantB
  have hreal : realizesB registry w rz.tv rz.iv rz.π l.ctx = true :=
    List.all_eq_true.mpr fun c hc => by
      cases c with
      | formula ψ =>
          cases hk : placesAtSlots (.formula ψ)
          · exact gaps.formulas l w rz hB ψ hc hk
          · exact hB.holdsB scope (gaps.placed l w rz hB) hc hk rfl (fun _ _ => nofun)
      | edge => exact gaps.steps l w rz hB _ hc rfl
      | chain => exact gaps.steps l w rz hB _ hc rfl
      | irreducible => exact gaps.steps l w rz hB _ hc rfl
      | factInState F s =>
          by_cases hstep : ∃ R t, Constraint.ruleAt R t ∈ readCtx l.ctx ∧
              classRep (slotClasses l.ctx) t.val = classRep (slotClasses l.ctx) s.val
          · exact hB.holdsB scope (gaps.placed l w rz hB) hc rfl rfl
              fun _ _ h => by cases h; exact hstep
          · exact gaps.states l w rz hB F s hc fun R t hR hrep => hstep ⟨R, t, hR, hrep⟩
      | _ =>
          exact hB.holdsB scope (gaps.placed l w rz hB) hc rfl rfl (fun _ _ => nofun)
  refine ⟨w, rz, hb, hbr, ?_, Builtin.realized_of_realizesB scope.transparent scope.kuUnique
    scope.kdUnique (fun _ => scope.freshNames.2) (fun _ => scope.kdBeforeKu.2) hreplay hfresh hn
    (gaps.providers l w rz hB) hreal⟩
  simp [check, hreplay, hfresh, gaps.violates l w rz hB, hn]

/-- **The lemma is false over the traces the criteria keep**, at a solved leaf of its search
(`SearchReachable.attack_of_solved`): the built trace refutes it
(`Witness.not_holdsNonRedundant_of_check`). -/
theorem SearchReachable.not_holds_of_solved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order)
    (hrecord : StepRecordingSources refs)
    (gaps : SolvedGaps registry refs D lemmas ctx₀ φ scope)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false)
    (hsolved : leafFailure registry refs D lemmas l = none) :
    ¬ φ.HoldsNonRedundant registry (Builtin.criteria registry heads fresh order) := by
  obtain ⟨w, -, -, -, hc, -⟩ := hl.attack_of_solved scope hrecord gaps hopen hsolved
  simp only [Bool.and_eq_true] at hc
  exact Witness.not_holdsNonRedundant_of_check hc.1
    (Builtin.nonRedundant_of_nonRedundantB scope.transparent scope.kuUnique scope.kdUnique
      (fun _ => scope.freshNames.2) (fun _ => scope.kdBeforeKu.2) hc.2)

/-! ## Progress: every other open leaf has a move -/

/-- **The search has a move at the leaf**: `acceptedMoves` offers one, and the search takes its
first. -/
def HasMove (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (l : OpenLeaf Sig) : Prop :=
  acceptedMoves registry refs D l.ctx l.memo l.next ≠ []

/-- A leaf the search does not close at once is not closed by its leaf test. -/
theorem leafCloses_eq_false {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} (h : searchCloses registry refs D next ctx = false) :
    leafCloses registry ctx = false := by
  simp only [searchCloses, Bool.or_eq_false_iff] at h
  exact h.1.1

/-- A leaf the search does not close at once is not closed by a forbidden pattern. -/
theorem patternCloses_eq_false {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {next : Supply}
    {ctx : Ctx Sig} (h : searchCloses registry refs D next ctx = false) :
    patternCloses D ctx = false := by
  simp only [searchCloses, Bool.or_eq_false_iff] at h
  exact h.1.2

/-- The leaf test reads `openContra`, `slotEqClash`, `orderClash`, `cyclicOrder`,
`adjacentClash` on the context's expansion, and `freshTwiceClash` on the context. -/
theorem leafCloses_of_closer {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : openContra registry (readCtx ctx) = true ∨ slotEqClash (readCtx ctx) = true ∨
      orderClash (readCtx ctx) = true ∨ cyclicOrder (readCtx ctx) = true ∨
      adjacentClash (readCtx ctx) = true ∨ freshTwiceClash registry ctx = true) :
    leafCloses registry ctx = true := by
  unfold leafCloses
  rcases h with h | h | h | h | h | h <;> simp [h]

/-! ## Two rules at one class of slots

A leaf whose two slots of one class have two rules fails the solved check
(`Failure.twoRules`).  At one slot the checker's closer closes it.  At two slots that the leaf
records as nodes the search closes it by `nodeEq`, which the checker accepts with no case: the
eager collision tier proposes it (`instanceEqMoves`, `nodeEqMove?`), so `acceptedMoves` has a
move (`OpenReachable.move_of_twoRules`). -/

/-- **One slot with two rules is closed**: the checker's closer reads two rules at one slot. -/
theorem leafCloses_of_twoRules_slot {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {R R' : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : Constraint.ruleAt R s ∈ readCtx ctx)
    (h' : Constraint.ruleAt R' s ∈ readCtx ctx) (hne : R ≠ R') :
    leafCloses registry ctx = true := by
  have hc : checkCloserF registry.theory.freshSafe (readCtx ctx) .contra
      registry.theory.constructorStructural = true := by
    unfold checkCloserF
    simp only [Bool.or_eq_true]
    left; left; left; left; right
    exact List.any_eq_true.mpr ⟨_, h, List.any_eq_true.mpr ⟨_, h',
      decide_eq_true ⟨rfl, Ne.symm hne⟩⟩⟩
  unfold leafCloses
  simp [hc]

/-- A constraint of the expansion that names a rule is a `ruleAt` of the context, or a node's. -/
theorem node_of_ruleAt {ctx : Ctx Sig} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : Constraint.ruleAt R s ∈ readCtx ctx) (hl : Constraint.ruleAt R s ∉ ctx) :
    ∃ n, Constraint.node s n ∈ ctx ∧ n.rule = R := by
  rcases Ctx.mem_expand h with h | ⟨u, n, hn, hr⟩ | ⟨_, _, _, _, _, hr⟩
  · exact absurd h hl
  · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hr
    rcases hr with hr | ⟨F, -, hF⟩ | ⟨_, -, hr⟩
    · cases hr
      exact ⟨n, hn, rfl⟩
    · unfold Node.recordPremise at hF
      split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
        rcases hF with hF | hF <;> cases hF
    · cases hr
  · cases hr

/-- A node of the context is among those it records at its slot. -/
theorem mem_nodesAt_of_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ ctx) : n ∈ nodesAt ctx s :=
  List.mem_filterMap.mpr ⟨_, h, by simp⟩

/-- Two nodes at two slots are a pair `nodeEq` compares. -/
theorem mem_nodePairs_of_mem {ctx : Ctx Sig} {s t : TimeMetaId} {n n' : Checker.Node Sig}
    (hst : s ≠ t) (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx) :
    (n, n') ∈ nodePairs ctx s t := by
  simp only [nodePairs, instancePairs, decide_eq_false hst, Bool.false_eq_true, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨n, mem_nodesAt_of_mem hn,
    List.mem_map.mpr ⟨n', mem_nodesAt_of_mem hn', rfl⟩⟩

/-- A fold that leaves its state alone at every element leaves it alone. -/
theorem foldl_eq_self_of_forall {α β : Type} {g : β → α → β} {l : List α}
    (h : ∀ b, ∀ a ∈ l, g b a = b) (b : β) : l.foldl g b = b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
      rw [List.foldl_cons, h b a List.mem_cons_self]
      exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) b

/-- The constraints of a node's record, of an edge's or of a chain's expansion are no slot
equalities: the classes of the slots are those of the context. -/
theorem slotClasses_expand (ctx : Ctx Sig) : slotClasses ctx.expand = slotClasses ctx := by
  rcases Ctx.expand_eq_flatMap_or ctx with he | he
  swap
  · rw [he]
  rw [he]
  unfold slotClasses
  rw [List.foldl_flatMap]
  congr 1
  funext cls c
  cases c
  case node s n =>
    -- the record of a node has no slot equality: the fold leaves the classes alone
    refine foldl_eq_self_of_forall (fun b d hd => ?_) cls
    simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hd
    rcases hd with rfl | ⟨F, -, hF⟩ | ⟨_, -, rfl⟩
    · rfl
    · unfold Node.recordPremise at hF
      split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
        rcases hF with rfl | rfl <;> rfl
    · rfl
  all_goals rfl

/-- **Two nodes at two slots of one class, with two rules**: the checker's `nodeEq` closes the
branch, with no case. -/
theorem checkNodeEqReduction_of_twoRules {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId}
    {n n' : Checker.Node Sig}
    (hcls : classRep (slotClasses (readCtx ctx)) s.val = classRep (slotClasses (readCtx ctx)) t.val)
    (hst : s ≠ t) (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : checkNodeEqReduction next ctx s t = some [] := by
  have hp := mem_nodePairs_of_mem hst hn hn'
  simp only [readCtx, slotClasses_expand] at hcls
  have hc : (decide (s = t) ||
      classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) t.val) = true := by
    simp [hcls]
  unfold checkNodeEqReduction
  simp only [hc, ↓reduceIte]
  split
  · rename_i h
    rw [h] at hp
    cases hp
  · rename_i ps _
    have hall : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule)) = false :=
      List.all_eq_false.mpr ⟨_, hp, by simpa using hne⟩
    unfold nodeEqBranches
    simp only [hall, Bool.false_eq_true, ↓reduceIte]

/-- Two slots, in the order of their numbers, each with a rule in the expansion, of one class of
its slot equations, are a pair of instances of one step. -/
theorem mem_identifiedInstances {ctx : Ctx Sig} {R R' : GLawfulProtocolRule Sig}
    {s t : TimeMetaId} (hs : Constraint.ruleAt R s ∈ readCtx ctx)
    (ht : Constraint.ruleAt R' t ∈ readCtx ctx) (hlt : s.val < t.val)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val =
      classRep (slotClasses (readCtx ctx)) t.val) :
    (s, t) ∈ identifiedInstances ctx := by
  have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  unfold identifiedInstances
  dsimp only
  split
  · rename_i hlen
    have h2 : ∀ {l : List TimeMetaId}, s ∈ l → t ∈ l → 2 ≤ l.length := by
      intro l hsl htl
      match l, hsl, htl with
      | [_], hsl, htl =>
          simp only [List.mem_singleton] at hsl htl
          exact absurd (hsl.trans htl.symm) hst
      | _ :: _ :: _, _, _ => simp
    exact absurd hlen (Nat.not_lt.mpr (h2 (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)
      (List.mem_filterMap.mpr ⟨_, ht, rfl⟩)))
  · generalize slotClasses (readCtx ctx) = cls at hcls ⊢
    cases cls with
    | nil =>
      simp only [classRep, List.find?_nil, Option.map_none, Option.getD_none] at hcls
      omega
    | cons c cs =>
      dsimp only
      refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨s,
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hs, rfl⟩),
        List.mem_filterMap.mpr ⟨t, List.mem_eraseDups.mpr
          (List.mem_filterMap.mpr ⟨_, ht, rfl⟩), ?_⟩⟩))
      simp [hlt, hcls]

/-- **The instance moves propose `nodeEq`** on two nodes of different rules at a pair of
instances of one step. -/
theorem nodeEq_mem_instanceEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {s t : TimeMetaId} {n n' : Checker.Node Sig}
    (hpair : (s, t) ∈ identifiedInstances (readCtx ctx)) (hst : s ≠ t)
    (hn : Constraint.node s n ∈ ctx) (hn' : Constraint.node t n' ∈ ctx)
    (hne : n.rule ≠ n'.rule) : Reduction.nodeEq s t ∈ instanceEqMoves registry ctx := by
  have hp := mem_nodePairs_of_mem hst hn hn'
  unfold instanceEqMoves
  dsimp only
  split
  · rename_i h
    rw [h] at hpair
    cases hpair
  · refine List.mem_filterMap.mpr ⟨(s, t), hpair, ?_⟩
    have hne' : (nodePairs ctx s t).isEmpty = false := by
      cases h : nodePairs ctx s t with
      | nil => rw [h] at hp; cases hp
      | cons _ _ => rfl
    simp only [hne', Bool.false_eq_true, ↓reduceIte]
    unfold nodeEqMove?
    split
    · rename_i h
      rw [h] at hp
      cases hp
    · have hall : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule)) = false :=
        List.all_eq_false.mpr ⟨_, hp, by simpa using hne⟩
      simp [hall]

/-- The instance moves are collision moves. -/
theorem mem_collisionMoves_of_instanceEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Reduction Sig} (h : r ∈ instanceEqMoves registry ctx) (b : Bool) :
    r ∈ collisionMoves registry ctx next b := by
  unfold collisionMoves
  dsimp only
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))

/-- **A collision move the search takes is a move**: `acceptedMoves` takes the first collision
move it accepts, alone, where no substitution and no rewriting into a normal form comes first. -/
theorem acceptedMoves_ne_nil_of_collision {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hr : r ∈ collisionMoves registry ctx next D.eagerSubstitution)
    (hc : collisionCases registry refs D next ctx r (readCtx ctx) = some cases) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hcol : ((collisionMoves registry ctx next D.eagerSubstitution).findSome? fun r =>
      (collisionCases registry refs D next ctx r (readCtx ctx)).map fun ctxs => [(r, ctxs)]) ≠
      none := by
    intro h
    have := List.findSome?_eq_none_iff.mp h r hr
    simp [hc] at this
  unfold acceptedMoves
  split
  · simp
  split
  · simp
  dsimp only
  split
  · rename_i m hm
    obtain ⟨r', -, hr'⟩ := List.exists_of_findSome?_eq_some hm
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    simp
  · rename_i hm
    exact absurd hm hcol

/-- **Two nodes of one class of slots, with two rules, give a move**: `nodeEq` on them, in the
order of their slots' numbers, which the eager collision tier proposes and the checker accepts
with no case. -/
theorem hasMove_of_twoRuleNodes {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {s t : TimeMetaId} {n n' : Checker.Node Sig} (hlt : s.val < t.val)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val)
    (hn : Constraint.node s n ∈ l.ctx) (hn' : Constraint.node t n' ∈ l.ctx)
    (hs : Constraint.ruleAt n.rule s ∈ readCtx l.ctx)
    (ht : Constraint.ruleAt n'.rule t ∈ readCtx l.ctx) (hne : n.rule ≠ n'.rule) :
    HasMove registry refs D l := by
  have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
  have hpair : (s, t) ∈ identifiedInstances (readCtx l.ctx) := by
    refine mem_identifiedInstances (R := n.rule) (R' := n'.rule) ?_ ?_ hlt ?_ <;>
      rw [readCtx_readCtx] <;> assumption
  exact acceptedMoves_ne_nil_of_collision (cases := [])
    (mem_collisionMoves_of_instanceEqMoves (nodeEq_mem_instanceEqMoves hpair hst hn hn' hne) _)
    (by simp [collisionCases, prunedCasesR, checkReductionFromR, checkReductionFrom,
      checkNodeEqReduction_of_twoRules hcls hst hn hn' hne])

/-- **Two rules at one class of slots, both steps nodes, have a move.**  At one slot the closer
closes the leaf (`leafCloses_of_twoRules_slot`), so it is not open; at two, `nodeEq` on the two
nodes (`hasMove_of_twoRuleNodes`).  A rule recorded loosely, a source case's construction step,
has a move without a source table (`hasMove_of_twoRules_lt`); with one it is the gap
`ProgressGaps.twoRulesLoose`. -/
theorem OpenReachable.move_of_twoRules {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {l : OpenLeaf Sig}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId}
    (ho : OpenReachable registry refs D ctx₀ l)
    (hf : leafFailure registry refs D lemmas l = some (.twoRules R R' s t))
    (hs : Constraint.ruleAt R s ∉ l.ctx) (ht : Constraint.ruleAt R' t ∉ l.ctx) :
    HasMove registry refs D l := by
  obtain ⟨cert, hff⟩ := firstFailure_of_leafFailure hf nofun
  obtain ⟨hne, hRs, hRt, hcls⟩ := twoRules_of_firstFailure hff
  obtain ⟨n, hn, rfl⟩ := node_of_ruleAt hRs hs
  obtain ⟨n', hn', rfl⟩ := node_of_ruleAt hRt ht
  by_cases hst : s = t
  · subst hst
    have h := leafCloses_of_twoRules_slot (registry := registry) hRs hRt hne
    rw [leafCloses_eq_false ho.2] at h
    cases h
  · have hval : s.val ≠ t.val := fun h => hst (by cases s; cases t; simp_all)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · exact hasMove_of_twoRuleNodes hlt hcls hn hn' hRs hRt hne
    · exact hasMove_of_twoRuleNodes hlt hcls.symm hn' hn hRt hRs (Ne.symm hne)

/-! ## Where the search has no move, the check reads the leaf as it is

The check reads a leaf with the equations that make the instances of one step agree
(`SolvedForm.instanceEquations`): those `nodeEq` would add, at the rule's parameters, that the
leaf neither equates after its definitions (`equated`) nor has.  The search proposes `nodeEq` on
two nodes of one step where their parameters are not equated (`nodeEqMove?`, in the eager
collision tier), and takes it where it adds an equation the leaf lacks.  So where the search has
no move, the check adds none (`instanceEquations_eq_nil`), and reads the leaf as it is. -/

/-- Where the search has no move, it accepts no eager collision move. -/
theorem collisionCases_eq_none {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (h : acceptedMoves registry refs D ctx memo next = [])
    {r : Reduction Sig} (hr : r ∈ collisionMoves registry ctx next D.eagerSubstitution) :
    collisionCases registry refs D next ctx r (readCtx ctx) = none := by
  cases hc : collisionCases registry refs D next ctx r (readCtx ctx) with
  | none => rfl
  | some cases => exact absurd h (acceptedMoves_ne_nil_of_collision hr hc)

/-- Two slots of a pair of instances of one step are one slot, or two of one class. -/
theorem sameClass_of_mem_identifiedInstances {ctx : Ctx Sig} {s t : TimeMetaId}
    (h : (s, t) ∈ identifiedInstances ctx) :
    s = t ∨ classRep (slotClasses (readCtx ctx)) s.val =
      classRep (slotClasses (readCtx ctx)) t.val := by
  unfold identifiedInstances at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · obtain ⟨u, -, hu⟩ := List.mem_map.mp h
      cases hu
      exact .inl rfl
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨u, -, hu⟩ := List.mem_map.mp h
        cases hu
        exact .inl rfl
      · obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp h
        obtain ⟨v, -, hv⟩ := List.mem_filterMap.mp hu
        split at hv
        · rename_i hc
          cases hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          exact .inr hc.2
        · cases hv

/-- On a pair of instances of one step, with nodes at both, the checker's `nodeEq` has the cases
of the nodes' pairs. -/
theorem checkNodeEqReduction_of_identified {next : Supply} {ctx : Ctx Sig} {s t : TimeMetaId}
    (hst : (s, t) ∈ identifiedInstances (readCtx ctx)) (hne : nodePairs ctx s t ≠ []) :
    checkNodeEqReduction next ctx s t = some (nodeEqBranches (nodePairs ctx s t) next ctx) := by
  have hc := sameClass_of_mem_identifiedInstances hst
  rw [readCtx_readCtx] at hc
  simp only [readCtx, slotClasses_expand] at hc
  unfold checkNodeEqReduction
  have : (decide (s = t) ||
      classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) t.val) = true := by
    rcases hc with h | h <;> simp [h]
  simp only [this, ↓reduceIte]

/-- Where the search has no move, two nodes of a pair of instances of one step agree at each
parameter: the context's definitions equate their patterns there, or it has the equation. -/
theorem equated_or_mem_of_nodePairs {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hm : acceptedMoves registry refs D ctx memo next = [])
    {s t : TimeMetaId} {a b : Checker.Node Sig}
    (hst : (s, t) ∈ identifiedInstances (readCtx ctx)) (hab : (a, b) ∈ nodePairs ctx s t)
    {x : TermMetaId} (hx : x ∈ a.rule.rule.params) :
    equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (a.σ x) (b.σ x) = true ∨
      Constraint.eqTerm (a.σ x) (b.σ x) ∈ readCtx ctx := by
  by_cases heq : a.σ x = b.σ x
  · exact .inl (heq ▸ equated_self _)
  have hpe : (a.σ x, b.σ x) ∈ a.paramEquations b :=
    List.mem_filterMap.mpr ⟨x, hx, by simp [heq]⟩
  have hne : (nodePairs ctx s t).isEmpty = false := by
    cases h : nodePairs ctx s t with
    | nil => rw [h] at hab; cases hab
    | cons _ _ => rfl
  -- the instance moves have the pair's `nodeEqMove?`
  have hmem : ∀ r, nodeEqMove? registry ctx (ctxDefs registry.theory (readCtx ctx)) s t =
      some r → r ∈ instanceEqMoves registry ctx := by
    intro r hr
    unfold instanceEqMoves
    dsimp only
    split
    · rename_i h; rw [h] at hst; cases hst
    · exact List.mem_filterMap.mpr ⟨(s, t), hst, by simp [hne, hr]⟩
  cases hn : nodeEqMove? registry ctx (ctxDefs registry.theory (readCtx ctx)) s t with
  | none =>
      left
      unfold nodeEqMove? at hn
      split at hn
      · rename_i h; rw [h] at hab; cases hab
      · split at hn
        · cases hn
        · rename_i hc
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, List.any_eq_true,
            not_exists, not_and] at hc
          have := hc.2 (a, b) hab (a.σ x, b.σ x) hpe
          simpa using this
  | some r =>
      right
      have hr := hmem r hn
      have hnone := collisionCases_eq_none hm (mem_collisionMoves_of_instanceEqMoves hr _)
      obtain rfl : r = .nodeEq s t := by
        unfold nodeEqMove? at hn
        split at hn
        · cases hn
        · split at hn <;> cases hn
          rfl
      have hck := checkNodeEqReduction_of_identified (next := next) hst
        (by simpa using hne)
      unfold collisionCases at hnone
      simp only [prunedCasesR, checkReductionFromR, checkReductionFrom, hck, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Option.map_some] at hnone
      have hall : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule)) = true := by
        cases h : (nodePairs ctx s t).all (fun p => decide (p.1.rule = p.2.rule))
        · simp [nodeEqBranches, h] at hnone
        · rfl
      simp only [nodeEqBranches, hall, ↓reduceIte, List.filter_cons, List.filter_nil] at hnone
      generalize hE : (((nodePairs ctx s t).flatMap fun p => p.1.paramEquations p.2).eraseDups.map
        fun e => Constraint.eqTerm e.1 e.2) = eqs at hnone
      cases hp : prunedCase registry (next.case eqs ctx).2
      · simp only [hp, Bool.not_false, ↓reduceIte] at hnone
        have hprog : progresses ctx [next.case eqs ctx] (readCtx ctx) = false := by
          cases h : progresses ctx [next.case eqs ctx] (readCtx ctx)
          · rfl
          · simp [h] at hnone
        have hin : Constraint.eqTerm (a.σ x) (b.σ x) ∈ eqs := by
          rw [← hE]
          exact List.mem_map.mpr ⟨_, List.mem_eraseDups.mpr
            (List.mem_flatMap.mpr ⟨(a, b), hab, hpe⟩), rfl⟩
        simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel,
          List.take_left', List.any_cons, List.any_nil, Bool.or_false, List.any_eq_false] at hprog
        have := hprog _ hin
        simp only [Constraint.eqTerm, Constraint.isNode, Bool.false_eq_true, ↓reduceIte] at this
        exact Classical.byContradiction fun hc => this (decide_eq_true hc)
      · simp [hp] at hnone
/-- A slot at which the expansion records a rule twice, once in each of two parts, is a pair of
instances of one step with itself. -/
theorem mem_identifiedInstances_self {ctx : Ctx Sig} {s : TimeMetaId}
    {R R' : GLawfulProtocolRule Sig} {X Y : Ctx Sig} (hXY : readCtx ctx = X ++ Y)
    (hX : Constraint.ruleAt R s ∈ X) (hY : Constraint.ruleAt R' s ∈ Y) :
    (s, s) ∈ identifiedInstances ctx := by
  let f : Constraint Sig → Option TimeMetaId := fun c => match c with
    | .ruleAt _ s => some s
    | _ => none
  have hcount : 2 ≤ ((readCtx ctx).filterMap f).count s := by
    rw [hXY, List.filterMap_append, List.count_append]
    have h₁ : 0 < (X.filterMap f).count s :=
      List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hX, rfl⟩)
    have h₂ : 0 < (Y.filterMap f).count s :=
      List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨_, hY, rfl⟩)
    omega
  have hlen : 2 ≤ ((readCtx ctx).filterMap f).length :=
    Nat.le_trans hcount (List.count_le_length)
  have hs : s ∈ (readCtx ctx).filterMap f :=
    List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) hcount)
  have htwice : (s, s) ∈ ((((readCtx ctx).filterMap f).eraseDups).filter
      fun u => 1 < ((readCtx ctx).filterMap f).count u).map fun u => (u, u) :=
    List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hs,
      decide_eq_true (Nat.lt_of_lt_of_le (by decide) hcount)⟩, rfl⟩
  unfold identifiedInstances
  dsimp only
  split
  · rename_i h
    exact absurd h (Nat.not_lt.mpr hlen)
  · split
    · exact htwice
    · exact List.mem_append_left _ htwice

/-- A node's record names its rule at its slot. -/
theorem ruleAt_mem_flatMap_expandOne {X : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node s n ∈ X) : Constraint.ruleAt n.rule s ∈ X.flatMap Constraint.expandOne :=
  List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne, Node.record]⟩

/-- Every element of the first part with every element of the second is an unordered pair of
the whole. -/
theorem mem_unorderedPairs_append {α : Type} {A B : List α} {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (a, b) ∈ unorderedPairs (A ++ B) := by
  induction A with
  | nil => cases ha
  | cons a' A ih =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_append_right _ hb, rfl⟩)
      · exact List.mem_append_right _ (ih ha)

/-- The pattern of a parameter of the instance a node gives the certificate is the node's. -/
theorem inst_paramPatterns {s : TimeMetaId} {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} {x : TermMetaId} (hx : x ∈ lr.rule.params) :
    (⟨s, lr, paramPatterns lr σ⟩ : SolvedForm.Node Sig).inst x = σ x := by
  have hlt : x.val < metaCeil (lr.rule.params ++ lr.rule.metas) :=
    metaCeil_gt (List.mem_append_left _ hx)
  simp [SolvedForm.Node.inst, paramPatterns, List.getD_eq_getElem?_getD, hlt]

/-- **Two instances of the certificate of a leaf**, the first older: the context has their nodes,
the younger in front of the older. -/
theorem nodes_of_withNodes {cert : Certificate Sig} {ctx : Ctx Sig} (hcert : cert.nodes = [])
    {n first : SolvedForm.Node Sig} {i : Nat} (hn : (cert.withNodes ctx).nodes[i]? = some n)
    (hf : first ∈ (cert.withNodes ctx).nodes.take i) :
    ∃ X Y sn nn sf nf, ctx = X ++ Y ∧ Constraint.node sn nn ∈ X ∧ Constraint.node sf nf ∈ Y ∧
      n = ⟨sn, nn.rule, paramPatterns nn.rule nn.σ⟩ ∧
      first = ⟨sf, nf.rule, paramPatterns nf.rule nf.σ⟩ := by
  simp only [Certificate.withNodes, hcert, List.nil_append] at hn hf
  generalize hL : (ctx.filterMap fun c => match c with
    | .node s n => some (⟨s, n.rule, paramPatterns n.rule n.σ⟩ : SolvedForm.Node Sig)
    | _ => none) = F at hn hf
  have hnd : n ∈ F.reverse.drop i :=
    List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop, Nat.add_zero]; exact hn)
  have hsplit : F = (F.reverse.drop i).reverse ++ (F.reverse.take i).reverse := by
    rw [← List.reverse_append, List.take_append_drop, List.reverse_reverse]
  rw [hsplit] at hL
  obtain ⟨X, Y, rfl, hX, hY⟩ := List.filterMap_eq_append_iff.mp hL
  obtain ⟨cn, hcn, hgn⟩ := List.mem_filterMap.mp (hX ▸ List.mem_reverse.mpr hnd)
  obtain ⟨cf, hcf, hgf⟩ := List.mem_filterMap.mp (hY ▸ List.mem_reverse.mpr hf)
  cases cn <;> simp only [Option.some.injEq, reduceCtorEq] at hgn
  cases cf <;> simp only [Option.some.injEq, reduceCtorEq] at hgf
  exact ⟨X, Y, _, _, _, _, rfl, hcn, hcf, hgn.symm, hgf.symm⟩

/-- Two nodes of the context at two slots of one class of its expansion's slot equations, or at
one slot at two positions, are a pair of nodes of a pair of instances of one step, in one order
or the other. -/
theorem exists_nodePairs {ctx X Y : Ctx Sig} (hctx : ctx = X ++ Y) {sn sf : TimeMetaId}
    {nn nf : Checker.Node Sig} (hnX : Constraint.node sn nn ∈ X)
    (hfY : Constraint.node sf nf ∈ Y)
    (hcls : classRep (slotClasses (readCtx ctx)) sf.val =
      classRep (slotClasses (readCtx ctx)) sn.val) :
    ∃ a b s t, (s, t) ∈ identifiedInstances (readCtx ctx) ∧ (a, b) ∈ nodePairs ctx s t ∧
      ((a = nn ∧ b = nf) ∨ (a = nf ∧ b = nn)) := by
  have hn : Constraint.node sn nn ∈ ctx := hctx ▸ List.mem_append_left _ hnX
  have hf : Constraint.node sf nf ∈ ctx := hctx ▸ List.mem_append_right _ hfY
  have hrn := ruleAt_mem_readCtx_of_node hn
  have hrf := ruleAt_mem_readCtx_of_node hf
  by_cases hs : sn = sf
  · subst hs
    have hexp : readCtx (readCtx ctx) = X.flatMap Constraint.expandOne ++
        Y.flatMap Constraint.expandOne := by
      rw [readCtx_readCtx, readCtx, Ctx.expand_eq_flatMap (List.any_eq_true.mpr ⟨_, hn, rfl⟩),
        hctx, List.flatMap_append]
    refine ⟨nn, nf, sn, sn, mem_identifiedInstances_self hexp
      (ruleAt_mem_flatMap_expandOne hnX) (ruleAt_mem_flatMap_expandOne hfY), ?_, .inl ⟨rfl, rfl⟩⟩
    simp only [nodePairs, instancePairs, decide_true, ↓reduceIte, nodesAt, hctx,
      List.filterMap_append]
    exact mem_unorderedPairs_append (List.mem_filterMap.mpr ⟨_, hnX, by simp⟩)
      (List.mem_filterMap.mpr ⟨_, hfY, by simp⟩)
  · have hval : sn.val ≠ sf.val := fun h => hs (by cases sn; cases sf; simp_all)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · refine ⟨nn, nf, sn, sf, ?_, mem_nodePairs_of_mem hs hn hf, .inl ⟨rfl, rfl⟩⟩
      refine mem_identifiedInstances (R := nn.rule) (R' := nf.rule) ?_ ?_ hlt ?_ <;>
        rw [readCtx_readCtx]
      · exact hrn
      · exact hrf
      · exact hcls.symm
    · refine ⟨nf, nn, sf, sn, ?_, mem_nodePairs_of_mem (Ne.symm hs) hf hn, .inr ⟨rfl, rfl⟩⟩
      refine mem_identifiedInstances (R := nf.rule) (R' := nn.rule) ?_ ?_ hlt ?_ <;>
        rw [readCtx_readCtx]
      · exact hrf
      · exact hrn
      · exact hcls

/-- **Where the search has no move, the solved check adds no equation between the instances of
one step** (`instanceEquations`) to the leaf it reads: at each parameter of two nodes of one
step, the leaf's definitions equate the two patterns, or it has the equation, since otherwise
the eager collision tier would take `nodeEq` on them, with progress
(`equated_or_mem_of_nodePairs`).  So the check reads the leaf as it is. -/
theorem instanceEquations_eq_nil {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hm : acceptedMoves registry refs D ctx memo next = [])
    {cert : Certificate Sig} (hcert : cert.nodes = []) :
    SolvedForm.instanceEquations registry (readCtx ctx) (cert.withNodes ctx) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  unfold SolvedForm.instanceEquations at hc
  obtain ⟨⟨n, i⟩, hni, hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  rename_i first hfirst
  obtain ⟨x, hx, hpq⟩ := List.mem_filterMap.mp hc
  split at hpq
  · cases hpq
  rename_i hcond
  apply hcond
  have hpred := List.find?_some hfirst
  have hmf := List.mem_of_find?_eq_some hfirst
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  obtain ⟨hcls, hrule⟩ := hpred
  obtain ⟨X, Y, sn, nn, sf, nf, hctx, hnX, hfY, rfl, rfl⟩ :=
    nodes_of_withNodes hcert (List.mem_zipIdx_iff_getElem?.mp hni) hmf
  dsimp only at hcls hrule hx ⊢
  rw [inst_paramPatterns (hrule ▸ hx), inst_paramPatterns hx]
  obtain ⟨a, b, s, t, hst, hab, hab'⟩ := exists_nodePairs hctx hnX hfY hcls
  have hxa : x ∈ a.rule.rule.params := by
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hx
    · exact hrule ▸ hx
  rcases equated_or_mem_of_nodePairs hm hst hab hxa with h | h <;>
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [equated_comm, h]
  · simp [h]
  · simp [h]
  · simp [h]

/-! ## Pending merges and splits, the leaf read as it is

Where the search has no move, the check's conditions on pairing and on the merges call the
generators of the eager moves on the leaf as the search does (`eagerMoves`), and the search
accepts every move they propose (`EagerMoves.lean`): a pending split or merge is a move. -/

/-- **A pending eager split has a move**: the check proposes the first of the eager splits the
search proposes, on the leaf as it is, and the search accepts every one of them. -/
theorem hasMove_of_unsplit {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {cert : Certificate Sig} {m : Reduction Sig} (hun : D.unions = []) (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true)
    (h : pairingFailure registry D (View.of registry (readCtx l.ctx) cert) (readCtx l.ctx)
      (Resolved.of registry (readCtx l.ctx)) = some (.unsplit m)) :
    HasMove registry refs D l := by
  unfold pairingFailure at h
  split at h
  · cases h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with h | ⟨-, m', hm', hmm⟩
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · split at hc
      · cases hc
      · obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some hc
        split at hp <;> cases hp
    · cases hc
  · cases hmm
    have hmem := List.mem_of_head? hm'
    exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inr (.inr hmem)))
      (acceptR_of_eagerSplitMoves hun hku hmem)

/-- **A pending merge has a move**: the check proposes the first of the merges or of the loggings
they need that the search proposes, on the leaf as it is, and the search accepts every one of
them; or it finds two loggings of one `KU` at two classes of slots without a step, which the
search merges too (`exists_mergeMove_of_twoLoggings`). -/
theorem hasMove_of_unmerged {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {cert : Certificate Sig} {m : Reduction Sig} (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true)
    (h : mergeFailure registry D (View.of registry (readCtx l.ctx) cert) (readCtx l.ctx)
      (Resolved.of registry (readCtx l.ctx)) = some (.unmerged m)) :
    HasMove registry refs D l := by
  unfold mergeFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨m', hm', -⟩ | ⟨-, h⟩
  · rcases hm' with hm' | ⟨-, hm'⟩
    · have hmem := List.mem_of_head? hm'
      exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hmem))
        (acceptR_of_mergeMoves hmem)
    · have hmem := List.mem_of_head? hm'
      exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inr (.inl hmem)))
        (acceptR_of_mergeLogMoves hku hmem)
  · obtain ⟨⟨⟨t, x, s⟩, ⟨t', p', s'⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hcf
    split at hcf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨rfl, hcls⟩ := hc
      obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨m₀, hm₀, ha⟩ := exists_mergeMove_of_twoLoggings (refs := refs) (next := l.next) hD
        (List.mem_filter.mp h₁).1 (List.mem_filter.mp h₂).1
        (by simpa [View.rep, View.of] using hcls)
      exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves hD (.inl hm₀)) ha
    · cases hcf

/-- **A pending ordering has a move**: the check proposes the first of the orderings, or of the
loggings they need, that the search proposes, on the leaf as it is, and the search accepts every
one of them (`acceptR_of_kdBeforeKuMoves`, `acceptR_of_orderLogMoves`), where every rule that
concludes `KU` logs it and every rule that concludes `In` is `isend`. -/
theorem hasMove_of_unordered {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {cert : Certificate Sig} {m : Reduction Sig} (hD : D.kuUnique = true)
    (hku : registry.kuLoggedB = true) (hin : registry.inOnlyFromSendB = true)
    (h : orderFailure registry D (View.of registry (readCtx l.ctx) cert) (readCtx l.ctx)
      (Resolved.of registry (readCtx l.ctx)) = some (.unordered m)) :
    HasMove registry refs D l := by
  unfold orderFailure at h
  split at h
  · cases h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨m', hm', -⟩ | ⟨-, h⟩
  · rcases hm' with hm' | ⟨-, hm'⟩
    · have hmem := List.mem_of_head? hm'
      exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves_of_order hD (.inl hmem))
        (acceptR_of_kdBeforeKuMoves hmem)
    · have hmem := List.mem_of_head? hm'
      exact acceptedMoves_ne_nil_of_eager (mem_eagerMoves_of_order hD (.inr hmem))
        (acceptR_of_orderLogMoves hku hin hmem)
  · obtain ⟨c, -, hc⟩ := List.exists_of_findSome?_eq_some h
    split at hc
    · split at hc
      · split at hc <;> cases hc
      · cases hc
    · split at hc
      · split at hc <;> cases hc
      · cases hc
    · cases hc

/-! ## Two instances of one rule at one class of slots, the leaf read as it is

The check fails a leaf with two instances of one rule at one class of slots whose parameters the
definitions leave apart (`Failure.twoInstances`), as `nodeEq` reads them (`equated`: one term
after the definitions, or, where the carrier compares open terms, equal modulo the theory).
Where the search has no move, it reads the leaf as it is, and an instance at a slot with a node
of the rule is a node's (`View.mem_instances`): at each parameter of two nodes of one step, the
leaf's definitions equate the two patterns, or it has the equation, which the first condition
then finds equated (`equated_or_mem_of_nodePairs`, `equated_of_equationFailure`). -/

/-- The condition on equations and sorts passes where the first failure is one of the classes
and instances. -/
theorem equationFailure_eq_none_of_class {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "classes and instances") :
    equationFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) (readCtx ctx) = none := by
  unfold firstFailure at h
  simp only [firstOf] at h
  split at h
  · rename_i b hb
    cases h
    rw [equationFailure_condition hb] at hc
    simp at hc
  · assumption

/-- **An equation of the context that passes the first condition is equated** after the view's
definitions. -/
theorem equated_of_equationFailure {registry : GRuleRegistry Sig} {v : View Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (h : equationFailure registry v ctx = none)
    (hc : Constraint.eqTerm p q ∈ ctx) :
    equated registry v.defs (v.defs.length + 1) p q = true := by
  have := List.findSome?_eq_none_iff.mp h _ hc
  simp only [Constraint.eqTerm] at this
  split at this
  · assumption
  · cases this

/-- The definitions the check reads are its context's. -/
theorem View.of_defs (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig) :
    (View.of registry ctx cert).defs = ctxDefs registry.theory ctx := rfl

/-- **Two instances of one rule at one class, as the check reads them**: a leaf that fails the
solved check with two instances of `R` at `#s` and `#t` has steps of `R` there, of one class,
whose instances differ at a parameter after the definitions; and it passes the first
condition. -/
theorem twoInstances_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {R : GLawfulProtocolRule Sig} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.twoInstances R s t)) :
    ∃ r a b, (r, R, s, some a) ∈ (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).steps ∧
      (r, R, t, some b) ∈ (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).steps ∧
      sameInstance registry (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) R a b = false := by
  have h := (firstFailure_condition h).2.1 rfl
  unfold classFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨c, -, hcf⟩ := List.exists_of_findSome?_eq_some h
    split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · obtain ⟨⟨⟨r₁, R₁, s₁, n₁⟩, ⟨r₂, R₂, s₂, n₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hcf
    split at hcf
    · cases hcf
    rename_i hr
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hr
    split at hcf
    · cases hcf
    rename_i hR
    simp only [ne_eq, Decidable.not_not] at hR
    subst hr hR
    obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    split at hcf
    · rename_i a b
      split at hcf
      · cases hcf
      · rename_i hsame
        simp only [Option.some.injEq, Failure.twoInstances.injEq] at hcf
        obtain ⟨rfl, rfl, rfl⟩ := hcf
        exact ⟨_, a, b, h₁, h₂, by simpa using hsame⟩
    · cases hcf

/-- **An instance the check reads is a node of the certificate** at its slot, of its rule, or
the certificate has none there. -/
theorem View.mem_instances {ctx : Ctx Sig} {cert : Certificate Sig}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} {a : SolvedForm.Node Sig}
    (h : (R, s, some a) ∈ View.instances ctx cert) :
    (a ∈ cert.nodes ∧ a.slot = s ∧ a.rule = R) ∨
      ∀ n ∈ cert.nodes, ¬(n.slot = s ∧ n.rule = R) := by
  unfold View.instances at h
  rw [List.mem_reverse] at h
  refine (mem_foldl_append
      (P := fun y : GLawfulProtocolRule Sig × TimeMetaId × Option (SolvedForm.Node Sig) =>
        ∀ a, y.2.2 = some a → (a ∈ cert.nodes ∧ a.slot = y.2.1 ∧ a.rule = y.1) ∨
          ∀ n ∈ cert.nodes, ¬(n.slot = y.2.1 ∧ n.rule = y.1)) ?_ h).elim
    (fun h => by cases h) (fun h => h a rfl)
  intro acc ⟨lr, u⟩ _ y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact .inl hy
  · right
    intro a ha
    dsimp only at ha
    cases hk : (cert.nodes.filter fun n => n.slot == u && decide (n.rule = lr))[
        acc.countP fun (lr', s', _) => s' == u && decide (lr' = lr)]? with
    | some x =>
        rw [hk] at ha
        simp only [Option.orElse_some, Option.some.injEq] at ha
        subst ha
        obtain ⟨hx, hxp⟩ := List.mem_filter.mp (List.mem_of_getElem? hk)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxp
        exact .inl ⟨hx, hxp⟩
    | none =>
        rw [hk] at ha
        simp only [Option.orElse_none, nodeAt] at ha
        cases hf : cert.nodes.find? (fun n => n.slot == u && decide (n.rule = lr)) with
        | some x =>
            rw [hf] at ha
            simp only [Option.orElse_some, Option.some.injEq] at ha
            subst ha
            have hxp := List.find?_some hf
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxp
            exact .inl ⟨List.mem_of_find?_eq_some hf, hxp⟩
        | none =>
            refine .inr fun n hn hnp => ?_
            have := List.find?_eq_none.mp hf n hn
            simp [hnp.1, hnp.2] at this

/-- The instances the nodes of a context give the certificate, where it has none of its own,
are the nodes'. -/
theorem mem_withNodes_nodes {cert : Certificate Sig} {ctx : Ctx Sig} (hcert : cert.nodes = [])
    {a : SolvedForm.Node Sig} :
    a ∈ (cert.withNodes ctx).nodes ↔
      ∃ s n, Constraint.node s n ∈ ctx ∧ a = ⟨s, n.rule, paramPatterns n.rule n.σ⟩ := by
  simp only [Certificate.withNodes, hcert, List.nil_append, List.mem_reverse, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hca⟩
    cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hca
    exact ⟨_, _, hc, hca.symm⟩
  · rintro ⟨s, n, hn, rfl⟩
    exact ⟨_, hn, rfl⟩

/-- **The instance the check reads at a slot with a node of the rule is a node's** of the leaf,
there and of that rule, where the certificate has no instance of its own. -/
theorem View.instance_of_node {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hcert : cert.nodes = []) {r : Nat} {R : GLawfulProtocolRule Sig}
    {u : TimeMetaId} {c : SolvedForm.Node Sig}
    (hc : (r, R, u, some c) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).steps)
    (hn : ∃ n, Constraint.node u n ∈ ctx ∧ n.rule = R) :
    ∃ n, Constraint.node u n ∈ ctx ∧ c = ⟨u, n.rule, paramPatterns n.rule n.σ⟩ ∧ n.rule = R := by
  obtain ⟨n₀, hn₀, hr₀⟩ := hn
  simp only [View.of, List.mem_map] at hc
  obtain ⟨⟨lr, u', c'⟩, hi, he⟩ := hc
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl, rfl⟩ := he
  rcases View.mem_instances hi with ⟨hc, hcs, hcr⟩ | hnone
  · obtain ⟨u'', n, hn, rfl⟩ := (mem_withNodes_nodes hcert).mp hc
    simp only at hcs hcr
    subst hcs
    exact ⟨n, hn, rfl, hcr⟩
  · exact absurd ⟨rfl, hr₀⟩ (hnone _ ((mem_withNodes_nodes hcert).mpr ⟨_, _, hn₀, rfl⟩))

/-- Two members of a list, that are two, are one in a part of it and the other in the rest. -/
theorem exists_split_of_ne {α : Type} {x y : α} :
    ∀ {L : List α}, x ∈ L → y ∈ L → x ≠ y →
      ∃ X Y, L = X ++ Y ∧ ((x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y))
  | [], hx, _, _ => by cases hx
  | z :: L, hx, hy, hne => by
      rcases List.mem_cons.mp hx with hxz | hx'
      · subst hxz
        exact ⟨[x], L, rfl, .inl ⟨List.mem_singleton_self _,
          (List.mem_cons.mp hy).resolve_left fun h => hne h.symm⟩⟩
      rcases List.mem_cons.mp hy with hyz | hy'
      · subst hyz
        exact ⟨[y], L, rfl, .inr ⟨List.mem_singleton_self _, hx'⟩⟩
      obtain ⟨X, Y, rfl, h⟩ := exists_split_of_ne hx' hy' hne
      exact ⟨z :: X, Y, rfl, h.imp (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)
        (fun h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩)⟩

/-- **Two instances of one rule at one class of slots, both nodes, have a move**: where the
search has no move, the check reads the leaf as it is, its instances at the two slots are nodes',
and the two nodes' patterns at every parameter are equated, as `nodeEq` leaves them, or the leaf
has their equation, which the first condition finds equated; and the check compares the two
instances as `nodeEq` does (`sameInstance`, by `equated`). -/
theorem hasMove_of_twoInstances {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {R : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.twoInstances R s t))
    (hs : ∃ n, Constraint.node s n ∈ l.ctx ∧ n.rule = R)
    (ht : ∃ n, Constraint.node t n ∈ l.ctx ∧ n.rule = R) : HasMove registry refs D l := by
  intro hm
  have hread := instanceEquations_eq_nil hm hcert (cert := cert)
  obtain ⟨r, a, b, ha, hb, hsame⟩ := twoInstances_of_firstFailure hff
  have heq := equationFailure_eq_none_of_class hff rfl
  rw [hread, List.nil_append] at ha hb hsame heq
  -- the two slots are one class
  obtain ⟨hra, -⟩ := View.mem_steps ha
  obtain ⟨hrb, -⟩ := View.mem_steps hb
  -- the two instances are nodes' of the leaf
  obtain ⟨na, hna, rfl, hra'⟩ := View.instance_of_node hcert ha hs
  obtain ⟨nb, hnb, rfl, hrb'⟩ := View.instance_of_node hcert hb ht
  -- a parameter at which the check does not find the two equated
  simp only [sameInstance, List.all_eq_false] at hsame
  obtain ⟨x, hx, hne⟩ := hsame
  rw [inst_paramPatterns (hra' ▸ hx), inst_paramPatterns (hrb' ▸ hx)] at hne
  -- the two nodes are a pair of the step, whose patterns at `x` are equated
  have hne' : Constraint.node s na ≠ Constraint.node t nb := fun h => by
    cases h
    exact hne (equated_self _)
  obtain ⟨X, Y, hXY, hsplit⟩ := exists_split_of_ne hna hnb hne'
  have hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val := hra.symm.trans hrb
  -- an equation of the leaf is equated: it passes the first condition
  have heq' : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = true := fun p q hpq => by
    have := equated_of_equationFailure heq hpq
    rwa [View.of_defs] at this
  have key : ∀ {s₁ s₂ : TimeMetaId} {n₁ n₂ : Checker.Node Sig},
      Constraint.node s₁ n₁ ∈ X → Constraint.node s₂ n₂ ∈ Y →
      classRep (slotClasses (readCtx l.ctx)) s₂.val =
        classRep (slotClasses (readCtx l.ctx)) s₁.val → n₁.rule = R → n₂.rule = R →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (n₁.σ x) (n₂.σ x) = true := by
    intro s₁ s₂ n₁ n₂ h₁ h₂ hc hr₁ hr₂
    obtain ⟨a', b', u, w, huw, hab, hab'⟩ := exists_nodePairs hXY h₁ h₂ hc
    have hxa : x ∈ a'.rule.rule.params := by
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr₁ ▸ hx
      · exact hr₂ ▸ hx
    have he := equated_or_mem_of_nodePairs hm huw hab hxa
    replace he : equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (a'.σ x) (b'.σ x) = true :=
      he.elim id fun hm' => heq' _ _ hm'
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he
    · rw [equated_comm]; exact he
  rcases hsplit with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact hne (key h₁ h₂ hcls.symm hra' hrb')
  · exact hne (by rw [equated_comm]; exact key h₁ h₂ hcls hrb' hra')

/-! ## An equation the leaf does not satisfy, the leaf read as it is

The check fails a leaf with an equation whose sides differ after the definitions, as the search
reads them (`Failure.equation`).  Where the search has no move, the check reads the leaf as it
is, and every equation of the leaf holds so, unless one is of a shape the checker does not
decompose, or a metavariable's whose resolved equation the leaf has (`EquationUnanswered`,
`not_equation_of_noMove`, from `EquationMoves.lean`). -/

/-- **An equation of the leaf whose sides differ after the definitions has a move**: the
decomposition of an equation that fails, which the search proposes and the checker accepts,
adding what the leaf lacks, unless some equation of the leaf is unanswered
(`EquationUnanswered`). -/
theorem hasMove_of_equation {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {a b : Sig.GTermPattern} (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.equation a b))
    (hlc : leafCloses registry l.ctx = false) (hu : ¬EquationUnanswered registry l.ctx l.next) :
    HasMove registry refs D l := by
  intro hm
  have h := equationFailure_of_equation hff
  rw [instanceEquations_eq_nil hm hcert (cert := cert), List.nil_append] at h
  obtain ⟨hab, hne⟩ := mem_of_equationFailure h
  exact not_equation_of_noMove hm hlc hu _ a b hab hne le_rfl

/-! ## An action observed at a step, the leaf read as it is

The check fails a leaf with an action observed at a slot whose class has a step, that no instance
of the class logs as the search reads the actions a step brought (`Failure.foreignAction`,
`logsAction`).  Where the search has no move, it reads the leaf as it is.  At a slot with a node,
the search finds the action foreign too (`stepActionMoves`: no action that a node of the class
brought is the same for the context, `sameActionIn`, which `logsAction` reads alike), and
proposes its origin, `solveAction`, which the checker reads off the slot's node: each case
equates the action with one of the node's, argument by argument, and adds an equation the leaf
lacks, since the node's instance does not log it.  At a slot without a rule, the action's origin
is a chase (`acceptedMoves_ne_nil_of_actionWithoutStep`). -/

/-- **An action observed at a step that the search does not answer**: a step recorded loosely in
the class of its slot, whose actions the search reads as the step's own while the check reads the
instance its actions give (`nodeByActions`); an attacker's rule at the slot one of whose actions
does not clash with it, whose origin the search withholds; no rule at the slot itself, and a
`KU`, a `K` or a source table, where the search's chase of its origin is not shown accepted; or
no step in the class at all, where the check fails a `KU` or a `K` that another action at the
class differs from. -/
def ForeignUnanswered (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (A : GActionPattern Sig) (s : TimeMetaId) : Prop :=
  (∃ R t, Constraint.ruleAt R t ∈ ctx ∧
      classRep (slotClasses (readCtx ctx)) t.val = classRep (slotClasses (readCtx ctx)) s.val) ∨
    (∃ R, ruleAtSlot? (readCtx ctx) s = some R ∧ R.role = .attacker ∧
      R.rule.actions.any (fun ap => !registry.theory.clashAction ap A) = true) ∨
    ((∀ R, Constraint.ruleAt R s ∉ readCtx ctx) ∧
      ((∃ t, A = .KU t) ∨ (∃ t, A = .K t) ∨ D.table ≠ [])) ∨
    (∀ R t, Constraint.ruleAt R t ∈ readCtx ctx →
      classRep (slotClasses (readCtx ctx)) t.val ≠ classRep (slotClasses (readCtx ctx)) s.val)

/-- **An action the search reads as a step's own** was brought by a node of the context, or
follows a `ruleAt` of the context at its slot, a step recorded loosely. -/
theorem mem_ownActions {B : GActionPattern Sig} {p : TimeMetaId} :
    ∀ {ctx : Ctx Sig}, (B, p) ∈ ownActions ctx →
      (∃ n, Constraint.node p n ∈ ctx ∧ B ∈ n.actions) ∨ ∃ lr, Constraint.ruleAt lr p ∈ ctx
  | [], h => by cases h
  | c :: rest, h => by
      have lift : (∃ n, Constraint.node p n ∈ rest ∧ B ∈ n.actions) ∨
          (∃ lr, Constraint.ruleAt lr p ∈ rest) →
          (∃ n, Constraint.node p n ∈ c :: rest ∧ B ∈ n.actions) ∨
            ∃ lr, Constraint.ruleAt lr p ∈ c :: rest := fun h => h.elim
        (fun ⟨n, hn, hB⟩ => .inl ⟨n, List.mem_cons_of_mem _ hn, hB⟩)
        (fun ⟨lr, hr⟩ => .inr ⟨lr, List.mem_cons_of_mem _ hr⟩)
      cases c with
      | node q n =>
          simp only [ownActions, List.mem_append, List.mem_map, Prod.mk.injEq] at h
          rcases h with ⟨B', hB', rfl, rfl⟩ | h
          · exact .inl ⟨n, List.mem_cons_self .., hB'⟩
          · exact lift (mem_ownActions h)
      | ruleAt lr q =>
          simp only [ownActions, List.mem_append] at h
          rcases h with h | h
          · obtain ⟨⟨c, ap⟩, -, hx⟩ := List.mem_filterMap.mp h
            have hq : p = q := by
              simp only at hx
              split at hx
              · split at hx
                · cases hx
                  rfl
                · cases hx
              · cases hx
            subst hq
            exact .inr ⟨lr, List.mem_cons_self ..⟩
          · exact lift (mem_ownActions h)
      | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
      | conclusionAt _ _ | kdChain _ _ _ _ | edge _ _ _ _ | chain _ _ _ _ | irreducible _ =>
          exact lift (mem_ownActions h)

/-- Two substitutions that agree on the metavariables of an action pattern agree on it. -/
theorem act_subst_congr_metas {σ τ : TermMetaId → Sig.GTermPattern} (P : GActionPattern Sig)
    (h : ∀ m ∈ P.metas, σ m = τ m) : P.subst σ = P.subst τ := by
  cases P with
  | Fresh t => simp only [GActionPattern.subst, subst_congr_metas t h]
  | K t => simp only [GActionPattern.subst, subst_congr_metas t h]
  | KU t => simp only [GActionPattern.subst, subst_congr_metas t h]
  | ProtoAction a args =>
      simp only [GActionPattern.subst, GActionPattern.ProtoAction.injEq, true_and]
      exact List.map_congr_left fun x hx => subst_congr_metas x fun m hm => h m (by
        simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
        exact ⟨x, hx, hm⟩)

/-- Zipping two lists the other way round swaps the pairs. -/
theorem zip_swap_map {α β : Type} : ∀ (as : List α) (bs : List β),
    bs.zip as = (as.zip bs).map Prod.swap
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [zip_swap_map as bs]

/-- The argument equations of two actions, the other way round, are the pairs swapped. -/
theorem actionArgEquations_swap (A B : GActionPattern Sig) :
    actionArgEquations B A = (actionArgEquations A B).map (·.map Prod.swap) := by
  cases A <;> cases B <;> try rfl
  rename_i x as y bs
  simp only [actionArgEquations]
  by_cases h : x = y ∧ as.length = bs.length
  · obtain ⟨rfl, hl⟩ := h
    simp only [hl, decide_true, Bool.and_self, ↓reduceIte, Option.map_some]
    rw [zip_swap_map]
  · have h₁ : (decide (x = y) && decide (as.length = bs.length)) = false := by
      by_cases hxy : x = y <;> by_cases hl : as.length = bs.length <;> simp_all
    have h₂ : (decide (y = x) && decide (bs.length = as.length)) = false := by
      by_cases hxy : x = y <;> by_cases hl : as.length = bs.length <;> simp_all [eq_comm]
    simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte, Option.map_none]

/-- **A node of the leaf is an instance the check reads in the class of its slot**, where the
certificate has no instance of its own. -/
theorem View.mem_stepsAt_of_node {registry : GRuleRegistry Sig} {X : Ctx Sig}
    {cert : Certificate Sig} (hcert : cert.nodes = []) {t s : TimeMetaId} {n : Checker.Node Sig}
    (hn : Constraint.node t n ∈ X)
    (hcls : classRep (slotClasses (readCtx X)) t.val = classRep (slotClasses (readCtx X)) s.val) :
    (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : SolvedForm.Node Sig)) ∈
      (View.of registry (readCtx X) (cert.withNodes X)).stepsAt s := by
  have hi := View.mem_instances_of_mem_nodes (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hn) (length_nodes_le_count hcert X n.rule t)
  have he := View.mem_steps_of_mem_instances (registry := registry) hi
  unfold View.stepsAt
  refine List.mem_filterMap.mpr ⟨_, he, ?_⟩
  simp [View.rep, View.of, hcls]

/-- **A node's instance logs an action whose arguments are `equated` with those of one of the
node's actions**, as the check reads it (`logsAction`). -/
theorem logsAction_of_node {registry : GRuleRegistry Sig} {v : View Sig} {t : TimeMetaId}
    {n : Checker.Node Sig} {A B : GActionPattern Sig} (hB : B ∈ n.actions)
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (he : actionArgEquations B A = some eqs)
    (heq : ∀ e ∈ eqs, equated registry v.defs (v.defs.length + 1) e.1 e.2 = true) :
    logsAction registry v n.rule ⟨t, n.rule, paramPatterns n.rule n.σ⟩ A = true := by
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hB
  refine List.any_eq_true.mpr ⟨P, hP, ?_⟩
  rw [act_subst_congr_metas P fun m hm =>
    inst_paramPatterns (Checker.Node.mem_params_of_action hP m hm), he]
  exact List.all_eq_true.mpr heq

/-- **An action observed at a step, none of whose instances logs it, has a move**, unless the
search does not answer it (`ForeignUnanswered`): at a slot with a node, the action is foreign for
the search too, its origin is proposed, and each of the checker's cases adds an equation the
leaf lacks; at a slot without a rule, its origin is a chase. -/
theorem hasMove_of_foreignAction {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {A : GActionPattern Sig} {s : TimeMetaId} (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.foreignAction A s))
    (hu : ¬ForeignUnanswered registry D l.ctx A s) : HasMove registry refs D l := by
  intro hm
  obtain ⟨he, -, hi, ha⟩ := actionFailure_of_firstFailure hff rfl
  rw [instanceEquations_eq_nil hm hcert (cert := cert), List.nil_append] at he hi ha
  have hloose : ∀ R t, Constraint.ruleAt R t ∈ l.ctx →
      classRep (slotClasses (readCtx l.ctx)) t.val ≠ classRep (slotClasses (readCtx l.ctx)) s.val :=
    fun R t h hcls => hu (.inl ⟨R, t, h, hcls⟩)
  -- the failing observation
  unfold actionFailure at ha
  obtain ⟨c, hc, hcf⟩ := List.exists_of_findSome?_eq_some ha
  split at hcf
  · rename_i A' s'
    split at hcf
    · rename_i st hst
      split at hcf
      · cases hcf
      · rename_i hany
        cases hcf
        -- every equation of the leaf is equated
        have heq : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
            equated registry (ctxDefs registry.theory (readCtx l.ctx))
              ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = true :=
          fun p q hpq => by
            have := equated_of_equationFailure he hpq
            rwa [View.of_defs] at this
        -- no instance of the class logs an action equated with the observed one
        have hnot : ∀ t (n : Checker.Node Sig), Constraint.node t n ∈ l.ctx →
            classRep (slotClasses (readCtx l.ctx)) t.val =
              classRep (slotClasses (readCtx l.ctx)) s.val →
            ∀ B ∈ n.actions, ∀ eqs, actionArgEquations B A = some eqs →
              ∃ e ∈ eqs, equated registry (ctxDefs registry.theory (readCtx l.ctx))
                ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) e.1 e.2 = false := by
          intro t n hn hcls B hB eqs heqs
          by_contra hall
          simp only [not_exists, not_and, Bool.not_eq_false] at hall
          exact hany (List.any_eq_true.mpr ⟨_, View.mem_stepsAt_of_node hcert hn hcls,
            logsAction_of_node hB heqs hall⟩)
        by_cases hr : ∃ R, Constraint.ruleAt R s ∈ readCtx l.ctx
        · -- a rule at the slot: it is a node's, recorded loosely nowhere in the class
          obtain ⟨R, hR⟩ := hr
          obtain ⟨n₀, hn₀⟩ : ∃ n₀, Constraint.node s n₀ ∈ l.ctx := by
            rcases Ctx.mem_expand hR with h | ⟨u, n, hn, hr'⟩ | ⟨_, _, _, _, _, hr'⟩
            · exact absurd rfl (hloose R s h)
            · simp only [Node.record, List.mem_cons, List.mem_append, List.mem_map,
                List.mem_flatMap] at hr'
              rcases hr' with hr' | ⟨F, -, hF⟩ | ⟨_, -, hr'⟩
              · cases hr'
                exact ⟨n, hn⟩
              · unfold Node.recordPremise at hF
                split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
                  rcases hF with hF | hF <;> cases hF
              · cases hr'
            · cases hr'
          -- the rule the search reads at the slot is no attacker's that can log the action
          obtain ⟨R₀, hR₀⟩ : ∃ R₀, ruleAtSlot? (readCtx l.ctx) s = some R₀ := by
            cases h : ruleAtSlot? (readCtx l.ctx) s with
            | some R₀ => exact ⟨R₀, rfl⟩
            | none =>
                unfold ruleAtSlot? at h
                rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
                have := h _ hR
                simp at this
          have hatt : ¬(R₀.role = .attacker ∧
              R₀.rule.actions.any (fun ap => !registry.theory.clashAction ap A) = true) :=
            fun h => hu (.inr (.inl ⟨R₀, hR₀, h.1, h.2⟩))
          -- an action equated with one a node of the class brought is no foreign one
          have hsame : ∀ B p, (B, p) ∈ ownActions l.ctx →
              classRep (slotClasses (readCtx l.ctx)) p.val =
                classRep (slotClasses (readCtx l.ctx)) s.val →
              sameActionIn registry (readCtx l.ctx) (ctxDefs registry.theory (readCtx l.ctx)) A B =
                false := by
            intro B p hBp hcls
            rcases mem_ownActions hBp with ⟨n, hn, hB⟩ | ⟨lr, hlr⟩
            · cases hsa : sameActionIn registry (readCtx l.ctx)
                  (ctxDefs registry.theory (readCtx l.ctx)) A B
              · rfl
              exfalso
              unfold sameActionIn at hsa
              split at hsa
              · rename_i eqs heqs
                have hall : ∀ e ∈ eqs, equated registry (ctxDefs registry.theory (readCtx l.ctx))
                    ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) e.1 e.2 = true := by
                  intro e he
                  have := List.all_eq_true.mp hsa e he
                  simp only [Bool.or_eq_true, List.contains_iff_mem] at this
                  rcases this with (h | h) | h
                  · exact h
                  · exact heq _ _ h
                  · rw [equated_comm]; exact heq _ _ h
                obtain ⟨e, he, hne⟩ := hnot p n hn hcls B hB (eqs.map Prod.swap)
                  (by rw [actionArgEquations_swap, heqs]; rfl)
                obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
                simp only [Prod.fst_swap, Prod.snd_swap] at hne
                rw [equated_comm] at hne
                rw [hall e' he'] at hne
                cases hne
              · cases hsa
            · exact absurd hcls (hloose lr p hlr)
          -- the search proposes the action's origin
          have hmem : Reduction.solveAction s A ∈ (stepActionMoves registry l.ctx).2 := by
            unfold stepActionMoves
            dsimp only
            generalize hO : List.filter _ (observedList (readCtx l.ctx)).eraseDups = O
            have hAs : (A, s) ∈ O := by
              rw [← hO]
              refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr
                (List.mem_filterMap.mpr ⟨_, hc, rfl⟩), ?_⟩
              exact List.any_eq_true.mpr ⟨_, hR, by simp⟩
            have hO : O.isEmpty = false := by simp [List.ne_nil_of_mem hAs]
            simp only [hO, Bool.false_eq_true, ↓reduceIte]
            refine List.mem_filterMap.mpr ⟨(A, s), List.mem_filter.mpr ⟨hAs, ?_⟩, ?_⟩
            · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
                not_and, Bool.not_eq_true]
              intro x hx hcls
              exact hsame x.1 x.2 hx hcls
            · simp only [hR₀]
              cases hrole : R₀.role
              · simp
              · have : R₀.rule.actions.any (fun ap => !registry.theory.clashAction ap A) = false := by
                  cases hb : R₀.rule.actions.any (fun ap => !registry.theory.clashAction ap A)
                  · rfl
                  · exact absurd ⟨hrole, hb⟩ hatt
                simp [this]
          have hcm : Reduction.solveAction s A ∈ completionMoves registry refs l.ctx l.memo := by
            unfold completionMoves
            generalize stepActionMoves registry l.ctx = pr at hmem
            obtain ⟨eqs, origs⟩ := pr
            simp only at hmem
            simp [hmem]
          -- the checker reads the origin off the slot's node, and each case adds what the leaf
          -- lacks
          obtain ⟨n₁, hn₁⟩ : ∃ n₁, (nodesAt l.ctx s).head? = some n₁ := by
            cases h : (nodesAt l.ctx s).head? with
            | some n₁ => exact ⟨n₁, rfl⟩
            | none =>
                have := mem_nodesAt_of_mem hn₀
                rw [List.head?_eq_none_iff.mp h] at this
                cases this
          have hn₁m : Constraint.node s n₁ ∈ l.ctx := mem_nodesAt (List.mem_of_mem_head? hn₁)
          have htab : tableSolveActionCases? registry D.table l.next l.ctx s A = none := by
            unfold tableSolveActionCases?
            split
            · rfl
            · simp [List.isEmpty_iff, List.ne_nil_of_mem (mem_nodesAt_of_mem hn₀)]
          have hcases : prunedCasesR registry refs D l.next l.ctx (.solveAction s A) =
              some ((nodeActionBranches registry l.next l.ctx n₁ A).filter
                fun br => !prunedCase registry br.2) := by
            have hob : l.ctx.expand.contains (Constraint.observed A s) = true :=
              List.contains_iff_mem.mpr hc
            simp only [prunedCasesR, checkReductionFromR, htab, Option.orElse_none,
              checkSolveActionReduction, hob, ite_true, hn₁, Option.map_some]
          refine acceptedMoves_ne_nil_of_completion hcm
            (acceptR_isSome hcases (progresses_filter (fun c hcase => ?_) _)) hm
          obtain ⟨a, ha, hca⟩ := List.mem_filterMap.mp hcase
          split at hca
          · cases hca
          obtain ⟨eqs, heqs, rfl⟩ := Option.map_eq_some_iff.mp hca
          by_contra hnp
          obtain ⟨e, he, hne⟩ := hnot s n₁ hn₁m rfl a ha eqs heqs
          by_cases hee : e.1 = e.2
          · rw [hee, equated_self] at hne
            cases hne
          · -- the case adds the equation, which the leaf has, so it is equated
            have hk : Constraint.eqTerm e.1 e.2 ∈ readCtx l.ctx := by
              by_contra hkr
              refine hnp ?_
              simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel,
                List.take_left', List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
              refine ⟨Constraint.eqTerm e.1 e.2, List.mem_map.mpr ⟨e, List.mem_filter.mpr
                ⟨he, by simpa using hee⟩, rfl⟩, ?_⟩
              simp only [Constraint.eqTerm, Constraint.isNode] at hkr ⊢
              simp [hkr]
            rw [heq _ _ hk] at hne
            cases hne
        · -- no rule at the slot: its origin is a chase
          replace hr : ∀ R, Constraint.ruleAt R s ∉ readCtx l.ctx := fun R h => hr ⟨R, h⟩
          have hku : ∀ t, A ≠ .KU t := fun t h => hu (.inr (.inr (.inl ⟨hr, .inl ⟨t, h⟩⟩)))
          have hk : ∀ t, A ≠ .K t := fun t h => hu (.inr (.inr (.inl ⟨hr, .inr (.inl ⟨t, h⟩)⟩)))
          have htable : D.table = [] := Classical.byContradiction fun h =>
            hu (.inr (.inr (.inl ⟨hr, .inr (.inr h)⟩)))
          exact acceptedMoves_ne_nil_of_actionWithoutStep hc hku hk hr htable hm
    · -- no step in the class: the class has no rule
      rename_i hst
      have hs' : s' = s := by
        split at hcf
        · split at hcf
          · cases hcf
          · cases hcf
            rfl
        · split at hcf
          · cases hcf
          · cases hcf
            rfl
        · cases hcf
      rw [hs'] at hst
      refine hu (.inr (.inr (.inr fun R t hR hrep => ?_)))
      obtain ⟨n, hn⟩ := View.exists_mem_steps (registry := registry) (cert := cert.withNodes l.ctx)
        hR
      have := View.stepAt_isSome hi hn (t := s) (by simpa [View.rep, View.of] using hrep)
      rw [hst] at this
      cases this
  · split at hcf <;> (repeat' split at hcf) <;> cases hcf
  · cases hcf

/-! ## A sort condition the leaf does not meet, the leaf read as it is

The check fails a leaf whose sort condition's term, after the definitions, is not of the sort
(`Failure.sort`).  Where the search has no move, it reads the leaf as it is, so a condition the
leaf records is one the search's closers read after the same definitions: a variable sorted
both fresh and public, or a name of the other sort, is closed by `sortConflict`, an application
of a head the carrier normalizes argument-wise, or a closed term whose normal form is one, by
`sortedClash` (`leafCloses_of_sort`).  What is left is a term whose sort neither decides
(`SortUndecided`), and a side condition of an instance that the leaf does not record. -/

/-- The normal form of the closed term `t` is a name of the sort the condition `c` asks for. -/
def sortName (T : GTheory Sig) (c : GTermCondition Sig.toGTermSignature) (t : Sig.GTerm) : Bool :=
  match c, T.normTerm t with
  | .isFresh _, .fresh _ | .isConst _, .const _ => true
  | _, _ => false

/-- The normal form of the closed term `t` is a name of the other sort than the condition `c`
asks for. -/
def otherSortName (T : GTheory Sig) (c : GTermCondition Sig.toGTermSignature) (t : Sig.GTerm) :
    Bool :=
  match c, T.normTerm t with
  | .isFresh _, .const _ | .isConst _, .fresh _ => true
  | _, _ => false

/-- **A sort condition whose term the search's closers do not judge**: after the leaf's
definitions, an application of a head the carrier does not normalize argument-wise, a
destructor's say, or a closed term that is no name but whose normal form is a name of the sort
the condition asks for. -/
def SortUndecided (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Prop :=
  match resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) with
  | .func f _ => registry.theory.argwise f = false
  | .concrete t => sortName registry.theory c t = true
  | .metaVar _ => False

/-- **A sort failure is a condition the check finds unmet**, on the context as it reads it: one
the context records, or a side condition of a step's instance. -/
theorem sortMet_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {c : GTermCondition Sig.toGTermSignature}
    (h : firstFailure registry D lemmas ctx cert next = some (.sort c)) :
    sortMet (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)) c = false := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold equationFailure at htf
    obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some htf
    split at hd
    · split at hd <;> cases hd
    · split at hd <;> cases hd
    · split at hd
      · cases hd
      · rename_i hs
        cases hd
        simpa using hs
    · dsimp only at hd
      split at hd <;> cases hd
    · cases hd
  · exact absurd (classFailure_condition htf) (by simp [Failure.condition])
  · exact absurd (layoutFailure_condition htf) (by simp [Failure.condition])
  · unfold instanceFailure at htf
    simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at htf
    rcases htf with h' | ⟨-, h' | ⟨-, h'⟩⟩
    · obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h'
      split at hd <;> cases hd
    · obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h'
      split at hd <;> (repeat' split at hd) <;> cases hd
    · obtain ⟨d, -, hd⟩ := List.exists_of_findSome?_eq_some h'
      simp only [Option.or_eq_some_iff] at hd
      rcases hd with hd | ⟨-, hd | ⟨-, hd⟩⟩
      · obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hd
        split at he
        · cases he
        · rename_i hs
          cases he
          simpa using hs
      · obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hd
        (repeat' split at he) <;> cases he
      · obtain ⟨e, -, he⟩ := List.exists_of_findSome?_eq_some hd
        (repeat' split at he) <;> cases he
  · exact absurd (supplyFailure_condition htf) (by simp [Failure.condition])
  · exact absurd (actionFailure_condition htf) (by simp [Failure.condition])
  · exact absurd (explainedFailure_condition htf) (by simp [Failure.condition])
  · exact absurd (formulaFailure_condition htf) (by simp [Failure.condition])
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact absurd (pairingFailure_condition huf) (by simp [Failure.condition])
    · exact absurd (freshNamesFailure_condition huf) (by simp [Failure.condition])
    · exact absurd (mergeFailure_condition huf) (by simp [Failure.condition])
    · exact absurd (orderFailure_condition huf) (by simp [Failure.condition])
  · simp only at htf
    split at htf <;> cases htf

/-- The leaf test closes a leaf `sortConflict` closes. -/
theorem leafCloses_of_sortConflict {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : sortConflict registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-- The leaf test closes a leaf `sortedClash` closes. -/
theorem leafCloses_of_sortedClash {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : sortedClash registry (readCtx ctx) = true) : leafCloses registry ctx = true := by
  unfold leafCloses
  simp [h]

/-- `sortedClash` closes a context with a sort condition whose term, after its definitions, is
never an atom (`neverAtom`). -/
theorem sortedClash_of_neverAtom {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    (h : neverAtom registry.theory (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) (condPattern c)) = true) :
    sortedClash registry ctx = true := by
  unfold sortedClash sortedClashWith
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, h⟩

/-- `sortConflict` closes a context that sorts one term both fresh and public, after its
definitions. -/
theorem sortConflict_of_both {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p q : Sig.GTermPattern} (hp : Constraint.termCondition (.isFresh p) ∈ ctx)
    (hq : Constraint.termCondition (.isConst q) ∈ ctx)
    (hpq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p =
      resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) q) :
    sortConflict registry ctx = true := by
  have hmem : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p ∈
      ctx.filterMap fun c => match c with
        | .termCondition (.isFresh p) =>
            some (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p)
        | _ => none := List.mem_filterMap.mpr ⟨_, hp, rfl⟩
  unfold sortConflict
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.any_eq_true]
  refine .inl ⟨List.ne_nil_of_mem hmem, _, hq, ?_⟩
  simp only [List.contains_iff_mem]
  rw [← hpq]
  exact hmem

/-- `sortConflict` closes a context with a sort condition whose term, after its definitions, is
closed, and whose normal form is a name of the other sort. -/
theorem sortConflict_of_closed {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} {t : Sig.GTerm}
    (hc : Constraint.termCondition c ∈ ctx)
    (ht : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .concrete t)
    (hn : otherSortName registry.theory c t = true) :
    sortConflict registry ctx = true := by
  unfold sortConflict
  simp only [Bool.or_eq_true, List.any_eq_true]
  refine .inr ⟨_, hc, ?_⟩
  dsimp only
  rw [ht]
  simp only [GTermPattern.metas_concrete, List.isEmpty_nil, Bool.true_and,
    GTermPattern.eval_concrete]
  unfold otherSortName at hn
  revert hn
  cases c <;> cases registry.theory.normTerm t <;> simp

/-- **A sort condition the leaf records, whose term after the definitions is not of its sort,
is closed**, unless neither closer judges it (`SortUndecided`): a variable sorted both fresh and
public, or a name of the other sort, by `sortConflict`; an application of an argument-wise
head, or a closed term whose normal form is an application, by `sortedClash`. -/
theorem leafCloses_of_sort {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {c : GTermCondition Sig.toGTermSignature}
    (hs : registry.theory.constructorStructural = true)
    (hc : Constraint.termCondition c ∈ readCtx ctx)
    (hm : sortMet (View.of registry (readCtx ctx) cert) c = false)
    (hu : ¬SortUndecided registry ctx c) : leafCloses registry ctx = true := by
  obtain ⟨hfr, hco, -⟩ := registry.theory.constructorStructural_sound hs
  -- the variables the leaf sorts public: those of its conditions `isConst`
  have hpub : ∀ (q : Sig.GTermPattern) (m : TermMetaId),
      Constraint.termCondition (.isConst q) ∈ readCtx ctx →
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m →
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true := by
    intro q m hq hqm
    simp only [View.of, publicVars, List.contains_iff_mem, List.mem_mergeSort,
      List.mem_eraseDups]
    exact List.mem_filterMap.mpr ⟨_, hq, by simp [hqm]⟩
  have hpub' : ∀ m : TermMetaId,
      (View.of registry (readCtx ctx) cert).pub.contains m.val = true →
      ∃ q, Constraint.termCondition (.isConst q) ∈ readCtx ctx ∧
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) q = .metaVar m := by
    intro m hm'
    simp only [View.of, publicVars, List.contains_iff_mem, List.mem_mergeSort,
      List.mem_eraseDups] at hm'
    obtain ⟨d, hd, hdm⟩ := List.mem_filterMap.mp hm'
    split at hdm
    · rename_i q
      split at hdm
      · rename_i m' hm''
        simp only [Option.some.injEq] at hdm
        have hmm : m' = m := by
          cases m; cases m'
          simp only at hdm
          subst hdm
          rfl
        exact ⟨q, hd, hmm ▸ hm''⟩
      · cases hdm
    · cases hdm
  -- a closed term whose normal form is an application, or a name of the other sort
  have hclosed : ∀ t, resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) = .concrete t →
      ((headOf (registry.theory.normTerm t)).isSome = true ∨
        otherSortName registry.theory c t = true) → leafCloses registry ctx = true := by
    intro t ht h
    rcases h with h | h
    · exact leafCloses_of_sortedClash (sortedClash_of_neverAtom hc (by rw [ht]; exact h))
    · exact leafCloses_of_sortConflict (sortConflict_of_closed hc ht h)
  unfold SortUndecided at hu
  cases c with
  | isFresh p =>
      simp only [sortMet, View.res, View.of_defs] at hm
      simp only [condPattern] at hu hclosed
      have hsc : ∀ f as, resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = .func f as →
          registry.theory.argwise f = true → leafCloses registry ctx = true := fun f as hq ha =>
        leafCloses_of_sortedClash (sortedClash_of_neverAtom hc (by simpa [condPattern, hq,
          neverAtom] using ha))
      generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = q at hm hu hclosed hsc
      cases q with
      | metaVar m =>
          simp only [Bool.not_eq_false'] at hm
          obtain ⟨q, hq', hqm⟩ := hpub' m hm
          exact leafCloses_of_sortConflict (sortConflict_of_both hc hq' (hq.trans hqm.symm))
      | concrete t =>
          cases t with
          | fresh k => simp at hm
          | const k => exact hclosed _ rfl (.inr (by simp [otherSortName, hco]))
          | func f as =>
              cases hn : registry.theory.normTerm (.func f as) with
              | fresh k => exact absurd (by simp [sortName, hn]) hu
              | const k => exact hclosed _ rfl (.inr (by simp [otherSortName, hn]))
              | func g bs => exact hclosed _ rfl (.inl (by simp [hn, headOf]))
      | func f as =>
          exact hsc f as rfl (by simpa using hu)
  | isConst p =>
      simp only [sortMet, View.res, View.of_defs] at hm
      simp only [condPattern] at hu hclosed
      have hsc : ∀ f as, resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = .func f as →
          registry.theory.argwise f = true → leafCloses registry ctx = true := fun f as hq ha =>
        leafCloses_of_sortedClash (sortedClash_of_neverAtom hc (by simpa [condPattern, hq,
          neverAtom] using ha))
      have hpm := hpub p
      generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = q at hm hu hclosed hsc hpm
      cases q with
      | metaVar m =>
          have h₁ := hpm m hc rfl
          simp only at hm
          rw [h₁] at hm
          cases hm
      | concrete t =>
          cases t with
          | fresh k => exact hclosed _ rfl (.inr (by simp [otherSortName, hfr]))
          | const k => simp at hm
          | func f as =>
              cases hn : registry.theory.normTerm (.func f as) with
              | fresh k => exact hclosed _ rfl (.inr (by simp [otherSortName, hn]))
              | const k => exact absurd (by simp [sortName, hn]) hu
              | func g bs => exact hclosed _ rfl (.inl (by simp [hn, headOf]))
      | func f as =>
          exact hsc f as rfl (by simpa using hu)

/-! ## A step that takes one fresh name at two of its premises, the leaf read as it is

The check fails a leaf whose step takes one fresh name at two of its premises
(`Failure.freshTwice n s s`): two `Fr` premises of the instance of the step at `#s` that the
definitions make one.  Where the search has no move, it reads the leaf as it is, and the instance
of a step whose slot has a node of its rule is a node's: then `freshTwiceClash` reads the same
two premises of the node after the same definitions (`ctxDefs_expand`, `resolveN_eq_subst`), and
closes the leaf.  Two steps that generate one fresh name at one slot are none: the check keeps
one step for each class of slots, and `fr` generates one name. -/

/-- An element paired with itself is twice in the list. -/
theorem two_le_count_of_unorderedPairs {α : Type} [BEq α] [LawfulBEq α] {a : α} :
    ∀ {l : List α}, (a, a) ∈ unorderedPairs l → 2 ≤ l.count a
  | [], h => by simp [unorderedPairs] at h
  | x :: xs, h => by
      rw [unorderedPairs, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        rw [List.count_cons_self]
        have := List.count_pos_iff.mpr hy
        omega
      · have := two_le_count_of_unorderedPairs h
        rw [List.count_cons]
        omega

/-- **An entry twice in the entries of a list of slots, each with its own slot**, is twice in
those of one of them. -/
theorem two_le_count_of_flatMap {X Y : Type} [BEq Y] [LawfulBEq Y]
    {g : TimeMetaId × X → List (Y × TimeMetaId)} {a : Y} {s : TimeMetaId} :
    ∀ {L : List (TimeMetaId × X)}, (∀ e ∈ L, ∀ y ∈ g e, y.2 = e.1) → (L.map (·.1)).Nodup →
      2 ≤ (L.flatMap g).count (a, s) → ∃ e ∈ L, 2 ≤ (g e).count (a, s)
  | [], _, _, h => by simp at h
  | e :: L, hg, hnd, h => by
      rw [List.flatMap_cons, List.count_append] at h
      by_cases h₁ : 2 ≤ (g e).count (a, s)
      · exact ⟨e, List.mem_cons_self, h₁⟩
      by_cases h₂ : (L.flatMap g).count (a, s) = 0
      · omega
      by_cases h₃ : (g e).count (a, s) = 0
      · obtain ⟨e', he', h'⟩ := two_le_count_of_flatMap (a := a) (s := s)
          (fun e' he' => hg e' (List.mem_cons_of_mem _ he')) (List.nodup_cons.mp hnd).2
          (by omega)
        exact ⟨e', List.mem_cons_of_mem _ he', h'⟩
      -- the entry is in both: the two have its slot
      have hs₁ : s = e.1 := hg e List.mem_cons_self _
        (List.count_pos_iff.mp (show 0 < (g e).count (a, s) by omega))
      obtain ⟨e', he', hy⟩ := List.mem_flatMap.mp
        (List.count_pos_iff.mp (show 0 < (L.flatMap g).count (a, s) by omega))
      have hs₂ : s = e'.1 := hg e' (List.mem_cons_of_mem _ he') _ hy
      exact absurd (List.mem_map.mpr ⟨e', he', hs₂.symm.trans hs₁⟩) (List.nodup_cons.mp hnd).1

/-- **The steps the check keeps, one for each class of slots** (`View.distinctSteps`): each is a
step of the view, and no two are at one slot, nor at two slots of one class. -/
theorem View.distinctSteps_spec {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} :
    (∀ e ∈ (View.of registry ctx cert).distinctSteps,
      ∃ r, (r, e.2.1, e.1, some e.2.2) ∈ (View.of registry ctx cert).steps) ∧
    ((View.of registry ctx cert).distinctSteps.map (·.1)).Nodup ∧
    ((View.of registry ctx cert).distinctSteps.map
      fun e => classRep (slotClasses ctx) e.1.val).Nodup := by
  -- the fold's state: steps of the view, of classes each once
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId ×
      Option (SolvedForm.Node Sig)))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × SolvedForm.Node Sig)),
      (∀ x ∈ l, x ∈ (View.of registry ctx cert).steps) →
      (∀ y ∈ acc, (y.1, y.2.2.1, y.2.1, some y.2.2.2) ∈ (View.of registry ctx cert).steps) →
      (acc.map (·.1)).Nodup →
      (∀ y ∈ l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          SolvedForm.Node Sig)) x =>
        match x with
        | (r, R, s, some n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]
        | _ => acc) acc,
          (y.1, y.2.2.1, y.2.1, some y.2.2.2) ∈ (View.of registry ctx cert).steps) ∧
      ((l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          SolvedForm.Node Sig)) x =>
        match x with
        | (r, R, s, some n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]
        | _ => acc) acc).map (·.1)).Nodup := by
    intro l
    induction l with
    | nil => exact fun acc _ h₁ h₂ => ⟨h₁, h₂⟩
    | cons x l ih =>
        intro acc hl hacc hnd
        rw [List.foldl_cons]
        refine ih _ (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) ?_ ?_
        · obtain ⟨r, R, s, n⟩ := x
          cases n with
          | none => exact hacc
          | some n =>
              dsimp only
              split
              · exact hacc
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hacc y hy
                · rw [List.mem_singleton] at hy
                  subst hy
                  exact hl _ List.mem_cons_self
        · obtain ⟨r, R, s, n⟩ := x
          cases n with
          | none => exact hnd
          | some n =>
              dsimp only
              split
              · exact hnd
              · rename_i hany
                rw [List.map_append, List.nodup_append]
                refine ⟨hnd, List.nodup_singleton _, fun a ha b hb => ?_⟩
                rw [List.map_singleton, List.mem_singleton] at hb
                subst hb
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
                intro he
                exact hany (List.any_eq_true.mpr ⟨y, hy, by simp [he]⟩)
  obtain ⟨hmem, hnd⟩ := key _ [] (fun _ h => h) nofun List.nodup_nil
  -- the classes are each once, and a step's class is its slot's
  have nodup_classes : ∀ L : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
      SolvedForm.Node Sig), (∀ y ∈ L, y.1 = classRep (slotClasses ctx) y.2.1.val) →
      (L.map (·.1)).Nodup →
      ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val).Nodup := by
    intro L hL hnd
    have : ((L.map (·.2)).map fun e => classRep (slotClasses ctx) e.1.val) = L.map (·.1) := by
      simp only [List.map_map]
      exact List.map_congr_left fun y hy => (hL y hy).symm
    rw [this]
    exact hnd
  unfold View.distinctSteps
  have hcl := nodup_classes _ (fun y hy => (View.mem_steps (hmem y hy)).1) hnd
  refine ⟨fun e he => ?_, ?_, hcl⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    exact ⟨y.1, hmem y hy⟩
  · refine List.Nodup.of_map (fun s : TimeMetaId => classRep (slotClasses ctx) s.val) ?_
    rw [List.map_map]
    exact hcl

/-- **A failure of the supplies is that condition's**, on the context as the check reads it. -/
theorem supplyFailure_of_firstFailure {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {f : Failure Sig} (h : firstFailure registry D lemmas ctx cert next = some f)
    (hc : f.condition = "supplies") :
    supplyFailure registry (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx))
      (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx) ctx =
        some f := by
  unfold firstFailure at h
  obtain ⟨t, ht, htf⟩ := firstOf_eq_some h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [equationFailure_condition htf] at hc; simp at hc
  · rw [classFailure_condition htf] at hc; simp at hc
  · rw [layoutFailure_condition htf] at hc; simp at hc
  · rcases instanceFailure_condition htf with h' | h' <;> rw [h'] at hc <;> simp at hc
  · exact htf
  · rw [actionFailure_condition htf] at hc; simp at hc
  · rw [explainedFailure_condition htf] at hc; simp at hc
  · rw [formulaFailure_condition htf] at hc; simp at hc
  · obtain ⟨u, hu, huf⟩ := firstOf_eq_some htf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · rw [pairingFailure_condition huf] at hc; simp at hc
    · rw [freshNamesFailure_condition huf] at hc; simp at hc
    · rw [mergeFailure_condition huf] at hc; simp at hc
    · rw [orderFailure_condition huf] at hc; simp at hc
  · simp only at htf
    split at htf
    · cases htf
    · cases htf
      simp [Failure.condition] at hc

/-- **The fresh names the check reads at a step that is a node** are those `freshTwiceClash`
reads of the node: the terms of its rule's `Fr` premises under its instance, after the same
definitions. -/
theorem freshTaken_of_node {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {nn : Checker.Node Sig} {s : TimeMetaId}
    {g : GFactPattern Sig → Option Sig.GTermPattern}
    (hg : ∀ F, g F = match F with
      | .Fr t => some t
      | _ => none) :
    ((View.of registry ctx cert).premises nn.rule
        ⟨s, nn.rule, paramPatterns nn.rule nn.σ⟩).filterMap g =
      nn.freshTaken.map (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1)) := by
  have hws := List.all_eq_true.mp (GProtocolRule.wellScoped_of_valid nn.rule.valid)
  simp only [View.premises, Node.freshTaken, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro F hF
  rw [Function.comp_apply, hg]
  cases F with
  | Fr t₀ =>
      simp only [GFactPattern.subst, View.resFact, resolveFact, Option.map_some, View.of_defs]
      rw [resolveN_eq_subst (ctxDefs_acyclic _ _)]
      congr 2
      refine subst_congr_metas _ fun m hm => inst_paramPatterns ?_
      have hm' : m ∈ nn.rule.rule.metas := by
        simp only [GProtocolRule.metas, List.mem_append, List.mem_flatMap]
        exact .inl (.inl (.inl ⟨_, hF, by simpa using hm⟩))
      simpa using hws m hm'
  | _ => simp [GFactPattern.subst, View.resFact, resolveFact]

/-- **A step that takes one fresh name at two of its premises is closed** by `freshTwiceClash`,
where the search has no move and no step at its slot is recorded loosely: the check reads the
instance of the step there as a node's (`View.instance_of_node`), whose two `Fr` premises the
closer reads after the same definitions (`freshTaken_of_node`, `ctxDefs_expand`); and no two
steps of the check generate one fresh name at one slot: it keeps one step for each class
(`View.distinctSteps_spec`), and `fr` generates one. -/
theorem freshTwiceClash_of_freshTwice {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {n : Sig.GTermPattern} {s : TimeMetaId} (hfr : registry.frFromFreshB = true)
    (hcert : cert.nodes = []) (hm : acceptedMoves registry refs D l.ctx l.memo l.next = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.freshTwice n s s))
    (hloose : ∀ R, Constraint.ruleAt R s ∉ l.ctx) : freshTwiceClash registry l.ctx = true := by
  have hread := instanceEquations_eq_nil hm hcert (cert := cert)
  have h := supplyFailure_of_firstFailure hff rfl
  rw [hread, List.nil_append] at h
  unfold supplyFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, hf⟩ | ⟨-, h⟩
  · cases hf
  obtain ⟨⟨⟨t, s₁⟩, ⟨u, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  rename_i htu
  simp only [Option.some.injEq, Failure.freshTwice.injEq] at hcf
  obtain ⟨rfl, hs₁, hs₂⟩ := hcf
  subst s₁ s₂
  simp only [beq_iff_eq] at htu
  subst htu
  obtain ⟨hdist, hnd, -⟩ := View.distinctSteps_spec (registry := registry) (ctx := readCtx l.ctx)
    (cert := cert.withNodes l.ctx)
  rcases List.mem_append.mp hp with hp | hp
  · -- one step takes the name at two of its premises
    have hc := two_le_count_of_unorderedPairs hp
    unfold View.taken at hc
    obtain ⟨⟨s', R, nd⟩, he, hce⟩ := two_le_count_of_flatMap (fun e _ y hy => by
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hy
      cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hF
      rw [← hF]) hnd hc
    dsimp only at hce
    -- the step is at `#s`, and a node's
    have hss : s' = s := by
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp (List.count_pos_iff.mp
        (Nat.lt_of_lt_of_le (by decide) hce))
      cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
      exact hF.2
    subst s'
    obtain ⟨r, hst⟩ := hdist _ he
    dsimp only at hst
    have hR := (View.mem_steps hst).2
    obtain ⟨nn, hnn, hnr⟩ := node_of_ruleAt hR (hloose R)
    obtain ⟨nn', hnn', rfl, hnr'⟩ := View.instance_of_node hcert hst ⟨nn, hnn, hnr⟩
    subst hnr'
    -- its fresh names, after the definitions, have one twice
    have key : ∀ g : GFactPattern Sig → Option (Sig.GTermPattern × TimeMetaId),
        (∀ F, g F = (match F with
          | .Fr t' => some t'
          | _ => none).map (·, s)) →
        2 ≤ (((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).premises nn'.rule
          ⟨s, nn'.rule, paramPatterns nn'.rule nn'.σ⟩).filterMap g).count (t, s) →
        ¬(nn'.freshTaken.map (resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1))).Nodup := by
      intro g hg hc hnd'
      rw [List.filterMap_congr (fun F _ => hg F), ← List.map_filterMap,
        freshTaken_of_node (fun F => by cases F <;> rfl)] at hc
      have hinj := List.count_map_of_injective (nn'.freshTaken.map
        (resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)))
        (fun x : Sig.GTermPattern => (x, s)) (fun a b h => by simpa using h) t
      rw [hinj] at hc
      have := List.nodup_iff_count_le_one.mp hnd' t
      omega
    have hdup := key _ (fun F => by cases F <;> rfl) hce
    -- the closer reads the node's fresh names after the same definitions
    have hlen : 2 ≤ nn'.freshTaken.length := by
      have := List.length_map (f := resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)) (as := nn'.freshTaken)
      cases h : nn'.freshTaken.map (resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)) with
      | nil => rw [h] at hdup; exact absurd List.nodup_nil hdup
      | cons a as =>
          cases as with
          | nil => rw [h] at hdup; exact absurd (List.nodup_singleton a) hdup
          | cons b bs => rw [h] at this; simp at this; omega
    unfold freshTwiceClash
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true,
      decide_eq_false_iff_not]
    have hmem : nn'.freshTaken ∈ l.ctx.filterMap fun c => match c with
        | .node _ n => if 2 ≤ n.freshTaken.length then some n.freshTaken else none
        | _ => none := List.mem_filterMap.mpr ⟨_, hnn', by simp [hlen]⟩
    refine ⟨⟨List.ne_nil_of_mem hmem, hfr⟩, _, hmem, ?_⟩
    rw [← ctxDefs_expand]
    exact hdup
  · -- no two steps generate one fresh name at one slot
    have hc := two_le_count_of_unorderedPairs hp
    obtain ⟨⟨s', R, nd⟩, -, hce⟩ := two_le_count_of_flatMap (fun e _ y hy => by
      obtain ⟨s'', R', nd'⟩ := e
      dsimp only at hy
      split at hy
      · cases hy
      · obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hy
        cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hF
        rw [← hF]) hnd hc
    dsimp only at hce
    split at hce
    · simp at hce
    · rename_i hR
      simp only [ne_eq, Decidable.not_not] at hR
      subst hR
      have h₂ := Nat.le_trans hce (Nat.le_trans List.count_le_length
        (List.length_filterMap_le _ _))
      simp [View.conclusions, AttackerRules.fr] at h₂

/-- The equations the check adds between the instances of one step record no step. -/
theorem noRule_instanceEquations (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) : NoRule (SolvedForm.instanceEquations registry ctx cert) := by
  unfold SolvedForm.instanceEquations
  refine noRule_flatMap fun ⟨n, i⟩ _ => ?_
  dsimp only
  split
  · refine noRule_filterMap fun x _ c hc => ?_
    split at hc
    · cases hc
    · cases hc
      rfl
  · exact noRule_nil

/-- A construction takes no fresh name: its premises are the `KU` of its arguments. -/
theorem kuApply_premises_not_fr (f : Sig.FunSym) (v : View Sig) (nd : SolvedForm.Node Sig)
    {g : GFactPattern Sig → Option Sig.GTermPattern}
    (hg : ∀ F, g F = match F with
      | .Fr t => some t
      | _ => none) :
    (v.premises (AttackerRules.kuApplyLawful Sig f) nd).filterMap g = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun F hF => ?_
  simp only [View.premises, AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule,
    List.map_map, List.mem_map, Function.comp_apply] at hF
  obtain ⟨i, -, rfl⟩ := hF
  rw [hg]
  simp [View.resFact, resolveFact, GFactPattern.subst]

/-- **No step that a leaf records loosely takes one fresh name at two of its premises**, where
its loose steps are constructions (`LooseSteps`): the step the check reads at the slot has the
rule recorded there, or the leaf has two rules at one slot, which its closer closes; and a
construction takes no fresh name.  Nor do two steps generate one name at one slot. -/
theorem not_freshTwice_of_loose {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {n : Sig.GTermPattern} {s : TimeMetaId} (hlc : leafCloses registry l.ctx = false)
    (hls : LooseSteps l.ctx)
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.freshTwice n s s))
    (hR : ∃ R, Constraint.ruleAt R s ∈ l.ctx) : False := by
  obtain ⟨R, hR⟩ := hR
  obtain ⟨f, rfl⟩ := hls R s hR
  have h := supplyFailure_of_firstFailure hff rfl
  unfold supplyFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, hf⟩ | ⟨-, h⟩
  · cases hf
  obtain ⟨⟨⟨t, s₁⟩, ⟨u, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  rename_i htu
  simp only [Option.some.injEq, Failure.freshTwice.injEq] at hcf
  obtain ⟨rfl, hs₁, hs₂⟩ := hcf
  subst s₁ s₂
  simp only [beq_iff_eq] at htu
  subst htu
  obtain ⟨hdist, hnd, -⟩ := View.distinctSteps_spec (registry := registry)
    (ctx := instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) ++ readCtx l.ctx)
    (cert := cert.withNodes l.ctx)
  rcases List.mem_append.mp hp with hp | hp
  · -- one step takes the name at two of its premises
    have hc := two_le_count_of_unorderedPairs hp
    unfold View.taken at hc
    obtain ⟨⟨s', R', nd⟩, he, hce⟩ := two_le_count_of_flatMap (fun e _ y hy => by
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hy
      cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hF
      rw [← hF]) hnd hc
    dsimp only at hce
    have hss : s' = s := by
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp (List.count_pos_iff.mp
        (Nat.lt_of_lt_of_le (by decide) hce))
      cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
      exact hF.2
    subst s'
    obtain ⟨r, hst⟩ := hdist _ he
    have hR' := (List.mem_append.mp (View.mem_steps hst).2).resolve_left
      ((noRule_instanceEquations _ _ _).not_mem _ _)
    -- the step the check reads has the construction's rule, else two rules at one slot close
    by_cases hne : AttackerRules.kuApplyLawful Sig f = R'
    · subst hne
      have key : ∀ g : GFactPattern Sig → Option (Sig.GTermPattern × TimeMetaId),
          (∀ F, g F = (match F with
            | .Fr t' => some t'
            | _ => none).map (·, s)) →
          ((View.of registry (instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx)
            ++ readCtx l.ctx) (cert.withNodes l.ctx)).premises
              (AttackerRules.kuApplyLawful Sig f) nd).filterMap g = [] := by
        intro g hg
        rw [List.filterMap_congr (fun F _ => hg F), ← List.map_filterMap,
          kuApply_premises_not_fr f _ nd (fun F => by cases F <;> rfl), List.map_nil]
      rw [key _ (fun F => by cases F <;> rfl)] at hce
      simp at hce
    · have hc := leafCloses_of_twoRules_slot (registry := registry)
        (Ctx.mem_expand_of_mem hR rfl) hR' hne
      rw [hlc] at hc
      cases hc
  · -- no two steps generate one fresh name at one slot
    have hc := two_le_count_of_unorderedPairs hp
    obtain ⟨⟨s', R', nd⟩, -, hce⟩ := two_le_count_of_flatMap (fun e _ y hy => by
      obtain ⟨s'', R'', nd'⟩ := e
      dsimp only at hy
      split at hy
      · cases hy
      · obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hy
        cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hF
        rw [← hF]) hnd hc
    dsimp only at hce
    split at hce
    · simp at hce
    · rename_i hR''
      simp only [ne_eq, Decidable.not_not] at hR''
      subst hR''
      have h₂ := Nat.le_trans hce (Nat.le_trans List.count_le_length
        (List.length_filterMap_le _ _))
      simp [View.conclusions, AttackerRules.fr] at h₂

/-! ## A fresh name two steps take, the leaf read as it is

The check fails a leaf where steps of two classes take one fresh name (`Failure.freshTwice n s t`,
`s ≠ t`).  The search identifies the two steps by `freshUnique` (`collisionMoves`, from
`pendingFresh`), which the checker reads off the consumption constraints whose pattern is the
name (`sameNonce`, syntactic under a structural carrier); a premise recorded under a
metavariable that the definitions define as another the search restates first (`splitEq`),
which it takes where the case `?a ≠ ?b` closes, under the open-comparison gate.  So where the
search has no move, the leaf records the name at both slots, as it resolves
(`frPremise_of_resolved`), and `freshUnique` would add their equality, which it lacks; unless a
premise is recorded under a pattern the search does not restate (`UnrestatedFresh`). -/

/-- A constraint other than a node, in front of a context, is in front of its expansion. -/
theorem readCtx_cons {ctx : Ctx Sig} {c : Constraint Sig} (hn : c.isNode = false)
    (he : Constraint.expandOne c = [c]) : readCtx (c :: ctx) = c :: readCtx ctx := by
  simp only [readCtx, Ctx.expand, List.any_cons, hn, Bool.false_or]
  by_cases h : ctx.any Constraint.isNode = true <;> simp [h, List.flatMap_cons, he]

/-- A negated equation adds no definition. -/
theorem ctxDefs_cons_neg (T : GTheory Sig) (ctx : Ctx Sig) (a b : Sig.GTermPattern) :
    ctxDefs T (.formula (.atom false (.mEq a b)) :: ctx) = ctxDefs T ctx := by
  simp [ctxDefs, ctxEqPairs]

/-- **A negated equation whose sides the definitions make one closes a context** by
`openContra`, under the open-comparison gate. -/
theorem openContra_of_negEq {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} (ho : registry.theory.openSubst = true)
    (hc : Constraint.formula (.atom false (.mEq a b)) ∈ ctx)
    (hab : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a =
      resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b) :
    openContra registry ctx = true := by
  have hneq : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  unfold openContra
  simp only [openCandidates, ho, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨.inr (List.ne_nil_of_mem hneq), ?_⟩
  unfold openContraWith
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨(a, b), hneq, by rw [hab]; simp [openEq]⟩

/-- **The restatement of a fresh premise along a renaming is a move the search takes**, under
the open-comparison gate, at a leaf the leaf test does not close: its case `?a ≠ ?b` closes, the
definitions making the two one, and its case `?a = ?b` restates the premise under `?b`, which the
leaf lacks. -/
theorem collisionCases_splitEq {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {a b : TermMetaId} {u : TimeMetaId}
    (ho : registry.theory.openSubst = true) (hopen : leafCloses registry ctx = false)
    (hab : a ≠ b) (hdef : defsSubst (ctxDefs registry.theory (readCtx ctx)) a = .metaVar b)
    (ha : Constraint.frPremise (.metaVar a) u ∈ readCtx ctx)
    (hb : Constraint.frPremise (.metaVar b) u ∉ readCtx ctx) :
    ∃ cases, collisionCases registry refs D next ctx (.splitEq a b) (readCtx ctx) =
      some cases := by
  have hres : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar a) =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar b) := by
    rw [resolveN_metaVar_step (ctxDefs_acyclic _ _), hdef]
  -- the case `?a ≠ ?b` closes
  have hneg : ∀ X : Ctx Sig, (∀ c ∈ readCtx ctx, c ∈ X) →
      ctxDefs registry.theory X = ctxDefs registry.theory (readCtx ctx) →
      Constraint.formula (.atom false (.mEq (.metaVar a) (.metaVar b))) ∈ X →
      openContra registry X = true := fun X _ hX hc =>
    openContra_of_negEq ho hc (by rw [hX]; exact hres)
  have hcloses : leafCloses registry
      ([Constraint.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ++ ctx) = true := by
    refine leafCloses_of_closer (.inl ?_)
    rw [List.singleton_append, readCtx_cons rfl rfl]
    exact hneg _ (fun c hc => List.mem_cons_of_mem _ hc) (ctxDefs_cons_neg _ _ _ _)
      List.mem_cons_self
  have hc : checkReductionFrom registry refs next ctx (.splitEq a b) =
      some [next.case (Constraint.eqTerm (.metaVar a) (.metaVar b) ::
          ctx.expand.filterMap (copyWith a b)) ctx,
        next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx] := by
    simp [checkReductionFrom, checkSplitEqReduction, hab]
  -- each case progresses: the restated premise, and the negated equation the leaf lacks
  have hprog : ∀ c ∈ [next.case (Constraint.eqTerm (.metaVar a) (.metaVar b) ::
        ctx.expand.filterMap (copyWith a b)) ctx,
      next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx],
      progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rcases List.mem_cons.mp hcm with rfl | hcm
    · refine progresses_of_mem (k := Constraint.frPremise (.metaVar b) u) ?_ rfl hb
      refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, ha, ?_⟩)
      simp [copyWith, metaSubst1]
    · rw [List.mem_singleton.mp hcm]
      refine progresses_single rfl fun hin => ?_
      have := leafCloses_of_closer (registry := registry) (ctx := ctx)
        (.inl (hneg _ (fun _ h => h) rfl hin))
      rw [hopen] at this
      cases this
  have hcl' : leafCloses registry
      (next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx).2 = true :=
    hcloses
  unfold collisionCases
  simp only [hc, hcl', prunedCasesR, checkReductionFromR, Option.map_some, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

/-- Two members of a list, that are two, are a pair of `slotPairs`, in one order or the other. -/
theorem mem_slotPairs_of_ne {x y : TimeMetaId} :
    ∀ {L : List TimeMetaId}, x ∈ L → y ∈ L → x ≠ y → (x, y) ∈ slotPairs L ∨ (y, x) ∈ slotPairs L
  | [], hx, _, _ => by cases hx
  | z :: L, hx, hy, hne => by
      rw [slotPairs, List.mem_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl (.inl (List.mem_map.mpr ⟨y,
          (List.mem_cons.mp hy).resolve_left fun h => hne h.symm, rfl⟩))
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inr (.inl (List.mem_map.mpr ⟨x, hx', rfl⟩))
      rcases mem_slotPairs_of_ne hx' hy' hne with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- **Two slots of two classes that consume one fresh name, as recorded, give a move**: the
checker's `freshUnique` adds the equality of every two of the slots that consume it, which the
leaf lacks for these two. -/
theorem collisionCases_freshUnique {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Sig.GTermPattern} {s t : TimeMetaId}
    (hfr : registry.frFromFreshB = true)
    (h₁ : Constraint.frPremise r s ∈ readCtx ctx) (h₂ : Constraint.frPremise r t ∈ readCtx ctx)
    (hst : s ≠ t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry refs D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  unfold collisionCases
  simp only [prunedCasesR, checkReductionFromR, checkReductionFrom, checkFreshUniqueReduction,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hE : (RegistryEvidence.ofChecks registry).frFromFresh = true := hfr
  generalize hL : List.filterMap _ ctx.expand = L
  have hsL : s ∈ L := hL ▸ List.mem_filterMap.mpr ⟨_, h₁, by simp [sameNonce]⟩
  have htL : t ∈ L := hL ▸ List.mem_filterMap.mpr ⟨_, h₂, by simp [sameNonce]⟩
  -- the pair of the two slots, in one order or the other
  obtain ⟨x, y, hxy, hxyp, hne⟩ : ∃ x y, (x, y) ∈ slotPairs L ∧
      ((x = s ∧ y = t) ∨ (x = t ∧ y = s)) ∧ x ≠ y := by
    rcases mem_slotPairs_of_ne hsL htL hst with h | h
    · exact ⟨s, t, h, .inl ⟨rfl, rfl⟩, hst⟩
    · exact ⟨t, s, h, .inr ⟨rfl, rfl⟩, fun h => hst h.symm⟩
  have hmem : (x, y) ∈ (slotPairs L).filter fun p => p.1 != p.2 :=
    List.mem_filter.mpr ⟨hxy, by simpa using hne⟩
  have hnil : ((slotPairs L).filter fun p => p.1 != p.2).isEmpty = false := by
    cases h : (slotPairs L).filter fun p => p.1 != p.2 with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  have hprog : ∀ c ∈ [next.case (((slotPairs L).filter fun p => p.1 != p.2).map
      fun p => Constraint.eqIdx p.1 p.2) ctx], progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rw [List.mem_singleton.mp hcm]
    refine progresses_of_mem (k := Constraint.eqIdx x y)
      (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩) (isNode_eqIdx x y) fun hin => hcls ?_
    have := classRep_eq_of_eqIdx hin
    rcases hxyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
  simp only [hE, hnil, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

/-- **The group of a fresh name the search finds pending**: two consumptions of one name, after
the definitions, at two slots the leaf does not equate as recorded, with every consumption of
it. -/
theorem mem_pendingFresh {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {p₁ p₂ : Sig.GTermPattern}
    {s t : TimeMetaId} (h₁ : Constraint.frPremise p₁ s ∈ readCtx ctx)
    (h₂ : Constraint.frPremise p₂ t ∈ readCtx ctx)
    (hr : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁ =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₂) (hst : s ≠ t)
    (hts : Constraint.formula (.atom true (.tEq s t)) ∉ readCtx ctx)
    (hts' : Constraint.formula (.atom true (.tEq t s)) ∉ readCtx ctx) :
    ∃ members, (resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁, members) ∈
        pendingFresh registry (readCtx ctx) ∧
      ∀ p u, Constraint.frPremise p u ∈ readCtx ctx →
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p =
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁ → (p, u) ∈ members := by
  have hf₁ : (p₁, s) ∈ frPremiseList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, h₁, rfl⟩
  have hf₂ : (p₂, t) ∈ frPremiseList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, h₂, rfl⟩
  have hlen : ¬(frPremiseList (readCtx ctx)).length < 2 := by
    intro hl
    match hL : frPremiseList (readCtx ctx), hl with
    | [], _ => rw [hL] at hf₁; cases hf₁
    | [x], _ =>
        rw [hL, List.mem_singleton] at hf₁ hf₂
        exact hst (Prod.mk.inj (hf₁.trans hf₂.symm)).2
  unfold pendingFresh
  simp only [readCtx_idem, hlen, ↓reduceIte]
  refine ⟨?members, ?hmem, ?hall⟩
  case hmem =>
    refine List.mem_filterMap.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨_, hf₁, rfl⟩, rfl⟩), ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hc
      refine (hc (List.any_eq_true.mpr ⟨(p₁, s), List.mem_map.mpr ⟨(_, p₁, s),
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hf₁, rfl⟩, beq_iff_eq.mpr rfl⟩, rfl⟩,
        List.any_eq_true.mpr ⟨(p₂, t), List.mem_map.mpr ⟨(_, p₂, t),
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hf₂, rfl⟩, beq_iff_eq.mpr hr.symm⟩, rfl⟩,
          ?_⟩⟩)).elim
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq]
      refine ⟨⟨hst, Bool.eq_false_iff.mpr fun h => ?_⟩, Bool.eq_false_iff.mpr fun h => ?_⟩
      · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hts hx
        · cases h
      · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hts' hx
        · cases h
  case hall =>
    intro p u hp hpr
    exact List.mem_map.mpr ⟨(_, p, u), List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hp, rfl⟩, rfl⟩, by simp [hpr]⟩, rfl⟩

/-- **The collision moves of a pending fresh name**, under a structural carrier: its
`freshUnique`, and the restatement of each of its consumptions recorded under a metavariable
that the definitions define as another, where the leaf lacks it. -/
theorem mem_collisionMoves_of_pendingFresh {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {sub : Bool} (hs : registry.theory.constructorStructural = true)
    {r : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (r, members) ∈ pendingFresh registry (readCtx ctx)) :
    Reduction.freshUnique r ∈ collisionMoves registry ctx next sub ∧
      ∀ a b u, ((.metaVar a : Sig.GTermPattern), u) ∈ members →
        defsSubst (ctxDefs registry.theory (readCtx ctx)) a = .metaVar b → a ≠ b →
        Constraint.frPremise (.metaVar b) u ∉ readCtx ctx →
        Reduction.splitEq a b ∈ collisionMoves registry ctx next sub := by
  constructor
  · unfold collisionMoves
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩)))))
    simp [hs]
  · intro a b u hm hb hab hnb
    unfold collisionMoves
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩)))))
    simp only [hs, ↓reduceIte, List.mem_append, List.mem_map, List.mem_eraseDups,
      List.mem_filterMap]
    refine .inl ⟨(a, b), ⟨_, hm, ?_⟩, rfl⟩
    simpa [hb, hab] using hnb

/-- **A consumption of the fresh name `n` that the search does not restate**: a premise `Fr p`
the leaf records, `p` resolving to `n`, where `p` is not `n` and is no metavariable that the
leaf's definitions define as another metavariable (`splitEq` restates only along those). -/
def UnrestatedFresh (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Sig.GTermPattern) :
    Prop :=
  ∃ p u, Constraint.frPremise p u ∈ readCtx ctx ∧
    resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = n ∧ p ≠ n ∧
    ∀ a, p = .metaVar a → ∀ b, defsSubst (ctxDefs registry.theory (readCtx ctx)) a ≠ .metaVar b

/-- **Where the search has no move, a pending fresh name is recorded as it resolves**, at each
slot that consumes it: a consumption recorded under a metavariable the definitions define as
another is restated under that one (`splitEq`, which the search would take otherwise), down to
the name; unless one is recorded under a pattern the search does not restate. -/
theorem frPremise_of_resolved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    (hs : registry.theory.constructorStructural = true) (ho : registry.theory.openSubst = true)
    (hopen : leafCloses registry l.ctx = false)
    (hm : acceptedMoves registry refs D l.ctx l.memo l.next = [])
    {n : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (n, members) ∈ pendingFresh registry (readCtx l.ctx))
    (hmem : ∀ p u, Constraint.frPremise p u ∈ readCtx l.ctx →
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n → (p, u) ∈ members)
    (hun : ¬UnrestatedFresh registry l.ctx n) :
    ∀ (k : Nat) (p : Sig.GTermPattern) (u : TimeMetaId),
      Constraint.frPremise p u ∈ readCtx l.ctx →
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n →
      substIter (defsSubst (ctxDefs registry.theory (readCtx l.ctx))) k p = n →
      Constraint.frPremise n u ∈ readCtx l.ctx := by
  intro k
  induction k with
  | zero =>
      intro p u hfp _ hk
      rw [← hk]
      exact hfp
  | succ k ih =>
      intro p u hfp hres hk
      by_cases hpn : p = n
      · rw [← hpn]; exact hfp
      cases p with
      | metaVar a =>
          cases hσ : defsSubst (ctxDefs registry.theory (readCtx l.ctx)) a with
          | metaVar b =>
              by_cases hab : a = b
              · -- an undefined metavariable resolves to itself
                subst hab
                have hfix := substIter_of_fixed (σ := defsSubst (ctxDefs registry.theory
                  (readCtx l.ctx))) (p := .metaVar a) (j := 0) (by simp [substIter, hσ])
                  (k + 1) (Nat.zero_le _)
                exact absurd (hk.symm.trans hfix) (Ne.symm hpn)
              · -- the restatement under `?b` is there: else the search would take it
                have hb : Constraint.frPremise (.metaVar b) u ∈ readCtx l.ctx := by
                  refine Classical.byContradiction fun hb => ?_
                  have hsplit := (mem_collisionMoves_of_pendingFresh (next := l.next)
                    (sub := D.eagerSubstitution) hs hp).2 a b u (hmem _ _ hfp hres) hσ hab hb
                  obtain ⟨cs, hc⟩ := collisionCases_splitEq (refs := refs) (D := D)
                    (next := l.next) ho hopen hab hσ hfp hb
                  exact acceptedMoves_ne_nil_of_collision hsplit hc hm
                refine ih _ u hb ?_ ?_
                · rw [← hres, resolveN_metaVar_step (ctxDefs_acyclic _ _) a, hσ]
                · rw [← hk]
                  simp [substIter, hσ]
          | _ =>
              exact absurd ⟨_, u, hfp, hres, hpn, fun a' ha' b' => by
                cases ha'; rw [hσ]; nofun⟩ hun
      | _ => exact absurd ⟨_, u, hfp, hres, hpn, fun a' ha' => by cases ha'⟩ hun

/-- **Two steps of the check that take one fresh name are of two classes**: the check keeps one
step for each class (`View.distinctSteps_spec`), and the two entries are of two of them. -/
theorem freshTwice_classes {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {cert : Certificate Sig} {next : Supply}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (h : firstFailure registry D lemmas ctx cert next = some (.freshTwice n s t)) (hst : s ≠ t) :
    classRep (slotClasses (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
        readCtx ctx)) s.val ≠
      classRep (slotClasses (instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++
        readCtx ctx)) t.val := by
  have h := supplyFailure_of_firstFailure h rfl
  unfold supplyFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, hf⟩ | ⟨-, h⟩
  · cases hf
  obtain ⟨⟨⟨x, s₁⟩, ⟨y, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  simp only [Option.some.injEq, Failure.freshTwice.injEq] at hcf
  obtain ⟨-, rfl, rfl⟩ := hcf
  obtain ⟨-, -, hcl⟩ := View.distinctSteps_spec (registry := registry)
    (ctx := instanceEquations registry (readCtx ctx) (cert.withNodes ctx) ++ readCtx ctx)
    (cert := cert.withNodes ctx)
  -- an entry of either list is at the slot of a step the check keeps
  have hslot : ∀ z u, (z, u) ∈ (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).taken ∨
      (z, u) ∈ (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).distinctSteps.flatMap
        (fun x => match x with
          | (s, R, n) => if R ≠ AttackerRules.fr Sig then [] else
              ((View.of registry (instanceEquations registry (readCtx ctx)
                (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).conclusions R n).filterMap
                fun F => match F with
                  | .Fr t => some (t, s)
                  | _ => none) →
      ∃ e ∈ (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).distinctSteps, e.1 = u := by
    intro z u hzu
    rcases hzu with hzu | hzu
    · unfold View.taken at hzu
      obtain ⟨⟨s', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
      obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hz
      cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
      exact ⟨_, he, hF.2⟩
    · obtain ⟨⟨s', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
      dsimp only at hz
      split at hz
      · cases hz
      · obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hz
        cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
        exact ⟨_, he, hF.2⟩
  have hboth : ∃ e₁ ∈ (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).distinctSteps, e₁.1 = s₁ ∧
      ∃ e₂ ∈ (View.of registry (instanceEquations registry (readCtx ctx)
        (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).distinctSteps, e₂.1 = s₂ := by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨e₁, he₁, rfl⟩ := hslot _ _ (.inl h₁)
      obtain ⟨e₂, he₂, rfl⟩ := hslot _ _ (.inl h₂)
      exact ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩
    · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
      obtain ⟨e₁, he₁, rfl⟩ := hslot _ _ (.inr h₁)
      obtain ⟨e₂, he₂, rfl⟩ := hslot _ _ (.inr h₂)
      exact ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩
  obtain ⟨e₁, he₁, rfl, e₂, he₂, rfl⟩ := hboth
  intro hcls
  exact hst (congrArg (·.1) (List.inj_on_of_nodup_map hcl he₁ he₂ hcls))

/-- **A node that takes the fresh name `n` at `#s`**, after the leaf's definitions. -/
def TakesAt (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Sig.GTermPattern)
    (s : TimeMetaId) : Prop :=
  ∃ ns, Constraint.node s ns ∈ ctx ∧
    n ∈ ns.freshTaken.map (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1))

/-- **A fresh name that nodes of two classes take has a move**, under a structural carrier with
the open-comparison gate, where the leaf records no consumption of it under a pattern the search
does not restate: the leaf then records the name, as it resolves, at both slots
(`frPremise_of_resolved`), and the search takes `freshUnique` on it
(`collisionCases_freshUnique`). -/
theorem hasMove_of_freshTwice {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : registry.theory.constructorStructural = true) (hfr : registry.frFromFreshB = true)
    (ho : registry.theory.openSubst = true) (hopen : leafCloses registry l.ctx = false)
    (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.freshTwice n s t))
    (hst : s ≠ t) (hns : TakesAt registry l.ctx n s) (hnt : TakesAt registry l.ctx n t)
    (hun : ¬UnrestatedFresh registry l.ctx n) : HasMove registry refs D l := by
  intro hm
  have hread := instanceEquations_eq_nil hm hcert (cert := cert)
  have hcls := freshTwice_classes hff hst
  rw [hread, List.nil_append] at hcls
  -- the consumptions the two nodes record
  have hcons : ∀ u, TakesAt registry l.ctx n u → ∃ p, Constraint.frPremise p u ∈ readCtx l.ctx ∧
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n := by
    rintro u ⟨nu, hnu, hn⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    refine ⟨p, mem_readCtx_of_record hnu ?_, rfl⟩
    obtain ⟨F, hF, hFp⟩ := List.mem_filterMap.mp hp
    cases F <;> simp only [Option.some.injEq, reduceCtorEq] at hFp
    subst hFp
    refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨_, List.mem_map.mpr ⟨_, hF, rfl⟩, ?_⟩))
    simp [Node.recordPremise, GFactPattern.subst]
  obtain ⟨ps, hps, hrs⟩ := hcons s hns
  obtain ⟨pt, hpt, hrt⟩ := hcons t hnt
  -- the two slots are apart, so the name is pending
  have hapart : ∀ x y, Constraint.formula (.atom true (.tEq x y)) ∈ readCtx l.ctx →
      classRep (slotClasses (readCtx l.ctx)) x.val =
        classRep (slotClasses (readCtx l.ctx)) y.val := fun _ _ h => classRep_eq_of_tEq h
  obtain ⟨members, hp, hmem⟩ := mem_pendingFresh (registry := registry) hps hpt
    (hrs.trans hrt.symm) hst (fun h => hcls (hapart _ _ h))
    (fun h => hcls (hapart _ _ h).symm)
  rw [hrs] at hp hmem
  -- the leaf records the name, as it resolves, at both slots
  have hfix := frPremise_of_resolved hs ho hopen hm hp hmem hun
    (ctxDefs registry.theory (readCtx l.ctx)).length
  have hs' := hfix ps s hps hrs
    (by rw [← resolveN_eq_substIter_length (ctxDefs_acyclic _ _)]; exact hrs)
  have ht' := hfix pt t hpt hrt
    (by rw [← resolveN_eq_substIter_length (ctxDefs_acyclic _ _)]; exact hrt)
  obtain ⟨cs, hc⟩ := collisionCases_freshUnique (refs := refs) (D := D) (next := l.next) hfr
    hs' ht' hst hcls
  exact acceptedMoves_ne_nil_of_collision
    (mem_collisionMoves_of_pendingFresh (next := l.next) (sub := D.eagerSubstitution) hs hp).1
    hc hm

/-- **The step at `#s` is one of `fr`**, which generates a fresh name: the leaf records the rule
`fr` at `#s`. -/
def FrStepAt (ctx : Ctx Sig) (s : TimeMetaId) : Prop :=
  Constraint.ruleAt (AttackerRules.fr Sig) s ∈ readCtx ctx

/-- **A fresh name the check finds taken is taken by a node**, where the leaf's loose steps are
constructions (`LooseSteps`) and the search has no move: a construction takes no fresh name, so
the step that takes it has a node of its rule at its slot, whose instance is the one the check
reads (`View.instance_of_node`). -/
theorem takesAt_of_taken {registry : GRuleRegistry Sig} {l : OpenLeaf Sig}
    {cert : Certificate Sig} (hls : LooseSteps l.ctx) (hcert : cert.nodes = [])
    {x : Sig.GTermPattern} {u : TimeMetaId}
    (h : (x, u) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).taken) :
    TakesAt registry l.ctx x u := by
  unfold View.taken at h
  obtain ⟨⟨u', R, nd⟩, he, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨F, hF, hFx⟩ := List.mem_filterMap.mp hx
  cases F with
  | Fr p =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hFx
      obtain ⟨rfl, rfl⟩ := hFx
      obtain ⟨hdist, -, -⟩ := View.distinctSteps_spec (registry := registry)
        (ctx := readCtx l.ctx) (cert := cert.withNodes l.ctx)
      obtain ⟨r, hst⟩ := hdist _ he
      dsimp only at hst
      have hR := (View.mem_steps hst).2
      by_cases hl : Constraint.ruleAt R u' ∈ l.ctx
      · -- a construction takes no fresh name
        obtain ⟨f, rfl⟩ := hls R u' hl
        have hp : p ∈ ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).premises
            (AttackerRules.kuApplyLawful Sig f) nd).filterMap fun F => match F with
              | .Fr t => some t
              | _ => none := List.mem_filterMap.mpr ⟨_, hF, rfl⟩
        rw [kuApply_premises_not_fr f _ nd (fun F => rfl)] at hp
        cases hp
      · obtain ⟨nn, hnn, hnr⟩ := node_of_ruleAt hR hl
        obtain ⟨nn', hnn', rfl, hnr'⟩ := View.instance_of_node hcert hst ⟨nn, hnn, hnr⟩
        subst hnr'
        refine ⟨nn', hnn', ?_⟩
        rw [← freshTaken_of_node (g := fun F => match F with
          | .Fr t => some t
          | _ => none) (fun F => by cases F <;> rfl)]
        exact List.mem_filterMap.mpr ⟨_, hF, rfl⟩
  | _ => simp at hFx

/-- **A fresh name the check finds two steps taking, or generating, where the leaf's loose steps
are constructions**: where the search has no move, two nodes take it (`TakesAt`), unless steps of
`fr` at both slots generate it. -/
theorem takesAt_of_freshTwice {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId} (hls : LooseSteps l.ctx)
    (hcert : cert.nodes = []) (hm : acceptedMoves registry refs D l.ctx l.memo l.next = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.freshTwice n s t))
    (hgen : ¬(FrStepAt l.ctx s ∧ FrStepAt l.ctx t)) :
    TakesAt registry l.ctx n s ∧ TakesAt registry l.ctx n t := by
  have hread := instanceEquations_eq_nil hm hcert (cert := cert)
  have h := supplyFailure_of_firstFailure hff rfl
  rw [hread, List.nil_append] at h
  unfold supplyFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨_, -, hf⟩ | ⟨-, h⟩
  · cases hf
  obtain ⟨⟨⟨x, s₁⟩, ⟨y, s₂⟩⟩, hp, hcf⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hcf
  split at hcf
  swap
  · cases hcf
  rename_i hxy
  simp only [Option.some.injEq, Failure.freshTwice.injEq] at hcf
  obtain ⟨rfl, rfl, rfl⟩ := hcf
  simp only [beq_iff_eq] at hxy
  subst hxy
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    exact ⟨takesAt_of_taken hls hcert h₁, takesAt_of_taken hls hcert h₂⟩
  · -- steps of `fr` generate it at both slots
    obtain ⟨h₁, h₂⟩ := unorderedPairs_mem hp
    obtain ⟨hdist, -, -⟩ := View.distinctSteps_spec (registry := registry)
      (ctx := readCtx l.ctx) (cert := cert.withNodes l.ctx)
    have hfr : ∀ z u, (z, u) ∈ (View.of registry (readCtx l.ctx)
        (cert.withNodes l.ctx)).distinctSteps.flatMap (fun x => match x with
          | (s, R, n) => if R ≠ AttackerRules.fr Sig then [] else
              ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).conclusions R n).filterMap
                fun F => match F with
                  | .Fr t => some (t, s)
                  | _ => none) → FrStepAt l.ctx u := by
      intro z u hzu
      obtain ⟨⟨u', R, nd⟩, he, hz⟩ := List.mem_flatMap.mp hzu
      dsimp only at hz
      split at hz
      · cases hz
      · rename_i hR
        simp only [ne_eq, Decidable.not_not] at hR
        subst hR
        obtain ⟨F, -, hF⟩ := List.mem_filterMap.mp hz
        cases F <;> simp only [Option.some.injEq, reduceCtorEq, Prod.mk.injEq] at hF
        obtain ⟨-, rfl⟩ := hF
        obtain ⟨r, hst⟩ := hdist _ he
        dsimp only at hst
        exact (View.mem_steps hst).2
    exact absurd ⟨hfr _ _ h₁, hfr _ _ h₂⟩ hgen

/-- **A step the check reads at a slot without a node of its rule is a construction**, where the
leaf's loose steps are constructions (`LooseSteps`): the leaf records its rule there loosely. -/
theorem construction_of_step {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {r : Nat} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    {n : Option (SolvedForm.Node Sig)} (hls : LooseSteps ctx)
    (hst : (r, R, s, n) ∈ (View.of registry (instanceEquations registry (readCtx ctx)
      (cert.withNodes ctx) ++ readCtx ctx) (cert.withNodes ctx)).steps)
    (hno : ∀ n, Constraint.node s n ∈ ctx → n.rule ≠ R) :
    ∃ f, R = AttackerRules.kuApplyLawful Sig f := by
  have hR := (List.mem_append.mp (View.mem_steps hst).2).resolve_left
    ((noRule_instanceEquations _ _ _).not_mem _ _)
  by_cases hl : Constraint.ruleAt R s ∈ ctx
  · exact hls R s hl
  · obtain ⟨nn, hnn, hnr⟩ := node_of_ruleAt hR hl
    exact absurd hnr (hno nn hnn)

/-! ## Two rules at one class of slots, one recorded loosely

A step recorded loosely is a source case's construction, at whose slot the leaf observes the `KU`
it logs (`SearchReachable.looseSteps`).  Where such a step and a step of another rule are one
class of slots, the instance moves propose `instanceEq` on the two, where it adds an equation the
leaf does not equate, and else the origin of the step recorded loosely (`looseRuleMove?`):
`solveAction` there, each case of which puts a node at its slot, which the leaf lacks.  The
checker accepts it with those cases where the criteria's data has no source table. -/

/-- A slot at which the context records a rule has a first rule. -/
theorem ruleAtSlot?_isSome {ctx : Ctx Sig} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    (h : Constraint.ruleAt R s ∈ ctx) : ∃ R₀, ruleAtSlot? ctx s = some R₀ := by
  cases hh : ruleAtSlot? ctx s with
  | some R₀ => exact ⟨R₀, rfl⟩
  | none =>
      unfold ruleAtSlot? at hh
      rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at hh
      have := hh _ h
      simp at this

/-- **The first rule an open leaf records at a slot is every rule it records there**: two rules
at one slot close it. -/
theorem ruleAtSlot?_of_open {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {R : GLawfulProtocolRule Sig} {s : TimeMetaId} (hlc : leafCloses registry ctx = false)
    (h : Constraint.ruleAt R s ∈ readCtx ctx) : ruleAtSlot? (readCtx ctx) s = some R := by
  obtain ⟨R₀, h₀⟩ := ruleAtSlot?_isSome h
  rw [h₀]
  by_contra hne
  have := leafCloses_of_twoRules_slot (registry := registry) h (ruleAtSlot?_mem h₀)
    (fun e => hne (by rw [e]))
  rw [hlc] at this
  cases this

/-- **Every origin of an action at a slot without a node progresses**: it puts a node there. -/
theorem actionOriginBranches_progress {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {A : GActionPattern Sig} {u : TimeMetaId}
    (hu : nodesAt ctx u = []) :
    ∀ c ∈ actionOriginBranches registry next ctx A u, progresses ctx [c] (readCtx ctx) = true := by
  intro c hc
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨un, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    refine progresses_of_node (k := .node u
      (Node.ofSubst lr (un.1.toSubstOffset (max (metaCeil A.metas) next.term)))) ?_ rfl ?_
    · simp [withExploit, unifiedRuleBody, matchedRuleBody]
    · intro h
      have := mem_nodesAt_of_mem h
      rw [hu] at this
      cases this

/-- **The origin of an action at a slot without a node is accepted**, where the criteria's data
has no source table: each of its cases puts a node at the slot. -/
theorem acceptR_solveAction_of_noNode {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {u : TimeMetaId} {A : GActionPattern Sig} (hD : D.table = [])
    (hu : nodesAt ctx u = []) (hA : Constraint.observed A u ∈ readCtx ctx) :
    (acceptR registry refs D next ctx (readCtx ctx) (.solveAction u A)).isSome = true := by
  have hc : checkReductionFromR registry refs D next ctx (.solveAction u A) =
      some (actionOriginBranches registry next ctx A u) := by
    have hA' : Constraint.observed A u ∈ ctx.expand := hA
    simp [checkReductionFromR, hD, tableSolveActionCases?, checkSolveActionReduction, hA', hu]
  refine acceptR_isSome (cases := (actionOriginBranches registry next ctx A u).filter
    (!prunedCase registry ·.2)) (by simp [prunedCasesR, hc]) ?_
  exact progresses_filter (actionOriginBranches_progress hu) _

/-- **`instanceEq` that the instance moves propose is accepted**, where every equation of the
leaf is equated: the equation it adds that the leaf does not equate is no equation of the leaf. -/
theorem acceptR_instanceEqMove {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {s t : TimeMetaId} {r : Reduction Sig}
    (hst : (s, t) ∈ identifiedInstances (readCtx ctx))
    (hr : instanceEqMove? registry (readCtx ctx) (ctxDefs registry.theory (readCtx ctx)) s t =
      some r)
    (heq : ∀ a b, Constraint.eqTerm a b ∈ readCtx ctx →
      equated registry (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = true) :
    (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true := by
  unfold instanceEqMove? at hr
  simp only [readCtx_readCtx] at hr
  split at hr
  · rename_i R hR
    split at hr
    · rename_i hany
      cases hr
      obtain ⟨⟨a, b⟩, hab, hne⟩ := List.any_eq_true.mp hany
      have hcls := sameClass_of_mem_identifiedInstances hst
      rw [readCtx_readCtx] at hcls
      simp only [readCtx, slotClasses_expand] at hcls
      have hcond : (decide (s = t) ||
          classRep (slotClasses ctx) s.val == classRep (slotClasses ctx) t.val) = true := by
        rcases hcls with h | h <;> simp [h]
      have hc : checkReductionFromR registry refs D next ctx (.instanceEq s t) =
          some [next.case ((Checker.instanceEquations registry R ctx.expand s t).map
            fun e => Constraint.eqTerm e.1 e.2) ctx] := by
        simp only [checkReductionFromR, checkReductionFrom, checkInstanceEqReduction, hcond,
          ↓reduceIte]
        simp only [readCtx] at hR
        rw [hR]
      refine acceptR_of_single hc (progresses_of_mem (k := Constraint.eqTerm a b)
        (List.mem_map.mpr ⟨(a, b), hab, rfl⟩) rfl fun hin => ?_)
      have := heq a b hin
      simp [this] at hne
    · cases hr
  · cases hr

/-- `looseRuleMove?` proposes the origin of an action the leaf observes at a slot without a
node. -/
theorem looseRuleMove?_spec {ctx : Ctx Sig} {s t : TimeMetaId} {r : Reduction Sig}
    (h : looseRuleMove? ctx s t = some r) :
    ∃ u A, r = .solveAction u A ∧ nodesAt ctx u = [] ∧
      Constraint.observed A u ∈ readCtx ctx := by
  unfold looseRuleMove? at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some h
      split at hu
      · rename_i hemp
        obtain ⟨⟨A, v⟩, hAv, hAvr⟩ := List.exists_of_findSome?_eq_some hu
        dsimp only at hAvr
        split at hAvr
        · rename_i hv
          cases hAvr
          subst hv
          refine ⟨_, A, rfl, List.isEmpty_iff.mp hemp, ?_⟩
          obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hAv
          split at hcA
          · cases hcA
            exact hc
          · cases hcA
        · cases hAvr
      · cases hu
  · cases h

/-- **`looseRuleMove?` proposes a move at two slots with two rules, one without a node**, where
the leaf observes an action at the slot of every step it records loosely: the step there is
recorded loosely. -/
theorem looseRuleMove?_isSome {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {s t : TimeMetaId}
    {R R' : GLawfulProtocolRule Sig} (hlc : leafCloses registry ctx = false)
    (hobs : LooseObserved ctx) (hne : R ≠ R') (hRs : Constraint.ruleAt R s ∈ readCtx ctx)
    (hRt : Constraint.ruleAt R' t ∈ readCtx ctx) (hnp : nodesAt ctx s = [] ∨ nodesAt ctx t = []) :
    ∃ r, looseRuleMove? ctx s t = some r := by
  -- a slot without a node records its rule loosely, and observes an action
  have hact : ∀ {u} {Q : GLawfulProtocolRule Sig}, Constraint.ruleAt Q u ∈ readCtx ctx →
      nodesAt ctx u = [] → ∃ A, Constraint.observed A u ∈ readCtx ctx := by
    intro u Q hQ hu
    have hl : Constraint.ruleAt Q u ∈ ctx := by
      by_contra hl
      obtain ⟨n, hn, -⟩ := node_of_ruleAt hQ hl
      have := mem_nodesAt_of_mem hn
      rw [hu] at this
      cases this
    obtain ⟨A, hA⟩ := hobs Q u hl
    exact ⟨A, Ctx.mem_expand_of_mem hA rfl⟩
  have hfind : ∀ {u} {Q : GLawfulProtocolRule Sig}, Constraint.ruleAt Q u ∈ readCtx ctx →
      nodesAt ctx u = [] → ((observedList (readCtx ctx)).findSome? fun (A, v) =>
        if v = u then some (Reduction.solveAction u A) else none).isSome := by
    intro u Q hQ hu
    obtain ⟨A, hA⟩ := hact hQ hu
    have hAv : (A, u) ∈ observedList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, hA, rfl⟩
    rw [List.findSome?_isSome_iff]
    exact ⟨_, hAv, by simp⟩
  unfold looseRuleMove?
  dsimp only
  rw [ruleAtSlot?_of_open hlc hRs, ruleAtSlot?_of_open hlc hRt]
  simp only [hne, ↓reduceIte]
  rw [← Option.isSome_iff_exists, List.findSome?_isSome_iff]
  rcases hnp with hu | hu
  · exact ⟨s, List.mem_cons_self,
      by simp only [hu, List.isEmpty_nil, ↓reduceIte]; exact hfind hRs hu⟩
  · exact ⟨t, List.mem_cons_of_mem _ List.mem_cons_self,
      by simp only [hu, List.isEmpty_nil, ↓reduceIte]; exact hfind hRt hu⟩

/-- **A move of the instance moves the checker accepts, other than a restatement, is a move**. -/
theorem acceptedMoves_ne_nil_of_instanceEqMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hr : r ∈ instanceEqMoves registry ctx) (hs : ∀ a b, r ≠ .splitEq a b)
    (ha : (acceptR registry refs D next ctx (readCtx ctx) r).isSome = true) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hcs : ∃ cs, collisionCases registry refs D next ctx r (readCtx ctx) = some cs := by
    unfold acceptR at ha
    unfold collisionCases
    split
    · exact absurd rfl (hs _ _)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hp : prunedCasesR registry refs D next ctx r with
      | none => simp [hp] at ha
      | some cs =>
          rcases cs with _ | ⟨c, cs⟩
          · exact ⟨[], rfl⟩
          · by_cases hpr : progresses ctx (c :: cs) (readCtx ctx) = true
            · exact ⟨c :: cs, by simp [hpr]⟩
            · simp [hp, hpr] at ha
  obtain ⟨cs, hcs⟩ := hcs
  exact acceptedMoves_ne_nil_of_collision (mem_collisionMoves_of_instanceEqMoves hr _) hcs

/-- **Two rules at one class of slots, one without a node, have a move**, where the leaf observes
an action at the slot of every step it records loosely, every equation of the leaf is equated, and
the criteria's data has no source table: `instanceEq` on the two, where it adds an equation the
leaf does not equate, else the origin of the step without a node (`looseRuleMove?`).  Two nodes
have `nodeEq` (`hasMove_of_twoRuleNodes`). -/
theorem hasMove_of_twoRules_lt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {R R' : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hlc : leafCloses registry l.ctx = false)
    (hobs : LooseObserved l.ctx) (hD : D.table = [])
    (heq : ∀ a b, Constraint.eqTerm a b ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) a b = true)
    (hlt : s.val < t.val) (hne : R ≠ R') (hRs : Constraint.ruleAt R s ∈ readCtx l.ctx)
    (hRt : Constraint.ruleAt R' t ∈ readCtx l.ctx)
    (hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val) :
    HasMove registry refs D l := by
  have hpair : (s, t) ∈ identifiedInstances (readCtx l.ctx) := by
    refine mem_identifiedInstances (R := R) (R' := R') ?_ ?_ hlt ?_ <;>
      rw [readCtx_readCtx] <;> assumption
  -- the rule of a node at either slot is the slot's
  have hrule : ∀ {u} {Q : GLawfulProtocolRule Sig} {n : Checker.Node Sig},
      Constraint.ruleAt Q u ∈ readCtx l.ctx → Constraint.node u n ∈ l.ctx → n.rule = Q := by
    intro u Q n hQ hn
    by_contra hnq
    have := leafCloses_of_twoRules_slot (registry := registry) hQ
      (mem_readCtx_of_record hn List.mem_cons_self) (Ne.symm hnq)
    rw [hlc] at this
    cases this
  by_cases hnp : nodePairs l.ctx s t = []
  · have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    have hnp' : nodesAt l.ctx s = [] ∨ nodesAt l.ctx t = [] := by
      simp only [nodePairs, instancePairs, decide_eq_false hst, Bool.false_eq_true,
        ↓reduceIte, List.flatMap_eq_nil_iff, List.map_eq_nil_iff] at hnp
      cases hs : nodesAt l.ctx s with
      | nil => exact .inl rfl
      | cons n _ => exact .inr (hnp n (by rw [hs]; exact List.mem_cons_self))
    cases hie : instanceEqMove? registry (readCtx l.ctx) (ctxDefs registry.theory (readCtx l.ctx))
        s t with
    | some r =>
        have hmem : r ∈ instanceEqMoves registry l.ctx := by
          unfold instanceEqMoves
          dsimp only
          split
          · rename_i h; rw [h] at hpair; cases hpair
          · exact List.mem_filterMap.mpr ⟨(s, t), hpair, by simp [hnp, hie]⟩
        have hs : ∀ a b, r ≠ .splitEq a b := by
          unfold instanceEqMove? at hie
          dsimp only at hie
          split at hie
          · split at hie <;> cases hie
            exact fun _ _ => nofun
          · cases hie
        exact acceptedMoves_ne_nil_of_instanceEqMoves hmem hs (acceptR_instanceEqMove hpair hie heq)
    | none =>
        obtain ⟨r, hr⟩ := looseRuleMove?_isSome hlc hobs hne hRs hRt hnp'
        obtain ⟨u, A, rfl, hu, hA⟩ := looseRuleMove?_spec hr
        have hmem : Reduction.solveAction u A ∈ instanceEqMoves registry l.ctx := by
          unfold instanceEqMoves
          dsimp only
          split
          · rename_i h; rw [h] at hpair; cases hpair
          · exact List.mem_filterMap.mpr ⟨(s, t), hpair, by simp [hnp, hie, hr]⟩
        exact acceptedMoves_ne_nil_of_instanceEqMoves hmem (fun _ _ => nofun)
          (acceptR_solveAction_of_noNode hD hu hA)
  · -- nodes at both slots, of the slots' rules
    obtain ⟨⟨n, n'⟩, hp⟩ := List.exists_mem_of_ne_nil _ hnp
    have hst : s ≠ t := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    simp only [nodePairs, instancePairs, decide_eq_false hst, Bool.false_eq_true, ↓reduceIte,
      List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hp
    obtain ⟨x, hx, y, hy, rfl, rfl⟩ := hp
    have hx' : Constraint.node s x ∈ l.ctx := by
      obtain ⟨c, hc, hcx⟩ := List.mem_filterMap.mp hx
      split at hcx
      · split at hcx
        · cases hcx; rename_i h; subst h; exact hc
        · cases hcx
      · cases hcx
    have hy' : Constraint.node t y ∈ l.ctx := by
      obtain ⟨c, hc, hcy⟩ := List.mem_filterMap.mp hy
      split at hcy
      · split at hcy
        · cases hcy; rename_i h; subst h; exact hc
        · cases hcy
      · cases hcy
    have hxr := hrule hRs hx'
    have hyr := hrule hRt hy'
    subst hxr hyr
    exact hasMove_of_twoRuleNodes hlt hcls hx' hy' hRs hRt hne

/-! ## Two instances of a construction at one class of slots, both recorded loosely

A step recorded loosely has the instance the actions observed at its slot give
(`nodeByActions`): for a construction `ku_f`, the arguments of the first `KU (f(…))` there.
Two such steps of one class whose instances the check does not find equated log two `KU` that
differ after the definitions, which `instanceEq` equates (`ku_f` has one action pattern), and
the instance moves propose it, unless the two are equal modulo the theory only. -/

/-- **The instance the check reads at a step without a node of its rule** is the one the actions
observed at its slot give (`nodeByActions`), where the certificate has none of its own there. -/
theorem View.instance_of_loose {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} {r : Nat} {R : GLawfulProtocolRule Sig} {s : TimeMetaId}
    {a : SolvedForm.Node Sig} (hst : (r, R, s, some a) ∈ (View.of registry ctx cert).steps)
    (hno : ∀ n ∈ cert.nodes, ¬(n.slot = s ∧ n.rule = R)) : nodeByActions ctx R s = some a := by
  simp only [View.of, List.mem_map] at hst
  obtain ⟨⟨lr, u, c⟩, hi, he⟩ := hst
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl, rfl⟩ := he
  unfold View.instances at hi
  rw [List.mem_reverse] at hi
  refine (mem_foldl_append
      (P := fun y : GLawfulProtocolRule Sig × TimeMetaId × Option (SolvedForm.Node Sig) =>
        ∀ a, y.2.2 = some a → (∃ n ∈ cert.nodes, n.slot = y.2.1 ∧ n.rule = y.1) ∨
          nodeByActions ctx y.1 y.2.1 = some a) ?_ hi).elim (fun h => by cases h)
    (fun h => (h a rfl).resolve_left fun ⟨n, hn, hns, hnr⟩ => hno n hn ⟨hns, hnr⟩)
  intro acc ⟨lr, u⟩ _ y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact .inl hy
  · right
    intro a ha
    dsimp only at ha
    cases hk : (cert.nodes.filter fun n => n.slot == u && decide (n.rule = lr))[
        acc.countP fun (lr', s', _) => s' == u && decide (lr' = lr)]? with
    | some x =>
        left
        obtain ⟨hx, hxp⟩ := List.mem_filter.mp (List.mem_of_getElem? hk)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxp
        exact ⟨x, hx, hxp⟩
    | none =>
        rw [hk] at ha
        simp only [Option.orElse_none, nodeAt] at ha
        cases hf : cert.nodes.find? (fun n => n.slot == u && decide (n.rule = lr)) with
        | some x =>
            left
            have hxp := List.find?_some hf
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hxp
            exact ⟨x, List.mem_of_find?_eq_some hf, hxp⟩
        | none =>
            right
            rw [hf] at ha
            simpa using ha

/-- The pattern of the `KU` a construction `ku_f` logs: `f(?0, …, ?n-1)`. -/
def kuApplyTerm (f : Sig.FunSym) : Sig.GTermPattern :=
  .func f ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩)

/-- **The instance of a construction its actions give** is the match of its `KU` with a `KU`
observed at its slot. -/
theorem nodeByActions_kuApply {ctx : Ctx Sig} {f : Sig.FunSym} {s : TimeMetaId}
    {a : SolvedForm.Node Sig}
    (h : nodeByActions ctx (AttackerRules.kuApplyLawful Sig f) s = some a) :
    ∃ σ : Bindings Sig, Constraint.observed (.KU ((kuApplyTerm f).subst σ.toSubst)) s ∈ ctx ∧
      a = ⟨s, AttackerRules.kuApplyLawful Sig f,
        paramPatterns (AttackerRules.kuApplyLawful Sig f) σ.toSubst⟩ := by
  unfold nodeByActions at h
  have hacts : (AttackerRules.kuApplyLawful Sig f).rule.actions = [.KU (kuApplyTerm f)] := rfl
  rw [hacts] at h
  simp only [List.foldl_cons, List.foldl_nil, Option.bind_some] at h
  obtain ⟨σ, hσ, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
    obtain ⟨⟨A, v⟩, hAv, hm⟩ := List.exists_of_findSome?_eq_some hσ
    obtain ⟨hAv', hv⟩ := List.mem_filter.mp hAv
    simp only [beq_iff_eq] at hv
    subst hv
    have hA : GActionPattern.KU ((kuApplyTerm f).subst σ.toSubst) = A :=
      GActionPattern.matchActionPat_sound hm
    refine ⟨σ, ?_, rfl⟩
    simp only [observedList] at hAv'
    obtain ⟨c, hc, hcA⟩ := List.mem_filterMap.mp hAv'
    split at hcA
    · cases hcA
      rw [hA]
      exact hc
    · cases hcA
  · cases h

/-- **A `KU` no clash tells apart from its instances.** -/
theorem clashAction_KU_subst (T : GTheory Sig) (p : Sig.GTermPattern)
    (σ : TermMetaId → Sig.GTermPattern) : T.clashAction (.KU p) (.KU (p.subst σ)) = false := by
  cases h : T.clashAction (.KU p) (.KU (p.subst σ))
  · rfl
  · exfalso
    have := T.clashAction_sound h (fun m => (σ m).eval fun _ => .const "") (fun _ => .const "")
    apply this
    simp [GActionPattern.evalT, GActionPattern.eval, GTermPattern.eval_subst]

/-- **`instanceEq` on two constructions recorded loosely is proposed** where the `KU` the two
log are not equated: the checker's equations between their actions include those two. -/
theorem instanceEqMove?_of_ku {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {f : Sig.FunSym}
    {p q : TimeMetaId} {σp σq : Bindings Sig} (hlc : leafCloses registry ctx = false)
    (hR : Constraint.ruleAt (AttackerRules.kuApplyLawful Sig f) p ∈ readCtx ctx) (hpq : p ≠ q)
    (hp : Constraint.observed (.KU ((kuApplyTerm f).subst σp.toSubst)) p ∈ readCtx ctx)
    (hq : Constraint.observed (.KU ((kuApplyTerm f).subst σq.toSubst)) q ∈ readCtx ctx)
    (hne : equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) ((kuApplyTerm f).subst σp.toSubst)
      ((kuApplyTerm f).subst σq.toSubst) = false) :
    ∃ r, instanceEqMove? registry (readCtx ctx) (ctxDefs registry.theory (readCtx ctx)) p q =
      some r := by
  have hacts : (AttackerRules.kuApplyLawful Sig f).rule.actions = [.KU (kuApplyTerm f)] := rfl
  -- the two `KU` are different, since their sides are not equated
  have hdiff : (kuApplyTerm f).subst σp.toSubst ≠ (kuApplyTerm f).subst σq.toSubst := by
    intro h
    rw [h, equated_self] at hne
    cases hne
  have hmem : ((kuApplyTerm f).subst σp.toSubst, (kuApplyTerm f).subst σq.toSubst) ∈
      Checker.instanceEquations registry (AttackerRules.kuApplyLawful Sig f) (readCtx ctx) p q := by
    unfold Checker.instanceEquations
    refine List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨List.mem_append_left _
      (List.mem_append_right _ ?_), by simpa using hdiff⟩)
    unfold instanceActionEquations
    refine List.mem_flatMap.mpr ⟨(.KU ((kuApplyTerm f).subst σp.toSubst),
      .KU ((kuApplyTerm f).subst σq.toSubst)), ?_, ?_⟩
    · simp only [instancePairs, decide_eq_false hpq, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_flatMap.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hp, by simp [Constraint.observed]⟩,
        List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hq, by simp [Constraint.observed]⟩, rfl⟩⟩
    · rw [hacts]
      simp [onePattern, clashAction_KU_subst, hdiff, actionArgEquations]
  unfold instanceEqMove?
  simp only [readCtx_readCtx, ruleAtSlot?_of_open hlc hR, Option.orElse_some]
  split
  · exact ⟨_, rfl⟩
  · rename_i hno
    exact (hno (List.any_eq_true.mpr ⟨_, hmem, by simp [hne]⟩)).elim

/-- **Two `KU` the leaf observes at `#s` and at `#t` that differ only modulo the theory**: the
leaf's definitions resolve them to two terms that differ, and that `equated` reads as one all the
same, which only the carrier's comparison of open terms does (`openEq`, where its gate is open),
so that one of them is not in normal form.  Where the check does not find two instances of a
construction recorded loosely equated and the search has no move, the `KU` they log are two
such (`hasMove_of_twoLooseInstances`). -/
def LooseKUApart (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (s t : TimeMetaId) : Prop :=
  ∃ a b, Constraint.observed (.KU a) s ∈ readCtx ctx ∧ Constraint.observed (.KU b) t ∈ readCtx ctx ∧
    resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) a ≠
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) b ∧
    equated registry (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) a b = true

/-- **Two instances of a construction at one class of slots, both recorded loosely, that the
check does not find equated have a move**, where the `KU` they log do not differ only modulo the
theory (`LooseKUApart`): the instances are those the `KU` observed there give
(`View.instance_of_loose`, `nodeByActions_kuApply`), whose arguments are the instances'
parameters, so the two `KU` differ after the definitions, and are not equated, and `instanceEq`
on the two (`instanceEqMove?_of_ku`), which equates them, is proposed and accepted. -/
theorem hasMove_of_twoLooseInstances {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig} {cert : Certificate Sig}
    {R : GLawfulProtocolRule Sig} {s t : TimeMetaId} (hlc : leafCloses registry l.ctx = false)
    (hls : LooseSteps l.ctx) (hcert : cert.nodes = [])
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.twoInstances R s t))
    (hs : ∀ n, Constraint.node s n ∈ l.ctx → n.rule ≠ R)
    (ht : ∀ n, Constraint.node t n ∈ l.ctx → n.rule ≠ R)
    (hap : ¬LooseKUApart registry l.ctx s t) : HasMove registry refs D l := by
  intro hm
  have hread := instanceEquations_eq_nil hm hcert (cert := cert)
  obtain ⟨r, a, b, ha, hb, hsame⟩ := twoInstances_of_firstFailure hff
  have heq := equationFailure_eq_none_of_class hff rfl
  rw [hread, List.nil_append] at ha hb hsame heq
  have heq' : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = true := fun p q hpq => by
    have := equated_of_equationFailure heq hpq
    rwa [View.of_defs] at this
  obtain ⟨hra, hRs⟩ := View.mem_steps ha
  obtain ⟨hrb, hRt⟩ := View.mem_steps hb
  -- the rule is a construction, recorded loosely at both slots
  have hRs' : Constraint.ruleAt R s ∈ l.ctx := by
    by_contra hl
    obtain ⟨n, hn, hnr⟩ := node_of_ruleAt hRs hl
    exact hs n hn hnr
  have hRt' : Constraint.ruleAt R t ∈ l.ctx := by
    by_contra hl
    obtain ⟨n, hn, hnr⟩ := node_of_ruleAt hRt hl
    exact ht n hn hnr
  obtain ⟨f, rfl⟩ := hls R s hRs'
  -- the instances the check reads are the ones the observed `KU` give
  have hno : ∀ u, (∀ n, Constraint.node u n ∈ l.ctx → n.rule ≠ AttackerRules.kuApplyLawful Sig f) →
      ∀ n ∈ (cert.withNodes l.ctx).nodes,
        ¬(n.slot = u ∧ n.rule = AttackerRules.kuApplyLawful Sig f) := by
    intro u hu n hn ⟨hns, hnr⟩
    obtain ⟨u', nn, hnn, rfl⟩ := (mem_withNodes_nodes hcert).mp hn
    simp only at hns hnr
    subst hns
    exact hu nn hnn hnr
  have hia := View.instance_of_loose ha (hno s hs)
  have hib := View.instance_of_loose hb (hno t ht)
  -- the two slots are two: one slot has one instance its actions give
  have hst : s ≠ t := by
    rintro rfl
    rw [hia] at hib
    cases hib
    simp only [sameInstance, List.all_eq_false] at hsame
    obtain ⟨_, _, h⟩ := hsame
    exact h (equated_self _)
  obtain ⟨σs, hos, rfl⟩ := nodeByActions_kuApply hia
  obtain ⟨σt, hot, rfl⟩ := nodeByActions_kuApply hib
  -- a parameter at which the check does not find them equated, as `nodeEq` reads them
  simp only [sameInstance, List.all_eq_false] at hsame
  obtain ⟨x, hx, hxne⟩ := hsame
  rw [inst_paramPatterns hx, inst_paramPatterns hx] at hxne
  simp only [View.of_defs] at hxne
  -- so the two `KU` differ after the definitions: one term, they would make the parameter, one
  -- of their arguments, one term too, which `equated` reads as one
  have hres : resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)
        ((kuApplyTerm f).subst σs.toSubst) ≠
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1)
        ((kuApplyTerm f).subst σt.toSubst) := by
    intro h
    rw [resolveN_eq_subst (ctxDefs_acyclic _ _), resolveN_eq_subst (ctxDefs_acyclic _ _),
      subst_subst, subst_subst] at h
    simp only [kuApplyTerm, GTermPattern.subst_func, List.map_map, Function.comp_def,
      GTermPattern.func.injEq, true_and] at h
    simp only [AttackerRules.kuApplyLawful, AttackerRules.kuApplyRule, List.mem_map,
      List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have := congrArg (·[i]?) h
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.some.injEq] at this
    have hx' : resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (σs.toSubst ⟨i⟩) =
        resolveN (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (σt.toSubst ⟨i⟩) := by
      rw [resolveN_eq_subst (ctxDefs_acyclic _ _), resolveN_eq_subst (ctxDefs_acyclic _ _)]
      exact this
    exact hxne (by simp [equated, hx'])
  have hne : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) ((kuApplyTerm f).subst σs.toSubst)
      ((kuApplyTerm f).subst σt.toSubst) = false := by
    cases h : equated registry (ctxDefs registry.theory (readCtx l.ctx))
      ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) ((kuApplyTerm f).subst σs.toSubst)
      ((kuApplyTerm f).subst σt.toSubst)
    · rfl
    · exact absurd ⟨_, _, hos, hot, hres, h⟩ hap
  -- neither slot has a node: one of another rule would be a second rule at its slot
  have hnone : ∀ u, Constraint.ruleAt (AttackerRules.kuApplyLawful Sig f) u ∈ readCtx l.ctx →
      (∀ n, Constraint.node u n ∈ l.ctx → n.rule ≠ AttackerRules.kuApplyLawful Sig f) →
      nodesAt l.ctx u = [] := by
    intro u hRu hu
    refine List.eq_nil_iff_forall_not_mem.mpr fun n hn => ?_
    obtain ⟨c, hc, hcn⟩ := List.mem_filterMap.mp hn
    split at hcn
    · split at hcn
      · cases hcn
        rename_i h
        subst h
        have := leafCloses_of_twoRules_slot (registry := registry) hRu
          (mem_readCtx_of_record hc List.mem_cons_self) (Ne.symm (hu _ hc))
        rw [hlc] at this
        cases this
      · cases hcn
    · cases hcn
  have hns := hnone s hRs hs
  have hnt := hnone t hRt ht
  have hcls : classRep (slotClasses (readCtx l.ctx)) s.val =
      classRep (slotClasses (readCtx l.ctx)) t.val := hra.symm.trans hrb
  -- `instanceEq` on the two, in the order of their numbers
  have key : ∀ {p q : TimeMetaId} {σp σq : Bindings Sig}, p.val < q.val →
      Constraint.ruleAt (AttackerRules.kuApplyLawful Sig f) p ∈ readCtx l.ctx →
      Constraint.ruleAt (AttackerRules.kuApplyLawful Sig f) q ∈ readCtx l.ctx →
      classRep (slotClasses (readCtx l.ctx)) p.val = classRep (slotClasses (readCtx l.ctx)) q.val →
      nodesAt l.ctx p = [] →
      Constraint.observed (.KU ((kuApplyTerm f).subst σp.toSubst)) p ∈ readCtx l.ctx →
      Constraint.observed (.KU ((kuApplyTerm f).subst σq.toSubst)) q ∈ readCtx l.ctx →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) ((kuApplyTerm f).subst σp.toSubst)
        ((kuApplyTerm f).subst σq.toSubst) = false → False := by
    intro p q σp σq hlt hRp hRq hc hnp hp hq hne
    have hpq : p ≠ q := fun h => by subst h; exact Nat.lt_irrefl _ hlt
    have hpair : (p, q) ∈ identifiedInstances (readCtx l.ctx) := by
      refine mem_identifiedInstances (R := AttackerRules.kuApplyLawful Sig f)
        (R' := AttackerRules.kuApplyLawful Sig f) ?_ ?_ hlt ?_ <;>
        rw [readCtx_readCtx] <;> assumption
    obtain ⟨r, hie⟩ := instanceEqMove?_of_ku hlc hRp hpq hp hq hne
    have hpairs : nodePairs l.ctx p q = [] := by
      simp [nodePairs, instancePairs, hpq, hnp]
    have hmem : r ∈ instanceEqMoves registry l.ctx := by
      unfold instanceEqMoves
      dsimp only
      split
      · rename_i h; rw [h] at hpair; cases hpair
      · exact List.mem_filterMap.mpr ⟨(p, q), hpair, by simp [hpairs, hie]⟩
    have hsplit : ∀ a b, r ≠ .splitEq a b := by
      unfold instanceEqMove? at hie
      dsimp only at hie
      split at hie
      · split at hie <;> cases hie
        exact fun _ _ => nofun
      · cases hie
    exact acceptedMoves_ne_nil_of_instanceEqMoves hmem hsplit
      (acceptR_instanceEqMove hpair hie heq') hm
  have hval : s.val ≠ t.val := fun h => hst (by cases s; cases t; simp_all)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
  · exact key hlt hRs hRt hcls hns hos hot hne
  · exact key hlt hRt hRs hcls.symm hnt hot hos (by rw [equated_comm]; exact hne)

/-- **The gaps between the search and progress**, for the search from `ctx₀` on a model of the
fragment (`scope`), with the seeded lemmas `lemmas`.  A field is about one way a leaf the search
reaches and leaves open fails the solved check (`SolvedForm.Failure`): that a move answers it
(`HasMove`), that a closer of the search closes it, so that it is not open, or that no such leaf
fails so.  Each is a gap, to be proved and removed.  The ways the code already answers are
proved instead (`SearchReachable.move_of_unsolved`). -/
structure ProgressGaps (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (lemmas : List (NNFFormula Sig)) (ctx₀ : Ctx Sig)
    {heads : List (TransparentHead registry)}
    {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order) : Prop where
  /-- TODO (completeness gap): **an equation whose sides differ after the definitions has a
  move, where some equation of the leaf is unanswered** (`EquationUnanswered`).  Otherwise the
  decomposition of the smallest equation that fails (`decomposeTermEq`, from
  `resolvedEquationMoves`) is accepted and adds what the leaf lacks, or the leaf is closed
  (`hasMove_of_equation`): at two applications of one head at which the carrier normalizes
  argument-wise, a leaf that had the equations of all the arguments would have one of them fail
  (`equated_func`, as `openEq` does not depend on the offset of its encoding,
  `openEq_iff_offset`); two heads that clash are closed by `sortedClash`, and a metavariable
  equated with a term that has it below argument-wise heads only by `occursClash`.  Unanswered:
  two different heads, or a closed compound term, that `sortedClash` does not judge apart; a
  head at which the carrier does not normalize argument-wise, a destructor's, after the
  definitions; a metavariable whose resolved equation the leaf has, which it does not have below
  argument-wise heads only.  Fails outside the fragment, on a lemma that applies a destructor,
  which the bridge to the full attacker refuses and `certify` takes against the registry's
  attacker: `All x a b #i. A(fst(x)) @ #i & B(a) @ #i & x = <a, b> ==> not (a = a)` over
  `rule R: [In(z)] --[A(z), B(z)]-> []`, where a leaf keeps `pair(?3, ?4) = fst(pair(?1, ?2))`.
  No model is known where it fails otherwise.  Discharged by a move or a closer for each of
  those, or an invariant of `SearchReachable`, from a seed without destructors, that excludes
  them. -/
  equation : ∀ l a b, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.equation a b) →
    EquationUnanswered registry l.ctx l.next → HasMove registry refs D l
  /-- TODO (completeness gap): **a negated equation whose sides are equal after the definitions
  is closed, under a carrier without the open-comparison gate** (`GTheory.openSubst`).  With the
  gate, `openContra` closes it, which reads the definitions the check reads where the search has
  no move (`openContra_of_disequation`, `instanceEquations_eq_nil`).  Without it, no closer of
  the search compares the two sides after the definitions.  No model of the frontend is without
  the gate: a carrier of destructor equations, which name no fresh value, has it.  Discharged by
  a closer of a negated equation whose sides the definitions make one, which needs no gate. -/
  disequation : ∀ l a b, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.disequation a b) →
    registry.theory.openSubst = false → leafCloses registry l.ctx = true
  /-- TODO (completeness gap): **a sort condition whose term is not of its sort is closed, where
  the leaf does not record the condition, or neither closer judges its term**.  A condition the
  leaf records is closed by `sortConflict` (a variable sorted both fresh and public, a name of
  the other sort) or `sortedClash` (an application at an argument-wise head), which read it
  after the definitions the check reads where the search has no move (`leafCloses_of_sort`),
  unless its term resolves to an application of a head the carrier does not normalize
  argument-wise, a destructor's, or to a closed term that is no name but whose normal form is
  one of the sort (`SortUndecided`).  The check tests the side conditions of each step's instance
  too, which stand next to a node as sort conditions, but which the leaf need not record.  No
  model is known in the fragment where it fails (under a ground equation, as `signing` adds, it
  does).  Discharged by a move for a term of a destructor head, and an invariant of
  `SearchReachable`: the side conditions of every step are recorded. -/
  sort : ∀ l c, SearchReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.sort c) →
    (Constraint.termCondition c ∉ readCtx l.ctx ∨ SortUndecided registry l.ctx c) →
    leafCloses registry l.ctx = true
  /-- TODO (completeness gap): **no search leaf has a reducible instance of an irreducible
  pattern**: only the variants of a symbol with a table add irreducible patterns (`variants`,
  `defVariants`, `sortVariants`), and no carrier of the fragment has such a table.  Believed
  true.  Discharged by an invariant of `SearchReachable`: no `Constraint.irreducible` under a
  carrier without a table of variants. -/
  reducible : ∀ l p, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.reducible p)
  /-- TODO (completeness gap): **one step with two rules, one of them a construction recorded
  loosely, has a move where the criteria's data has a source table**.  Where the leaf records
  both steps as nodes, the search closes it by `nodeEq` (`OpenReachable.move_of_twoRules`).  The
  steps a leaf records loosely are the construction steps of source cases
  (`FactSourceCase.built`: the rule `ku_f` at its slot, the `KU` it logs;
  `SearchReachable.looseSteps`), which `nodeEq` does not read, and the closer for two rules at
  one step reads one slot, or one equality of slots, not a class: the instance moves take
  `instanceEq` on the two, or `solveAction` at the slot of the step recorded loosely
  (`looseRuleMove?`), each case of which puts a node there (`hasMove_of_twoRules_lt`).  With a
  source table, the checker takes the cases of the table's entry for the `KU`, which are not
  shown to add what the leaf lacks.  No model is known.  Discharged by a proof that a table's
  cases at an action goal record a step at the goal's slot, as for `actionWithoutStep`. -/
  twoRulesLoose : ∀ l R R' s t, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.twoRules R R' s t) →
    ((∃ f, R = AttackerRules.kuApplyLawful Sig f) ∧ Constraint.ruleAt R s ∈ l.ctx ∨
      (∃ f, R' = AttackerRules.kuApplyLawful Sig f) ∧ Constraint.ruleAt R' t ∈ l.ctx) →
    D.table ≠ [] → HasMove registry refs D l
  /-- TODO (completeness gap): **two instances of one rule at one step that differ have a
  move, where one of them is a construction recorded loosely and the other a node, or the two
  are constructions recorded loosely whose `KU` differ only modulo the theory**.  Where both are
  nodes, the eager `nodeEq` leaves their parameters equated, which the check reads where the
  search has no move, and as `nodeEq` does, modulo the theory where the carrier compares open
  terms; the equations the leaf has are equated by its first condition
  (`hasMove_of_twoInstances`).  A step recorded loosely is a source case's construction step
  (`FactSourceCase.built`, `SearchReachable.looseSteps`), whose instance the `KU` it logs gives
  (`nodeByActions`); where both are, `instanceEq` equates their `KU`, `ku_f` having one action
  pattern (`hasMove_of_twoLooseInstances`), unless the two `KU` are equated already: then they
  differ after the definitions (one term, they would make the instances' parameters, their
  arguments, one term too) and the theory equates them (`LooseKUApart`), which needs a pattern
  that is not in normal form.  Where the other is a node, whose `KU` the leaf need not observe
  as its instance's, `nodeEq` does not read the step recorded loosely and `instanceEq` is not
  shown to be taken.  No model is known.  Discharged by a move for a construction recorded
  loosely next to a node of it, and, for `LooseKUApart`, an invariant of `SearchReachable`: the
  patterns of its actions are normal forms, or a step recorded loosely constructs at a head the
  carrier normalizes argument-wise (two `KU` there that are equated have equated arguments, so
  the check finds the two instances equated). -/
  twoInstances : ∀ l R s t, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.twoInstances R s t) →
    ((∃ f, R = AttackerRules.kuApplyLawful Sig f) ∧
        ((∃ n, Constraint.node s n ∈ l.ctx ∧ n.rule = R) ∨
          (∃ n, Constraint.node t n ∈ l.ctx ∧ n.rule = R)) ∧
        ((∀ n, Constraint.node s n ∈ l.ctx → n.rule ≠ R) ∨
          (∀ n, Constraint.node t n ∈ l.ctx → n.rule ≠ R)) ∨
      LooseKUApart registry l.ctx s t) →
    HasMove registry refs D l
  /-- TODO (completeness gap): **every step of a search leaf has an instance of a rule of the
  registry**: every step a reduction adds is a node, whose instance the certificate takes
  (`Certificate.withNodes`), of a rule the registry has, but the construction step a source case
  records (`FactSourceCase.built`), whose instance the `KU` it logs gives (`nodeByActions`).
  Believed true.  Discharged by an invariant of `SearchReachable`. -/
  noInstance : ∀ l R s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.noInstance R s)
  /-- TODO (completeness gap): **every premise, conclusion and state fact a search leaf records
  at a step is one of its instance's**, after the definitions: a node's expansion records exactly
  its instance's facts, and the fragment has neither eager substitution nor reducible terms.
  Believed true.  Discharged by an invariant of `SearchReachable`. -/
  notOfStep : ∀ l c, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.notOfStep c)
  /-- TODO (completeness gap): **a step's instance logs no action and consumes no protocol fact
  the search leaf does not record**: a node's actions are recorded as observations
  (`matchedRuleBody`) and its premises in the state (`Node.record`).  Believed true.  Discharged
  by an invariant of `SearchReachable`. -/
  unrecorded : ∀ l s A F, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.unrecorded s A F)
  /-- TODO (completeness gap): **an occurrence no step supplies has a chase**: `solvePremise` at
  a node's premise (the protocol facts of the fragment are solved by their position), or
  `producer`, `producerAt` (`producerMoves`, `producerAtMoves`); past `chaseBound` the chase is
  deferred, not withheld.  What still withholds one: an occurrence is chased once on a path
  (`producerAtMoves`), and two consumers of one linear fact, recorded loosely, that one step
  concludes are not identified (`sharedSupplier`).  No model is known in the fragment where it
  fails.  Discharged by the chases' acceptance with progress, and an identification of two
  consumers of one linear conclusion, as `edgeUnique` does for the premises of nodes. -/
  unsupplied : ∀ l F s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.unsupplied F s) → HasMove registry refs D l
  /-- TODO (completeness gap): **a fresh name two steps generate, or two take, has a move, where
  both steps are `fr`'s, the carrier does not compare open terms, or the leaf records a
  consumption of it under a pattern the search does not restate**.  Where steps of two classes
  take it, they are nodes (a step recorded loosely is a construction, which takes no fresh name:
  `takesAt_of_freshTwice`), and the eager `freshUnique` identifies them, under a structural
  carrier with the open-comparison gate (`hasMove_of_freshTwice`): the checker reads the
  consumptions recorded under the name, and the search restates one recorded under a
  metavariable the definitions rename (`splitEq`), which it takes where the case `?a ≠ ?b`
  closes, by `openContra`.  Left: two steps that generate the name (no move identifies two `fr`),
  a carrier without the gate, and a consumption under a metavariable defined as a term
  (`UnrestatedFresh`).  No model is known where it fails.  Discharged by a move for each of
  those, or invariants of `SearchReachable` that exclude them. -/
  freshTwice : ∀ l n s t, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.freshTwice n s t) → s ≠ t →
    (FrStepAt l.ctx s ∧ FrStepAt l.ctx t ∨
      registry.theory.openSubst = false ∨ UnrestatedFresh registry l.ctx n) →
    HasMove registry refs D l
  /-- TODO (completeness gap): **an action observed at a step that no instance of its class logs
  has a move, where the search does not answer it** (`ForeignUnanswered`).  Otherwise, at a slot
  with a node, the search reads the action as foreign too, as the check reads it modulo the
  theory (`sameActionIn`, `logsAction`), proposes its origin (`solveAction`, from
  `stepActionMoves`), and each of the checker's cases, which equate it with one of the node's
  actions, adds an equation the leaf lacks; at a slot without a rule, its origin is a chase
  (`hasMove_of_foreignAction`).  Unanswered: a step recorded loosely in the class, an attacker's
  rule at the slot that could log the action (the search withholds its origin, and proposes
  `instanceEq s s`), a `KU`, a `K` or a source table at a slot without a rule, and a `KU` or a `K`
  at a class without a step that another action there differs from.  No model is known where it
  fails.  Discharged by a move for each of those, or invariants of `SearchReachable` that exclude
  them. -/
  foreignAction : ∀ l A s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.foreignAction A s) →
    ForeignUnanswered registry D l.ctx A s → HasMove registry refs D l
  /-- TODO (completeness gap): **an action observed at a slot without a step, other than a
  `KU` and a sending step's `K`, has a move where the criteria's data has a source table**.
  Without one it is proved (`acceptedMoves_ne_nil_of_actionWithoutStep`): its origin
  (`solveAction`, from `actionOriginMoves`), each case of which adds a node at the slot.  With
  one, the checker takes the cases of the table's first entry that applies there
  (`tableSolveActionCases?`), which are not shown to add what the leaf lacks.  No model is known
  where it fails.  Discharged by a proof that a table's cases at an action goal record a step
  at the goal's slot. -/
  actionWithoutStep : ∀ l A s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.actionWithoutStep A s) → D.table ≠ [] →
    HasMove registry refs D l
  /-- TODO (completeness gap): **a negated action is closed or has a move**.  One its slot's
  step logs is closed (the syntactic closer, `openContra`).  One at a slot with neither a step
  nor a logged action has no move and no closer; no model is known that reaches it.  Discharged
  by a move or a closer for the second, and a proof that the first is closed. -/
  negatedLogged : ∀ l A s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.negatedLogged A s) → HasMove registry refs D l
  /-- TODO (completeness gap): **a `KD` the leaf needs that nothing explains has a move**.  The
  checker would accept `kdSource`, a chain between two terms, which the search does not unfold;
  the search solves a `KD` only at a node's premise (`rawAttackerMoves`).  Believed unreachable
  with the derived sources, no case of which has a `KD` ingredient.  Discharged by a chase of a
  `KD` in a state by a chain between positions, or an invariant of the derived sources. -/
  unexplainedKD : ∀ l t s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.unexplained (.KD t) s) →
    HasMove registry refs D l
  /-- TODO (completeness gap): **a `KU` the leaf needs that nothing explains has a chase**:
  `kuFact` for a logged one, `producer` or `producerAt` by the sources, by the rules
  (`rawAttackerMoves`), and past `chaseBound`, `lastResortBound` and `rawChaseBound` deferred,
  not withheld (`deferredMoves`, the last tier of `acceptedMoves`).  What is not proved is that
  one of them is proposed and that the checker accepts it with progress at such a leaf; what
  still withholds one: an occurrence chased once on a path.  No model is known in the fragment
  where it fails: `KeyChain` and `TwoHashes` (`Tamalean/Test/Search/DeferredChases.lean`), which
  `chaseBound` and `lastResortBound` withheld, are proved since the deferral.  Discharged by the
  chases' acceptance with progress. -/
  unexplained : ∀ l F s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.unexplained F s) → (∀ t, F ≠ .KD t) →
    HasMove registry refs D l
  /-- TODO (completeness gap): **no search leaf has a chain between two terms**
  (`Constraint.kdChain`): only `kdSource` and `kdChainStep` add one, which no generator of the
  search proposes; plans written by hand do.  Believed true.  Discharged by an invariant of
  `SearchReachable`. -/
  openChain : ∀ l t c u s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.openChain t c u s)
  /-- TODO (completeness gap): **an open chain between positions has a move**: its next step
  (`chainStep`, from `chainMoves`, first among the chases), which the checker accepts when the
  nodes carry `KD` at the positions; `chainDepthBound` counts no rule of the fragment, whose
  deconstruction rules are all destructors'.  No model is known where it fails.  Discharged by
  the move's acceptance with progress. -/
  openChainAt : ∀ l s k t i, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.openChainAt s k t i) →
    HasMove registry refs D l
  /-- TODO (completeness gap): **no open search leaf has `⊥` among its formulas**: no move
  answers `⊥`, and no closer reads it.  No model is known; a lemma with `F` in a conjunction
  would reach it.  Discharged by a closer for `⊥`. -/
  falsum : ∀ l, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.unopened .ff)
  /-- TODO (completeness gap): **a conjunction, a disjunction or an existential not opened has a
  move**: `decomposeFormula`, `openExistsAction`, `openExistsFormula` or `openExistsMsg`
  (`formulaMoves`, among the chases; `deferSplit` only reorders), which the checker accepts when
  the formula is in the context; `openExistsMsg` is refused where its substitution would be
  captured, believed never on a search leaf.  No model is known where it fails.  Discharged by
  the moves' acceptance with progress. -/
  unopened : ∀ l φ, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.unopened φ) → φ ≠ .ff →
    HasMove registry refs D l
  /-- TODO (completeness gap): **a guarded universal with a new instance has a move**: the
  pending instance (`saturationMove?`), which the search takes before the chases, and past
  `reuseChainBound` (an instance matched on what earlier instances added) only where it has no
  other move (`deferredMoves`), as a step that costs fuel.  The check asks `saturationMove?` on
  the leaf without its seeded lemmas, its expansion and an empty bookkeeping, the search on the
  leaf with its own: that the two agree, and that the checker accepts the instance with progress,
  is not proved.  No model is known where it fails.  Discharged by a proof that the two calls
  agree on a search leaf, and the instance's acceptance. -/
  uninstantiated : ∀ l r, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.uninstantiated r) → HasMove registry refs D l
  /-- TODO (completeness gap): **no universal of a search leaf is guarded by `KU` or by the
  built-in `Fresh`**: the lemma and the lemmas seeded with it do not mention `KU`, and an
  instance adds only its body.  Believed true for such a seed; a lemma that mentions `KU`
  reaches it (`certify_all_traces` on one: `Tamalean/Test/Search/DeadEnds.lean`).  Discharged
  by an invariant of `SearchReachable` from a seed without such guards. -/
  unrecordedGuard : ∀ l φ, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.unrecordedGuard φ)
  /-- TODO (completeness gap): **no universal of a search leaf lacks a guard**: the bridge takes
  only lemmas whose time points are guarded, and an instance keeps that.  Believed true for such
  a seed.  Discharged by an invariant of `SearchReachable` from a guarded seed. -/
  unguarded : ∀ l φ, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l ≠ some (.unguarded φ)
  /-- TODO (completeness gap): **a `KD` of a message variable nothing constrains has a move**.
  None answers it directly (no closer for a deconstruction chain from a message variable);
  where the variable's `KU` or `In` is in the leaf, `orderLogMoves`, `kdBeforeKu` and
  `cyclicOrder` close the leaf, and that ordering's failure comes first.  No model is known;
  believed to need only the chases of the premises that carry the variable.  Discharged by a
  move or a closer for a chain from a message variable. -/
  kdOfVariable : ∀ l t s, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.kdOfVariable t s) → HasMove registry refs D l
  /-- TODO (completeness gap): **a leaf whose constraints pass the check and whose construction
  does not run has a move**: a case the conditions do not cover, such as an output a source case
  extracts from although the attacker built the message himself; a step the built-in criteria
  do not keep that the construction cannot repair, which it refuses (`SolvedForm.emitKept`); or
  a `KD` it leaves out (`SolvedForm.Admission.drop`) that a later step needs, which cannot fire
  then.  No model is known: neither of the last two happens on a leaf of the tests.  Discharged
  by a condition for each way the construction is blocked, with its move, or a proof that none
  is left. -/
  blocked : ∀ l why, OpenReachable registry refs D ctx₀ l →
    leafFailure registry refs D lemmas l = some (.blocked why) → HasMove registry refs D l

/-- **Progress.**  At a leaf the search reaches from `ctx₀` and leaves open, that fails the
solved check, `acceptedMoves` offers a move, which the search takes: the search is never stuck
there.  So a leaf the search fails with is out of fuel, or below an attacker move by the rules
or a chain past the budget of open leaves, or solved (`SearchReachable.attack_of_solved`).

Proved from the gaps of `ProgressGaps`, the fragment, the requirements that the model's
sources are exact (`ExactSources`) and record their steps (`StepRecordingSources`), the
registry's evidence that only `isend` concludes `In` (`hin`) and only `fr` concludes `Fr`
(`hfr`), that the seed records no step loosely (`hseed`), and that the source table's leaves
record only constructions loosely (`htable`).  The proof is the case analysis of the leaf's
first failing condition (`SolvedForm.Failure`), with the leaf's certificate, which its path gives
(`SearchReachable.certificate`).  Some cases are proved: a negated equality of two slots of one
class, a slot between two that no step lies between, and a negated ordering the context refutes
are closed (`slotEqClash_of_sameSlot`, `adjacentClash_of_between`, `orderClash_of_notBefore`),
and so are orderings with a cycle (`cyclicOrder_of_cycle`), so the leaf is not open; two rules
at one class of slots that the leaf records as nodes have a move
(`OpenReachable.move_of_twoRules`), and so have two rules of which one is recorded loosely,
without a source table (`hasMove_of_twoRules_lt`), and an undecided negated ordering
(`acceptedMoves_ne_nil_of_notBefore`) and, without a source table, an action at a slot without
a step (`acceptedMoves_ne_nil_of_actionWithoutStep`); no condition of the check fails for the
lack of a certificate (`firstFailure_condition`); and no fact is solved only by a case without
a derivation, which the certificate's cases all record where the sources are exact
(`firstFailure_ne_inexact`, `SolvedForm.certificateOf_derivation`).  Where the search has no
move, the check reads the leaf as it is (`instanceEquations_eq_nil`), so a negated equation whose
sides the definitions make one is closed by `openContra` under the open-comparison gate, and a
`coerce` of a transparent application and a `KD` of a term without a fresh name by the
criteria's forbidden patterns, and a pending merge, eager split or ordering has a move
(`hasMove_of_unmerged`, `hasMove_of_unsplit`, `hasMove_of_unordered`; the last where only
`isend` concludes `In`, `hin`), and so have two instances of one rule at one class, both nodes,
that the check does not find equated as `nodeEq` would (`hasMove_of_twoInstances`), and two
instances of a construction, both recorded loosely, unless their `KU` differ only modulo the
theory (`hasMove_of_twoLooseInstances`), an equation whose sides differ after the definitions,
unless an equation of the leaf is unanswered (`hasMove_of_equation`), and an action observed at
a step that no instance of its class logs, unless the search does not answer it
(`hasMove_of_foreignAction`);
and a sort condition the leaf records and does not meet is closed, where a closer judges its
term (`leafCloses_of_sort`), and so is a node that takes one fresh name at two of its premises
(`freshTwiceClash_of_freshTwice`), where a step recorded loosely, a construction
(`SearchReachable.looseSteps`), takes none (`not_freshTwice_of_loose`); and steps of two classes
that take one fresh name, which are nodes (`takesAt_of_freshTwice`), have a move, under the
open-comparison gate (`hasMove_of_freshTwice`).  Every other case is a gap of `ProgressGaps`. -/
theorem SearchReachable.move_of_unsolved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    (scope : SolvedCheckFragment registry D heads fresh order)
    (hexact : ExactSources refs) (hrecord : StepRecordingSources refs)
    (hin : registry.inOnlyFromSendB = true) (hfr : registry.frFromFreshB = true)
    (hseed : ∀ R s, Constraint.ruleAt R s ∉ ctx₀) (htable : TableLooseSteps D.table)
    (gaps : ProgressGaps registry refs D lemmas ctx₀ scope)
    {l : OpenLeaf Sig} (hl : SearchReachable registry refs D ctx₀ l)
    (hopen : searchCloses registry refs D l.next l.ctx = false) {f : Failure Sig}
    (hf : leafFailure registry refs D lemmas l = some f) : HasMove registry refs D l := by
  have ho : OpenReachable registry refs D ctx₀ l := ⟨hl, hopen⟩
  -- the steps the leaf records loosely are constructions, at which it observes an action
  have hls₂ := hl.looseSteps (fun R s h => absurd h (hseed R s)) hrecord htable
    (fun _ R s h => absurd h (hseed R s))
  have hls := hls₂.1
  have hlc := leafCloses_eq_false hopen
  have hpc := patternCloses_eq_false hopen
  -- a leaf the leaf test closes is not open
  have closed : leafCloses registry l.ctx = true → HasMove registry refs D l := fun h => by
    rw [hlc] at h
    cases h
  obtain ⟨cert, hcert⟩ := hl.certificate
  have hff : firstFailure registry D lemmas l.ctx cert l.next = some f := by
    unfold leafFailure at hf
    rw [hcert] at hf
    exact hf
  -- every rule that concludes `KU` logs it: deconstruction before construction asks so
  have hkuLogged : registry.kuLoggedB = true := by
    obtain ⟨hr, -⟩ := Option.isSome_iff_exists.mp scope.kdBeforeKu.1
    exact kuLoggedB_of_deconstructionFirst hr
  -- where the search has no move, the check reads the leaf as it is
  have hread : acceptedMoves registry refs D l.ctx l.memo l.next = [] →
      instanceEquations registry (readCtx l.ctx) (cert.withNodes l.ctx) = [] := fun hm =>
    instanceEquations_eq_nil hm (certificateOf_nodes hcert)
  cases f with
  | noCertificate why => exact absurd rfl ((firstFailure_condition hff).1)
  | equation a b =>
      by_cases hu : EquationUnanswered registry l.ctx l.next
      · exact gaps.equation l a b ho hf hu
      · exact hasMove_of_equation (certificateOf_nodes hcert) hff hlc hu
  | disequation a b =>
      cases hgate : registry.theory.openSubst
      · exact closed (gaps.disequation l a b ho hf hgate)
      · intro hm
        have h := equationFailure_of_disequation hff
        rw [hread hm, List.nil_append] at h
        exact closed (leafCloses_of_closer (.inl (openContra_of_disequation h hgate))) hm
  | sort c =>
      by_cases hu : Constraint.termCondition c ∉ readCtx l.ctx ∨ SortUndecided registry l.ctx c
      · exact closed (gaps.sort l c hl hf hu)
      · intro hm
        rw [not_or, Decidable.not_not] at hu
        have h := sortMet_of_firstFailure hff
        rw [hread hm, List.nil_append] at h
        exact closed (leafCloses_of_sort scope.structural hu.1 h hu.2) hm
  | reducible p => exact absurd hf (gaps.reducible l p ho)
  | sameSlot a b =>
      exact closed (leafCloses_of_closer (.inr (.inl (slotEqClash_of_sameSlot hff))))
  | twoRules R R' s t =>
      by_cases hloose : Constraint.ruleAt R s ∈ l.ctx ∨ Constraint.ruleAt R' t ∈ l.ctx
      · by_cases hD : D.table = []
        · -- the instance moves have `instanceEq` or the origin of the step recorded loosely
          intro hm
          obtain ⟨hne, hRs, hRt, hcls⟩ := twoRules_of_firstFailure hff
          have heq := equationFailure_eq_none_of_class hff rfl
          rw [hread hm, List.nil_append] at heq
          have heq' : ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
              equated registry (ctxDefs registry.theory (readCtx l.ctx))
                ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = true :=
            fun p q hpq => by
              have := equated_of_equationFailure heq hpq
              rwa [View.of_defs] at this
          rcases Nat.lt_trichotomy s.val t.val with hlt | hst | hlt
          · exact hasMove_of_twoRules_lt hlc (hls₂.2 hD) hD heq' hlt hne hRs hRt hcls hm
          · have : s = t := by cases s; cases t; simp_all
            subst this
            have h := leafCloses_of_twoRules_slot (registry := registry) hRs hRt hne
            rw [hlc] at h
            cases h
          · exact hasMove_of_twoRules_lt hlc (hls₂.2 hD) hD heq' hlt (Ne.symm hne) hRt hRs
              hcls.symm hm
        · exact gaps.twoRulesLoose l R R' s t ho hf
            (hloose.imp (fun h => ⟨hls R s h, h⟩) (fun h => ⟨hls R' t h, h⟩)) hD
      · exact ho.move_of_twoRules hf (fun h => hloose (.inl h)) (fun h => hloose (.inr h))
  | twoInstances R s t =>
      by_cases hs : ∃ n, Constraint.node s n ∈ l.ctx ∧ n.rule = R
      · by_cases ht : ∃ n, Constraint.node t n ∈ l.ctx ∧ n.rule = R
        · exact hasMove_of_twoInstances (certificateOf_nodes hcert) hff hs ht
        · obtain ⟨r, a, b, -, hb, -⟩ := twoInstances_of_firstFailure hff
          have hno : ∀ n, Constraint.node t n ∈ l.ctx → n.rule ≠ R := fun n hn hr => ht ⟨n, hn, hr⟩
          exact gaps.twoInstances l R s t ho hf
            (.inl ⟨construction_of_step hls hb hno, .inl hs, .inr hno⟩)
      · obtain ⟨r, a, b, ha, -, -⟩ := twoInstances_of_firstFailure hff
        have hno : ∀ n, Constraint.node s n ∈ l.ctx → n.rule ≠ R := fun n hn hr => hs ⟨n, hn, hr⟩
        by_cases ht : ∃ n, Constraint.node t n ∈ l.ctx ∧ n.rule = R
        · exact gaps.twoInstances l R s t ho hf
            (.inl ⟨construction_of_step hls ha hno, .inr ht, .inl hno⟩)
        · -- both recorded loosely
          have hnot : ∀ n, Constraint.node t n ∈ l.ctx → n.rule ≠ R :=
            fun n hn hr => ht ⟨n, hn, hr⟩
          by_cases hap : LooseKUApart registry l.ctx s t
          · exact gaps.twoInstances l R s t ho hf (.inr hap)
          · exact hasMove_of_twoLooseInstances hlc hls (certificateOf_nodes hcert) hff hno hnot
              hap
  | cycle a b =>
      exact closed (leafCloses_of_closer (.inr (.inr (.inr (.inl (cyclicOrder_of_cycle hff))))))
  | notBefore i j =>
      cases hb : before (readCtx l.ctx) i j
      · obtain ⟨hφ, hcls, hji⟩ := notBefore_of_firstFailure hff
        exact acceptedMoves_ne_nil_of_notBefore hφ hcls hji hb
      · exact closed (leafCloses_of_closer (.inr (.inr (.inl (orderClash_of_notBefore hff hb)))))
  | between a b =>
      exact closed
        (leafCloses_of_closer (.inr (.inr (.inr (.inr (.inl (adjacentClash_of_between hff)))))))
  | noInstance R s => exact absurd hf (gaps.noInstance l R s ho)
  | notOfStep c => exact absurd hf (gaps.notOfStep l c ho)
  | unrecorded s A F => exact absurd hf (gaps.unrecorded l s A F ho)
  | unsupplied F s => exact gaps.unsupplied l F s ho hf
  | freshTwice n s t =>
      by_cases hst : s = t
      · subst hst
        by_cases hloose : ∃ R, Constraint.ruleAt R s ∈ l.ctx
        · exact (not_freshTwice_of_loose hlc hls hff hloose).elim
        · intro hm
          exact closed (leafCloses_of_closer (.inr (.inr (.inr (.inr (.inr
            (freshTwiceClash_of_freshTwice hfr (certificateOf_nodes hcert) hm hff
              fun R h => hloose ⟨R, h⟩))))))) hm
      · by_cases hres : FrStepAt l.ctx s ∧ FrStepAt l.ctx t ∨
            registry.theory.openSubst = false ∨ UnrestatedFresh registry l.ctx n
        · exact gaps.freshTwice l n s t ho hf hst hres
        · simp only [not_or, Bool.not_eq_false] at hres
          obtain ⟨h₁, h₃, h₄⟩ := hres
          intro hm
          obtain ⟨hns, hnt⟩ := takesAt_of_freshTwice hls (certificateOf_nodes hcert) hm hff h₁
          exact hasMove_of_freshTwice scope.structural hfr h₃ hlc (certificateOf_nodes hcert) hff
            hst hns hnt h₄ hm
  | foreignAction A s =>
      by_cases hu : ForeignUnanswered registry D l.ctx A s
      · exact gaps.foreignAction l A s ho hf hu
      · exact hasMove_of_foreignAction (certificateOf_nodes hcert) hff hu
  | actionWithoutStep A s =>
      by_cases ht : D.table = []
      · obtain ⟨hobs, hku, hk, hnr⟩ := actionWithoutStep_of_firstFailure hff
        exact acceptedMoves_ne_nil_of_actionWithoutStep hobs hku hk hnr ht
      · exact gaps.actionWithoutStep l A s ho hf ht
  | negatedLogged A s => exact gaps.negatedLogged l A s ho hf
  | unexplained F s =>
      cases F with
      | KD t => exact gaps.unexplainedKD l t s ho hf
      | _ => exact gaps.unexplained l _ s ho hf fun _ => nofun
  | inexact F s c => exact absurd hff (firstFailure_ne_inexact (certificateOf_derivation hcert))
  | openChain t c u s => exact absurd hf (gaps.openChain l t c u s ho)
  | openChainAt s k t i => exact gaps.openChainAt l s k t i ho hf
  | unopened φ =>
      by_cases hφ : φ = .ff
      · subst hφ
        exact absurd hf (gaps.falsum l ho)
      · exact gaps.unopened l φ ho hf hφ
  | uninstantiated r => exact gaps.uninstantiated l r ho hf
  | unrecordedGuard φ => exact absurd hf (gaps.unrecordedGuard l φ ho)
  | unguarded φ => exact absurd hf (gaps.unguarded l φ ho)
  | coerceOfTransparent t s =>
      intro hm
      have h := (criteriaFailure_of_firstFailure hff (.inl rfl)).1 rfl
      rw [hread hm, List.nil_append] at h
      have h := patternCloses_of_coerceOfTransparent scope.transparent scope.illegalCoerce h
      rw [hpc] at h
      cases h
  | unsplit r =>
      intro hm
      have h := (criteriaFailure_of_firstFailure hff (.inl rfl)).1 rfl
      rw [hread hm, List.nil_append] at h
      exact hasMove_of_unsplit scope.unions scope.kuUnique hkuLogged h hm
  | kdWithoutFreshName t s =>
      intro hm
      have h := (criteriaFailure_of_firstFailure hff (.inr rfl)).2 rfl
      rw [hread hm, List.nil_append] at h
      have h := patternCloses_of_kdWithoutFreshName scope.kdFresh h
      rw [hpc] at h
      cases h
  | unmerged r =>
      intro hm
      have h := mergeFailure_of_firstFailure hff rfl
      rw [hread hm, List.nil_append] at h
      exact hasMove_of_unmerged scope.kuUnique hkuLogged h hm
  | unordered r =>
      intro hm
      have h := orderFailure_of_firstFailure hff rfl
      rw [hread hm, List.nil_append] at h
      exact hasMove_of_unordered scope.kuUnique hkuLogged hin h hm
  | kdOfVariable t s => exact gaps.kdOfVariable l t s ho hf
  | blocked why => exact gaps.blocked l why ho hf

end Tamalean.Core.Refutation.Search
