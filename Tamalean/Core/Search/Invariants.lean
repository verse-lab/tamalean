import Tamalean.Core.Search.Invariant.LooseTied
import Tamalean.Core.Search.Invariant.TakersCover
import Tamalean.Core.Search.Invariant.ChainsAtKD
import Tamalean.Core.Search.Invariant.DecidedFormulas
import Tamalean.Core.Search.Invariant.BindersOccur
import Tamalean.Core.Search.Invariant.NoFactInState
import Tamalean.Core.Search.Invariant.KULogged
import Tamalean.Core.Search.Invariant.Followed
import Tamalean.Core.Search.Invariant.StartsRecorded
import Tamalean.Core.Search.Invariant.KDRecorded
import Tamalean.Core.Search.FormulaMoves

/-!
# The invariants of the contexts the checker reaches

**The central list.**  Every invariant the search maintains at the contexts the plan checker
reaches (`Reached`) is a field of `Invariant`.  Each field's docstring says what it means, the
kind of constraint it constrains (its category, `Category`), the pieces it has an obligation for,
and the conditions of the scope it rests on.  `LIMITATIONS.md` (§6.1) lists the same fields as a
table, and `Test/Search/Completeness.lean` pins their number.

All fields but three are invariants of the framework (`Invariant/Pieces.lean`).  Each gives a
goodness of a constraint in a context (`LocalInv`) and one obligation per kind of piece that writes
a category it constrains; the frame rule keeps every other piece (`Piece.keeps_of_framed`).  They
run as one conjunction (`Invariant.conjunction`), in one run of the generic theorem
(`Reached.holds`, in `Reached.invariantOn`).  The shape tests come first: a rewriting keeps the
values of the edges and actions and what the formula invariants read only in a context that passes
them (`LocalInv.RewritesWhere`).  Two invariants of the loose records of a step (`noRule`,
`looseTied`) keep their own proofs, one lemma per checker: they go with the loose
constraint kinds.  The third, that no context stores a fact in a state (`noFactInState`), is on the
framework.  That no formula says that no step lies between two slots (`noAdjacency`) has
no obligations of its own: the run proves the formulas decided without such statements, which is
the two fields `decidedFormulas` and `noAdjacency` (`decidedIn_false_of_adjEdges`,
`adjEdges_eq_nil_of_decided`).

So a new invariant is one field here, one conjunct of `Invariant.conjunction` with its line in
`Invariant.keeps` and `Invariant.rewrites`, its obligations, one row of the table in
`LIMITATIONS.md`, and the pinned count.

That a realization of a reached context realizes the seed relates two contexts, so it is no field
(`Reached.holds_seed`, `Invariant/SeedRealized.lean`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A context whose formulas are decided without statements that no step lies between two slots
says of no two slots that no step lies between them** (`adjEdges` of its expansion): the
expansion adds orderings only (`formula_mem_of_mem_readCtx`). -/
theorem adjEdges_eq_nil_of_decided {T : GTheory Sig} {ctx : Ctx Sig} (hd : DecidedIn T false ctx) :
    adjEdges (readCtx ctx) = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun e he => ?_
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
  split at hce
  · rcases formula_mem_of_mem_readCtx hc with hc | ⟨s, t, hst⟩
    · have := hd _ hc
      simp [Constraint.decOK, TraceEval.decidesB, TraceEval.negTimeGuards,
        TraceEval.preferGuards] at this
    · cases hst
  · cases hce

/-- **Formulas decided, of a context that says of no two slots that no step lies between them,
are decided without such statements.** -/
theorem decidedIn_false_of_adjEdges {T : GTheory Sig} {ctx : Ctx Sig} (hd : DecidedIn T true ctx)
    (hadj : adjEdges (readCtx ctx) = []) : DecidedIn T false ctx := fun c hc => by
  cases c with
  | formula φ =>
      have h := hd _ hc
      simp only [Constraint.decOK, Bool.true_and, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Constraint.decOK_of_decidesB h
      · obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
        obtain ⟨k, rfl, ha, hb⟩ := Witness.adjacentSlots?_eq_some hab
        have hm : (a, b) ∈ adjEdges (readCtx ctx) :=
          List.mem_filterMap.mpr ⟨_, Ctx.mem_expand_of_mem hc rfl, by simp [ha, hb]⟩
        rw [hadj] at hm
        cases hm
  | _ => rfl

/-- **The invariant of the contexts the checker reaches**, one field per invariant: what the
solved check and the progress lemmas rest on, so that the check does not test it.  Every field
holds at every context the checker reaches from a seed of the scope (`Reached.invariant`), and at
every leaf of a source table of the scope (`TableScope.invariant`).  Each field gives its meaning,
its category, the pieces with an obligation (the frame rule keeps the others), and what it rests
on beyond a carrier that is structural, without a table of variants and without a group
(`ModelScope.theory`).  The edges, the actions, the loggings of the `KU` premises and the facts
recorded loosely are stated over every solution of the equations (`Unifies`), and not after the
context's definitions, which change as the context grows: at a leaf that passes the check's
condition on equations they give that edges join and actions are observed after the definitions,
as the construction reads the leaf (`SolvedForm.edgesJoin_of_edgesUnified`,
`SolvedForm.actionsObserved_of_actionsUnified`), and that a fact recorded loosely is one of its
node's instance (`SolvedForm.looseOfStep_of_looseTied`). -/
structure Invariant (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Prop where
  /-- **The shape tests**: every pattern, fact, action and rule of the context passes the tests of
  the scope (`ShapeTest.scope`).  It applies no destructor, so its patterns are normal forms over
  a structural carrier; every application is at its symbol's arity, so two applications of one
  symbol have one number of arguments; and no public name has a prime, so the names the
  construction gives the variables a solved leaf leaves open, `A'`, `B'`, …, are none the context
  or the rules mention.  Every category with a pattern; one obligation per piece, proved once for
  every test (`shape_keeps`, `shape_rewrites`).  Rests on the rules passing the tests
  (`ModelScope.rules`, `ModelScope.names`, `ModelScope.sides`), the data of every step passing them
  (`Reached.step`), and the seed's checks (`SeedScope.noDestructor`, `SeedScope.wellFormed`,
  `SeedScope.names`). -/
  shape : Passes ShapeTest.scope ctx
  /-- **Nodes of the registry**: every node is of a rule of the registry.  Nodes; obligations for
  a step, a recorded step, a `coerce` and a case of the table (`nodesOfRegistry_keeps`); the
  rewrites keep a node's rule.  Rests on the registry having the attacker's rules the checker
  builds nodes of (`ModelScope.attacker`). -/
  nodesOfRegistry : NodesOfRegistry registry ctx
  /-- **Instances cover their rules' parameters**: every node has an instance that covers its
  rule's parameters, so that its premises mention only metavariables of its instance.  Nodes; a
  step, a recorded step, a `coerce` and a case of the table (`takersCover_keeps`); the rewrites
  keep an instance's length. -/
  takersCover : TakersCover ctx
  /-- **Side conditions recorded**: every node's side conditions are recorded as sort conditions
  of its instance (`SelfSided`, which gives `SidesRecorded`, the form the progress lemmas read:
  `SelfSided.sidesRecorded`).  Nodes; a step, a recorded step, a `coerce` and a case of the table
  (`sidesRecorded_keeps`).  Rests on every side condition of a rule being a sort condition on a
  variable (`ModelScope.sides`), which a rewrite of a node's instance rewrites alike. -/
  sidesRecorded : SelfSided ctx
  /-- **Actions observed**: every node's action is observed at the node's slot, as an action that
  every solution of the context's equations makes one with it (`Unifies`).  Nodes; one invariant
  with the edges below (`unifiedInv`): a step, a recorded step, a `coerce`, an edge and a case of
  the table (`unified_keeps`), and a rewriting, which keeps every value where the shape tests hold
  (`unified_rewrites`). -/
  actionsUnified : ActionsUnified ctx
  /-- **Edges joined**: every edge joins a conclusion and a premise that every solution of the
  context's equations makes one.  Edges; one invariant with the actions above. -/
  edgesUnified : EdgesUnified ctx
  /-- **`KU` premises logged before their node**: for every `KU` premise of a node, the context
  observes, at a slot ordered before the node's (by an ordering, an edge or a chain), an action
  that every solution of the context's equations makes one with the premise's `KU`
  (`KUPremisesLogged`), so that the trace read off a leaf supplies the premise from the step at
  that slot.  Nodes; a step and a recorded step, which log their node's `KU` premises and those of
  the `isend` exploiting an `In` premise (`exploitAt`), a `coerce`, which has none, and a case of
  the table (`kuLogged_keeps`); a rewriting where the shape tests hold (`kuLogged_rewrites`).
  Rests on the registry's evidence saying that every rule concluding `KU p` logs it
  (`RegistryEvidence.kuLogged`, which the search's evidence decides by
  `GRuleRegistry.kuLoggedB`: `ModelScope.kuLogged`), and so on a source table's evidence
  (`TableScope.checked`). -/
  kuPremisesLogged : KUPremisesLogged ctx
  /-- **No normal-form condition**.  Normal forms; a case of the table (`noNormalForm_keeps`).
  Rests on a carrier without a table of variants (`ModelScope.theory`). -/
  noNormalForm : NoNormalFormCondition ctx
  /-- **Chains start at deconstructions**: every chain starts at the slot of a node of `irecv` or
  of a deconstruction rule.  Chains; a chain and a case of the table (`chainStarts_keeps`). -/
  chainStarts : ChainStarts ctx
  /-- **Chains run between `KD` positions**: every chain runs from a node whose rule concludes a
  `KD` at the chain's conclusion to a node whose rule has a `KD` premise at the chain's premise.
  Chains; a chain and a case of the table (`chainsAtKD_keeps`). -/
  chainsAtKD : ChainsAtKD ctx
  /-- **Steps without actions followed**: every node whose rule logs no action has an edge or a
  chain from its slot (`Followed`): the checker adds such a step for a premise, with the edge into
  it, or as the start of a chain.  Nodes; a step and a recorded step, which say what their case
  adds with them (`Piece.Fits`), a `coerce`, which logs an action, and a case of the table
  (`followed_keeps`); the rewrites keep a node's rule, its edges and its chains. -/
  followed : Followed ctx
  /-- **Chain starts recorded**: the step every chain starts at has its conclusion there recorded
  next to its node, as a fact that every solution of the equations makes one with the conclusion
  (`StartsRecorded`), which the merges and the ordering moves read.  Chains; a chain, which
  records its start's conclusions in its case (`Piece.Fits`), and a case of the table
  (`startsRecorded_keeps`); a rewriting where the shape tests hold
  (`startsRecorded_rewrites`). -/
  startsRecorded : StartsRecorded ctx
  /-- **`KD` conclusions recorded**: every conclusion `KD` of a node is recorded next to it, as a
  fact that every solution of the equations makes one with it (`KDRecorded`), which the merges and
  the ordering moves read.  Nodes; a step (of no rule that concludes a `KD`, `Piece.Fits`), a
  recorded step (`stepRecord`), a `coerce`, and a case of the table (`kdRecorded_keeps`); a
  rewriting where the shape tests hold (`kdRecorded_rewrites`).  Rests on the evidence that only
  `irecv` and the deconstruction rules conclude `KD` (`RegistryEvidence.kdFromOutputs`), the
  search's on a model of the scope (`ModelScope.kdFromOutputs`) and a source table's
  (`TableScope.checked`), under which `solvePremise` solves a `KD` premise by a chain. -/
  kdRecorded : KDRecorded ctx
  /-- **Universals decided**: every universal is guarded by actions other than `KU` and `Fresh`,
  or states that no step lies between two slots, as the check decides it (`universalDecided`).
  Formulas; an invariant of formulas (`guardedInv`): a part, an opened existential, the residual
  of an instance and a case of the table (`guarded_keeps`), and a rewriting where the shape tests
  hold (`guarded_rewrites`).  Rests on the seed's universals (`SeedScope.guarded`). -/
  guardedUniversals : GuardedUniversals ctx
  /-- **Formulas decided**: every formula is one the witness evaluator decides, or a statement
  that no step lies between two slots.  Formulas; the same pieces (`decided_keeps`,
  `decided_rewrites`), run without such statements (`decidedInv registry.theory false`), which
  gives this field and `noAdjacency`.  Rests on the seed's quantifiers having the guards the
  evaluator reads (`SeedScope.guardedExistentials`, `SeedScope.decidedUniversals`), and those of
  a source table's goals (`TableScope.decided`). -/
  decidedFormulas : DecidedIn registry.theory true ctx
  /-- **No adjacency**: the context says of no two slots that no step lies between them
  (`adjEdges` of its expansion), so that the trace read off a leaf keeps every such statement of
  the leaf, whatever its order.  Formulas; no obligations of its own: such a statement,
  `∀#k. ¬(#a < #k) ∨ ¬(#k < #b)`, has no guard the witness evaluator reads its time point from, so
  neither the seed nor a source table's goal has one, and the run of `decidedFormulas` without
  them gives it (`adjEdges_eq_nil_of_decided`).  Rests on what `decidedFormulas` rests on. -/
  noAdjacency : adjEdges (readCtx ctx) = []
  /-- **Binders occur**: every binder of a formula occurs in its body, so that opening an
  existential is capture-free and adds a new constraint.  Formulas; the same pieces
  (`binders_keeps`, `binders_rewrites`).  Rests on the seed's binders (`SeedScope.bindersOccur`)
  and those of a source table's goals (`TableScope.binders`). -/
  bindersOccur : BindersIn ctx
  /-- **No fact in a state**: the context stores no fact in a state (`factInState`), so that every
  fact in a state its expansion reads is a premise of one of its nodes (`Node.recordPremise`).
  The loose records; a recorded step, a copy and a case of the table (`noFactInState_keeps`), none
  of which adds one, and both rewrites (`noFactInState_rewrites`).  Rests on the seed having
  formulas only (`SeedScope.formulas`), and a source table's goals formulas and sort conditions
  (`TableScope.goal_formulasAndSortsB`). -/
  noFactInState : NoFactInState ctx
  /-- **No step recorded loosely**: every `ruleAt` of the context's expansion is a node's
  (`NoRule`).  The loose records; not on the framework, with its own proof by one lemma per
  checker (`Reached.noRule`): it goes with the loose constraint kinds.  Rests on the seed having
  formulas only (`SeedScope.formulas`), and a source table's goals formulas and sort conditions
  (`TableScope.goal_formulasAndSortsB`), which record no step loosely
  (`noRule_of_formulasAndSortsB`). -/
  noRule : NoRule ctx
  /-- **Facts recorded loosely are tied**: every fact of a step the context records loosely, next
  to the step's node, is a fact of a node at its slot that every solution of the equations makes
  one with it (`LooseTied`): a premise, a fresh name taken and a fact in a state (copies that
  `splitEq` or `splitAtoms` makes along the equations it adds) are a premise of such a node, and a
  conclusion (the record of a step of a chain) is a conclusion of it.  The loose records; not on
  the framework, with its own proof by one lemma per checker (`Reached.looseTied`): it goes with
  the loose constraint kinds. -/
  looseTied : LooseTied ctx

namespace Invariant

/-- **The invariants on the framework, as one conjunction**: every field but the two of the loose
records that keep their own proofs, the shape tests first, with the formulas decided without
statements that no step lies between two slots, which is `decidedFormulas` and `noAdjacency`. -/
def conjunction (registry : GRuleRegistry Sig) : LocalInv Sig :=
  (shapeInv ShapeTest.scope).and <| (nodesOfRegistryInv registry).and <| takersCoverInv.and <|
    sidesRecordedInv.and <| unifiedInv.and <| kuLoggedInv.and <| noNormalFormInv.and <|
    chainStartsInv.and <| chainsAtKDInv.and <| guardedInv.and <|
    (decidedInv registry.theory false).and <| bindersInv.and <| noFactInStateInv.and <|
    followedInv.and <| startsRecordedInv.and kdRecordedInv

theorem holds_conjunction {registry : GRuleRegistry Sig} {ctx : Ctx Sig} :
    (conjunction registry).Holds ctx ↔ Passes ShapeTest.scope ctx ∧
      NodesOfRegistry registry ctx ∧ TakersCover ctx ∧ SelfSided ctx ∧ UnifiedIn ctx ctx ∧
      KUPremisesLogged ctx ∧ NoNormalFormCondition ctx ∧ ChainStarts ctx ∧ ChainsAtKD ctx ∧
      GuardedIn ctx ∧ DecidedIn registry.theory false ctx ∧ BindersIn ctx ∧ NoFactInState ctx ∧
      Followed ctx ∧ StartsRecorded ctx ∧ KDRecorded ctx := by
  simp only [conjunction, LocalInv.holds_and, holds_nodesOfRegistryInv, holds_takersCoverInv,
    holds_sidesRecordedInv, holds_unifiedInv, holds_kuLoggedInv, holds_noNormalFormInv,
    holds_chainStartsInv, holds_chainsAtKDInv, holds_guardedInv, holds_decidedInv, holds_bindersInv,
    holds_noFactInStateInv, holds_followedInv, holds_startsRecordedInv, holds_kdRecordedInv]
  exact Iff.rfl

theorem toConjunction {registry : GRuleRegistry Sig} {ctx : Ctx Sig} (h : Invariant registry ctx) :
    (conjunction registry).Holds ctx :=
  holds_conjunction.mpr ⟨h.shape, h.nodesOfRegistry, h.takersCover, h.sidesRecorded,
    ⟨h.edgesUnified, h.actionsUnified⟩, h.kuPremisesLogged, h.noNormalForm, h.chainStarts,
    h.chainsAtKD, guardedIn_iff.mpr h.guardedUniversals,
    decidedIn_false_of_adjEdges h.decidedFormulas h.noAdjacency, h.bindersOccur, h.noFactInState,
    h.followed, h.startsRecorded, h.kdRecorded⟩

theorem ofConjunction {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (h : (conjunction registry).Holds ctx) (hr : NoRule ctx) (ht : LooseTied ctx) :
    Invariant registry ctx :=
  have ⟨hs, hn, hc, hsr, hu, hku, hnf, hcs, hck, hg, hd, hb, hfs, hfo, hsr', hkr⟩ :=
    holds_conjunction.mp h
  { shape := hs, nodesOfRegistry := hn, takersCover := hc, sidesRecorded := hsr,
    actionsUnified := hu.2, edgesUnified := hu.1, kuPremisesLogged := hku, noNormalForm := hnf,
    chainStarts := hcs,
    chainsAtKD := hck, followed := hfo, startsRecorded := hsr', kdRecorded := hkr,
    guardedUniversals := guardedIn_iff.mp hg, decidedFormulas := hd.weaken,
    noAdjacency := adjEdges_eq_nil_of_decided hd, bindersOccur := hb, noFactInState := hfs,
    noRule := hr, looseTied := ht }

/-- **Every piece keeps the conjunction**: each conjunct's obligations, on a registry whose rules
pass the shape tests, with the attacker's rules, and whose side conditions are sort conditions on
variables, with evidence that every rule concluding a `KU` logs it and that only `irecv` and the
deconstruction rules conclude `KD`, and with a source table whose leaves keep it. -/
theorem keeps (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (hrules : RulesPass ShapeTest.scope registry)
    (ha : AttackerRulesIn registry) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (hkd : E.kdFromOutputs = true)
    (ht : (conjunction registry).OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table (conjunction registry) := fun p =>
  have h₁ := ht.right
  have h₂ := h₁.right.right
  have h₃ := h₂.right.right
  have h₄ := h₃.right.right
  have h₅ := h₄.right.right
  have h₆ := h₅.right
  Piece.Keeps.and (shape_keeps registry hrules .scope ht.left p) <|
    Piece.Keeps.and (nodesOfRegistry_keeps registry ha h₁.left p) <|
    Piece.Keeps.and (takersCover_keeps registry table p) <|
    Piece.Keeps.and (sidesRecorded_keeps registry hsv h₂.left p) <|
    Piece.Keeps.and (unified_keeps registry h₂.right.left p) <|
    Piece.Keeps.and (kuLogged_keeps registry hku h₃.left p) <|
    Piece.Keeps.and (noNormalForm_keeps registry h₃.right.left p) <|
    Piece.Keeps.and (chainStarts_keeps registry h₄.left p) <|
    Piece.Keeps.and (chainsAtKD_keeps registry h₄.right.left p) <|
    Piece.Keeps.and (guarded_keeps registry h₅.left p) <|
    Piece.Keeps.and (decided_keeps registry h₆.left p) <|
    Piece.Keeps.and (binders_keeps registry h₆.right.left p) <|
    Piece.Keeps.and (noFactInState_keeps registry h₆.right.right.left p) <|
    Piece.Keeps.and (followed_keeps registry h₆.right.right.right.left p) <|
    Piece.Keeps.and (startsRecorded_keeps registry h₆.right.right.right.right.left p)
      (kdRecorded_keeps registry hkd h₆.right.right.right.right.right p)

/-- **Both rewrites keep the conjunction**, over a structural carrier: the shape tests by
themselves, the invariants of the graph for free, and the others where the shape tests hold. -/
theorem rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (conjunction registry).Rewrites registry :=
  (shape_rewrites registry .scope).andWhere <|
    (LocalInv.Rewrites.of_shape (nodesOfRegistryInv_keptByShape registry) rfl).rewritesWhere.and <|
    (takersCover_rewrites registry).rewritesWhere.and <|
    (sidesRecorded_rewrites registry).rewritesWhere.and <|
    (unified_rewrites registry hT).and <|
    (kuLogged_rewrites registry hT).and <|
    (noNormalForm_rewrites registry).rewritesWhere.and <|
    (LocalInv.Rewrites.of_shape chainStartsInv_keptByShape rfl).rewritesWhere.and <|
    (LocalInv.Rewrites.of_shape chainsAtKDInv_keptByShape rfl).rewritesWhere.and <|
    (guarded_rewrites registry hT).and <|
    (decided_rewrites registry hT).and <|
    (binders_rewrites registry hT).and <|
    (noFactInState_rewrites registry).rewritesWhere.and <|
    (LocalInv.Rewrites.of_shape followedInv_keptByShape rfl).rewritesWhere.and <|
    (startsRecorded_rewrites registry hT).and (kdRecorded_rewrites registry hT)

/-- **The leaves of a source table keep the invariant**, and the entries' goals have no
constraint but formulas and sort conditions, which a case leaves out.  The empty table is so. -/
def OnTable (registry : GRuleRegistry Sig) (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, e.goal.formulasAndSortsB = true ∧ ∀ leaf ∈ e.cases, Invariant registry leaf

/-- **A context of formulas and sort conditions that passes the scope's checks keeps the
invariant**, as the scope asks of a seed and of a source table's goal: it has no node, edge,
chain or normal-form condition, no step and no fact recorded loosely, its patterns pass the shape
tests (`passes_scope_of_checks`), and its formulas the checks of their quantifiers and binders
(`Ctx.guardedUniversalsB`, `Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`,
`Ctx.bindersOccurB`). -/
theorem of_checks {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hf : ctx.formulasAndSortsB = true) (hc : ctx.constructorOnlyB = true)
    (hw : ctx.wellFormedB = true) (hn : ctx.unprimedNamesB = true)
    (hg : ctx.guardedUniversalsB = true)
    (he : ctx.guardedExistentialsB registry.theory = true)
    (hd : ctx.decidedUniversalsB registry.theory = true) (hb : ctx.bindersOccurB = true) :
    Invariant registry ctx where
  shape := passes_scope_of_checks hf hc hw hn
  nodesOfRegistry := nodesOfRegistry_of_formulasAndSortsB hf
  takersCover := takersCover_of_formulasAndSortsB hf
  sidesRecorded := selfSided_of_formulasAndSortsB hf
  actionsUnified := (unifiedIn_of_formulasAndSortsB hf).2
  edgesUnified := (unifiedIn_of_formulasAndSortsB hf).1
  kuPremisesLogged := kuPremisesLogged_of_formulasAndSortsB hf
  noNormalForm := noNormalForm_of_formulasAndSortsB hf
  chainStarts := chainStarts_of_formulasAndSortsB hf
  chainsAtKD := chainsAtKD_of_formulasAndSortsB hf
  followed := followed_of_formulasAndSortsB hf
  startsRecorded := startsRecorded_of_formulasAndSortsB hf
  kdRecorded := kdRecorded_of_formulasAndSortsB hf
  guardedUniversals := hg
  decidedFormulas := decidedIn_of_seed he hd
  noAdjacency := adjEdges_eq_nil_of_decided (decidedIn_of_seed he hd)
  bindersOccur := bindersIn_iff.mpr hb
  noFactInState := noFactInState_of_formulasAndSortsB hf
  noRule := noRule_of_formulasAndSortsB hf
  looseTied := looseTied_of_formulasAndSortsB hf

end Invariant

/-- **The invariant holds at every context the checker reaches** from a seed that keeps it, with a
source table whose leaves keep it: one run of the generic theorem on the conjunction
(`Reached.holds`), and the two invariants of the loose records beside it, which read the shape
tests of every context the run reaches.  Over a structural carrier without a table of variants and
without a group, on a registry whose rules pass the shape tests of the scope, with the attacker's
rules, and whose side conditions are sort conditions on variables, with evidence that every rule
concluding a `KU` logs it and that only `irecv` and the deconstruction rules conclude `KD`, where
the data's graph sources are the table's entries. -/
theorem Reached.invariantOn {registry : GRuleRegistry Sig} [E : RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (hkd : E.kdFromOutputs = true) (hD : GraphTable D table)
    (ht : Invariant.OnTable registry table)
    (hseed : Invariant registry ctx₀) (h : Reached registry D ctx₀ ctx) :
    Invariant registry ctx :=
  have hall : ∀ ctx, Reached registry D ctx₀ ctx → (Invariant.conjunction registry).Holds ctx :=
    fun _ hc => hc.holds hv hg hD
      (Invariant.keeps registry hrules (.of_attackerRulesB ha) hsv hku hkd
        fun e he => ⟨(ht e he).1, fun leaf hl => ((ht e he).2 leaf hl).toConjunction⟩)
      (Invariant.rewrites registry hT) hseed.toConjunction
  .ofConjunction (hall _ h)
    (h.noRule hseed.noRule hD fun e he leaf hl => ((ht e he).2 leaf hl).noRule)
    (h.looseTied hT hv hg hseed.looseTied hD
      (fun e he => ⟨(ht e he).1, fun leaf hl => ((ht e he).2 leaf hl).looseTied⟩)
      fun _ hc => (LocalInv.holds_and.mp (hall _ hc)).1)

end Tamalean.Core.Refutation.Search
