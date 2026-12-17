module

public import Tamalean.Metatheory.Search.Invariant.TakersCover
public import Tamalean.Metatheory.Search.Invariant.ChainsAtKD
public import Tamalean.Metatheory.Search.Invariant.DecidedFormulas
public import Tamalean.Metatheory.Search.Invariant.BindersOccur
public import Tamalean.Metatheory.Search.Invariant.KULogged
public import Tamalean.Metatheory.Search.Invariant.Followed
import Tamalean.Metatheory.Search.FormulaMoves
public import Tamalean.Metatheory.Search.Invariant.Unified
public import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
public import Tamalean.Metatheory.Search.Invariant.GuardsArgwise
public import Tamalean.Metatheory.Search.Invariant.SidesRecorded
public import Tamalean.Metatheory.Search.Invariant.NormalConditions
public import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
import Tamalean.Metatheory.Normalized.ConstraintEvalSound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Search.Invariant.Decompositions
public import Tamalean.Metatheory.Search.Invariant.Replacements
public import Tamalean.Metatheory.Search.Invariant.FormulasAside
public import Tamalean.Metatheory.Search.Invariant.Respelled
public import Tamalean.Metatheory.Search.RenamingKeeps

/-!
# The invariants of the contexts the checker reaches

**The central list.**  Every invariant the search maintains at the contexts the plan checker
reaches (`Reached`) is a field of `Invariant`.  Each field's docstring says what it means, the
kind of constraint it constrains (its category, `Category`), the pieces it has an obligation for,
and the conditions of the scope it rests on.  `LIMITATIONS.md` (§6.1) lists the same fields as a
table, and `Test/Search/Completeness.lean` pins their number.

Every field is an invariant of the framework (`Invariant/Pieces.lean`).  Each gives a goodness
of a constraint in a context (`LocalInv`) and one obligation per kind of piece that writes a
category it constrains; the frame rule keeps every other piece (`Piece.keeps_of_framed`).  They run
as one conjunction (`Invariant.conjunction`), in one run of the generic theorem (`Reached.holds`, in
`Reached.invariantOn`).  The shape tests come first, as `LocalInv.RewritesWhere` lets a conjunct's
rewrite obligation read them; the substitution keeps every conjunct for every carrier
(`Invariant.rewrites`): normal forms of the edges, actions and logged `KU` premises, which are
stated modulo the carrier's theory, and the bound variables of formulas, which a substitution
captures nowhere.  So do the replacements
(`Invariant.replaces`): they keep every node, edge, chain and observation, and every solution of
their equations solves those of the context; the side conditions recorded as written are a field
over the carriers without the tables that drop them, and the normal-form conditions a replacement
adds are a variant's, written as the checker writes them.  That no formula says that no step lies
between two slots (`noAdjacency`) has no obligations of its own: the run proves the formulas
decided without such statements, which is the two fields `decidedFormulas` and `noAdjacency`
(`decidedIn_false_of_adjEdges`, `adjEdges_eq_nil_of_decided`).

The checker writes what a case adds, and what a substitution changes, in normal form, so a case is
the case of its pieces or of the substitution respelled: each constraint as it is or in normal
form.  Every conjunct is kept respelled, for every carrier (`Invariant.respells`,
`Invariant/Respelled.lean`): the normal form keeps a constraint's kind, the graph, the value of
every term modulo the theory, the shape tests, and of a formula its skeleton and where its atoms
mention the bound variables.

No field reads a formula of its context that is no atom, nor a negated atom
(`Invariant.readsNoFormula`, `Invariant/FormulasAside.lean`), so a part of a context that keeps
the invariant keeps it without such formulas (`Invariant.of_keepsButFormulas`), and no field but
the shape tests constrains an atom or a sort condition, so atoms that pass the shape tests keep it
in front of a context that keeps it (`Invariant.append_atoms`): the cases of a source table's
entry with seeds, which leave the seeds out with every formula but the atoms that are not
negated, and add the atoms of the existentials their leaf has not opened, keep it so.

So a new invariant is one field here, one conjunct of `Invariant.conjunction` with its line in
`Invariant.keeps`, `Invariant.rewrites`, `Invariant.replaces`, `Invariant.respells` and
`Invariant.readsNoFormula`, its obligations, one row of the table in `LIMITATIONS.md`, and the pinned count.

That a realization of a reached context realizes the seed relates two contexts, so it is no field
(`Reached.holds_seed`, `Invariant/SeedRealized.lean`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- **The invariant of the contexts the checker reaches**, one field per invariant: what the solved
check and the progress lemmas rest on, so that the check does not test it.  Every field holds at
every context the checker reaches from a seed of the scope (`Reached.invariant`), at every leaf
of a source table of the scope (`TableScope.invariant`), and at every case of a graph source of the
scope with its goal behind it (`GraphSource.KeepsInvariant`).  Each field gives its meaning, its
category, the pieces with an obligation (the frame rule keeps the others), and what it rests on
beyond the laws of the carrier's tables of variants (`TableLaws`), the one fact the invariant
reads of the carrier.  The edges, the actions
and the loggings of the `KU` premises are stated over every solution of the equations modulo the
carrier's theory (`Unifies`), and not after the context's definitions, which
change as the context grows: at a leaf that passes the check's condition on equations they give
that edges join and actions are observed after the definitions, as the construction reads the
leaf (`SolvedForm.edgesJoin_of_edgesUnified`, `SolvedForm.actionsObserved_of_actionsUnified`).
A node's conclusions are read off its instance, by the checker and by the construction alike, so
no invariant ties them to anything. -/
structure Invariant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) : Prop where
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
  a step, a recorded step, a `coerce` and a case of a graph source (`nodesOfRegistry_keeps`);
  the substitution keeps a node's rule.  Rests on the registry having the attacker's rules the
  checker builds nodes of (`ModelScope.attacker`). -/
  nodesOfRegistry : NodesOfRegistry registry ctx
  /-- **Instances cover their rules' parameters**: every node has an instance that covers its
  rule's parameters, so that its premises mention only metavariables of its instance.  Nodes; a
  step, a recorded step, a `coerce` and a case of a graph source (`takersCover_keeps`); the
  substitution keeps an instance's length. -/
  takersCover : TakersCover ctx
  /-- **Side conditions recorded**: every node's side conditions are recorded as sort conditions,
  each on a pattern to which every solution of the context's equations, modulo the carrier's
  theory (`Unifies`), gives the normal form of the parameter's pattern (`SelfSided`, which gives at
  a leaf that passes the condition on equations `SidesRecorded`, the form the progress lemmas read:
  `SelfSided.sidesRecorded`).  Nodes; a step, a recorded step, a `coerce` and a case of a graph
  source (`sidesRecorded_keeps`); the substitution, which keeps every normal form
  (`sidesRecorded_rewrites`); a replacement, which drops a sort condition only for one that every
  solution of its equations gives the same normal form, as `sortVariants` does with the condition on
  a variant's result (`sidesRecorded_replaces`).  Rests on every side condition of a rule being a
  sort condition on a variable (`ModelScope.sides`), which a rewrite of a node's instance rewrites
  alike. -/
  sidesRecorded : SelfSided registry.theory ctx
  /-- **Actions observed**: every node's action is observed at the node's slot, as an action to
  which every solution of the context's equations, modulo the carrier's theory (`Unifies`), gives
  the node's action's normal form.  Nodes; one invariant with the edges below (`unifiedInv`): a
  step, a recorded step, a `coerce`, an edge and a case of a graph source (`unified_keeps`), and
  the substitution, which keeps every normal form, for every carrier (`unified_rewrites`). -/
  actionsUnified : ActionsUnified registry.theory ctx
  /-- **Edges joined**: every edge joins a conclusion and a premise to which every solution of the
  context's equations gives one normal form.  Edges; one invariant with the actions above. -/
  edgesUnified : EdgesUnified registry.theory ctx
  /-- **`KU` premises logged before their node**: for every `KU` premise of a node, the context
  observes, at a slot ordered before the node's (by an ordering, an edge or a chain), an action
  to which every solution of the context's equations gives the normal form of the premise's `KU`
  (`KUPremisesLogged`), so that the trace read off a leaf supplies the premise from the step at
  that slot.  Nodes; a step and a recorded step, which log their node's `KU` premises and those of
  the `isend` exploiting an `In` premise (`exploitAt`), a `coerce`, which has none, and a case of
  a graph source (`kuLogged_keeps`); the substitution, for every carrier (`kuLogged_rewrites`).
  Rests on the registry's evidence saying that every rule concluding `KU p` logs it
  (`RegistryEvidence.kuLogged`, which the search's evidence decides by
  `GRuleRegistry.kuLoggedB`: `ModelScope.kuLogged`), and so on a source table's evidence
  (`TableScope.checked`). -/
  kuPremisesLogged : KUPremisesLogged registry.theory ctx
  /-- **Normal-form conditions as the checker writes them**: every normal-form condition is on
  an application whose arguments have normal-form instances under normal values, over a carrier
  with a table of variants or a group (`Constraint.normalShapedB`), so over a carrier with neither
  there is none (`NormalConditions.noNormalForm`).  Normal forms; a variant's case, a construction
  node and a case of a graph source, renamed as the check at the use admits
  (`normalConditions_keeps`); the substitution, which rewrites a condition only by a term with
  normal-form instances (`normalConditions_rewrites`); a replacement, whose conditions are a
  variant's (`normalConditions_replaces`).  Rests on the tables' law
  (`TableLaws.normalApplied`). -/
  normalConditions : NormalConditions registry.theory ctx
  /-- **Chains start at deconstructions**: every chain starts at the slot of a node of `irecv` or
  of a deconstruction rule.  Chains; a chain and a case of a graph source
  (`chainStarts_keeps`). -/
  chainStarts : ChainStarts ctx
  /-- **Chains run between `KD` positions**: every chain runs from a node whose rule concludes a
  `KD` at the chain's conclusion to a node whose rule has a `KD` premise at the chain's premise.
  Chains; a chain and a case of a graph source (`chainsAtKD_keeps`). -/
  chainsAtKD : ChainsAtKD ctx
  /-- **Steps without actions followed**: every node whose rule logs no action, and reads or
  concludes a `KD`, has an edge or a chain from its slot (`Followed`): the checker adds such a
  step for a premise, with the edge into it, or as the start of a chain.  Only such steps, since
  the readers look only at a `KD` a step reads or concludes; a protocol rule does neither, so a
  source may add the step of one that logs nothing with nothing after it.  Nodes; a step and a
  recorded step, which say what their case adds with them (`Piece.Fits`), a `coerce`, which logs
  an action, and a case of a graph source (`followed_keeps`); the substitution keeps a node's rule,
  its edges and its chains. -/
  followed : Followed ctx
  /-- **Universals decided**: every universal is guarded by actions other than the built-in
  `Fresh`, or states that no step lies between two slots, as the check decides it
  (`universalDecided`).
  Formulas; an invariant of formulas (`guardedInv`): a part, an opened existential, the residual
  of an instance and a case of a graph source (`guarded_keeps`), and a substitution, which
  captures nowhere (`guarded_rewrites`).  Rests on the seed's universals (`SeedScope.guarded`). -/
  guardedUniversals : GuardedUniversals ctx
  /-- **Guards bind at argument-wise positions**: every guarded universal binds each binder, in
  the guard that binds it in the order the saturation reads the guards, below no symbol at which
  the carrier is not argument-wise (`Guarded.argwiseB`, `argwiseGate`), so that matching that
  guard modulo the theory binds the binder at its value.  Formulas; an invariant of formulas run
  with the check's reading of universals (`guardsArgwiseInv`): a part, an opened existential, the
  residual of an instance and a case of a graph source (`guardsArgwise_keeps`), and a
  substitution, which captures nowhere (`guardsArgwise_rewrites`); the normal form keeps every
  subterm that mentions a binder with its head (`guardsArgwise_respells`).  Rests on the seed's
  universals (`SeedScope.guardsArgwise`) and those of a source table's starts
  (`TableScope.guardsArgwise`). -/
  guardsArgwise : GuardsArgwiseIn registry.theory ctx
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

namespace Invariant

/-- **The invariants on the framework, as one conjunction**: every field, the shape tests first,
with the formulas decided without statements that no step lies between two slots, which is
`decidedFormulas` and `noAdjacency`. -/
def conjunction (registry : GRuleRegistry Sig) [RegistryCarrier registry] : LocalInv Sig :=
  (shapeInv ShapeTest.scope).and <| (nodesOfRegistryInv registry).and <| takersCoverInv.and <|
    (sidesRecordedInv registry.theory).and <|
    (unifiedInv registry.theory).and <| (kuLoggedInv registry.theory).and <|
    (normalConditionsInv registry.theory).and <|
    chainStartsInv.and <| chainsAtKDInv.and <| guardedInv.and <|
    (guardsArgwiseInv registry.theory).and <|
    (decidedInv registry.theory false).and <| bindersInv.and followedInv

theorem holds_conjunction {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} :
    (conjunction registry).Holds ctx ↔ Passes ShapeTest.scope ctx ∧
      NodesOfRegistry registry ctx ∧ TakersCover ctx ∧
      SelfSided registry.theory ctx ∧
      UnifiedIn registry.theory ctx ctx ∧ KUPremisesLogged registry.theory ctx ∧
      NormalConditions registry.theory ctx ∧
      ChainStarts ctx ∧ ChainsAtKD ctx ∧
      GuardedIn ctx ∧ (GuardsArgwiseIn registry.theory ctx ∧ GuardedIn ctx) ∧
      DecidedIn registry.theory false ctx ∧ BindersIn ctx ∧ Followed ctx := by
  simp only [conjunction, LocalInv.holds_and, holds_nodesOfRegistryInv,
    holds_takersCoverInv,
    holds_sidesRecordedInv, holds_unifiedInv, holds_kuLoggedInv, holds_normalConditionsInv,
    holds_chainStartsInv, holds_chainsAtKDInv, holds_guardedInv, holds_guardsArgwiseInv,
    holds_decidedInv, holds_bindersInv,
    holds_followedInv]
  exact Iff.rfl

theorem toConjunction {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} (h : Invariant registry ctx) :
    (conjunction registry).Holds ctx :=
  holds_conjunction.mpr ⟨h.shape, h.nodesOfRegistry, h.takersCover, h.sidesRecorded,
    ⟨h.edgesUnified, h.actionsUnified⟩, h.kuPremisesLogged, h.normalConditions, h.chainStarts,
    h.chainsAtKD, guardedIn_iff.mpr h.guardedUniversals,
    ⟨h.guardsArgwise, guardedIn_iff.mpr h.guardedUniversals⟩,
    decidedIn_false_of_adjEdges h.decidedFormulas h.noAdjacency, h.bindersOccur,
    h.followed⟩

theorem ofConjunction {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    (h : (conjunction registry).Holds ctx) : Invariant registry ctx :=
  have ⟨hs, hn, hc, hsr, hu, hku, hnf, hcs, hck, hg, ha, hd, hb, hfo⟩ := holds_conjunction.mp h
  { shape := hs, nodesOfRegistry := hn, takersCover := hc, sidesRecorded := hsr,
    actionsUnified := hu.2, edgesUnified := hu.1, kuPremisesLogged := hku, normalConditions := hnf,
    chainStarts := hcs,
    chainsAtKD := hck, followed := hfo, guardedUniversals := guardedIn_iff.mp hg,
    guardsArgwise := ha.1,
    decidedFormulas := hd.weaken, noAdjacency := adjEdges_eq_nil_of_decided hd,
    bindersOccur := hb }

/-- **Every piece keeps the conjunction**: each conjunct's obligations, on a registry whose rules
pass the shape tests, with the attacker's rules, and whose side conditions are sort conditions on
variables, with evidence that every rule concluding a `KU` logs it, and with graph sources whose
cases keep it. -/
theorem keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hrules : RulesPass ShapeTest.scope registry)
    (ha : AttackerRulesIn registry) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (htab : TablesPass ShapeTest.scope registry)
    (hN : TablesNormalApplied registry) (ht : (conjunction registry).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (conjunction registry) := fun p =>
  have h₁ := ht.right
  have h₂ := h₁.right.right
  have h₃ := h₂.right.right
  have h₄ := h₃.right.right
  have h₅ := h₄.right.right
  have h₆ := h₅.right
  have h₇ := h₆.right
  Piece.Keeps.and (shape_keeps registry hrules .scope htab ht.left p) <|
    Piece.Keeps.and (nodesOfRegistry_keeps registry ha h₁.left p) <|
    Piece.Keeps.and (takersCover_keeps registry sources p) <|
    Piece.Keeps.and (sidesRecorded_keeps registry hsv h₂.left p) <|
    Piece.Keeps.and (unified_keeps registry h₂.right.left p) <|
    Piece.Keeps.and (kuLogged_keeps registry hku h₃.left p) <|
    Piece.Keeps.and (normalConditions_keeps registry hN h₃.right.left p) <|
    Piece.Keeps.and (chainStarts_keeps registry h₄.left p) <|
    Piece.Keeps.and (chainsAtKD_keeps registry h₄.right.left p) <|
    Piece.Keeps.and (guarded_keeps registry h₅.left p) <|
    Piece.Keeps.and (guardsArgwise_keeps registry h₆.left p) <|
    Piece.Keeps.and (decided_keeps registry h₇.left p) <|
    Piece.Keeps.and (binders_keeps registry h₇.right.left p)
      (followed_keeps registry h₇.right.right p)

/-- The invariants of the graph read no equation, of terms or of slots: a node's rule, the node at
a chain's slots, an edge or a chain from a node's slot. -/
theorem nodesOfRegistryInv_readsNoEquation (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    (nodesOfRegistryInv registry).ReadsNoEquation :=
  LocalInv.ReadsNoEquation.of_const fun h => h

theorem chainStartsInv_readsNoEquation : (chainStartsInv (Sig := Sig)).ReadsNoEquation :=
  fun h hC s k t l hc => by
    obtain ⟨n, hn, hr⟩ := h s k t l hc
    exact ⟨n, hC _ hn (by simp [Constraint.cat]) (fun _ _ h => by cases h), hr⟩

theorem chainsAtKDInv_readsNoEquation : (chainsAtKDInv (Sig := Sig)).ReadsNoEquation :=
  fun h hC s k t l hc => by
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h s k t l hc
    exact ⟨⟨n, hC _ hn (by simp [Constraint.cat]) (fun _ _ h => by cases h), hk⟩, m,
      hC _ hm (by simp [Constraint.cat]) (fun _ _ h => by cases h), hl⟩

theorem followedInv_readsNoEquation : (followedInv (Sig := Sig)).ReadsNoEquation :=
  fun h hC s n hc ha hkd => by
    obtain ⟨k, t, l, h' | h'⟩ := h s n hc ha hkd
    · exact ⟨k, t, l, .inl (hC _ h' (by simp [Constraint.cat]) (fun _ _ h => by cases h))⟩
    · exact ⟨k, t, l, .inr (hC _ h' (by simp [Constraint.cat]) (fun _ _ h => by cases h))⟩

/-- **The substitution keeps the conjunction**, for every carrier: the shape tests by themselves,
the invariants of the graph for free, the edges, the actions, the logged `KU` premises and the side
conditions because it keeps every normal form, and the invariants of formulas because it captures
nowhere. -/
theorem rewrites (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : (conjunction registry).Rewrites registry :=
  (shape_rewrites registry).andWhere <|
    (LocalInv.Rewrites.of_shape (nodesOfRegistryInv_keptByShape registry)
      (nodesOfRegistryInv_keptBySlots registry) rfl
      (nodesOfRegistryInv_readsNoEquation registry)).rewritesWhere.and <|
    (takersCover_rewrites registry).rewritesWhere.and <|
    (sidesRecorded_rewrites registry).rewritesWhere.and <|
    (unified_rewrites registry).rewritesWhere.and <|
    (kuLogged_rewrites registry).rewritesWhere.and <|
    (normalConditions_rewrites registry).rewritesWhere.and <|
    (LocalInv.Rewrites.of_shape chainStartsInv_keptByShape chainStartsInv_keptBySlots rfl
      chainStartsInv_readsNoEquation).rewritesWhere.and <|
    (LocalInv.Rewrites.of_shape chainsAtKDInv_keptByShape chainsAtKDInv_keptBySlots rfl
      chainsAtKDInv_readsNoEquation).rewritesWhere.and <|
    (guarded_rewrites registry).and <|
    (guardsArgwise_rewrites registry).and <|
    (decided_rewrites registry).and <|
    (binders_rewrites registry).and
      (LocalInv.Rewrites.of_shape followedInv_keptByShape followedInv_keptBySlots rfl
        followedInv_readsNoEquation).rewritesWhere

/-- **Every replacement keeps the conjunction**, for every carrier: the shape tests where the
context passes them, the invariants of the graph and of formulas for free, the edges, the
actions, the logged `KU` premises and the side conditions because every solution of the
replacement's equations solves those of its context, and the normal-form conditions because
those it adds are a variant's, written as the checker writes them. -/
theorem replaces (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : (conjunction registry).Replaces registry :=
  .and (shape_replaces registry) <| .and (nodesOfRegistry_replaces registry) <|
    .and (takersCover_replaces registry) <| .and (sidesRecorded_replaces registry) <|
    .and (unified_replaces registry) <| .and (kuLogged_replaces registry) <|
    .and (normalConditions_replaces registry) <| .and (chainStarts_replaces registry) <|
    .and (chainsAtKD_replaces registry) <| .and (LocalInv.ofFormulas_replaces registry) <|
    .and (LocalInv.ofFormulas_replaces registry) <|
    .and (LocalInv.ofFormulas_replaces registry) <|
    .and (LocalInv.ofFormulas_replaces registry) <|
    (followed_replaces registry)

/-- **The marking of a construction node keeps the conjunction**, for every carrier: its condition
passes the shape tests where the context does, and is one as the checker writes it, and no other
conjunct constrains a normal-form condition. -/
theorem marks (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : (conjunction registry).Marks registry :=
  .and (shape_marks registry) <| .and (.of_cats rfl) <| .and (.of_cats rfl) <|
    .and (.of_cats rfl) <| .and (.of_cats rfl) <| .and (.of_cats rfl) <|
    .and (normalConditions_marks registry) <| .and (.of_cats rfl) <| .and (.of_cats rfl) <|
    .and (.of_cats rfl) <| .and (.of_cats rfl) <| .and (.of_cats rfl) (.of_cats rfl)

/-- **The conjunction is kept respelled**, for every carrier: with each constraint as it is or
in normal form, as the checker writes a case (`Respelled`), each conjunct holds where it held. -/
theorem respells (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (conjunction registry).Respells registry.theory :=
  .and (shape_respells _) <| .and (nodesOfRegistry_respells registry _) <|
    .and (takersCover_respells _) <| .and (sidesRecorded_respells _) <|
    .and (unified_respells _) <| .and (kuLogged_respells _) <|
    .and (normalConditions_respells _) <| .and (chainStarts_respells _) <|
    .and (chainsAtKD_respells _) <| .and (guarded_respells _) <|
    .and (guardsArgwise_respells _) <|
    .and (decided_respells _ false) <| .and (binders_respells _) (followed_respells _)

/-- **No conjunct reads a formula of its context that is no atom**: each reads atoms, sort and
normal-form conditions and the graph, or tests a formula by itself
(`Invariant/FormulasAside.lean`). -/
theorem readsNoFormula (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : (conjunction registry).ReadsNoFormula :=
  open LocalInv.ReadsNoFormula in
  and (shapeInv_readsNoFormula _) <| and (nodesOfRegistryInv_readsNoFormula _) <|
    and takersCoverInv_readsNoFormula <| and sidesRecordedInv_readsNoFormula <|
    and unifiedInv_readsNoFormula <| and kuLoggedInv_readsNoFormula <|
    and normalConditionsInv_readsNoFormula <| and chainStartsInv_readsNoFormula <|
    and chainsAtKDInv_readsNoFormula <| and guardedInv_readsNoFormula <|
    and LocalInv.readsNoFormula_ofFormulas <|
    and (decidedInv_readsNoFormula false) <| and bindersInv_readsNoFormula
      followedInv_readsNoFormula

/-- **A part of a context that keeps the invariant keeps it, where it keeps every constraint but
formulas that are no atoms and negated atoms** (`KeepsButFormulas`): no conjunct reads such a
formula (`Invariant.readsNoFormula`).  The cases of a source table's entry, which leave its seeds
out of the plan's leaves, and with seeds every formula but the atoms that are not negated, keep it
so (`SourceEntry.invariant_unseed`). -/
theorem of_keepsButFormulas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C C' : Ctx Sig}
    (h : Invariant registry C) (hsub : ∀ c ∈ C', c ∈ C) (hk : KeepsButFormulas C C') :
    Invariant registry C' :=
  .ofConjunction <| LocalInv.holds_of_keepsButFormulas (readsNoFormula registry) h.toConjunction
    hsub hk

/-- **Atoms and sort conditions that pass the shape tests keep the invariant in front of a context
that keeps it**: no conjunct but the shape tests constrains an equation, an action, a time atom or a
sort condition, and goodness only grows with the context.  The atoms a case of an entry with seeds
adds, of the existentials its leaf has not opened, are such (`SourceEntry.invariant_unseed`). -/
theorem append_atoms {registry : GRuleRegistry Sig} [RegistryCarrier registry] {X ctx : Ctx Sig}
    (hX : ∀ d ∈ X, d.passes ShapeTest.scope = true ∧
      (d.cat = .equation ∨ d.cat = .action ∨ d.cat = .time ∨ d.cat = .sort))
    (h : Invariant registry ctx) : Invariant registry (X ++ ctx) :=
  .ofConjunction <| (conjunction registry).holds_append h.toConjunction fun d hd => by
    obtain ⟨hp, hc⟩ := hX d hd
    refine ⟨hp, LocalInv.off _ ?_⟩
    rcases hc with hc | hc | hc | hc <;> rw [hc] <;> rfl

/-- **Two contexts that keep the invariant keep it together**: goodness only grows with the
context. -/
theorem append {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X ctx : Ctx Sig} (hX : Invariant registry X)
    (h : Invariant registry ctx) : Invariant registry (X ++ ctx) :=
  .ofConjunction <| (conjunction registry).holds_append h.toConjunction fun d hd =>
    (conjunction registry).mono (hX.toConjunction d hd) fun _ hc => List.mem_append_left _ hc

/-- **A context without nodes, edges and chains that passes the scope's checks keeps the
invariant**, as the scope asks of a seed, the step case of an induction among them, and of a source
table's goal, which may say that an application is irreducible: its patterns pass the shape tests
(`passes_scope_of_checks`), its normal-form conditions are as the checker writes them
(`Constraint.normalShapedB`), and its formulas pass the checks of their quantifiers and binders
(`Ctx.guardedUniversalsB`, `Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`,
`Ctx.guardsArgwiseB`, `Ctx.bindersOccurB`). -/
theorem of_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    (hf : ctx.withoutGraphB = true) (hnc : ctx.all (·.normalShapedB registry.theory) = true)
    (hc : ctx.constructorOnlyB = true)
    (hw : ctx.wellFormedB = true) (hn : ctx.unprimedNamesB = true)
    (hg : ctx.guardedUniversalsB = true)
    (he : ctx.guardedExistentialsB registry.theory = true)
    (hd : ctx.decidedUniversalsB registry.theory = true)
    (ha : ctx.guardsArgwiseB registry.theory = true) (hb : ctx.bindersOccurB = true) :
    Invariant registry ctx where
  shape := passes_scope_of_checks hf hc hw hn
  nodesOfRegistry := nodesOfRegistry_of_withoutGraphB hf
  takersCover := takersCover_of_withoutGraphB hf
  sidesRecorded := selfSided_of_withoutGraphB hf
  actionsUnified := (unifiedIn_of_withoutGraphB hf).2
  edgesUnified := (unifiedIn_of_withoutGraphB hf).1
  kuPremisesLogged := kuPremisesLogged_of_withoutGraphB hf
  normalConditions := List.all_eq_true.mp hnc
  chainStarts := chainStarts_of_withoutGraphB hf
  chainsAtKD := chainsAtKD_of_withoutGraphB hf
  followed := followed_of_withoutGraphB hf
  guardedUniversals := hg
  guardsArgwise := guardsArgwiseIn_of_seed ha
  decidedFormulas := decidedIn_of_seed he hd
  noAdjacency := adjEdges_eq_nil_of_decided (decidedIn_of_seed he hd)
  bindersOccur := bindersIn_iff.mpr hb

end Invariant

/-- **The cases of a graph source keep the invariant**: it is an action source each of whose
cases records a step at its goal's slot (`GraphSource.RecordsGoalStep`: its goal has no constraint
but formulas, sort conditions and normal-form conditions, and every case has a node at the slot of
the goal's action),
every case it gives, at every use and in every using context, keeps the invariant with the
goal behind it, and, over a carrier with the certificate's laws, brings its normal-form conditions
at heads where the carrier keeps a normal application under renaming, or at its goal's heads
(`GraphSource.HeadsKept`).  A case is a fragment of a context that may read its goal (the action
the goal logs, say), and a use puts it in front of a context that has the goal, renamed
(`GraphSource.goalAt`).  So a case at a use keeps the invariant of the context it is put in front
of (`Piece.imported`).  An entry of a source table of the scope has it, its leaves being contexts
the checker reaches from its goal (`TableScope.keepsInvariant`); a source that gives no case has
it once its goal is an action with formulas and sort conditions only
(`GraphSource.KeepsInvariant.of_noCases`); and a source each of whose cases, with the goal behind it, is built of parts
that fit has it (`GraphSource.KeepsInvariant.ofParts`, `CaseParts.lean`), as the exposure
analysis (`Exposure.graphSource_keepsInvariant`). -/
structure _root_.Tamalean.Engine.Refutation.Checker.GraphSource.KeepsInvariant
    (registry : GRuleRegistry Sig) [RegistryCarrier registry] (g : GraphSource Sig) : Prop
    extends g.RecordsGoalStep where
  /-- Every case, with the goal behind it, keeps the invariant. -/
  keeps : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, Invariant registry (leaf ++ g.goal)
  /-- **Every case brings its normal-form conditions at heads where the carrier keeps a normal
  application under renaming, or at the heads of the goal's own conditions**
  (`GraphSource.HeadsKept`), over a carrier whose tables of variants have their laws and the law
  at the heads of their normal-form patterns (the certificate's `tables` and `heads`).  The trace
  read off a solved leaf meets the leaf's conditions at such heads only
  (`SolvedForm.SolvedPre.holdsB_irreducible`), and a leaf the search reaches has its conditions
  there where every graph source brings its own there (`OpenReachable.normalHeadsKept`): a case
  with `irreducible (mult(?0, ?1))` over Diffie–Hellman would let a solved leaf carry a condition
  the built trace fails.  A source whose cases bring no normal-form condition has it whatever the
  carrier (`GraphSource.KeepsInvariant.of_noCases`, `GraphSource.KeepsInvariant.ofParts`); an
  entry of a source table of the scope has it by its certificate (`TableScope.headsKept`). -/
  headsKept : TableLaws registry → registry.theory.TableHeadsKept → g.HeadsKept registry.theory

/-- **A source that gives no case keeps the invariant**, where it is an action source whose goal
has no constraint but formulas, sort conditions and normal-form conditions: there is no case to
keep it, none to record a step, and none to bring a normal-form condition. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.GraphSource.KeepsInvariant.of_noCases
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {g : GraphSource Sig} (ha : g.premise = none)
    (hg : g.goal.formulasSortsAndNormalB = true)
    (hc : ∀ u ctx cs, g.cases u ctx = some cs → cs = []) :
    g.KeepsInvariant registry where
  action := ha
  goal := hg
  step u ctx cs hcs leaf hl := by
    rw [hc u ctx cs hcs] at hl
    nomatch hl
  keeps u ctx cs hcs leaf hl := by
    rw [hc u ctx cs hcs] at hl
    nomatch hl
  headsKept _ _ u ctx cs hcs leaf hl := by
    rw [hc u ctx cs hcs] at hl
    nomatch hl

/-- **Graph sources whose cases keep the invariant keep each conjunct's**, in the form the
framework reads (`LocalInv.OnSources`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.GraphSource.KeepsInvariant.onSources
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] {sources : List (GraphSource Sig)}
    (h : ∀ g ∈ sources, g.KeepsInvariant registry) :
    (Invariant.conjunction registry).OnSources sources := fun g hg =>
  ⟨(h g hg).goal, fun u ctx cs hcs leaf hl => ((h g hg).keeps u ctx cs hcs leaf hl).toConjunction⟩

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The invariant holds at every context the checker reaches** from a seed that keeps it, with
graph sources whose cases keep it: one run of the generic theorem on the conjunction
(`Reached.holds`), whose rewrites, replacements and respellings keep it for every carrier
(`Invariant.rewrites`, `Invariant.replaces`, `Invariant.respells`).  Where the carrier's tables of
variants have their laws (`TableLaws`), on a registry whose rules pass the shape tests of the
scope, with the attacker's rules, and whose side conditions are sort conditions on variables, with
evidence that every rule concluding a `KU` logs it, where every graph source of the data keeps the
invariant (`GraphSource.KeepsInvariant`): an entry of a source table, or another source.  The
checker writes what it adds in normal form, over Diffie–Hellman too; no context need be in normal
form. -/
theorem Reached.invariantOn {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (ht : TableLaws registry) (hrules : RulesPass ShapeTest.scope registry)
    (ha : registry.attackerRulesB = true) (hsv : registry.sidesOnVariablesB = true)
    (hku : E.kuLogged = true) (hD : ∀ g ∈ D.graphSources, g.KeepsInvariant registry)
    (hseed : Invariant registry ctx₀) (h : Reached registry D ctx₀ ctx) :
    Invariant registry ctx :=
  .ofConjunction (h.holds ht (fun g hg => (hD g hg).action)
    (Invariant.keeps registry hrules (.of_attackerRulesB ha) hsv hku ht.tablesPass
      ht.normalApplied (GraphSource.KeepsInvariant.onSources hD))
    (Invariant.rewrites registry) (Invariant.replaces registry) (Invariant.marks registry)
    (Invariant.respells registry) hseed.toConjunction)

end Tamalean.Engine.Refutation.Search
