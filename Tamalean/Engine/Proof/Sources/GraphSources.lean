module

public import Tamalean.Engine.Proof.Sources.SourceCases
public import Tamalean.Engine.Proof.Checker.NodeEq

/-!
# Graph sources: a goal and its cases, each a part of a constraint graph

Tamarin solves a goal by a precomputed source where one applies (`solveWithSource`,
`Theory/Constraint/Solver/Sources.hs`): the source's goal is matched against the goal, and each
case of the source, a constraint system, is added at the match.  Its goals are of two kinds: an
action `KU(m)` at a node, and a premise of a node (`PremiseG`).

A **graph source** (`GraphSource`) is that: a goal and its cases.  The goal is a context whose
first constraint says where the source applies:

* an **action goal** (`GraphSource.premise` is `none`): an action, `KU(q)` for a source of the
  attacker's knowledge, logged at the goal's slot, where the using context has no node;
* a **premise goal** (`some l`): a node at the goal's slot, whose premise at position `l` the
  source solves, Tamarin's `PremiseG`.

The goal's other constraints are what the source asks of a use, as an entry of a source table's
goal does: sort conditions and normal-form conditions on its metavariables.  A **case** is a
fragment of a context over the goal's metavariables and slots and over local ones from the goal's
ceilings up: nodes at local slots, their premises exploited, with their side conditions and
actions; edges and chains among them; `KU` actions with orderings; equations and sort conditions.
That is what the leaf of a table entry has (`SourceEntry.cases`).  The cases a source gives may
depend on the use and on the using context (`GraphSource.cases`); `none` says that the source
declines there, as the guard of an entry does.

**A use** of the goal (`EntryUse`) gives each metavariable of the goal a pattern of the using
context and each slot of the goal a slot of it: at an action goal, the match of the goal's action
against the action (`GraphSource.useAtAction?`); at a premise goal, the match of the goal's node's
instance against that of the node at the premise's slot (`GraphSource.useAtPremise?`).  A case is
renamed at the use as an entry's case is (`GraphSource.caseAt`, with `useSubst` and `useSlots`):
a name of the goal becomes the use's, any other moves above the using context's supply, and the
constraints that are the goal's own are left out, the using context having them.  A metavariable
of a case below the goal's ceiling that the goal does not have is no name of the using context: it
moves above the supply too, and so does one the goal has only under its normal-form conditions,
which the check may find after the context's definitions, by value (`goalMetas`).  Tamarin renames
a whole source apart from the constraint system before it unifies the goal (`refineWithSource`,
`Theory/Constraint/Solver/Sources.hs`).

**The check at a use** is that of an entry (`GraphSource.appliesAt`, as `SourceEntry.appliesAt`):
the goal occurs at the use (`GraphSource.goalAt`), the use is below the supply, and the renaming
is safe for every case.  A node of the goal is found among the using context's nodes, every other
constraint in the context's expansion (`Constraint.foundInCtx`), which has no node; a normal-form
condition of the goal may be found after the context's definitions instead
(`Constraint.foundAfterDefs`): the `KU(exp(?0, ?1))` entry's condition at `KU('g'^(~a*~b))`, where
a split on the variants of `exp` wrote `irreducible exp('g', ?x)` with `?x = ~a*~b`.  The source's
own test, its guard, is in its cases: it only makes the source decline.

**The checker reads a list of graph sources** (`CriteriaData.graphSources`): `solveAction` at a
slot without a node takes the cases of the first source with an action goal that applies there
(`graphActionCases?`), and `solvePremise` the cases of the first source with a premise goal that
applies at the premise (`graphPremiseCases?`); `none` leaves the goal to the rules
(`checkReductionFromG`, `RedundancyChecker.lean`).

**A table entry is a graph source** (`SourceEntry.toGraphSource`): its goal, as an action goal or
as the premise goal of the node it starts with, and its cases (its open leaves, without its
seeds) where its guard holds.  Its certificate as a graph source follows from its own
(`SourceEntry.graphExtendsOn`).  A model's source table reaches the checker so, as graph sources
(`SourceEntry.graphSources`), and only so.  An entry of a premise goal, a premise of a rule, is a
premise source at the position its plan solves first (`SourceEntry.premise?`): a table of them
reaches the checker as graph sources of their goals' kinds (`SourceEntry.graphSourcesWithPremises`),
the counterpart of Tamarin's sources of protocol facts.

The certificate of a graph source (`GraphSource.ExtendsOn`) and the covering of its goal by the
cases the checker reads are in `GraphSourcesSound.lean`; a table entry's certificate as a graph
source is in `SourceCasesSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What a use reads of a case of a source**, read off the source alone (`CaseData.of`): what
the case adds (`kept`), of that the constraints the check at a use asks about (`asked`), the
ceiling of its local metavariables (`termCeil`) and its slot ceiling (`slotCeil`).  A registered
table gives them as literal data (`SourceEntry.graphSourcesD`), so that the kernel reads them at
a use instead of computing them from the leaf in every declaration that uses the source. -/
structure CaseData (Sig : GProtocolSignature) where
  kept : Ctx Sig
  asked : Ctx Sig
  termCeil : Nat
  slotCeil : Nat

/-- **The data of a case that adds `kept`**, for the goal `goal` (`CaseData`). -/
def CaseData.ofKept (goal kept : Ctx Sig) : CaseData Sig :=
  ⟨kept, kept.filter Constraint.asksSafe,
    metaCeil ((kept.flatMap Constraint.termMetas).filter fun m => !(goalMetas goal).contains m),
    ctxSlotCeil kept⟩

/-- **The data of the case of the leaf `leaf`**, for the goal `goal`: what it adds is the leaf's
constraints but the goal's and the records of opened existentials (`GraphSource.kept`). -/
def CaseData.of (goal leaf : Ctx Sig) : CaseData Sig :=
  CaseData.ofKept goal (leaf.filter fun c => !goal.contains c && !c.isSolved)

/-- **A graph source**: a goal, where the source applies, and its cases at a use. -/
structure GraphSource (Sig : GProtocolSignature) where
  /-- The goal: an action logged at a slot, or a node at a slot, first; then the conditions a use
  must meet. -/
  goal : Ctx Sig
  /-- The position of the premise the source solves, for a premise goal, whose first constraint
  is the node; `none` for an action goal, whose first constraint is the action. -/
  premise : Option Nat := none
  /-- The cases at a use in a using context, each a fragment of a context over the goal's names
  and local names from the goal's ceilings up; `none` where the source declines. -/
  cases : EntryUse Sig → Ctx Sig → Option (List (Ctx Sig))
  /-- **What the checker reads of the cases at a use** (`CaseData`, `casesAt?`): computed from
  the cases by default, and literal data where a table is registered
  (`SourceEntry.graphSourcesD`). -/
  prepared : EntryUse Sig → Ctx Sig → Option (List (CaseData Sig)) :=
    fun u ctx => (cases u ctx).map (List.map (CaseData.of goal))
  /-- The data are those of the cases. -/
  prepared_eq : ∀ u ctx, prepared u ctx = (cases u ctx).map (List.map (CaseData.of goal)) := by
    intros; rfl

/-- **A constraint of a goal is found in the using context**: a node among the context's nodes,
any other in the context's expansion, as `Constraint.foundIn` finds it there.  The expansion has
no node: it drops them. -/
def Constraint.foundInCtx (ctx : Ctx Sig) (c : Constraint Sig) : Bool :=
  if c.isNode then ctx.contains c else c.foundIn ctx.expand

namespace GraphSource

/-- The action of an action goal, with its slot: the goal's first constraint. -/
def goalAction? (g : GraphSource Sig) : Option (GActionPattern Sig × TimeMetaId) :=
  match g.premise, g.goal with
  | none, .formula (.atom true (.action A s)) :: _ => some (A, s)
  | _, _ => none

/-- The node of a premise goal, with its slot and the position of the premise: the goal's first
constraint. -/
def goalPremise? (g : GraphSource Sig) : Option (TimeMetaId × Node Sig × Nat) :=
  match g.premise, g.goal with
  | some l, .node s n :: _ => some (s, n, l)
  | _, _ => none

/-- **The use of an action source at the action `A` logged at `s`**: the match of the goal's
action against `A` (`matchActionPat`) for the metavariables, and `s` for the goal's slot; `none`
where the goal's action does not match `A`, and for a premise source. -/
def useAtAction? (g : GraphSource Sig) (A : GActionPattern Sig) (s : TimeMetaId) :
    Option (EntryUse Sig) :=
  match g.goalAction? with
  | some (A₀, s₀) => (matchActionPat A₀ A []).map fun σ => ⟨σ, [(s₀, s)]⟩
  | none => none

/-- **The use of a premise source at premise `l` of the node `n` at `t`**: the match of the
instance of the goal's node against `n`'s, parameter by parameter (`matchTermPatList`), for the
metavariables, and `t` for the goal's slot; `none` at another position, where the instances do
not match, and for an action source.  Whether `n` is the goal's node renamed is the check at the
use (`goalAt`). -/
def useAtPremise? (g : GraphSource Sig) (n : Node Sig) (t : TimeMetaId) (l : Nat) :
    Option (EntryUse Sig) :=
  match g.goalPremise? with
  | some (s₀, n₀, l₀) =>
      if l₀ = l then (matchTermPatList n₀.inst n.inst []).map fun σ => ⟨σ, [(s₀, t)]⟩ else none
  | none => none

/-- **The renaming of a case at a use**, in a context whose supply is `next`: a metavariable of
the goal (`goalMetas`: one the goal has free outside its normal-form conditions) or a slot of the
goal (below its slot ceiling) becomes the use's; every other metavariable moves up by the supply,
and a local slot from the goal's slot ceiling up to the supply (`useSubst`, `useSlots`), as for an
entry (`SourceEntry.renameAt`). -/
def renameAt (g : GraphSource Sig) (next : Supply) (u : EntryUse Sig) :
    Constraint Sig → Constraint Sig :=
  Constraint.rename (useSubst u.termOf (goalMetas g.goal) next.term)
    (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot)

/-- **What a case adds, of a leaf**: the leaf's constraints but those that are the goal's, which
the using context has (`goalAt`), and the records of the existentials the leaf opened
(`Constraint.solved`), as for an entry (`SourceEntry.kept`).  It is read off the source alone,
before any renaming: the kernel decides it once for a leaf, not at every use. -/
def kept (g : GraphSource Sig) (leaf : Ctx Sig) : Ctx Sig :=
  leaf.filter fun c => !g.goal.contains c && !c.isSolved

/-- **What a case adds of a leaf** (`kept`): the leaf's constraints that are none of
the goal's and no record of an opened existential. -/
theorem mem_kept {g : GraphSource Sig} {leaf : Ctx Sig} {c : Constraint Sig} :
    c ∈ g.kept leaf ↔ c ∈ leaf ∧ c ∉ g.goal ∧ c.isSolved = false := by
  simp [kept, List.mem_filter]

/-- What a case adds of a leaf is a part of the leaf. -/
theorem mem_of_mem_kept {g : GraphSource Sig} {leaf : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ g.kept leaf) : c ∈ leaf :=
  (List.mem_filter.mp h).1

/-- **A constraint a case adds at a use is one of the leaf's, renamed**: the form in which the
proofs about a case read its constraints. -/
theorem exists_of_mem_kept_map {g : GraphSource Sig} {leaf : Ctx Sig}
    {ren : Constraint Sig → Constraint Sig} {d : Constraint Sig}
    (h : d ∈ (g.kept leaf).map ren) : ∃ c, c ∈ leaf ∧ ren c = d := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  exact ⟨c, (List.mem_filter.mp hc).1, rfl⟩

/-- **A constraint of a leaf that is none of the goal's and no record of an opened existential is
in the case, renamed.** -/
theorem mem_kept_map {g : GraphSource Sig} {leaf : Ctx Sig}
    (ren : Constraint Sig → Constraint Sig) {c : Constraint Sig}
    (hc : c ∈ leaf) (hg : c ∉ g.goal) (hs : c.isSolved = false) :
    ren c ∈ (g.kept leaf).map ren :=
  List.mem_map_of_mem (mem_kept.mpr ⟨hc, hg, hs⟩)

/-- **What the check of a case at a use reads** (`casesSafe`): of what the case adds (`kept`),
the constraints a renaming can be unsafe for (`Constraint.asksSafe`): the formulas that are no
atoms and the normal-form conditions.  It is read off the source alone, once for a leaf. -/
def asked (g : GraphSource Sig) (leaf : Ctx Sig) : Ctx Sig :=
  (g.kept leaf).filter Constraint.asksSafe

/-- **The ceiling of the local metavariables of what a case adds** (`kept`): of those that are
none of the goal's (`goalMetas`), which the renaming at a use moves up by the supply
(`useSubst`).  It is read off the source alone. -/
def localTermCeil (g : GraphSource Sig) (leaf : Ctx Sig) : Nat :=
  metaCeil (((g.kept leaf).flatMap Constraint.termMetas).filter fun m =>
    !(goalMetas g.goal).contains m)

/-- **The supply of a case at a use**, in a context whose supply is `next`: above every name of
the case, and read off the source alone, where the ceilings of the renamed constraints would be
a scan of all of them, with every substitution done, at every use.  The renaming at the use
(`renameAt`) gives a name of the goal the use's, which is below `next` (`useBelow`), moves every
other metavariable up by `next.term`, so below `next.term` plus the ceiling of those
(`localTermCeil`), and moves a local slot, from the goal's slot ceiling up, to `next.slot` and
up; a variable that a binder of a formula shadows stays, below the goal's ceiling or among the
local ones, and a slot so below the case's slot ceiling.  Where the supply is above the source's
own names, as it is in a plan, this is the supply raised above the renamed constraints
(`Supply.over`). -/
def caseSupply (g : GraphSource Sig) (next : Supply) (leaf : Ctx Sig) : Supply :=
  ⟨max (next.term + g.localTermCeil leaf) (ctxTermCeil g.goal),
    max (next.slot + (ctxSlotCeil (g.kept leaf) - ctxSlotCeil g.goal))
      (ctxSlotCeil (g.kept leaf))⟩

/-- **A case at a use**: what the case adds (`kept`: its constraints but the goal's and the
records of opened existentials), renamed (`renameAt`), in front of the context, each in normal
form (`Supply.case`), with the supply above them that the source gives (`caseSupply`), as for an
entry (`SourceEntry.caseAt`).  The constraints are chosen before the renaming, so the case's
`k`-th constraint is read without renaming the others; a constraint that becomes one of the goal's
only through the renaming stays, a copy of one the using context has. -/
def caseAt (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (leaf : Ctx Sig) : Supply × Ctx Sig :=
  (g.caseSupply next leaf, (next.case T ((g.kept leaf).map (g.renameAt next u)) ctx).2)

/-- **The metavariables of the goal under its normal-form conditions**, as for an entry
(`SourceEntry.normalMetas`): the use's pattern for each of them has a normal-form instance where
the using context has the condition as written (`knownMetas`). -/
def normalMetas (g : GraphSource Sig) : List TermMetaId :=
  (irreducibles g.goal).flatMap (·.metas)

/-- **The metavariables of the goal under its normal-form conditions that the using context has
as written** (`knownMetasAt`), renamed by the use, as for an entry (`SourceEntry.knownMetas`). -/
def knownMetas (g : GraphSource Sig) (ctx : Ctx Sig) (u : EntryUse Sig) : List TermMetaId :=
  knownMetasAt g.goal ctx u.termOf

/-- **The goal occurs at the use**: every constraint of the goal, with the goal's metavariables
and slots replaced by the use's, is found in the using context (`Constraint.foundInCtx`: a node
among its nodes, any other in its expansion), and that replacement means what it says
(`Constraint.renameSafe`, with the metavariables under the goal's normal-form conditions that the
context has as written, `knownMetas`); or the constraint is a normal-form condition the context
has after its definitions (`Constraint.foundAfterDefs`). -/
def goalAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (g : GraphSource Sig)
    (ctx : Ctx Sig) (u : EntryUse Sig) : Bool :=
  let known := g.knownMetas ctx u
  g.goal.all fun c =>
    (c.renameSafe registry.theory u.termOf u.slotOf known &&
      (c.rename u.termOf u.slotOf).foundInCtx ctx) ||
    c.foundAfterDefs registry.theory ctx u.termOf

/-- **The use is below the supply**, as for an entry (`SourceEntry.useBelow`): so the local names
of a case, moved above the supply, meet none of the use's. -/
def useBelow (g : GraphSource Sig) (next : Supply) (u : EntryUse Sig) : Bool :=
  ((List.range (ctxTermCeil g.goal)).all fun m =>
      (u.termOf ⟨m⟩).metas.all fun y => decide (y.val < next.term))
    && (List.range (ctxSlotCeil g.goal)).all fun x => decide ((u.slotOf ⟨x⟩).val < next.slot)

/-- **The renaming at the use is safe for every case `cs`** (`Constraint.renameSafe`) in the
context `ctx`, as for an entry (`SourceEntry.casesSafe`): it is asked of what a case adds
(`kept`), not of a constraint of the goal itself or a record of an opened existential, which the
case leaves out (`caseAt`); and of that, of the constraints a renaming can be unsafe for (`asked`),
which says it of all (`renameSafe_of_casesSafe`). -/
def casesSafe (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (cs : List (Ctx Sig)) : Bool :=
  let known := knownMetasAt g.goal ctx u.termOf
  cs.all fun leaf => (g.asked leaf).all fun c =>
    c.renameSafe T (useSubst u.termOf (goalMetas g.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) known

/-- **Where the check of the cases holds, the renaming is safe for everything a case adds**
(`kept`): for what the check reads (`asked`) by the check, and for the rest by its kind
(`Constraint.renameSafe_of_asksSafe_eq_false`). -/
theorem renameSafe_of_casesSafe {T : GTheory Sig} {g : GraphSource Sig} {next : Supply}
    {ctx : Ctx Sig} {u : EntryUse Sig} {cs : List (Ctx Sig)}
    (h : g.casesSafe T next ctx u cs = true) {leaf : Ctx Sig} (hl : leaf ∈ cs)
    {c : Constraint Sig} (hc : c ∈ g.kept leaf) :
    c.renameSafe T (useSubst u.termOf (goalMetas g.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot)
      (knownMetasAt g.goal ctx u.termOf) = true := by
  cases ha : c.asksSafe
  · exact Constraint.renameSafe_of_asksSafe_eq_false ha
  · exact List.all_eq_true.mp (List.all_eq_true.mp h leaf hl) c (List.mem_filter.mpr ⟨hc, ha⟩)

/-- **The check at a use** of the source in the context `ctx`, whose supply is `next`, for the
cases `cs` it gives there: the goal occurs, the use is below the supply, and the renaming is safe
for every case.  An entry's check (`SourceEntry.appliesAt`), but for its guard, which is in the
source's cases. -/
def appliesAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (g : GraphSource Sig)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) (cs : List (Ctx Sig)) : Bool :=
  g.goalAt registry ctx u && g.useBelow next u && g.casesSafe registry.theory next ctx u cs

/-- **The data of a leaf are what the source reads off it**: what it adds, what the check asks,
and the ceilings. -/
theorem caseData_kept (g : GraphSource Sig) (leaf : Ctx Sig) :
    (CaseData.of g.goal leaf).kept = g.kept leaf := rfl

/-- **The check of the cases at a use, on their data** (`casesSafe`, reading `CaseData.asked`). -/
def casesSafeD (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (ds : List (CaseData Sig)) : Bool :=
  let known := knownMetasAt g.goal ctx u.termOf
  ds.all fun d => d.asked.all fun c =>
    c.renameSafe T (useSubst u.termOf (goalMetas g.goal) next.term)
      (useSlots u.slotOf (ctxSlotCeil g.goal) next.slot) known

/-- **A case at a use, from its data** (`caseAt`, reading `CaseData.kept` and the ceilings). -/
def caseAtD (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (d : CaseData Sig) : Supply × Ctx Sig :=
  (⟨max (next.term + d.termCeil) (ctxTermCeil g.goal),
      max (next.slot + (d.slotCeil - ctxSlotCeil g.goal)) d.slotCeil⟩,
    (next.case T (d.kept.map (g.renameAt next u)) ctx).2)

/-- A case at a use from the data of its leaf is the case at the use of the leaf. -/
theorem caseAtD_of (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (leaf : Ctx Sig) :
    g.caseAtD T next ctx u (CaseData.of g.goal leaf) = g.caseAt T next ctx u leaf := rfl

/-- The check of the cases on the data of their leaves is the check of the cases. -/
theorem casesSafeD_map (T : GTheory Sig) (g : GraphSource Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (cs : List (Ctx Sig)) :
    g.casesSafeD T next ctx u (cs.map (CaseData.of g.goal)) = g.casesSafe T next ctx u cs := by
  simp only [casesSafeD, casesSafe, List.all_map]
  rfl

/-- **The cases of the source at a use**: each case the source gives at the use (`cases`), at the
use (`caseAt`), in the source's order, where the check at the use holds (`appliesAt`); `none`
where the source declines or the check fails.  The kernel reads what it needs of each case from
the source's data (`prepared`, `caseAtD`, `casesSafeD`), which are those of the cases
(`casesAt?_eq`). -/
def casesAt? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (g : GraphSource Sig)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) : Option (List (Supply × Ctx Sig)) :=
  match g.prepared u ctx with
  | some ds =>
      if g.goalAt registry ctx u && g.useBelow next u &&
          g.casesSafeD registry.theory next ctx u ds then
        some (ds.map (g.caseAtD registry.theory next ctx u))
      else none
  | none => none

/-- **The cases of the source at a use, as the cases give them**: the form the proofs read. -/
theorem casesAt?_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (g : GraphSource Sig)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) :
    g.casesAt? registry next ctx u =
      match g.cases u ctx with
      | some cs =>
          if g.appliesAt registry next ctx u cs then
            some (cs.map (g.caseAt registry.theory next ctx u))
          else none
      | none => none := by
  unfold casesAt?
  rw [g.prepared_eq]
  cases g.cases u ctx with
  | none => rfl
  | some cs =>
      simp only [Option.map_some, casesSafeD_map, List.map_map, appliesAt]
      rfl

end GraphSource

/-! ## A list of graph sources at a goal -/

/-- **The cases of a list of graph sources at the action `A` logged at `s`**, in the context `ctx`
whose supply is `next`: at a slot where the context records no node, those of the first source
with a use there that applies (`GraphSource.useAtAction?`, `GraphSource.casesAt?`); `none` at a
slot with a node, where no source applies, and for the empty list, which reads nothing of the
context. -/
def graphActionCases? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (A : GActionPattern Sig) : Option (List (Supply × Ctx Sig)) :=
  match sources with
  | [] => none
  | _ :: _ =>
      if (nodesAt ctx s).isEmpty then
        sources.findSome? fun g => (g.useAtAction? A s).bind (g.casesAt? registry next ctx)
      else none

/-- **The cases of a list of graph sources at premise `l` of the node at `t`**, the first node the
context records there (as `solvePremise` reads it), in the context `ctx` whose supply is `next`:
those of the first source with a use there that applies (`GraphSource.useAtPremise?`,
`GraphSource.casesAt?`); `none` where the context has no node at `t`, where no source applies, and
for the empty list. -/
def graphPremiseCases? (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (t : TimeMetaId) (l : Nat) :
    Option (List (Supply × Ctx Sig)) :=
  match sources with
  | [] => none
  | _ :: _ =>
      match (nodesAt ctx t).head? with
      | some n =>
          sources.findSome? fun g => (g.useAtPremise? n t l).bind (g.casesAt? registry next ctx)
      | none => none

/-! ## A table entry as a graph source -/

/-- **A table entry as a graph source**: its goal, as an action goal (`premise := none`, the
default) or as the premise goal of the node its goal starts with (`premise := some l`), and as
its cases its open leaves without its seeds (`SourceEntry.cases`), whatever the use, where its
guard holds. -/
def SourceEntry.toGraphSource (e : SourceEntry Sig) (premise : Option Nat := none) :
    GraphSource Sig where
  goal := e.goal
  premise := premise
  cases := fun u ctx => if e.guard u.termOf ctx then some e.cases else none

/-- **A table as graph sources**: each entry as an action source (`SourceEntry.toGraphSource`), in
the table's order.  What the frontend registers for a model's tables
(`DefaultGraphSourcesUnderCriteria`, `DefaultGraphSources`). -/
def SourceEntry.graphSources (table : List (SourceEntry Sig)) : List (GraphSource Sig) :=
  table.map fun e => e.toGraphSource

/-- **The premise an entry solves**, for an entry of a premise goal: where its goal starts with a
node at a slot and its plan starts by solving premise `l` of the step at that slot
(`solvePremise`), `l`.  `none` for every other entry, an entry of a `KU` goal among them, whose
goal starts with an action.  The unfolding of a premise goal starts so
(`Search.unfoldPremiseEntry`), so the position is read off the entry, which records none of its
own. -/
def SourceEntry.premise? (e : SourceEntry Sig) : Option Nat :=
  match e.goal with
  | .node s _ :: _ =>
      match e.plan with
      | .reduce (.solvePremise t l) _ => if s = t then some l else none
      | _ => none
  | _ => none

/-- **A table as graph sources of their goals' kinds**: each entry as the source of its goal
(`SourceEntry.toGraphSource` at `SourceEntry.premise?`): a premise source for an entry of a
premise goal, the counterpart of Tamarin's source of a protocol fact (`protoGoals`,
`Theory/Constraint/Solver/Sources.hs`), and an action source for every other entry.  Where no
entry is of a premise goal it is `SourceEntry.graphSources`
(`SourceEntry.graphSourcesWithPremises_eq`). -/
def SourceEntry.graphSourcesWithPremises (table : List (SourceEntry Sig)) :
    List (GraphSource Sig) :=
  table.map fun e => e.toGraphSource e.premise?

/-- **A table entry as a graph source, with its cases given** (`cs`): as `toGraphSource`, but the
source's cases are `cs`, which a registered table gives as a literal list equal to the entry's
(`SourceEntry.cases`, `graphSourcesWith_eq`).  An entry's cases depend on the entry alone, and the
kernel would compute them again in every declaration that reads the source; written out, they are
computed once, where the table is registered (`registerTable`). -/
def SourceEntry.toGraphSourceWith (e : SourceEntry Sig) (cs : List (Ctx Sig)) :
    GraphSource Sig where
  goal := e.goal
  cases := fun u ctx => if e.guard u.termOf ctx then some cs else none

/-- **A table as graph sources, with its entries' cases given** (`cases`, in the table's order):
each entry as an action source with its cases (`SourceEntry.toGraphSourceWith`).  Where `cases`
are the entries' cases, these are the table's graph sources (`graphSourcesWith_eq`). -/
def SourceEntry.graphSourcesWith (table : List (SourceEntry Sig)) (cases : List (List (Ctx Sig))) :
    List (GraphSource Sig) :=
  (table.zip cases).map fun p => p.1.toGraphSourceWith p.2

/-- **With the entries' own cases, a table's graph sources with its cases given are its graph
sources** (`SourceEntry.graphSources`). -/
theorem SourceEntry.graphSourcesWith_eq {table : List (SourceEntry Sig)}
    {cases : List (List (Ctx Sig))} (h : table.map SourceEntry.cases = cases) :
    SourceEntry.graphSourcesWith table cases = SourceEntry.graphSources table := by
  subst h
  induction table with
  | nil => rfl
  | cons e t ih => exact congrArg (e.toGraphSource :: ·) ih

/-! ## A table with the data of its cases given -/

/-- **A table entry as a graph source of the premise `premise`, with its cases and their data
given** (`cs`, `ds`): as `toGraphSourceWith`, but the checker reads the data `ds` of the cases
(`GraphSource.prepared`), which a registered table gives as literal data, equal to the data of
the cases (`CaseData.of`).  The data depend on the entry alone, and the kernel would compute them
from every leaf in every declaration that reads the source; written out, they are computed once,
where the table is registered. -/
def SourceEntry.toGraphSourceD (e : SourceEntry Sig) (premise : Option Nat) (cs : List (Ctx Sig))
    (ds : List (CaseData Sig)) (h : ds = cs.map (CaseData.of e.goal)) : GraphSource Sig where
  goal := e.goal
  premise := premise
  cases := fun u ctx => if e.guard u.termOf ctx then some cs else none
  prepared := fun u ctx => if e.guard u.termOf ctx then some ds else none
  prepared_eq := by
    intro u ctx
    subst h
    split <;> rfl

/-- **The data of a table's cases**: for each entry, the data of each of its cases (`cases`, in
the table's order; `CaseData.of`). -/
def SourceEntry.caseDataOf (table : List (SourceEntry Sig)) (cases : List (List (Ctx Sig))) :
    List (List (CaseData Sig)) :=
  List.zipWith (fun e cs => cs.map (CaseData.of e.goal)) table cases

/-- **A table as graph sources, with its entries' cases and the data of those given** (`cases`,
`datas`, in the table's order, with the equation that the data are those of the cases): each
entry as a graph source with its cases and their data (`SourceEntry.toGraphSourceD`), at the
premise its plan solves first (`SourceEntry.premise?`) where `premises`, as
`graphSourcesWithPremises`, and as an action source otherwise, as `graphSourcesWith`. -/
def SourceEntry.graphSourcesD (premises : Bool) : (table : List (SourceEntry Sig)) →
    (cases : List (List (Ctx Sig))) → (datas : List (List (CaseData Sig))) →
    datas = SourceEntry.caseDataOf table cases → List (GraphSource Sig)
  | e :: es, cs :: css, ds :: dss, h =>
      e.toGraphSourceD (if premises then e.premise? else none) cs ds (List.cons.inj h).1 ::
        SourceEntry.graphSourcesD premises es css dss (List.cons.inj h).2
  | _, _, _, _ => []

/-- **A source of a table with its data given is an entry with its cases**: its goal, premise
and cases are those of an entry of the table, with the cases given for it. -/
theorem SourceEntry.mem_graphSourcesD {premises : Bool} {table : List (SourceEntry Sig)}
    {cases : List (List (Ctx Sig))} {datas : List (List (CaseData Sig))}
    {h : datas = SourceEntry.caseDataOf table cases} {g : GraphSource Sig}
    (hg : g ∈ SourceEntry.graphSourcesD premises table cases datas h) :
    ∃ e cs, (e, cs) ∈ table.zip cases ∧ g.goal = e.goal ∧
      g.premise = (if premises then e.premise? else none) ∧
      g.cases = fun u ctx => if e.guard u.termOf ctx then some cs else none := by
  induction table generalizing cases datas with
  | nil => cases hg
  | cons e es ih =>
      match cases, datas, h, hg with
      | cs :: css, ds :: dss, h, hg =>
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨e, cs, List.mem_cons_self .., rfl, rfl, rfl⟩
          · obtain ⟨e', cs', hm, h1, h2, h3⟩ := ih hg
            exact ⟨e', cs', List.mem_cons_of_mem _ hm, h1, h2, h3⟩

/-- **An entry as a graph source with its data given is the entry as a graph source with its
cases given**: the data are those of the cases. -/
theorem SourceEntry.toGraphSourceD_eq (e : SourceEntry Sig) (premise : Option Nat)
    (cs : List (Ctx Sig)) (ds : List (CaseData Sig)) (h : ds = cs.map (CaseData.of e.goal)) :
    e.toGraphSourceD premise cs ds h =
      { goal := e.goal, premise := premise
        cases := fun u ctx => if e.guard u.termOf ctx then some cs else none } := by
  subst h
  simp only [toGraphSourceD, GraphSource.mk.injEq, true_and]
  funext u ctx
  split <;> rfl

/-- **A table's action sources with their data given are its action sources with its cases
given** (`graphSourcesWith`). -/
theorem SourceEntry.graphSourcesD_false_eq {table : List (SourceEntry Sig)}
    {cases : List (List (Ctx Sig))} {datas : List (List (CaseData Sig))}
    (h : datas = SourceEntry.caseDataOf table cases) :
    SourceEntry.graphSourcesD false table cases datas h =
      SourceEntry.graphSourcesWith table cases := by
  induction table generalizing cases datas with
  | nil => rfl
  | cons e es ih =>
      match cases, datas, h with
      | [], _, _ => rfl
      | cs :: css, ds :: dss, h =>
          simp only [graphSourcesD, graphSourcesWith, List.zip_cons_cons, List.map_cons,
            Bool.false_eq_true, ↓reduceIte, toGraphSourceD_eq]
          exact congrArg _ (ih _)

/-- **A table's action sources with their data given are its action sources**
(`graphSources`), with the entries' own cases. -/
theorem SourceEntry.graphSourcesD_map_eq {table : List (SourceEntry Sig)}
    {datas : List (List (CaseData Sig))}
    (h : datas = SourceEntry.caseDataOf table (table.map SourceEntry.cases)) :
    SourceEntry.graphSourcesD false table (table.map SourceEntry.cases) datas h =
      SourceEntry.graphSources table :=
  (SourceEntry.graphSourcesD_false_eq h).trans (SourceEntry.graphSourcesWith_eq rfl)

/-- **A table's sources of their goals' kinds with their data given are its sources of their
goals' kinds** (`graphSourcesWithPremises`), with the entries' own cases. -/
theorem SourceEntry.graphSourcesD_true_eq {table : List (SourceEntry Sig)}
    {datas : List (List (CaseData Sig))}
    (h : datas = SourceEntry.caseDataOf table (table.map SourceEntry.cases)) :
    SourceEntry.graphSourcesD true table (table.map SourceEntry.cases) datas h =
      SourceEntry.graphSourcesWithPremises table := by
  induction table generalizing datas with
  | nil => rfl
  | cons e es ih =>
      match datas, h with
      | ds :: dss, h =>
          simp only [graphSourcesD, graphSourcesWithPremises, List.map_cons, ↓reduceIte,
            toGraphSourceD_eq]
          exact congrArg _ (ih _)

/-! ## A model's graph sources -/

/-- **The graph sources of a registry**, certified over every trace (`CertifiedGraphSources`),
which `certify_all_traces` hands to the search and to the plan checker with the criteria's data
(`CriteriaData.withGraphSources`), and `certify` where the registry has no
`DefaultGraphSourcesUnderCriteria`.  No instance unless a model registers one. -/
class DefaultGraphSources (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  sources : List (GraphSource Sig)

/-- **The graph sources of a registry under its redundancy criteria**, certified over the traces
they keep (`CertifiedGraphSourcesOn`), which `certify`, the step tactics and the search for a
trace read before the registry's `DefaultGraphSources`: the entries of a source table computed
under the criteria (`source_table`, which the frontend registers), or entries refined by a lemma
proved over those traces, and any other source certified over them. -/
class DefaultGraphSourcesUnderCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    where
  sources : List (GraphSource Sig)

end Tamalean.Engine.Refutation.Checker
