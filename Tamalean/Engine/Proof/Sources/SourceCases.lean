module

public import Tamalean.Engine.Proof.Checker.Rename
public import Tamalean.Engine.Proof.Checker.Refutation
public import Tamalean.Engine.Proof.Sources.AtomicSources
public import Tamalean.Engine.Normalized.RegistryEvidence

/-!
# Source tables: an entry as a checked plan, and its cases at a use

Tamarin precomputes *sources*: it solves a goal such as `KU(senc(t1, t2))` or `KU(~t)` once, on
an empty constraint system, and stores the cases.  Here a table entry (`SourceEntry`) is a
**checked plan**: a plan with an explicit leaf for every case (`LeafPlan`), run on the bare goal
with the reductions every plan uses.  The leaves the plan checker returns for it
(`checkLeafPlan`) are the entry's: the open ones are its **cases**, each a context with the
nodes, the edges, the chains, the equations and the `KU` actions the reductions recorded, a
chain that waits at a message variable included; the contradictory ones are **closed leaves**,
obligations the entry's certificate discharges and no case.

**A case at a use.**  A use of the goal in a context binds the goal's metavariables to patterns
of the context and its slots to slots of the context (`EntryUse`).  A case is renamed there
(`Constraint.rename`, `useSubst`, `useSlots`): a metavariable or slot of the goal becomes the
use's, and a local one moves above the using context's supply.  The renamed constraints the
context does not have yet are added in front of it, with the supply raised above them
(`SourceEntry.caseAt`), as a case of a reduction is.  The entry gives its cases
(`SourceEntry.casesAt?`) where the goal occurs in the context, the use is below the context's
supply, the renaming is safe for every case, and the entry's guard holds
(`SourceEntry.appliesAt`); elsewhere it declines with `none`, as a graph source does
(`GraphSource.cases`).  A normal-form condition of the goal occurs in the context as written, or
after the context's definitions (`Constraint.foundAfterDefs`): as Tamarin's terms are normal forms,
its source of `KU(x^y)` applies to `KU('g'^(~a*~b))`, and here a split on the variants of `exp`
writes the condition of that term over a name of the product (`irreducible exp('g', ?x)` with
`?x = ~a*~b`), which the context's definitions read back.  The goal of a fresh name has
`isFresh ?0`, which the using context has as a sort condition: the side condition of the `fr` node
that every step taking `Fr` of the name brings with it (`withExploit`), so that a case can leave it
out (`Constraint.foundIn`).

**The guard** of an entry is a test of the using context that only makes the entry decline, so
no certificate reads it.  The entry of a fresh name has the guard of today's atomic source
(`honestFreshGuard`): an honest step of the context takes `Fr` of the query.

**Seeds.**  An entry's plan may start from its goal with closed formulas in front of it, its
**seeds** (`SourceEntry.seeds`, `SourceEntry.start`): proved lemmas, seeded as a refutation seeds
them (`ReusableLemma.seed`), which the plan can instantiate.  The leaves the plan checker returns
have them, and the cases leave them out (`SourceEntry.unseed`): a seed holds on every trace the
entry's certificate is over, which certifies it, so a use need not add it.  An entry has no seeds
unless it sets them; without seeds, its plan starts from its goal.

A table is a list of entries; the cases of an action goal are those of the first entry that
applies to it (`tableCasesAt?`), and `none` leaves the goal to the rules.  A table reaches the
checker as graph sources, each entry as one (`SourceEntry.graphSources`, `GraphSources.lean`),
which give these cases (`graphActionCases?_graphSources`); a model registers them as its graph
sources (`DefaultGraphSourcesUnderCriteria`, `DefaultGraphSources`).

The certificate of an entry (`SourceEntry.CheckedOn`) and the covering theorem
(`SourceEntry.covers`) are in `SourceCasesSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **An entry of a source table**: the bare goal, the plan run on it with the seeds in front
(`SourceEntry.start`), and the leaves the plan checker returns for the plan there, in the plan's
order, each with whether it is closed (contradictory: an obligation, and no case).  The guard,
given the use's patterns for the goal's metavariables and the using context, says whether the
entry applies there; it is `true` everywhere unless an entry sets it.  The seeds are closed
formulas, proved lemmas seeded, which the plan may instantiate; none unless an entry sets them. -/
structure SourceEntry (Sig : GProtocolSignature) where
  /-- The bare goal. -/
  goal : Ctx Sig
  /-- The plan run on the goal with the seeds, with a leaf for every case. -/
  plan : LeafPlan Sig
  /-- The leaves of the plan on the goal with the seeds, in its order; `true`: closed. -/
  leaves : List (Ctx Sig × Bool)
  /-- Whether the entry applies at a use, besides the goal occurring there. -/
  guard : (TermMetaId → Sig.GTermPattern) → Ctx Sig → Bool := fun _ _ => true
  /-- The formulas the plan starts with in front of the goal, each of which holds on every trace
  the entry's certificate is over (`SourceEntry.CheckedOn`); the cases leave them out. -/
  seeds : List (NNFFormula Sig) := []

namespace SourceEntry

/-- **The context the plan starts from**: the seeds, as formulas, in front of the goal.  An entry
without seeds starts from its goal. -/
def start (e : SourceEntry Sig) : Ctx Sig :=
  e.seeds.map Constraint.formula ++ e.goal

/-- **A leaf without the seeds**: its constraints but the seeds' formulas. -/
def unseed (e : SourceEntry Sig) (leaf : Ctx Sig) : Ctx Sig :=
  leaf.filter fun c => !(e.seeds.map Constraint.formula).contains c

/-- The contexts of the entry's leaves, as the plan checker returns them. -/
def leafCtxs (e : SourceEntry Sig) : List (Ctx Sig) :=
  e.leaves.map (·.1)

/-- **The cases of the entry**: its open leaves, without the seeds (`unseed`). -/
def cases (e : SourceEntry Sig) : List (Ctx Sig) :=
  e.leaves.filterMap fun l => if l.2 then none else some (e.unseed l.1)

/-- **The closed leaves of the entry**: the obligations of its certificate. -/
def closed (e : SourceEntry Sig) : List (Ctx Sig) :=
  e.leaves.filterMap fun l => if l.2 then some l.1 else none

end SourceEntry

/-- **A use of an entry's goal in a context**: the patterns of the context for the goal's
metavariables, and the slots of the context for the goal's slots. -/
structure EntryUse (Sig : GProtocolSignature) where
  /-- The use's pattern for each metavariable of the goal. -/
  terms : Bindings Sig
  /-- The use's slot for each slot of the goal. -/
  slots : List (TimeMetaId × TimeMetaId)

/-- The use's pattern for a metavariable of the goal (`Bindings.toSubst`). -/
def EntryUse.termOf (u : EntryUse Sig) : TermMetaId → Sig.GTermPattern :=
  u.terms.toSubst

/-- The use's slot for a slot of the goal; a slot the use does not list is itself. -/
def EntryUse.slotOf (u : EntryUse Sig) : TimeMetaId → TimeMetaId :=
  fun x => ((u.slots.find? fun p => decide (p.1 = x)).map (·.2)).getD x

/-- **A constraint of a goal is found in a context's expansion** `xs`: it is one of `xs`.  A sort
condition is so only as it is, not through a step that consumes `Fr` of the name: every such step
brings its `fr` node, whose side condition is the sort condition (`withExploit`), and a case,
which leaves the goal's constraints out, relies on the context having them as they are. -/
def Constraint.foundIn (xs : Ctx Sig) (c : Constraint Sig) : Bool :=
  xs.contains c

/-- **A goal's normal-form condition that a use meets by the sorts of its arguments alone**: the
condition is on an application `f(qs)` whose arguments are normal forms under normal-form values
(`evalNormal`: the metavariables of `KU(exp(?0, ?1))`'s condition `irreducible exp(?0, ?1)`), and
the table of `f` leaves `f` over the use's patterns for them, after the context's definitions,
one case, its own (`oneCase`, with the metavariables the context pins to atoms).  Then `f` over
the normal forms of the use's values is a normal form, under every valuation the context allows
(`oneCase_sound`): the condition holds at the use with no split on the variants.  At the use
`KU('g'^(~a·~b))` of that goal, `'g'` is no exponentiation and not `DH-neutral`, and `~a·~b` is
never `one` by its degree: the exponentiation of `'g'` by the normal form of `~a·~b` is a normal
form, as Tamarin's term `'g'^(~a*~b)` is, whose variants are the term alone. -/
def normalBySorts (T : GTheory Sig) (ctx : Ctx Sig) (θ : TermMetaId → Sig.GTermPattern) :
    Sig.GTermPattern → Bool
  | .func f qs =>
      qs.all (evalNormal T) &&
        let defs := ctxDefs T ctx
        let n := defs.length + 1
        oneCase T (closeUnderDefs defs n (atomMetas ctx)) f
          (qs.map fun p => resolveN defs n (p.subst θ))
  | _ => false

/-- **A goal's normal-form condition `irreducible q` that the context has for an instance of `q`**
(`Constraint.foundAfterDefs`, its first part): a condition `irreducible q'` of the context whose
pattern is an instance of `q` (`matchTermPat`), and the instance's pattern for each metavariable of
`q` has, after the context's definitions, the value of the use's pattern `θ` for it
(`sameValue`). -/
def Constraint.foundAsInstance (T : GTheory Sig) (ctx : Ctx Sig)
    (θ : TermMetaId → Sig.GTermPattern) : Constraint Sig → Bool
  | .irreducible q =>
      (irreducibles ctx).any fun q' => match matchTermPat q q' [] with
        | some τ =>
            let defs := ctxDefs T ctx
            let res := resolveN defs (defs.length + 1)
            q.metas.all fun m => sameValue T (res (τ.toSubst m)) (res (θ m))
        | none => false
  | _ => false

/-- **A normal-form condition of a goal is found in a context after the context's definitions**,
at a use whose pattern for each metavariable of the goal is `θ`'s: the goal's `irreducible q`,
where the context has a condition `irreducible q'` whose pattern is an instance of `q`
(`matchTermPat`), and the instance's pattern for each metavariable of `q` has, after the
context's definitions (`ctxDefs`, `resolveN`), the value of the use's pattern for it
(`sameValue`).  That condition says what the goal's says at the use: the two patterns have one
value at each metavariable of `q`, and a normal-form condition reads the values of its
metavariables only through their normal forms (`Irreducible.congr_norm`).  Or the use meets the
condition by the sorts of its arguments alone (`normalBySorts`).  Any other constraint is not
found so.

A split on the variants of an exponentiation (`variantSubst`) writes such a condition: for the
`KU` of `exp('g', ~a*~b)` it writes `irreducible exp('g', ?x)` and the definition `?x = ~a*~b`,
a product not being a normal form under every value of its factors, and the substitution of
the definition leaves the condition as it is (`Constraint.substitute`).  The goal of the table's
entry `KU(exp(?0, ?1))` asks for `irreducible exp(?0, ?1)`, at the use `exp('g', ~a*~b)`, and the
context's condition is the instance at `?0 ↦ 'g'`, `?1 ↦ ?x`, whose `?x` has the value of
`~a*~b`.  The test compares the instance's pattern with the use's at each metavariable, not the
two conditions after the definitions: `irreducible ?y` with `?y = exp('g', ~a*~b)` says nothing
of `exp('g', ~a*~b)` (the instance of a metavariable under normal-form values is a normal form
whatever the value), and is not found so. -/
def Constraint.foundAfterDefs (T : GTheory Sig) (ctx : Ctx Sig)
    (θ : TermMetaId → Sig.GTermPattern) : Constraint Sig → Bool
  | .irreducible q => (Constraint.irreducible q).foundAsInstance T ctx θ || normalBySorts T ctx θ q
  | _ => false

/-- **The metavariables of a goal under its normal-form conditions that a context has as
written**, renamed at a use whose pattern for each metavariable of the goal is `θ`'s: those of
each condition `irreducible q` of the goal whose renaming, `irreducible` of `q` with `θ`'s
patterns, is in the context's expansion.  The use's pattern for each of them is then a part of a
normal form (`GTheory.subtermNormal`), and the renaming of a normal-form condition is safe at it
whatever the pattern is (`Constraint.renameSafe`).  The metavariables of a condition found only
after the context's definitions (`Constraint.foundAfterDefs`) are not among them: there the
context's pattern has a normal-form instance, the use's need not (`~a*~b` is a normal form only
for one order of the two names). -/
def knownMetasAt (goal ctx : Ctx Sig) (θ : TermMetaId → Sig.GTermPattern) : List TermMetaId :=
  (irreducibles goal).flatMap fun q =>
    if (Constraint.irreducible (q.subst θ)).foundIn ctx.expand then q.metas else []

namespace SourceEntry

/-- **The renaming of a case at a use**, in a context whose supply is `next`: a metavariable or
slot of the goal (below the goal's ceilings) becomes the use's, a local one moves from the goal's
ceilings up to the supply (`useSubst`, `useSlots`). -/
def renameAt (e : SourceEntry Sig) (next : Supply) (u : EntryUse Sig) :
    Constraint Sig → Constraint Sig :=
  Constraint.rename (useSubst u.termOf (ctxTermCeil e.goal) next.term)
    (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot)

/-- **A case at a use**: the case's constraints, renamed (`renameAt`), but those that are the
goal's, in front of the context, with the supply raised above them (`Supply.case`).  The goal's
own constraints are in the context already (`goalAt`), so a case adds what a reduction would have
added there: its nodes, edges, chains, equations and actions.  The comparison is with the goal's
few constraints, renamed, and not with the context: the kernel decides each such comparison,
and between nodes it compares their rules. -/
def caseAt (T : GTheory Sig) (e : SourceEntry Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) (leaf : Ctx Sig) : Supply × Ctx Sig :=
  let goal := e.goal.map (e.renameAt next u)
  next.case T ((leaf.map (e.renameAt next u)).filter fun c => !goal.contains c) ctx

/-- **The metavariables of the goal under its normal-form conditions**: those of each pattern
the goal says is irreducible (`KU(exp(?0, ?1))` with `irreducible (exp(?0, ?1))`: `?0` and
`?1`).  Where the using context has such a condition renamed, as written, the instance of the
use's pattern for each of its metavariables is a subterm of a normal form, and a normal form itself
(`GTheory.subtermNormal`): the renaming of a normal-form condition is safe at them whatever the
patterns are (`Constraint.renameSafe`, `knownMetas`).  Where the context has it only after its
definitions (`Constraint.foundAfterDefs`), the use's patterns need not have normal-form
instances. -/
def normalMetas (e : SourceEntry Sig) : List TermMetaId :=
  (irreducibles e.goal).flatMap (·.metas)

/-- **The metavariables of the goal under its normal-form conditions that the using context has
as written** (`knownMetasAt`), renamed by the use: a subset of `normalMetas`, all of them where
each condition is found as written. -/
def knownMetas (e : SourceEntry Sig) (ctx : Ctx Sig) (u : EntryUse Sig) : List TermMetaId :=
  knownMetasAt e.goal ctx u.termOf

/-- **The goal occurs at the use**: every constraint of the goal, with the goal's metavariables
and slots replaced by the use's, is found in the context's expansion (`Ctx.expand`, through which
a reduction reads its goal; `Constraint.foundIn`), and that replacement means what it says
(`Constraint.renameSafe`, with the metavariables under the goal's normal-form conditions that the
context has as written, `knownMetas`); or the constraint is a normal-form condition the context
has after its definitions (`Constraint.foundAfterDefs`). -/
def goalAt (registry : GRuleRegistry Sig) [RegistryEvidence registry] (e : SourceEntry Sig)
    (ctx : Ctx Sig) (u : EntryUse Sig) : Bool :=
  let known := e.knownMetas ctx u
  e.goal.all fun c =>
    (c.renameSafe registry.theory u.termOf u.slotOf known &&
      (c.rename u.termOf u.slotOf).foundIn ctx.expand) ||
    c.foundAfterDefs registry.theory ctx u.termOf

/-- **The use is below the supply**: the use's pattern for each metavariable of the goal has its
metavariables below `next.term`, and its slot for each slot of the goal is below `next.slot`.  So
the local names of a case, moved above the supply, meet none of the use's. -/
def useBelow (e : SourceEntry Sig) (next : Supply) (u : EntryUse Sig) : Bool :=
  ((List.range (ctxTermCeil e.goal)).all fun m =>
      (u.termOf ⟨m⟩).metas.all fun y => decide (y.val < next.term))
    && (List.range (ctxSlotCeil e.goal)).all fun x => decide ((u.slotOf ⟨x⟩).val < next.slot)

/-- **The renaming at the use is safe for every case** (`Constraint.renameSafe`) in the context
`ctx`: no binder of a case's formula captures a variable of a use's pattern, and the substitutes
under a normal-form condition have normal-form instances, by their shape or because the goal's
own normal-form conditions, which the context has as written, are on their metavariables
(`knownMetas`).  A constraint of the goal itself is not asked: the case leaves it out
(`caseAt`). -/
def casesSafe (T : GTheory Sig) (e : SourceEntry Sig) (next : Supply) (ctx : Ctx Sig)
    (u : EntryUse Sig) : Bool :=
  let known := knownMetasAt e.goal ctx u.termOf
  e.cases.all fun leaf => leaf.all fun c =>
    e.goal.contains c ||
      c.renameSafe T (useSubst u.termOf (ctxTermCeil e.goal) next.term)
        (useSlots u.slotOf (ctxSlotCeil e.goal) next.slot) known

/-- **The entry applies at the use** in the context `ctx`, whose supply is `next`: the goal
occurs there, the use is below the supply, the renaming is safe for every case, and the entry's
guard holds. -/
def appliesAt (registry : GRuleRegistry Sig) [RegistryEvidence registry] (e : SourceEntry Sig)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) : Bool :=
  e.goalAt registry ctx u && e.useBelow next u && e.casesSafe registry.theory next ctx u &&
    e.guard u.termOf ctx

/-- **The cases of the entry at a use**: each case at the use (`caseAt`), in the entry's order,
where the entry applies (`appliesAt`); `none` where it does not, and the entry declines. -/
def casesAt? (registry : GRuleRegistry Sig) [RegistryEvidence registry] (e : SourceEntry Sig)
    (next : Supply) (ctx : Ctx Sig) (u : EntryUse Sig) : Option (List (Supply × Ctx Sig)) :=
  if e.appliesAt registry next ctx u then
    some (e.cases.map (e.caseAt registry.theory next ctx u))
  else none

/-- The action of the entry's goal with its slot: the goal's first constraint, where it is an
action logged at a slot. -/
def goalAction? (e : SourceEntry Sig) : Option (GActionPattern Sig × TimeMetaId) :=
  match e.goal with
  | .formula (.atom true (.action A s)) :: _ => some (A, s)
  | _ => none

/-- **The use of the entry at an action goal** `A` logged at `s`: the match of the goal's action
against `A` (`matchActionPat`) for the metavariables, and `s` for the goal's slot; `none` where
the goal's action does not match `A`. -/
def useAt? (e : SourceEntry Sig) (A : GActionPattern Sig) (s : TimeMetaId) :
    Option (EntryUse Sig) :=
  match e.goalAction? with
  | some (A₀, s₀) => (matchActionPat A₀ A []).map fun σ => ⟨σ, [(s₀, s)]⟩
  | none => none

end SourceEntry

/-- **The guard of the entry of a fresh name** whose goal is `KU(q)`: an honest step of the using
context takes `Fr` of the use's pattern for `q` (`AtomicSources.honestFreshSlot?`), read on the
context's source view (`Ctx.sourceView`). -/
def honestFreshGuard (q : Sig.GTermPattern) :
    (TermMetaId → Sig.GTermPattern) → Ctx Sig → Bool :=
  fun θ ctx => (AtomicSources.honestFreshSlot? (q.subst θ) ctx.sourceView).isSome

/-- **The cases of a table at an action goal** `A` logged at `s`, in the context `ctx` whose
supply is `next`: those of the first entry that has a use there (`SourceEntry.useAt?`) and
applies (`SourceEntry.casesAt?`); `none` where no entry does, and the goal is left to the
rules.  The table's entries as graph sources give these cases at a slot without a node
(`graphActionCases?_graphSources`). -/
def tableCasesAt? (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (table : List (SourceEntry Sig)) (next : Supply) (ctx : Ctx Sig) (s : TimeMetaId)
    (A : GActionPattern Sig) : Option (List (Supply × Ctx Sig)) :=
  table.findSome? fun e => (e.useAt? A s).bind (e.casesAt? registry next ctx)

end Tamalean.Core.Refutation.Checker
