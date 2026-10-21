import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Engine.Search.WitnessDiagnosis
import Tamalean.Engine.Proof.Derivations.Derivation
import Tamalean.Engine.Normalized.ConstraintEval

/-!
# Attack extraction: a trace from an open leaf

A search that fails ends in leaves it could not close.  A leaf is a set of constraints, and a
trace that realizes it and violates the lemma is an attack.  `SolvedForm.build` builds a
candidate: a witness (`Witness.StepD`), which the witness check (`Witness.check`) then decides.
`build` is defined after the solved check (`SolvedCheck.lean`), because it backtracks over the
orders of the classes only on a leaf that passes the check's conditions before the assembly.
`build` is untrusted and total.  What is proved about it here is an invariant of its state
(`Built.Sound`, `sound_of_build`): every trace it returns replays, generates each fresh name once,
and meets the built-in redundancy criteria (`nonRedundantB_of_build`), which the construction keeps
by design; and every time point it records places its class (`Group.placedB`).  Nothing else: a trace it returns is an attack only once the check has passed, and
`certify` has the kernel run the check before it reports one.

**What a leaf lacks, and the certificate.**  A context records each step as a node
(`Constraint.node`): its rule and its instance, the patterns of the rule's parameters.  The
certificate takes the instances from there (`Certificate.withNodes`).  A context does not say
which source case solved an attacker fact.  That is recovered from the leaf's path
(`OpenLeaf.path`), which is replayed with an annotated copy of the branch builder of the
reduction that takes a source case (`refinedSourceBranchesA`), pinned to the checker's builder by
a theorem (`annotatedBranches_ctx`).  A path step counts its case among the branches left after
pruning, so the replay prunes too.  An explanation is given as the later steps of the path leave
it: where one substitutes a definition (`Reduction.substitute`), the leaf records the fact and
the case's ingredients under the new spelling, and so does the explanation
(`Explanation.after`).

**The construction** (`build`):

1. *The valuation.*  The context's definitions first (`ctxDefs`, `resolveN`), with the
   equations that make the instances of one step agree (`instanceEquations`).  A variable they
   leave open goes to a new fresh name when it is fresh-sorted or unsorted, and to a new public
   name when it is public-sorted.  The fresh names lie above every fresh name of the context and
   the rules.  The public names are `A'`, `B'`, …, `AA'`, … in the order of the variables
   (`publicName`): no quoted name of Tamarin contains a prime, so they are distinct from every
   name a model or a lemma read from Tamarin's syntax mentions.  A message variable nothing
   constrains is thus a name of the attacker's own, as in Tamarin, which he generates with `fr`
   and `gen_fresh` when he needs it.
2. *The skeleton.*  One step per class of slots that has a rule (the classes are those of the
   context's slot equations), from its instance and the valuation.
3. *The layout.*  A linear extension of the context's orderings, in which a step, or an
   attacker fact, waits for the steps that supply what it needs: a premise, or the output its
   derivation starts from.  The layout tries such orders one after the other, its order of
   preference first, and keeps the first in which every class gets a time point
   (`scheduleBack`); where none does, it keeps the order of preference (`schedule`).
4. *The assembly.*  Every attacker fact of the leaf, in layout order, by the derivation its
   source case records (`DerivationShape.run`), through one knowledge state (`Knowledge`).  So
   each message is derived once, and deconstruction comes before construction.  A step a case
   records (`FactSourceCase.concluded`) is derived by the part of its derivation that makes it,
   the extraction along a prefix of its path (`Explanation.steps`).  A fact no case solved gets
   the generic step: `pub` for a public name, `fr` and `gen_fresh` for a name of the attacker's
   own, the construction rule for an application whose arguments are derived.  A missing `Fr`
   or `In` premise gets an inserted `fr` or `isend`.

A step is added only if it fires in the state built so far, so a failure names the first
constraint of the leaf the trace cannot meet: a premise no step supplies, an attacker fact no
case explains, a case that records no derivation, a fresh name two steps consume.

**The criteria, by design.**  A step is added only where the built-in criteria keep it after the
trace so far (`admitsB`, read off the attacker facts the trace concludes), and where they would
not, the assembly does what a trace they keep does (`admission`, in `emit`): a step that derives
an attacker fact the trace has is not added again, the step that concluded it stands for it (the
merges); one that builds `KU t` after the trace concluded `KD t` becomes a `coerce` (deconstruction
before construction); one that derives a `KD` of a term without a fresh name, or of a term whose
`KU` the trace has, is left out (fresh names, deconstruction before construction).  Any other step
the criteria do not keep fails the construction.  Where the criteria keep every step, each of
these is the step itself: a trace the criteria keep is built as it would be without them.  That
the trace meets the criteria is an invariant of the construction's state (`Built.Sound`), which
the state carries with its proof (`BuildM`): every trace the construction ends with meets them.

**Nodes.**  The construction reads a context through its expansion (`readCtx`, `Ctx.expand`), as
the search does: a step a node records is read as one recorded loosely, with the node's instance
as its instance.

**The realization.**  `buildRealized` returns, with the witness of `build`, how it realizes the
leaf's context, as data (`Witness.Realization`): the value the valuation gives each metavariable
of the context, and the **time point** of each of its slots, which is that of the slot's class,
recorded when the class is assembled:

* *a class with a step*: the position of the step in the trace.  Where the assembly does not
  add the step, because the trace has what it concludes or the name it generates, the position
  of the step that concluded it, or generated the name; where a `coerce` takes its place, the
  `coerce`'s; none where it is left out;
* *a class without a step that observes an action*: the position of the step that logs the
  action: the `isend` added for a `K t`; the one step that derives `KU t`, or generates `t`;
* *a class without a step that records a conclusion*, a step of a source case's derivation: the
  position of the step that concluded it;
* *a class that only places facts in a state, or that only orderings and negated time equalities
  mention*: a cut, the earliest one after the time point of every class the context orders
  before it at which the trace has concluded each of its facts (`Built.cut`): the greatest of the
  positions after those time points and after the first steps that concluded the facts.  The
  layout assembles every class ordered before it first, and every step records what it
  concludes, so the cut is defined whatever the leaf.  It need not be one that the context's
  other constraints on the slot admit: that is not the construction's to say.

A time point is recorded only where it **places** its class (`Group.placedB`): the step there is
of the class's rule, with the values of its instance at the rule's parameters, or, for a class
without a step, logs every action the class observes and concludes every conclusion it records;
and, for a class without a step, the state there has every fact the class places in it (a
linear fact may have been consumed before a cut).  Where the step the assembly finds there is
another one (the trace had what the class's step concludes, from another step), or the state
lacks a fact, the class gets no time point; so does one whose time point would break an ordering
of the context with a time point recorded before (`orderedB`), or would be that of a class the
context separates from it by a negated time equality (`apartB`): the layout assembles every class
ordered before a class first, but a class whose step the trace had already is placed at the
earlier step.  So another order of the classes can give a time point to a class that one order
leaves without one, and the layout backtracks over the orders (`scheduleBack`): where some order
gives every class a time point, the construction finds one (`constructPlaced_of_placedInOrder`,
in `Tamalean/Core/Search/LayoutSound.lean`).  The invariant of the construction's state carries
the time points (`Built.Sound.placed`), so a proof reads the time points of a built trace off
the state, and not off the assembly's code.

Only the order of the classes is searched for, and nothing about the time points is trusted:
`Witness.realizesB` (`ConstraintEval.lean`) decides whether the witness realizes the context
under the realization,
and its soundness gives the statement (`Builtin.realized_of_realizesB`, `SolvedFormSound.lean`).
`certify` calls `build`, which runs the same construction and does not compute the realization:
an attack is a trace that violates the lemma, whether or not it realizes the leaf it was built
from.

**The criteria on a witness.**  `Witness.nonRedundantB` decides the built-in redundancy criteria
on a witness: pairing, fresh names, the merges, and deconstruction before construction, each
when the criteria's data (`CriteriaData`) says the criteria include it.  Its soundness is
`Builtin.nonRedundant_of_nonRedundantB` (`SolvedFormSound.lean`).  A statement over every trace
needs none of it; a statement over non-redundant traces does.  It decides no criterion that
belongs to an equational builtin, normal construction or union elements (it does not read the
data's union symbols), so `certify` proves no statement by a trace over the non-redundant traces
of a model with such a criterion, and calls no trace an attack on one stated over those of a
model over multiset union.

Whether a leaf is *solved*, so that the construction succeeds on it, is `SolvedCheck.lean`'s to
say; what `certify` asks of the two, the search's plan, or an attack built from one of its open
leaves, or the report of its failure, is at the end of `SearchGoals.lean` (`certifyData`).
-/

namespace Tamalean.Core.Witness

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The redundancy criteria, decided on a witness -/

/-- What the criteria read of a step: its rule, its conclusions and its label. -/
structure StepView (Sig : GProtocolSignature) where
  rule : GLawfulProtocolRule Sig
  conclusions : List (GFact Sig)
  label : List (GAction Sig)

/-- The steps of a witness, as the criteria read them. -/
def views (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List (StepView Sig) :=
  (instances registry w).map fun p =>
    ⟨p.1, conclusionsOf registry.theory p.1 p.2,
      p.1.rule.actions.map (·.evalT registry.theory p.2)⟩

/-- `t` is an application of one of the heads, with its arity. -/
def transparentB (heads : List (Sig.FunSym × Nat)) : Sig.GTerm → Bool
  | .func f args => heads.contains (f, args.length)
  | _ => false

/-- **Pairing**: the step is no `coerce` of a transparent application. -/
def noTransparentCoerceB (heads : List (Sig.FunSym × Nat)) (v : StepView Sig) : Bool :=
  !decide (v.rule = AttackerRules.coerce Sig) || v.conclusions.all fun f => match f with
    | .KU t => !transparentB heads t
    | _ => true

/-- **Fresh names**: the step concludes no `KD` of a term without a fresh name. -/
def kdHasFreshNameB (v : StepView Sig) : Bool :=
  v.conclusions.all fun f => match f with
    | .KD t => !t.freshFree
    | _ => true

/-- The fact is a `KU`. -/
def isKUFact : GFact Sig → Bool
  | .KU _ => true
  | _ => false

/-- The fact is a `KD`. -/
def isKDFact : GFact Sig → Bool
  | .KD _ => true
  | _ => false

/-- The step derives the fact `f`, one of its conclusions: it concludes nothing else and logs
only `KU`. -/
def derivesB (v : StepView Sig) (f : GFact Sig) : Bool :=
  v.conclusions.all (fun g => decide (g = f)) && v.label.all (·.isKU)

/-- **The merges**: the step `b`, after `a`, derives no fact `P` selects that `a` concluded. -/
def mergedPairB (P : GFact Sig → Bool) (a b : StepView Sig) : Bool :=
  b.conclusions.all fun f => !(P f && derivesB b f) || !a.conclusions.contains f

/-- **Deconstruction before construction**: the step `b`, after `a`, concludes no `KD t` when `a`
concluded `KU t`, and concludes `KU t` after `a`'s `KD t` only as a `coerce`, or for a transparent
`t`. -/
def deconstructionFirstPairB (heads : List (Sig.FunSym × Nat)) (a b : StepView Sig) : Bool :=
  a.conclusions.all fun f => match f with
    | .KU t => !b.conclusions.contains (.KD t)
    | .KD t => !b.conclusions.contains (.KU t) || decide (b.rule = AttackerRules.coerce Sig) ||
        transparentB heads t
    | _ => true

/-- Every element is related to every later one. -/
def pairwiseOrderedB {α : Type} (rel : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (rel a) && pairwiseOrderedB rel as

/-- **The built-in redundancy criteria, decided on a witness**: no `coerce` of an application of
a head of `D.transparent`; and, each when `D` says the criteria include it, no `KD` of a term
without a fresh name (`D.freshNames`), no `KU` and no `KD` fact derived twice (`D.kuUnique`,
`D.kdUnique`), and deconstruction before construction (`D.kdBeforeKu`). -/
def nonRedundantB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  vs.all (noTransparentCoerceB D.transparent) &&
    (!D.freshNames || vs.all kdHasFreshNameB) &&
    (!D.kuUnique || pairwiseOrderedB (mergedPairB isKUFact) vs) &&
    (!D.kdUnique || pairwiseOrderedB (mergedPairB isKDFact) vs) &&
    (!D.kdBeforeKu || pairwiseOrderedB (deconstructionFirstPairB D.transparent) vs)

/-- **The built-in criteria on single steps, decided on a witness** (the first two conjuncts of
`nonRedundantB`): no `coerce` of an application of a transparent head, and, under fresh names,
no `KD` of a term without a fresh name. -/
def stepLocalB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  vs.all (noTransparentCoerceB D.transparent) && (!D.freshNames || vs.all kdHasFreshNameB)

/-- **The built-in criteria between two steps, decided on a witness** (the last three conjuncts
of `nonRedundantB`): no `KU` and no `KD` fact derived twice, and deconstruction before
construction. -/
def betweenStepsB (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Bool :=
  let vs := views registry w
  (!D.kuUnique || pairwiseOrderedB (mergedPairB isKUFact) vs) &&
    (!D.kdUnique || pairwiseOrderedB (mergedPairB isKDFact) vs) &&
    (!D.kdBeforeKu || pairwiseOrderedB (deconstructionFirstPairB D.transparent) vs)

/-- The built-in criteria on a witness are those on single steps and those between steps. -/
theorem nonRedundantB_eq (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (w : List (StepD Sig)) :
    nonRedundantB registry D w = (stepLocalB registry D w && betweenStepsB registry D w) := by
  simp only [nonRedundantB, stepLocalB, betweenStepsB, Bool.and_assoc]

/-- The first pair of steps, with their positions, that `rel` does not relate. -/
def firstUnordered {α : Type} (rel : α → α → Bool) (l : List α) : Option (Nat × Nat) :=
  l.zipIdx.findSome? fun (a, i) =>
    ((l.zipIdx.drop (i + 1)).find? fun (b, _) => !rel a b).map fun (_, j) => (i, j)

/-- **Why a witness is redundant**: the first criterion of `nonRedundantB` it fails, with the
steps; `none` when it passes.  Untrusted: it words messages. -/
def redundancy? (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (w : List (StepD Sig)) :
    Option String :=
  let vs := views registry w
  let name := fun (i : Nat) => match vs[i]? with
    | some v => s!"step {i} ({v.rule.name})"
    | none => s!"step {i}"
  let concl := fun (i : Nat) => match vs[i]? with
    | some v => String.intercalate ", " (v.conclusions.map toString)
    | none => ""
  match vs.findIdx? (!noTransparentCoerceB D.transparent ·) with
  | some i => some s!"{name i} coerces a transparent application: {concl i}"
  | none =>
  match if D.freshNames then vs.findIdx? (!kdHasFreshNameB ·) else none with
  | some i => some s!"{name i} concludes {concl i}, a term without a fresh name"
  | none =>
  match if D.kuUnique then firstUnordered (mergedPairB isKUFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdUnique then firstUnordered (mergedPairB isKDFact) vs else none with
  | some (i, j) => some s!"{name j} derives {concl j}, which {name i} concluded"
  | none =>
  match if D.kdBeforeKu then firstUnordered (deconstructionFirstPairB D.transparent) vs
    else none with
  | some (i, j) => some s!"{name j} concludes {concl j} after {name i} concluded {concl i}: \
      deconstruction comes before construction"
  | none => none

end Tamalean.Core.Witness

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness Tamalean.Core.Derivation

variable {Sig : GProtocolSignature}

/-! ## The certificate -/

/-- **A step's rule instance**: the rule of the step at `slot`, and the patterns its parameters
`⟨0⟩, ⟨1⟩, …` stand for in the context. -/
structure Node (Sig : GProtocolSignature) where
  slot : TimeMetaId
  rule : GLawfulProtocolRule Sig
  params : List Sig.GTermPattern

/-- **The certificate of a leaf**: the instances of its steps, and the explanations of the
attacker facts a source case solved. -/
structure Certificate (Sig : GProtocolSignature) where
  nodes : List (Node Sig) := []
  explanations : List (Explanation Sig) := []

/-- The patterns of a rule's parameters `⟨0⟩, ⟨1⟩, …` under `subst`. -/
def paramPatterns (lr : GLawfulProtocolRule Sig) (subst : TermMetaId → Sig.GTermPattern) :
    List Sig.GTermPattern :=
  (List.range (metaCeil (lr.rule.params ++ lr.rule.metas))).map fun k => subst ⟨k⟩

/-- **The certificate with the instances the context's nodes give**: a node (`Constraint.node`)
is a step's rule and its instance, so each is a node of the certificate, oldest first (a context
grows at its head), after those the certificate has.  Every step a reduction adds is a node, so
the instances of a leaf's steps are its nodes'.  The conditions of the solved check and the
construction read every other fact of a node through the context's expansion (`readCtx`), and
its instance from here. -/
def Certificate.withNodes (cert : Certificate Sig) (ctx : Ctx Sig) : Certificate Sig :=
  { cert with
    nodes := cert.nodes ++ (ctx.filterMap fun c => match c with
      | .node s n => some ⟨s, n.rule, paramPatterns n.rule n.σ⟩
      | _ => none).reverse }

/-- `refinedSourceBranches`, each branch with its case, as the explanation of the query `F`:
the ingredient facts are at the slots from the supply's next on. -/
def refinedSourceBranchesA (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (querySlot : TimeMetaId) (cases : List (FactSourceCase Sig)) :
    List (Explanation Sig × Ctx Sig) :=
  cases.map fun c =>
    (⟨F, querySlot, c, next.slot⟩, c.checked registry querySlot next.slot ++ ctx)

/-- `producerCases` where a source refinement's cases solve the query, each branch with its
case; `none` where its branches are those of the rules that produce the query, which add nothing
to the certificate (the instance of each branch's rule is the node it records). -/
def explainedCases (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (F : GFactPattern Sig) (slot : TimeMetaId) :
    Option (List (Explanation Sig × Ctx Sig)) :=
  match (registry.resolveSources refs F).refined with
  | some refined =>
      (refined.alternatives next ctx.sourceView).map
        (refinedSourceBranchesA registry next ctx F slot)
  | none => none

/-- **The branches of a reduction that takes a source case, annotated**: `checkReductionFrom`'s
branches for `producer` and `producerAt` where a source refinement's cases solve the query, each
with its case, the query read as the checker reads it, through the context's expansion; `none`
for every other reduction, which adds nothing to the certificate. -/
def annotatedBranches (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Explanation Sig × Ctx Sig))
  | .producer F =>
      match consumedSlot? F ctx.expand with
      | some slot => explainedCases registry refs next ctx F slot
      | none => none
  | .producerAt F slot =>
      if ctx.expand.contains (Constraint.factInState F slot) then
        explainedCases registry refs next ctx F slot
      else none
  | _ => none

theorem refinedSourceBranchesA_ctx (registry : GRuleRegistry Sig) (next : Supply)
    (ctx : Ctx Sig) (F : GFactPattern Sig) (querySlot : TimeMetaId)
    (cases : List (FactSourceCase Sig)) :
    (refinedSourceBranchesA registry next ctx F querySlot cases).map (·.2) =
      caseCtxs (refinedSourceBranches registry next ctx querySlot cases) := by
  simp [refinedSourceBranchesA, refinedSourceBranches, caseCtxs, Supply.case]

theorem explainedCases_ctx (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig)
    (F : GFactPattern Sig) (slot : TimeMetaId) (brs : List (Explanation Sig × Ctx Sig))
    (h : explainedCases registry refs next ctx F slot = some brs) :
    caseCtxs (producerCases registry refs next ctx F slot) = brs.map (·.2) := by
  unfold explainedCases at h
  unfold producerCases
  split at h
  · next refined hr =>
      rw [hr]
      cases ha : refined.alternatives next ctx.sourceView with
      | none => simp [ha] at h
      | some cases =>
          simp only [ha, Option.map_some, Option.some.injEq] at h
          subst h
          simp only [ha, refinedSourceBranchesA_ctx]
  · cases h

/-- **The annotated branches are the checker's**: without the annotations, they are the contexts
of the branches `checkReductionFrom` computes.  This pins the copy above to
`refinedSourceBranches`: a change to it that the copy does not follow fails here. -/
theorem annotatedBranches_ctx (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (next : Supply) (ctx : Ctx Sig)
    (r : Reduction Sig) (brs : List (Explanation Sig × Ctx Sig))
    (h : annotatedBranches registry refs next ctx r = some brs) :
    (checkReductionFrom registry refs next ctx r).map caseCtxs = some (brs.map (·.2)) := by
  cases r <;> simp only [annotatedBranches, reduceCtorEq] at h
  case producer F =>
    simp only [checkReductionFrom, checkProducerReduction]
    split at h
    · rename_i slot hs
      simp only [hs, Option.map_some, explainedCases_ctx registry refs next _ F slot brs h]
    · cases h
  case producerAt F slot =>
    simp only [checkReductionFrom, checkProducerAtReduction]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte, Option.map_some,
        explainedCases_ctx registry refs next _ F slot brs h]
    · cases h

/-- The explanation the step `st` of a path adds to the certificate, `child` being the context
its case leads to: that of the `st.case`-th of the branches that the search's pruning leaves
(`prunedCase`, as `prunedCases` prunes).  The step is replayed from the supply the search had
there (`PathStep.next`), so its branches are those the search took. -/
def annotationOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (st : PathStep Sig) (child : Ctx Sig) : Except String (Option (Explanation Sig)) :=
  match annotatedBranches registry refs st.next st.ctx st.move with
  | none => .ok none
  | some brs =>
      let kept := brs.filter fun br => !prunedCase registry br.2
      match kept[st.case]? with
      | some (a, c) =>
          if c.length == child.length then .ok (some a)
          else .error "the leaf's path does not replay: a step's case is not the context that \
            follows it"
      | none => .error "the leaf's path does not replay: a step has no such case"

/-- **The explanations the cases of a step add to the certificate**, one for each case the search's
pruning leaves (`prunedCase`), in order: for the move `r` at `ctx`, whose supply is `next`, that
takes a source case (`annotatedBranches`), each case's; for every other move, none.  The search
computes them once for the step and gives each case its own (`goGreedyCases`, `Memo.withCase`),
which is what the replay finds for the case (`annotationOf`). -/
def caseExplanations (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) : List (Option (Explanation Sig)) :=
  match annotatedBranches registry refs next ctx r with
  | none => []
  | some brs => (brs.filter fun br => !prunedCase registry br.2).map fun br => some br.1

/-- **The explanation the `k`-th case of a step adds to the certificate** (`caseExplanations`). -/
def caseExplanation (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig) (k : Nat) : Option (Explanation Sig) :=
  (caseExplanations registry refs next ctx r)[k]?.join

/-- The slot of the `i`-th recorded conclusion of an explanation's case: after its ingredient
facts' (`FactSourceCase.added`). -/
def Explanation.concludedSlot (e : Explanation Sig) (i : Nat) : TimeMetaId :=
  ⟨e.first + e.case.ingredientFacts.length + i⟩

/-- **The explanations of an explanation's recorded conclusions**, each with its slot: the
`i`-th, the `KD` of the `i`-th term of an extraction's path (`pathSteps`), is the extraction
along the path's first `i` steps, from the same ingredient facts. -/
def Explanation.steps (e : Explanation Sig) :
    List (GFactPattern Sig × DerivationShape × TimeMetaId) :=
  let prefixShape : Nat → Option DerivationShape := fun i => match e.case.derivation with
    | some (.extract path) | some (.extractLift path) => some (.extract (path.take i))
    | some (.extractModulo path) | some (.extractLiftModulo path) =>
        some (.extractModulo (path.take i))
    | _ => none
  e.case.concluded.zipIdx.filterMap fun (G, i) =>
    (prefixShape i).map fun d => (G, d, e.concludedSlot i)

/-- The explanation as the steps `later` of the path leave it: with each definition they
substitute (`Reduction.substitute`) substituted in it, and each term they rewrite
(`Reduction.normalize`) rewritten in it, in their order.  The leaf records the explanation's
fact and ingredients under the spelling those steps gave them (`Explanation.recordedIn`). -/
def Explanation.after (e : Explanation Sig) (later : List (PathStep Sig)) : Explanation Sig :=
  later.foldl (fun e st => e.afterMove st.move) e

/-- The certificate of the path `path` to the leaf `leaf`: the explanations of its steps, each
as the later steps of the path leave it (`Explanation.after`).  Its instances are the leaf's
nodes (`Certificate.withNodes`). -/
def certificateOf (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (leaf : Ctx Sig) : List (PathStep Sig) → Except String (Certificate Sig)
  | [] => .ok {}
  | st :: rest =>
      let child := match rest with
        | st' :: _ => st'.ctx
        | [] => leaf
      match certificateOf registry refs leaf rest, annotationOf registry refs st child with
      | .ok cert, .ok (some e) =>
          .ok { cert with explanations := e.after rest :: cert.explanations }
      | .ok cert, .ok none => .ok cert
      | .error e, _ | _, .error e => .error e

/-- **The certificate of an open leaf**, recovered from its path. -/
def certificate (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (leaf : OpenLeaf Sig) : Except String (Certificate Sig) :=
  certificateOf registry refs leaf.ctx leaf.path

/-! ## The valuation -/

/-- The public names of a term. -/
def termConsts {TSig : GTermSignature} : GTerm TSig → List String
  | .fresh _ => []
  | .const c => [c]
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => termConsts a

/-- The public names of a pattern. -/
def patConsts {TSig : GTermSignature} : GTermPattern TSig → List String
  | .metaVar _ | .fresh _ => []
  | .const c => [c]
  | .func _ args => args.attach.flatMap fun ⟨a, _⟩ => patConsts a

/-- The term patterns of a fact pattern. -/
def factArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

/-- The term patterns of an action pattern. -/
def actionArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

/-- The term patterns of a formula. -/
def formulaArgs : NNFFormula Sig → List Sig.GTermPattern
  | .tt | .ff => []
  | .atom _ (.action A _) => actionArgs A
  | .atom _ (.mEq a b) => [a, b]
  | .atom _ _ => []
  | .and a b | .or a b => formulaArgs a ++ formulaArgs b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => formulaArgs a

/-- The term patterns of a constraint. -/
def constraintArgs : Constraint Sig → List Sig.GTermPattern
  | .formula φ => formulaArgs φ
  | .frPremise n _ => [n]
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ => factArgs F
  | .termCondition (.isFresh t) | .termCondition (.isConst t) => [t]
  | .ruleAt _ _ => []
  | .node _ n => n.rule.rule.params.map n.σ
  | .edge _ _ _ _ | .chain _ _ _ _ => []
  | .irreducible p | .irreducibleAC p => [p]

/-- The term patterns of a rule. -/
def ruleArgs (lr : GLawfulProtocolRule Sig) : List Sig.GTermPattern :=
  lr.rule.premises.flatMap factArgs ++ lr.rule.actions.flatMap actionArgs
    ++ lr.rule.conclusions.flatMap factArgs

/-- The letter `A` moved on by `k`: `A`, …, `Z` for `k` below 26. -/
def columnLetter (k : Nat) : Char := Char.ofNat (65 + k)

/-- **The letters of the column name of `n`**, in the order of a spreadsheet's columns: `A`, …,
`Z`, `AA`, `AB`, …, `ZZ`, `AAA`, … (bijective base 26: the letters `A` to `Z` stand for the
digits 1 to 26).  The function recurses on `fuel`, of which `n + 1` is enough, so that the kernel
can evaluate it. -/
def columnLetters : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
      if n < 26 then [columnLetter n]
      else columnLetters fuel (n / 26 - 1) ++ [columnLetter (n % 26)]

/-- **The name the construction gives the `i`-th open public variable**: the column name of `i`
followed by a prime, `A'`, …, `Z'`, `AA'`, `AB'`, ….  No quoted name of Tamarin contains a prime,
since its lexer reads `'…'` up to the next prime or newline, and the `.spthy` reader scans the same
way; so a name the construction gives is none that a model or a lemma read from a file mentions.
Two indices get two names (`SolvedForm.publicName_injective`), and each has a prime, which the
test `unprimedName` reads (`Tamalean/Engine/Syntax/Names.lean`). -/
def publicName (i : Nat) : String :=
  String.ofList (columnLetters (i + 1) i ++ ['\''])

/-- **The names of the variables a leaf's definitions leave open**: a public name if the context
sorts the variable public (`publicVars`), a fresh name otherwise.  The fresh name of `?m` is
`~(b + m)`, with `b` above every fresh name of the context and the rules.  The `i`-th variable the
context sorts public, in the order of `publicVars`, gets the `i`-th primed name (`publicName`):
`A'`, `B'`, and so on.  The names are not tested against those of the context and the rules: they
are distinct from every name without a prime, which is every name a model and a lemma read from
Tamarin's syntax can mention, and which the scope of the completeness statements asks of the rules
and the seed (`Search.ModelScope.names`, `Search.SeedScope.names`). -/
def openNames (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Sig.TermValuation :=
  let defs := ctxDefs registry.theory ctx
  let n := defs.length + 1
  let pats := ctx.flatMap constraintArgs ++ registry.rules.flatMap ruleArgs
  let base := pats.foldl (fun b p => max b p.freshCeil) 0
  let pub := publicVars defs n ctx
  fun m =>
    match pub.idxOf? m.val with
    | some i => .const (publicName i)
    | none => .fresh (base + m.val)

/-- **The valuation of a leaf**: a metavariable goes to what the context's definitions resolve
it to, and a variable they leave open to a name of its own (`openNames`). -/
def valuation (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Sig.TermValuation :=
  let defs := ctxDefs registry.theory ctx
  let θ := openNames registry ctx
  fun m => (resolveN defs (defs.length + 1) (.metaVar m)).eval θ

/-! ## The slots: classes and order

The classes are the checker's (`slotClasses`, `classRep`, in `SlotClasses.lean`), whose cycle
closer reads the same orderings between them (`classOrderings`). -/

/-- The slots a constraint places something at, or reads the time points of: an ordering, a time
equality and a negated time equality its two slots.  The bound slots of a formula are none. -/
def constraintSlots : Constraint Sig → List Nat
  | .formula (.atom _ (.action _ s)) => [s.val]
  | .formula (.atom true (.tLt s t)) | .formula (.atom true (.tEq s t)) => [s.val, t.val]
  | .formula (.atom false (.tEq s t)) => [s.val, t.val]
  | .formula _ => []
  | .frPremise _ s | .factInState _ s | .premiseAt _ s | .ruleAt _ s | .conclusionAt _ s =>
      [s.val]
  | .termCondition _ => []
  | .node s _ => [s.val]
  | .edge s _ t _ | .chain s _ t _ => [s.val, t.val]
  | .irreducible _ | .irreducibleAC _ => []

/-- The pattern of a rule's parameter `m` at the instance `n`. -/
def Node.inst (n : Node Sig) (m : TermMetaId) : Sig.GTermPattern :=
  n.params.getD m.val (.metaVar m)

/-- **The equations that make the instances of one step agree.**  Two nodes of the certificate
with one rule, at slots the leaf identifies, are one step of a trace.  The construction takes
them for one instance of the rule, parameter by parameter: where the patterns of a parameter of
the rule are not one after the leaf's definitions (`Search.equated`, as the search tests before
it proposes `nodeEq` and the solved check reads two instances of one class), it equates them.

The search equates two such nodes itself, parameter by parameter (`Reduction.nodeEq`), so a
leaf of its search has these equations already.  A leaf whose merges were not all taken need
not: the later instance then leaves a parameter open, the valuation would give it a name of its
own, and the step would have two instances.  The certificate has each instance with its
parameters in order, so the construction equates by position.  A leaf that passes the solved
check's condition on classes and instances gets none (`SolvedForm.instanceEquations_eq_nil`):
the construction then reads the leaf as the check does.

The equations go to the valuation with the leaf's, which reads them as definitions where it can
(`ctxDefs`).  Like everything here they are a guess, which the witness check decides: two
instances that are one step under a symmetry of the rule's facts are equated wrongly, and the
leaf then gives no trace. -/
def instanceEquations (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig) :
    Ctx Sig :=
  let cls := slotClasses ctx
  let defs := ctxDefs registry.theory ctx
  cert.nodes.zipIdx.flatMap fun (n, i) =>
    match (cert.nodes.take i).find? fun m =>
        classRep cls m.slot.val == classRep cls n.slot.val && decide (m.rule = n.rule) with
    | some first =>
        n.rule.rule.params.filterMap fun x =>
          if equated registry defs (defs.length + 1) (first.inst x) (n.inst x) then none
          else some (Constraint.eqTerm (first.inst x) (n.inst x))
    | none => []

/-- **A class of slots, instantiated**: its steps, the facts the context places in the state
there, and the actions it observes there. -/
structure Group (Sig : GProtocolSignature) where
  rep : Nat
  nodes : List (Nat × GLawfulProtocolRule Sig × StepD Sig) := []
  facts : List (Nat × GFact Sig) := []
  actions : List (Nat × GAction Sig) := []
  /-- The conclusions the context records at the class: at a class without a step, those a
  source case's derivation concludes (`FactSourceCase.concluded`). -/
  concluded : List (Nat × GFact Sig) := []
  /-- The classes the context orders before the class (an ordering `#a < #b` with `#b` in it),
  each by its least slot: the class itself, where the context orders it before itself. -/
  before : List Nat := []
  /-- The classes the context separates from the class by a negated time equality (`¬(#a = #b)`
  with `#a` or `#b` in it), each by its least slot: the class itself, where the context separates
  two of its slots. -/
  apart : List Nat := []
  /-- The classes the context says no step lies after until the class (a statement
  `Constraint.adjacent` between `#a` and `#b` with `#b` in it), each by its least slot. -/
  adjAfter : List Nat := []

/-- **The instance of the step `lr` at `slot`**: the one the certificate records, the node's
(`Certificate.withNodes`). -/
def nodeAt (cert : Certificate Sig) (lr : GLawfulProtocolRule Sig) (slot : TimeMetaId) :
    Option (Node Sig) :=
  cert.nodes.find? fun n => n.slot == slot && decide (n.rule = lr)

/-- The steps a context's expansion names: each `ruleAt`, the rule of a node, in the context's
order. -/
def ruledSlots (ctx : Ctx Sig) : List (GLawfulProtocolRule Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .ruleAt lr s => some (lr, s)
    | _ => none

/-- The classes of the slots a context places something at (`constraintSlots`), each as the
least slot of the class in the table `cls` (`slotClasses`), in order. -/
def classReps (ctx : Ctx Sig) (cls : List (Nat × Nat)) : List Nat :=
  ((ctx.flatMap constraintSlots).map (classRep cls)).eraseDups.mergeSort

/-- The first of `xs` that `f` fails on, or the list of its results. -/
def mapExcept {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | a :: as =>
      match f a, mapExcept f as with
      | .ok b, .ok bs => .ok (b :: bs)
      | .error e, _ | _, .error e => .error e

/-- Two steps of one rule have one instance: the values of the rule's parameters agree, up to the
normalizer `T`.  A trace reads a step's facts and actions normalized, and a class is placed at a
step whose values have its step's normal forms (`Group.placedAtStep`), so two steps whose values
differ only modulo the theory are one step; the solved check reads the instances of one class
alike (`sameInstance`: `equated`, modulo the theory as the search reads them). -/
def sameStep (T : GTheory Sig) (lr : GLawfulProtocolRule Sig) (a b : StepD Sig) : Bool :=
  lr.rule.params.all fun m =>
    decide (T.normTerm (a.valuation m) = T.normTerm (b.valuation m))

/-- **The step of the `ruleAt` of `lr` at `s`**, instantiated by `tv`: its slot, its rule, and
its rule's index in the registry with the values of its instance (`nodeAt`) at the rule's
parameters. -/
def ruledStep (registry : GRuleRegistry Sig) (cert : Certificate Sig) (tv : Sig.TermValuation) :
    GLawfulProtocolRule Sig × TimeMetaId → Except String (Nat × GLawfulProtocolRule Sig × StepD Sig)
  | (lr, s) =>
      match nodeAt cert lr s with
      | none => .error s!"the step at #{s.val} ({lr.name}) has no recorded instance"
      | some n =>
          match registry.rules.findIdx? (decide <| · = lr) with
          | none => .error s!"the rule {lr.name} of the step at #{s.val} is not in the registry"
          | some i => .ok (s.val, lr, (⟨i, n.params.map (·.eval tv)⟩ : StepD Sig))

/-- The steps kept so far, with the step `x`, unless one of them is one rule instance with it. -/
def keepFirst (T : GTheory Sig) (acc : List (Nat × GLawfulProtocolRule Sig × StepD Sig))
    (x : Nat × GLawfulProtocolRule Sig × StepD Sig) :
    List (Nat × GLawfulProtocolRule Sig × StepD Sig) :=
  if acc.any (fun y => decide (y.2.1 = x.2.1) && sameStep T x.2.1 y.2.2 x.2.2) then acc
  else acc ++ [x]

/-- The steps of a class that are one rule instance (`sameStep`), as one step: the first of
each. -/
def dedupSteps (T : GTheory Sig) (mine : List (Nat × GLawfulProtocolRule Sig × StepD Sig)) :
    List (Nat × GLawfulProtocolRule Sig × StepD Sig) :=
  mine.foldl (keepFirst T) []

/-- **The class `r` of a context, instantiated** by `tv`, with the steps `nodes` of the
context's `ruleAt`s (`ruledStep`), `cls` being the classes of its slots. -/
def Group.of (T : GTheory Sig) (ctx : Ctx Sig) (cls : List (Nat × Nat))
    (tv : Sig.TermValuation) (nodes : List (Nat × GLawfulProtocolRule Sig × StepD Sig))
    (r : Nat) : Group Sig :=
  { rep := r
    nodes := dedupSteps T (nodes.filter (classRep cls ·.1 == r))
    facts := ctx.reverse.filterMap fun c => match c with
      | .factInState F s => if classRep cls s.val == r then some (s.val, F.evalT T tv) else none
      | _ => none
    actions := ctx.reverse.filterMap fun c => match c with
      | .formula (.atom true (.action A s)) =>
          if classRep cls s.val == r then some (s.val, A.evalT T tv) else none
      | _ => none
    concluded := ctx.reverse.filterMap fun c => match c with
      | .conclusionAt F s =>
          if classRep cls s.val == r then some (s.val, F.evalT T tv) else none
      | _ => none
    before := ctx.filterMap fun c => match c with
      | .formula (.atom true (.tLt a b)) =>
          if classRep cls b.val == r then some (classRep cls a.val) else none
      | _ => none
    apart := ctx.filterMap fun c => match c with
      | .formula (.atom false (.tEq a b)) =>
          if classRep cls a.val == r then some (classRep cls b.val)
          else if classRep cls b.val == r then some (classRep cls a.val) else none
      | _ => none
    adjAfter := ctx.filterMap fun c => match c with
      | .formula φ => match adjacentSlots? φ with
        | some (a, b) => if classRep cls b.val == r then some (classRep cls a.val) else none
        | none => none
      | _ => none }

/-- **The classes of a leaf, instantiated** by `tv`, in the order of their least slots.  A step
is its rule's index in the registry with its parameters' values; the steps of a class that are
one rule instance (`sameStep`) are one step. -/
def groups (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (cert : Certificate Sig)
    (tv : Sig.TermValuation) : Except String (List (Group Sig)) :=
  let cls := slotClasses ctx
  (mapExcept (ruledStep registry cert tv) (ruledSlots ctx)).map fun nodes =>
    (classReps ctx cls).map (Group.of registry.theory ctx cls tv nodes)

/-- The orderings of a context, between classes, each once. -/
def classEdges (ctx : Ctx Sig) : List (Nat × Nat) :=
  (classOrderings ctx).eraseDups

/-- **The orderings a source case's derivation relies on**, between classes: from the class of
each of its ingredient slots (but those of the ingredients its building step logs, which the
context does not place, `FactSourceCase.exploited`) to the class of each slot at which it
records a conclusion or a step (`Explanation.recordedIn`).  The derivation reads its
ingredients in the state, so its steps come after them, which the context does not record: it
orders both before the fact the case explains, and not one before the other.  The layout
prefers this order (`constructRead`); it does not ask it of the time points, which keep the
context's orderings only. -/
def derivationEdges (ctx : Ctx Sig) (cert : Certificate Sig) : List (Nat × Nat) :=
  let cls := slotClasses ctx
  (cert.explanations.flatMap fun e =>
    let made := (List.range e.case.concluded.length).map (e.concludedSlot ·) ++
      (if e.case.built.isNone then [] else [e.concludedSlot e.case.concluded.length])
    (e.case.ingredientFacts.zipIdx.filter (!e.case.exploited ·.1)).flatMap fun (_, i) =>
      made.filterMap fun t =>
        let a := classRep cls (e.first + i)
        let b := classRep cls t.val
        if a == b then none else some (a, b)).eraseDups

/-- Depth-first, the class `r` after the classes ordered before it. -/
def visit (edges : List (Nat × Nat)) : Nat → Nat → List Nat → List Nat
  | 0, _, order => order
  | fuel + 1, r, order =>
      if order.contains r then order
      else
        let before := ((edges.filter (·.2 == r)).map (·.1)).mergeSort
        let order := before.foldl (fun order p => visit edges fuel p order) order
        if order.contains r then order else order ++ [r]

/-- **The layout's order of preference**: the classes depth-first from those nothing comes
after, least slot first, each after the classes the context orders before it.  A linear extension
of the orderings when they have no cycle (`layoutOrder_follows`, in
`Tamalean/Core/Search/LayoutSound.lean`). -/
def layoutOrder (reps : List Nat) (edges : List (Nat × Nat)) : List Nat :=
  let sinks := reps.filter fun r => !edges.any (·.1 == r)
  (sinks ++ reps).foldl (fun order r => visit edges (reps.length + 1) r order) []

/-! ## The assembly -/

/-- An explanation at the leaf's instance. -/
structure Explained (Sig : GProtocolSignature) where
  fact : GFact Sig
  slot : Nat
  source : String
  shape : Option DerivationShape
  ingredients : List (GFact Sig)

/-- What the assembly reads. -/
structure Env (Sig : GProtocolSignature) where
  registry : GRuleRegistry Sig
  D : CriteriaData Sig
  explained : List (Explained Sig)
  /-- The fresh names a step of the leaf takes from a `Fr` premise: the attacker generates none
  of them himself. -/
  taken : List Sig.GTerm
  /-- The classes of the leaf, instantiated (`groups`): what the time points place. -/
  groups : List (Group Sig) := []

/-- The trace under construction: its steps, in reverse, the state after them, what the attacker
knows there, and the fresh names generated so far; and where the trace has what the leaf's slots
stand for (the time points are read off these). -/
structure Built (Sig : GProtocolSignature) where
  steps : List (StepD Sig) := []
  state : StateD Sig := ⟨[], []⟩
  known : Knowledge Sig := {}
  generated : List Sig.GTerm := []
  /-- Each fact a step concluded, with the position of the first step that concluded it. -/
  concluded : List (GFact Sig × Nat) := []
  /-- Each action a step logged, with the position of its step, the latest first. -/
  logged : List (GAction Sig × Nat) := []
  /-- The time points of the classes assembled so far: a class (its least slot) with its
  position in the trace. -/
  points : List (Nat × Nat) := []

/-- The state holds the fact. -/
def Built.holds (s : Built Sig) (f : GFact Sig) : Bool :=
  s.state.persistent.contains f || s.state.linear.contains f

/-! ## The criteria, step by step

The assembly keeps the built-in criteria by design: it adds a step only where the criteria keep
it after the trace so far (`admitsB`), and where they would not, it does what a trace they keep
does in its place (`admission`).  The criteria between two steps read what the earlier one
concludes, and the knowledge the assembly threads (`Built.known`) lists every attacker fact the
trace concludes, so a step is decided against it, and not against each earlier step. -/

/-- The step `st` of the rule `r` as the criteria read it (`views`): its rule, its conclusions
and its label. -/
def stepView (T : GTheory Sig) (r : GLawfulProtocolRule Sig) (st : StepD Sig) : StepView Sig :=
  ⟨r, conclusionsOf T r st.valuation, r.rule.actions.map (·.evalT T st.valuation)⟩

/-- **The criteria keep the step `v` after a trace whose attacker facts are `K`**: on the step
alone, it is no `coerce` of a transparent application, and it concludes no `KD` of a term without
a fresh name; between it and every earlier step, read off `K`, it derives no `KU` and no `KD` the
trace has, it concludes no `KD t` whose `KU` the trace has, and it concludes `KU t` whose `KD`
the trace has only as a `coerce` or for a transparent `t`.  Each where `D` says the criteria
include it, as `nonRedundantB` reads them. -/
def admitsB (D : CriteriaData Sig) (K : Knowledge Sig) (v : StepView Sig) : Bool :=
  noTransparentCoerceB D.transparent v && (!D.freshNames || kdHasFreshNameB v) &&
    v.conclusions.all fun f => match f with
      | .KU t => (!D.kuUnique || !derivesB v f || !K.ku.contains t) &&
          (!D.kdBeforeKu || !K.kd.contains t || decide (v.rule = AttackerRules.coerce Sig) ||
            transparentB D.transparent t)
      | .KD t => (!D.kdUnique || !derivesB v f || !K.kd.contains t) &&
          (!D.kdBeforeKu || !K.ku.contains t)
      | _ => true

/-- Why the criteria do not keep the step `v` after a trace whose attacker facts are `K`
(`admitsB`), in words.  Untrusted. -/
def unadmitted (D : CriteriaData Sig) (K : Knowledge Sig) (v : StepView Sig) : String :=
  let facts := String.intercalate ", " (v.conclusions.map toString)
  if !noTransparentCoerceB D.transparent v then s!"it coerces a transparent application: {facts}"
  else if D.freshNames && !kdHasFreshNameB v then
    s!"it concludes {facts}, a KD of a term without a fresh name"
  else
    let why := v.conclusions.findSome? fun f => match f with
      | .KU t =>
          if D.kuUnique && derivesB v f && K.ku.contains t then
            some s!"it derives {f}, which the trace has"
          else if D.kdBeforeKu && K.kd.contains t then
            some s!"it builds {f} after the trace concluded KD({t}): deconstruction comes \
              before construction"
          else none
      | .KD t =>
          if D.kdUnique && derivesB v f && K.kd.contains t then
            some s!"it derives {f}, which the trace has"
          else if D.kdBeforeKu && K.ku.contains t then
            some s!"it concludes {f} after the trace concluded KU({t}): deconstruction comes \
              before construction"
          else none
      | _ => none
    why.getD s!"it concludes {facts}"

/-- **What the assembly does with a step that derives one attacker fact** (`derivesB`) where the
criteria do not keep it after the trace so far, as a trace they keep does.  Every other step is
kept, and added if the criteria keep it (`admitsB`). -/
inductive Admission (Sig : GProtocolSignature) where
  /-- Add the step. -/
  | keep
  /-- The trace has the fact the step derives: the step that concluded it stands for it. -/
  | reuse (f : GFact Sig)
  /-- The step builds `KU t`, whose `KD` the trace has: a `coerce` of `t` in its place. -/
  | coerce (t : Sig.GTerm)
  /-- The step derives a `KD` that no trace the criteria keep concludes here: of a term without
  a fresh name, or of one whose `KU` the trace has.  It is left out; a step that needs the `KD`
  then cannot fire. -/
  | drop

/-- **The admission of the step `v`** after a trace whose attacker facts are `K`: a step that
derives `KU t` or `KD t` the trace has is reused (the merges), one that builds `KU t` whose `KD`
the trace has, other than a `coerce` and for a `t` that is not transparent, becomes a `coerce`,
and one that derives a `KD` of a term without a fresh name, or whose `KU` the trace has, is left
out; each where `D` says the criteria include it.  Any other step is kept. -/
def admission (D : CriteriaData Sig) (K : Knowledge Sig) (v : StepView Sig) : Admission Sig :=
  match v.conclusions with
  | [] => .keep
  | f :: _ =>
      if !derivesB v f then .keep
      else match f with
        | .KU t =>
            if D.kuUnique && K.ku.contains t then .reuse f
            else if D.kdBeforeKu && K.kd.contains t &&
                !decide (v.rule = AttackerRules.coerce Sig) && !transparentB D.transparent t then
              .coerce t
            else .keep
        | .KD t =>
            if D.kdUnique && K.kd.contains t then .reuse f
            else if D.freshNames && t.freshFree || D.kdBeforeKu && K.ku.contains t then .drop
            else .keep
        | _ => .keep

/-- **The step generates a fresh name the trace has generated** (its built-in `Fresh` action):
a trace that generates each fresh name once has no such step. -/
def regeneratesB (generated : List Sig.GTerm) (v : StepView Sig) : Bool :=
  v.label.any fun a => match a with
    | .Fresh t => generated.contains t
    | _ => false

/-- The position of the first step that concluded the fact `f`. -/
def Built.concludedAt (s : Built Sig) (f : GFact Sig) : Option Nat :=
  (s.concluded.find? (·.1 == f)).map (·.2)

/-- The position of the latest step that logged the action `a`. -/
def Built.loggedAt (s : Built Sig) (a : GAction Sig) : Option Nat :=
  (s.logged.find? (·.1 == a)).map (·.2)

/-- The knowledge after a step that concludes `concl`: its `KU` and `KD` facts are known. -/
def knownAfter (K : Knowledge Sig) (concl : List (GFact Sig)) : Knowledge Sig :=
  concl.foldl (fun K f => match f with
    | .KU t => K.addKU t
    | .KD t => K.addKD t
    | _ => K) K

/-- The trace under construction after the step `st` of the rule `r`, which fires in its state and
leads to `state`: the step is added, with its position recorded with what it concludes and logs,
and the attacker facts it concludes become known. -/
def Built.push (T : GTheory Sig) (s : Built Sig) (st : StepD Sig) (r : GLawfulProtocolRule Sig)
    (state : StateD Sig) : Built Sig :=
  let k := s.steps.length
  let concl := conclusionsOf T r st.valuation
  let label := r.rule.actions.map (·.evalT T st.valuation)
  let known := knownAfter s.known concl
  let generated := label.filterMap fun a =>
    match a with
    | .Fresh t => some t
    | _ => none
  let concluded := concl.foldl (fun acc f =>
    if acc.any (·.1 == f) then acc else (f, k) :: acc) s.concluded
  { s with
    steps := st :: s.steps, state, known, generated := generated ++ s.generated
    concluded, logged := label.map (·, k) ++ s.logged }

/-! ## Where a class is placed

The time point of a class is where the trace has what the class stands for.  For a class with a
step that is the step itself, when the assembly adds it; where the trace has what it concludes
already, or the criteria put another step in its place, it is the earlier step or the other one,
which need not be the class's.  A time point is recorded only where it places its class
(`Group.placedB`), as the realization reads it: the step there is of the class's rule, with its
values at the rule's parameters, up to the normalizer; or, for a class without a step, it logs
every action the class observes and concludes every conclusion it records.  The cut of a class
that only places facts in a state stands for it whatever it is.  A class without a step is
placed only where the state has the facts it places there, which a fact in a state at its slots
reads (`Constraint.holdsB`); at a class with a step they are premises of the step. -/

/-- The step at position `k` of the witness `w`, with its rule. -/
def stepRuleAt? (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat) :
    Option (GLawfulProtocolRule Sig × StepD Sig) :=
  w[k]?.bind fun st => registry.rules[st.rule]?.map (·, st)

/-- The class only places facts in a state: no step, no action, no recorded conclusion. -/
def Group.stateOnly (g : Group Sig) : Bool :=
  g.nodes.isEmpty && g.actions.isEmpty && g.concluded.isEmpty

/-- **The step `st'` of the rule `r'` stands for the class `g`**: for a class with one step `st`
of the rule `r`, `r'` is `r`, and `st'` has `st`'s values at `r`'s parameters, up to the
normalizer; for a class without a step, `st'` logs every action the class observes and concludes
every conclusion it records; for a class with two steps, none does. -/
def Group.placedAtStep (T : GTheory Sig) (g : Group Sig) (r' : GLawfulProtocolRule Sig)
    (st' : StepD Sig) : Bool :=
  match g.nodes with
  | [(_, r, st)] => decide (r' = r) && r.rule.params.all fun x =>
      decide (T.normTerm (st'.valuation x) = T.normTerm (st.valuation x))
  | [] =>
      g.actions.all (fun a => (stepView T r' st').label.contains a.2) &&
        g.concluded.all fun f => (stepView T r' st').conclusions.contains f.2
  | _ :: _ :: _ => false

/-- **The time point `k` of the witness `w` stands for the class `g`**: a class that only places
facts in a state anywhere (its cut), any other where the step at `k` stands for it
(`Group.placedAtStep`). -/
def Group.standsB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (g : Group Sig)
    (k : Nat) : Bool :=
  g.stateOnly || match stepRuleAt? registry w k with
    | some (r', st') => g.placedAtStep registry.theory r' st'
    | none => false

/-- **The state at the time point `k` of the witness `w` has the fact `f`**, for a `k` within the
witness: the state after its first `k` steps (`stateAtD`), as a fact in a state at a slot is read
(`Constraint.holdsB`). -/
def stateHasB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat) (f : GFact Sig) :
    Bool :=
  decide (k ≤ w.length) && match stateAtD registry w k with
    | some S => S.linear.contains f || S.persistent.contains f
    | none => false

/-- **The time point `k` of the witness `w` places the class `g`**: it stands for the class
(`Group.standsB`), and, for a class without a step, the state there has every fact the class
places in it (`stateHasB`).  At a class with a step those facts are premises of the step, which
fires in that state. -/
def Group.placedB (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (g : Group Sig)
    (k : Nat) : Bool :=
  g.standsB registry w k && (!g.nodes.isEmpty || g.facts.all fun f => stateHasB registry w k f.2)

/-- **The time point `k` of the class `r` keeps the order of the time points `points`** of the
classes `gs`: the context orders `r` not before itself, every class it orders before `r` has its
time points before `k`, and every class it orders `r` before has them after `k`. -/
def orderedB (gs : List (Group Sig)) (points : List (Nat × Nat)) (r k : Nat) : Bool :=
  gs.all (fun g => g.rep != r || !g.before.contains r &&
      g.before.all fun a => points.all fun p => p.1 != a || decide (p.2 < k)) &&
    points.all fun q => gs.all fun g => g.rep != q.1 || !g.before.contains r || decide (k < q.2)

/-- **The time point `k` of the class `r` keeps the classes the context separates apart** from
the time points `points` of the classes `gs`: the context separates no two slots of `r`, no class
it separates from `r` has its time point at `k`, and no class whose time point is `k` is one the
context separates `r` from. -/
def apartB (gs : List (Group Sig)) (points : List (Nat × Nat)) (r k : Nat) : Bool :=
  gs.all (fun g => g.rep != r || !g.apart.contains r &&
      g.apart.all fun a => points.all fun p => p.1 != a || p.2 != k) &&
    points.all fun q => gs.all fun g => g.rep != q.1 || !g.apart.contains r || q.2 != k

/-- **The time point `k` of the class `r` leaves no step between two slots the context says are
adjacent** (`Constraint.adjacent`), with the time points `points` of the classes `gs`: every other
class the context says no step lies after until `r` has its time point already, at most one
before `k`, and every class whose time point is recorded and that the context says no step lies
after `r` until has it at most one after `k`. -/
def adjacentB (gs : List (Group Sig)) (points : List (Nat × Nat)) (r k : Nat) : Bool :=
  gs.all (fun g => g.rep != r || g.adjAfter.all fun a => a == r ||
      points.any (·.1 == a) && points.all fun p => p.1 != a || decide (k ≤ p.2 + 1)) &&
    points.all fun q => gs.all fun g =>
      g.rep != q.1 || q.1 == r || !g.adjAfter.contains r || decide (q.2 ≤ k + 1)

/-! ## The invariant of the assembly

The trace under construction is carried with a proof of `Built.Sound`: the knowledge it threads
has every attacker fact its steps conclude, and it meets the built-in criteria, as `D` has them;
it replays to the state the construction threads, which is how the construction decides that a
step fires; and it generates each fresh name once, the names it generates being recorded.  What
it records is the trace's: every step is of a rule of the registry, every recorded conclusion and
action is the step's at its position, every time point places its class, one of the leaf's
classes `gs` (`Group.placedB`), the time points keep the orderings between those classes
(`Group.before`), and two classes the leaf separates by a negated time equality have two time
points (`Group.apart`).
The assembly's state is the trace with that proof (`BuildM`), so every state the assembly reaches
keeps the invariant, and so does the trace it ends with (`constructSound`).  Only `Built.push`
adds a step, and the assembly pushes a step only where it fires in that state, generates no name
the trace has generated (`regeneratesB`), and the criteria keep it after the trace so far
(`admitsB`), which keeps the invariant (`Built.Sound.push`); a time point is recorded only where
it places its class, keeps the orderings with the time points recorded so far, and is none of a
class the leaf separates from it (`Built.Sound.withPoint`). -/

section Invariant

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- The `KU` known after a step: what was known, and what it concludes. -/
theorem mem_knownAfter_ku : ∀ (concl : List (GFact Sig)) (K : Knowledge Sig) (t : Sig.GTerm),
    t ∈ (knownAfter K concl).ku ↔ t ∈ K.ku ∨ GFact.KU t ∈ concl
  | [], K, t => by simp [knownAfter]
  | f :: concl, K, t => by
      show t ∈ (knownAfter _ concl).ku ↔ _
      rw [mem_knownAfter_ku concl]
      cases f <;> simp [Knowledge.addKU, Knowledge.addKD, or_assoc, eq_comm] <;> exact or_left_comm

/-- The `KD` known after a step: what was known, and what it concludes. -/
theorem mem_knownAfter_kd : ∀ (concl : List (GFact Sig)) (K : Knowledge Sig) (t : Sig.GTerm),
    t ∈ (knownAfter K concl).kd ↔ t ∈ K.kd ∨ GFact.KD t ∈ concl
  | [], K, t => by simp [knownAfter]
  | f :: concl, K, t => by
      show t ∈ (knownAfter _ concl).kd ↔ _
      rw [mem_knownAfter_kd concl]
      cases f <;> simp [Knowledge.addKU, Knowledge.addKD, or_assoc, eq_comm] <;> exact or_left_comm

/-- The steps of a witness with one more step, as the criteria read them. -/
theorem views_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} (hr : registry.rules[st.rule]? = some r) :
    views registry (w ++ [st]) = views registry w ++ [stepView registry.theory r st] := by
  simp [views, instances, List.filterMap_append, hr, stepView]

/-- Every element related to every later one, with one more element. -/
theorem pairwiseOrderedB_append_single {α : Type} (rel : α → α → Bool) (b : α) :
    ∀ l : List α, pairwiseOrderedB rel (l ++ [b]) = (pairwiseOrderedB rel l && l.all (rel · b))
  | [] => by simp [pairwiseOrderedB]
  | a :: l => by
      simp only [List.cons_append, pairwiseOrderedB, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, pairwiseOrderedB_append_single rel b l]
      cases rel a b <;> cases l.all (rel a) <;> cases pairwiseOrderedB rel l <;>
        cases l.all (rel · b) <;> rfl

/-- **The knowledge `K` has every attacker fact the step `a` concludes.** -/
def Knows (K : Knowledge Sig) (a : StepView Sig) : Prop :=
  (∀ t, GFact.KU t ∈ a.conclusions → t ∈ K.ku) ∧
    (∀ t, GFact.KD t ∈ a.conclusions → t ∈ K.kd)

/-- Knowledge is kept. -/
theorem Knows.after {K : Knowledge Sig} {a : StepView Sig} (h : Knows K a)
    (concl : List (GFact Sig)) : Knows (knownAfter K concl) a :=
  ⟨fun t ht => (mem_knownAfter_ku concl K t).mpr (.inl (h.1 t ht)),
    fun t ht => (mem_knownAfter_kd concl K t).mpr (.inl (h.2 t ht))⟩

/-- **A step the criteria keep after `K` derives no `KU` an earlier step `a` concluded**, where
`K` has what `a` concludes. -/
theorem mergedKU_of_admitsB {K : Knowledge Sig} {a v : StepView Sig} (hK : Knows K a)
    (hD : D.kuUnique = true) (h : admitsB D K v = true) : mergedPairB isKUFact a v = true := by
  simp only [admitsB, Bool.and_eq_true, List.all_eq_true] at h
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  have hf' := h.2 f hf
  cases f with
  | KU t =>
      simp only [hD, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hf'
      simp only [isKUFact, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
      rcases hf'.1 with hd | hk
      · exact .inl hd
      · refine .inr (Bool.eq_false_iff.mpr fun hc => ?_)
        rw [List.contains_iff_mem.mpr (hK.1 t (List.contains_iff_mem.mp hc))] at hk
        cases hk
  | _ => simp [isKUFact]

/-- **A step the criteria keep after `K` derives no `KD` an earlier step `a` concluded.** -/
theorem mergedKD_of_admitsB {K : Knowledge Sig} {a v : StepView Sig} (hK : Knows K a)
    (hD : D.kdUnique = true) (h : admitsB D K v = true) : mergedPairB isKDFact a v = true := by
  simp only [admitsB, Bool.and_eq_true, List.all_eq_true] at h
  simp only [mergedPairB, List.all_eq_true]
  intro f hf
  have hf' := h.2 f hf
  cases f with
  | KD t =>
      simp only [hD, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hf'
      simp only [isKDFact, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
      rcases hf'.1 with hd | hk
      · exact .inl hd
      · refine .inr (Bool.eq_false_iff.mpr fun hc => ?_)
        rw [List.contains_iff_mem.mpr (hK.2 t (List.contains_iff_mem.mp hc))] at hk
        cases hk
  | _ => simp [isKDFact]

/-- **A step the criteria keep after `K` comes after an earlier step `a` as deconstruction
before construction has it.** -/
theorem deconstructionFirst_of_admitsB {K : Knowledge Sig} {a v : StepView Sig}
    (hK : Knows K a) (hD : D.kdBeforeKu = true) (h : admitsB D K v = true) :
    deconstructionFirstPairB D.transparent a v = true := by
  simp only [admitsB, Bool.and_eq_true, List.all_eq_true] at h
  simp only [deconstructionFirstPairB, List.all_eq_true]
  intro f hf
  cases f with
  | KU t =>
      have hk : K.ku.contains t = true := List.contains_iff_mem.mpr (hK.1 t hf)
      show (!v.conclusions.contains (GFact.KD t)) = true
      cases hc : v.conclusions.contains (GFact.KD t)
      · rfl
      · have := h.2 _ (List.contains_iff_mem.mp hc)
        simp only [hD, hk, Bool.not_true, Bool.false_or, Bool.and_false] at this
        cases this
  | KD t =>
      have hk : K.kd.contains t = true := List.contains_iff_mem.mpr (hK.2 t hf)
      show (!v.conclusions.contains (GFact.KU t) || decide (v.rule = AttackerRules.coerce Sig) ||
        transparentB D.transparent t) = true
      cases hc : v.conclusions.contains (GFact.KU t)
      · rfl
      · have := h.2 _ (List.contains_iff_mem.mp hc)
        simp only [hD, hk, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
        simp only [Bool.not_true, Bool.false_or]
        exact this.2
  | _ => rfl

/-- The criteria on single steps, on a witness with one more step the criteria keep. -/
theorem stepLocalB_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} {K : Knowledge Sig} (hr : registry.rules[st.rule]? = some r)
    (hw : stepLocalB registry D w = true)
    (h : admitsB D K (stepView registry.theory r st) = true) :
    stepLocalB registry D (w ++ [st]) = true := by
  simp only [stepLocalB, views_append_single hr, List.all_append, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw ⊢
  simp only [admitsB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨⟨hw.1, h.1.1⟩, ?_⟩
  rcases hw.2 with hf | hf
  · exact .inl hf
  · rcases h.1.2 with hf' | hf'
    · exact .inl hf'
    · exact .inr ⟨hf, hf'⟩

/-- The criteria between steps, on a witness with one more step the criteria keep after it,
where the knowledge has every attacker fact the witness concludes. -/
theorem betweenStepsB_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} {K : Knowledge Sig} (hr : registry.rules[st.rule]? = some r)
    (hK : ∀ a ∈ views registry w, Knows K a) (hw : betweenStepsB registry D w = true)
    (h : admitsB D K (stepView registry.theory r st) = true) :
    betweenStepsB registry D (w ++ [st]) = true := by
  simp only [betweenStepsB, views_append_single hr, pairwiseOrderedB_append_single,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw ⊢
  obtain ⟨⟨hu, hd⟩, ho⟩ := hw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rcases hu with hu | hu
    · exact .inl hu
    · cases hD : D.kuUnique
      · exact .inl rfl
      · exact .inr ⟨hu, List.all_eq_true.mpr fun a ha => mergedKU_of_admitsB (hK a ha) hD h⟩
  · rcases hd with hd | hd
    · exact .inl hd
    · cases hD : D.kdUnique
      · exact .inl rfl
      · exact .inr ⟨hd, List.all_eq_true.mpr fun a ha => mergedKD_of_admitsB (hK a ha) hD h⟩
  · rcases ho with ho | ho
    · exact .inl ho
    · cases hD : D.kdBeforeKu
      · exact .inl rfl
      · exact .inr ⟨ho, List.all_eq_true.mpr fun a ha =>
          deconstructionFirst_of_admitsB (hK a ha) hD h⟩

/-- Firing the steps of two witnesses, one after the other. -/
theorem replayFromD_append (registry : GRuleRegistry Sig) :
    ∀ (s : StateD Sig) (a b : List (StepD Sig)),
      replayFromD registry s (a ++ b) = (replayFromD registry s a).bind (replayFromD registry · b)
  | s, [], b => by simp [replayFromD]
  | s, st :: a, b => by
      simp only [List.cons_append, replayFromD]
      cases registry.rules[st.rule]? with
      | none => rfl
      | some r =>
          simp only
          cases fireD registry.theory s r st.valuation with
          | none => rfl
          | some s' => exact replayFromD_append registry s' a b

/-- A witness that replays to `s`, with one more step that fires there, replays. -/
theorem replayD_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} {s state : StateD Sig} (hw : replayD registry w = some s)
    (hr : registry.rules[st.rule]? = some r)
    (hf : fireD registry.theory s r st.valuation = some state) :
    replayD registry (w ++ [st]) = some state := by
  unfold replayD at hw ⊢
  rw [replayFromD_append, hw]
  simp [replayFromD, hr, hf]

/-- The labels of a witness with one more step. -/
theorem labelsD_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} (hr : registry.rules[st.rule]? = some r) :
    labelsD registry (w ++ [st]) =
      labelsD registry w ++ [(stepView registry.theory r st).label] := by
  simp [labelsD, instances, List.filterMap_append, hr, stepView]

/-- The fresh names of labels with one more label: those of the new one are at its position. -/
theorem freshOccs_append_single (L : List (List (GAction Sig))) (l : List (GAction Sig)) :
    ∃ ys, freshOccs (L ++ [l]) = freshOccs L ++ ys ∧
      ∀ y ∈ ys, y.2 = L.length ∧ GAction.Fresh y.1 ∈ l := by
  refine ⟨_, by simp [freshOccs, List.zipIdx_append, List.flatMap_append]; rfl, ?_⟩
  intro y hy
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.mp hy
  cases a with
  | Fresh t =>
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨rfl, ha⟩
  | _ => cases h

/-- No two entries of one name at different positions, in two lists. -/
theorem pairwiseB_append : ∀ (xs ys : List (Sig.GTerm × Nat)), pairwiseB xs = true →
    pairwiseB ys = true → (∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) →
    pairwiseB (xs ++ ys) = true
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hc => by
      simp only [pairwiseB, List.cons_append, Bool.and_eq_true, List.all_append,
        List.all_eq_true] at hx ⊢
      refine ⟨⟨hx.1, fun y hy' => ?_⟩,
        pairwiseB_append xs ys hx.2 hy fun a ha b hb => hc a (.tail _ ha) b hb⟩
      simp [hc x (.head _) y hy']

/-- Entries at one position have no two of one name at different positions. -/
theorem pairwiseB_of_position (n : Nat) :
    ∀ ys : List (Sig.GTerm × Nat), (∀ y ∈ ys, y.2 = n) → pairwiseB ys = true
  | [], _ => rfl
  | y :: ys, h => by
      simp only [pairwiseB, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun z hz => ?_, pairwiseB_of_position n ys fun a ha => h a (.tail _ ha)⟩
      simp [h y (.head _), h z (.tail _ hz)]

/-- The step at a position of a witness is the step there of every witness that extends it. -/
theorem stepRuleAt?_append {w : List (StepD Sig)} {k : Nat}
    {x : GLawfulProtocolRule Sig × StepD Sig} (h : stepRuleAt? registry w k = some x)
    (ys : List (StepD Sig)) : stepRuleAt? registry (w ++ ys) k = some x := by
  unfold stepRuleAt? at h ⊢
  cases hw : w[k]? with
  | none => simp [hw] at h
  | some y =>
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hw).1, hw]
      rw [hw] at h
      exact h

/-- The step a witness ends with is at its length. -/
theorem stepRuleAt?_append_single {w : List (StepD Sig)} {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} (hr : registry.rules[st.rule]? = some r) :
    stepRuleAt? registry (w ++ [st]) w.length = some (r, st) := by
  simp [stepRuleAt?, hr]

/-- The states of a replay up to the end of a witness are those of the replay of every witness
that extends it. -/
theorem statesFromD_append :
    ∀ (S₀ : StateD Sig) (w ys : List (StepD Sig)) (k : Nat) (S : StateD Sig), k ≤ w.length →
      (statesFromD registry S₀ w)[k]? = some S → (statesFromD registry S₀ (w ++ ys))[k]? = some S
  | S₀, [], ys, k, S, hk, h => by
      simp only [List.length_nil, Nat.le_zero] at hk
      subst hk
      simp only [statesFromD, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      cases ys <;> simp [statesFromD]
  | S₀, st :: w, ys, 0, S, _, h => by
      simpa [statesFromD] using h
  | S₀, st :: w, ys, k + 1, S, hk, h => by
      simp only [List.cons_append, statesFromD, List.getElem?_cons_succ] at h ⊢
      cases hr : registry.rules[st.rule]? with
      | none => simp [hr] at h
      | some r =>
          simp only [hr] at h ⊢
          cases hf : fireD registry.theory S₀ r st.valuation with
          | none => simp [hf] at h
          | some S' =>
              simp only [hf] at h ⊢
              exact statesFromD_append S' w ys k S (by simp at hk; omega) h

/-- A fact the state has at a time point within a witness, it has there in every witness that
extends it. -/
theorem stateHasB_append {w : List (StepD Sig)} {k : Nat} {f : GFact Sig}
    (h : stateHasB registry w k f = true) (ys : List (StepD Sig)) :
    stateHasB registry (w ++ ys) k f = true := by
  unfold stateHasB stateAtD at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨hk, h⟩ := h
  have hmin : min k w.length = k := Nat.min_eq_left hk
  have hmin' : min k (w ++ ys).length = k := Nat.min_eq_left (by simp; omega)
  rw [hmin] at h
  rw [hmin']
  refine ⟨by simp; omega, ?_⟩
  cases hS : (statesFromD registry ⟨[], []⟩ w)[k]? with
  | none => rw [hS] at h; cases h
  | some S =>
      rw [hS] at h
      rw [statesFromD_append _ w ys k S hk hS]
      exact h

/-- A time point that places a class places it in every witness that extends the trace. -/
theorem Group.placedB_append {w : List (StepD Sig)} {g : Group Sig} {k : Nat}
    (h : g.placedB registry w k = true) (ys : List (StepD Sig)) :
    g.placedB registry (w ++ ys) k = true := by
  unfold Group.placedB at h ⊢
  obtain ⟨h, hs⟩ := (Bool.and_eq_true _ _).mp h
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  rotate_left
  · rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · rw [hs, Bool.true_or]
    · rw [List.all_eq_true] at hs
      exact Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mpr fun f hf =>
        stateHasB_append (hs f hf) ys))
  unfold Group.standsB at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [h, Bool.true_or]
  · cases hx : stepRuleAt? registry w k with
    | none => rw [hx] at h; cases h
    | some x =>
        rw [hx] at h
        rw [stepRuleAt?_append hx ys, h, Bool.or_true]

/-- The step at position `k` of the witness `w` concludes `f`. -/
def StepConcludes (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat)
    (f : GFact Sig) : Prop :=
  ∃ r st, stepRuleAt? registry w k = some (r, st) ∧ f ∈ (stepView registry.theory r st).conclusions

/-- The step at position `k` of the witness `w` logs `a`. -/
def StepLogs (registry : GRuleRegistry Sig) (w : List (StepD Sig)) (k : Nat)
    (a : GAction Sig) : Prop :=
  ∃ r st, stepRuleAt? registry w k = some (r, st) ∧ a ∈ (stepView registry.theory r st).label

theorem StepConcludes.append {w : List (StepD Sig)} {k : Nat} {f : GFact Sig}
    (h : StepConcludes registry w k f) (ys : List (StepD Sig)) :
    StepConcludes registry (w ++ ys) k f :=
  let ⟨r, st, hx, hf⟩ := h
  ⟨r, st, stepRuleAt?_append hx ys, hf⟩

theorem StepLogs.append {w : List (StepD Sig)} {k : Nat} {a : GAction Sig}
    (h : StepLogs registry w k a) (ys : List (StepD Sig)) : StepLogs registry (w ++ ys) k a :=
  let ⟨r, st, hx, ha⟩ := h
  ⟨r, st, stepRuleAt?_append hx ys, ha⟩

/-- What `Built.push` records as concluded: what was, and the step's new conclusions at its
position. -/
theorem mem_foldl_concluded {k : Nat} :
    ∀ (concl : List (GFact Sig)) (acc : List (GFact Sig × Nat)) (p : GFact Sig × Nat),
      p ∈ concl.foldl (fun acc f => if acc.any (·.1 == f) then acc else (f, k) :: acc) acc →
      p ∈ acc ∨ (p.2 = k ∧ p.1 ∈ concl)
  | [], acc, p, h => .inl h
  | f :: concl, acc, p, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_concluded concl _ p h with h | ⟨hk, hc⟩
      · split at h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨rfl, List.mem_cons_self⟩
          · exact .inl h
      · exact .inr ⟨hk, List.mem_cons_of_mem _ hc⟩

/-- **The invariant of the assembly**: the knowledge has every attacker fact a step of the trace
under construction concludes, and the trace meets the built-in criteria, as `D` has them, replays
to the state the construction threads, and generates each fresh name once; every step is of a
rule of the registry, every recorded conclusion and action is the step's at its position, and
every time point places its class, one of the leaf's classes `gs`, and keeps the orderings
between them. -/
structure Built.Sound (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (gs : List (Group Sig)) (s : Built Sig) : Prop where
  /-- The knowledge has every attacker fact the trace concludes. -/
  known : ∀ a ∈ views registry s.steps.reverse, Knows s.known a
  /-- The criteria on single steps hold on the trace. -/
  stepLocal : stepLocalB registry D s.steps.reverse = true
  /-- The criteria between steps hold on the trace. -/
  betweenSteps : betweenStepsB registry D s.steps.reverse = true
  /-- The trace replays, to the state the construction threads. -/
  replays : replayD registry s.steps.reverse = some s.state
  /-- The fresh names the trace generates are recorded. -/
  generated : ∀ p ∈ freshOccs (labelsD registry s.steps.reverse), p.1 ∈ s.generated
  /-- The trace generates each fresh name once. -/
  freshUnique : freshUniqueB (labelsD registry s.steps.reverse) = true
  /-- Every step is of a rule of the registry. -/
  rules : ∀ st ∈ s.steps, (registry.rules[st.rule]?).isSome = true
  /-- Every recorded conclusion is the step's at its position. -/
  concluded : ∀ p ∈ s.concluded, StepConcludes registry s.steps.reverse p.2 p.1
  /-- Every recorded action is logged by the step at its position. -/
  logged : ∀ p ∈ s.logged, StepLogs registry s.steps.reverse p.2 p.1
  /-- Every time point places its class (`Group.placedB`), one of `gs`. -/
  placed : ∀ p ∈ s.points, ∃ g ∈ gs, g.rep = p.1 ∧ g.placedB registry s.steps.reverse p.2 = true
  /-- The time points keep the context's orderings between the classes `gs`
  (`Group.before`). -/
  ordered : ∀ p ∈ s.points, ∀ q ∈ s.points, ∀ g ∈ gs, g.rep = q.1 → p.1 ∈ g.before → p.2 < q.2
  /-- Two classes the context separates by a negated time equality have two time points
  (`Group.apart`). -/
  apart : ∀ p ∈ s.points, ∀ q ∈ s.points, ∀ g ∈ gs, g.rep = q.1 → p.1 ∈ g.apart → p.2 ≠ q.2
  /-- No step lies between the time points of two classes the context says are adjacent
  (`Group.adjAfter`): the later is at most one after the earlier. -/
  adjacent : ∀ p ∈ s.points, ∀ q ∈ s.points, ∀ g ∈ gs, g.rep = q.1 → p.1 ∈ g.adjAfter →
    p.1 ≠ q.1 → q.2 ≤ p.2 + 1
  /-- A class has a time point only where every other class the context says no step lies after
  until it has one (`Group.adjAfter`). -/
  adjacentPlaced : ∀ q ∈ s.points, ∀ g ∈ gs, g.rep = q.1 → ∀ a ∈ g.adjAfter, a ≠ q.1 →
    ∃ p ∈ s.points, p.1 = a

/-- The empty trace keeps the invariant. -/
theorem Built.Sound.empty {gs : List (Group Sig)} : ({} : Built Sig).Sound registry D gs where
  known := by simp [views, instances]
  stepLocal := by simp [stepLocalB, views, instances]
  betweenSteps := by simp [betweenStepsB, views, instances, pairwiseOrderedB]
  replays := rfl
  generated := by simp [freshOccs, labelsD, instances]
  freshUnique := by simp [freshUniqueB, freshOccs, labelsD, instances, pairwiseB]
  rules := by simp
  concluded := by simp
  logged := by simp
  placed := by simp
  ordered := by simp
  apart := by simp
  adjacent := by simp
  adjacentPlaced := by simp

/-- **A step the criteria keep, which fires in the state and generates no fresh name the trace
has generated, keeps the invariant.** -/
theorem Built.Sound.push {gs : List (Group Sig)} {s : Built Sig} (hs : s.Sound registry D gs)
    {st : StepD Sig}
    {r : GLawfulProtocolRule Sig} {state : StateD Sig} (hr : registry.rules[st.rule]? = some r)
    (hf : fireD registry.theory s.state r st.valuation = some state)
    (h : admitsB D s.known (stepView registry.theory r st) = true)
    (hg : regeneratesB s.generated (stepView registry.theory r st) = false) :
    (s.push registry.theory st r state).Sound registry D gs := by
  have hrev : (s.push registry.theory st r state).steps.reverse = s.steps.reverse ++ [st] := by
    simp [Built.push]
  have hlen : s.steps.length = s.steps.reverse.length := List.length_reverse.symm
  have hnew : stepRuleAt? registry (s.steps.reverse ++ [st]) s.steps.length = some (r, st) := by
    rw [hlen]
    exact stepRuleAt?_append_single hr
  have hknown : (s.push registry.theory st r state).known =
      knownAfter s.known (stepView registry.theory r st).conclusions := rfl
  have hgen : (s.push registry.theory st r state).generated =
      (stepView registry.theory r st).label.filterMap (fun a => match a with
        | .Fresh t => some t
        | _ => none) ++ s.generated := rfl
  obtain ⟨ys, hys, hy⟩ := freshOccs_append_single (labelsD registry s.steps.reverse)
    (stepView registry.theory r st).label
  have hfresh : ∀ y ∈ ys, y.1 ∉ s.generated := fun y hy' hin => by
    simp only [regeneratesB, List.any_eq_false] at hg
    exact absurd hin (by simpa using hg _ (hy y hy').2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.ordered, hs.apart, hs.adjacent,
    hs.adjacentPlaced⟩
  · rw [hrev, views_append_single hr, hknown]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact (hs.known a ha).after _
    · rw [List.mem_singleton.mp ha]
      exact ⟨fun t ht => (mem_knownAfter_ku _ _ t).mpr (.inr ht),
        fun t ht => (mem_knownAfter_kd _ _ t).mpr (.inr ht)⟩
  · rw [hrev]
    exact stepLocalB_append_single hr hs.stepLocal h
  · rw [hrev]
    exact betweenStepsB_append_single hr hs.known hs.betweenSteps h
  · rw [hrev]
    exact replayD_append_single hs.replays hr hf
  · rw [hrev, labelsD_append_single hr, hys, hgen]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_right _ (hs.generated p hp)
    · refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, (hy p hp).2, rfl⟩)
  · rw [hrev, labelsD_append_single hr]
    unfold freshUniqueB
    rw [hys]
    exact pairwiseB_append _ _ hs.freshUnique
      (pairwiseB_of_position _ ys fun y hy' => (hy y hy').1)
      fun x hx y hy' heq => hfresh y hy' (heq ▸ hs.generated x hx)
  · intro x hx
    simp only [Built.push, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [hr]
    · exact hs.rules x hx
  · rw [hrev]
    intro p hp
    rcases mem_foldl_concluded _ _ p hp with hp | ⟨hk, hc⟩
    · exact (hs.concluded p hp).append [st]
    · exact ⟨r, st, hk ▸ hnew, hc⟩
  · rw [hrev]
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact ⟨r, st, hnew, ha⟩
    · exact (hs.logged p hp).append [st]
  · rw [hrev]
    intro p hp
    obtain ⟨g, hg, hrep, hpl⟩ := hs.placed p hp
    exact ⟨g, hg, hrep, Group.placedB_append hpl [st]⟩

/-- **Recording a time point that places its class, keeps the order and keeps the classes the
leaf separates apart keeps the invariant.** -/
theorem Built.Sound.withPoint {gs : List (Group Sig)} {s : Built Sig} (hs : s.Sound registry D gs)
    {g : Group Sig} (hg : g ∈ gs) {k : Nat} (hp : g.placedB registry s.steps.reverse k = true)
    (ho : orderedB gs s.points g.rep k = true) (ha : apartB gs s.points g.rep k = true)
    (hj : adjacentB gs s.points g.rep k = true) :
    { s with points := (g.rep, k) :: s.points }.Sound registry D gs := by
  unfold orderedB at ho
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', decide_eq_true_eq] at ho
  obtain ⟨hbefore, hafter⟩ := ho
  unfold apartB at ha
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at ha
  obtain ⟨hsep, hsep'⟩ := ha
  unfold adjacentB at hj
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at hj
  obtain ⟨hadjB, hadjA⟩ := hj
  have hnot : ∀ {a : Nat} {l : List Nat}, l.contains a = false → a ∉ l := fun h hm => by
    rw [List.contains_iff_mem.mpr hm] at h
    cases h
  refine ⟨hs.known, hs.stepLocal, hs.betweenSteps, hs.replays, hs.generated, hs.freshUnique,
    hs.rules, hs.concluded, hs.logged, fun p hq => ?_, fun p hp' q hq g' hg' hrep hmem => ?_,
    fun p hp' q hq g' hg' hrep hmem => ?_, fun p hp' q hq g' hg' hrep hmem hne => ?_,
    fun q hq g' hg' hrep a ha hne => ?_⟩
  · rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨g, hg, rfl, hp⟩
    · exact hs.placed p hq
  · have hnot : ∀ {a : Nat} {l : List Nat}, l.contains a = false → a ∉ l := fun h hm => by
      rw [List.contains_iff_mem.mpr hm] at h
      cases h
    simp only at hp' hq
    rcases List.mem_cons.mp hp' with hpe | hp' <;> rcases List.mem_cons.mp hq with hqe | hq
    · subst hpe hqe
      rcases hbefore g' hg' with h | ⟨h, -⟩
      · exact absurd hrep h
      · exact absurd hmem (hnot h)
    · subst hpe
      rcases hafter q hq g' hg' with (h | h) | h
      · exact absurd hrep h
      · exact absurd hmem (hnot h)
      · exact h
    · subst hqe
      rcases hbefore g' hg' with h | ⟨-, h⟩
      · exact absurd hrep h
      · rcases h p.1 hmem p hp' with h | h
        · exact absurd rfl h
        · exact h
    · exact hs.ordered p hp' q hq g' hg' hrep hmem
  · simp only at hp' hq
    rcases List.mem_cons.mp hp' with hpe | hp' <;> rcases List.mem_cons.mp hq with hqe | hq
    · subst hpe hqe
      rcases hsep g' hg' with h | ⟨h, -⟩
      · exact absurd hrep h
      · exact absurd hmem (hnot h)
    · subst hpe
      rcases hsep' q hq g' hg' with (h | h) | h
      · exact absurd hrep h
      · exact absurd hmem (hnot h)
      · exact fun he => h he.symm
    · subst hqe
      rcases hsep g' hg' with h | ⟨-, h⟩
      · exact absurd hrep h
      · rcases h p.1 hmem p hp' with h | h
        · exact absurd rfl h
        · exact h
    · exact hs.apart p hp' q hq g' hg' hrep hmem
  · simp only at hp' hq
    rcases List.mem_cons.mp hp' with hpe | hp' <;> rcases List.mem_cons.mp hq with hqe | hq
    · subst hpe hqe
      exact absurd rfl hne
    · subst hpe
      rcases hadjA q hq g' hg' with ((h | h) | h) | h
      · exact absurd hrep h
      · exact absurd h hne.symm
      · exact absurd hmem (by simpa using h)
      · exact h
    · subst hqe
      rcases hadjB g' hg' with h | h
      · exact absurd hrep h
      · rcases h p.1 hmem with h | ⟨-, h⟩
        · exact absurd h hne
        · rcases h p hp' with h | h
          · exact absurd rfl h
          · exact h
    · exact hs.adjacent p hp' q hq g' hg' hrep hmem hne
  · simp only at hq ⊢
    rcases List.mem_cons.mp hq with hqe | hq
    · subst hqe
      rcases hadjB g' hg' with h | h
      · exact absurd hrep h
      · rcases h a ha with h | ⟨⟨p, hp, hpa⟩, -⟩
        · exact absurd h hne
        · exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩
    · obtain ⟨p, hp, hpa⟩ := hs.adjacentPlaced q hq g' hg' hrep a ha hne
      exact ⟨p, List.mem_cons_of_mem _ hp, hpa⟩

end Invariant

/-- **The assembly's monad**: the trace under construction, with the proof that it keeps the
invariant (`Built.Sound`, for the classes of `env`), or the first constraint it cannot meet. -/
abbrev BuildM (env : Env Sig) :=
  StateT {s : Built Sig // s.Sound env.registry env.D env.groups} (Except String)

/-- **Add a step the criteria keep**: if it fires in the state built so far, generates no fresh
name the trace has generated (`regeneratesB`; the callers test that first), and the criteria keep
it after the trace so far (`admitsB`); else the construction fails, saying why.  `at_` says what
the step is for.  Its position is returned. -/
def emitKept (env : Env Sig) (at_ : String) (st : StepD Sig) :
    BuildM env (Option Nat) := do
  let ⟨s, hs⟩ ← get
  match hr : env.registry.rules[st.rule]? with
  | none => throw s!"{at_}: the registry has no rule {st.rule}"
  | some r =>
      let T := env.registry.theory
      match hf : fireD T s.state r st.valuation with
      | none => throw s!"{at_}: {r.name} cannot fire: {whyNot T s.state r st.valuation}"
      | some state =>
          if hg : regeneratesB s.generated (stepView T r st) then
            throw s!"{at_}: {r.name} generates a fresh name the trace has generated"
          else if h : admitsB env.D s.known (stepView T r st) then
            set (⟨s.push T st r state, hs.push hr hf h (Bool.eq_false_iff.mpr hg)⟩ :
              {s : Built Sig // s.Sound env.registry env.D env.groups})
            return some s.steps.length
          else
            throw s!"{at_}: the criteria keep no trace with {r.name} here: \
              {unadmitted env.D s.known (stepView T r st)}"

/-- **Add a step**, if it fires in the state built so far, as the criteria have it
(`admission`): the step itself, or, where the criteria do not keep it after the trace so far, the
step that concluded the fact it derives, a `coerce` in place of a construction, or nothing.
`at_` says what the step is for.  The position of the step that stands for it is returned (none
for a step left out). -/
def emit (env : Env Sig) (at_ : String) (st : StepD Sig) :
    BuildM env (Option Nat) := do
  let s := (← get).1
  match env.registry.rules[st.rule]? with
  | none => throw s!"{at_}: the registry has no rule {st.rule}"
  | some r =>
      let T := env.registry.theory
      match fireD T s.state r st.valuation with
      | none => throw s!"{at_}: {r.name} cannot fire: {whyNot T s.state r st.valuation}"
      | some _ =>
          match admission env.D s.known (stepView T r st) with
          | .keep => emitKept env at_ st
          | .reuse f => return s.concludedAt f
          | .drop => return none
          | .coerce t =>
              match coerceD? env.registry t with
              | some c => emitKept env at_ c
              | none => throw s!"{at_}: the registry lacks `coerce` for KU({t})"

/-- Add the step of the attacker's rule `r` with the parameter values `vals`. -/
def emitRule (env : Env Sig) (at_ : String) (r : GLawfulProtocolRule Sig)
    (vals : List Sig.GTerm) : BuildM env Unit :=
  match env.registry.rules.findIdx? (decide <| · = r) with
  | some i => discard (emit env at_ ⟨i, vals⟩)
  | none => throw s!"{at_}: the registry has no rule {r.name}"

/-- Add the steps of a piece of a derivation. -/
def emitPiece (env : Env Sig) (at_ : String) (none_ : String) :
    Option (Piece Sig) → BuildM env Unit
  | some (steps, _) => steps.forM fun st => discard (emit env at_ st)
  | none => throw s!"{at_}: {none_}"

/-- **Derive a fact the attacker or the network supplies**, unless the trace has it, with at
most `fuel` nested derivations.

* `KU t`: nothing if it is known; from public names if `t` has no fresh name;
  the lift if `KD t` is known; else by its explanation, its ingredients first; else the generic
  step: `fr` and `gen_fresh` for a fresh name no step of the leaf takes, the construction rule
  for an application, its arguments first.
* `KD t`: nothing if it is known, or if `t` has no fresh name and the criteria forbid its `KD`;
  else by its explanation.
* `In t`: `KU t`, then `isend`.  `Fr t`: `fr`, once.
* Any other fact is a step's to conclude: the layout waits for it. -/
def ensure (env : Env Sig) : Nat → String → GFact Sig → BuildM env Unit
  | 0, at_, f => throw s!"{at_}: the derivation of {f} is nested too deep"
  | fuel + 1, at_, .KU t => do
      let s := (← get).1
      if s.known.ku.contains t then return
      if t.freshFree then
        emitPiece env at_ s!"the registry lacks `pub` or a construction rule for {t}"
          (publicKU env.registry t s.known)
      else if s.known.kd.contains t then
        emitPiece env at_ s!"the registry lacks a rule to lift KD({t})"
          (liftKU env.registry env.D.transparent t s.known)
      else
        match env.explained.find? (·.fact == .KU t) with
        | some e =>
            match e.shape with
            | none => throw s!"{at_}: unverifiable: KU({t}) at #{e.slot} was solved by the \
                source case \"{e.source}\", which records no derivation"
            | some shape =>
                e.ingredients.forM (ensure env fuel at_)
                emitPiece env at_ s!"the source case \"{e.source}\" gives no derivation of \
                  KU({t}) at this instance"
                  (shape.run env.registry env.D (← get).1.known (.KU t) e.ingredients)
        | none =>
            match t with
            | .func f args =>
                args.forM fun a => ensure env fuel at_ (.KU a)
                let K := (← get).1.known
                emitPiece env at_ s!"KU({t}) is not explained, and the registry has no \
                  construction rule for it"
                  ((kuD? env.registry f args).map fun st => ([st], K))
            | _ =>
                if env.taken.contains t || s.generated.contains t then
                  throw s!"{at_}: KU({t}) is not explained: no source case of the leaf derives it"
                else
                  emitRule env at_ (AttackerRules.fr Sig) [t]
                  emitRule env at_ (AttackerRules.genFresh Sig) [t]
  | fuel + 1, at_, .KD t => do
      let s := (← get).1
      if s.known.kd.contains t then return
      if env.D.freshNames && t.freshFree then return
      match env.explained.find? (·.fact == .KD t) with
      | some e =>
          match e.shape with
          | none => throw s!"{at_}: unverifiable: KD({t}) at #{e.slot} was solved by the source \
              case \"{e.source}\", which records no derivation"
          | some shape =>
              e.ingredients.forM (ensure env fuel at_)
              emitPiece env at_ s!"the source case \"{e.source}\" gives no derivation of \
                KD({t}) at this instance"
                (shape.run env.registry env.D (← get).1.known (.KD t) e.ingredients)
      | none => throw s!"{at_}: KD({t}) is not explained: no source case of the leaf derives it"
  | fuel + 1, at_, .In t => do
      unless (← get).1.holds (.In t) do
        ensure env fuel at_ (.KU t)
        emitRule env at_ (AttackerRules.isend Sig) [t]
  | _ + 1, at_, .Fr t => do
      let s := (← get).1
      unless s.holds (.Fr t) do
        if s.generated.contains t then
          throw s!"{at_}: the fresh name {t} is consumed a second time: two steps of the leaf \
            take Fr({t}), and the leaf does not identify them (a pending collision of fresh \
            values)"
        emitRule env at_ (AttackerRules.fr Sig) [t]
  | _ + 1, _, _ => pure ()

/-- The nesting bound of the derivations: no leaf of the corpus comes near it. -/
def ensureFuel : Nat := 64

/-- The fact is one a step of the leaf must conclude: neither the attacker's knowledge nor an
`In` or `Fr`, which `ensure` supplies. -/
def supplied : GFact Sig → Bool
  | .In _ | .Fr _ | .KU _ | .KD _ => false
  | _ => true

/-- **What the derivation of a fact still waits for**: the first fact a step of the leaf must
conclude, and the state does not hold, among what `ensure` will need for `f`: `f` itself if a
step must conclude it, and what the ingredients of the fact's explanation, or the arguments of
an application it builds, wait for.  An output is waited for until the state holds it or its `KD`
is known: an output the attacker has received was in the state, and a derivation that starts
from it resumes from what is known.  `seen` lists the facts on the path from the first: a fact
met again on its own path waits for nothing more than at its first visit, which goes on with
its other ingredients, so the walk does not go round a cycle of explanations until the fuel
runs out. -/
def needs (env : Env Sig) (s : Built Sig) : Nat → List (GFact Sig) → GFact Sig → Option (GFact Sig)
  | 0, _, _ => none
  | fuel + 1, seen, f =>
      if seen.contains f then none else
      let seen := f :: seen
      let ingredients := fun (e : Explained Sig) => e.ingredients.findSome? (needs env s fuel seen)
      match f with
      | .KU t =>
          if s.known.ku.contains t || t.freshFree || s.known.kd.contains t then none
          else
            match env.explained.find? (·.fact == .KU t), t with
            | some e, _ => ingredients e
            | none, .func _ args => args.findSome? fun a => needs env s fuel seen (.KU a)
            | none, _ => none
      | .KD t =>
          if s.known.kd.contains t then none
          else (env.explained.find? (·.fact == .KD t)).bind ingredients
      | .In t => if s.holds (.In t) then none else needs env s fuel seen (.KU t)
      | .Fr _ => none
      | .Out o => if s.holds (.Out o) || s.known.kd.contains o then none else some (.Out o)
      | f => if s.holds f then none else some f

/-- **The first fact the class `g` waits for**: a premise of its step, or a fact the context
places in the state there, that a step must conclude and the state does not hold; or what the
derivation of one of its attacker facts waits for (`needs`). -/
def waitsFor (env : Env Sig) (s : Built Sig) (g : Group Sig) : Option (Nat × GFact Sig) :=
  let T := env.registry.theory
  match g.nodes with
  | [] =>
      (g.facts.findSome? fun (slot, f) => (needs env s ensureFuel [] f).map (slot, ·)).orElse fun _ =>
      (g.concluded.findSome? fun (slot, f) => (needs env s ensureFuel [] f).map (slot, ·)).orElse
        fun _ => g.actions.findSome? fun (slot, a) => match a with
          | .KU t | .K t => (needs env s ensureFuel [] (.KU t)).map (slot, ·)
          | _ => none
  | nodes => nodes.findSome? fun (slot, r, st) =>
      let prems := premisesOf T r st.valuation
      let needed := prems.filter supplied
      ((needed.find? fun f =>
        if f.isPersistent then !s.state.persistent.contains f
        else s.state.linear.count f < needed.count f).orElse fun _ =>
          prems.findSome? fun f => if supplied f then none else needs env s ensureFuel [] f).map
        (slot, ·)

/-- **Record the time point `point` of the class `g`**, if it has one, it places the class
(`Group.placedB`), it keeps the context's orderings with the time points recorded so far
(`orderedB`), and it is none of a class the context separates from `g` by a negated time equality
(`apartB`); else the class gets none, and the realization has no time point for its slots.  The
class is looked up among the leaf's (`Env.groups`) by its least slot. -/
def setPoint (env : Env Sig) (g : Group Sig) (point : Option Nat) : BuildM env Unit :=
  match point with
  | some k => modify fun ⟨s, hs⟩ =>
      match hf : env.groups.find? (·.rep == g.rep) with
      | some g' =>
          if hp : g'.placedB env.registry s.steps.reverse k then
            if ho : orderedB env.groups s.points g'.rep k then
              if ha : apartB env.groups s.points g'.rep k then
                if hj : adjacentB env.groups s.points g'.rep k then
                  ⟨{ s with points := (g'.rep, k) :: s.points },
                    hs.withPoint (List.mem_of_find?_eq_some hf) hp ho ha hj⟩
                else ⟨s, hs⟩
              else ⟨s, hs⟩
            else ⟨s, hs⟩
          else ⟨s, hs⟩
      | none => ⟨s, hs⟩
  | none => pure ()

/-- **The cut of a class without a step and without an action**, a class that places facts in a
state or that only orderings and negated time equalities mention: the earliest cut after every
class the context orders before it (`edges`) at which the trace has concluded each of its facts:
the least position that is after the time point of each of those classes and after the first
step that concluded each of the facts; `0` when there is neither.  The classes ordered before it
have their time points: the layout places them first. -/
def Built.cut (s : Built Sig) (edges : List (Nat × Nat)) (g : Group Sig) : Nat :=
  let after := edges.filterMap fun (a, b) =>
    if b == g.rep && a != b then (s.points.find? (·.1 == a)).map (·.2 + 1) else none
  let since := g.facts.filterMap fun (_, f) => (s.concludedAt f).map (· + 1)
  (after ++ since).foldl max 0

/-- **The steps of the class `g`**, whose facts the state holds.  A class with a step: its
attacker premises, then the step, unless it is an attacker step whose knowledge the trace has
(each message is derived once) or an `fr` of a name generated already.  A class without one: its
attacker facts, the conclusions it records, and the step each observed action stands for
(`KU t`: its derivation; `K t`: `isend`; the built-in `Fresh t`: `fr`).

**The time point of the class** is recorded with them (`Built.points`):

* a class with a step: the position of the step; where the step is not added, the position of
  the step the trace has in its place: the first that concluded its first conclusion, the one
  that generated its name, or the `coerce` the criteria put there (`emit`); none where they
  leave it out;
* a class without a step that observes an action: the position of the latest step that logs its
  first action (the `isend` just added, for `K t`; the one step that derives `KU t` or generates
  `t`, for the other two);
* a class without a step that records a conclusion, a step of a source case's derivation: the
  position of the step that concluded its first;
* a class with none of these, whose slots stand for a state: its cut (`Built.cut`).

Each only where it places the class (`setPoint`, `Group.placedB`). -/
def assemble (env : Env Sig) (edges : List (Nat × Nat)) (g : Group Sig) :
    BuildM env Unit := do
  let T := env.registry.theory
  match g.nodes with
  | [] =>
      g.facts.forM fun (slot, f) =>
        unless supplied f do ensure env ensureFuel s!"{f} in the state at #{slot}" f
      g.concluded.forM fun (slot, f) =>
        unless supplied f do ensure env ensureFuel s!"{f} concluded at #{slot}" f
      g.actions.forM fun (slot, a) =>
        let at_ := s!"{a} at #{slot}"
        match a with
        | .KU t => ensure env ensureFuel at_ (.KU t)
        | .K t => do
            ensure env ensureFuel at_ (.KU t)
            emitRule env at_ (AttackerRules.isend Sig) [t]
        | .Fresh t => do
            unless (← get).1.generated.contains t do emitRule env at_ (AttackerRules.fr Sig) [t]
        | _ => throw s!"{at_}: the action has no step (its origin is not solved)"
      let s := (← get).1
      setPoint env g <| match g.actions, g.concluded with
        | (_, a) :: _, _ => s.loggedAt a
        | [], (_, f) :: _ => s.concludedAt f
        | [], [] => some (s.cut edges g)
  | [(slot, r, st)] =>
      let at_ := s!"the step at #{slot} ({r.name})"
      (premisesOf T r st.valuation).forM fun f =>
        unless supplied f do ensure env ensureFuel at_ f
      let s := (← get).1
      let concl := conclusionsOf T r st.valuation
      let label := r.rule.actions.map (·.evalT T st.valuation)
      let known := !concl.isEmpty && concl.all fun f => match f with
        | .KU t => s.known.ku.contains t
        | .KD t => s.known.kd.contains t
        | _ => false
      let regenerates := label.any fun a => match a with
        | .Fresh t => s.generated.contains t
        | _ => false
      if known then setPoint env g (concl.head?.bind s.concludedAt)
      else if regenerates then
        setPoint env g <| label.findSome? fun a => match a with
          | .Fresh _ => s.loggedAt a
          | _ => none
      else setPoint env g (← emit env at_ st)
  | (s₁, r₁, _) :: (s₂, r₂, _) :: _ =>
      throw s!"the leaf identifies the steps at #{s₁} ({r₁.name}) and #{s₂} ({r₂.name}), and \
        gives them two instances"

/-- **The classes of `left` that no class of `left` comes before**, by the orderings `edges`, in
the order of `left`. -/
def freeClasses (edges : List (Nat × Nat)) (left : List (Group Sig)) : List (Group Sig) :=
  left.filter fun g => edges.all fun (a, b) => b != g.rep || a == b || !left.any (·.rep == a)

/-- **The layout and the assembly, in the order of preference**: of the classes left, in the
layout's order of preference, the first that nothing left comes before and that waits for no
fact; its steps; and on.  When every class left has one of them before it, the orderings have a
cycle.  A leaf of the search has none, since the checker's closer closes such a branch
(`cyclicOrder`, on the same orderings between the same classes); a context built by hand can.
This is the first order the construction tries (`scheduleBack`), and the one it keeps when no
order places every class. -/
def schedule (env : Env Sig) (edges : List (Nat × Nat)) :
    Nat → List (Group Sig) → BuildM env Unit
  | _, [] => pure ()
  | 0, _ :: _ => throw "the layout did not end"
  | fuel + 1, left => do
      let s := (← get).1
      let free := freeClasses edges left
      match free with
      | [] =>
          throw s!"the leaf's orderings have a cycle through \
            {String.intercalate ", " (left.map fun g => s!"#{g.rep}")}"
      | first :: _ =>
          match free.find? fun g => (waitsFor env s g).isNone with
          | none =>
              match waitsFor env s first with
              | some (slot, f) => throw s!"{f}, needed at #{slot}, is not in the state: no step \
                  of the leaf supplies it"
              | none => throw "the layout did not end"
          | some g =>
              assemble env edges g
              schedule env edges fuel (left.filter (·.rep != g.rep))

/-! ## The layout with backtracking

The order of preference is a guess: a class assembled early can take a position that a class the
context orders after it needs, and then that class gets no time point (`setPoint`).  So the
layout tries the other orders too.  At each point it tries the classes it may assemble next
(`nextClasses`), in the order of preference; when the rest of the run fails, it goes back to the
state before the choice, which is a value with its proof, and tries the next class
(`scheduleBack`).  A run fails where the assembly of a class throws, and where a class that the
construction must place (`requiredReps`) has no time point once it is assembled: a class gets
its time point when it is assembled, or never.  The first run that succeeds is kept, so where
the order of preference places every class, the result is the one of `schedule`.  If some order
of choices places every class (`scheduleAlong`), the search finds one
(`scheduleBack_of_scheduleAlong`). -/

/-- The state of the assembly: the trace under construction, with the proof that it keeps the
invariant (`BuildM`). -/
abbrev BuildState (env : Env Sig) :=
  {s : Built Sig // s.Sound env.registry env.D env.groups}

/-- **The classes the layout may assemble next**, in the order of `left`: those that no class of
`left` comes before (`freeClasses`) and that wait for no fact in the state of `s` (`waitsFor`).
`schedule` takes the first. -/
def nextClasses (env : Env Sig) (edges : List (Nat × Nat)) (s : Built Sig)
    (left : List (Group Sig)) : List (Group Sig) :=
  (freeClasses edges left).filter fun g => (waitsFor env s g).isNone

/-- **The class `g` has a time point, if `required` asks for one**: `required` lists the classes
(each by its least slot) that the construction must place. -/
def Built.keeps (s : Built Sig) (required : List Nat) (g : Group Sig) : Bool :=
  !required.contains g.rep || s.points.any (·.1 == g.rep)

/-- **Every class that `required` lists has a time point.** -/
def Built.placesAll (s : Built Sig) (required : List Nat) : Bool :=
  required.all fun r => s.points.any (·.1 == r)

/-- **The layout with backtracking**: with the classes `left` to assemble from the state `st`,
the first run in the order of preference that assembles every class, gives each class that
`required` lists a time point when it is assembled (`Built.keeps`), and ends with a time point
for every class `required` lists (`Built.placesAll`); `none` if no run does.  At each point, it
tries the classes it may assemble next (`nextClasses`) in the order of `left`, and goes back to
`st` when the run through a class fails.  `fuel` bounds the number of classes assembled. -/
def scheduleBack (env : Env Sig) (edges : List (Nat × Nat)) (required : List Nat) :
    Nat → List (Group Sig) → BuildState env → Option (BuildState env)
  | _, [], st => if st.1.placesAll required then some st else none
  | 0, _ :: _, _ => none
  | fuel + 1, left, st =>
      (nextClasses env edges st.1 left).findSome? fun g =>
        match (assemble env edges g).run st with
        | .ok ((), st') =>
            if st'.1.keeps required g then
              scheduleBack env edges required fuel (left.filter (·.rep != g.rep)) st'
            else none
        | .error _ => none

/-- **The run of the layout along the choices `choices`**, each a class by its least slot: from
the state `st` with the classes `left`, the class of each choice is one the layout may assemble
next (`nextClasses`), its assembly does not throw, and the class has a time point once it is
assembled if `required` lists it (`Built.keeps`); after the last choice no class is left, and
every class that `required` lists has a time point (`Built.placesAll`).  The state it ends with,
or `none` where the run fails. -/
def scheduleAlong (env : Env Sig) (edges : List (Nat × Nat)) (required : List Nat) :
    List (Group Sig) → List Nat → BuildState env → Option (BuildState env)
  | [], [], st => if st.1.placesAll required then some st else none
  | left, r :: rs, st =>
      match (nextClasses env edges st.1 left).find? (·.rep == r) with
      | none => none
      | some g =>
          match (assemble env edges g).run st with
          | .ok ((), st') =>
              if st'.1.keeps required g then
                scheduleAlong env edges required (left.filter (·.rep != g.rep)) rs st'
              else none
          | .error _ => none
  | _ :: _, [], _ => none

/-- **The layout with backtracking, where it can succeed**: `scheduleBack` from `st`, with fuel for
every class of `left`, if `backtrack` and every class that `required` lists is one of the leaf's
(`Env.groups`); `none` otherwise.  A class that is none of the leaf's gets no time point in any
order: a time point is recorded for a class of the leaf (`Built.Sound.placed`). -/
def layoutSearch (env : Env Sig) (edges : List (Nat × Nat)) (required : List Nat)
    (backtrack : Bool) (left : List (Group Sig)) (st : BuildState env) :
    Option (BuildState env) :=
  if backtrack && required.all (fun r => env.groups.any (·.rep == r)) then
    scheduleBack env edges required (left.length + 1) left st
  else none

/-- **A provider assignment of a witness**, as data (`Realization.providers`): for each step `j`
and premise position `l` of it, a conclusion `(i, k)` of an earlier step with the premise's fact.
Where `fixed` names one for `(j, l)`, that one (the leaf's edges); otherwise, for a linear
premise, the first conclusion with the fact that no premise has taken yet and that `fixed` does
not name, and for a persistent premise the first conclusion with the fact.  Untrusted: the
kernel decides whether it is a provider assignment of the witness's trace (`providersB`). -/
def providersD (registry : GRuleRegistry Sig) (w : List (StepD Sig))
    (fixed : List ((Nat × Nat) × (Nat × Nat))) : List ((Nat × Nat) × (Nat × Nat)) :=
  let T := registry.theory
  let steps := (instances registry w).zipIdx
  let concs : List ((Nat × Nat) × GFact Sig) := steps.flatMap fun ((r, ρ), i) =>
    (conclusionsOf T r ρ).zipIdx.map fun (f, k) => ((i, k), f)
  let reserved := fixed.map (·.2)
  (steps.foldl (fun (taken, out) ((r, ρ), j) =>
      (premisesOf T r ρ).zipIdx.foldl (fun (taken, out) (f, l) =>
        match fixed.find? (·.1 == (j, l)) with
        | some e => (e.2 :: taken, e :: out)
        | none =>
            match concs.find? fun ((i, k), g) => i < j && g == f &&
                (f.isPersistent || (!taken.contains (i, k) && !reserved.contains (i, k))) with
            | some (p, _) => (if f.isPersistent then taken else p :: taken, ((j, l), p) :: out)
            | none => (taken, out)) (taken, out))
    (([] : List (Nat × Nat)), ([] : List ((Nat × Nat) × (Nat × Nat))))).2

/-- **How the trace under construction realizes the context**, as data: the value the
construction gave each metavariable of the context (`tv`), the time point of each of its slots:
that of its class (`Built.points`), and the providers of the witness's premises
(`providersD`), each edge of the context the provider of its premise.  A slot at which the
context places nothing has no class, and is listed with no time point. -/
def Built.realization (registry : GRuleRegistry Sig) (s : Built Sig) (ctx : Ctx Sig)
    (tv : Sig.TermValuation) : Realization Sig :=
  let cls := slotClasses ctx
  let times := (ctx.flatMap Constraint.timeMetas).eraseDups.filterMap fun t =>
    (s.points.find? (·.1 == classRep cls t.val)).map fun p => (t, p.2)
  let at_ := fun (t : TimeMetaId) => (times.find? (·.1 == t)).map (·.2)
  let fixed := ctx.filterMap fun c => match c with
    | .edge src k tgt l =>
        match at_ src, at_ tgt with
        | some i, some j => some ((j, l), (i, k))
        | _, _ => none
    | _ => none
  { terms := (ctx.flatMap Constraint.termMetas).eraseDups.map fun m => (m, tv m)
    times
    providers := providersD registry s.steps.reverse fixed }

/-- **The state keeps the invariant for the classes of a context**: the classes `groups` gives
the context `read` as the construction reads it, with the equations between the instances of one
step (`instanceEquations`) and its valuation (`valuation`). -/
def Built.SoundFor (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (read : Ctx Sig)
    (cert : Certificate Sig) (s : Built Sig) : Prop :=
  ∃ gs, groups registry (instanceEquations registry read cert ++ read) cert
      (valuation registry (instanceEquations registry read cert ++ read)) = .ok gs ∧
    s.Sound registry D gs

/-- **The constraints of a context whose slots its realization must give time points**: its
nodes, rules, premises, conclusions and facts in a state, and the actions it observes at a
slot. -/
def placesAtSlots : Constraint Sig → Bool
  | .formula (.atom true (.action _ _)) => true
  | .node .. | .ruleAt .. | .premiseAt .. | .frPremise .. | .conclusionAt .. | .factInState .. =>
      true
  | _ => false

/-- **The constraints of a context whose slots the realization must give time points**: those that
place something at a slot (`placesAtSlots`), and those whose truth reads the time points of
their slots, the orderings, the negated time equalities, the edges and the chains.  A slot of
the context's other atoms needs none: those of a time equality are one class, and the negated
orderings hold where the context's orderings do (`not_lt_of_notBefore`). -/
def needsTimePoint (c : Constraint Sig) : Bool :=
  placesAtSlots c || match c with
    | .formula (.atom true (.tLt _ _)) | .formula (.atom false (.tEq _ _)) | .edge .. | .chain .. =>
        true
    | _ => false

/-- **The first slot of the context `ctx` whose class the trace under construction places
nowhere**, among the slots of its constraints that need a time point (`needsTimePoint`): its
class has no time point (`Built.points`). -/
def Built.unplaced (s : Built Sig) (ctx : Ctx Sig) : Option TimeMetaId :=
  let cls := slotClasses ctx
  (ctx.flatMap fun c => if needsTimePoint c then c.timeMetas else []).find? fun t =>
    !s.points.any (·.1 == classRep cls t.val)

/-- **The classes the construction must place**, each by its least slot: the class of every slot
of a constraint of the context `ctx` that needs a time point (`needsTimePoint`), as
`Built.unplaced` reads them. -/
def requiredReps (ctx : Ctx Sig) : List Nat :=
  (ctx.flatMap fun c => if needsTimePoint c then c.timeMetas else []).map fun t =>
    classRep (slotClasses ctx) t.val

/-- **What the assembly reads of a context** `ctx` with the certificate `cert`, the valuation `tv`
and the classes `gs` (`groups`): the explanations at the leaf's instance, each recorded
conclusion of a case by the part of its derivation that makes it, and the fresh names the
leaf's steps take. -/
def Env.of (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (cert : Certificate Sig)
    (tv : Sig.TermValuation) (gs : List (Group Sig)) : Env Sig :=
  let T := registry.theory
  { registry, D
    explained := cert.explanations.map (fun e =>
        { fact := e.fact.evalT T tv, slot := e.slot.val, source := e.case.description
          shape := e.case.derivation
          ingredients := e.case.ingredientFacts.map (·.evalT T tv) })
      -- the recorded conclusions of a case, each by the part of its derivation that makes it
      ++ cert.explanations.flatMap fun e => e.steps.map fun (G, shape, slot) =>
        { fact := G.evalT T tv, slot := slot.val
          source := e.case.description, shape := some shape
          ingredients := e.case.ingredientFacts.map (·.evalT T tv) }
    taken := gs.flatMap fun g => g.nodes.flatMap fun (_, r, st) =>
      (premisesOf T r st.valuation).filterMap fun f => match f with
        | .Fr t => some t
        | _ => none
    groups := gs }

/-- **The classes `gs` in the order of preference** given by the orderings `prefer`
(`layoutOrder`). -/
def preferred (gs : List (Group Sig)) (prefer : List (Nat × Nat)) : List (Group Sig) :=
  (layoutOrder (gs.map (·.rep)) prefer).filterMap fun r => gs.find? (·.rep == r)

/-- **The construction's order of preference** on the context `ctx` with the certificate
`cert`: the context's orderings, and those its source cases' derivations rely on
(`derivationEdges`), so that the classes of a source case's ingredients come before the classes
its derivation concludes at, and the derivation runs once its ingredients are in the state. -/
def defaultPrefer (ctx : Ctx Sig) (cert : Certificate Sig) : List (Nat × Nat) :=
  classEdges ctx ++ derivationEdges ctx cert

/-- **The construction on a context's expansion `read`**, with the certificate `cert` that has the
instances of its nodes (`constructSound`), the classes `required` it must place, and the
orderings `prefer` gives the context and the certificate as the order of preference.  With
`backtrack`, the layout tries the orders of the classes, the order of preference first, until one
places every class `required` lists (`layoutSearch`); where none does, and without `backtrack`,
it keeps the order of preference (`schedule`). -/
def constructReadWith (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (read : Ctx Sig)
    (cert : Certificate Sig) (required : List Nat)
    (prefer : Ctx Sig → Certificate Sig → List (Nat × Nat)) (backtrack : Bool) :
    Except String {s : Built Sig // s.SoundFor registry D read cert} :=
  let ctx := instanceEquations registry read cert ++ read
  let tv := valuation registry ctx
  match hgs : groups registry ctx cert tv with
  | .error e => .error e
  | .ok gs => do
  let edges := classEdges ctx
  let sorted := preferred gs (prefer ctx cert)
  let env := Env.of registry D cert tv gs
  let start : BuildState env := ⟨{}, Built.Sound.empty⟩
  match layoutSearch env edges required backtrack sorted start with
  | some st => pure ⟨st.1, gs, hgs, st.2⟩
  | none =>
      let ((), s) ← (schedule env edges (sorted.length + 1) sorted).run start
      pure ⟨s.1, gs, hgs, s.2⟩

/-- **The construction, run on a context with its certificate**: the trace under construction
when the layout ends, with the time points of the classes it assembled and the proof that it keeps
the invariant (`Built.Sound`), or the first constraint of the context it cannot meet.  The context
is read through its expansion (`readCtx`), with the instances its nodes give
(`Certificate.withNodes`), and with the equations that make the instances of one step agree
(`instanceEquations`).  The order of preference is `defaultPrefer`.  With `backtrack`, the layout
tries the orders of the classes until one places the class of every slot that needs a time point
(`requiredReps`, `needsTimePoint`). -/
def constructSound (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (backtrack : Bool := true) :
    Except String {s : Built Sig // s.SoundFor registry D (readCtx ctx) (cert.withNodes ctx)} :=
  constructReadWith registry D (readCtx ctx) (cert.withNodes ctx) (requiredReps ctx)
    defaultPrefer backtrack

/-- **The construction, run on a context with its certificate** (`constructSound`), without the
proof. -/
def constructFrom (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (backtrack : Bool := true) : Except String (Built Sig) :=
  (constructSound registry D ctx cert backtrack).map (·.1)

/-- **The trace the construction ends with keeps the invariant**, for the classes of the context
as the construction reads it. -/
theorem constructFrom_sound {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {cert : Certificate Sig} {backtrack : Bool} {s : Built Sig}
    (h : constructFrom registry D ctx cert backtrack = .ok s) :
    s.SoundFor registry D (readCtx ctx) (cert.withNodes ctx) := by
  unfold constructFrom at h
  cases hc : constructSound registry D ctx cert backtrack with
  | error e => simp [hc, Except.map] at h
  | ok x =>
      simp only [hc, Except.map, Except.ok.injEq] at h
      exact h ▸ x.2

/-- **The trace under construction, if it places the class of every slot** of the context `ctx`
that needs a time point (`Built.unplaced`); else the first such slot, in words. -/
def Built.placedOrError (s : Built Sig) (ctx : Ctx Sig) : Except String (Built Sig) :=
  match s.unplaced ctx with
  | none => .ok s
  | some t => .error s!"no step of the trace stands for the class of #{t.val}: the trace \
      had what its step concludes from another step, or the criteria put another step in \
      its place or left it out"

/-- **The construction, where it places every class** (`constructFrom`): the trace under
construction when the layout ends, if it gives a time point to the class of every slot of the
context that needs one (`Built.unplaced`, `needsTimePoint`); else the first such slot.  A time
point is recorded only where it places its class (`Group.placedB`), so a class whose step the
trace had from another step, or in whose place the criteria put another step or none, has none,
and the construction fails there, unless another order of the classes places it
(`scheduleBack`, with `backtrack`).  This is what the realization is read off
(`buildRealizedFrom`), and, with backtracking, what the solved check's last condition runs. -/
def constructPlaced (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (backtrack : Bool := true) : Except String (Built Sig) :=
  match constructFrom registry D ctx cert backtrack with
  | .error e => .error e
  | .ok s => s.placedOrError ctx

/-- **The construction where it places every class, with the order of preference `prefer` and
with or without backtracking** (`constructReadWith`); for tests.  `constructPlaced` is this
with `defaultPrefer` and backtracking. -/
def constructPlacedWith (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (prefer : Ctx Sig → Certificate Sig → List (Nat × Nat))
    (backtrack : Bool) : Except String (Built Sig) :=
  match constructReadWith registry D (readCtx ctx) (cert.withNodes ctx) (requiredReps ctx) prefer
      backtrack with
  | .error e => .error e
  | .ok s => s.1.placedOrError ctx

/-- **The trace of a context with its certificate**: the witness the construction above gives,
with or without backtracking, or the first constraint of the context it cannot meet. -/
def buildFrom (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (backtrack : Bool := true) : Except String (List (StepD Sig)) :=
  (constructFrom registry D ctx cert backtrack).map (·.steps.reverse)

/-- **The trace of a context, with how it realizes the context**: the witness of `buildFrom`,
where the construction places every class (`constructPlaced`), and the realization read off the
same run of the construction (`Built.realization`).  The
values of the metavariables are computed here, and not by `buildFrom`: each is a call of the
valuation, which only a reader of the realization pays for.  The valuation is the
construction's: that of the context's expansion with the equations between the instances of one
step.  The realization is of the context as it is: of the metavariables and the slots of its
nodes too, which `Witness.realizesB` reads. -/
def buildRealizedFrom (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (cert : Certificate Sig) (backtrack : Bool := true) :
    Except String (List (StepD Sig) × Realization Sig) :=
  let read := readCtx ctx
  let cert' := cert.withNodes ctx
  (constructPlaced registry D ctx cert backtrack).map fun s =>
    (s.steps.reverse,
      s.realization registry ctx
        (valuation registry (instanceEquations registry read cert' ++ read)))

/-! ## What every trace the construction builds meets -/

section Built

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- A trace that keeps the invariant meets the built-in criteria. -/
theorem Built.Sound.nonRedundantB {gs : List (Group Sig)} {s : Built Sig}
    (hs : s.Sound registry D gs) :
    nonRedundantB registry D s.steps.reverse = true := by
  rw [nonRedundantB_eq, hs.stepLocal, hs.betweenSteps]
  rfl

/-- **A trace of a context is the trace of a construction that keeps the invariant**
(`Built.Sound`), whatever the context. -/
theorem sound_of_buildFrom {ctx : Ctx Sig} {cert : Certificate Sig} {backtrack : Bool}
    {w : List (StepD Sig)} (h : buildFrom registry D ctx cert backtrack = .ok w) :
    ∃ (gs : List (Group Sig)) (s : Built Sig), s.Sound registry D gs ∧ w = s.steps.reverse := by
  unfold buildFrom at h
  cases hc : constructFrom registry D ctx cert backtrack with
  | error e => simp [hc, Except.map] at h
  | ok s =>
      simp only [hc, Except.map, Except.ok.injEq] at h
      obtain ⟨gs, -, hs⟩ := constructFrom_sound hc
      exact ⟨gs, s, hs, h.symm⟩

/-- **The construction where it places every class runs where the construction does**, and
places every class (`Built.unplaced`). -/
theorem constructPlaced_ok {ctx : Ctx Sig} {cert : Certificate Sig} {backtrack : Bool}
    {s : Built Sig} (h : constructPlaced registry D ctx cert backtrack = .ok s) :
    constructFrom registry D ctx cert backtrack = .ok s ∧ s.unplaced ctx = none := by
  unfold constructPlaced at h
  split at h
  · cases h
  · rename_i s' hs
    unfold Built.placedOrError at h
    split at h
    · rename_i hu
      cases h
      exact ⟨hs, hu⟩
    · cases h

/-- A trace of a context, with how it realizes the context, is the trace of a construction that
keeps the invariant. -/
theorem sound_of_buildRealizedFrom {ctx : Ctx Sig} {cert : Certificate Sig} {backtrack : Bool}
    {w : List (StepD Sig)} {rz : Realization Sig}
    (h : buildRealizedFrom registry D ctx cert backtrack = .ok (w, rz)) :
    ∃ (gs : List (Group Sig)) (s : Built Sig), s.Sound registry D gs ∧ w = s.steps.reverse := by
  unfold buildRealizedFrom at h
  cases hc : constructPlaced registry D ctx cert backtrack with
  | error e => simp [hc, Except.map] at h
  | ok s =>
      simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨gs, -, hs⟩ := constructFrom_sound (constructPlaced_ok hc).1
      exact ⟨gs, s, hs, h.1.symm⟩

end Built

end Tamalean.Core.Refutation.SolvedForm
