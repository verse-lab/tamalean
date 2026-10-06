import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Engine.NonRedundant.GuardedInvariance
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# The plan checker over non-redundant traces

`checkPlan` refutes a context on every valid trace (`checkPlan_sound`).  On the traces a model's
redundancy criteria keep more is sound: what a criterion rules out can be used to close or split
a branch, as Tamarin's constraint solver does (eager pair splitting, the merges of repeated
knowledge, the ordering of deconstruction before construction).  `checkPlanR` is the checker
that may do so.  It takes the data it reads from the model's criteria `R`
(`CriteriaData`, read off by `RedundancyCriteria.checkerData`), which the kernel evaluates when it
checks a plan, and its soundness (`checkPlanR_sound`) takes the criteria themselves, with the
hypothesis `hn : R.NonRedundant dt`.

It mirrors `checkPlan` node for node, and differs from it only at the reductions that need
non-redundant traces (`Reduction.needsNonRedundant`) and at its leaf closer (`checkCloserR`),
which also closes a leaf whose context has one of the criteria's forbidden patterns
(`RedundancyCriteria.patterns`, whose checks the data holds).

**The reductions that need non-redundant traces** are fixed reduction kinds, each accepted only
for criteria that have the evidence its soundness needs.  The evidence is the checker's, not the
criteria's (which know no checker): `ReductionEvidence R`, a class indexed by the criteria, which
every criteria have (`ReductionEvidence.none`, enabling nothing) and a model registers for its
own (the frontend does, `Builtin.evidence`, `Builtin.mergeEvidence`).  There are four such
reductions, and the checker over every trace rejects them:

* eager splitting of a transparent constructor application (`Reduction.kuImplicit`,
  `checkKuImplicitReduction`), Tamarin's `insertAction`, for the heads the evidence names
  (`ReductionEvidence.transparent`); its soundness is the evidence's certificate,
  `TransparentSplit` for each head (`ReductionEvidenceSound`, `checkKuImplicitReduction_sound`);
* the merges of two slots that log one `KU` (`Reduction.kuUnique`) or conclude one `KD`
  (`Reduction.kdUnique`), Tamarin's constraint rules N5↑ and N5↓, when the evidence enables them
  (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`); their soundness is the
  certificate's `KUUnique` and `KDUnique` (`checkKuUniqueReduction_sound`,
  `checkKdUniqueReduction_sound`);
* the ordering of a deconstruction before a construction of one term (`Reduction.kdBeforeKu`,
  `checkKdBeforeKuReduction`), Tamarin's constraint rule N6, when the evidence enables it
  (`ReductionEvidence.kdBeforeKu`); its soundness is the certificate's `KDBeforeKU`
  (`checkKdBeforeKuReduction_sound`).

So `checkPlanR` accepts every plan `checkPlan` accepts (`checkPlanR_of_checkPlan`), and, for
criteria without forbidden patterns, exactly those on a plan that uses no reduction that needs
non-redundant traces (`Plan.needsNonRedundant`, `checkPlanR_eq_checkPlan`).  `check` and
`check_open` check a plan that uses none with `checkPlan` and prove the goal over every trace, so
their proofs do not go through non-redundant traces at all; a plan that splits eagerly is checked
with `checkPlanR`, on a goal that admits non-redundant traces.  `certify` does the same for a plan
its search found, except that the search, over non-redundant traces, also closes a leaf by a
forbidden pattern: the compiled checker decides after the search whether the plan checks over
every trace (`Search.checksOverEveryTrace`).  `refute_enter`, which has no plan, and
`check_open_partial`, whose open
leaves the user proves, enter a goal that admits non-redundant traces over them, through
`checkPlanLeavesR` and `leavesClosedR_sound`.

`checkPlan` itself and its soundness theorem are unchanged.

The proofs about these definitions are in `RedundancyCheckerSound.lean`.
-/

namespace Tamalean.Core.Refutation

variable {Sig : GProtocolSignature}

/-- The reduction is sound only on non-redundant traces: the plain checker rejects it, and the
checker over non-redundant traces (`checkPlanR`) handles it: eager splitting (`kuImplicit`), the
merges (`kuUnique`, `kdUnique`) and deconstruction before construction (`kdBeforeKu`). -/
def Reduction.needsNonRedundant : Reduction Sig → Bool
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _ => true
  | _ => false

mutual
/-- The plan applies a reduction that is sound only on non-redundant traces. -/
def Plan.needsNonRedundant : Plan Sig → Bool
  | .close _ => false
  | .reduce r cases => r.needsNonRedundant || Plan.needsNonRedundantList cases
/-- `Plan.needsNonRedundant` for some plan of the list. -/
def Plan.needsNonRedundantList : List (Plan Sig) → Bool
  | [] => false
  | plan :: plans => plan.needsNonRedundant || Plan.needsNonRedundantList plans
end

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## What the checker reads from the criteria -/

/-- **The data the checker over non-redundant traces reads from a model's criteria**: the checks of
their forbidden patterns (`ForbiddenPattern.check`), the transparent heads, with their arity,
that their evidence names (`ReductionEvidence.transparent`), the merges and the ordering their
evidence enables (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`,
`ReductionEvidence.kdBeforeKu`), and whether they include the fresh-names criterion
(`ReductionEvidence.freshNames`).  The checker and the search take
this data, not the criteria, which describe traces; `RedundancyCriteria.checkerData` reads it off
the criteria and their evidence, and the soundness of the checker takes the criteria. -/
structure CriteriaData (Sig : GProtocolSignature) where
  /-- The forbidden patterns' checks: a context one of them accepts is closed. -/
  patterns : List (Ctx Sig → Bool) := []
  /-- The heads, with their arity, whose logged `KU` the checker splits into the arguments'. -/
  transparent : List (Sig.FunSym × Nat) := []
  /-- The checker merges two slots logging one `KU`. -/
  kuUnique : Bool := false
  /-- The checker merges two slots concluding one `KD`. -/
  kdUnique : Bool := false
  /-- The checker orders a deconstruction before a construction of one term. -/
  kdBeforeKu : Bool := false
  /-- The criteria keep no step that concludes `KD` of a term without a fresh name (the fresh-names
  criterion).  No reduction reads it: what builds or checks a concrete trace does (a derivation
  run on an instance, `DerivationShape.run`). -/
  freshNames : Bool := false

/-- The same data without the forbidden patterns: what the plan search checks with, which closes
its leaves by the checker's own closer and never by a pattern. -/
def CriteriaData.withoutPatterns (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with patterns := [] }

/-! ## Eager splitting of transparent constructor applications -/

/-- The constraints eager splitting adds for the arguments `as` of a `KU` logged at `#j`, the
first of them numbered `k`: `KU aₘ` logged at the fresh slot `#(c + k + m)`, before `#j`. -/
def kuImplicitAdded (c : Nat) (j : TimeMetaId) : Nat → List Sig.GTermPattern → Ctx Sig
  | _, [] => []
  | k, a :: as => Constraint.observed (.KU a) ⟨c + k⟩ :: Constraint.ltIdx ⟨c + k⟩ j ::
      kuImplicitAdded c j (k + 1) as

/-- **The `kuImplicit t j` reduction**: the context's logged `KU (f(a₁, …, aₙ))` at `#j`, for a
head `f` of arity `n` the evidence `transparent` names and at which the registry's normalizer is
argument-wise, had each `KU aₖ` logged at a fresh slot before `#j`: one branch, which adds
`[KU aₖ @ #(c+k), #(c+k) < #j]ₖ`.  Tamarin's `insertAction` (`requiresKU`,
`Theory/Constraint/Solver/Reduction.hs`). -/
def checkKuImplicitReduction (registry : GRuleRegistry Sig)
    (transparent : List (Sig.FunSym × Nat)) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Option (List (Ctx Sig)) :=
  match t with
  | .func f as =>
      if transparent.any (fun p => p.1 == f && p.2 == as.length) && registry.theory.argwise f &&
          ctx.contains (Constraint.observed (.KU (.func f as)) j) then
        some [kuImplicitAdded (ctxSlotCeil ctx) j 0 as ++ ctx]
      else none
  | _ => none

/-! ## The merges of repeated knowledge

Tamarin's simplifier identifies two nodes with a `KU` action of one term, and two nodes with a
`KD` conclusion of one term (`enforceNodeUniqueness`, `Theory/Constraint/Solver/Simplify.hs`, the
constraint rules N5↑ and N5↓): on the traces where the attacker derives each piece of knowledge
once, they are one step.  Here the merge adds the equality of the two slots, which the closers and
the ordering reasoning read (`before` follows it). -/

/-- **The `kuUnique t i j` reduction**, when `enabled`: the context's `KU t` logged at `#i` and at
`#j`, two distinct slots, was logged by one step: one branch, which adds `#i = #j`. -/
def checkKuUniqueReduction (enabled : Bool) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (i j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if enabled && decide (i ≠ j) && ctx.contains (Constraint.observed (.KU t) i)
      && ctx.contains (Constraint.observed (.KU t) j) then
    some [Constraint.eqIdx i j :: ctx]
  else none

/-- **The `kdUnique t i j` reduction**, when `enabled`: the steps at `#i` and at `#j`, two distinct
slots, both conclude `KD t`, so they are one step: one branch, which adds `#i = #j`. -/
def checkKdUniqueReduction (enabled : Bool) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (i j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if enabled && decide (i ≠ j) && ctx.contains (Constraint.conclusionAt (.KD t) i)
      && ctx.contains (Constraint.conclusionAt (.KD t) j) then
    some [Constraint.eqIdx i j :: ctx]
  else none

/-! ## Deconstruction before construction

Tamarin's simplifier orders a node concluding `KD m` before a node with the action `KU m`
(`exploitUniqueMsgOrder`, `Theory/Constraint/Solver/Simplify.hs`, the constraint rule N6): on the
traces where the attacker deconstructs a message before he constructs it, that is the order they
come in.  The reduction adds it from a recorded conclusion `KD t` (as `#i < #j`) or from `KD t` in
the state at a slot (as `KD t` in the state at `#j`).  When `t` is an application of a symbol the
normalizer keeps argument-wise and not of a transparent head of the evidence, it adds that the
step at `#j` is a `coerce`, which solves the `KU`. -/

/-- `t` is an application whose every instance is an application of the same symbol, with the
same number of arguments, which is not one of the heads `heads`. -/
def nonTransparentHead (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat)) :
    Sig.GTermPattern → Bool
  | .func f ps => registry.theory.argwise f && !heads.contains (f, ps.length)
  | _ => false

/-- The constraint that the step at `#j` is a `coerce`, when `t` is no transparent application. -/
def coerceAtSlot (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (t : Sig.GTermPattern) (j : TimeMetaId) : Ctx Sig :=
  if nonTransparentHead registry heads t then [.ruleAt (AttackerRules.coerce Sig) j] else []

/-- **The `kdBeforeKu t i j` reduction**, when `enabled`: the context's `KU t` logged at `#j`
comes after the `KD t` concluded at `#i` (`#i < #j`) or in the state at `#i` (then `KD t` is in
the state at `#j`); and the step at `#j` is a `coerce` when `t` is no transparent application. -/
def checkKdBeforeKuReduction (registry : GRuleRegistry Sig) (enabled : Bool)
    (heads : List (Sig.FunSym × Nat)) (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) :
    Option (List (Ctx Sig)) :=
  if enabled && ctx.contains (Constraint.observed (.KU t) j) then
    if ctx.contains (.conclusionAt (.KD t) i) then
      some [(Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ++ ctx]
    else if ctx.contains (.factInState (.KD t) i) then
      some [(Constraint.factInState (.KD t) j :: coerceAtSlot registry heads t j) ++ ctx]
    else none
  else none

/-! ## The checker -/

/-- One reduction over the traces the criteria keep, with their data `D`: eager splitting for
the heads it names, the merges and the ordering it enables, every other reduction by
`checkReduction`.

**The hook for reductions that need non-redundant traces.**  Such a reduction gets an arm here,
before the fallback.  Its evidence is the criteria's `ReductionEvidence`, which the data carries:
the arm accepts the reduction only for what the evidence covers, and its soundness arm in
`checkReductionR_sound` uses the evidence's proof with `hn`. -/
def checkReductionR (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Ctx Sig))
  | .kuImplicit t j =>
      checkKuImplicitReduction registry D.transparent ctx t j
  | .kuUnique t i j => checkKuUniqueReduction D.kuUnique ctx t i j
  | .kdUnique t i j => checkKdUniqueReduction D.kdUnique ctx t i j
  | .kdBeforeKu t i j => checkKdBeforeKuReduction registry D.kdBeforeKu D.transparent ctx t i j
  | r => checkReduction registry refs ctx r

/-- `checkReductionR` with the branches the syntactic contra closer discharges removed, exactly
as `checkReductionPruned` removes them. -/
def checkReductionPrunedR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig)
    (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionR registry refs D ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br .contra registry.theory.constructorStructural))

/-- The leaf closer over the traces the criteria keep, with their data `D`: `checkCloserT`, or
one of the criteria's forbidden patterns.

**The hook for forbidden patterns.**  A criterion that rules out a pattern of steps outright (a
deconstruction of a message without fresh names, say) contributes a decidable check of the context
(`ForbiddenPattern.check`), a disjunct next to `checkCloserT`, with its proof that no
non-redundant trace realizes a context it accepts (`ForbiddenPattern.sound`). -/
def checkCloserR (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (ctx : Ctx Sig) : Bool :=
  checkCloserT registry ctx .contra || D.patterns.any fun p => p ctx

mutual
/-- The structural plan checker over non-redundant traces: `checkPlan`, with
`checkReductionPrunedR` and `checkCloserR`. -/
def checkPlanR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Plan Sig → Bool
  | .close .contra => checkCloserR registry D ctx
  | .reduce r cases =>
      match checkReductionPrunedR registry refs D ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanListR registry refs D ctxs cases
/-- Companion of `checkPlanR`, as `checkPlanList` is of `checkPlan`. -/
def checkPlanListR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    List (Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ctx :: ctxs, plan :: plans =>
      checkPlanR registry refs D ctx plan && checkPlanListR registry refs D ctxs plans
end

mutual
/-- `checkPlanLeaves` over non-redundant traces: walk the plan as `checkPlanR` does,
collecting the contexts of the leaves `checkCloserR` does not discharge. -/
def checkPlanLeavesR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Plan Sig → Option (List (Ctx Sig))
  | .close .contra =>
      if checkCloserR registry D ctx then some [] else some [ctx]
  | .reduce r cases =>
      match checkReductionPrunedR registry refs D ctx r with
      | none => none
      | some ctxs =>
          if ctxs.length == cases.length then
            checkPlanLeavesListR registry refs D ctxs cases
          else none
/-- Companion of `checkPlanLeavesR`. -/
def checkPlanLeavesListR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) :
    List (Ctx Sig) → List (Plan Sig) → Option (List (Ctx Sig))
  | _, [] => some []
  | [], _ :: _ => none
  | ctx :: ctxs, plan :: plans =>
      match checkPlanLeavesR registry refs D ctx plan,
            checkPlanLeavesListR registry refs D ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
end

end Tamalean.Core.Refutation.Checker
