import Tamalean.Engine.Proof.Checker.RefutationChecker
import Tamalean.Engine.Proof.Checker.KdChains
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
  `TransparentSplit` for each head (`ReductionEvidenceSound`, `checkKuImplicitReduction_sound`).
  The same reduction splits a logged `KU` of a union into the `KU` of its elements
  (`checkKuUnionReduction`), as `insertAction` does, for the union symbols the evidence names
  (`ReductionEvidence.unions`), sound by the certificate's `UnionSplit`
  (`checkKuUnionReduction_sound`);
* the merges of two slots that log one `KU` (`Reduction.kuUnique`) or conclude one `KD`
  (`Reduction.kdUnique`), Tamarin's constraint rules N5↑ and N5↓, when the evidence enables them
  (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`); their soundness is the
  certificate's `KUUnique` and `KDUnique` (`checkKuUniqueReduction_sound`,
  `checkKdUniqueReduction_sound`);
* the ordering of a deconstruction before a construction of one term (`Reduction.kdBeforeKu`,
  `checkKdBeforeKuReduction`), Tamarin's constraint rule N6, when the evidence enables it
  (`ReductionEvidence.kdBeforeKu`); its soundness is the certificate's `KDBeforeKU`
  (`checkKdBeforeKuReduction_sound`).

So `checkPlanR` accepts every plan `checkPlan` accepts, and more: on a reduction that needs no
non-redundant traces it is `checkReduction` (`checkReductionR_eq`), and its closer has
`checkCloserT` as a disjunct.

**Two reductions that this checker alone accepts although they are sound on every valid
trace**: where a `KD` comes from (`Reduction.kdSource`, `checkKdSourceReduction`) and one step of
a chain of deconstruction steps (`Reduction.chainStep`, `checkChainStepReduction`), both in
`KdChains.lean`: Tamarin's solving of a `KD` premise by a chain goal.  They need no criterion,
only a fact about the registry, which the evidence records (`ReductionEvidence.kdChains`) so
that the kernel decides it once per model and not at every use; that is why they are arms of this
checker.  What closes the branches of a chain is the criteria: the merges and the ordering read
the steps a chain adds.

`certify` and the tactics that take a plan or a step by hand (`check`, `check_open`,
`check_open_partial`, `refute_enter` and the step tactics) enter every goal over non-redundant
traces and check with `checkPlanR`, whatever the plan uses; the tactics that leave leaves open go
through `checkPlanLeavesR` and `leavesClosedR_sound`.  `checkPlan` is the checker of
`certify_all_traces`, which proves a lemma over every trace.

`checkPlan` itself and its soundness theorem are unchanged.

The proofs about these definitions are in `RedundancyCheckerSound.lean`.
-/

namespace Tamalean.Core.Refutation

variable {Sig : GProtocolSignature}

/-- The reduction is one the plain checker rejects and the checker over non-redundant traces
(`checkPlanR`) handles.  Eager splitting (`kuImplicit`), the merges (`kuUnique`, `kdUnique`) and
deconstruction before construction (`kdBeforeKu`) are sound only on non-redundant traces.  Where
a `KD` comes from (`kdSource`) and one step of a chain (`chainStep`) are sound on every valid
trace, and are checked there because the fact about the registry they are enabled by is carried
by the criteria's evidence. -/
def Reduction.needsNonRedundant : Reduction Sig → Bool
  | .kuImplicit _ _ | .kuUnique _ _ _ | .kdUnique _ _ _ | .kdBeforeKu _ _ _ => true
  | .kdSource _ _ | .chainStep _ _ _ _ => true
  | _ => false

end Tamalean.Core.Refutation

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core Tamalean.Core.KnowledgeInvariant

variable {Sig : GProtocolSignature}

/-! ## What the checker reads from the criteria -/

/-- **The data the checker over non-redundant traces reads from a model's criteria**: the checks of
their forbidden patterns (`ForbiddenPattern.check`), the transparent heads, with their arity,
and the union symbols that their evidence names (`ReductionEvidence.transparent`,
`ReductionEvidence.unions`), the merges and the ordering their
evidence enables (`ReductionEvidence.kuUnique`, `ReductionEvidence.kdUnique`,
`ReductionEvidence.kdBeforeKu`), whether they include the fresh-names criterion
(`ReductionEvidence.freshNames`), and whether the registry's `KD` facts come from outputs through
chains (`ReductionEvidence.kdChains`).  The checker and the search take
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
  /-- The union symbols whose logged `KU` the checker splits into the elements'. -/
  unions : List Sig.FunSym := []
  /-- In the registry only the rule that receives an output and the deconstruction rules conclude
  `KD` (`GRuleRegistry.kdFromOutputsB`), so that a `KD` is the end of a chain of deconstruction
  steps from a received output (`Constraint.kdChain`): the checker takes a `KD` back to an
  output (`Reduction.kdSource`) and unfolds the chain (`Reduction.chainStep`). -/
  kdChains : Bool := false

/-- The same data without the forbidden patterns: what the plan search checks with, which closes
its leaves by the checker's own closer and never by a pattern. -/
def CriteriaData.withoutPatterns (D : CriteriaData Sig) : CriteriaData Sig :=
  { D with patterns := [] }

/-! ## Reading a context after its definitions

The checker keeps the equations of a context and does not substitute them, so a context can
record one message under several patterns: `KU(?x)` logged at one slot and `KU(h(?y))` at
another, with `?x = h(?y)` among its equations.  Tamarin substitutes the equations it has solved
before its simplifier compares anything (`substSystem`, `Theory/Constraint/Solver/Simplify.hs`).
A reduction below therefore takes the `KU` and the `KD` it is about as the context records them
when it has them under the reduction's own pattern, and otherwise compares the patterns after
the context's definitions are substituted (`ctxDefs`, `resolveN`), which every realization of
the context satisfies (`resolveN_sound`).  The definitions are computed in the second case
only, and once. -/

/-- The context logs at `#j` the `KU` of a pattern that `res` takes to `t`. -/
def logsKUAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (j : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom true (.action (.KU a) s)) => decide (s = j) && decide (res a = t)
    | _ => false

/-- The context records at `#i` a conclusion `KD` of a pattern that `res` takes to `t`. -/
def concludesKDAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .conclusionAt (.KD a) s => decide (s = i) && decide (res a = t)
    | _ => false

/-- The context has in the state at `#i` the `KD` of a pattern that `res` takes to `t`. -/
def holdsKDAfter (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i : TimeMetaId) : Bool :=
  ctx.any fun c => match c with
    | .factInState (.KD a) s => decide (s = i) && decide (res a = t)
    | _ => false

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
`[KU aₖ @ #(c+k), #(c+k) < #j]ₖ`.  The logging is of `f(a₁, …, aₙ)` as recorded, or of a pattern
that is it after the context's definitions (`KU(?x)` with `?x = f(a₁, …, aₙ)` among the
equations).  Tamarin's `insertAction` (`requiresKU`, `Theory/Constraint/Solver/Reduction.hs`). -/
def checkKuImplicitReduction (registry : GRuleRegistry Sig)
    (transparent : List (Sig.FunSym × Nat)) (ctx : Ctx Sig) (t : Sig.GTermPattern)
    (j : TimeMetaId) : Option (List (Ctx Sig)) :=
  match t with
  | .func f as =>
      if transparent.any (fun p => p.1 == f && p.2 == as.length) && registry.theory.argwise f &&
          (ctx.contains (Constraint.observed (.KU (.func f as)) j) ||
            (let defs := ctxDefs registry.theory ctx
              let res := resolveN defs (defs.length + 1)
              logsKUAfter res ctx (res (.func f as)) j)) then
        some [kuImplicitAdded (ctxSlotCeil ctx) j 0 as ++ ctx]
      else none
  | _ => none

/-! ## Eager splitting of a union

Tamarin's `insertAction` splits the `KU` action of a union as it splits a pair's: the `KU` of
every argument of the flattened union is logged at an earlier node (`requiresKU`), and the
union's own `KU` is never solved as a goal (`openGoals`).  On the traces where the elements of a
union are known before it (`ElementsFirst`, the redundancy criterion for unions) that is sound
for every argument that is an *element*, a term that is no union itself.

A union is associative and commutative, so the elements of an instance are not the two arguments
of the pattern: they are the elements of the normal forms of the pattern's parts under nested
unions (`unionPatternParts`).  The reduction adds the `KU` of each part that denotes an element
under every valuation (`elementPattern`).  A message variable without a sort may stand for a
union, whose own `KU` need not be logged, so it is no such part.  Tamarin splits on it all the
same, and so verifies `KU(x ++ y) @ i ⇒ ∃ j. KU(x) @ j` while it falsifies the instance at
`x = 'a' ++ 'b'`, `y = 'c'` (`Tamalean/Test/Redundancy/UnionElements.lean` has both verdicts). -/

/-- `t` is an application of the union symbol `u` to two arguments. -/
def isUnion (u : Sig.FunSym) : Sig.GTerm → Bool
  | .func f [_, _] => decide (f = u)
  | _ => false

/-- **The elements of the union `t`**: its flattened arguments at `u` (`AC.bag`), when `t` is an
application of `u`; none for any other term.  For a normal form these are the elements of the
multiset, none of them a union. -/
def unionElements (u : Sig.FunSym) (t : Sig.GTerm) : List Sig.GTerm :=
  if isUnion u t then AC.bag u t else []

/-- The parts of a pattern under nested applications of the union symbol `u`, on both sides: the
elements of an instance's normal form are the elements of the normal forms of its parts. -/
def unionPatternParts (u : Sig.FunSym) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] =>
      if f = u then unionPatternParts u a ++ unionPatternParts u b else [.func f [a, b]]
  | p => [p]

/-- **The pattern denotes an element**: under every valuation that realizes the context `ctx`
its normal form is no application of `u`.  That holds of a term the context gives a sort (a
fresh name or a public name), of an application of another symbol at which the normalizer is
argument-wise, and of a closed term whose normal form is none.  A metavariable without a sort
may stand for a union. -/
def elementPattern (registry : GRuleRegistry Sig) (u : Sig.FunSym) (ctx : Ctx Sig)
    (p : Sig.GTermPattern) : Bool :=
  ctx.contains (.termCondition (.isFresh p)) || ctx.contains (.termCondition (.isConst p)) ||
    match p with
    | .func f _ => decide (f ≠ u) && registry.theory.argwise f
    | .concrete t => !isUnion u (registry.theory.normTerm t)
    | .metaVar _ => false

/-- **The `kuImplicit t j` reduction at a union**: the context's logged `KU (u(a, b))` at `#j`,
for a union symbol `u` the evidence `unions` names, had the `KU` of each of its parts that
denotes an element logged at a fresh slot before `#j`: one branch, which adds
`[KU pₖ @ #(c+k), #(c+k) < #j]ₖ`.  The logging is of `u(a, b)` as recorded, or of a pattern that
is it after the context's definitions (`KU(?x)` with `?x = u(a, b)` among the equations, or
`KU(u(?x, b))` with `?x = a`), as for a transparent application.  Tamarin's `insertAction` at a
union. -/
def checkKuUnionReduction (registry : GRuleRegistry Sig) (unions : List Sig.FunSym)
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (j : TimeMetaId) : Option (List (Ctx Sig)) :=
  match t with
  | .func u [a, b] =>
      if unions.contains u &&
          (ctx.contains (Constraint.observed (.KU (.func u [a, b])) j) ||
            (let defs := ctxDefs registry.theory ctx
              let res := resolveN defs (defs.length + 1)
              logsKUAfter res ctx (res (.func u [a, b])) j)) then
        some [kuImplicitAdded (ctxSlotCeil ctx) j 0
          ((unionPatternParts u (.func u [a, b])).filter (elementPattern registry u ctx)) ++ ctx]
      else none
  | _ => none

/-! ## The merges of repeated knowledge

Tamarin's simplifier identifies two nodes with a `KU` action of one term, and two nodes with a
`KD` conclusion of one term (`enforceNodeUniqueness`, `Theory/Constraint/Solver/Simplify.hs`, the
constraint rules N5↑ and N5↓): on the traces where the attacker derives each piece of knowledge
once, they are one step.  Here the merge adds the equality of the two slots, which the closers and
the ordering reasoning read (`before` follows it). -/

/-- **The `kuUnique t i j` reduction**, when `enabled`: the context's `KU t` logged at `#i` and at
`#j`, two distinct slots, was logged by one step: one branch, which adds `#i = #j`.  The two
loggings are of `t` as recorded, or of patterns that are `t` after the context's definitions. -/
def checkKuUniqueReduction (registry : GRuleRegistry Sig) (enabled : Bool) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if enabled && decide (i ≠ j) &&
      ((ctx.contains (Constraint.observed (.KU t) i)
          && ctx.contains (Constraint.observed (.KU t) j)) ||
        (let defs := ctxDefs registry.theory ctx
          let res := resolveN defs (defs.length + 1)
          logsKUAfter res ctx (res t) i && logsKUAfter res ctx (res t) j)) then
    some [Constraint.eqIdx i j :: ctx]
  else none

/-- **The `kdUnique t i j` reduction**, when `enabled`: the steps at `#i` and at `#j`, two distinct
slots, both conclude `KD t`, so they are one step: one branch, which adds `#i = #j`.  The two
conclusions are of `t` as recorded, or of patterns that are `t` after the context's
definitions. -/
def checkKdUniqueReduction (registry : GRuleRegistry Sig) (enabled : Bool) (ctx : Ctx Sig)
    (t : Sig.GTermPattern) (i j : TimeMetaId) : Option (List (Ctx Sig)) :=
  if enabled && decide (i ≠ j) &&
      ((ctx.contains (Constraint.conclusionAt (.KD t) i)
          && ctx.contains (Constraint.conclusionAt (.KD t) j)) ||
        (let defs := ctxDefs registry.theory ctx
          let res := resolveN defs (defs.length + 1)
          concludesKDAfter res ctx (res t) i && concludesKDAfter res ctx (res t) j)) then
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

/-- `kdBeforeKu t i j` for a logged `KU` at `#j` and a `KD` at `#i` that the context records
under patterns that are `t` after its definitions. -/
def kdBeforeKuAfter (registry : GRuleRegistry Sig) (heads : List (Sig.FunSym × Nat))
    (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) : Option (List (Ctx Sig)) :=
  let defs := ctxDefs registry.theory ctx
  let res := resolveN defs (defs.length + 1)
  if logsKUAfter res ctx (res t) j then
    if concludesKDAfter res ctx (res t) i then
      some [(Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ++ ctx]
    else if holdsKDAfter res ctx (res t) i then
      some [(Constraint.factInState (.KD t) j :: coerceAtSlot registry heads t j) ++ ctx]
    else none
  else none

/-- **The `kdBeforeKu t i j` reduction**, when `enabled`: the context's `KU t` logged at `#j`
comes after the `KD t` concluded at `#i` (`#i < #j`) or in the state at `#i` (then `KD t` is in
the state at `#j`); and the step at `#j` is a `coerce` when `t` is no transparent application.
The `KU` and the `KD` are of `t` as recorded, or of patterns that are `t` after the context's
definitions (`kdBeforeKuAfter`). -/
def checkKdBeforeKuReduction (registry : GRuleRegistry Sig) (enabled : Bool)
    (heads : List (Sig.FunSym × Nat)) (ctx : Ctx Sig) (t : Sig.GTermPattern) (i j : TimeMetaId) :
    Option (List (Ctx Sig)) :=
  if enabled then
    if ctx.contains (Constraint.observed (.KU t) j) then
      if ctx.contains (.conclusionAt (.KD t) i) then
        some [(Constraint.ltIdx i j :: coerceAtSlot registry heads t j) ++ ctx]
      else if ctx.contains (.factInState (.KD t) i) then
        some [(Constraint.factInState (.KD t) j :: coerceAtSlot registry heads t j) ++ ctx]
      else kdBeforeKuAfter registry heads ctx t i j
    else kdBeforeKuAfter registry heads ctx t i j
  else none

/-! ## The checker -/

/-- One reduction over the traces the criteria keep, with their data `D`: eager splitting for
the heads and the union symbols it names, the merges and the ordering it enables, where a `KD`
comes from and one step of a chain when the data records the registry fact for them, every other
reduction by `checkReduction`.

**The hook for reductions that need non-redundant traces.**  Such a reduction gets an arm here,
before the fallback.  Its evidence is the criteria's `ReductionEvidence`, which the data carries:
the arm accepts the reduction only for what the evidence covers, and its soundness arm in
`checkReductionR_sound` uses the evidence's proof with `hn`. -/
def checkReductionR (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ctx : Ctx Sig) :
    Reduction Sig → Option (List (Ctx Sig))
  | .kuImplicit t j =>
      (checkKuImplicitReduction registry D.transparent ctx t j).orElse fun _ =>
        checkKuUnionReduction registry D.unions ctx t j
  | .kuUnique t i j => checkKuUniqueReduction registry D.kuUnique ctx t i j
  | .kdUnique t i j => checkKdUniqueReduction registry D.kdUnique ctx t i j
  | .kdBeforeKu t i j => checkKdBeforeKuReduction registry D.kdBeforeKu D.transparent ctx t i j
  | .kdSource u s => checkKdSourceReduction D.kdChains ctx u s
  | .chainStep t c u s => checkChainStepReduction registry D.kdChains ctx t c u s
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

/-!
## Open-leaf checking (hybrid mode)

`checkPlanLeavesR` walks a plan exactly like `checkPlanR`, but instead of rejecting a leaf the
leaf closer (`checkCloserR`) cannot discharge, it *collects* that leaf's context.  The soundness
contract (`checkPlanLeavesR_sound`, via the `LeavesClosedR` wrapper) then requires a Lean-level
contradiction proof for every collected context: the reduction spine stays a decidable kernel
computation, while leaf contradictions may be discharged by ordinary tactics
(`omega`/`grind`/`simp_all`) over the realized constraints.  A plan whose leaves all close
produces no obligations, so this is a strict extension of `checkPlanR` acceptance.  Branch
pruning stays syntactic, as in `checkPlanR`, so plans keep their shape.
-/

mutual
/-- Walk the plan as `checkPlanR` does, collecting the contexts of the leaves `checkCloserR` does
not discharge.  Reduction failure is still rejection (`none`). -/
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
