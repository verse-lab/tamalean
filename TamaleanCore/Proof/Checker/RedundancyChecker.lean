import TamaleanCore.Proof.Checker.RefutationChecker
import TamaleanCore.NonRedundant.Redundancy

/-!
# The plan checker over non-redundant traces

`checkPlan` refutes a context on every valid trace (`checkPlan_sound`).  On the traces a model's
redundancy criteria keep more is sound: what a criterion rules out can be used to close or split
a branch, as Tamarin's constraint solver does (eager pair splitting, the merges of repeated
knowledge, the ordering of deconstruction before construction).  `checkPlanR` is the checker
that may do so: it takes the model's criteria `R`, and its soundness (`checkPlanR_sound`) takes
the hypothesis `hn : R.NonRedundant dt`.

It mirrors `checkPlan` node for node, and differs from it only at the reductions that need
non-redundant traces (`Reduction.needsNonRedundant`) and at its leaf closer (`checkCloserR`),
which also closes a leaf whose context has one of the criteria's forbidden patterns
(`RedundancyCriteria.patterns`).  There are no such reductions yet.  So `checkPlanR` accepts every
plan `checkPlan` accepts (`checkPlanR_of_checkPlan`), and, for criteria without forbidden
patterns, exactly those on a plan that uses no such reduction (`Plan.needsNonRedundant`,
`checkPlanR_eq_checkPlan`).  `certify`, `check` and `check_open` check a plan that uses none with
`checkPlan` and prove the goal over every trace, so their proofs do not go through non-redundant
traces at all; their search looks for no forbidden pattern yet.
`refute_enter`, which has no plan, and `check_open_partial`, whose open leaves the user proves,
enter a goal that admits non-redundant traces over them, through `checkPlanLeavesR` and
`leavesClosedR_sound`.

`checkPlan` itself and its soundness theorem are unchanged.
-/

namespace TamaleanCore.Refutation

variable {Sig : GProtocolSignature}

/-- The reduction is sound only on non-redundant traces: the plain checker rejects it, and the
checker over non-redundant traces (`checkPlanR`) handles it.  None is, yet. -/
def Reduction.needsNonRedundant : Reduction Sig → Bool := fun _ => false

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

end TamaleanCore.Refutation

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## The checker -/

/-- One reduction over the traces the criteria `R` keep: every reduction by `checkReduction`.

**The hook for reductions that need non-redundant traces.**  Such a reduction gets an arm here,
before the fallback.  Its evidence comes from the criteria: a field of `RedundancyCriteria` that
proves `R.NonRedundant` implies the property the reduction exploits (for eager pair splitting,
that no pair is coerced), and the arm rejects the reduction when `R` provides none.  Its
soundness arm in `checkReductionR_sound` uses that proof with `hn`. -/
def checkReductionR (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
    (_R : RedundancyCriteria registry) (ctx : Ctx Sig) (r : Reduction Sig) :
    Option (List (Ctx Sig)) :=
  checkReduction registry refs ctx r

/-- `checkReductionR` with the branches the syntactic contra closer discharges removed, exactly
as `checkReductionPruned` removes them. -/
def checkReductionPrunedR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (ctx : Ctx Sig) (r : Reduction Sig) : Option (List (Ctx Sig)) :=
  (checkReductionR registry refs R ctx r).map
    (·.filter (fun br =>
      !checkCloserF registry.theory.freshSafe br .contra registry.theory.constructorStructural))

/-- The leaf closer over the traces the criteria `R` keep: `checkCloserT`, or one of the
criteria's forbidden patterns.

**The hook for forbidden patterns.**  A criterion that rules out a pattern of steps outright (a
deconstruction of a message without fresh names, say) contributes a decidable check of the context
(`ForbiddenPattern.check`), a disjunct next to `checkCloserT`, with its proof that no
non-redundant trace realizes a context it accepts (`ForbiddenPattern.sound`). -/
def checkCloserR (registry : GRuleRegistry Sig) (R : RedundancyCriteria registry)
    (ctx : Ctx Sig) : Bool :=
  checkCloserT registry ctx .contra || R.patterns.any fun p => p.check ctx

mutual
/-- The structural plan checker over non-redundant traces: `checkPlan`, with
`checkReductionPrunedR` and `checkCloserR`. -/
def checkPlanR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (ctx : Ctx Sig) : Plan Sig → Bool
  | .close .contra => checkCloserR registry R ctx
  | .reduce r cases =>
      match checkReductionPrunedR registry refs R ctx r with
      | none => false
      | some ctxs =>
          ctxs.length == cases.length && checkPlanListR registry refs R ctxs cases
/-- Companion of `checkPlanR`, as `checkPlanList` is of `checkPlan`. -/
def checkPlanListR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry) :
    List (Ctx Sig) → List (Plan Sig) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | ctx :: ctxs, plan :: plans =>
      checkPlanR registry refs R ctx plan && checkPlanListR registry refs R ctxs plans
end

mutual
/-- `checkPlanLeaves` over non-redundant traces: walk the plan as `checkPlanR` does,
collecting the contexts of the leaves `checkCloserR` does not discharge. -/
def checkPlanLeavesR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (ctx : Ctx Sig) : Plan Sig → Option (List (Ctx Sig))
  | .close .contra =>
      if checkCloserR registry R ctx then some [] else some [ctx]
  | .reduce r cases =>
      match checkReductionPrunedR registry refs R ctx r with
      | none => none
      | some ctxs =>
          if ctxs.length == cases.length then
            checkPlanLeavesListR registry refs R ctxs cases
          else none
/-- Companion of `checkPlanLeavesR`. -/
def checkPlanLeavesListR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry) :
    List (Ctx Sig) → List (Plan Sig) → Option (List (Ctx Sig))
  | _, [] => some []
  | [], _ :: _ => none
  | ctx :: ctxs, plan :: plans =>
      match checkPlanLeavesR registry refs R ctx plan,
            checkPlanLeavesListR registry refs R ctxs plans with
      | some l₁, some l₂ => some (l₁ ++ l₂)
      | _, _ => none
end

/-- `LeavesClosed` over non-redundant traces: the spine checks, and every open leaf's realization
on the non-redundant trace `dt` is contradictory. -/
def LeavesClosedR (registry : GRuleRegistry Sig)
    (refs : List (SourceRefinement registry)) (R : RedundancyCriteria registry)
    (dt : GDetailedTrace Sig) (ctx : Ctx Sig) (plan : Plan Sig) : Prop :=
  match checkPlanLeavesR registry refs R ctx plan with
  | none => False
  | some leaves => ∀ l ∈ leaves, CtxRealized registry dt l → False

/-! ## Without reductions that need non-redundant traces it is `checkPlan` -/

section Plain

variable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry)

theorem checkReductionR_eq {ctx : Ctx Sig} {r : Reduction Sig}
    (_h : r.needsNonRedundant = false) :
    checkReductionR registry refs R ctx r = checkReduction registry refs ctx r := rfl

theorem checkReductionPrunedR_eq {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r.needsNonRedundant = false) :
    checkReductionPrunedR registry refs R ctx r = checkReductionPruned registry refs ctx r := by
  rw [checkReductionPrunedR, checkReductionR_eq registry refs R h, checkReductionPruned]

/-- Without forbidden patterns the closer over non-redundant traces is `checkCloserT`. -/
theorem checkCloserR_eq (ctx : Ctx Sig) (hp : R.patterns = []) :
    checkCloserR registry R ctx = checkCloserT registry ctx .contra := by
  simp [checkCloserR, hp]

/-- The closer over non-redundant traces closes every leaf `checkCloserT` closes. -/
theorem checkCloserR_of_checkCloserT {ctx : Ctx Sig}
    (h : checkCloserT registry ctx .contra = true) : checkCloserR registry R ctx = true := by
  simp [checkCloserR, h]

mutual
/-- **A plan without reductions that need non-redundant traces checks over them exactly when it
checks over every trace**, for criteria without forbidden patterns. -/
theorem checkPlanR_eq_checkPlan (hp : R.patterns = []) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig), plan.needsNonRedundant = false →
      checkPlanR registry refs R ctx plan = checkPlan registry refs ctx plan
  | .close .contra, ctx, _ => by
    simp only [checkPlanR, checkPlan, checkCloserR_eq registry R ctx hp]
  | .reduce r cases, ctx, h => by
    simp only [Plan.needsNonRedundant, Bool.or_eq_false_iff] at h
    simp only [checkPlanR, checkPlan, checkReductionPrunedR_eq registry refs R h.1]
    cases checkReductionPruned registry refs ctx r with
    | none => rfl
    | some ctxs => simp only [checkPlanListR_eq_checkPlanList hp ctxs cases h.2]
/-- Companion of `checkPlanR_eq_checkPlan`. -/
theorem checkPlanListR_eq_checkPlanList (hp : R.patterns = []) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      Plan.needsNonRedundantList cases = false →
      checkPlanListR registry refs R ctxs cases = checkPlanList registry refs ctxs cases
  | _, [], _ => by simp only [checkPlanListR, checkPlanList]
  | [], _ :: _, _ => by simp only [checkPlanListR, checkPlanList]
  | ctx :: ctxs, plan :: plans, h => by
    simp only [Plan.needsNonRedundantList, Bool.or_eq_false_iff] at h
    simp only [checkPlanListR, checkPlanList, checkPlanR_eq_checkPlan hp plan ctx h.1,
      checkPlanListR_eq_checkPlanList hp ctxs plans h.2]
end

mutual
/-- **A plan without reductions that need non-redundant traces that checks over every trace checks
over them**, whatever the criteria. -/
theorem checkPlanR_of_checkPlan :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig), plan.needsNonRedundant = false →
      checkPlan registry refs ctx plan = true → checkPlanR registry refs R ctx plan = true
  | .close .contra, ctx, _, hc => by
    simp only [checkPlanR, checkPlan] at hc ⊢
    exact checkCloserR_of_checkCloserT registry R hc
  | .reduce r cases, ctx, h, hc => by
    simp only [Plan.needsNonRedundant, Bool.or_eq_false_iff] at h
    simp only [checkPlanR, checkPlan, checkReductionPrunedR_eq registry refs R h.1] at hc ⊢
    cases hred : checkReductionPruned registry refs ctx r with
    | none => rw [hred] at hc; simp at hc
    | some ctxs =>
      rw [hred] at hc
      simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, checkPlanListR_of_checkPlanList ctxs cases h.2 hc.2⟩
/-- Companion of `checkPlanR_of_checkPlan`. -/
theorem checkPlanListR_of_checkPlanList :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      Plan.needsNonRedundantList cases = false →
      checkPlanList registry refs ctxs cases = true →
        checkPlanListR registry refs R ctxs cases = true
  | _, [], _, _ => by simp only [checkPlanListR]
  | [], _ :: _, _, hc => by simp only [checkPlanList] at hc; exact hc
  | ctx :: ctxs, plan :: plans, h, hc => by
    simp only [Plan.needsNonRedundantList, Bool.or_eq_false_iff] at h
    simp only [checkPlanListR, checkPlanList, Bool.and_eq_true] at hc ⊢
    exact ⟨checkPlanR_of_checkPlan plan ctx h.1 hc.1,
      checkPlanListR_of_checkPlanList ctxs plans h.2 hc.2⟩
end

end Plain

/-! ## Soundness over non-redundant traces -/

section Sound

variable (registry : GRuleRegistry Sig) (refs : List (SourceRefinement registry))
  (R : RedundancyCriteria registry)

/-- A reduction over non-redundant traces keeps a context realized on a valid non-redundant trace
realized: some case is.  An arm for a reduction that needs non-redundant traces uses `hn` with
the criteria's evidence for it. -/
theorem checkReductionR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (_hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig)
    (ctxs : List (Ctx Sig)) (hred : checkReductionR registry refs R ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) : ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' :=
  checkReduction_sound registry refs hv.1 hv.2 ctx r ctxs hred hreal

/-- The leaf closer over non-redundant traces is sound on them: `checkCloserT` on every trace, a
forbidden pattern on the traces the criteria keep. -/
theorem checkCloserR_sound {dt : GDetailedTrace Sig} (hn : R.NonRedundant dt)
    (ctx : Ctx Sig) (hchk : checkCloserR registry R ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  simp only [checkCloserR, Bool.or_eq_true, List.any_eq_true] at hchk
  rcases hchk with h | ⟨p, _, hp⟩
  · exact checkCloserT_contra_sound registry ctx h hreal
  · exact p.sound hn ctx hp hreal

/-- Pruned-branch soundness over non-redundant traces, as `checkReductionPruned_sound`. -/
theorem checkReductionPrunedR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionPrunedR registry refs R ctx r = some ctxs)
    (hreal : CtxRealized registry dt ctx) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  rw [checkReductionPrunedR] at hred
  rcases hfull : checkReductionR registry refs R ctx r with _ | full <;> rw [hfull] at hred
  · exact Option.noConfusion rfl (heq_of_eq hred)
  simp only [Option.map_some, Option.some.injEq] at hred
  subst hred
  obtain ⟨ctx', hmem, hreal'⟩ :=
    checkReductionR_sound registry refs R hv hn ctx r full hfull hreal
  refine ⟨ctx', List.mem_filter.mpr ⟨hmem, ?_⟩, hreal'⟩
  by_contra hcl
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hcl
  exact checkCloserF_contra_sound registry ctx' hcl hreal'

/-- The branch form of `checkReductionPrunedR_sound`, for the per-step tactics on a goal entered
over non-redundant traces. -/
theorem checkReductionPrunedR_step {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (r : Reduction Sig) (ctxs : List (Ctx Sig))
    (hred : checkReductionPrunedR registry refs R ctx r = some ctxs)
    (hcases : ∀ ctx' ∈ ctxs, CtxRealized registry dt ctx' → False) :
    CtxRealized registry dt ctx → False :=
  fun hreal =>
    let ⟨ctx', hmem, hreal'⟩ :=
      checkReductionPrunedR_sound registry refs R hv hn ctx r ctxs hred hreal
    hcases ctx' hmem hreal'

mutual
/-- **The checker over non-redundant traces is sound**: if `checkPlanR` accepts a plan in a
context realized on a valid trace that the criteria keep, the context is contradictory. -/
theorem checkPlanR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig),
      checkPlanR registry refs R ctx plan = true → CtxRealized registry dt ctx → False
  | .close .contra, ctx, hchk, hreal =>
      checkCloserR_sound registry R hn ctx (by simpa [checkPlanR] using hchk) hreal
  | .reduce r cases, ctx, hchk, hreal => by
    simp only [checkPlanR] at hchk
    cases hred : checkReductionPrunedR registry refs R ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨hlen, hlist⟩ := hchk
      exact checkPlanListR_sound hv hn ctxs cases hlist hlen
        (checkReductionPrunedR_sound registry refs R hv hn ctx r ctxs hred hreal)
/-- Companion induction for `checkPlanR_sound`. -/
theorem checkPlanListR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)),
      checkPlanListR registry refs R ctxs cases = true →
      ctxs.length = cases.length →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, hchk, hlen, hex => by
    simp only [checkPlanListR, Bool.and_eq_true] at hchk
    obtain ⟨ctx', hmem, hreal'⟩ := hex
    rcases List.mem_cons.mp hmem with h | h
    · exact checkPlanR_sound hv hn plan ctx hchk.1 (h ▸ hreal')
    · exact checkPlanListR_sound hv hn rest plans hchk.2
        (by simpa using hlen) ⟨ctx', h, hreal'⟩
  | [], [], _, _, hex => by obtain ⟨_, hmem, _⟩ := hex; exact absurd hmem (by simp)
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
end

mutual
/-- **Open-leaf soundness over non-redundant traces**, as `checkPlanLeaves_sound`. -/
theorem checkPlanLeavesR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (plan : Plan Sig) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      checkPlanLeavesR registry refs R ctx plan = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .close .contra, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesR] at hchk
    by_cases hc : checkCloserR registry R ctx = true
    · exact checkCloserR_sound registry R hn ctx hc hreal
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .reduce r cases, ctx, leaves, hchk, hleaves, hreal => by
    simp only [checkPlanLeavesR] at hchk
    cases hred : checkReductionPrunedR registry refs R ctx r with
    | none => rw [hred] at hchk; simp at hchk
    | some ctxs =>
      rw [hred] at hchk
      have hchk' : (if ctxs.length == cases.length then
          checkPlanLeavesListR registry refs R ctxs cases else none) = some leaves := hchk
      by_cases hlen : (ctxs.length == cases.length) = true
      · simp only [hlen, ↓reduceIte] at hchk'
        exact checkPlanLeavesListR_sound hv hn ctxs cases leaves hchk'
          (by simpa using hlen) hleaves
          (checkReductionPrunedR_sound registry refs R hv hn ctx r ctxs hred hreal)
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hchk'
/-- Companion induction for `checkPlanLeavesR_sound`. -/
theorem checkPlanLeavesListR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) :
    ∀ (ctxs : List (Ctx Sig)) (cases : List (Plan Sig)) (leaves : List (Ctx Sig)),
      checkPlanLeavesListR registry refs R ctxs cases = some leaves →
      ctxs.length = cases.length →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ ctx' ∈ ctxs, CtxRealized registry dt ctx') → False
  | ctx :: rest, plan :: plans, leaves, hchk, hlen, hleaves, hex => by
    simp only [checkPlanLeavesListR] at hchk
    cases h₁ : checkPlanLeavesR registry refs R ctx plan with
    | none => rw [h₁] at hchk; simp at hchk
    | some l₁ =>
      cases h₂ : checkPlanLeavesListR registry refs R rest plans with
      | none => rw [h₁, h₂] at hchk; simp at hchk
      | some l₂ =>
        rw [h₁, h₂] at hchk
        simp only [Option.some.injEq] at hchk
        subst hchk
        obtain ⟨ctx', hmem, hreal'⟩ := hex
        rcases List.mem_cons.mp hmem with h | h
        · exact checkPlanLeavesR_sound hv hn plan ctx l₁ h₁
            (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
        · exact checkPlanLeavesListR_sound hv hn rest plans l₂ h₂
            (by simpa using hlen)
            (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨ctx', h, hreal'⟩
  | [], [], _, _, _, _, hex => by
    obtain ⟨_, hmem, _⟩ := hex
    exact absurd hmem (by simp)
  | [], _ :: _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by simp at hlen
end

/-- The tactic-facing entry over non-redundant traces: the spine plus per-leaf Lean proofs refute a
realized seed on a valid non-redundant trace. -/
theorem leavesClosedR_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (ctx : Ctx Sig) (plan : Plan Sig)
    (hclosed : LeavesClosedR registry refs R dt ctx plan)
    (hreal : CtxRealized registry dt ctx) : False := by
  rw [LeavesClosedR] at hclosed
  cases hchk : checkPlanLeavesR registry refs R ctx plan with
  | none => rw [hchk] at hclosed; exact hclosed
  | some leaves =>
    rw [hchk] at hclosed
    exact checkPlanLeavesR_sound registry refs R hv hn plan ctx leaves hchk hclosed hreal

end Sound

end TamaleanCore.Refutation.Checker
