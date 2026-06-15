import TamaleanCore.Bridge
import TamaleanCore.Clash
import TamaleanCore.Origination

/-!
# A decidable backward-reachability checker

A *structural* (kernel-reducible, hence `decide`-able) Boolean checker for the
property fragment

```
∀ vars #i, A(vars) @ i  ⟹  ∃ #j, C(vars) @ j
```

together with its soundness theorem.  The checker walks the **whole registry**
(not just matching rules): a rule is either *refuted* — every relevant
action/conclusion `clash`es the query — or a *source* whose match bindings are
extended toward the consequent, by **emitting** it directly or **chasing** a
premise back to its producers.  Exhaustiveness over the registry is what makes
soundness need no matcher completeness; `clash` soundness + matcher soundness +
determinacy (the `Bridge`) do the rest.

The checker is fuel-bounded and recurses structurally on the fuel, so it
reduces in the kernel (`by decide`), unlike the untrusted well-founded
`backwardSearch`.  The search's role is only to find the fuel/that a proof
exists; the kernel re-checks here.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

-- ============================================================================
-- The checker
-- ============================================================================

/-- One backward-reachability *level*, parameterised by the continuation
`chase` used to recurse into a premise's producers.  Every registry conclusion
either clashes the fact query `F`, or matches it (bindings `σ`) and closes: the
rule *emits* the consequent `C` directly (some action substitutes to `C`, its
metas covered by the matched conclusion), or *chases* a covered premise via
`chase`.  Non-recursive — the recursion lives in `checkFactQuery`, which keeps
this kernel-reducible (`decide`-able). -/
def checkLevel (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (chase : GFactPattern Sig → Bool) (F : GFactPattern Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      fp.clash F ||
      (match matchFactPat fp F [] with
       | none => false
       | some σ =>
         (lr.rule.actions.any fun ap =>
             ap.metas.all (· ∈ fp.metas) && decide (ap.subst σ.toSubst = C))
         || (lr.rule.premises.any fun fpp =>
              fpp.metas.all (· ∈ fp.metas) && chase (fpp.subst σ.toSubst)))

/-- Trace a fact query `F` to its producers, `fuel` levels deep.  **Structural**
recursion on `fuel` (so it kernel-reduces): at `0` the chase continuation is
`fun _ => false` (no further chasing), at `n+1` it is `checkFactQuery … n`. -/
def checkFactQuery (registry : GRuleRegistry Sig) (C : GActionPattern Sig) :
    Nat → GFactPattern Sig → Bool
  | 0, F => checkLevel registry C (fun _ => false) F
  | n + 1, F => checkLevel registry C (checkFactQuery registry C n) F

/-- Top-level checker for `A ⟹ ∃ C`: trace the antecedent action `Q` to its
emitters; every registry action either clashes `Q` or matches it and closes
(emit `C`, or chase a premise of the antecedent rule). -/
def checkActionQuery (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) (Q : GActionPattern Sig) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.actions.all fun ap =>
      ap.clash Q ||
      (match matchActionPat ap Q [] with
       | none => false
       | some σ =>
         (lr.rule.actions.any fun a2 =>
             a2.metas.all (· ∈ ap.metas) && decide (a2.subst σ.toSubst = C))
         || (lr.rule.premises.any fun fpp =>
              fpp.metas.all (· ∈ ap.metas) &&
                checkFactQuery registry C fuel (fpp.subst σ.toSubst)))

-- ============================================================================
-- Soundness
-- ============================================================================

/-- **Fact-query soundness**: if the checker accepts the fact query `F`, then in
any valid trace, whenever `F.eval qv` is available in the state reached by the
first `i` steps, the consequent `C.eval qv` is emitted at some step. -/
theorem checkFactQuery_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) :
    ∀ (F : GFactPattern Sig), checkFactQuery registry C fuel F = true →
    ∀ {dt : GDetailedTrace Sig} (qv : Sig.TermValuation) {i : Nat} {s₁ : GState Sig},
      GSteps registry initialState (dt.take i) s₁ → F.eval qv ∈ s₁ →
      ∃ k, dt.actionAtIdx (C.eval qv) k := by
  induction fuel with
  | zero =>
    intro F hchk dt qv i s₁ hpre hf
    obtain ⟨j, hjlen, hji, hc, hrule, -⟩ := fact_origin hpre hf
    rw [GStep.mem_conclusion] at hc
    obtain ⟨fp', hfp', hcev⟩ := hc
    simp only [checkFactQuery, checkLevel] at hchk
    have hP := (List.all_eq_true.mp hchk) _ hrule
    have hQ := (List.all_eq_true.mp hP) _ hfp'
    simp only [Bool.or_eq_true] at hQ
    rcases hQ with hclash | hmc
    · exact absurd hcev (GFactPattern.clash_sound hclash dt[j].valuation qv)
    · cases hmatch : matchFactPat fp' F [] with
      | none => rw [hmatch] at hmc; simp at hmc
      | some σ =>
        rw [hmatch] at hmc
        have hagree := val_agree_of_matchFact hmatch hcev
        simp only [Bool.or_eq_true] at hmc
        rcases hmc with hemit | hchase
        · obtain ⟨a2, ha2mem, ha2cond⟩ := List.any_eq_true.mp hemit
          rw [Bool.and_eq_true] at ha2cond
          obtain ⟨ha2metas, ha2subst⟩ := ha2cond
          have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
          have hcov : ∀ id ∈ a2.metas, dt[j].valuation id = (σ.toSubst id).eval qv := by
            intro id hid
            exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
          refine ⟨j, GDetailedTrace.actionAtIdx_intro hjlen ?_⟩
          rw [GStep.mem_label]
          exact ⟨a2, ha2mem, by rw [actionTarget_eval hcov, hsubstEq]⟩
        · -- no fuel left: the chase continuation is `fun _ => false`
          obtain ⟨fpp, -, hfppcond⟩ := List.any_eq_true.mp hchase
          rw [Bool.and_eq_true] at hfppcond
          exact absurd hfppcond.2 (by simp)
  | succ n ih =>
    intro F hchk dt qv i s₁ hpre hf
    obtain ⟨j, hjlen, hji, hc, hrule, -⟩ := fact_origin hpre hf
    rw [GStep.mem_conclusion] at hc
    obtain ⟨fp', hfp', hcev⟩ := hc
    simp only [checkFactQuery, checkLevel] at hchk
    have hP := (List.all_eq_true.mp hchk) _ hrule
    have hQ := (List.all_eq_true.mp hP) _ hfp'
    simp only [Bool.or_eq_true] at hQ
    rcases hQ with hclash | hmc
    · exact absurd hcev (GFactPattern.clash_sound hclash dt[j].valuation qv)
    · cases hmatch : matchFactPat fp' F [] with
      | none => rw [hmatch] at hmc; simp at hmc
      | some σ =>
        rw [hmatch] at hmc
        have hagree := val_agree_of_matchFact hmatch hcev
        simp only [Bool.or_eq_true] at hmc
        rcases hmc with hemit | hchase
        · obtain ⟨a2, ha2mem, ha2cond⟩ := List.any_eq_true.mp hemit
          rw [Bool.and_eq_true] at ha2cond
          obtain ⟨ha2metas, ha2subst⟩ := ha2cond
          have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
          have hcov : ∀ id ∈ a2.metas, dt[j].valuation id = (σ.toSubst id).eval qv := by
            intro id hid
            exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
          refine ⟨j, GDetailedTrace.actionAtIdx_intro hjlen ?_⟩
          rw [GStep.mem_label]
          exact ⟨a2, ha2mem, by rw [actionTarget_eval hcov, hsubstEq]⟩
        · obtain ⟨fpp, hfppmem, hfppcond⟩ := List.any_eq_true.mp hchase
          rw [Bool.and_eq_true] at hfppcond
          obtain ⟨hfppmetas, hfppchk⟩ := hfppcond
          -- recover the prefix run and transition for the producing step `j`
          have hjtake : j < (dt.take i).length := by simp only [List.length_take]; omega
          obtain ⟨t₁, t₂, hprej, htj⟩ := hpre.decompose hjtake
          rw [List.getElem_take] at htj
          have hmin : min j i = j := by omega
          rw [List.take_take, hmin] at hprej
          have hcov : ∀ id ∈ fpp.metas, dt[j].valuation id = (σ.toSubst id).eval qv := by
            intro id hid
            exact hagree id (of_decide_eq_true (List.all_eq_true.mp hfppmetas id hid))
          have hfppeval : fpp.eval dt[j].valuation = (fpp.subst σ.toSubst).eval qv :=
            factTarget_eval hcov
          have hmemprem : fpp.eval dt[j].valuation ∈ dt[j].premise := by
            rw [GStep.mem_premise]; exact ⟨fpp, hfppmem, rfl⟩
          have hmemt1 : (fpp.subst σ.toSubst).eval qv ∈ t₁ := by
            rw [← hfppeval]; exact htj.premise_avail _ hmemprem
          exact ih (fpp.subst σ.toSubst) hfppchk qv hprej hmemt1

/-- **Top-level soundness**: if the checker accepts the antecedent action query
`Q`, then on every valid trace, an observed `Q.eval qv` at any step forces a
`C.eval qv` at some step — i.e. `A(vars) @ i ⟹ ∃ #j, C(vars) @ j`. -/
theorem checkActionQuery_sound (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (fuel : Nat) (Q : GActionPattern Sig) (hchk : checkActionQuery registry C fuel Q = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (qv : Sig.TermValuation)
    {i : Nat} (hobs : dt.actionAtIdx (Q.eval qv) i) :
    ∃ k, dt.actionAtIdx (C.eval qv) k := by
  obtain ⟨hi, hL, hrule, -, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hobs
  rw [GStep.mem_label] at hL
  obtain ⟨ap, hapmem, hapev⟩ := hL
  simp only [checkActionQuery] at hchk
  have hP := (List.all_eq_true.mp hchk) _ hrule
  have hQ := (List.all_eq_true.mp hP) _ hapmem
  simp only [Bool.or_eq_true] at hQ
  rcases hQ with hclash | hmc
  · exact absurd hapev (GActionPattern.clash_sound hclash dt[i].valuation qv)
  · cases hmatch : matchActionPat ap Q [] with
    | none => rw [hmatch] at hmc; simp at hmc
    | some σ =>
      rw [hmatch] at hmc
      have hagree := val_agree_of_matchAction hmatch hapev
      simp only [Bool.or_eq_true] at hmc
      rcases hmc with hemit | hchase
      · obtain ⟨a2, ha2mem, ha2cond⟩ := List.any_eq_true.mp hemit
        rw [Bool.and_eq_true] at ha2cond
        obtain ⟨ha2metas, ha2subst⟩ := ha2cond
        have hsubstEq : a2.subst σ.toSubst = C := of_decide_eq_true ha2subst
        have hcov : ∀ id ∈ a2.metas, dt[i].valuation id = (σ.toSubst id).eval qv := by
          intro id hid
          exact hagree id (of_decide_eq_true (List.all_eq_true.mp ha2metas id hid))
        refine ⟨i, GDetailedTrace.actionAtIdx_intro hi ?_⟩
        rw [GStep.mem_label]
        exact ⟨a2, ha2mem, by rw [actionTarget_eval hcov, hsubstEq]⟩
      · obtain ⟨fpp, hfppmem, hfppcond⟩ := List.any_eq_true.mp hchase
        rw [Bool.and_eq_true] at hfppcond
        obtain ⟨hfppmetas, hfppchk⟩ := hfppcond
        have hcov : ∀ id ∈ fpp.metas, dt[i].valuation id = (σ.toSubst id).eval qv := by
          intro id hid
          exact hagree id (of_decide_eq_true (List.all_eq_true.mp hfppmetas id hid))
        have hfppeval : fpp.eval dt[i].valuation = (fpp.subst σ.toSubst).eval qv :=
          factTarget_eval hcov
        have hmemprem : fpp.eval dt[i].valuation ∈ dt[i].premise := by
          rw [GStep.mem_premise]; exact ⟨fpp, hfppmem, rfl⟩
        have hmems1 : (fpp.subst σ.toSubst).eval qv ∈ s₁ := by
          rw [← hfppeval]; exact hprem _ hmemprem
        exact checkFactQuery_sound registry C fuel (fpp.subst σ.toSubst) hfppchk qv hpre hmems1

end TamaleanCore
