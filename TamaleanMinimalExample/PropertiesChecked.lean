import TamaleanCore.Checker
import TamaleanCore.CertName
import TamaleanCore.CertCheckSound
import TamaleanCore.CheckerTactic
import TamaleanCore.DSL
import TamaleanMinimalExample.Pattern
import TamaleanMinimalExample.Properties

/-!
# MinimalPSK: running_implies_fresh via the verified checker primitives

Re-proves `running_implies_fresh` with the registry case-split discharged by the
*verified* refutation lemma `not_emitter_of_clash`/`not_producer_of_clash`
(`clash` + `decide`) rather than ad-hoc `simp` — the soundness pattern the
general proof checker will follow.
-/

namespace TamaleanMinimalExample.PropertiesChecked

open TamaleanCore TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern


/-- The antecedent `Running("R","I",⟨⟨I,R⟩,n⟩)` as a pattern with `I=?0,R=?1,n=?2`. -/
def runningQ : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The freshness fact `Fr(n)` as a pattern with `n=?2`. -/
def frQ : GFactPattern protocolSig := .Fr (mv 2)

theorem running_implies_fresh :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  intro I R n i dt htr _hvalid hrun
  -- view the antecedent as `runningQ.eval qv`
  set qv : protocolSig.TermValuation := fun id => [I, R, n].getD id.val (.const "") with hqv
  have hAeq : runningQ.eval qv = GAction.ProtoAction Action.Running
      [.const "R", .const "I", GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]] := by
    simp [runningQ, GActionPattern.eval, GTermPattern.eval, mv, pairP, constP, qv]
  rw [← hAeq] at hrun
  -- origination of the observed action
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hrun
  have htheory := registry.step_theory htr hi
  have hsyn : dt[i].theory.syntacticMatching = true := by
    rw [htheory]
    rfl
  have hLT : runningQ.evalT dt[i].theory qv ∈ dt[i].label := by
    simpa [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] using hL
  rw [Properties.registry_rules] at hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
  rcases hrule with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      -- every rule but `i1Send` clashes the Running query: refuted
      | exact (not_emitter_of_clash hi hLT
          (by rw [h, htheory, Properties.registry_theory]; decide)).elim
      -- `i1Send` is the emitter: chase `Fr(n)`, trace it to `fr`, which emits Fresh(n)
      | (have hn : dt[i].valuation ⟨4⟩ = n := by
           rw [GStep.mem_label] at hL
           obtain ⟨ap, hap, hev⟩ := hL
           rw [h] at hap
           simp only [i1Send, i1SendRule, List.mem_cons,
             List.not_mem_nil, or_false] at hap
           subst hap
           rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsyn] at hev
           rw [hAeq] at hev
           simp_all [GActionPattern.eval, GTermPattern.eval]
         have hFr : GFact.Fr n ∈ s₁ := by
           apply hprem
           rw [GStep.mem_premise]
           refine ⟨.Fr (mv 4), ?_, ?_⟩
           · rw [h]; simp [i1Send, i1SendRule, mv]
           · simp [GFactPattern.evalT, GFactPattern.eval, htheory,
               Properties.registry_theory, mv, hn]
         obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hFr
         have htheoryj := registry.step_theory htr hj
         have hsynj : dt[j].theory.syntacticMatching = true := by
           rw [htheoryj]
           rfl
         have hFrQ : frQ.eval qv = GFact.Fr n := by simp [frQ, GFactPattern.eval, mv, qv]
         rw [← hFrQ] at hCj
         rw [← GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynj] at hCj
         rw [Properties.registry_rules] at hrulej
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hrulej
         rcases hrulej with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'
         all_goals
           first
             | exact (not_producer_of_clash hj hCj
                 (by rw [h', htheoryj, Properties.registry_theory]; decide)).elim
             | (have hn0 : dt[j].valuation ⟨0⟩ = n := by
                  rw [GStep.mem_conclusion] at hCj
                  obtain ⟨fp, hfp, hcev⟩ := hCj
                  rw [h'] at hfp
                  simp only [AttackerRules.fr, List.mem_cons,
                    List.not_mem_nil, or_false] at hfp
                  subst hfp
                  rw [GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynj,
                    GFactPattern.evalT_eq_eval_of_syntacticMatching _ hsynj] at hcev
                  rw [hFrQ] at hcev
                  simp_all [GFactPattern.eval, GTermPattern.eval, AttackerRules.x_id]
                refine ⟨j, GDetailedTrace.actionAtIdx_intro hj ?_⟩
                rw [GStep.mem_label]
                refine ⟨.Fresh AttackerRules.x, ?_, ?_⟩
                · rw [h']; simp [AttackerRules.fr]
                · rw [GActionPattern.evalT_eq_eval_of_syntacticMatching _ hsynj]
                  simp [GActionPattern.eval, AttackerRules.x, AttackerRules.x_id, hn0]))

/-- **Running implies fresh**, via the verified *certificate* checker with an
explicit, human-readable certificate: `i1Send` (action 0) chases its premise 1
(`Fr`), whose producer `fr` (conclusion 0) emits the consequent.  `expand`
resolves the rule names against the registry, `decide` re-checks the (tiny)
certificate, and `checkActionCert_sound` turns that into the property.  This is
the storable, name-based form the `tamarin_check` tactic builds automatically. -/
theorem running_implies_fresh_checked :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  intro I R n i dt htr _hvalid hrun
  set qv : protocolSig.TermValuation := fun id => [I, R, n].getD id.val (.const "") with hqv
  have hAeq : runningQ.eval qv = GAction.ProtoAction Action.Running
      [.const "R", .const "I", GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]] := by
    simp [runningQ, GActionPattern.eval, GTermPattern.eval, mv, pairP, constP, qv]
  have hCeq : (GActionPattern.Fresh (mv 2)).eval qv = GAction.Fresh n := by
    simp [GActionPattern.eval, mv, qv]
  rw [← hAeq] at hrun
  obtain ⟨k, _, hk, _⟩ :=
    checkActionCert_sound registry (.Fresh (mv 2)) runningQ
      (expandActionCert registry [.chase "i1Send" 0 1 [.emit "fr" 0]])
      (by decide) htr qv (i := i) hrun
  exact ⟨k, hCeq ▸ hk⟩

/-- **Running implies fresh**, via the `tamarin_check` tactic: the property is
stated with the ordinary `tamarinProperty` DSL and the proof is supplied
*separately* by the tactic, which reflects the goal, builds the patterns and
valuation, and discharges the registry check by `decide`.  The optional argument
is the search depth (fuel). -/
theorem running_implies_fresh_auto :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  tamarin_check

/-!
## Disjunctive / conjunctive consequents (`tamarin_check`)

The same tactic now proves consequents built with `|` and `&`.  The reachable
disjunct (`Fresh(n)`) carries the disjunction regardless of position — the
search picks `orL`/`orR` automatically — and a conjunction is closed when *every*
leaf is reachable (here the antecedent's own `Running`, trivially, and
`Fresh(n)`).  Soundness flows through the verified `checkGoal_sound`. -/

/-- Disjunction, reachable leaf on the **left** (`orL`). -/
theorem running_implies_fresh_or_finishL :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex #k. Finish() @ #k) := by
  tamarin_check

/-- Disjunction, reachable leaf on the **right** (`orR`): `Finish` is not
reachable from `Running`, so the search closes the `Fresh(n)` disjunct. -/
theorem running_implies_finish_or_freshR :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #k. Finish() @ #k) | (Ex #j. Fresh(n) @ #j) := by
  tamarin_check

/-- Conjunction (`andC`): both leaves reachable — the antecedent's own
`Running` and the chased `Fresh(n)`. -/
theorem running_implies_running_and_fresh :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #j) & (Ex #k. Fresh(n) @ #k) := by
  tamarin_check

/-!
## Timepoint ordering in the consequent (`#j < #i`)

The backward search reaches `Fresh(n)` by *chasing* `Running`'s premise, so the
witness is provably **before** the antecedent timepoint.  Step 1 exposed that
ordering (`chase`-rooted ⟹ `k < i`); the constrained `reach` leaf hands it back,
and the `& #j < #i` conjunct is discharged from it — no custom solver. -/
theorem running_implies_fresh_before :
    tamarinProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> Ex #j. Fresh(n) @ #j & #j < #i := by
  tamarin_check

/-!
## Disjunctive antecedent (`|` on the LHS)

`tamarin_check` now also accepts a disjunction *of observations* on the left.
It is discharged purely by case analysis (`Or.elim` — no axioms): each disjunct
is observed in turn and its consequent searched independently.  Here the two
branches even close *different* consequent disjuncts (`Running` from `Running`,
`Finish` from `Finish`), composing LHS-`∨`-elimination with RHS-`∨`-introduction.

The disjuncts may sit at **independent timepoints** (`#i` vs `#j`); the timepoint
is never assumed shared. -/
theorem running_or_finish_self :
    tamarinProperty
      All I R n #i #j. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i | Finish() @ #j
        ==> (Ex #k. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #k) | (Ex #l. Finish() @ #l) := by
  tamarin_check

/-!
## Linear-fact collision (`#i = #j` from a shared fresh term)

A different reduction mode: not reachability, but the `NonInjectiveFactInstance`
closing rule.  `Register(_,_,n)` is emitted only by `registerPsk`, which consumes
`Fr n`; so two registrations of the *same* fresh `n` must be the same step — a
given fresh value is registered at most once.  `tamarin_check` discharges it via
the linear-consumption kernel + `FreshUnique` (`chainCollision_sound`, with the
empty chain — the `k = 0` direct case), with no backward search. -/
theorem register_fresh_unique :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  tamarin_check

/-- **Running uniqueness** (direct; an agreement event).  `Running("R","I",…)` is
emitted only by `i1Send` — the responder's `Running("I","R",…)` has clashing
constant tags — and `i1Send` consumes the nonce `Fr n` *directly*.  So two
`Running`s carrying the same nonce coincide: the same depth-0 collision as
`register`, on the initiator's agreement event. -/
theorem running_nonce_unique :
    tamarinProperty
      All I R n #i #j.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i & Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #j
          ==> #i = #j := by
  tamarin_check

/-- **Injective agreement** (`injective_agreement_A`, the *indirect* case).
`Commit("I","R",…)` is emitted only by `a2Receive` (the responder's
`Commit("R","I",…)` has clashing tags), which consumes the linear state fact
`St_I_1` — *not* `Fr` directly.  But `St_I_1`'s producer `i1Send` consumes the
nonce `Fr n`, so the lineage bottoms at a fresh fact and two `Commit`s with the
same nonce coincide.  `tamarin_check` finds the lineage (`St_I_1 ← Fr n`, with
hidden `sid`/`psk` renamed fresh) and discharges it via `chainCollision_sound`
(the `k = 1` chain; producer-uniqueness through `fresh_consumed_unique`). -/
theorem commit_injective :
    tamarinProperty
      All I R n #i #j.
        Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i & Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #j
          ==> #i = #j := by
  tamarin_check

/-- The same uniqueness in Tamarin's native injective shape — the **nested-`∀`
consequent** `All #ii. Commit @ ii ==> #i = #ii` (the uniqueness conjunct of
`injective_agreement_A`).  `tamarin_check` introduces the `∀ #ii` and its guard,
leaving `#i = #ii` from the two `Commit` observations — the same depth-`k`
collision as the `&` form above. -/
theorem commit_injective_forall :
    tamarinProperty
      All I R n #i.
        Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i
          ==> All #ii. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #ii ==> #i = #ii := by
  tamarin_check

end TamaleanMinimalExample.PropertiesChecked
