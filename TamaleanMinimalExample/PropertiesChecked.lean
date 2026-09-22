import TamaleanCore.Checker
import TamaleanCore.CertName
import TamaleanCore.CertCheckSound
import TamaleanCore.CheckerTactic
import TamaleanCore.DSL
import TamaleanMinimalExample.Pattern
import TamaleanMinimalExample.Properties

/-!
# MinimalPSK: running_implies_fresh via the verified checker primitives

**Which statement these are about.**  Every theorem here says
`tamarinCheckerProperty` — the checker's own reading, over normalized traces — because
what the file demonstrates *is* that layer.  `CertifiedProofs.lean` states the same
property modulo MinimalPSK's equations.

Re-proves `running_implies_fresh` with the registry case-split discharged by the
*verified* refutation lemma `not_emitter_of_clash`/`not_producer_of_clash`
(`clash` + `decide`) rather than ad-hoc `simp` — the soundness pattern the
general proof checker will follow.

**Matching is modulo the theory now.**  MinimalPSK's `equations:` are folded into the
registry's carrier (`GTheory.ofRTheoryCS rtheory _`), so `registry.theory.syntacticMatching`
is `false` and `GActionPattern.evalT_eq_eval_of_syntacticMatching` is unavailable.  The
by-hand proof below needs no replacement for it: the label a step stores *is* the
pattern's `evalT`, so the query's normalized instance feeds `not_emitter_of_clash`
directly, and the registry scan pins down only the **normal forms** of the matched rule's
parameters (`normTerm (valuation ⟨4⟩) = normTerm n`, not `valuation ⟨4⟩ = n`) — exactly as
in `Properties.running_only_i1Send`.  `clashAction`/`clashFact` are already theory-aware
(`RTheory`'s gated `clashTerm`), so every refuted branch still closes by `decide`.

**The certificate checker is migrated.**  `factCoverage`/`actionCoverage`
(`TamaleanCore/CertCheck.lean`) no longer demand `registry.theory.syntacticMatching`; they
ask the same disjunction the reduction gates ask (`certFactGate`/`certActionGate`, literally
`Refutation.Checker.sharpFactGate`/`sharpActionGate`):

    syntacticMatching || (constructorStructural && groundedCert && <query>.constructorOnly)

`true || _` reduces, so a syntactic model is definitionally unchanged, while MinimalPSK's
structural carrier now passes too.  `checkActionCert_sound`/`checkGoal_sound` accordingly
speak about the **normalized** occurrence `registry.actionAtIdx` — which is exactly what
`tamarinCheckerProperty` states — instead of the raw `GDetailedTrace.actionAtIdx`; for a
syntactic carrier the two coincide (`checkActionCert_sound_of_syntacticMatching` restates
the old form verbatim, so nothing is lost).

**Still blocked: the linear-fact collision.**  The four uniqueness theorems at the end of
this file (`register_fresh_unique`, `running_nonce_unique`, `commit_injective`,
`commit_injective_forall`) go through a *different* kernel, and its two registry checks are
still hard-gated on the syntactic carrier:

* `actionConsumesFactCheckU` (`TamaleanCore/ConsumeBridge.lean`), and
* `lineageCoverCheck` (`TamaleanCore/LineageCheck.lean`),

both of which open with `registry.theory.syntacticMatching &&`.  They need the same
disjunction treatment (and their soundness proofs the same normalized-valuation
restatement) before `findChainCollision` can find a chain here at all; until then
`tamarin_check` reports "no lineage chain".  The four statements are kept verbatim below,
commented out, so that the follow-up edit to those two files restores them unchanged.
-/

namespace TamaleanMinimalExample.PropertiesChecked

open TamaleanCore TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern


/-- The antecedent `Running("R","I",⟨⟨I,R⟩,n⟩)` as a pattern with `I=?0,R=?1,n=?2`. -/
def runningQ : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The freshness fact `Fr(n)` as a pattern with `n=?2`. -/
def frQ : GFactPattern protocolSig := .Fr (mv 2)

theorem running_implies_fresh :
    tamarinCheckerProperty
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
  -- The label the checker stores is the *normalized* instance, which is literally
  -- `runningQ.evalT` at the step's theory — no `syntacticMatching` needed.
  have hLT : runningQ.evalT dt[i].theory qv ∈ dt[i].label := by
    rw [htheory]; exact hL
  rw [Properties.registry_rules] at hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
  rcases hrule with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      -- every rule but `i1Send` clashes the Running query: refuted
      | exact (not_emitter_of_clash hi hLT
          (by rw [h, htheory, Properties.registry_theory]; decide)).elim
      -- `i1Send` is the emitter.  Matching is modulo the theory, so what it pins down
      -- is the nonce parameter's *normal form*; chase `Fr(n↓)`, trace it to `fr`,
      -- which emits `Fresh(n↓)`.
      | (have hn : registry.theory.normTerm (dt[i].valuation ⟨4⟩)
               = registry.theory.normTerm n := by
           rw [GStep.mem_label] at hL
           obtain ⟨ap, hap, hev⟩ := hL
           rw [h] at hap
           simp only [i1Send, i1SendRule, List.mem_cons,
             List.not_mem_nil, or_false] at hap
           subst hap
           rw [htheory, hAeq] at hev
           simp [GActionPattern.evalT, GActionPattern.eval, GTermPattern.eval] at hev
           exact hev.2
         have hFr : GFact.Fr (registry.theory.normTerm n) ∈ s₁ := by
           apply hprem
           rw [GStep.mem_premise]
           refine ⟨.Fr (mv 4), ?_, ?_⟩
           · rw [h]; simp [i1Send, i1SendRule, mv]
           · rw [htheory]; exact congrArg GFact.Fr hn
         obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hFr
         have htheoryj := registry.step_theory htr hj
         have hFrQ : frQ.evalT dt[j].theory qv = GFact.Fr (registry.theory.normTerm n) := by
           rw [htheoryj]; rfl
         rw [← hFrQ] at hCj
         rw [Properties.registry_rules] at hrulej
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hrulej
         rcases hrulej with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'
         all_goals
           first
             | exact (not_producer_of_clash hj hCj
                 (by rw [h', htheoryj, Properties.registry_theory]; decide)).elim
             | (have hn0 : registry.theory.normTerm (dt[j].valuation ⟨0⟩)
                      = registry.theory.normTerm n := by
                  rw [GStep.mem_conclusion] at hCj
                  obtain ⟨fp, hfp, hcev⟩ := hCj
                  rw [h'] at hfp
                  simp only [AttackerRules.fr, List.mem_cons,
                    List.not_mem_nil, or_false] at hfp
                  subst hfp
                  rw [hFrQ, htheoryj] at hcev
                  simpa [GFactPattern.evalT, GFactPattern.eval, AttackerRules.x,
                    AttackerRules.x_id] using hcev
                refine ⟨j, GDetailedTrace.actionAtIdx_intro hj ?_⟩
                rw [GStep.mem_label]
                refine ⟨.Fresh AttackerRules.x, ?_, ?_⟩
                · rw [h']; simp [AttackerRules.fr]
                · rw [htheoryj]; exact congrArg GAction.Fresh hn0))

/-- **Running implies fresh**, via the verified *certificate* checker with an
explicit, human-readable certificate: `i1Send` (action 0) chases its premise 1
(`Fr`), whose producer `fr` (conclusion 0) emits the consequent.  `expand`
resolves the rule names against the registry, `decide` re-checks the (tiny)
certificate, and `checkActionCert_sound` turns that into the property.  This is
the storable, name-based form the `tamarin_check` tactic builds automatically. -/
theorem running_implies_fresh_checked :
    tamarinCheckerProperty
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
    tamarinCheckerProperty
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
    tamarinCheckerProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex #k. Finish() @ #k) := by
  tamarin_check

/-- Disjunction, reachable leaf on the **right** (`orR`): `Finish` is not
reachable from `Running`, so the search closes the `Fresh(n)` disjunct. -/
theorem running_implies_finish_or_freshR :
    tamarinCheckerProperty
      All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #k. Finish() @ #k) | (Ex #j. Fresh(n) @ #j) := by
  tamarin_check

/-- Conjunction (`andC`): both leaves reachable — the antecedent's own
`Running` and the chased `Fresh(n)`. -/
theorem running_implies_running_and_fresh :
    tamarinCheckerProperty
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
    tamarinCheckerProperty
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
    tamarinCheckerProperty
      All I R n #i #j. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i | Finish() @ #j
        ==> (Ex #k. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #k) | (Ex #l. Finish() @ #l) := by
  tamarin_check

/-!
## Linear-fact collision (`#i = #j` from a shared fresh term)  — **blocked**

A different reduction mode: not reachability, but the `NonInjectiveFactInstance`
closing rule.  `Register(_,_,n)` is emitted only by `registerPsk`, which consumes
`Fr n`; so two registrations of the *same* fresh `n` must be the same step — a
given fresh value is registered at most once.  `tamarin_check` discharges it via
the linear-consumption kernel + `FreshUnique` (`chainCollision_sound`, with the
empty chain — the `k = 0` direct case), with no backward search; deeper lineages
(`St_I_1 ← Fr n`) are the `k = 1` case.

**Why these four are commented out.**  That kernel's two registry checks —
`actionConsumesFactCheckU` (`TamaleanCore/ConsumeBridge.lean`) and `lineageCoverCheck`
(`TamaleanCore/LineageCheck.lean`) — still open with `registry.theory.syntacticMatching &&`,
which is `false` for MinimalPSK's folded carrier, so `findChainCollision` finds no chain
at all and `tamarin_check` fails before any proof term is built.  They need the same
`syntacticMatching || (constructorStructural && groundedCert && …)` disjunction the
certificate checker just got, plus the matching normalized-valuation restatement of
`chainCollision_sound`.  Nothing here is weakened — the four statements are preserved
verbatim, and uncommenting them is the whole of the follow-up once those two files move.

```lean
theorem register_fresh_unique :
    tamarinCheckerProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  tamarin_check

/-- **Running uniqueness** (direct; an agreement event).  `Running("R","I",…)` is
emitted only by `i1Send` — the responder's `Running("I","R",…)` has clashing
constant tags — and `i1Send` consumes the nonce `Fr n` *directly*.  So two
`Running`s carrying the same nonce coincide: the same depth-0 collision as
`register`, on the initiator's agreement event. -/
theorem running_nonce_unique :
    tamarinCheckerProperty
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
    tamarinCheckerProperty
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
    tamarinCheckerProperty
      All I R n #i.
        Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #i
          ==> All #ii. Commit("I", "R", ⟨⟨I, R⟩, n⟩) @ #ii ==> #i = #ii := by
  tamarin_check

```
-/

end TamaleanMinimalExample.PropertiesChecked
