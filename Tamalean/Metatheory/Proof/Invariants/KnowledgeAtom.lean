module

public import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# Closing `knowledge_induction` at a fresh atom

`knowledge_induction`'s atom case (`hatom`) is a base case.  It receives "`KU T` was logged
at `q`" for an atom `T`, but not *which* rule logged it, and no induction hypothesis.  For the
invariants a secrecy or freshness argument needs, the predicate `P` holds of a fresh atom `t`
itself (`t` is exposed in `t`; `t` is a subterm of `t`).  There the base case is not really a
base case: `KU t` may have been logged by `coerce` (from `KD t`), by a construction that
collapsed onto `t` (`t ⊕ 0` over xor), or by `gen_fresh`.

The fix is to run `knowledge_induction` with the weakened goal

    A p  ∨  KU(t) was logged before p          (`LoggedBefore`)

whose atom case is trivial, and to **eliminate** the second disjunct afterwards
(`eliminate_logged`), by strong induction on the first step that logged `KU t`.  That step
fired `coerce`, `pub`, `gen_fresh` or a construction, and each hands back either `A` or an
*earlier* log.  Only two facts about the instance are needed: `P` is preserved backwards
through construction (`hclos`, which the instance has already proved for its `hctor` case),
and a `gen_fresh` step consuming `Fr t` yields `A` (`hgen`, usually by fresh-name
uniqueness).

Also here: `ku_label_conclusion` (a logged `KU t` is a concluded `KU t`), and `Consumes`
(the freshness resource a step consumed) with its uniqueness (`Consumes.unique`).

Nothing in this file mentions a protocol or a theory.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.KnowledgeInvariant
open Tamalean.Engine Tamalean.Engine.KnowledgeInvariant

open Tamalean.Metatheory Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `KU t` was logged by some step before `p`. -/
def LoggedBefore (dt : GDetailedTrace Sig) (t : Sig.GTerm) (p : Nat) : Prop :=
  ∃ q, ∃ hq : q < dt.length, q < p ∧ GAction.KU t ∈ (dt[q]'hq).label

theorem LoggedBefore.mono {dt : GDetailedTrace Sig} {t : Sig.GTerm} {p p' : Nat}
    (hle : p ≤ p') (h : LoggedBefore dt t p) : LoggedBefore dt t p' := by
  obtain ⟨q, hq, hqp, hl⟩ := h
  exact ⟨q, hq, Nat.lt_of_lt_of_le hqp hle, hl⟩

/-- The step `j` consumed the freshness resource `Fr t`. -/
def Consumes (dt : GDetailedTrace Sig) (j : Nat) (t : Sig.GTerm) : Prop :=
  ∃ hj : j < dt.length, GFact.Fr t ∈ (dt[j]'hj).premise

theorem fr_mem_filterLinear {m : Multiset (GFact Sig)} {t : Sig.GTerm} (h : GFact.Fr t ∈ m) :
    GFact.Fr t ∈ filterLinear m :=
  Multiset.mem_filter.mpr ⟨h, rfl⟩

/-- **A freshness resource is consumed by one step only.** -/
theorem Consumes.unique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {i j : Nat} (hi : Consumes dt i t) (hj : Consumes dt j t) : i = j :=
  fresh_consumed_unique hwf htr hfu hi.1 hj.1 (fr_mem_filterLinear hi.2)
    (fr_mem_filterLinear hj.2)

/-- Two steps consuming the same resource fired the same rule. -/
theorem Consumes.same_rule {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {t : Sig.GTerm} {i j : Nat} (hi : Consumes dt i t) (hj : Consumes dt j t) :
    (dt[i]'hi.1).lawfulRule = (dt[j]'hj.1).lawfulRule := by
  have := Consumes.unique hwf htr hfu hi hj
  subst this; rfl

section Split

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {thys unions : List Sig.FunSym}

/-- Every rule of a split registry that logs a `KU` pattern also concludes it. -/
theorem ku_action_concluded (hs : ProtocolSplit registry axioms ps thys unions)
    {lr : GLawfulProtocolRule Sig} (hmem : lr ∈ registry.rules) {p : Sig.GTermPattern}
    (hp : GActionPattern.KU p ∈ lr.rule.actions) : GFactPattern.KU p ∈ lr.rule.conclusions := by
  rcases rule_cases hs hmem with
    hb | ⟨f, _, hku⟩ | ⟨ax, _, hkd⟩ | ⟨f, _, _, i, _, hkdt⟩ | ⟨u, _, _, _, hkdu⟩ | hps
  · rcases hb with h | h | h | h | h | h <;> subst h
    · simp [TextbookAttacker.fr] at hp
    · simpa [AttackerRules.coerce] using hp
    · simpa [AttackerRules.pub] using hp
    · simpa [AttackerRules.genFresh] using hp
    · simp [AttackerRules.isend] at hp
    · simp [AttackerRules.irecv] at hp
  · rw [hku] at hp ⊢
    simpa [AttackerRules.kuApplyRule] using hp
  · rw [AttackerRules.kdRulesOf_actions Sig hkd] at hp
    simp at hp
  · rw [hkdt] at hp
    simp [AttackerRules.kdTheoryRule] at hp
  · rw [hkdu] at hp
    simp [AttackerRules.kdUnionRule] at hp
  · obtain ⟨s, args, h⟩ := hs.action_shape hps hp
    cases h

/-- **A logged `KU t` is a concluded `KU t`.** -/
theorem ku_label_conclusion (hs : ProtocolSplit registry axioms ps thys unions)
    {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
  cases ap with
  | KU p =>
      refine GStep.mem_conclusion.mpr ⟨.KU p, ku_action_concluded hs hmem hap, ?_⟩
      rw [evalT_actKU] at hev
      rw [evalT_KU]
      injection hev with hev
      rw [hev]
  | _ => simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
      GAction.eval] at hev

/-- **Eliminating the logged disjunct.**  Suppose an invariant, proved by
`knowledge_induction`, says that every `P`-term known after `p` steps yields `A p` or a log of
`KU t` before `p`, and that `P t` holds.  If `P` is preserved backwards through construction
(`hclos`) and a `gen_fresh` step consuming `Fr t` yields `A` (`hgen`), then the log disjunct is
redundant: every `P`-term known after `p` steps yields `A p`.

Proof: strong induction on the step `q` that logged `KU t`.  It concluded `KU t`
(`ku_label_conclusion`), so it fired `coerce` (its premise `KD t` was known after `q` steps:
invariant), `pub` (impossible, `t` is not a constant), `gen_fresh` (`hgen`) or a construction
`f(as)` normalizing to `t` (some argument is a `P`-term known after `q` steps: invariant).  Each
invariant application yields `A q` or an earlier log. -/
theorem eliminate_logged (hs : ProtocolSplit registry axioms ps thys unions)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (P : Sig.GTerm → Prop) (A : Nat → Prop) (hmono : ∀ p p', p ≤ p' → A p → A p')
    {t : Sig.GTerm} (hPt : P t) (hnc : ¬ t.IsConst)
    (hinv : ∀ p T, P T → KnownAt registry dt p T → A p ∨ LoggedBefore dt t p)
    (hclos : ∀ (f : Sig.FunSym) (as : List Sig.GTerm), Sig.isDestructor f = false →
      P (registry.theory.normTerm (.func f as)) → ∃ a ∈ as, P (registry.theory.normTerm a))
    (hgen : ∀ q (hq : q < dt.length), (dt[q]'hq).lawfulRule = AttackerRules.genFresh Sig →
      GFact.Fr t ∈ (dt[q]'hq).premise → A (q + 1)) :
    ∀ p T, P T → KnownAt registry dt p T → A p := by
  have key : ∀ q (hq : q < dt.length), GAction.KU t ∈ (dt[q]'hq).label → A (q + 1) := by
    intro q
    induction q using Nat.strongRecOn with
    | _ q ih =>
    intro hq hlab
    have fromInv : A q ∨ LoggedBefore dt t q → A (q + 1) := by
      rintro (hA | ⟨q', hq', hq'q, hl⟩)
      · exact hmono q (q + 1) (Nat.le_succ q) hA
      · exact hmono (q' + 1) (q + 1) (by omega) (ih q' hq'q hq' hl)
    obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨s0, _, hpre0, htrans⟩ := hsteps.decompose hq
    have hrule := htrans.rule_mem
    have hconcl := ku_label_conclusion hs hrule hlab
    have hth : (dt[q]'hq).theory = registry.theory :=
      registry.step_theory ⟨_final, hsteps⟩ hq
    rcases ku_producer hs hrule hconcl with h | h | h | ⟨f, hnd, h⟩
    · -- `coerce`: `KD t` was known after `q` steps
      have hT : t = (dt[q]'hq).theory.normTerm ((dt[q]'hq).valuation ⟨0⟩) := by
        rw [GStep.conclusion, h] at hconcl
        simpa [AttackerRules.coerce, GTermPattern.x, GTermPattern.x_id] using hconcl
      have hKD : GFact.KD t ∈ s0 := by
        apply htrans.premise_avail
        rw [GStep.mem_premise, h]
        exact ⟨.KD GTermPattern.x, by simp [AttackerRules.coerce], by
          simp [GTermPattern.x, hT]⟩
      exact fromInv (hinv q t hPt (.inr ⟨s0, hpre0, hKD⟩))
    · -- `pub`: `t` would be a constant
      exact absurd (AttackerRules.pub_concludes_const hq h hconcl htrans.side) hnc
    · -- `gen_fresh`: it consumed `Fr t`
      exact hgen q hq h (Multiset.mem_of_mem_filter (AttackerRules.genFresh_consumes_fresh hq h hconcl))
    · -- a construction collapsing onto `t`
      set as : List Sig.GTerm :=
        (List.range (Sig.funArity f)).map fun n => (dt[q]'hq).valuation ⟨n⟩ with has
      have hT : t = registry.theory.normTerm (.func f as) := by
        rw [GStep.conclusion, h] at hconcl
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, evalT_KU, GFact.KU.injEq, GTermPattern.eval_func,
          List.map_map, Function.comp_def, GTermPattern.eval_metaVar] at hconcl
        rw [hconcl, hth]
      have hargs : ∀ a ∈ as, KUAt registry dt q (registry.theory.normTerm a) := by
        intro a ha
        rw [has, List.mem_map] at ha
        obtain ⟨n, hn, rfl⟩ := ha
        refine ⟨s0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise, h]
        refine ⟨.KU (.metaVar ⟨n⟩), ?_, by simp [hth]⟩
        simp only [AttackerRules.kuApplyRule, List.mem_map]
        exact ⟨.metaVar ⟨n⟩, ⟨n, hn, rfl⟩, rfl⟩
      rw [hT] at hPt
      obtain ⟨a, ha, hPa⟩ := hclos f as hnd hPt
      exact fromInv (hinv q _ hPa (.inl (hargs a ha)))
  intro p T hP hK
  rcases hinv p T hP hK with hA | ⟨q, hq, hqp, hl⟩
  · exact hA
  · exact hmono (q + 1) p hqp (key q hq hl)

end Split

end Tamalean.Metatheory.KnowledgeInvariant
