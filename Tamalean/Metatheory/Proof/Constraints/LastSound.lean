module

public import Tamalean.Engine.Proof.Constraints.Last
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound

/-!
# The last position of the trace: the proofs

On a trace that realizes a context, a last slot is the trace's last position, and every slot of
the trace (`traceSlots`) is a position of the trace (`traceSlots_lt`), so at or before every last
slot (`lastEdges_sound`).  The ordering with the last position is then sound, strictly
(`beforeLast_sound`) and at or before (`atOrBeforeLast_sound`), and so are what an instance of a
universal drops by it (`lastBefore_sound`, `lastNotBefore_sound`) and the closer of the last
position (`lastClash_sound`).  The code is in `Last.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A chain's two ends are positions of the trace.** -/
theorem DeconPath.lt_length {dt : GDetailedTrace Sig} {i k j l : Nat}
    (h : DeconPath dt π i k j l) : i < dt.length ∧ j < dt.length := by
  induction h with
  | here _ _ hc hp =>
      exact ⟨GDetailedTrace.lt_length_of_conclusion? hc, GDetailedTrace.lt_length_of_premise? hp⟩
  | step _ _ hc _ _ _ _ ih => exact ⟨GDetailedTrace.lt_length_of_conclusion? hc, ih.2⟩

section

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation}
  {iv : TimeValuation} {ctx : Ctx Sig}

/-- **A last slot is the trace's last position.** -/
theorem lastSlots_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {L : TimeMetaId}
    (hL : L ∈ lastSlots ctx) : iv L + 1 = dt.length := by
  simp only [lastSlots, List.mem_filterMap] at hL
  obtain ⟨c, hc, hcL⟩ := hL
  cases c with
  | last s =>
      cases hcL
      exact henv _ hc
  | _ => simp at hcL

/-- **A slot of the trace is a position of the trace.** -/
theorem traceSlots_lt (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s : TimeMetaId}
    (hs : s ∈ traceSlots ctx) : iv s < dt.length := by
  simp only [traceSlots, List.mem_flatMap] at hs
  obtain ⟨c, hc, hsc⟩ := hs
  have hh := henv _ hc
  cases c with
  | node a n =>
      obtain rfl := List.mem_singleton.mp hsc
      obtain ⟨h, -⟩ := hh
      exact h
  | formula φ =>
      cases φ with
      | atom b a =>
          cases b with
          | false => simp at hsc
          | true =>
              cases a with
              | action A a =>
                  obtain rfl := List.mem_singleton.mp hsc
                  simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
                    GDetailedTrace.actionAtIdx] at hh
                  exact hh.1
              | _ => simp at hsc
      | _ => simp at hsc
  | edge a k b l =>
      obtain ⟨f, -, hcf, hpf, -⟩ := hh
      rcases List.mem_cons.mp hsc with rfl | hsc
      · exact GDetailedTrace.lt_length_of_conclusion? hcf
      · obtain rfl := List.mem_singleton.mp hsc
        exact GDetailedTrace.lt_length_of_premise? hpf
  | chain a k b l =>
      rcases List.mem_cons.mp hsc with rfl | hsc
      · exact (DeconPath.lt_length hh).1
      · obtain rfl := List.mem_singleton.mp hsc
        exact (DeconPath.lt_length hh).2
  | last a =>
      obtain rfl := List.mem_singleton.mp hsc
      simp only [Constraint.holds] at hh
      omega
  | termCondition _ | irreducible _ | irreducibleAC _ | solved _ => simp at hsc

/-- **Every slot of the trace is at or before every last slot.** -/
theorem lastEdges_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ e ∈ lastEdges ctx, iv e.1 ≤ iv e.2 := by
  intro e he
  unfold lastEdges at he
  split at he
  · simp at he
  · simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨L, hL, s, hs, rfl⟩ := he
    have h1 := lastSlots_sound registry henv hL
    have h2 := traceSlots_lt registry henv hs
    simp only
    omega

/-- **Soundness of the ordering with the last position.** -/
theorem beforeLast_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s i : TimeMetaId}
    (h : beforeLast ctx s i = true) : iv s < iv i := by
  have heq : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
    intro e he
    simp only [eqEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce
      simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
    · simp at hce
  simp only [beforeLast, List.contains_iff_mem] at h
  have hlt := ltEdges_sound registry henv
  have hles : ∀ e ∈ leEdges (ltEdges ctx) (adjEdges ctx) ++ lastEdges ctx, iv e.1 ≤ iv e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact leEdges_sound hlt (adjEdges_sound registry henv) e he
    · exact lastEdges_sound registry henv e he
  exact (reachN_sound hlt heq hles _ _ (by simp) (by simp)).2 i h

/-- **Soundness of the ordering with the last position, at or before.** -/
theorem atOrBeforeLast_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s i : TimeMetaId}
    (h : atOrBeforeLast ctx s i = true) : iv s ≤ iv i := by
  have heq : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
    intro e he
    simp only [eqEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce
      simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
    · simp at hce
  simp only [atOrBeforeLast, Bool.or_eq_true, List.contains_iff_mem] at h
  have hlt := ltEdges_sound registry henv
  have hles : ∀ e ∈ leEdges (ltEdges ctx) (adjEdges ctx) ++ lastEdges ctx, iv e.1 ≤ iv e.2 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact leEdges_sound hlt (adjEdges_sound registry henv) e he
    · exact lastEdges_sound registry henv e he
  rcases h with h | h
  · exact (reachN_sound hlt heq hles _ _ (by simp) (by simp)).1 i h
  · exact Nat.le_of_lt ((reachN_sound hlt heq hles _ _ (by simp) (by simp)).2 i h)

/-- **Soundness of `lastBefore`.** -/
theorem lastBefore_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s i : TimeMetaId}
    (h : lastBefore ctx s i = true) : iv s < iv i := by
  simp only [lastBefore, Bool.and_eq_true] at h
  exact beforeLast_sound registry henv h.2

/-- **Soundness of `lastNotBefore`**: `#i` is the last position, `#j` one of the trace. -/
theorem lastNotBefore_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {i j : TimeMetaId}
    (h : lastNotBefore ctx i j = true) : ¬ iv i < iv j := by
  simp only [lastNotBefore, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨L, hL, hiL⟩, ⟨t, ht, hjt⟩⟩ := h
  have h1 := lastSlots_sound registry henv hL
  have h2 := traceSlots_lt registry henv ht
  have h3 := sameSlot_sound registry henv hiL
  have h4 := sameSlot_sound registry henv hjt
  omega

/-- **Nodes of two rules stand at two positions.** -/
theorem otherRules_sound (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s t : TimeMetaId}
    (h : otherRules ctx s t = true) : iv s ≠ iv t ∧ iv s < dt.length := by
  simp only [otherRules, List.any_eq_true] at h
  obtain ⟨c, hc, hcc⟩ := h
  cases c with
  | node a n =>
      simp only [Bool.and_eq_true, List.any_eq_true] at hcc
      obtain ⟨has, d, hd, hdd⟩ := hcc
      cases d with
      | node b m =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdd
          obtain ⟨hbt, hnm⟩ := hdd
          obtain ⟨ha, hra, -⟩ := henv _ hc
          obtain ⟨hb, hrb, -⟩ := henv _ hd
          have e1 := sameSlot_sound registry henv has
          have e2 := sameSlot_sound registry henv hbt
          refine ⟨fun hst => hnm ?_, e1 ▸ ha⟩
          have hab : iv a = iv b := by rw [e1, hst, ← e2]
          have key : ∀ (x y : Nat) (hx : x < dt.length) (hy : y < dt.length), x = y →
              (dt[x]'hx).lawfulRule = (dt[y]'hy).lawfulRule := by
            intro x y hx hy hxy; subst hxy; rfl
          rw [← hra, ← hrb]
          exact key _ _ ha hb hab
      | _ => simp at hdd
  | _ => simp at hcc

/-- **Soundness of the closer of the last position.** -/
theorem lastClash_sound {dt : GDetailedTrace Sig} (ctx : Ctx Sig) (hchk : lastClash ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  simp only [lastClash, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true] at hchk
  obtain ⟨-, ⟨L, -, hLL⟩ | ⟨c, hc, hcc⟩⟩ := hchk
  · exact Nat.lt_irrefl _ (beforeLast_sound registry henv hLL)
  · cases c with
    | formula φ =>
        cases φ with
        | atom b a =>
            cases b with
            | true => simp at hcc
            | false =>
                cases a with
                | tLt a b =>
                    have hneg := henv _ hc
                    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hneg
                    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at hcc
                    rcases hcc with hcc | ⟨⟨L, hL, hbL⟩, hrules⟩
                    · exact hneg (beforeLast_sound registry henv hcc)
                    · have h1 := lastSlots_sound registry henv hL
                      have h2 := sameSlot_sound registry henv hbL
                      have h3 := otherRules_sound registry henv hrules
                      omega
                | _ => simp at hcc
        | _ => simp at hcc
    | _ => simp at hcc

end

end Tamalean.Metatheory.Refutation.Checker
