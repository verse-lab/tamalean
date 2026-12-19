module

public import Tamalean.Engine.Proof.Constraints.FreshTwiceWitness
public import Tamalean.Metatheory.Proof.Constraints.FreshTwiceSound
import Tamalean.Metatheory.Normalized.FreshnessSound

/-!
# A fresh name taken twice, checked from a witness: the proofs

The witness checker (`freshTwiceW`) and its form that leaves the comparisons to the kernel
(`freshTwiceRead`) are sound on every valid trace of a registry whose evidence records that only
`fr` concludes `Fr` (`freshTwiceW_sound`, `freshTwiceRead_sound`), by the lemmas the closer's own
soundness is proved from: a node's step consumes the fresh names its `Fr` premises take
(`node_freshTaken_consumed`), and two steps that consume one fresh fact are one step
(`fresh_consumed_unique`), which has one rule.  The context's definitions are not read: the
equations the witness names hold under the valuation, which is all the proof asks of them.  The
code it is about is in `FreshTwiceWitness.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A fresh name a node takes at a premise is one of the node's fresh names. -/
theorem Node.freshAt?_mem {n : Node Sig} {l : Nat} {a : Sig.GTermPattern}
    (h : n.freshAt? l = some a) : a ∈ n.freshTaken := by
  unfold Node.freshAt? at h
  split at h
  · rename_i t ht
    obtain rfl := Option.some.inj h
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? ht, rfl⟩
  · exact absurd h (by simp)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **Two nodes of a realized context that take fresh names of one value have one rule**: on a
valid trace of a registry in which only `fr` concludes `Fr`, both steps consume the one fresh fact
(`node_freshTaken_consumed`), so they are one step (`fresh_consumed_unique`). -/
theorem nodes_rule_eq_of_fresh (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hwf : registry.frFromFresh)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {tv : Sig.TermValuation} {iv : TimeValuation} {s s' : TimeMetaId} {n m : Node Sig}
    (hn : (Constraint.node s n).holds registry dt tv iv π)
    (hm : (Constraint.node s' m).holds registry dt tv iv π)
    {a b : Sig.GTermPattern} (ha : a ∈ n.freshTaken) (hb : b ∈ m.freshTaken)
    (hab : registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv)) :
    n.rule = m.rule := by
  obtain ⟨hi, hci⟩ := node_freshTaken_consumed registry htr hn ha
  obtain ⟨hj, hcj⟩ := node_freshTaken_consumed registry htr hm hb
  rw [hab] at hci
  have hij := fresh_consumed_unique hwf htr hfu hi hj hci hcj
  obtain ⟨_, hrn, _⟩ := hn
  obtain ⟨_, hrm, _⟩ := hm
  rw [← hrn, ← hrm]
  simp only [hij]

/-- The equations a witness names give the two terms one value up to the normalizer. -/
theorem linkedBy_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ (es : List Nat) {a b : Sig.GTermPattern}, linkedBy ctx a b es = true →
      registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv)
  | [], a, b, h => by
      have hab : a = b := by simpa [linkedBy] using h
      rw [hab]
  | e :: es, a, b, h => by
      unfold linkedBy at h
      split at h
      · rename_i l r hc
        have hc := henv _ (List.mem_of_getElem? hc)
        simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] at hc
        split at h
        · rename_i hl
          subst hl
          exact hc.trans (linkedBy_sound registry henv es h)
        · split at h
          · rename_i hr
            subst hr
            exact hc.symm.trans (linkedBy_sound registry henv es h)
          · exact absurd h (by simp)
      · exact absurd h (by simp)

/-- **The witness checker for a fresh name taken by two steps of different rules is sound**: on a
valid trace of a registry whose evidence records that only `fr` concludes `Fr`, no valuation
realizes a context in which the witness names two such nodes. -/
theorem freshTwiceW_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {w : FreshTwiceWitness} (h : freshTwiceW registry ctx w = true)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  simp only [freshTwiceW, Bool.and_eq_true] at h
  obtain ⟨hff, h⟩ := h
  have hwf := RegistryEvidence.frFromFresh_sound hff
  split at h
  · rename_i s n s' m hn hm
    split at h
    · rename_i a b ha hb
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
      exact h.2 (nodes_rule_eq_of_fresh registry hwf htr hfu
        (henv _ (List.mem_of_getElem? hn)) (henv _ (List.mem_of_getElem? hm))
        (Node.freshAt?_mem ha) (Node.freshAt?_mem hb) (linkedBy_sound registry henv _ h.1))
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The equations read at the positions a witness names hold under a realization of the
context. -/
theorem equationsAt_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ (es : List Nat) {ps : List (Sig.GTermPattern × Sig.GTermPattern)},
      equationsAt ctx es = some ps → ∀ p ∈ ps,
        registry.theory.normTerm (p.1.eval tv) = registry.theory.normTerm (p.2.eval tv)
  | [], ps, h => by
      obtain rfl : [] = ps := by simpa [equationsAt] using h
      intro p hp
      cases hp
  | e :: es, ps, h => by
      unfold equationsAt at h
      split at h
      · rename_i l r hc
        split at h
        · rename_i qs hqs
          obtain rfl := Option.some.inj h
          have hc := henv _ (List.mem_of_getElem? hc)
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] at hc
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hc
          · exact equationsAt_sound registry henv es hqs p hp
        · exact absurd h (by simp)
      · exact absurd h (by simp)

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Equations that hold and lead from `a` to `b` give the two one value up to the normalizer. -/
theorem Linked.sound (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern)) {a b : Sig.GTermPattern},
      (∀ p ∈ ps, T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv)) → Linked a b ps →
        T.normTerm (a.eval tv) = T.normTerm (b.eval tv)
  | [], a, b, _, h => by
      have h : a = b := h
      rw [h]
  | p :: ps, a, b, hps, h => by
      have hp := hps p List.mem_cons_self
      have hrest := fun q hq => hps q (List.mem_cons_of_mem _ hq)
      rcases (h : (p.1 = a ∧ Linked p.2 b ps) ∨ (p.2 = a ∧ Linked p.1 b ps)) with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hp.trans (Linked.sound T tv ps hrest h)
      · exact hp.symm.trans (Linked.sound T tv ps hrest h)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The witness's reading with the comparisons left to the kernel is sound**: where it returns
the names `a` and `b` and the equations `ps`, and these lead from `a` to `b` (`Linked`), no
valuation realizes the context, on a valid trace of a registry whose evidence records that only
`fr` concludes `Fr`.  In a certificate the terms are literals, and the hypothesis `hab` is proved
by `rfl`s: the kernel compares what the reading returns with the literals, and no equality of
terms is decided in the evaluation. -/
theorem freshTwiceRead_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {w : FreshTwiceWitness} {a b : Sig.GTermPattern}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : freshTwiceRead registry ctx w = some (a, b, ps)) (hab : Linked a b ps)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False := by
  unfold freshTwiceRead at h
  split at h
  · rename_i hff
    have hwf := RegistryEvidence.frFromFresh_sound hff
    split at h
    · rename_i s n s' m hn hm
      split at h
      · exact absurd h (by simp)
      · rename_i hne
        split at h
        · rename_i a' b' ha hb
          split at h
          · rename_i qs hqs
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact hne (nodes_rule_eq_of_fresh registry hwf htr hfu
              (henv _ (List.mem_of_getElem? hn)) (henv _ (List.mem_of_getElem? hm))
              (Node.freshAt?_mem ha) (Node.freshAt?_mem hb)
              (Linked.sound registry.theory tv _ (equationsAt_sound registry henv _ hqs) hab))
          · exact absurd h (by simp)
        · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end Tamalean.Metatheory.Refutation.Checker
