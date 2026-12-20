module

public import Tamalean.Engine.Proof.Constraints.RuleIndex
public import Tamalean.Metatheory.Proof.Constraints.FreshTwiceWitnessSound

/-!
# Rules compared as numbers, or by the kernel: the proofs

Two entries of a list without repetitions at two different indices are different
(`List.Nodup.getElem?_inj`): so `freshTwiceReadIdx`, with the indices of its two rules in the
registry, is `freshTwiceRead` (`freshTwiceRead_of_idx`), and sound (`freshTwiceReadIdx_sound`).
`checkNodeEqReductionR` with the two lists of rules equal is `checkNodeEqReduction`
(`checkNodeEqReductionR_eq`), so `nodeEq_sound` applies to it.  The code is in `RuleIndex.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
/-- **Two entries of a list without repetitions, at two indices, are different.** -/
theorem ne_of_getElem?_of_nodup {α : Type _} {l : List α} (hnd : l.Nodup) {i j : Nat}
    (hij : i ≠ j) {a b : α} (ha : l[i]? = some a) (hb : l[j]? = some b) : a ≠ b := by
  rintro rfl
  have hi : i < l.length := by
    rcases Nat.lt_or_ge i l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ha; exact absurd ha (by simp)
  exact hij ((hnd.getElem?_inj hi).mp (ha.trans hb.symm))

/-- `freshTwiceReadIdx` with two different rules is `freshTwiceRead`. -/
theorem freshTwiceRead_of_idx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] {ctx : Ctx Sig} {w : FreshTwiceWitness}
    {r₁ r₂ : GLawfulProtocolRule Sig} {a b : Sig.GTermPattern}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : freshTwiceReadIdx registry ctx w = some (r₁, r₂, a, b, ps)) (hne : r₁ ≠ r₂) :
    freshTwiceRead registry ctx w = some (a, b, ps) := by
  unfold freshTwiceReadIdx at h
  unfold freshTwiceRead
  split at h
  · rename_i hff
    simp only [hff, ↓reduceIte]
    split at h
    · rename_i s n s' m hn hm
      rw [hn, hm]
      simp only
      split at h
      · rename_i a' b' ha hb
        split at h
        · rename_i qs hqs
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          simp only [hne, ↓reduceIte, ha, hb, hqs]
        · exact absurd h (by simp)
      · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **The fresh-name witness with the rules named by their indices in the registry is sound**:
the kernel checks the reading against literals, the two entries of the registry against the
two rules it read (`Eq.refl`), and the two indices as numbers. -/
theorem freshTwiceReadIdx_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (hnd : registry.rules.Nodup)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {w : FreshTwiceWitness} {r₁ r₂ : GLawfulProtocolRule Sig}
    {a b : Sig.GTermPattern} {ps : List (Sig.GTermPattern × Sig.GTermPattern)} {i j : Nat}
    (h : freshTwiceReadIdx registry ctx w = some (r₁, r₂, a, b, ps))
    (h₁ : registry.rules[i]? = some r₁) (h₂ : registry.rules[j]? = some r₂) (hij : i ≠ j)
    (hab : Linked a b ps) {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) : False :=
  freshTwiceRead_sound registry htr hfu
    (freshTwiceRead_of_idx registry h (ne_of_getElem?_of_nodup hnd hij h₁ h₂)) hab henv

/-- **`nodeEq` without comparing rules is `nodeEq`**, where every pair it returns has one rule:
the two lists of rules are one list, which the kernel checks by comparing the terms. -/
theorem checkNodeEqReductionR_eq {T : GTheory Sig} {next : Supply} {ctx : Ctx Sig}
    {s t : TimeMetaId} {cs : List (Supply × Ctx Sig)}
    {rs : List (GLawfulProtocolRule Sig × GLawfulProtocolRule Sig)}
    (h : checkNodeEqReductionR T next ctx s t = some (cs, rs))
    (hrs : rs.map Prod.fst = rs.map Prod.snd) :
    checkNodeEqReduction T next ctx s t = some cs := by
  unfold checkNodeEqReductionR at h
  unfold checkNodeEqReduction
  split at h
  · rename_i hc
    simp only [hc, ↓reduceIte]
    cases hp : nodePairs ctx s t with
    | nil => rw [hp] at h; exact absurd h (by simp)
    | cons q qs =>
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hall : ((q :: qs).all fun p => decide (p.1.rule = p.2.rule)) = true := by
        rw [List.all_eq_true]
        intro p hp
        simp only [List.map_map] at hrs
        simpa using (List.map_inj_left.mp hrs) p hp
      simp only [nodeEqBranches, nodeEqBranchesR, hall, ↓reduceIte]
  · exact absurd h (by simp)

end Tamalean.Metatheory.Refutation.Checker
