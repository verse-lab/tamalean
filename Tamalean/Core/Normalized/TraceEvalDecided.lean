module

import Tamalean.Core.Normalized.ConstraintEvalSound
public import Tamalean.Core.Normalized.TraceEvalSound
public import Tamalean.Engine.Normalized.ConstraintEval

/-!
# The formulas the witness evaluator decides

The witness evaluator (`TraceEval.evalG`) decides a quantifier from its guards and leaves it
undecided without them.  A formula every quantifier of which has its guards, positive ones for an
existential (`posGuards`, `posTimeGuards`) and negative ones for a universal (`negGuards`,
`negTimeGuards`), is one it decides, under any valuations (`evalG_isSome`): its connectives and
atoms are decided directly, and a quantifier over finitely many candidates, each decided.  These
guards read the formula alone, so the condition does too (`TraceEval.decidesB`).

So such a formula that holds on a trace is one the evaluator finds true there (`evalG_of_evalT`),
and one the constraint evaluator finds true too (`Witness.formulaB_of_evalT`), as is a statement
that no step lies between two slots, which it decides by its shape.
-/

@[expose] public section

namespace Tamalean.Core.TraceEval

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **Every quantifier of the formula has the guards the evaluator reads its candidates from**:
positive ones for an existential, negative ones for a universal. -/
def decidesB (T : GTheory Sig) : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => decidesB T a && decidesB T b
  | .exM _ x b => (posGuards T x [] b).isSome && decidesB T b
  | .allM _ x b => (negGuards T x [] b).isSome && decidesB T b
  | .exT i b => (posTimeGuards i [] b).isSome && decidesB T b
  | .allT i b => (negTimeGuards i [] b).isSome && decidesB T b

theorem andOpt_isSome {x y : Option Bool} (hx : x.isSome = true) (hy : y.isSome = true) :
    (andOpt x y).isSome = true := by
  rcases x with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;> simp_all [andOpt]

theorem orOpt_isSome {x y : Option Bool} (hx : x.isSome = true) (hy : y.isSome = true) :
    (orOpt x y).isSome = true := by
  rcases x with _ | ⟨_ | _⟩ <;> rcases y with _ | ⟨_ | _⟩ <;> simp_all [orOpt]

theorem anyOpt_isSome : ∀ {rs : List (Option Bool)}, (∀ r ∈ rs, r.isSome = true) →
    (anyOpt rs).isSome = true
  | [], _ => rfl
  | r :: _, h => orOpt_isSome (h r List.mem_cons_self)
      (anyOpt_isSome fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

theorem allOpt_isSome : ∀ {rs : List (Option Bool)}, (∀ r ∈ rs, r.isSome = true) →
    (allOpt rs).isSome = true
  | [], _ => rfl
  | r :: _, h => andOpt_isSome (h r List.mem_cons_self)
      (allOpt_isSome fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))

/-- **The evaluator decides a formula every quantifier of which has its guards**, under any
valuations. -/
theorem evalG_isSome (T : GTheory Sig) (L : Labels Sig) :
    ∀ (φ : NNFFormula Sig), decidesB T φ = true → ∀ tv iv,
      (evalG T L φ tv iv).isSome = true
  | .tt, _, _, _ => rfl
  | .ff, _, _, _ => rfl
  | .atom _ _, _, _, _ => rfl
  | .and a b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true] at h
      exact andOpt_isSome (evalG_isSome T L a h.1 tv iv) (evalG_isSome T L b h.2 tv iv)
  | .or a b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true] at h
      exact orOpt_isSome (evalG_isSome T L a h.1 tv iv) (evalG_isSome T L b h.2 tv iv)
  | .exM s x b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨gs, hg⟩, hb⟩ := h
      simp only [evalG, hg]
      refine anyOpt_isSome fun r hr => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
      split
      · exact evalG_isSome T L b hb _ iv
      · rfl
  | .allM s x b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨gs, hg⟩, hb⟩ := h
      simp only [evalG, hg]
      refine allOpt_isSome fun r hr => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hr
      split
      · exact evalG_isSome T L b hb _ iv
      · rfl
  | .exT i b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨gs, hg⟩, hb⟩ := h
      simp only [evalG, hg]
      refine anyOpt_isSome fun r hr => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
      exact evalG_isSome T L b hb tv _
  | .allT i b, h, tv, iv => by
      simp only [decidesB, Bool.and_eq_true, Option.isSome_iff_exists] at h
      obtain ⟨⟨gs, hg⟩, hb⟩ := h
      simp only [evalG, hg]
      refine allOpt_isSome fun r hr => ?_
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
      exact evalG_isSome T L b hb tv _

/-- **A formula the evaluator decides, and that holds on a trace, it finds true there.** -/
theorem evalG_of_evalT {T : GTheory Sig} {dt : GDetailedTrace Sig} {φ : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} (hd : decidesB T φ = true)
    (h : φ.evalT T dt tv iv) : evalG T (labelsOf dt) φ tv iv = some true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (evalG_isSome T (labelsOf dt) φ hd tv iv)
  rw [hb, (evalG_sound T dt φ tv iv b hb).mp h]

end Tamalean.Core.TraceEval

namespace Tamalean.Core.Witness

open Tamalean.Core TraceEval

variable {Sig : GProtocolSignature}

/-- **A statement that no step lies between two slots holds only where the second is at most one
after the first.** -/
theorem le_of_evalT_adjacentSlots {T : GTheory Sig} {dt : GDetailedTrace Sig}
    {φ : NNFFormula Sig} {a b : TimeMetaId} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : adjacentSlots? φ = some (a, b)) (hφ : φ.evalT T dt tv iv) : iv b ≤ iv a + 1 := by
  obtain ⟨k, rfl, ha, hb⟩ := adjacentSlots?_eq_some h
  have := hφ (iv a + 1)
  simp only [NNFFormula.evalT, FormulaAtom.evalT, TimeValuation.set, ha, hb, ↓reduceIte] at this
  omega

/-- **A formula that holds on a trace is one the constraint evaluator finds true there**, where
the witness evaluator decides it, or it is a statement that no step lies between two slots. -/
theorem formulaB_of_evalT {T : GTheory Sig} {dt : GDetailedTrace Sig} {φ : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hd : decidesB T φ = true ∨ (adjacentSlots? φ).isSome = true) (h : φ.evalT T dt tv iv) :
    formulaB T (labelsOf dt) tv iv φ = true := by
  unfold formulaB
  split
  · rename_i a b hadj
    exact decide_eq_true (le_of_evalT_adjacentSlots hadj h)
  · rename_i hadj
    rcases hd with hd | hd
    · rw [evalG_of_evalT hd h]
    · simp [hadj] at hd

end Tamalean.Core.Witness
