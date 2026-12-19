module

public import Tamalean.Engine.Proof.Checker.SubstituteAt
public import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# Substituting a definition named by its position: the proofs

Where `checkSubstituteAt` returns a term and a case, `checkSubstituteReduction` returns that case
for that term at that position (`checkSubstituteAt_eq`): the constraint the position names is the
equation `checkSubstituteReduction` looks for (`Constraint.isSubstEquation_of_definitionOf?`).
So the reduction is sound as `substitute` is (`checkSubstituteAt_extends`).

`checkSubstituteBelowAt` gives the case `checkSubstituteReduction` gives for a definition below
argument-wise symbols, without asking that the context lack the equation itself; it is sound by
the same argument (`checkSubstituteBelowAt_extends`): the equation it reads is one of the
context's equations split along such symbols (`ctxEqPairs`), which a realization of the context
satisfies.  The code they are about is in `SubstituteAt.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
/-- What `definedAs?` returns is the other side of an equation with `?x` on one side. -/
theorem definedAs?_spec {x : TermMetaId} {l r t : Sig.GTermPattern}
    (h : definedAs? x l r = some t) :
    (l = .metaVar x ∧ r = t) ∨ (l = t ∧ r = .metaVar x) := by
  unfold definedAs? at h
  split at h
  · split at h
    · rename_i hy
      subst hy
      exact .inl ⟨rfl, Option.some.inj h⟩
    · split at h
      · split at h
        · rename_i hz
          subst hz
          exact .inr ⟨Option.some.inj h, rfl⟩
        · cases h
      · cases h
  · split at h
    · split at h
      · rename_i hz
        subst hz
        exact .inr ⟨Option.some.inj h, rfl⟩
      · cases h
    · cases h

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A constraint that defines `?x` as `t` is the equation of `?x` with `t`. -/
theorem Constraint.isSubstEquation_of_definitionOf? {x : TermMetaId} {c : Constraint Sig}
    {t : Sig.GTermPattern} (h : c.definitionOf? x = some t) : isSubstEquation x t c = true := by
  unfold Constraint.definitionOf? at h
  split at h
  · rcases definedAs?_spec h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [isSubstEquation, Constraint.eqTerm]
  · cases h

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The reduction named by position is `substitute` for the term it reads**: where
`checkSubstituteAt` returns the term `t` and the cases `cases`, `checkSubstituteReduction` returns
`cases` for `t` at that position. -/
theorem checkSubstituteAt_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig} {x : TermMetaId} {pos : Nat} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (h : checkSubstituteAt registry next ctx x pos = some (t, cases)) :
    checkSubstituteReduction registry next ctx x t pos = some cases := by
  unfold checkSubstituteAt at h
  split at h
  · rename_i c hc
    split at h
    · rename_i t' ht'
      split at h
      · cases h
      · rename_i hocc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have heq := Constraint.isSubstEquation_of_definitionOf? ht'
        unfold checkSubstituteReduction
        simp only [hocc, hc, Option.any_some, heq, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
    · cases h
  · cases h

/-- **`substitute` named by position, extending the valuation** (`substitute_extends`, through
`checkSubstituteAt_eq`). -/
theorem checkSubstituteAt_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {x : TermMetaId} {pos : Nat}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkSubstituteAt registry next ctx x pos = some (t, cases))
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c :=
  substitute_extends registry hnext (checkSubstituteAt_eq hred) henv

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The equation a constraint of the context gives below argument-wise symbols is one of the
context's equations split along them. -/
theorem Constraint.definitionBelow?_mem {T : GTheory Sig} {x : TermMetaId} {k : Nat}
    {c : Constraint Sig} {t : Sig.GTermPattern} {ctx : Ctx Sig} (hc : c ∈ ctx)
    (h : c.definitionBelow? T x k = some t) :
    (GTermPattern.metaVar x, t) ∈ ctxEqPairs T ctx ∨
      (t, GTermPattern.metaVar x) ∈ ctxEqPairs T ctx := by
  unfold Constraint.definitionBelow? at h
  split at h
  · rename_i a b
    split at h
    · rename_i e he
      have hmem : e ∈ ctxEqPairs T ctx := by
        unfold ctxEqPairs
        exact List.mem_flatMap.mpr ⟨_, hc, List.mem_of_getElem? he⟩
      obtain ⟨e₁, e₂⟩ := e
      rcases definedAs?_spec h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl hmem
      · exact .inr hmem
    · cases h
  · cases h

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **`substitute` for a definition below argument-wise symbols, named by position, extending
the valuation**: the valuations under which the context holds realize the case, whose supply is
at least the context's and bounds it.  The argument of `substitute_extends` for such a
definition; that the context lacks the equation itself is not used. -/
theorem checkSubstituteBelowAt_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {x : TermMetaId} {pos k : Nat}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkSubstituteBelowAt registry next ctx x pos k = some (t, cases))
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkSubstituteBelowAt at hred
  split at hred
  · rename_i c hc
    split at hred
    · rename_i t' ht'
      split at hred
      · cases hred
      · simp only [Option.some.injEq, Prod.mk.injEq] at hred
        obtain ⟨rfl, rfl⟩ := hred
        have hm := Constraint.definitionBelow?_mem (List.mem_of_getElem? hc) ht'
        have hdef : registry.theory.normTerm (t'.eval tv) = registry.theory.normTerm (tv x) := by
          rcases hm with hm | hm
          · exact (ctxEqPairs_sound registry henv _ hm).symm
          · exact ctxEqPairs_sound registry henv _ hm
        have hle := next.le_over [Constraint.eqTerm (.metaVar x) t']
        refine ⟨_, List.mem_singleton_self _, hle.1, hle.2,
          .of_lt (fun c' hc' m hmc => ?_) (fun c' hc' y hy => ?_), tv, iv,
          fun _ _ => rfl, fun _ _ => rfl, fun c' hc' => ?_⟩
        · rw [substituteCase_eq] at hc'
          have hc' := mem_of_mem_dropDefinition hc'
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact Nat.lt_of_lt_of_le
              (le_ctxTermCeil_of_mem (ctx := [Constraint.eqTerm (.metaVar x) t'])
                (List.mem_singleton_self _) (Constraint.mem_termMetas_toNormal _ hmc))
              (Nat.le_max_right _ _)
          · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
            exact (Constraint.mem_termMetas_substituteNormal _ hmc).elim
              (fun h => Nat.lt_of_lt_of_le (hnext.term_lt hc₀ h) hle.1)
              (lt_over_eqTerm next _)
        · rw [substituteCase_eq] at hc'
          have hc' := mem_of_mem_dropDefinition hc'
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · rw [Constraint.timeMetas_toNormal] at hy
            simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas,
              NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
          · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
            exact Nat.lt_of_lt_of_le
              (hnext.slot_lt hc₀ (Constraint.mem_timeMetas_substituteNormal _ hy)) hle.2
        · rw [substituteCase_eq] at hc'
          have hc' := mem_of_mem_dropDefinition hc'
          simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hc'
          rcases List.mem_cons.mp hc' with rfl | hc'
          · exact (Constraint.holds_toNormal registry dt tv iv _).mpr
              ((eqTerm_holds_iff registry dt tv iv _ _).mpr hdef.symm)
          · exact (map_substituteNormal_holds_iff registry dt hdef iv).mpr henv c' hc'
    · cases hred
  · cases hred

end Tamalean.Metatheory.Refutation.Checker
