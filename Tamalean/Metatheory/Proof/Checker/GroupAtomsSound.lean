module

public import Tamalean.Engine.Proof.Checker.GroupAtoms
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
public import Tamalean.Metatheory.Proof.Constraints.Extending

/-!
# Two atoms of an equation in a group, equal or apart: the proofs

The soundness of `Reduction.splitGroupAtoms` (`splitGroupAtoms_extends`), on every trace and for
every carrier, by excluded middle: under the context's valuations the two atoms have one normal
form, and then the equations of the first case hold (`atomEquations_holds`: an application at a
symbol the carrier normalizes argument-wise has its arguments' normal forms as its own, by the
carrier's `argwise_sound`), or they have two, and the negated equation of the second case holds.
Both cases add constraints to the context and keep its valuations, so they are in the form that
extends the valuation.

Over a carrier without groups the checker refuses the reduction: no group has atoms
(`groupAtomsOf`).  Its cases are pieces of the invariant framework, equations whose pairs come
from the context (`Search.splitGroupAtoms_decomposition`).

The code they are about is in `GroupAtoms.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Two lists that one map sends to one list agree, pair by pair, under the map. -/
private theorem zip_eq_of_map_eq {α β : Type _} {f : α → β} :
    ∀ {as bs : List α}, as.map f = bs.map f → ∀ p ∈ as.zip bs, f p.1 = f p.2
  | [], _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, hp => by simp at hp
  | a :: as, b :: bs, h, p, hp => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1
      · exact zip_eq_of_map_eq h.2 p hp

/-- **The equations of two atoms with one normal form hold**: their own, or those of their
arguments where both are applications of one symbol the carrier normalizes argument-wise. -/
theorem atomEquations_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} (iv : TimeValuation) {u v : Sig.GTermPattern}
    (h : registry.theory.normTerm (u.eval tv) = registry.theory.normTerm (v.eval tv)) :
    ∀ c ∈ atomEquations registry.theory u v, c.holds registry dt tv iv π := by
  have hself : ∀ c ∈ [Constraint.eqTerm u v], c.holds registry dt tv iv π := fun c hc => by
    rw [List.mem_singleton.mp hc]
    exact (eqTerm_holds_iff registry dt tv iv u v).mpr h
  unfold atomEquations
  split
  · rename_i f as g bs
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hf, rfl⟩, -⟩ := hc
      rw [GTermPattern.eval_func, GTermPattern.eval_func, registry.theory.argwise_sound f hf,
        registry.theory.argwise_sound f hf] at h
      injection h with _ hargs
      simp only [List.map_map] at hargs
      intro c hc
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hc
      exact (eqTerm_holds_iff registry dt tv iv a b).mpr (zip_eq_of_map_eq hargs _ hab)
    · exact hself
  · exact hself

/-- **`splitGroupAtoms`, extending the valuation**: excluded middle on the two atoms having one
normal form under the context's valuations; the case that says so holds under them. -/
theorem splitGroupAtoms_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {l r u v : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkSplitGroupAtomsReduction] at hred
  split_ifs at hred
  simp only [Option.some.injEq] at hred
  subst hred
  by_cases huv : registry.theory.normTerm (u.eval tv) = registry.theory.normTerm (v.eval tv)
  · exact ⟨_, List.mem_cons_self, .append hnext henv (atomEquations_holds registry dt iv huv)⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), .cons hnext henv ?_⟩
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using huv

/-- **`splitGroupAtoms` soundness**: a realized context has a realized case
(`splitGroupAtoms_extends`). -/
theorem checkSplitGroupAtomsReduction_sound (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} (ctx : Ctx Sig) (hnext : next.Bounds ctx)
    (l r u v : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    (hred : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (splitGroupAtoms_extends registry hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
