module

public import Tamalean.Engine.Proof.Checker.NodeBinding
public import Tamalean.Metatheory.Normalized.NodeSound
public import Tamalean.Metatheory.Proof.Matching.UnifySound
public import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Unifying a new node with its goal: the proofs

The soundness of `unifyTerm` (`NodeBinding.lean`), for every carrier, in two parts.

**The unification loses no case and finds only what holds** (`unifyTerm_sound`, and
`unifyFact_sound`, `unifyAction_sound`).  Take a valuation `ρ` of the rule's parameters, the
step's, and a valuation `v` of the goal's metavariables, under which the rule's pattern and the
goal have one value up to the normalizer.  Then the unification does not fail, and what it finds
holds (`Unified.Holds`): each parameter it bound has, under `ρ`, the value of its pattern under
`v`, and each equation it kept holds, its left side under `ρ` and its right side under `v`, all
up to the normalizer.  The three kinds of step need:

* *binding*: nothing.  The equation of the parameter with the pattern is the hypothesis; a
  parameter with a sort that faces an application keeps that equation instead, which holds for
  the same reason;
* *decomposition*: that the carrier normalizes argument-wise at the symbol
  (`GTheory.splitsPair_sound`), so that two equal normal forms have equal arguments;
* *clash*: the theory's own test (`GTheory.clashTerm_sound`), on two patterns of the goal that
  one parameter's value equals.

**The binding lemma** (`Unified.subst_term`).  Under the valuation that extends `v` by `ρ` at
the renamed parameters (`freshVal`), a pattern of the rule in which each parameter is replaced by
what it is bound to, or renamed, has the value it has under `ρ`, up to the normalizer.  This is
where a bound parameter is substituted away: it rests on the congruence of normalization alone
(`normTerm_eval_congr`), so it holds for the free carrier, the destructor carriers and the
carriers of Diffie-Hellman, xor and multisets alike.  The node's instance, its side conditions,
its actions and the equations kept (`Unified.equations_holds`) are read through it.

The code they are about is in `NodeBinding.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Where an equation splits, the carrier normalizes argument-wise.** -/
theorem GTheory.splitsAt_sound (T : GTheory Sig) {f : Sig.FunSym} (h : T.splitsAt f = true)
    (args : List Sig.GTerm) :
    T.normTerm (.func f args) = .func f (args.map T.normTerm) := by
  simp only [GTheory.splitsAt, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨hcs, hf⟩
  · exact T.argwise_sound f h args
  · exact (T.constructorStructural_sound hcs).2.2 f hf args

/-- **Where an equation of two applications splits, the carrier normalizes both argument-wise.** -/
theorem GTheory.splitsPair_sound (T : GTheory Sig) {f : Sig.FunSym} {xs ys : List Sig.GTerm}
    (h : T.splitsPair f xs.length ys.length = true) :
    T.normTerm (.func f xs) = .func f (xs.map T.normTerm) ∧
      T.normTerm (.func f ys) = .func f (ys.map T.normTerm) := by
  simp only [GTheory.splitsPair, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hx, hy⟩
  · exact ⟨T.splitsAt_sound h xs, T.splitsAt_sound h ys⟩
  · exact ⟨T.splitsArgs_sound hx, T.splitsArgs_sound hy⟩

end Tamalean.Engine

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **What a unification found holds** under the valuation `ρ` of the rule's parameters and the
valuation `v` of the goal's metavariables: each parameter bound has under `ρ` the value of its
pattern under `v`, and each equation kept holds, its left side under `ρ` and its right side under
`v`, up to the normalizer. -/
def Unified.Holds (T : GTheory Sig) (ρ v : Sig.TermValuation) (u : Unified Sig) : Prop :=
  (∀ x q, u.1.lookup x = some q → T.normTerm (ρ x) = T.normTerm (q.eval v)) ∧
    ∀ e ∈ u.2, T.normTerm (e.1.eval ρ) = T.normTerm (e.2.eval v)

/-- Nothing found holds. -/
theorem Unified.holds_nil (T : GTheory Sig) (ρ v : Sig.TermValuation) :
    Unified.Holds T ρ v (([], []) : Unified Sig) :=
  ⟨fun _ _ h => by simp [Bindings.lookup] at h, fun _ h => by simp at h⟩

/-- What holds, holds with one more equation that does. -/
theorem Unified.Holds.keep {T : GTheory Sig} {ρ v : Sig.TermValuation} {u : Unified Sig}
    (hu : u.Holds T ρ v) {l r : Sig.GTermPattern}
    (h : T.normTerm (l.eval ρ) = T.normTerm (r.eval v)) :
    Unified.Holds T ρ v (u.1, (l, r) :: u.2) :=
  ⟨hu.1, fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact hu.2 e he⟩

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

mutual

/-- **`unifyTerm` loses no case and finds only what holds**: a pattern of the rule and a pattern
of the goal with one value up to the normalizer, the first under `ρ` and the second under `v`,
unify, and what the unification finds holds under `ρ` and `v` when what it started from does. -/
theorem unifyTerm_sound (T : GTheory Sig) (sorted : List TermMetaId)
    (ρ v : Sig.TermValuation) :
    ∀ (l r : Sig.GTermPattern) (u : Unified Sig), u.Holds T ρ v →
      T.normTerm (l.eval ρ) = T.normTerm (r.eval v) →
      ∃ u', unifyTerm T sorted l r u = some u' ∧ u'.Holds T ρ v
  | .metaVar x, q, u, hu, h => by
      rw [GTermPattern.eval_metaVar] at h
      cases hl : u.1.lookup x with
      | none =>
          by_cases hs : (sorted.contains x && isApplication q) = true
          · exact ⟨(u.1, (.metaVar x, q) :: u.2), by simp only [unifyTerm, hl, hs, ↓reduceIte],
              hu.keep (by rw [GTermPattern.eval_metaVar]; exact h)⟩
          · rw [Bool.not_eq_true] at hs
            refine ⟨((x, q) :: u.1, u.2),
              by simp only [unifyTerm, hl, hs, Bool.false_eq_true, ↓reduceIte],
              fun y q' hy => ?_, hu.2⟩
            rw [Bindings.lookup_cons] at hy
            split at hy
            · rename_i hxy
              cases hy
              rw [← hxy]
              exact h
            · exact hu.1 y q' hy
      | some old =>
          have hold := hu.1 x old hl
          by_cases he : old = q
          · exact ⟨u, by simp only [unifyTerm, hl, he, ↓reduceIte], hu⟩
          · have hno : T.clashTerm old q = false := by
              by_contra hcl
              simp only [Bool.not_eq_false] at hcl
              exact T.clashTerm_sound hcl v v (hold.symm.trans h)
            exact ⟨(u.1, (.metaVar x, q) :: u.2),
              by simp only [unifyTerm, hl, he, hno, ↓reduceIte, Bool.false_eq_true],
              hu.keep (by rw [GTermPattern.eval_metaVar]; exact h)⟩
  | .fresh n, .fresh m, u, hu, h => by
      by_cases he : n = m
      · exact ⟨u, by simp only [unifyTerm, he, ↓reduceIte], hu⟩
      · exact ⟨_, by simp only [unifyTerm, he, ↓reduceIte], hu.keep h⟩
  | .const c, .const d, u, hu, h => by
      by_cases he : c = d
      · exact ⟨u, by simp only [unifyTerm, he, ↓reduceIte], hu⟩
      · exact ⟨_, by simp only [unifyTerm, he, ↓reduceIte], hu.keep h⟩
  | .func f xs, .func g ys, u, hu, h => by
      by_cases hc : f = g ∧ T.splitsPair f xs.length ys.length = true
      · obtain ⟨rfl, hs⟩ := hc
        have hs' : T.splitsPair f (xs.map (·.eval ρ)).length (ys.map (·.eval v)).length = true := by
          simpa only [List.length_map] using hs
        have hargs : xs.map (fun p => T.normTerm (p.eval ρ)) =
            ys.map (fun q => T.normTerm (q.eval v)) := by
          rw [GTermPattern.eval_func, GTermPattern.eval_func, (T.splitsPair_sound hs').1,
            (T.splitsPair_sound hs').2] at h
          simpa [List.map_map, Function.comp_def] using (GTerm.func.inj h).2
        obtain ⟨u', hu', hh⟩ := unifyTermList_sound T sorted ρ v xs ys u hu hargs
        exact ⟨u', by simp only [unifyTerm, hs, and_self, ↓reduceIte, hu'], hh⟩
      · exact ⟨_, by simp only [unifyTerm, hc, ↓reduceIte], hu.keep h⟩
  | .fresh n, .metaVar y, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .fresh n, .const d, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .fresh n, .func g ys, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .const c, .metaVar y, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .const c, .fresh m, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .const c, .func g ys, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .func f xs, .metaVar y, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .func f xs, .fresh m, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩
  | .func f xs, .const d, u, hu, h => ⟨_, by simp only [unifyTerm], hu.keep h⟩

/-- `unifyTerm_sound`, argument by argument: two lists of patterns with the same values, in
order. -/
theorem unifyTermList_sound (T : GTheory Sig) (sorted : List TermMetaId)
    (ρ v : Sig.TermValuation) :
    ∀ (xs ys : List Sig.GTermPattern) (u : Unified Sig), u.Holds T ρ v →
      xs.map (fun p => T.normTerm (p.eval ρ)) = ys.map (fun q => T.normTerm (q.eval v)) →
      ∃ u', unifyTermList T sorted xs ys u = some u' ∧ u'.Holds T ρ v
  | [], [], u, hu, _ => ⟨u, by simp only [unifyTermList], hu⟩
  | x :: xs, y :: ys, u, hu, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨u₁, hu₁, hh₁⟩ := unifyTerm_sound T sorted ρ v x y u hu h.1
      obtain ⟨u₂, hu₂, hh₂⟩ := unifyTermList_sound T sorted ρ v xs ys u₁ hh₁ h.2
      exact ⟨u₂, by simp only [unifyTermList, hu₁, Option.bind_some, hu₂], hh₂⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

end

/-- **`unifyFact` loses no case and finds only what holds**: a fact pattern of the rule and a
fact of the goal with one value, the first under `ρ` and the second under `v`, unify, and what
the unification finds holds under `ρ` and `v`. -/
theorem unifyFact_sound (T : GTheory Sig) (sorted : List TermMetaId)
    {ρ v : Sig.TermValuation} {fp F : GFactPattern Sig} (h : fp.evalT T ρ = F.evalT T v) :
    ∃ u, unifyFact T sorted fp F = some u ∧ u.Holds T ρ v := by
  unfold GFactPattern.evalT at h
  rw [T.normFact_eq, T.normFact_eq] at h
  cases fp <;> cases F <;> simp only [GFact.eval, GFact.mapTerms] at h
  all_goals try exact False.elim (GFact.noConfusion rfl rfl (heq_of_eq h))
  case ProtoFact.ProtoFact s as t bs =>
    injection h with hst hargs
    subst hst
    simp only [List.map_map, Function.comp_def] at hargs
    obtain ⟨u, hu, hh⟩ :=
      unifyTermList_sound T sorted ρ v as bs _ (Unified.holds_nil T ρ v) hargs
    exact ⟨u, by simp only [unifyFact, ↓reduceIte, hu], hh⟩
  all_goals
    injection h with h
    exact unifyTerm_sound T sorted ρ v _ _ _ (Unified.holds_nil T ρ v) h

/-- **`unifyAction` loses no case and finds only what holds** (`unifyFact_sound`, for
actions). -/
theorem unifyAction_sound (T : GTheory Sig) (sorted : List TermMetaId)
    {ρ v : Sig.TermValuation} {ap A : GActionPattern Sig} (h : ap.evalT T ρ = A.evalT T v) :
    ∃ u, unifyAction T sorted ap A = some u ∧ u.Holds T ρ v := by
  unfold GActionPattern.evalT at h
  rw [T.normAction_eq, T.normAction_eq] at h
  cases ap <;> cases A <;> simp only [GAction.eval, GAction.mapTerms] at h
  all_goals try exact False.elim (GAction.noConfusion rfl rfl (heq_of_eq h))
  case ProtoAction.ProtoAction s as t bs =>
    injection h with hst hargs
    subst hst
    simp only [List.map_map, Function.comp_def] at hargs
    obtain ⟨u, hu, hh⟩ :=
      unifyTermList_sound T sorted ρ v as bs _ (Unified.holds_nil T ρ v) hargs
    exact ⟨u, by simp only [unifyAction, ↓reduceIte, hu], hh⟩
  all_goals
    injection h with h
    exact unifyTerm_sound T sorted ρ v _ _ _ (Unified.holds_nil T ρ v) h

/-! ## The binding lemma -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A parameter, replaced by what it is bound to or renamed above `off`, has the step's
value**, up to the normalizer, under the valuation that extends `v` by `ρ` at the renamed
parameters. -/
theorem Unified.subst_eval (T : GTheory Sig) {ρ v : Sig.TermValuation} {u : Unified Sig}
    {off : Nat} (hu : u.Holds T ρ (freshVal off v ρ)) (x : TermMetaId) :
    T.normTerm ((u.1.toSubstOffset off x).eval (freshVal off v ρ)) = T.normTerm (ρ x) := by
  cases hl : u.1.lookup x with
  | some q =>
      have h1 : u.1.toSubstOffset off x = q := by simp [Bindings.toSubstOffset, hl]
      rw [h1]
      exact (hu.1 x q hl).symm
  | none =>
      have h1 : u.1.toSubstOffset off x = .metaVar ⟨x.val + off⟩ := by
        simp [Bindings.toSubstOffset, hl]
      rw [h1, GTermPattern.eval_metaVar, freshVal_offset]

/-- **The binding lemma**: a pattern of the rule, with each parameter replaced by what it is
bound to or renamed above `off`, has under the extended valuation the value it has under `ρ`, up
to the normalizer.  For every carrier: it rests on the congruence of normalization
(`normTerm_eval_congr`). -/
theorem Unified.subst_term (T : GTheory Sig) {ρ v : Sig.TermValuation} {u : Unified Sig}
    {off : Nat} (hu : u.Holds T ρ (freshVal off v ρ)) (p : Sig.GTermPattern) :
    T.normTerm ((p.subst (u.1.toSubstOffset off)).eval (freshVal off v ρ)) =
      T.normTerm (p.eval ρ) := by
  rw [GTermPattern.eval_subst]
  exact normTerm_eval_congr T p fun x _ => Unified.subst_eval T hu x

/-- **The equations a unification leaves hold** under the extended valuation. -/
theorem Unified.equations_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ρ v : Sig.TermValuation} {iv : TimeValuation} {u : Unified Sig} {off : Nat}
    (hu : u.Holds registry.theory ρ (freshVal off v ρ)) :
    ∀ c ∈ u.equations off, c.holds registry dt (freshVal off v ρ) iv π := by
  intro c hc
  simp only [Unified.equations, List.mem_filterMap, List.mem_reverse] at hc
  obtain ⟨e, he, hce⟩ := hc
  split at hce
  · cases hce
  · cases hce
    simp only [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    exact (Unified.subst_term registry.theory hu e.1).trans (hu.2 e he)

/-- The equations a unification leaves name no time point. -/
theorem Unified.equations_timeMetas {u : Unified Sig} {off : Nat} {c : Constraint Sig}
    (hc : c ∈ u.equations off) : c.timeMetas = [] := by
  simp only [Unified.equations, List.mem_filterMap, List.mem_reverse] at hc
  obtain ⟨e, -, hce⟩ := hc
  split at hce
  · cases hce
  · cases hce
    simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.timeMetas]

end Tamalean.Engine.Refutation.Checker
