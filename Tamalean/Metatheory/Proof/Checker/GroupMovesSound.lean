module

public import Tamalean.Engine.Proof.Checker.GroupMoves
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Checker.SolveForSound
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Theory.GroupsSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Constraints.SortedClashSound

/-!
# The naming of a sorted group term, and linear moves in a group: the proofs

The soundness of `Reduction.nameTerm`, `Reduction.changeVar` and `Reduction.root`, each in the
form that extends the valuation, as `solveFor`'s (`solveFor_extends`).

* **The naming** (`nameTerm_extends`): the valuation is extended at the new `?k` by the normal
  form of the term, which then has the sort the context gives the term (`sortOn_evalT`).
* **The change of variables** (`changeVar_extends`): the valuation is extended at the new `?k`
  by the normal form of `?x · s⁻¹`; then `?k · s` has the normal form of `(?x · s⁻¹) · s`, which
  is `?x`'s by the group's law (`SymbolGroup.Law.cancel`).
* **The root** (`root_extends`): the equation makes `l · r⁻¹` the unit, so `(a · b⁻¹)ᵍ` is the
  unit, so `a · b⁻¹` is, by torsion-freeness, and `a = b`.  Back, `a = b` makes `a · b⁻¹` the
  unit and every power of it (`SymbolGroup.Law.pow_unit`), so `l = r`: the case says what the
  context says (`checkRootReduction_iff`).
* **The cancellation** (`cancel_extends`): the equation makes `c·a` and `c·b` equal, and `c` is
  not the zero where the context holds (`neverZero_sound`), so `a = b` by the ring's
  cancellation; back, `a = b` makes `c·a` and `c·b` equal by congruence
  (`checkCancelReduction_iff`).

The code they are about is in `GroupMoves.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The valuation extended at the supply's next metavariable agrees with it below the supply. -/
theorem set_next_term_agree (next : Supply) (tv : Sig.TermValuation) (v : Sig.GTerm) :
    ∀ m : TermMetaId, m.val < next.term → TermValuation.set tv ⟨next.term⟩ v m = tv m := by
  intro m hm
  have hmk : m ≠ ⟨next.term⟩ := fun h => by
    rw [h] at hm
    exact Nat.lt_irrefl _ hm
  simp [TermValuation.set, hmk]

/-- **`nameTerm`, extending the valuation**: at the new `?k`, the normal form of the term. -/
theorem nameTerm_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {c : GTermCondition Sig.toGTermSignature} {cases : List (Supply × Ctx Sig)}
    (hred : checkNameTermReduction registry next ctx c = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CaseExtends registry dt π next tv iv d := by
  simp only [checkNameTermReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  subst hred
  simp only [Bool.and_eq_true] at h
  have hc : Constraint.termCondition c ∈ ctx := List.contains_iff_mem.mp h.1
  set T := registry.theory
  set v := T.normTerm ((condPattern c).eval tv)
  set tv' := TermValuation.set tv ⟨next.term⟩ v
  have ht : (condPattern c).eval tv' = (condPattern c).eval tv :=
    GTermPattern.eval_congr _ fun m hm =>
      set_next_term_agree next tv v m (hnext.term_lt hc (by
        cases c <;> simpa [Constraint.termMetas, GTermCondition.metas, condPattern] using hm))
  have hk : T.normTerm ((GTermPattern.metaVar ⟨next.term⟩ : Sig.GTermPattern).eval tv') = v := by
    simp [tv', TermValuation.set, v, T.normTerm_idempotent]
  have hctx : ∀ d ∈ ctx, d.holds registry dt tv' iv π := fun d hd =>
    holds_of_agree hnext (set_next_term_agree next tv v) (fun _ _ => rfl) hd (henv d hd)
  refine ⟨_, List.mem_singleton_self _,
    .append_agree (hnext.of_subset fun _ h => (List.mem_filter.mp h).1)
      (fun d hd => henv d (List.mem_filter.mp hd).1) (set_next_term_agree next tv v)
      (fun _ _ => rfl) fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact (sortOn_evalT T c (by rw [hk, ht])).mpr (hctx _ hc)
  · rw [eqTerm_holds_iff, hk, ht]

/-- **`changeVar`, extending the valuation**: at the new `?k`, the normal form of `?x · s⁻¹`. -/
theorem changeVar_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {x : TermMetaId} {f : Sig.FunSym}
    {s : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hred : checkChangeVarReduction registry next ctx x f s = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkChangeVarReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  subst hred
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨hxk, hsk⟩, hG⟩ := h
  have hsk : (⟨next.term⟩ : TermMetaId) ∉ s.metas := by simpa using hsk
  obtain ⟨G, hG, hop⟩ := List.any_eq_true.mp hG
  have hop : G.op = f := by simpa using hop
  have hlaw := (registry.theory.groups_sound G hG).1
  set T := registry.theory
  set v := T.normTerm (G.mulT (tv x) (G.invT (s.eval tv)))
  have hs : s.eval (TermValuation.set tv ⟨next.term⟩ v) = s.eval tv :=
    GTermPattern.eval_congr s fun m hm => by
      have hmk : m ≠ ⟨next.term⟩ := fun h => hsk (h ▸ hm)
      simp [TermValuation.set, hmk]
  refine ⟨_, List.mem_singleton_self _,
    .cons_agree hnext henv (set_next_term_agree next tv v) (fun _ _ => rfl) ?_⟩
  rw [eqTerm_holds_iff]
  simp only [GTerm.eval, GTerm.evalList, hs, TermValuation.set, hxk, ite_false,
    ite_true]
  rw [← hlaw.cancel (tv x) (s.eval tv), ← hop]
  exact T.normFunc_congr _ _ _ (by simp [v, T.normTerm_idempotent, SymbolGroup.mulT])

/-- **What the root checks**: an equation the context has, a positive power, and one normal form
of `l · r⁻¹` and `(a · b⁻¹)ᵍ` under every valuation, in a torsion-free group the carrier has the
law for. -/
theorem checkRootReduction_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {l r a b : Sig.GTermPattern} {g : Nat} {cases : List (Supply × Ctx Sig)}
    (hred : checkRootReduction registry next ctx l r a b g = some cases) :
    cases = [next.case registry.theory [Constraint.eqTerm a b]
        (ctx.filter (fun c => !isEquationOf l r c))] ∧
      (∃ c ∈ ctx, isEquationOf l r c = true) ∧ ∃ n, g = n + 1 ∧
      ∃ G ∈ registry.theory.groups, registry.theory.torsionFree G = true ∧
        ∀ tv : Sig.TermValuation,
          registry.theory.normTerm (G.mulT (l.eval tv) (G.invT (r.eval tv))) =
            registry.theory.normTerm (G.powT (G.mulT (a.eval tv) (G.invT (b.eval tv))) g) := by
  simp only [checkRootReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hg, heq⟩, hG⟩ := h
  refine ⟨hred.symm, List.any_eq_true.mp heq, g - 1, by omega, ?_⟩
  obtain ⟨G, hG, hc⟩ := List.any_eq_true.mp hG
  simp only [Bool.and_eq_true] at hc
  refine ⟨G, hG, hc.1, fun tv => ?_⟩
  have := openEq_sound registry.theory hc.2 tv
  rwa [SymbolGroup.divP_eval, SymbolGroup.powP_eval, SymbolGroup.divP_eval] at this

/-- **The case of `root l r a b g` says what the context says**: a valuation realizes it exactly
when it realizes the context, with the same provider assignment. -/
theorem checkRootReduction_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {l r a b : Sig.GTermPattern} {g : Nat}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkRootReduction registry next ctx l r a b g = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ c', cases = [c'] ∧
      ((∀ c ∈ c'.2, c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π) := by
  obtain ⟨rfl, ⟨c₀, hc₀, he₀⟩, n, rfl, G, hG, htf, hcmp⟩ := checkRootReduction_cases hred
  have hlaw := (registry.theory.groups_sound G hG).1
  have htf := registry.theory.torsionFree_sound G hG htf
  have hc : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  -- the root and the equation, each from the other
  have hroot : registry.theory.normTerm (l.eval tv) = registry.theory.normTerm (r.eval tv) ↔
      registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv) := by
    constructor
    · intro h
      exact hlaw.eq_of_div_eq_unit hc (htf n _ ((hcmp tv).symm.trans (hlaw.div_eq_unit hc h)))
    · intro h
      exact hlaw.eq_of_div_eq_unit hc
        ((hcmp tv).trans (hlaw.pow_unit hc (hlaw.div_eq_unit hc h) (n + 1)))
  refine ⟨_, rfl, fun hall c hc' => ?_, fun hall c hc' => ?_⟩
  · have hab := (eqTerm_holds_iff registry dt tv iv _ _).mp
      ((Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self))
    by_cases he : isEquationOf l r c = true
    · exact (isEquationOf_holds registry dt iv he).mpr (hroot.mpr hab)
    · exact hall c (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hc', by simpa using he⟩))
  · rcases List.mem_cons.mp hc' with rfl | hc'
    · exact (Constraint.holds_toNormal registry dt tv iv _).mpr
        ((eqTerm_holds_iff registry dt tv iv _ _).mpr
          (hroot.mp ((isEquationOf_holds registry dt iv he₀).mp (hall c₀ hc₀))))
    · exact hall c (List.mem_filter.mp hc').1

/-- **`root`, extending the valuation**: its one case holds under the context's valuations
(`checkRootReduction_iff`), and the rest of the case is constraints of the context. -/
theorem root_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {l r a b : Sig.GTermPattern}
    {g : Nat} {cases : List (Supply × Ctx Sig)}
    (hred : checkRootReduction registry next ctx l r a b g = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨c', hcases, hiff⟩ := checkRootReduction_iff (π := π) (dt := dt) registry hred tv iv
  have hc' := (checkRootReduction_cases hred).1.symm.trans hcases
  rw [List.cons.injEq] at hc'
  obtain ⟨rfl, -⟩ := hc'
  have hall := hiff.mpr henv
  exact ⟨_, hcases ▸ List.mem_singleton_self _,
    .of_agree (new := [Constraint.eqTerm a b])
      (hnext.of_subset fun _ hc => (List.mem_filter.mp hc).1)
      ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self)
        · exact hall y (List.mem_cons_of_mem _ hy)⟩⟩

/-- **A factor the check finds never zero is not the zero**, under a valuation that realizes the
context: a name is its own normal form, a sorted metavariable's value normalizes to a name
(`atomMetas_sound`), and an application whose head the carrier keeps normalizes to one of that
head (`headKept_sound`). -/
theorem neverZero_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    {R : SymbolRing Sig.toGTermSignature} {c : Sig.GTermPattern}
    (h : neverZero registry.theory ctx R c = true)
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    registry.theory.normTerm (c.eval tv) ≠ .func R.zero [] := by
  cases c with
  | fresh n => simp [registry.theory.atomsFixed.1]
  | const s => simp [registry.theory.atomsFixed.2]
  | metaVar m =>
      exact (atomMetas_sound registry henv m (by simpa [neverZero] using h)).not_func
  | func f args =>
      simp only [neverZero, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨bs, hbs⟩ := headKept_sound _ tv h.1
      rw [hbs]
      intro he
      cases he
      exact h.2 rfl

/-- **What the cancellation checks**: an equation the context has, and a ring the carrier has
cancellation for, in which `c` is never zero and `l` and `c·a`, and `r` and `c·b`, have one
normal form under every valuation. -/
theorem checkCancelReduction_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig} {l r c a b : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkCancelReduction registry next ctx l r c a b = some cases) :
    cases = [next.case registry.theory [Constraint.eqTerm a b]
        (ctx.filter (fun d => !isEquationOf l r d))] ∧
      (∃ d ∈ ctx, isEquationOf l r d = true) ∧
      ∃ R ∈ registry.theory.rings, neverZero registry.theory ctx R c = true ∧
        ∀ tv : Sig.TermValuation,
          registry.theory.normTerm (l.eval tv) =
            registry.theory.normTerm (.func R.mul [c.eval tv, a.eval tv]) ∧
          registry.theory.normTerm (r.eval tv) =
            registry.theory.normTerm (.func R.mul [c.eval tv, b.eval tv]) := by
  simp only [checkCancelReduction] at hred
  split_ifs at hred with h
  simp only [Option.some.injEq] at hred
  simp only [Bool.and_eq_true] at h
  obtain ⟨heq, hR⟩ := h
  refine ⟨hred.symm, List.any_eq_true.mp heq, ?_⟩
  obtain ⟨R, hR, hc⟩ := List.any_eq_true.mp hR
  simp only [Bool.and_eq_true] at hc
  exact ⟨R, hR, hc.1.1, fun tv =>
    ⟨openEq_sound registry.theory hc.1.2 tv, openEq_sound registry.theory hc.2 tv⟩⟩

/-- **The case of `cancel l r c a b` says what the context says**: a valuation realizes it
exactly when it realizes the context, with the same provider assignment. -/
theorem checkCancelReduction_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {l r c a b : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkCancelReduction registry next ctx l r c a b = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∃ c', cases = [c'] ∧
      ((∀ d ∈ c'.2, d.holds registry dt tv iv π) ↔ ∀ d ∈ ctx, d.holds registry dt tv iv π) := by
  obtain ⟨rfl, ⟨d₀, hd₀, he₀⟩, R, hR, hnz, hcmp⟩ := checkCancelReduction_cases hred
  have hlaw := registry.theory.rings_sound R hR
  set T := registry.theory
  -- the equation back from `a = b`, by congruence
  have hback : T.normTerm (a.eval tv) = T.normTerm (b.eval tv) →
      T.normTerm (l.eval tv) = T.normTerm (r.eval tv) := fun h =>
    (hcmp tv).1.trans ((T.normFunc_congr _ _ _ (by simp [h])).trans (hcmp tv).2.symm)
  refine ⟨_, rfl, fun hall d hd => ?_, fun hall d hd => ?_⟩
  · have hab := (eqTerm_holds_iff registry dt tv iv _ _).mp
      ((Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self))
    by_cases he : isEquationOf l r d = true
    · exact (isEquationOf_holds registry dt iv he).mpr (hback hab)
    · exact hall d (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hd, by simpa using he⟩))
  · rcases List.mem_cons.mp hd with rfl | hd
    · have hlr := (isEquationOf_holds registry dt iv he₀).mp (hall d₀ hd₀)
      exact (Constraint.holds_toNormal registry dt tv iv _).mpr
        ((eqTerm_holds_iff registry dt tv iv _ _).mpr
          (hlaw.cancel _ _ _ (neverZero_sound registry hnz hall)
            ((hcmp tv).1.symm.trans (hlr.trans (hcmp tv).2))))
    · exact hall d (List.mem_filter.mp hd).1

/-- **`cancel`, extending the valuation**: its one case holds under the context's valuations
(`checkCancelReduction_iff`), and the rest of the case is constraints of the context. -/
theorem cancel_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {l r c a b : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkCancelReduction registry next ctx l r c a b = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ d ∈ ctx, d.holds registry dt tv iv π) :
    ∃ d ∈ cases, CaseExtends registry dt π next tv iv d := by
  obtain ⟨c', hcases, hiff⟩ := checkCancelReduction_iff (π := π) (dt := dt) registry hred tv iv
  have hc' := (checkCancelReduction_cases hred).1.symm.trans hcases
  rw [List.cons.injEq] at hc'
  obtain ⟨rfl, -⟩ := hc'
  have hall := hiff.mpr henv
  exact ⟨_, hcases ▸ List.mem_singleton_self _,
    .of_agree (new := [Constraint.eqTerm a b])
      (hnext.of_subset fun _ hc => (List.mem_filter.mp hc).1)
      ⟨tv, iv, fun _ _ => rfl, fun _ _ => rfl, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact (Constraint.holds_toNormal registry dt tv iv _).mp (hall _ List.mem_cons_self)
        · exact hall y (List.mem_cons_of_mem _ hy)⟩⟩

end Tamalean.Metatheory.Refutation.Checker
