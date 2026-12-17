module

public import Tamalean.Engine.Proof.Checker.Substitute
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound
import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Normalized.NodeSound
public import Tamalean.Metatheory.Proof.Constraints.Extending
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# Substituting a definition: the proofs

The soundness of `Reduction.substitute`, for every carrier, in the form that extends the valuation
(`substitute_extends`); that a realized context has a realized case follows
(`checkSubstituteReduction_sound`).

Take a valuation under which the metavariable `?x` and the pattern `t` have one value up to the
normalizer: what a context's equation of the two says.  Then the substitution of `t` for `?x`
sends every metavariable to a pattern of its own value, up to the normalizer (`substAt_eval`), and
so a pattern with `?x` replaced keeps its value up to the normalizer (`subst_substAt_eval`, by the
congruence of normalization, `normTerm_eval_congr`).  Every constraint is read up to the
normalizer, so each holds exactly when it does with `?x` replaced
(`Constraint.substitute_holds`):

* a fact, a sort condition, a chain's terms: through that lemma;
* a formula: by the substitution lemma of formulas (`NNFFormula.evalT_subst`), which asks that no
  binder captures the replacement; a formula in which one would is left as it is;
* a node: parameter by parameter, a parameter beyond the instance standing for itself;
* the normal-form condition: when the instance of `t` under normal forms is a normal form
  (`evalNormal_sound`), it is the normal form of `?x`'s value, so the two patterns have one
  instance under the normal forms of the valuation's values; otherwise the constraint is left
  as it is.

The realization keeps its valuations and its provider assignment
(`checkSubstituteReduction_holds`): the case drops nothing but the defining equation, where no other
constraint reads `?x` (`dropDefinition`).  Conversely, a realization of the case realizes the
context once `?x` is given the value of `t`, which does not mention `?x`
(`checkSubstituteReduction_realizes`, `dropDefinition_realizes`): the defining equation then holds,
and no other constraint read `?x` where it went.

The case is not the context with constraints added, so that its supply bounds it is proved of
it (`substitute_bounds`): a constraint with `?x` replaced has the slots it had, and the
metavariables it had or those of `t`, which are the defining equation's.

The code they are about is in `Substitute.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## A pattern with a metavariable replaced by a pattern of its value -/

/-- **The substitution sends every metavariable to a pattern of its own value**, up to the
normalizer, under a valuation that gives `t` the value of `?x`. -/
theorem substAt_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x)) (y : TermMetaId) :
    T.normTerm ((substAt x t y).eval tv) = T.normTerm (tv y) := by
  unfold substAt
  by_cases hy : y = x
  · rw [ite_eq_left hy, hy]
    exact h
  · rw [ite_eq_right hy, GTermPattern.eval_metaVar]

/-- **A pattern with `?x` replaced by `t` keeps its value**, up to the normalizer.  For every
carrier: it rests on the congruence of normalization (`normTerm_eval_congr`). -/
theorem subst_substAt_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (p : Sig.GTermPattern) :
    T.normTerm ((p.subst (substAt x t)).eval tv) = T.normTerm (p.eval tv) := by
  rw [GTermPattern.eval_subst]
  exact normTerm_eval_congr T p fun y _ => substAt_eval T h y

/-- The same, for a sort condition. -/
theorem condition_subst_substAt (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (c : GTermCondition Sig.toGTermSignature) :
    (c.subst (substAt x t)).evalT T tv ↔ c.evalT T tv := by
  cases c with
  | isFresh p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [subst_substAt_eval T h p]
  | isConst p =>
      simp only [GTermCondition.subst, GTermCondition.evalT]
      rw [subst_substAt_eval T h p]

/-! ## A formula -/

/-- **A formula with `?x` replaced by `t` holds exactly when it does**: it is the formula itself
(the defining equation, or one in which a binder would capture the replacement), or its value is
the formula's under the normal forms of the valuation's values (`NNFFormula.evalT_subst`), which
is its value (`NNFFormula.evalT_normalizeTv`). -/
theorem substFormula_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) {tv : Sig.TermValuation}
    {x : TermMetaId} {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (iv : TimeValuation) (φ : NNFFormula Sig) :
    (substFormula x t φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  unfold substFormula
  split
  · exact Iff.rfl
  · split
    · rename_i hcf
      rw [NNFFormula.evalT_subst T dt φ (substAt x t) id tv iv hcf,
        show (fun y => T.normTerm ((substAt x t y).eval tv)) = fun y => T.normTerm (tv y) from
          funext (substAt_eval T h)]
      exact (NNFFormula.evalT_normalizeTv T dt φ tv iv).symm
    · exact Iff.rfl

/-! ## A node -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A parameter of a node with `?x` replaced keeps its value**, up to the normalizer: its
pattern has `?x` replaced, and a parameter beyond the instance stands for itself in both. -/
theorem Node.subst_σ_eval (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x)) (n : Node Sig)
    (m : TermMetaId) :
    T.normTerm (((n.subst (substAt x t)).σ m).eval tv) = T.normTerm ((n.σ m).eval tv) := by
  simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some p => exact subst_substAt_eval T h p

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A node with `?x` replaced in its instance holds exactly when it does**: the step fires the
same rule, and agrees with the two instances at every parameter alike. -/
theorem node_subst_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s (n.subst (substAt x t))).holds registry dt tv iv π ↔
      (Constraint.node s n).holds registry dt tv iv π := by
  simp only [Constraint.holds]
  refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun p _ => ?_
  rw [Node.subst_σ_eval registry.theory h n p]

/-! ## The normal-form condition -/

/-- **The normal-form condition with `?x` replaced by `t`**, when the instance of `t` under
normal forms is a normal form (`evalNormal`): that instance is then the normal form of `?x`'s
value, so the pattern and the pattern with `?x` replaced have one instance under the normal forms
of the valuation's values, which is all the condition reads. -/
theorem irreducible_subst (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (hn : evalNormal T t = true) (p : Sig.GTermPattern) :
    Irreducible T (p.subst (substAt x t)) tv ↔ Irreducible T p tv := by
  have ht : t.eval (normVal T tv) = normVal T tv x := by
    rw [← evalNormal_sound T (fun y => T.normTerm_idempotent (tv y)) t hn, normTerm_eval_normVal]
    exact h
  have hsub : (p.subst (substAt x t)).eval (fun y => T.normTerm (tv y)) =
      p.eval (fun y => T.normTerm (tv y)) := by
    rw [GTermPattern.eval_subst]
    refine GTermPattern.eval_congr p fun y _ => ?_
    unfold substAt
    by_cases hy : y = x
    · rw [ite_eq_left hy, hy]
      exact ht
    · rw [ite_eq_right hy, GTermPattern.eval_metaVar]
  unfold Irreducible
  rw [hsub]

/-- The condition up to the arrangement of AC factors reads the same instance as `irreducible`,
so it is kept by the same substitution (`irreducible_subst`). -/
theorem irreducibleAC_subst (T : GTheory Sig) {tv : Sig.TermValuation} {x : TermMetaId}
    {t : Sig.GTermPattern} (h : T.normTerm (t.eval tv) = T.normTerm (tv x))
    (hn : evalNormal T t = true) (p : Sig.GTermPattern) :
    IrreducibleAC T (p.subst (substAt x t)) tv ↔ IrreducibleAC T p tv := by
  have ht : t.eval (normVal T tv) = normVal T tv x := by
    rw [← evalNormal_sound T (fun y => T.normTerm_idempotent (tv y)) t hn, normTerm_eval_normVal]
    exact h
  have hsub : (p.subst (substAt x t)).eval (fun y => T.normTerm (tv y)) =
      p.eval (fun y => T.normTerm (tv y)) := by
    rw [GTermPattern.eval_subst]
    refine GTermPattern.eval_congr p fun y _ => ?_
    unfold substAt
    by_cases hy : y = x
    · rw [ite_eq_left hy, hy]
      exact ht
    · rw [ite_eq_right hy, GTermPattern.eval_metaVar]
  unfold IrreducibleAC
  rw [hsub]

/-! ## A constraint, and the reduction -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint with `?x` replaced by `t` holds exactly when it does**, under a valuation that
gives `t` the value of `?x` up to the normalizer, with the same valuations and provider
assignment. -/
theorem Constraint.substitute_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (c : Constraint Sig) :
    (c.substitute registry.theory x t).holds registry dt tv iv π ↔
      c.holds registry dt tv iv π := by
  cases c with
  | formula φ | solved φ => exact substFormula_evalT registry.theory dt h iv φ
  | termCondition c => exact condition_subst_substAt registry.theory h c
  | node s n => exact node_subst_holds registry dt h iv s n
  | edge s k u l => exact Iff.rfl
  | chain s k u l => exact Iff.rfl
  | last s => exact Iff.rfl
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · rename_i hn
        exact irreducible_subst registry.theory h hn p
      · exact Iff.rfl
  | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · rename_i hn
        exact irreducibleAC_subst registry.theory h hn p
      · exact Iff.rfl

/-- The defining equation, in either orientation, is left as it is. -/
theorem Constraint.substitute_definition (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    (Constraint.eqTerm (.metaVar x) t).substitute T x t = Constraint.eqTerm (.metaVar x) t ∧
      (Constraint.eqTerm t (.metaVar x)).substitute T x t = Constraint.eqTerm t (.metaVar x) := by
  constructor <;> simp [Constraint.substitute, Constraint.eqTerm, substFormula, definesAt]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## A constraint that does not mention `?x` -/

/-- A substitution that keeps every metavariable of a pattern keeps the pattern. -/
theorem _root_.Tamalean.Spec.GTermPattern.subst_eq_self_of
    {σ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, (∀ m ∈ p.metas, σ m = .metaVar m) → p.subst σ = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; simpa using h m (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func]
      congr 1
      refine (List.map_congr_left fun q hq => ih q hq fun m hm => h m ?_).trans (List.map_id _)
      simp only [GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨q, hq, hm⟩

/-- The same, for an action. -/
theorem _root_.Tamalean.Spec.GActionPattern.subst_eq_self_of
    {σ : TermMetaId → Sig.GTermPattern}
    (A : GActionPattern Sig) (h : ∀ m ∈ A.metas, σ m = .metaVar m) : A.subst σ = A := by
  cases A with
  | Fresh p | K p | KU p => simp only [GAction.subst, GTermPattern.subst_eq_self_of p h]
  | ProtoAction a args =>
      simp only [GAction.subst, GAction.ProtoAction.injEq, true_and]
      refine (List.map_congr_left fun q hq => GTermPattern.subst_eq_self_of q fun m hm =>
        h m ?_).trans (List.map_id _)
      simp only [GAction.metas, List.mem_flatMap]
      exact ⟨q, hq, hm⟩

/-- **A substitution that keeps every metavariable of a formula, and every slot, keeps the
formula**, under every binder. -/
theorem _root_.Tamalean.Engine.NNFFormula.subst_eq_self_of :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      (∀ m ∈ φ.termMetas, σ m = .metaVar m) → (∀ j, ρ j = j) → φ.subst σ ρ = φ
  | .tt, _, _, _, _ | .ff, _, _, _, _ => rfl
  | .atom b a, σ, ρ, h, hρ => by
      have ha : (NNFFormula.atom b a).termMetas = a.toTrace.termMetas := by
        cases b <;> rfl
      rw [ha] at h
      cases a with
      | action A i =>
          simp only [NNFFormula.subst, FormulaAtom.subst, hρ,
            GActionPattern.subst_eq_self_of A (fun m hm => h m hm)]
      | tLt i j | tEq i j => simp only [NNFFormula.subst, FormulaAtom.subst, hρ]
      | mEq l r =>
          have hl : ∀ m ∈ l.metas, σ m = .metaVar m := fun m hm => h m (by
            simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm])
          have hr : ∀ m ∈ r.metas, σ m = .metaVar m := fun m hm => h m (by
            simp [FormulaAtom.toTrace, TraceFormula.termMetas, hm])
          simp only [NNFFormula.subst, FormulaAtom.subst, GTermPattern.subst_eq_self_of l hl,
            GTermPattern.subst_eq_self_of r hr]
  | .and l r, σ, ρ, h, hρ | .or l r, σ, ρ, h, hρ => by
      have hl : ∀ m ∈ l.termMetas, σ m = .metaVar m := fun m hm => h m (by
        simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
          List.mem_append] at hm ⊢
        exact .inl hm)
      have hr : ∀ m ∈ r.termMetas, σ m = .metaVar m := fun m hm => h m (by
        simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
          List.mem_append] at hm ⊢
        exact .inr hm)
      simp only [NNFFormula.subst, l.subst_eq_self_of σ ρ hl hρ, r.subst_eq_self_of σ ρ hr hρ]
  | .allM k y b, σ, ρ, h, hρ | .exM k y b, σ, ρ, h, hρ => by
      have hb : ∀ m ∈ b.termMetas, shadowT σ y m = .metaVar m := by
        intro m hm
        unfold shadowT
        split
        · rename_i hmy; rw [hmy]
        · exact h m hm
      simp only [NNFFormula.subst, b.subst_eq_self_of _ ρ hb hρ]
  | .allT i b, σ, ρ, h, hρ | .exT i b, σ, ρ, h, hρ => by
      have hb : ∀ j, shadowI ρ i j = j := by
        intro j
        unfold shadowI
        split
        · rename_i hji; rw [hji]
        · exact hρ j
      simp only [NNFFormula.subst, b.subst_eq_self_of σ _ h hb]

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint that does not mention `?x` is left as it is by the substitution.** -/
theorem Constraint.substitute_of_not_mentions (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} (h : c.mentions x = false) :
    c.substitute T x t = c := by
  have hs : ∀ {l : List TermMetaId}, l.contains x = false → ∀ m ∈ l,
      substAt x t m = .metaVar m := by
    intro l hl m hm
    unfold substAt
    split
    · rename_i hmx
      subst hmx
      have hc := List.contains_iff_mem.mpr hm
      rw [hl] at hc
      cases hc
    · rfl
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.mentions] at h
      simp only [Constraint.substitute, substFormula]
      split
      · rfl
      · split
        · rw [φ.subst_eq_self_of (substAt x t) id (hs h) fun _ => rfl]
        · rfl
  | termCondition c =>
      simp only [Constraint.mentions] at h
      cases c <;> simp only [Constraint.substitute, GTermCondition.subst,
        GTermPattern.subst_eq_self_of _ (hs h)]
  | node s n =>
      simp only [Constraint.mentions, List.any_eq_false] at h
      simp only [Constraint.substitute, Node.subst]
      congr 1
      cases n
      congr 1
      exact (List.map_congr_left fun p hp => GTermPattern.subst_eq_self_of p
        (hs (by simpa using h p hp))).trans (List.map_id _)
  | edge _ _ _ _ | chain _ _ _ _ | last _ => rfl
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.mentions] at h
      simp only [Constraint.substitute, GTermPattern.subst_eq_self_of p (hs h), ite_self]

/-- **What the substitution reports is the substitution**: the constraint replaced, or left as
it is. -/
theorem Constraint.substitute?_getD (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : (c.substitute? T x t).getD c = c.substitute T x t := by
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.substitute?, Constraint.substitute, substFormula?, substFormula]
      split
      · rfl
      · split <;> rfl
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute?, Constraint.substitute]
      split <;> rfl
  | _ => rfl

theorem Constraint.substitute_of_substitute?_none {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} (h : c.substitute? T x t = none) :
    c.substitute T x t = c := by
  rw [← Constraint.substitute?_getD, h, Option.getD_none]

theorem Constraint.substitute_of_substitute?_some {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c c' : Constraint Sig} (h : c.substitute? T x t = some c') :
    c.substitute T x t = c' := by
  rw [← Constraint.substitute?_getD, h, Option.getD_some]

/-- **A constraint with `?x` replaced by `t`, as the checker writes it, holds exactly when it
does**: the constraint with `?x` replaced does (`Constraint.substitute_holds`), and so does its
normal form (`Constraint.holds_toNormal`), whichever of the two the checker writes. -/
theorem Constraint.substituteNormal_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {tv : Sig.TermValuation} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) (c : Constraint Sig) :
    (c.substituteNormal registry.theory x t).holds registry dt tv iv π ↔
      c.holds registry dt tv iv π := by
  unfold Constraint.substituteNormal
  split
  · exact Iff.rfl
  split
  · exact Iff.rfl
  · rename_i c' hc'
    have hsub := Constraint.substitute_holds (π := π) registry dt h iv c
    rw [Constraint.substitute_of_substitute?_some hc'] at hsub
    split
    · exact hsub
    · exact (Constraint.holds_toNormal registry dt tv iv _).trans hsub

/-- **Over a carrier whose constructors have no equations, a substitution writes the constraint
as `Constraint.substitute` gives it.** -/
theorem Constraint.substituteNormal_of_structural {T : GTheory Sig}
    (h : T.constructorStructural = true) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : c.substituteNormal T x t = c.substitute T x t := by
  unfold Constraint.substituteNormal
  split
  · rename_i hm
    simp only [Bool.not_eq_true'] at hm
    exact (Constraint.substitute_of_not_mentions T hm).symm
  split
  · rename_i hc'
    exact (Constraint.substitute_of_substitute?_none hc').symm
  · rename_i c' hc'
    exact (Constraint.substitute_of_substitute?_some hc').symm

/-- The defining equation, in either orientation, is left as it is, and so not normalized. -/
theorem Constraint.substituteNormal_definition (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) :
    (Constraint.eqTerm (.metaVar x) t).substituteNormal T x t = Constraint.eqTerm (.metaVar x) t ∧
      (Constraint.eqTerm t (.metaVar x)).substituteNormal T x t =
        Constraint.eqTerm t (.metaVar x) := by
  constructor <;>
  · unfold Constraint.substituteNormal
    split
    · rfl
    simp [Constraint.substitute?, Constraint.eqTerm, substFormula?, definesAt]

/-! ## The defining equation dropped -/

/-- **A constraint that does not read `?x` has no `?x` among the metavariables of its meaning**
(`Constraint.termMetas`). -/
theorem Constraint.not_mem_termMetas_of_reads {x : TermMetaId} {c : Constraint Sig}
    (h : c.reads x = false) : x ∉ c.termMetas := by
  cases c with
  | node s n =>
      simp only [Constraint.reads, List.any_eq_false, List.contains_iff_mem] at h
      simp only [Constraint.termMetas, Node.metas, List.mem_flatMap, not_exists, not_and]
      intro m hm hx
      have := h m hm
      simp_all
  | _ => simp_all [Constraint.reads, Constraint.mentions, Constraint.termMetas]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- What the drop keeps is the context's. -/
theorem mem_of_mem_dropDefinition {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig}
    {c : Constraint Sig} (h : c ∈ dropDefinition x t C) : c ∈ C := by
  unfold dropDefinition at h
  split at h
  · exact h
  · exact (List.mem_filter.mp h).1

/-- The drop keeps every constraint but the defining equation. -/
theorem mem_dropDefinition {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig}
    {c : Constraint Sig} (hc : c ∈ C) (hne : isSubstEquation x t c = false) :
    c ∈ dropDefinition x t C := by
  unfold dropDefinition
  split
  · exact hc
  · exact List.mem_filter.mpr ⟨hc, by simp [hne]⟩

/-- **The two outcomes of the drop**: the context as it is, or the context without the defining
equation, where no other constraint has `?x` among the metavariables of its meaning. -/
theorem dropDefinition_cases (x : TermMetaId) (t : Sig.GTermPattern) (C : Ctx Sig) :
    dropDefinition x t C = C ∨
      (dropDefinition x t C = C.filter (fun c => !isSubstEquation x t c) ∧
        ∀ c ∈ C, isSubstEquation x t c = false → x ∉ c.termMetas) := by
  unfold dropDefinition
  split
  · exact .inl rfl
  · rename_i h
    refine .inr ⟨rfl, fun c hc hne => Constraint.not_mem_termMetas_of_reads ?_⟩
    have := (List.any_eq_false.mp (Bool.eq_false_iff.mpr h)) c hc
    simpa [hne] using this

/-- **The defining equation holds once `?x` has the value of `t`**, which does not mention
`?x`. -/
theorem isSubstEquation_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {x : TermMetaId} {t : Sig.GTermPattern} (hx : x ∉ t.metas) {c : Constraint Sig}
    (hc : isSubstEquation x t c = true) (tv : Sig.TermValuation) (iv : TimeValuation) :
    c.holds registry dt (Function.update tv x (t.eval tv)) iv π := by
  have ht : t.eval (Function.update tv x (t.eval tv)) = t.eval tv :=
    GTermPattern.eval_congr t fun m hm =>
      Function.update_of_ne (fun h => hx (by rw [← h]; exact hm)) _ _
  simp only [isSubstEquation, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with rfl | rfl
  · rw [eqTerm_holds_iff, ht]
    simp [GTerm.eval]
  · rw [eqTerm_holds_iff, ht]
    simp [GTerm.eval]

/-- **A realization of what the drop keeps realizes the context, with `?x` given the value of
`t`**: the defining equation then holds (`isSubstEquation_holds`), and every other constraint, which
does not read `?x` where the equation goes, holds as it did.  Where the drop keeps everything, the
valuation stays.  Stated for the constraints that pass a test `Q` that every defining equation
passes, so that it serves for a realization with the last positions aside. -/
theorem dropDefinition_realizes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {x : TermMetaId} {t : Sig.GTermPattern} (hx : x ∉ t.metas) {C : Ctx Sig}
    {Q : Constraint Sig → Prop} {tv : Sig.TermValuation} {iv : TimeValuation}
    (h : ∀ c ∈ dropDefinition x t C, Q c → c.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ c ∈ C, Q c → c.holds registry dt tv' iv π := by
  rcases dropDefinition_cases x t C with he | ⟨he, hrest⟩
  · exact ⟨tv, fun c hc => h c (by rw [he]; exact hc)⟩
  · refine ⟨Function.update tv x (t.eval tv), fun c hc hq => ?_⟩
    cases hs : isSubstEquation x t c
    · refine (Constraint.holds_congr registry dt iv c fun m hm => ?_).mpr
        (h c (mem_dropDefinition hc hs) hq)
      exact Function.update_of_ne (fun h => hrest c hc hs (by rw [← h]; exact hm)) _ _
    · exact isSubstEquation_holds registry dt hx hs tv iv

/-- What the plan's position holds, the context has. -/
theorem any_getElem?_or_any {α : Type _} (l : List α) (p : α → Bool) (i : Nat) :
    ((l[i]?).any p || l.any p) = l.any p := by
  cases h : l[i]? with
  | none => simp
  | some c =>
      cases hp : p c
      · simp [hp]
      · simp only [Option.any_some, hp, Bool.true_or]
        exact (List.any_eq_true.mpr ⟨c, List.mem_of_getElem? h, hp⟩).symm

/-- The equation of `?x` with `t`, in either orientation, mentions `?x`; so a constraint that does
not mention `?x` is not the equation. -/
theorem isSubstEquation_of_not_mentions {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} (h : c.mentions x = false) : isSubstEquation x t c = false := by
  unfold isSubstEquation
  rcases Bool.eq_false_or_eq_true (decide (c = Constraint.eqTerm (.metaVar x) t)) with h1 | h1
  · rw [decide_eq_true_iff.mp h1] at h
    simp [Constraint.eqTerm, Constraint.mentions, NNFFormula.termMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.termMetas, GTerm.metas] at h
  rcases Bool.eq_false_or_eq_true (decide (c = Constraint.eqTerm t (.metaVar x))) with h2 | h2
  · rw [decide_eq_true_iff.mp h2] at h
    simp [Constraint.eqTerm, Constraint.mentions, NNFFormula.termMetas, NNFFormula.toTrace,
      FormulaAtom.toTrace, TraceFormula.termMetas, GTerm.metas] at h
  rw [h1, h2]
  rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint that does not mention `?x` reads it only beyond a node's instance.** -/
theorem Constraint.reads_of_not_mentions {x : TermMetaId} {c : Constraint Sig}
    (h : c.mentions x = false) : c.reads x = c.readsBeyond x := by
  cases c with
  | node s n =>
      simp only [Constraint.mentions, List.any_eq_false, List.contains_iff_mem] at h
      simp only [Constraint.reads, Constraint.readsBeyond]
      refine List.any_congr rfl fun m => ?_
      simp only [Node.σ, List.getD_eq_getElem?_getD]
      by_cases hm : m.val < n.inst.length
      · rw [List.getElem?_eq_getElem hm, Option.getD_some]
        have := h _ (List.getElem_mem hm)
        simp [this, Nat.not_le.mpr hm]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hm), Option.getD_none]
        simp only [GTerm.metas, List.contains_cons, List.contains_nil, Bool.or_false,
          decide_eq_true (Nat.le_of_not_lt hm), Bool.true_and]
  | _ => simp_all [Constraint.reads, Constraint.readsBeyond]

/-- A constraint that does not mention `?x` is left as it is, as the checker writes it. -/
theorem Constraint.substituteNormal_of_not_mentions (T : GTheory Sig) {x : TermMetaId}
    (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.mentions x = false) :
    c.substituteNormal T x t = c := by
  unfold Constraint.substituteNormal
  simp [h]

/-- A constraint that mentions `?x` is substituted as the checker writes it. -/
theorem Constraint.substituteNormal_of_mentions (T : GTheory Sig) {x : TermMetaId}
    (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.mentions x = true) :
    c.substituteNormal T x t = c.substituteMentioned T x t := by
  unfold Constraint.substituteNormal Constraint.substituteMentioned
  simp [h]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The one pass is the substituted context, the same without the defining equation, and the
test of `dropDefinition` on it.** -/
theorem substitutePass_eq (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    ∀ ctx : Ctx Sig, substitutePass T x t ctx =
      (ctx.map (Constraint.substituteNormal T x t),
        (ctx.map (Constraint.substituteNormal T x t)).filter (fun c => !isSubstEquation x t c),
        (ctx.map (Constraint.substituteNormal T x t)).any
          (fun c => !isSubstEquation x t c && c.reads x))
  | [] => rfl
  | c :: cs => by
      rw [substitutePass, substitutePass_eq T x t cs]
      simp only [List.map_cons, List.filter_cons, List.any_cons]
      cases hm : c.mentions x
      · simp only [Bool.false_eq_true, ↓reduceIte,
          Constraint.substituteNormal_of_not_mentions T t hm, isSubstEquation_of_not_mentions hm,
          Constraint.reads_of_not_mentions hm, Bool.not_false, Bool.true_and]
      · simp only [↓reduceIte, Constraint.substituteNormal_of_mentions T t hm]
        cases isSubstEquation x t (c.substituteMentioned T x t) <;> simp

/-- **The case the checker evaluates is the context, `?x` replaced, without the defining equation
where nothing else reads `?x`** (`dropDefinition`), computed in one pass (`substitutePass`). -/
theorem substituteCase_eq (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (F ctx : Ctx Sig) :
    substituteCase T x t F ctx =
      dropDefinition x t (F ++ ctx.map (Constraint.substituteNormal T x t)) := by
  unfold substituteCase dropDefinition
  rw [substitutePass_eq]
  simp only [List.any_append, List.filter_append]

/-- **The reduction as it reads the whole context**: the position the plan names is only where the
checker looks first. -/
theorem checkSubstituteReduction_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat} :
    checkSubstituteReduction registry next ctx x t pos =
      if t.metas.contains x then none
      else if ctx.any (isSubstEquation x t) then
        some [(next, dropDefinition x t (ctx.map (Constraint.substituteNormal registry.theory x t)))]
      else if ctx.any (hasSubstEquationBelow registry.theory x t) then
        some [((next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
            (ctx.map (Constraint.substituteNormal registry.theory x t))).1,
          dropDefinition x t (next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
            (ctx.map (Constraint.substituteNormal registry.theory x t))).2)]
      else none := by
  unfold checkSubstituteReduction
  simp only [any_getElem?_or_any, substituteCase_eq, Supply.case, List.nil_append]

/-- **The position changes nothing but the time the check takes**: whatever position the plan
names, the reduction gives the same case, or none. -/
theorem checkSubstituteReduction_pos {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} (pos pos' : Nat) :
    checkSubstituteReduction registry next ctx x t pos =
      checkSubstituteReduction registry next ctx x t pos' := by
  rw [checkSubstituteReduction_eq, checkSubstituteReduction_eq]

/-- **The two shapes of the reduction's case**: for an equation the context records, the context
with `?x` replaced by `t` in every constraint, in normal form where it changes
(`Constraint.substituteNormal`, which leaves the defining equation as it is); for an equation the
context has below argument-wise symbols (`ctxEqPairs`), the same behind the equation of `?x` with
`t`.  Either without the defining equation where nothing else reads `?x` (`dropDefinition`). -/
theorem checkSubstituteReduction_cases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    {cases : List (Supply × Ctx Sig)}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases) :
    (cases = [(next,
          dropDefinition x t (ctx.map (Constraint.substituteNormal registry.theory x t)))] ∧
        (Constraint.eqTerm (.metaVar x) t ∈ ctx ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx)) ∨
      (cases = [((next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
            (ctx.map (Constraint.substituteNormal registry.theory x t))).1,
          dropDefinition x t (next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
            (ctx.map (Constraint.substituteNormal registry.theory x t))).2)] ∧
        ((GTermPattern.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
          (t, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx)) := by
  rw [checkSubstituteReduction_eq] at hred
  split_ifs at hred with hocc hdirect hbelow
  · simp only [Option.some.injEq] at hred
    obtain ⟨c, hc, heq⟩ := List.any_eq_true.mp hdirect
    simp only [isSubstEquation, Bool.or_eq_true, decide_eq_true_eq] at heq
    refine .inl ⟨hred.symm, ?_⟩
    rcases heq with rfl | rfl
    · exact .inl hc
    · exact .inr hc
  · simp only [Option.some.injEq] at hred
    obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp hbelow
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hb
    simp only [Bool.or_eq_true, decide_eq_true_eq] at heq
    have he' : e ∈ ctxEqPairs registry.theory ctx := by
      unfold ctxEqPairs at he ⊢
      simp only [List.mem_flatMap, List.mem_singleton] at he ⊢
      obtain ⟨c', rfl, he⟩ := he
      exact ⟨c', hc, he⟩
    refine .inr ⟨hred.symm, ?_⟩
    rcases heq with rfl | rfl
    · exact .inl he'
    · exact .inr he'

/-- **The reduction applies where the context has the equation**, recorded or below
argument-wise symbols, and `?x` does not occur in `t`: whatever position the plan names. -/
theorem checkSubstituteReduction_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    (hx : t.metas.contains x = false)
    (hdef : Constraint.eqTerm (.metaVar x) t ∈ ctx ∨ Constraint.eqTerm t (.metaVar x) ∈ ctx ∨
      (GTermPattern.metaVar x, t) ∈ ctxEqPairs registry.theory ctx ∨
        (t, GTermPattern.metaVar x) ∈ ctxEqPairs registry.theory ctx) :
    (checkSubstituteReduction registry next ctx x t pos).isSome = true := by
  rw [checkSubstituteReduction_eq]
  simp only [hx, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1 h2 <;> try rfl
  exfalso
  have hpair : ∀ e ∈ ctxEqPairs registry.theory ctx,
      (decide (e = (.metaVar x, t)) || decide (e = (t, .metaVar x))) = true →
        ctx.any (hasSubstEquationBelow registry.theory x t) = true := by
    intro e he hp
    unfold ctxEqPairs at he
    obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp he
    refine List.any_eq_true.mpr ⟨c, hc, List.any_eq_true.mpr ⟨e, ?_, hp⟩⟩
    unfold ctxEqPairs
    simpa using hec
  rcases hdef with h | h | h | h
  · exact h1 (List.any_eq_true.mpr ⟨_, h, by simp [isSubstEquation]⟩)
  · exact h1 (List.any_eq_true.mpr ⟨_, h, by simp [isSubstEquation]⟩)
  · exact h2 (hpair _ h (by simp))
  · exact h2 (hpair _ h (by simp))

/-- **Under a valuation of the defining equation, the context with `?x` replaced holds exactly
when the context does**, as the checker writes it (`Constraint.substituteNormal_holds`). -/
theorem map_substituteNormal_holds_iff (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x))
    (iv : TimeValuation) :
    (∀ c ∈ ctx.map (Constraint.substituteNormal registry.theory x t),
        c.holds registry dt tv iv π) ↔ ∀ c ∈ ctx, c.holds registry dt tv iv π := by
  constructor
  · intro hall c hc
    exact (Constraint.substituteNormal_holds registry dt h iv c).mp
      (hall _ (List.mem_map_of_mem hc))
  · intro hall c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact (Constraint.substituteNormal_holds registry dt h iv c0).mpr (hall c0 hc0)

/-- **A realization of the context realizes the case of `substitute x t`**, under the same
valuations and provider assignment: the context with `?x` replaced says what the context says
under a valuation of the defining equation, and the drop only forgets. -/
theorem checkSubstituteReduction_holds (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)} {pos : Nat}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hall : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c', cases = [c'] ∧ ∀ c ∈ c'.2, c.holds registry dt tv iv π := by
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
  · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
      rcases hm with hm | hm
      · exact ((eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ hm)).symm
      · exact (eqTerm_holds_iff registry dt tv iv _ _).mp (hall _ hm)
    exact ⟨_, rfl, fun c hc =>
      (map_substituteNormal_holds_iff registry dt hdef iv).mpr hall c
        (mem_of_mem_dropDefinition hc)⟩
  · have hdef : registry.theory.normTerm (t.eval tv) = registry.theory.normTerm (tv x) := by
      rcases hm with hm | hm
      · exact (ctxEqPairs_sound registry hall _ hm).symm
      · exact ctxEqPairs_sound registry hall _ hm
    refine ⟨_, rfl, fun c hc => ?_⟩
    have hc := mem_of_mem_dropDefinition hc
    simp only [Supply.case, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact (Constraint.holds_toNormal registry dt tv iv _).mpr
        ((eqTerm_holds_iff registry dt tv iv _ _).mpr hdef.symm)
    · exact (map_substituteNormal_holds_iff registry dt hdef iv).mpr hall c hc

/-- **A realization of the case of `substitute x t` realizes the context**, with the same time
valuation and provider assignment, and the term valuation changed where the case dropped the
defining equation: `?x` gets the value of `t` (`dropDefinition_realizes`), under which the
equation holds and the context with `?x` replaced says what the context says. -/
theorem checkSubstituteReduction_realizes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)} {pos : Nat}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases)
    {c' : Supply × Ctx Sig} (hc' : c' ∈ cases) {tv : Sig.TermValuation} {iv : TimeValuation}
    (hall : ∀ c ∈ c'.2, c.holds registry dt tv iv π) :
    ∃ tv' : Sig.TermValuation, ∀ c ∈ ctx, c.holds registry dt tv' iv π := by
  have hx : x ∉ t.metas := by
    intro hm
    rw [checkSubstituteReduction_eq] at hred
    simp only [List.contains_iff_mem.mpr hm, ↓reduceIte] at hred
    cases hred
  have hself := Constraint.substituteNormal_definition registry.theory x t
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, -⟩
  · rw [List.mem_singleton.mp hc'] at hall
    obtain ⟨tv', h'⟩ := dropDefinition_realizes (Q := fun _ => True) registry dt hx
      (fun c hc _ => hall c hc)
    have hdef : registry.theory.normTerm (t.eval tv') = registry.theory.normTerm (tv' x) := by
      rcases hm with hm | hm
      · have := h' _ (List.mem_map_of_mem hm) trivial
        rw [hself.1] at this
        exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
      · have := h' _ (List.mem_map_of_mem hm) trivial
        rw [hself.2] at this
        exact (eqTerm_holds_iff registry dt tv' iv _ _).mp this
    exact ⟨tv', (map_substituteNormal_holds_iff registry dt hdef iv).mp fun c hc => h' c hc trivial⟩
  · rw [List.mem_singleton.mp hc'] at hall
    obtain ⟨tv', h'⟩ := dropDefinition_realizes (Q := fun _ => True) registry dt hx
      (fun c hc _ => hall c hc)
    simp only [Supply.case, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] at h'
    have hdef : registry.theory.normTerm (t.eval tv') = registry.theory.normTerm (tv' x) := by
      have := h' _ List.mem_cons_self trivial
      rw [Constraint.holds_toNormal] at this
      exact ((eqTerm_holds_iff registry dt tv' iv _ _).mp this).symm
    exact ⟨tv', (map_substituteNormal_holds_iff registry dt hdef iv).mp fun c hc =>
      h' c (List.mem_cons_of_mem _ hc) trivial⟩

/-! ## The names of the case -/

/-- A metavariable of a substituted formula is one of the substitute of a metavariable of the
formula, or one of the formula that a binder shadows. -/
theorem formula_mem_termMetas_subst {m : TermMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      m ∈ (φ.subst σ ρ).termMetas → ∃ y ∈ φ.termMetas, m ∈ (σ y).metas ∨ m = y
  | .tt, _, _, h | .ff, _, _, h => by
      simp [NNFFormula.subst, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas] at h
  | .atom b a, σ, ρ, h => by
      have hatom : m ∈ (a.subst σ ρ).toTrace.termMetas →
          ∃ y ∈ a.toTrace.termMetas, m ∈ (σ y).metas := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst] at h ⊢
            exact GActionPattern.mem_metas_subst_of σ A h
        | tLt i j | tEq i j =>
            simp [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.termMetas] at h
        | mEq p q =>
            simp only [FormulaAtom.toTrace, TraceFormula.termMetas, FormulaAtom.subst,
              List.mem_append] at h ⊢
            rcases h with h | h
            · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ p h
              exact ⟨y, .inl hy, hm⟩
            · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ q h
              exact ⟨y, .inr hy, hm⟩
      obtain ⟨y, hy, hm⟩ := hatom (by
        cases b <;>
          simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
            NNFFormula.subst] using h)
      exact ⟨y, by
        cases b <;>
          simpa [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas] using hy,
        .inl hm⟩
  | .and l r, σ, ρ, h | .or l r, σ, ρ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      rcases h with h | h
      · obtain ⟨y, hy, hm⟩ := formula_mem_termMetas_subst l σ ρ h
        exact ⟨y, .inl hy, hm⟩
      · obtain ⟨y, hy, hm⟩ := formula_mem_termMetas_subst r σ ρ h
        exact ⟨y, .inr hy, hm⟩
  | .allM s x b, σ, ρ, h | .exM s x b, σ, ρ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      obtain ⟨y, hy, hm⟩ := formula_mem_termMetas_subst b (shadowT σ x) ρ h
      refine ⟨y, hy, ?_⟩
      unfold shadowT at hm
      split at hm
      · rename_i hyx
        subst hyx
        exact .inr (by rcases hm with hm | hm <;> simpa using hm)
      · exact hm
  | .allT i b, σ, ρ, h | .exT i b, σ, ρ, h => by
      simp only [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_termMetas_subst b σ (shadowI ρ i) h

/-- A slot of a substituted formula is the renaming of a slot of the formula, or one of the
formula that a binder shadows. -/
theorem formula_mem_timeMetas_subst {y : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId),
      y ∈ (φ.subst σ ρ).timeMetas → ∃ z ∈ φ.timeMetas, y = ρ z ∨ y = z
  | .tt, _, _, h | .ff, _, _, h => by
      simp [NNFFormula.subst, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas] at h
  | .atom b a, σ, ρ, h => by
      have hatom : y ∈ (a.subst σ ρ).toTrace.timeMetas →
          ∃ z ∈ a.toTrace.timeMetas, y = ρ z := by
        intro h
        cases a with
        | action A i =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_singleton] at h ⊢
            exact ⟨i, rfl, h⟩
        | tLt i j | tEq i j =>
            simp only [FormulaAtom.toTrace, TraceFormula.timeMetas, FormulaAtom.subst,
              List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h
            · exact ⟨i, .inl rfl, h⟩
            · exact ⟨j, .inr rfl, h⟩
        | mEq p q => simp [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.timeMetas] at h
      obtain ⟨z, hz, hy⟩ := hatom (by
        cases b <;>
          simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
            NNFFormula.subst] using h)
      exact ⟨z, by
        cases b <;>
          simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using hz,
        .inl hy⟩
  | .and l r, σ, ρ, h | .or l r, σ, ρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        List.mem_append, NNFFormula.subst] at h ⊢
      rcases h with h | h
      · obtain ⟨z, hz, hy⟩ := formula_mem_timeMetas_subst l σ ρ h
        exact ⟨z, .inl hz, hy⟩
      · obtain ⟨z, hz, hy⟩ := formula_mem_timeMetas_subst r σ ρ h
        exact ⟨z, .inr hz, hy⟩
  | .allM s x b, σ, ρ, h | .exM s x b, σ, ρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      exact formula_mem_timeMetas_subst b (shadowT σ x) ρ h
  | .allT i b, σ, ρ, h | .exT i b, σ, ρ, h => by
      simp only [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
        NNFFormula.subst] at h ⊢
      obtain ⟨z, hz, hy⟩ := formula_mem_timeMetas_subst b σ (shadowI ρ i) h
      refine ⟨z, hz, ?_⟩
      unfold shadowI at hy
      split at hy
      · rename_i hzi
        subst hzi
        exact .inr (by rcases hy with hy | hy <;> exact hy)
      · exact hy

/-- A metavariable of what `substAt x t` gives for `y` is one of `t`, or `y`. -/
theorem mem_metas_substAt {x y m : TermMetaId} {t : Sig.GTermPattern}
    (h : m ∈ (substAt x t y).metas) : m ∈ t.metas ∨ m = y := by
  unfold substAt at h
  split at h
  · exact .inl h
  · exact .inr (by simpa using h)

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A metavariable of a constraint with `?x` replaced is one of the constraint, or one of
`t`.** -/
theorem Constraint.mem_termMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {m : TermMetaId}
    (hm : m ∈ (c.substitute T x t).termMetas) : m ∈ c.termMetas ∨ m ∈ t.metas := by
  -- a metavariable of a substituted pattern, from one of the pattern's
  have key : ∀ {ms : List TermMetaId}, (∃ y ∈ ms, m ∈ (substAt x t y).metas) →
      m ∈ ms ∨ m ∈ t.metas := by
    rintro ms ⟨y, hy, hmy⟩
    rcases mem_metas_substAt hmy with h | rfl
    · exact .inr h
    · exact .inl hy
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.substitute, Constraint.termMetas, substFormula] at hm ⊢
      split_ifs at hm
      · exact .inl hm
      · obtain ⟨y, hy, hmy | rfl⟩ := formula_mem_termMetas_subst φ _ id hm
        · exact key ⟨y, hy, hmy⟩
        · exact .inl hy
      · exact .inl hm
  | termCondition cond =>
      simp only [Constraint.substitute, Constraint.termMetas] at hm ⊢
      exact key (GTermCondition.mem_metas_subst_of _ cond hm)
  | node s n =>
      simp only [Constraint.substitute, Constraint.termMetas, Node.metas, List.mem_flatMap]
        at hm ⊢
      obtain ⟨p, hp, hmp⟩ := hm
      simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map] at hmp ⊢
      cases h : n.inst[p.val]? with
      | none =>
          rw [h] at hmp
          exact .inl ⟨p, hp, by simpa [h] using hmp⟩
      | some q =>
          rw [h] at hmp
          refine (key (GTermPattern.mem_metas_subst_of _ q (by simpa using hmp))).imp_left
            fun hq => ⟨p, hp, by simpa [h] using hq⟩
  | edge s k u l | chain s k u l | last s =>
      simp [Constraint.substitute, Constraint.termMetas] at hm
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute] at hm
      split at hm
      · simp only [Constraint.termMetas] at hm ⊢
        exact key (GTermPattern.mem_metas_subst_of _ p hm)
      · exact .inl hm

/-- **A slot of a constraint with `?x` replaced is one of the constraint.** -/
theorem Constraint.mem_timeMetas_substitute (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {y : TimeMetaId}
    (hy : y ∈ (c.substitute T x t).timeMetas) : y ∈ c.timeMetas := by
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.substitute, Constraint.timeMetas, substFormula] at hy ⊢
      split_ifs at hy
      · exact hy
      · obtain ⟨z, hz, rfl | rfl⟩ := formula_mem_timeMetas_subst φ _ id hy <;> exact hz
      · exact hy
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute] at hy
      split at hy <;> exact hy
  | termCondition _
  | node _ _ | edge _ _ _ _ | chain _ _ _ _ | last _ => exact hy

/-- A metavariable of a constraint with `?x` replaced, as the checker writes it, is one of the
constraint or of `t`. -/
theorem Constraint.mem_termMetas_substituteNormal (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {m : TermMetaId}
    (hm : m ∈ (c.substituteNormal T x t).termMetas) : m ∈ c.termMetas ∨ m ∈ t.metas := by
  unfold Constraint.substituteNormal at hm
  split at hm
  · exact .inl hm
  split at hm
  · exact .inl hm
  · rename_i c' hc'
    rw [← Constraint.substitute_of_substitute?_some hc'] at hm
    split at hm
    · exact Constraint.mem_termMetas_substitute T hm
    · exact Constraint.mem_termMetas_substitute T (Constraint.mem_termMetas_toNormal T hm)

/-- A slot of a constraint with `?x` replaced, as the checker writes it, is one of the
constraint. -/
theorem Constraint.mem_timeMetas_substituteNormal (T : GTheory Sig) {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} {y : TimeMetaId}
    (hy : y ∈ (c.substituteNormal T x t).timeMetas) : y ∈ c.timeMetas := by
  unfold Constraint.substituteNormal at hy
  split at hy
  · exact hy
  split at hy
  · exact hy
  · rename_i c' hc'
    rw [← Constraint.substitute_of_substitute?_some hc'] at hy
    split at hy
    · exact Constraint.mem_timeMetas_substitute T hy
    · rw [Constraint.timeMetas_toNormal] at hy
      exact Constraint.mem_timeMetas_substitute T hy

/-- **A constraint that loses `?x` when it is replaced changes as the checker writes it**, over
every carrier: what the checker writes names no metavariable the substitution does not
(`Constraint.mem_termMetas_toNormal`). -/
theorem Constraint.substituteNormal_ne {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} (hx : x ∈ c.termMetas)
    (hgone : x ∉ (c.substitute T x t).termMetas) : c.substituteNormal T x t ≠ c := by
  have hne : c.substitute T x t ≠ c := fun h => hgone (by rw [h]; exact hx)
  intro h
  unfold Constraint.substituteNormal at h
  split at h
  · rename_i hm
    exact hne (Constraint.substitute_of_not_mentions T (by simpa using hm))
  split at h
  · rename_i hn
    exact hne (Constraint.substitute_of_substitute?_none hn)
  · rename_i c' hc'
    rw [← Constraint.substitute_of_substitute?_some hc'] at h
    split at h
    · exact hne h
    · exact hgone (Constraint.mem_termMetas_toNormal T (by rw [h]; exact hx))

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A metavariable of a pattern is below a supply raised above an equation of the pattern. -/
theorem lt_over_eqTerm (next : Supply) (a : Sig.GTermPattern) {t : Sig.GTermPattern}
    {m : TermMetaId} (hm : m ∈ t.metas) :
    m.val < (next.over [Constraint.eqTerm a t]).term :=
  Nat.lt_of_lt_of_le
    (le_ctxTermCeil_of_mem (ctx := [Constraint.eqTerm a t]) (List.mem_singleton_self _) (by
      simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.termMetas, hm]))
    (Nat.le_max_right _ _)

/-- **The case of `substitute` has a supply at least the context's, which bounds it**: a
constraint with `?x` replaced has the slots it had, and the metavariables it had or those of
`t`, which are those of the defining equation: one of the context, or the one the case states in
front, above which its supply is raised. -/
theorem substitute_bounds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    (hnext : next.Bounds ctx) {x : TermMetaId} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    {pos : Nat}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases) :
    ∀ c ∈ cases, next.term ≤ c.1.term ∧ next.slot ≤ c.1.slot ∧ c.1.Bounds c.2 := by
  intro c hc
  rcases checkSubstituteReduction_cases hred with ⟨rfl, hm⟩ | ⟨rfl, -⟩
  · -- an equation the context records: the metavariables of `t` are the context's
    rw [List.mem_singleton] at hc
    subst hc
    have ht : ∀ m ∈ t.metas, m.val < next.term := fun m hmt => by
      rcases hm with hm | hm <;>
        exact hnext.term_lt hm (by
          simp [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas,
            NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas, hmt])
    refine ⟨Nat.le_refl _, Nat.le_refl _, .of_lt (fun c' hc' m hmc => ?_) fun c' hc' y hy => ?_⟩
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (mem_of_mem_dropDefinition hc')
      exact (Constraint.mem_termMetas_substituteNormal _ hmc).elim (hnext.term_lt hc₀) (ht m)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp (mem_of_mem_dropDefinition hc')
      exact hnext.slot_lt hc₀ (Constraint.mem_timeMetas_substituteNormal _ hy)
  · -- an equation the case states in front: its supply is raised above the equation's names
    rw [List.mem_singleton] at hc
    subst hc
    have hle := next.le_over [Constraint.eqTerm (.metaVar x) t]
    simp only [Supply.case, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    refine ⟨hle.1, hle.2, .of_lt (fun c' hc' m hmc => ?_) fun c' hc' y hy => ?_⟩
    · rcases List.mem_cons.mp (mem_of_mem_dropDefinition hc') with rfl | hc'
      · exact Nat.lt_of_lt_of_le
          (le_ctxTermCeil_of_mem (ctx := [Constraint.eqTerm (.metaVar x) t])
            (List.mem_singleton_self _) (Constraint.mem_termMetas_toNormal _ hmc))
          (Nat.le_max_right _ _)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
        exact (Constraint.mem_termMetas_substituteNormal _ hmc).elim
          (fun h => Nat.lt_of_lt_of_le (hnext.term_lt hc₀ h) hle.1)
          (lt_over_eqTerm next _)
    · rcases List.mem_cons.mp (mem_of_mem_dropDefinition hc') with rfl | hc'
      · rw [Constraint.timeMetas_toNormal] at hy
        simp [Constraint.eqTerm, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
          FormulaAtom.toTrace, TraceFormula.timeMetas] at hy
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc'
        exact Nat.lt_of_lt_of_le
          (hnext.slot_lt hc₀ (Constraint.mem_timeMetas_substituteNormal _ hy)) hle.2

/-- **`substitute`, extending the valuation**: the valuations under which the context holds
realize its one case, with the same provider assignment (`checkSubstituteReduction_holds`), and the case's supply is at least the context's and bounds it
(`substitute_bounds`). -/
theorem substitute_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx) {x : TermMetaId}
    {t : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    {pos : Nat}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  obtain ⟨c, rfl, hc⟩ := checkSubstituteReduction_holds (π := π) (dt := dt) registry hred henv
  obtain ⟨hT, hS, hb⟩ := substitute_bounds hnext hred c (List.mem_singleton_self _)
  exact ⟨c, List.mem_singleton_self _, hT, hS, hb, tv, iv, fun _ _ => rfl, fun _ _ => rfl, hc⟩

/-- **`substitute` soundness**: a realized context has a realized case
(`substitute_extends`). -/
theorem checkSubstituteReduction_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {next : Supply} (ctx : Ctx Sig) (hnext : next.Bounds ctx) (x : TermMetaId)
    (t : Sig.GTermPattern) (cases : List (Supply × Ctx Sig))
    {pos : Nat}
    (hred : checkSubstituteReduction registry next ctx x t pos = some cases)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CtxRealized registry dt c.2 :=
  realized_of_caseExtends hπ (substitute_extends registry hnext hred henv)

end Tamalean.Metatheory.Refutation.Checker
