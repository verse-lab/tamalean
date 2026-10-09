import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Core.Normalized.DeconChain
import Tamalean.Core.Normalized.TraceFormula

/-!
# What a constraint means on a trace

The meaning of a refutation constraint on a trace (`Constraint.holds`) and of a context
(`CtxRealized`, a trace realizes a context), with their congruence lemmas.  A chain constraint
means a chain of deconstruction steps of the trace (`DeconChain`, in `DeconChain.lean`).  A node
means that the step at its slot fires its rule with a valuation that agrees with its instance,
up to the normalizer; what follows from that is in `NodeSound.lean`.  The normal-form condition
on a pattern (`Constraint.irreducible`) means that its instance under the normal forms of the
valuation's values is a normal form (`Irreducible`).  The code they are about is
in `ConstraintLanguage.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The normal-form condition** on `p` under `tv` (`Constraint.irreducible`): the instance of
`p` under the valuation of the normal forms of `tv`'s values is a normal form of `T`.  It reads
`tv` only through those normal forms (`Irreducible.congr_norm`), like every other constraint. -/
def Irreducible (T : GTheory Sig) (p : Sig.GTermPattern) (tv : Sig.TermValuation) : Prop :=
  T.normTerm (p.eval fun x => T.normTerm (tv x)) = p.eval fun x => T.normTerm (tv x)

/-- The normal-form condition depends on the valuation only through the normal forms of the
values of `p`'s metavariables. -/
theorem Irreducible.congr_norm (T : GTheory Sig) {tv₁ tv₂ : Sig.TermValuation}
    (p : Sig.GTermPattern) (h : ∀ id ∈ p.metas, T.normTerm (tv₁ id) = T.normTerm (tv₂ id)) :
    Irreducible T p tv₁ ↔ Irreducible T p tv₂ := by
  unfold Irreducible
  rw [GTermPattern.eval_congr p (tv₁ := fun x => T.normTerm (tv₁ x))
    (tv₂ := fun x => T.normTerm (tv₂ x)) h]

namespace Constraint

variable {Sig : GProtocolSignature}

/-- The proposition denoted by a constraint under one shared term/time valuation. -/
def holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    Constraint Sig → Prop
  | .formula phi => phi.evalT registry.theory dt tv iv
  | .frPremise n slot =>
      ∃ h : iv slot < dt.length,
        (GFactPattern.Fr n).evalT registry.theory tv ∈
          filterLinear (dt[iv slot]'h).premise
  | .factInState F slot =>
      ∃ s, GSteps registry initialState (dt.take (iv slot)) s ∧
        F.evalT registry.theory tv ∈ s
  | .premiseAt F slot =>
      ∃ h : iv slot < dt.length,
        F.evalT registry.theory tv ∈ (dt[iv slot]'h).premise
  | .termCondition c => c.evalT registry.theory tv
  | .ruleAt rule slot =>
      ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = rule
  | .conclusionAt F slot =>
      ∃ h : iv slot < dt.length,
        F.evalT registry.theory tv ∈ (dt[iv slot]'h).conclusion
  | .kdChain t c u s =>
      ∃ k, DeconChain dt (iv c) (t.evalT registry.theory tv) k (u.evalT registry.theory tv) ∧
        k < iv s
  | .node slot n =>
      ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = n.rule ∧
        ∀ x ∈ n.rule.rule.params,
          registry.theory.normTerm ((dt[iv slot]'h).valuation x) =
            registry.theory.normTerm ((n.σ x).eval tv)
  | .irreducible p => Irreducible registry.theory p tv

theorem holds_congr_iv (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation} (c : Constraint Sig)
    (h : ∀ s ∈ c.timeMetas, iv₁ s = iv₂ s) :
    c.holds registry dt tv iv₁ ↔ c.holds registry dt tv iv₂ := by
  cases c with
  | formula phi => exact phi.evalT_congr_iv registry.theory dt tv h
  | frPremise n slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | factInState F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | premiseAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | termCondition _ => simp [holds]
  | ruleAt rule slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | conclusionAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | kdChain t c u s =>
      simp only [holds]
      rw [h c (by simp [timeMetas]), h s (by simp [timeMetas])]
  | node slot n => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | irreducible _ => simp [holds]

theorem holds_congr (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation} (c : Constraint Sig)
    (h : ∀ id ∈ c.termMetas, tv₁ id = tv₂ id) :
    c.holds registry dt tv₁ iv ↔ c.holds registry dt tv₂ iv := by
  cases c with
  | formula phi => exact phi.evalT_congr_tv registry.theory dt iv h
  | frPremise n slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory (.Fr n) h]
  | factInState F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]
  | premiseAt F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]
  | termCondition condition => exact condition.evalT_congr registry.theory h
  | ruleAt _ _ => simp [holds]
  | conclusionAt F slot =>
      simp only [holds]
      rw [GFactPattern.evalT_congr registry.theory F h]
  | kdChain t c u s =>
      simp only [holds, GTermPattern.evalT]
      rw [GTermPattern.eval_congr t fun id hid => h id (by simp [termMetas, hid]),
        GTermPattern.eval_congr u fun id hid => h id (by simp [termMetas, hid])]
  | node slot n =>
      simp only [holds]
      refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun x hx => ?_
      rw [GTermPattern.eval_congr (n.σ x) fun id hid =>
        h id (by simp only [termMetas, Node.metas, List.mem_flatMap]; exact ⟨x, hx, hid⟩)]
  | irreducible p =>
      exact Irreducible.congr_norm registry.theory p fun id hid => by
        rw [h id (by simpa [termMetas] using hid)]

end Constraint

/-- One valuation pair realises every hypothesis in a branch context. -/
def CtxRealized (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (ctx : Ctx Sig) : Prop :=
  ∃ (tv : Sig.TermValuation) (iv : TimeValuation),
    ∀ c ∈ ctx, c.holds registry dt tv iv

end Tamalean.Core.Refutation.Checker
