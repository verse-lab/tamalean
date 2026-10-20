import Tamalean.Engine.Normalized.ConstraintLanguage
import Tamalean.Core.Normalized.DeconChain
import Tamalean.Core.Normalized.TraceFormula
import Tamalean.Core.Normalized.Providers

/-!
# What a constraint means on a trace

The meaning of a refutation constraint on a trace (`Constraint.holds`) and of a context
(`CtxRealized`, a trace realizes a context), with their congruence lemmas.  A chain between two
positions means a path of edges through deconstruction steps (`DeconPath`, in
`DeconChain.lean`).  A node means that the step at its slot fires its rule with a valuation that
agrees with its instance, up to the normalizer; what follows from that is in `NodeSound.lean`.
The normal-form condition on a pattern (`Constraint.irreducible`) means that its instance under
the normal forms of the valuation's values is a normal form (`Irreducible`); the condition up to
the arrangement of AC factors (`Constraint.irreducibleAC`), that the normal form of that instance
is its canonical arrangement, with the factors of the theory's AC symbols flattened and sorted
(`IrreducibleAC`).  The code they are about is in `ConstraintLanguage.lean`.

A constraint's meaning takes the trace's provider assignment `π` (`Providers`, in
`Providers.lean`), which says which earlier conclusion supplies each premise.  A realization picks
one with the valuations; it is fixed by the trace, and no reduction changes it.  An edge reads it:
conclusion `k` of the step at `#s` supplies premise `l` of the step at `#t` when the two facts are
one, `#s` is before `#t`, and `π` names that conclusion as the premise's provider; a chain
between two positions reads it at each of its links.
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

/-- **The normal-form condition up to the arrangement of AC factors** on `p` under `tv`
(`Constraint.irreducibleAC`): the normal form of the instance of `p` under the valuation of the
normal forms of `tv`'s values is that instance's canonical arrangement (`GTheory.acCanon`), the
instance with the factors of the theory's AC symbols flattened and sorted.  Like `Irreducible`,
it reads `tv` only through those normal forms (`IrreducibleAC.congr_norm`). -/
def IrreducibleAC (T : GTheory Sig) (p : Sig.GTermPattern) (tv : Sig.TermValuation) : Prop :=
  T.normTerm (p.eval fun x => T.normTerm (tv x)) = T.acCanon (p.eval fun x => T.normTerm (tv x))

/-- The condition depends on the valuation only through the normal forms of the values of `p`'s
metavariables. -/
theorem IrreducibleAC.congr_norm (T : GTheory Sig) {tv₁ tv₂ : Sig.TermValuation}
    (p : Sig.GTermPattern) (h : ∀ id ∈ p.metas, T.normTerm (tv₁ id) = T.normTerm (tv₂ id)) :
    IrreducibleAC T p tv₁ ↔ IrreducibleAC T p tv₂ := by
  unfold IrreducibleAC
  rw [GTermPattern.eval_congr p (tv₁ := fun x => T.normTerm (tv₁ x))
    (tv₂ := fun x => T.normTerm (tv₂ x)) h]

/-- **An irreducible pattern meets the condition up to the arrangement of AC factors**: its
instance is a normal form, which is its own canonical arrangement (`ACCanonical.normal`). -/
theorem Irreducible.irreducibleAC {T : GTheory Sig} {p : Sig.GTermPattern}
    {tv : Sig.TermValuation} (h : Irreducible T p tv) : IrreducibleAC T p tv := by
  unfold Irreducible at h
  unfold IrreducibleAC
  have hn := T.acCanon_law.normal (p.eval fun x => T.normTerm (tv x))
  rw [h] at hn
  rw [h, hn]

/-- **Over a carrier whose AC canonicalization is the identity** (the free carrier, and every
carrier without AC symbols) the condition up to the arrangement of AC factors is the
normal-form condition itself. -/
theorem irreducibleAC_iff_of_acCanon_id {T : GTheory Sig} (hT : ∀ t, T.acCanon t = t)
    (p : Sig.GTermPattern) (tv : Sig.TermValuation) :
    IrreducibleAC T p tv ↔ Irreducible T p tv := by
  unfold IrreducibleAC Irreducible
  rw [hT]

/-- …so over the free carrier. -/
theorem irreducibleAC_free_iff (p : Sig.GTermPattern) (tv : Sig.TermValuation) :
    IrreducibleAC (GTheory.free Sig) p tv ↔ Irreducible (GTheory.free Sig) p tv :=
  irreducibleAC_iff_of_acCanon_id (fun _ => rfl) p tv

namespace Constraint

variable {Sig : GProtocolSignature}

/-- The proposition denoted by a constraint under one shared term/time valuation and the trace's
provider assignment `π`. -/
def holds (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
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
  | .node slot n =>
      ∃ h : iv slot < dt.length, (dt[iv slot]'h).lawfulRule = n.rule ∧
        ∀ x ∈ n.rule.rule.params,
          registry.theory.normTerm ((dt[iv slot]'h).valuation x) =
            registry.theory.normTerm ((n.σ x).eval tv)
  | .edge s k t l =>
      ∃ f, iv s < iv t ∧ dt.conclusion? (iv s) k = some f ∧ dt.premise? (iv t) l = some f ∧
        π (iv t) l = some (iv s, k)
  | .chain s k t l => DeconPath dt π (iv s) k (iv t) l
  | .irreducible p => Irreducible registry.theory p tv
  | .irreducibleAC p => IrreducibleAC registry.theory p tv

theorem holds_congr_iv (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) {iv₁ iv₂ : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (c : Constraint Sig) (h : ∀ s ∈ c.timeMetas, iv₁ s = iv₂ s) :
    c.holds registry dt tv iv₁ π ↔ c.holds registry dt tv iv₂ π := by
  cases c with
  | formula phi => exact phi.evalT_congr_iv registry.theory dt tv h
  | frPremise n slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | factInState F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | premiseAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | termCondition _ => simp [holds]
  | ruleAt rule slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | conclusionAt F slot => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | node slot n => simp only [holds]; rw [h slot (by simp [timeMetas])]
  | edge s k t l =>
      simp only [holds]
      rw [h s (by simp [timeMetas]), h t (by simp [timeMetas])]
  | chain s k t l =>
      simp only [holds]
      rw [h s (by simp [timeMetas]), h t (by simp [timeMetas])]
  | irreducible _ | irreducibleAC _ => simp [holds]

theorem holds_congr (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (iv : TimeValuation) {tv₁ tv₂ : Sig.TermValuation} {π : Nat → Nat → Option (Nat × Nat)}
    (c : Constraint Sig) (h : ∀ id ∈ c.termMetas, tv₁ id = tv₂ id) :
    c.holds registry dt tv₁ iv π ↔ c.holds registry dt tv₂ iv π := by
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
  | node slot n =>
      simp only [holds]
      refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun x hx => ?_
      rw [GTermPattern.eval_congr (n.σ x) fun id hid =>
        h id (by simp only [termMetas, Node.metas, List.mem_flatMap]; exact ⟨x, hx, hid⟩)]
  | edge _ _ _ _ => simp [holds]
  | chain _ _ _ _ => simp [holds]
  | irreducible p =>
      exact Irreducible.congr_norm registry.theory p fun id hid => by
        rw [h id (by simpa [termMetas] using hid)]
  | irreducibleAC p =>
      exact IrreducibleAC.congr_norm registry.theory p fun id hid => by
        rw [h id (by simpa [termMetas] using hid)]

end Constraint

/-- One valuation pair, with a provider assignment of the trace, realises every hypothesis in a
branch context. -/
def CtxRealized (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (ctx : Ctx Sig) : Prop :=
  ∃ (tv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)),
    Providers dt π ∧ ∀ c ∈ ctx, c.holds registry dt tv iv π

/-- **A realization on a trace of the registry**: valuations under which every constraint of the
context holds, whatever the provider assignment, realize it with a provider assignment of the
trace (`providers_exist`).  This is how a goal's seed, whose constraints read no provider, is
realized. -/
theorem CtxRealized.of_trace {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (htr : registry.DetailedTraces dt) (tv : Sig.TermValuation)
    (iv : TimeValuation) (h : ∀ π, ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    CtxRealized registry dt ctx :=
  let ⟨π, hπ⟩ := providers_exist htr
  ⟨tv, iv, π, hπ, h π⟩

end Tamalean.Core.Refutation.Checker
