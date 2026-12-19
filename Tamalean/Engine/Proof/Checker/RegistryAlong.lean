module

public import Tamalean.Engine.Proof.Checker.LeafPlanChecker
public import Tamalean.Engine.Proof.Checker.Framed

/-!
# The plan checker on a registry equal to the model's

The kernel checks a plan by evaluating the checker on the model's registry, and a model's registry
is a computation: the split attacker's rules are computed from the model's equations and symbols
(`SplitAttacker.registry`, with `minimizeDestructionRules`), which the kernel evaluates again in
every declaration that reads a rule, since its caches last one declaration.  On WireGuard that is
some 50 thousand unfoldings, 0.3 s, in every piece of every plan and every entry of a source table.

`kernel_registry r` (`Tactics/KernelRegistry.lean`) writes the registry `r` once as a literal
`r.kernelLit` with the equation `r.kernelLit = r`, which the kernel checks once, by evaluation.  A
plan is then checked on the literal, with the model's normalizer and evidence carried along the
equation (`RegistryCarrier.along`, `RegistryEvidence.along`), and the theorems here turn the
checker's verdict on the literal into its verdict on the model's registry:
`@checkLeafPlanFrom _ _ r₁ (C.along r₁) (E.along h) = @checkLeafPlanFrom _ _ r₂ C E` for `h : r₁ = r₂`,
by rewriting, without evaluating either.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The normalizer of `r₂`, for the registry `r₁`**: the same normalizer, as the instance of a
registry equal to `r₂`. -/
@[instance_reducible] def RegistryCarrier.along (r₁ : GRuleRegistry Sig)
    {r₂ : GRuleRegistry Sig} (C : RegistryCarrier r₂) : RegistryCarrier r₁ :=
  ⟨C.theory⟩

/-- **The evidence of `r₂`, for a registry `r₁` equal to it**: the same Booleans, their soundness
carried along the equation. -/
@[instance_reducible] def RegistryEvidence.along {r₁ r₂ : GRuleRegistry Sig} (h : r₁ = r₂)
    [C : RegistryCarrier r₂] (E : RegistryEvidence r₂) : @RegistryEvidence Sig _ r₁ (C.along r₁) :=
  letI : RegistryCarrier r₁ := C.along r₁
  { kdFromOutputs := E.kdFromOutputs
    kuLogged := E.kuLogged
    kuConcluded := E.kuConcluded
    inOnlyFromSend := E.inOnlyFromSend
    frFromFresh := E.frFromFresh
    frOnlyFromFr := E.frOnlyFromFr
    kdFromOutputs_sound := by subst h; cases C; exact E.kdFromOutputs_sound
    kuLogged_sound := by subst h; cases C; exact E.kuLogged_sound
    kuConcluded_sound := by subst h; cases C; exact E.kuConcluded_sound
    inOnlyFromSend_sound := by subst h; cases C; exact E.inOnlyFromSend_sound
    frFromFresh_sound := by subst h; cases C; exact E.frFromFresh_sound
    frOnlyFromFr_sound := by subst h; cases C; exact E.frOnlyFromFr_sound }

namespace Refutation.Checker

/-- `checkLeafPlanFrom` on a registry equal to the model's, with the model's normalizer and
evidence carried along, is the checker on the model's registry. -/
theorem checkLeafPlanFrom_along {r₁ r₂ : GRuleRegistry Sig} (h : r₁ = r₂)
    [C : RegistryCarrier r₂] [E : RegistryEvidence r₂] :
    @checkLeafPlanFrom Sig _ r₁ (C.along r₁) (E.along h) = @checkLeafPlanFrom Sig _ r₂ C E := by
  subst h; cases C; cases E; rfl

/-- `checkLeafPlan_along`: `checkLeafPlanFrom_along` for `checkLeafPlan`. -/
theorem checkLeafPlan_along {r₁ r₂ : GRuleRegistry Sig} (h : r₁ = r₂)
    [C : RegistryCarrier r₂] [E : RegistryEvidence r₂] :
    @checkLeafPlan Sig _ r₁ (C.along r₁) (E.along h) = @checkLeafPlan Sig _ r₂ C E := by
  subst h; cases C; cases E; rfl

/-- `checkFramedFrom_along`: `checkLeafPlanFrom_along` for `checkFramedFrom`. -/
theorem checkFramedFrom_along {r₁ r₂ : GRuleRegistry Sig} (h : r₁ = r₂)
    [C : RegistryCarrier r₂] [E : RegistryEvidence r₂] :
    @checkFramedFrom Sig _ r₁ (C.along r₁) (E.along h) = @checkFramedFrom Sig _ r₂ C E := by
  subst h; cases C; cases E; rfl

end Refutation.Checker

end Tamalean.Engine
