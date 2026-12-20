module

public import Tamalean.Metatheory.Proof.Constraints.TimeGuardWitnessSound
public import Tamalean.Metatheory.Proof.Constraints.Extending

/-!
# A closer may read its node's context next to its case

A leaf's closer is given the constraints its hint keeps, at positions of the case's context.  A
case's context is the reduction's new constraints in front of (what is left of) the node's
context, so a kept constraint of the node's context deep in the case is reached by a walk over
the whole front, each new constraint renamed and tested against the goal: on NSLPK3's closer
leaves 230 of 566 kept constraints are the node's own, and producing them through the case costs
more than the reduction's other work for that leaf.

The node's context is evaluated already: the kernel computed it to run the reduction.  A closer
can read the constraints it keeps from there, by position, next to the ones it keeps from the
case: the case holds under valuations that agree with the node's below the node's supply
(`CaseExtends`), and the node's constraints mention nothing above it, so they hold under the
case's valuations too (`holds_of_agree`).  `realized_pick_append` is that statement, the one a
plan's soundness needs to close a leaf on `ctx.pickAt ps ++ case.pickAt qs`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
/-- **A case in the extending form is realized together with the node's context**: the node's
constraints at the positions `ps`, followed by the case's at the positions `qs`. -/
theorem realized_pick_append {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {tv : Sig.TermValuation} {iv : TimeValuation} (hπ : Providers dt π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π) {c : Supply × Ctx Sig}
    (h : CaseExtends registry dt π next tv iv c) (ps qs : List Nat) :
    CtxRealized registry dt (ctx.pickAt ps ++ c.2.pickAt qs) := by
  obtain ⟨-, -, -, tv', iv', htv, hiv, hc⟩ := h
  refine ⟨tv', iv', π, hπ, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · have hmem := Ctx.mem_of_mem_pickAt hx
    exact holds_of_agree hnext htv hiv hmem (hctx x hmem)
  · exact hc x (Ctx.mem_of_mem_pickAt hx)

/-- **A closer on the node's constraints and the case's refutes the case**: if no valuation
realizes `ctx.pickAt ps ++ c.2.pickAt qs`, the case does not hold under valuations that agree with
the node's below its supply. -/
theorem not_caseExtends_of_pick_append {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {next : Supply} {ctx : Ctx Sig} (hnext : next.Bounds ctx)
    {tv : Sig.TermValuation} {iv : TimeValuation} (hπ : Providers dt π)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv π) {c : Supply × Ctx Sig} (ps qs : List Nat)
    (hclose : CtxRealized registry dt (ctx.pickAt ps ++ c.2.pickAt qs) → False) :
    ¬ CaseExtends registry dt π next tv iv c :=
  fun h => hclose (realized_pick_append hnext hπ hctx h ps qs)

end Tamalean.Metatheory.Refutation.Checker
