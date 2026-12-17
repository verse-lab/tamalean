module

import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Proof.Matching.CertCheckSound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
import Tamalean.Metatheory.Normalized.Origination

/-!
# Facts of a trace below a bound

Statements about a trace that hand proofs and the certificates of graph sources use: a ground
fact is available in a reachable state below a bound (`ReachableFactBefore`), the node, side
conditions and actions of a step that instantiates a node hold (`nodeBody_holds_of_builtBefore`),
and the rules that cover the producers of a fact
(`Sources.producer`, `GRuleRegistry.rawSources_sound`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- A ground fact is available in a reachable prefix strictly below `bound`. -/
@[expose] def ReachableFactBefore (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    (bound : Nat) (fact : GFact Sig) : Prop :=
  ∃ i, i < bound ∧ ∃ state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- **The node of a building step, its side conditions and its actions hold** at the step at the
node's slot, which fires the node's rule: the node by its rule and its instance, a side condition
and an action by the substitution lemma (`node_side`, `node_action`). -/
theorem nodeBody_holds_of_builtBefore {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {n : Node Sig} {s : TimeMetaId} {p : Nat}
    (hp : p < dt.length) (hs : iv s = p) (hT : (dt[p]'hp).theory = registry.theory)
    (hside : (dt[p]'hp).sideConditionsHold) (hrule : (dt[p]'hp).lawfulRule = n.rule)
    (hag : ∀ x ∈ n.rule.rule.params, registry.theory.normTerm ((dt[p]'hp).valuation x) =
      registry.theory.normTerm ((n.σ x).eval tv)) :
    ∀ c ∈ nodeBody n s, c.holds registry dt tv iv π := by
  subst hs
  intro c hc
  simp only [nodeBody, Node.sides, Node.actions, List.mem_cons, List.mem_append,
    List.map_map, List.mem_map, Function.comp_apply] at hc
  rcases hc with rfl | ⟨cond, hcond, rfl⟩ | ⟨A, hA, rfl⟩
  · exact ⟨hp, hrule, hag⟩
  · have h := hside cond (by rw [hrule]; exact hcond)
    rw [hT] at h
    exact (node_side registry.theory hag cond (Node.mem_params_of_side hcond)).mpr h
  · simp only [Constraint.observed, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
    refine GDetailedTrace.actionAtIdx_intro hp
      (GStep.mem_label.mpr ⟨A, by rw [hrule]; exact hA, ?_⟩)
    rw [hT, node_action registry.theory hag A (Node.mem_params_of_action hA)]

/-! ## The rules that cover the producers of a fact

A list of rules covers the producers of a fact pattern `F` when, in every valid trace, a step
concluding an instance of `F` fired one of them (`GRuleRegistry.SourcesCovered`).  A covering set
(`Sources`, its certificate `Sources.Sound`) gives the covering step of a hand proof by induction
over the trace (`Sources.producer`): a fact in a reachable state was produced by an earlier step of
one of the rules, whose premises were available before it.  The raw sources, every rule with a
conclusion that does not clash with `F` (`GRuleRegistry.rawSources`), cover it
(`GRuleRegistry.rawSources_sound`). -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- A rule list `rules` **covers** the producers of a fact pattern `F`: in any
valid trace, a step concluding a fact matching `F` fired one of `rules`.  This is
the completeness contract a covering search relies on — and the soundness
obligation a refinement must discharge. -/
def GRuleRegistry.SourcesCovered (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig)
    (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[k]'hk).conclusion →
        (dt[k]'hk).lawfulRule ∈ rules

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- A **covering set of sources** for a fact pattern `F`: a list of rules.  Its certificate is
`Sources.Sound`. -/
structure Sources (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) where
  /-- The covering rules. -/
  rules : List (GLawfulProtocolRule Sig)

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **Auto-computed raw sources** (over-approximation): every registry rule with a
conclusion that does not `clash` `F` (sound by `rawSources_sound`). -/
@[expose] def GRuleRegistry.rawSources (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) :
    Sources registry F where
  rules := registry.rules.filter fun lr =>
    lr.rule.conclusions.any fun fp => !registry.theory.clashFact fp F

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **The certificate of a source set**: its rules are registry rules that cover every producer
of an `F`-match (`SourcesCovered`), and its refinement, if any, is sound. -/
structure Sources.Sound {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    (S : Sources registry F) : Prop where
  /-- The rules are genuine registry rules. -/
  subset : S.rules ⊆ registry.rules
  /-- They cover every producer of an `F`-match in a valid trace. -/
  complete : registry.SourcesCovered F S.rules

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **The raw sources are sound.**  A step concluding an `F`-match has a non-`clash`ing
conclusion (`clash_sound`) and fires a registered rule (`rule_mem_of_mem`), so it lands in the
filter — hence `complete`. -/
theorem GRuleRegistry.rawSources_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (F : GFactPattern Sig) :
    (registry.rawSources F).Sound where
  subset := fun _ ha => (List.mem_filter.mp ha).1
  complete := by
    intro dt htr k hk qv hg
    obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp hg
    have htheory := registry.step_theory htr hk
    have hfpev' : fp.evalT registry.theory (dt[k]'hk).valuation =
        F.evalT registry.theory qv := by
      simpa [htheory] using hfpev
    have hncl : (!registry.theory.clashFact fp F) = true := by
      cases hc : registry.theory.clashFact fp F with
      | false => rfl
      | true => exact ((registry.theory.clashFact_sound hc
          (dt[k]'hk).valuation qv) hfpev').elim
    exact List.mem_filter.mpr ⟨registry.rule_mem_of_mem htr (List.getElem_mem hk),
      List.any_eq_true.mpr ⟨fp, hfpmem, hncl⟩⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
open Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

/-- **One covering step** (the atom of the covering induction).  A fact `F` present
in a reachable state was produced by an *earlier* step `p` that fired one of the
covering `rules`, `p`'s side conditions held, and `p`'s own premises were
available before it — the recursion target for the next covering step.  Combines
`fact_origin`, `Sources.Sound.complete`, and `GTransition.premise_avail`.  The side
conditions are what let an *impossible* source be ruled out (e.g. `pub`'s
`isConst` cannot hold for a fresh secret). -/
theorem Sources.producer {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₁)
    {qv : Sig.TermValuation} (hmem : F.evalT registry.theory qv ∈ s₁) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule ∈ S.rules ∧
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion ∧
      (dt[p]'hp).sideConditionsHold ∧
      ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  obtain ⟨p, hp, hpi, hconcl, _, hside⟩ := fact_origin hpre hmem
  obtain ⟨sf, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hp
  exact ⟨p, hp, hpi, hS.complete ⟨sf, hsteps⟩ hp hconcl, hconcl, hside, s₀, hpre₀,
    htrans.premise_avail⟩

/-- A fact whose covering sources are **empty** is never produced — hence never in
any reachable state.  (The base/impossible leaf of a covering search; e.g. a `KU`
goal all of whose sources `clash`.) -/
theorem Sources.unreachable_of_empty {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) (hempty : S.rules = []) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) s₁) {qv : Sig.TermValuation}
    (hmem : F.evalT registry.theory qv ∈ s₁) : False := by
  obtain ⟨_, _, _, hrule, _⟩ := S.producer hS htr hpre hmem
  simp [hempty] at hrule

end Tamalean.Metatheory
