import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Normalized.NodeSound

/-!
# Facts of a trace below a bound

Statements about a trace that hand proofs and the certificates of graph sources use: a ground
fact is available in a reachable state below a bound (`ReachableFactBefore`), and a step below a
bound is an instance of a node (`BuiltBefore`), whose node, side conditions and actions then hold
(`nodeBody_holds_of_builtBefore`).
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

open Refutation.Checker

/-- A ground fact is available in a reachable prefix strictly below `bound`. -/
def ReachableFactBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (bound : Nat) (fact : GFact Sig) : Prop :=
  ∃ i, i < bound ∧ ∃ state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- A step of `dt` strictly below `bound` is an instance of the node `n` under the valuation `tv`:
it fires the node's rule, under the registry's theory, with a valuation that agrees with the
node's instance at every parameter up to the normalizer (`Constraint.node`), and meets the rule's
side conditions.  The witness of the building step a refined source case records
(`FactSourceCase.built`): the node, its side conditions and its actions hold at it
(`nodeBody_holds_of_builtBefore`). -/
def BuiltBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (bound : Nat)
    (tv : Sig.TermValuation) (n : Node Sig) : Prop :=
  ∃ p, ∃ hp : p < dt.length, p < bound ∧ (dt[p]'hp).theory = registry.theory ∧
    (dt[p]'hp).sideConditionsHold ∧ (dt[p]'hp).lawfulRule = n.rule ∧
    ∀ x ∈ n.rule.rule.params, registry.theory.normTerm ((dt[p]'hp).valuation x) =
      registry.theory.normTerm ((n.σ x).eval tv)

/-- **The node of a building step, its side conditions and its actions hold** at the step that
`BuiltBefore` names: the node by its rule and its instance, a side condition and an action by
the substitution lemma (`node_side`, `node_action`). -/
theorem nodeBody_holds_of_builtBefore {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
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

end Tamalean.Core
