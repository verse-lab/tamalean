module

public import Tamalean.Engine.Syntax.Pattern

/-!
# Evaluation determinacy

The positive structural counterpart of `eval_congr`: where `eval_congr` says
evaluation only *depends* on the valuation at a pattern's metas, determinacy says
it *determines* them.  If a pattern evaluates equally under two valuations, the
valuations must agree on every meta the pattern mentions:

```
p.eval v₁ = p.eval v₂  →  ∀ id ∈ p.metas, v₁ id = v₂ id
```

This is what pins the trace step's valuation to the property valuation: when a
rule's action pattern produced the observed (concrete) action, the step's
valuation must agree — on the action's metas — with the bindings the matcher
extracted.  Premises whose metas are covered by the action are thereby
determined, which is exactly what backward search chases.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature}

mutual

/-- Determinacy for terms: equal evaluations agree on the pattern's metas. -/
theorem eval_determines : ∀ (p : GTermPattern TSig) {v₁ v₂ : TermValuation TSig},
    p.eval v₁ = p.eval v₂ → ∀ id ∈ p.metas, v₁ id = v₂ id
  | .metaVar j, v₁, v₂, h, id, hid => by
    simp only [metas_metaVar, List.mem_singleton] at hid
    subst hid; simpa only [eval_metaVar] using h
  | .fresh _, _, _, _, id, hid | .const _, _, _, _, id, hid => by
    simp only [metas_fresh, metas_const] at hid; nomatch hid
  | .func f args, v₁, v₂, h, id, hid => by
    simp only [eval_func, GTerm.func.injEq, true_and] at h
    simp only [metas_func, List.mem_flatMap] at hid
    obtain ⟨q, hq, hqid⟩ := hid
    exact eval_determines q (eval_determines_list args h q hq) id hqid

/-- Pointwise extraction from an equality of evaluated argument lists. -/
theorem eval_determines_list : ∀ (args : List (GTermPattern TSig))
    {v₁ v₂ : TermValuation TSig},
    args.map (eval · v₁) = args.map (eval · v₂) → ∀ q ∈ args, q.eval v₁ = q.eval v₂
  | [], _, _, _, q, hq => by simp at hq
  | a :: as, v₁, v₂, h, q, hq => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hq with rfl | hmem
    · exact h.1
    · exact eval_determines_list as h.2 q hmem

end

end GTermPattern

-- ============================================================================
-- Fact / action determinacy
-- ============================================================================

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

/-- Determinacy for facts. -/
theorem eval_determines (fp : GFactPattern Sig) {v₁ v₂ : Sig.TermValuation}
    (h : fp.eval v₁ = fp.eval v₂) : ∀ id ∈ fp.metas, v₁ id = v₂ id := by
  cases fp with
  | In t | Out t | Fr t | KD t | KU t | K t =>
    simp only [eval] at h
    exact GTermPattern.eval_determines t (by injection h)
  | ProtoFact s args =>
    simp only [eval, GFact.ProtoFact.injEq, true_and] at h
    intro id hid
    simp only [metas_ProtoFact, List.mem_flatMap] at hid
    obtain ⟨q, hq, hqid⟩ := hid
    exact GTermPattern.eval_determines q (GTermPattern.eval_determines_list args h q hq) id hqid

end GFactPattern

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

/-- Determinacy for actions. -/
theorem eval_determines (ap : GActionPattern Sig) {v₁ v₂ : Sig.TermValuation}
    (h : ap.eval v₁ = ap.eval v₂) : ∀ id ∈ ap.metas, v₁ id = v₂ id := by
  cases ap with
  | Fresh t | K t | KU t =>
    simp only [eval] at h
    exact GTermPattern.eval_determines t (by injection h)
  | ProtoAction a args =>
    simp only [eval, GAction.ProtoAction.injEq, true_and] at h
    intro id hid
    simp only [metas_ProtoAction, List.mem_flatMap] at hid
    obtain ⟨q, hq, hqid⟩ := hid
    exact GTermPattern.eval_determines q (GTermPattern.eval_determines_list args h q hq) id hqid

end GActionPattern

end Tamalean.Spec
