module

public import Tamalean.Engine.Theory.Clash

/-!
# Patterns that can never coincide: the proofs

The soundness of `clash` on action and fact patterns.  The code they are about is in `Clash.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine
variable {TSig : GTermSignature}

-- ============================================================================
-- Action / fact pattern clash
-- ============================================================================

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

theorem clash_sound {a b : GActionPattern Sig} (h : a.clash b = true) :
    ∀ (tv tv' : Sig.TermValuation), a.eval tv ≠ b.eval tv' := by
  intro tv tv' he
  cases a <;> cases b <;> simp only [eval] at he <;>
    first
      -- different constructor: `he` is impossible
      | exact GAction.noConfusion rfl rfl (heq_of_eq he)
      -- same single-argument constructor: the argument clashes
      | (injection he with he'
         exact GTermPattern.clash_sound (by simpa [clash] using h) tv tv' he')
      -- same protocol symbol: different symbol or a clashing argument
      | (simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact GTermPattern.clashList_sound hcl tv tv' hargs)

end GActionPattern

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature}

theorem clash_sound {a b : GFactPattern Sig} (h : a.clash b = true) :
    ∀ (tv tv' : Sig.TermValuation), a.eval tv ≠ b.eval tv' := by
  intro tv tv' he
  cases a <;> cases b <;> simp only [eval] at he <;>
    first
      | exact GFact.noConfusion rfl rfl (heq_of_eq he)
      | (injection he with he'
         exact GTermPattern.clash_sound (by simpa [clash] using h) tv tv' he')
      | (simp only [clash, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact GTermPattern.clashList_sound hcl tv tv' hargs)

end GFactPattern

end Tamalean.Spec
