module

public import Tamalean.Core.Proof.Matching.Determinacy
public import Tamalean.Engine.Proof.Matching.MatchSound

/-!
# Valuations bridge: from a producing step's valuation to the property valuation

The reusable core of backward-search soundness, combining matcher soundness
(`matchActionPat_sound`/`matchFactPat_sound`) with determinacy
(`eval_determines`).

When a rule's action pattern `sp` *matched* the query `q` (bindings `σ`) and the
trace step *actually emitted* `q.eval qv` via `sp` (`sp.eval val = q.eval qv`),
the step's valuation `val` must agree — on every meta of `sp` — with the
"binding valuation" `id ↦ (σ.toSubst id).eval qv`:

```
∀ id ∈ sp.metas, val id = (σ.toSubst id).eval qv
```

Consequently any *target* pattern whose metas are covered by `sp` (a premise to
chase, or the consequent to emit) satisfies
`target.eval val = (target.subst σ.toSubst).eval qv` — i.e. the value the step
sees equals the next query under the property valuation.  This is precisely the
binding extraction the hand proof did by bespoke `simp`; here it is generic.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- Action source: the step's valuation agrees with the match bindings on the
matched action's metas. -/
theorem val_agree_of_matchAction {sp : GActionPattern Sig} {q : GActionPattern Sig}
    {σ : Bindings Sig} {qv val : Sig.TermValuation}
    (hmatch : matchActionPat sp q [] = some σ) (heq : sp.eval val = q.eval qv) :
    ∀ id ∈ sp.metas, val id = (σ.toSubst id).eval qv := by
  have hsub : sp.subst σ.toSubst = q := GActionPattern.matchActionPat_sound hmatch
  have heval : sp.eval val = sp.eval (fun id => (σ.toSubst id).eval qv) := by
    rw [heq, ← GActionPattern.eval_subst, hsub]
  exact GActionPattern.eval_determines sp heval

/-- Fact source: the step's valuation agrees with the match bindings on the
matched fact's metas. -/
theorem val_agree_of_matchFact {sp : GFactPattern Sig} {q : GFactPattern Sig}
    {σ : Bindings Sig} {qv val : Sig.TermValuation}
    (hmatch : matchFactPat sp q [] = some σ) (heq : sp.eval val = q.eval qv) :
    ∀ id ∈ sp.metas, val id = (σ.toSubst id).eval qv := by
  have hsub : sp.subst σ.toSubst = q := GFactPattern.matchFactPat_sound hmatch
  have heval : sp.eval val = sp.eval (fun id => (σ.toSubst id).eval qv) := by
    rw [heq, ← GFactPattern.eval_subst, hsub]
  exact GFactPattern.eval_determines sp heval

-- ----------------------------------------------------------------------------
-- Target wrappers: the value a covered target takes under the step's valuation
-- equals the next query under the property valuation.
-- ----------------------------------------------------------------------------

/-- A fact target whose metas the agreement covers re-expresses as the next
query under `qv`. -/
theorem factTarget_eval {σ : Bindings Sig} {qv val : Sig.TermValuation}
    {tp : GFactPattern Sig} (hagree : ∀ id ∈ tp.metas, val id = (σ.toSubst id).eval qv) :
    tp.eval val = (tp.subst σ.toSubst).eval qv := by
  rw [GFactPattern.eval_subst]; exact GFactPattern.eval_congr tp hagree

/-- An action target whose metas the agreement covers re-expresses as the next
query under `qv`. -/
theorem actionTarget_eval {σ : Bindings Sig} {qv val : Sig.TermValuation}
    {tp : GActionPattern Sig} (hagree : ∀ id ∈ tp.metas, val id = (σ.toSubst id).eval qv) :
    tp.eval val = (tp.subst σ.toSubst).eval qv := by
  rw [GActionPattern.eval_subst]; exact GActionPattern.eval_congr tp hagree

end Tamalean.Core
