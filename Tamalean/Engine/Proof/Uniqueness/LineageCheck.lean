module

public import Tamalean.Engine.Proof.Matching.CertCheck
public import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Engine.Theory.DestructorConservative
import Tamalean.Engine.Normalized.Freshness
import Tamalean.Engine.Proof.Sources.ConsumeBridge
public import Tamalean.Engine.Proof.Matching.Match

/-!
# The lineage cover: the registry checks

The decidable registry checks of a lineage link (`lineageCoverCheck`) and of variable origination
and constructor-only rules (`GRuleRegistry.groundedB`).  The proofs about these definitions are in `LineageCheckSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- The identity law, at a valuation that is destructor-free where it matters
-- ============================================================================

/-- `GRuleRegistry.Grounded` as a `Bool` the gates can test: every rule variable-originating, and
the registry constructor-only, as its flag records (`GRuleRegistry.constructorOnly`; a generated
model sets it once, so a gate reads a constant). -/
def GRuleRegistry.groundedB (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Bool :=
  registry.rules.all (fun lr => lr.rule.grounded) && registry.constructorOnly

/-! The fact gate (`CertCheck.certFactGate`) is the triple (carrier structural at
constructors ∧ registry variable-originating ∧ query constructor-built) **or** the
pattern-local condition along `argwise` (query and same-head registry conclusions in
`argwiseNormal`).  The first branch is cashed in through the identity law above; the
second through `GFactPattern.evalT_eq_eval_norm_of_argwiseNormal`, whose carrier-side
obligation is the theory's own `argwise_sound` (`GTheory.argwiseFuncs_self`), so the plain
forms below grow no hypothesis. -/

/-- One lineage link, as a registry check: at most one conclusion can produce
`Lm` (`prod≤1`), and any such conclusion matches `Lm` while the rule consumes the
lineage premise `Lprev` (`cover`/`cons≥1`).  Decidable; `Lprev`'s linearity is a
separate hypothesis of the soundness lemma (as for `actionConsumesFactCheckCS`).

The leading conjunct is the **carrier gate** `certFactGate`: the conditional law
(structural carrier, variable-originating registry, constructor-built `Lm`) *or* the
pattern-local condition on `Lm` and the same-head registry conclusions.  A free carrier
passes outright, and so does a carrier that folds a model's
`equations:` into itself — its soundness (below) concluding about the **normalized**
instances, which is all such a carrier pins. -/
def lineageCoverCheck (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Lm Lprev : GFactPattern Sig) : Bool :=
  certFactGate registry Lm &&
  (List.range registry.rules.length).all fun k =>
    match registry.rules[k]? with
    | none => true
    | some lr =>
      decide ((lr.rule.conclusions.filter fun fp => !fp.clash Lm).length ≤ 1) &&
      lr.rule.conclusions.all fun fp =>
        fp.clash Lm ||
        (match matchFactPat fp Lm [] with
         | none => false
         | some σ =>
           lr.rule.premises.any fun gp =>
             gp.metas.all (· ∈ fp.metas) && decide (gp.subst σ.toSubst = Lprev))

end Tamalean.Engine
