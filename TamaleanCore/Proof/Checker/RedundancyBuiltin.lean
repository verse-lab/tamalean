import TamaleanCore.Proof.Checker.RedundancyPairingSound

/-!
# The built-in redundancy criteria

Every model the frontend generates declares these criteria (`HasRedundancyCriteria`), and a
hand-written model can declare them too.  They are Tamarin's normal-form conditions, as far as
their redundancy eliminations are proved, assembled in the canonical order: a criterion whose
elimination inserts steps comes before those that only remove steps, so that each elimination
keeps the criteria before it.

* **Pairing** (`pairing`, Tamarin's N2), for every model: no `coerce` of an application of a
  transparent constructor, implicit pairing's `pair` in every model, with the forbidden pattern
  `illegalCoerce`.  With `SplitFacts` (a model without an equational builtin), the checker's
  evidence for these criteria (`Builtin.evidence`) also makes it split a logged `KU` of a pair
  eagerly (`Reduction.kuImplicit`), as Tamarin's `insertAction` does.

The other packages (the merges, fresh names, deconstruction before construction) are to come.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **The built-in redundancy criteria** of a model: pairing for the transparent heads
`heads`. -/
def Builtin.criteria (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry)) :
    RedundancyCriteria registry :=
  RedundancyCriteria.none.extend (pairing registry heads)

/-- The traces the built-in criteria keep: those without a coerced transparent application. -/
theorem Builtin.nonRedundant_iff {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads).NonRedundant dt ↔ pairingCriterion registry heads dt :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- **The checker's evidence for the built-in criteria**, with `SplitFacts`: eager splitting of
every transparent head (`Reduction.kuImplicit`), sound by `transparentSplit`
(`Builtin.evidence_sound`).  The frontend registers both for a model without an equational
builtin or ground equations. -/
@[instance_reducible]
def Builtin.evidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hf : SplitFacts registry) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads) where
  transparent := heads.map fun h => (h.f, h.arity)

/-- The certificate of `Builtin.evidence`: every transparent head splits
(`transparentSplit`). -/
theorem Builtin.evidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hf : SplitFacts registry) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry (Builtin.criteria registry heads)
      (Builtin.evidence registry heads hf) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.evidence registry heads hf) fun p hp => ?_
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  exact transparentSplit registry heads hf hh

end TamaleanCore
