import TamaleanCore.Proof.Checker.RedundancyFreshSound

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
* **Fresh names** (`freshNames`, Tamarin's forbidden-`KD` condition), for a model that passes
  their requirements (`FreshNames.Requirements`, which the kernel decides once per model; every
  model without an equational builtin or ground equations passes): no step concludes `KD` of a
  term without a fresh name, with the forbidden pattern `kdFresh`.  Its elimination inserts only
  `pub` and construction steps, so it keeps pairing.

The other packages (the merges, deconstruction before construction) are to come.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **The built-in redundancy criteria** of a model: pairing for the transparent heads `heads`,
then fresh names when the registry passes their requirements (`fresh`). -/
def Builtin.criteria (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none) : RedundancyCriteria registry :=
  match fresh with
  | none => RedundancyCriteria.none.extend (pairing registry heads)
  | some hr =>
      (RedundancyCriteria.none.extend (pairing registry heads)).extend
        (freshNames registry heads hr)

/-- The traces the built-in criteria keep without fresh names: those without a coerced
transparent application. -/
theorem Builtin.nonRedundant_iff {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads).NonRedundant dt ↔ pairingCriterion registry heads dt :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- …and with them: those without a coerced transparent application, and without a step that
concludes `KD` of a term without a fresh name. -/
theorem Builtin.nonRedundant_iff_fresh {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hr : FreshNames.Requirements registry}
    {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads (some hr)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ freshNamesCriterion dt :=
  ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨trivial, h.1⟩, h.2⟩⟩

/-- **A removal keeps the built-in criteria**: each of them is step-local. -/
theorem Builtin.nonRedundant_sublist {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (hs : List.Sublist dt' dt)
    (h : (Builtin.criteria registry heads fresh).NonRedundant dt) :
    (Builtin.criteria registry heads fresh).NonRedundant dt' := by
  cases fresh with
  | none => exact ⟨trivial, StepLocal.sublist h.2 hs⟩
  | some hr => exact ⟨⟨trivial, StepLocal.sublist h.1.2 hs⟩, StepLocal.sublist h.2 hs⟩

/-- **The checker's evidence for the built-in criteria**, with `SplitFacts`: eager splitting of
every transparent head (`Reduction.kuImplicit`), sound by `transparentSplit`
(`Builtin.evidence_sound`).  The frontend registers both for a model without an equational
builtin or ground equations. -/
@[instance_reducible]
def Builtin.evidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hf : SplitFacts registry) (fresh : Option (FreshNames.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads fresh) where
  transparent := heads.map fun h => (h.f, h.arity)

/-- The certificate of `Builtin.evidence`: every transparent head splits
(`transparentSplit`). -/
theorem Builtin.evidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hf : SplitFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry (Builtin.criteria registry heads fresh)
      (Builtin.evidence registry heads hf fresh) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.evidence registry heads hf fresh) fun p hp => ?_
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  cases fresh with
  | none => exact transparentSplit registry heads hf hh
  | some _ => exact (transparentSplit registry heads hf hh).weaken fun _ h => h.1

end TamaleanCore
