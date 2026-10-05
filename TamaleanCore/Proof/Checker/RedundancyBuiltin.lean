import TamaleanCore.Proof.Checker.RedundancyFreshSound
import TamaleanCore.NonRedundant.Merges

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
* **The merges** (`kuMerges`, `kdMerges`, Tamarin's N5↑ and N5↓), for every model: no step
  derives a `KU` or a `KD` fact an earlier step concluded.  Their elimination removes steps, so it
  keeps the criteria before it (`Builtin.inserting_sublist`).  With `MergeFacts` (the registry's
  rules derive the knowledge they log or conclude, which every model's do), the checker's evidence
  (`Builtin.evidence`, `Builtin.mergeEvidence`) makes it merge two slots that log one `KU`
  (`Reduction.kuUnique`) or conclude one `KD` (`Reduction.kdUnique`), as Tamarin's simplifier
  does (`enforceNodeUniqueness`).  No normalizer decides a fact's identity, so the merges hold
  under every theory, Diffie-Hellman, xor, multiset union and ground equations included.

The other package (deconstruction before construction) is to come.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **The built-in criteria whose eliminations insert steps**: pairing for the transparent heads
`heads`, then fresh names when the registry passes their requirements (`fresh`).  The merges come
after them (`Builtin.criteria`). -/
def Builtin.inserting (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none) : RedundancyCriteria registry :=
  match fresh with
  | none => RedundancyCriteria.none.extend (pairing registry heads)
  | some hr =>
      (RedundancyCriteria.none.extend (pairing registry heads)).extend
        (freshNames registry heads hr)

/-- **A removal keeps the inserting criteria**: each of them is step-local. -/
theorem Builtin.inserting_sublist {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (hs : List.Sublist dt' dt)
    (h : (Builtin.inserting registry heads fresh).NonRedundant dt) :
    (Builtin.inserting registry heads fresh).NonRedundant dt' := by
  cases fresh with
  | none => exact ⟨trivial, StepLocal.sublist h.2 hs⟩
  | some hr => exact ⟨⟨trivial, StepLocal.sublist h.1.2 hs⟩, StepLocal.sublist h.2 hs⟩

/-- The inserting criteria include pairing's. -/
theorem Builtin.inserting_pairing {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt : GDetailedTrace Sig} (h : (Builtin.inserting registry heads fresh).NonRedundant dt) :
    (RedundancyCriteria.none.extend (pairing registry heads)).NonRedundant dt := by
  cases fresh with
  | none => exact h
  | some _ => exact h.1

/-- **The built-in redundancy criteria** of a model: pairing for the transparent heads `heads`,
then fresh names when the registry passes their requirements (`fresh`), then the merges of `KU`
facts and of `KD` facts. -/
def Builtin.criteria (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none) : RedundancyCriteria registry :=
  ((Builtin.inserting registry heads fresh).extend
      (kuMerges registry fun hs h => Builtin.inserting_sublist hs h)).extend
    (kdMerges registry fun hs h => ⟨Builtin.inserting_sublist hs h.1, MergedBy.sublist h.2 hs⟩)

/-- The traces the built-in criteria keep without fresh names: those without a coerced
transparent application, in which no step derives a `KU` or a `KD` fact an earlier step
concluded. -/
theorem Builtin.nonRedundant_iff {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt :=
  ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2⟩⟩

/-- …and with them: those without a coerced transparent application, without a step that
concludes `KD` of a term without a fresh name, and with the merges. -/
theorem Builtin.nonRedundant_iff_fresh {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hr : FreshNames.Requirements registry}
    {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads (some hr)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt :=
  ⟨fun h => ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩⟩

/-- **A removal keeps the built-in criteria**: each of them is a criterion on single steps or on
ordered pairs of steps.  A criterion added on top of them with a removal discharges its composition
obligation with this, without taking the criteria apart. -/
theorem Builtin.nonRedundant_sublist {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (hs : List.Sublist dt' dt)
    (h : (Builtin.criteria registry heads fresh).NonRedundant dt) :
    (Builtin.criteria registry heads fresh).NonRedundant dt' :=
  ⟨⟨Builtin.inserting_sublist hs h.1.1, MergedBy.sublist h.1.2 hs⟩, MergedBy.sublist h.2 hs⟩

/-- **What the merges' evidence needs of the registry**: its rules derive the knowledge they log
or conclude alone.  Tamalean's attacker rules do, and protocol rules log no `KU` and conclude no
`KD`, so every model passes; decided once per model. -/
structure MergeFacts (registry : GRuleRegistry Sig) : Prop where
  ku : registry.kuLogDerivesB = true
  kd : registry.kdDerivesB = true

section Evidence

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)}
  {fresh : Option (FreshNames.Requirements registry)}

/-- **On the traces the built-in criteria keep, two steps logging one `KU` are one step**
(Tamarin's N5↑). -/
theorem Builtin.kuUnique (hm : MergeFacts registry) :
    Refutation.Checker.KUUnique registry (Builtin.criteria registry heads fresh).NonRedundant :=
  fun _ hv hn _ _ hi hj _ hli hlj => kuLogged_unique hm.ku hv.1 hn.1.2 hi hj hli hlj

/-- **On the traces the built-in criteria keep, two steps concluding one `KD` are one step**
(Tamarin's N5↓). -/
theorem Builtin.kdUnique (hm : MergeFacts registry) :
    Refutation.Checker.KDUnique registry (Builtin.criteria registry heads fresh).NonRedundant :=
  fun _ hv hn _ _ hi hj _ hci hcj => kdConcluded_unique hm.kd hv.1 hn.2 hi hj hci hcj

end Evidence

/-- **The checker's evidence for the built-in criteria**, with `SplitFacts` and `MergeFacts`:
eager splitting of every transparent head (`Reduction.kuImplicit`), and the merges
(`Reduction.kuUnique`, `Reduction.kdUnique`).  Its certificate is `Builtin.evidence_sound`.  The
frontend registers both for a model without an equational builtin or ground equations. -/
@[instance_reducible]
def Builtin.evidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hf : SplitFacts registry) (_hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads fresh) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true

/-- **The certificate of `Builtin.evidence`**: every transparent head splits (`transparentSplit`),
and the merges hold (`Builtin.kuUnique`, `Builtin.kdUnique`). -/
theorem Builtin.evidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hf : SplitFacts registry) (hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry (Builtin.criteria registry heads fresh)
      (Builtin.evidence registry heads hf hm fresh) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.evidence registry heads hf hm fresh) (fun p hp => ?_) (fun _ => Builtin.kuUnique hm)
    (fun _ => Builtin.kdUnique hm)
  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
  exact (transparentSplit registry heads hf hh).weaken fun _ h => Builtin.inserting_pairing h.1.1

/-- **The checker's evidence for the built-in criteria**, with `MergeFacts` alone: the merges,
without eager splitting.  Its certificate is `Builtin.mergeEvidence_sound`.  The frontend
registers both for a model over Diffie-Hellman, xor, multiset union or ground equations, where a
construction can cancel to a pair. -/
@[instance_reducible]
def Builtin.mergeEvidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hm : MergeFacts registry) (fresh : Option (FreshNames.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads fresh) where
  kuUnique := true
  kdUnique := true

/-- The certificate of `Builtin.mergeEvidence`: the merges hold. -/
theorem Builtin.mergeEvidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry (Builtin.criteria registry heads fresh)
      (Builtin.mergeEvidence registry heads hm fresh) :=
  @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.mergeEvidence registry heads hm fresh) (fun _ hp => nomatch hp)
    (fun _ => Builtin.kuUnique hm) (fun _ => Builtin.kdUnique hm)

end TamaleanCore
