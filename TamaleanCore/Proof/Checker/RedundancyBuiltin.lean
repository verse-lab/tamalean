import TamaleanCore.Proof.Checker.RedundancyFreshSound
import TamaleanCore.NonRedundant.Merges
import TamaleanCore.NonRedundant.DeconstructionFirst

/-!
# The built-in redundancy criteria

Every model the frontend generates declares these criteria (`HasRedundancyCriteria`), and a
hand-written model can declare them too.  They are Tamarin's normal-form conditions, as far as
their redundancy eliminations are proved, assembled in the canonical order: a criterion whose
elimination inserts steps comes before those that only remove steps, so that each elimination
keeps the criteria before it.

* **Pairing** (`pairing`, Tamarin's N2), for every model: no `coerce` of an application of a
  transparent constructor, implicit pairing's `pair` in every model, with the forbidden pattern
  `illegalCoerce`.  With `SplitFacts` (a model whose normalizer brings no argument-wise head to
  the root: one without an equational builtin, over multiset union or the exponent-commutation
  fragment, with or without ground equations), the checker's evidence for these criteria
  (`Builtin.evidence`) also makes it split a logged `KU` of a pair eagerly
  (`Reduction.kuImplicit`), as Tamarin's `insertAction` does.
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
* **Deconstruction before construction** (`Builtin.deconstructionFirst`, Tamarin's N6), for a
  model that passes its requirements (`DeconstructionFirst.Requirements`, decided once per model
  by the kernel; every model without an equational builtin or ground equations passes): no step
  concludes `KD t` after a step concluding `KU t`, and a step concluding `KU t` after a step
  concluding `KD t` is a `coerce` unless `t` is transparent.  It needs the merges before it.  Its
  elimination keeps the conclusions and labels of the steps it keeps, and its new `coerce`s are
  of terms that are not transparent, so it keeps the criteria before it
  (`Builtin.withMerges_deconstructionFirst`).  The checker's evidence (`Builtin.evidence`) then
  also orders a deconstruction before a construction of one term (`Reduction.kdBeforeKu`), as
  Tamarin's simplifier does (`exploitUniqueMsgOrder`); its proof is the evidence's certificate
  (`Builtin.evidence_sound`).
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- **The built-in criteria whose eliminations insert steps**: pairing for the transparent heads
`heads`, then fresh names when the registry passes their requirements (`fresh`).  The merges come
after them (`Builtin.withMerges`). -/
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

/-- **The inserting criteria survive a pass that keeps conclusions and coerces no transparent
application**: every step of `dt'` has the conclusion of a step of `dt`, and is that step, or no
`coerce`, or a `coerce` of a term that is not transparent. -/
theorem Builtin.inserting_of_image {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (h : (Builtin.inserting registry heads fresh).NonRedundant dt)
    (himg : ∀ b ∈ dt', ∃ st ∈ dt, b.conclusion = st.conclusion ∧
      (b = st ∨ b.lawfulRule ≠ AttackerRules.coerce Sig ∨
        ∀ t, GFact.KU t ∈ b.conclusion → transparentTerm registry heads t = false)) :
    (Builtin.inserting registry heads fresh).NonRedundant dt' := by
  have hpair : pairingCriterion registry heads dt → pairingCriterion registry heads dt' := by
    intro hp b hb hco hh hhm args hlen hku
    obtain ⟨st, hst, -, hor⟩ := himg b hb
    rcases hor with rfl | hne | hnt
    · exact hp b hst hco hh hhm args hlen hku
    · exact hne hco
    · have := hnt _ hku
      rw [transparentTerm, headFor_isSome registry heads hhm hlen] at this
      cases this
  have hfresh : freshNamesCriterion dt → freshNamesCriterion dt' := by
    intro hf b hb t ht
    obtain ⟨st, hst, hc, -⟩ := himg b hb
    exact hf st hst t (hc ▸ ht)
  cases fresh with
  | none => exact ⟨trivial, hpair h.2⟩
  | some _ => exact ⟨⟨trivial, hpair h.1.2⟩, hfresh h.2⟩

/-- **The built-in criteria up to the merges**: the inserting criteria, then the merges of `KU`
facts and of `KD` facts. -/
def Builtin.withMerges (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none) : RedundancyCriteria registry :=
  ((Builtin.inserting registry heads fresh).extend
      (kuMerges registry fun hs h => Builtin.inserting_sublist hs h)).extend
    (kdMerges registry fun hs h => ⟨Builtin.inserting_sublist hs h.1, MergedBy.sublist h.2 hs⟩)

/-- A removal keeps the criteria up to the merges. -/
theorem Builtin.withMerges_sublist {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (hs : List.Sublist dt' dt)
    (h : (Builtin.withMerges registry heads fresh).NonRedundant dt) :
    (Builtin.withMerges registry heads fresh).NonRedundant dt' :=
  ⟨⟨Builtin.inserting_sublist hs h.1.1, MergedBy.sublist h.1.2 hs⟩, MergedBy.sublist h.2 hs⟩

/-- **The elimination of deconstruction before construction keeps the criteria up to the
merges**: it keeps the conclusions and labels of the steps it keeps, in order, and its new
`coerce`s are of terms that are not transparent. -/
theorem Builtin.withMerges_deconstructionFirst {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    (hr : DeconstructionFirst.Requirements registry) {dt : GDetailedTrace Sig}
    (hv : registry.ValidTrace dt) (h : (Builtin.withMerges registry heads fresh).NonRedundant dt) :
    (Builtin.withMerges registry heads fresh).NonRedundant
      (DeconstructionFirst.eliminate registry (transparentTerm registry heads) dt) := by
  have hmap := DeconstructionFirst.eliminate_map_sublist hr (transparent := transparentTerm registry heads)
    hv.1 h.1.2 h.2
  refine ⟨⟨Builtin.inserting_of_image h.1.1 fun b hb => ?_, MergedBy.of_map_sublist hmap h.1.2⟩,
    MergedBy.of_map_sublist hmap h.2⟩
  obtain ⟨st, hst, hc, -, hor⟩ := DeconstructionFirst.mem_eliminate hr hv.1 h.1.2 h.2 hb
  exact ⟨st, hst, hc, hor⟩

/-- **Deconstruction before construction after the merges**, for the transparent terms of the
heads `heads` (`transparentTerm`), as the built-in criteria assemble it. -/
def Builtin.deconstructionFirst (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (fresh : Option (FreshNames.Requirements registry))
    (hr : DeconstructionFirst.Requirements registry) :
    RedundancyStep registry (Builtin.withMerges registry heads fresh).NonRedundant :=
  deconstructionFirstStep registry hr (transparentTerm registry heads) _
    (fun _ h => ⟨h.1.2, h.2⟩) fun _ hv h => Builtin.withMerges_deconstructionFirst hr hv h

/-- **The built-in redundancy criteria** of a model: pairing for the transparent heads `heads`,
then fresh names when the registry passes their requirements (`fresh`), then the merges of `KU`
facts and of `KD` facts, then deconstruction before construction when the registry passes its
requirements (`order`). -/
def Builtin.criteria (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none) :
    RedundancyCriteria registry :=
  match order with
  | none => Builtin.withMerges registry heads fresh
  | some hr =>
      (Builtin.withMerges registry heads fresh).extend
        (Builtin.deconstructionFirst registry heads fresh hr)

/-- The built-in criteria include those up to the merges. -/
theorem Builtin.withMerges_of_criteria {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)} {dt : GDetailedTrace Sig}
    (h : (Builtin.criteria registry heads fresh order).NonRedundant dt) :
    (Builtin.withMerges registry heads fresh).NonRedundant dt := by
  cases order with
  | none => exact h
  | some _ => exact h.1

/-- The traces the built-in criteria keep without fresh names and deconstruction before
construction: those without a coerced transparent application, in which no step derives a `KU`
or a `KD` fact an earlier step concluded. -/
theorem Builtin.nonRedundant_iff {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt :=
  ⟨fun h => ⟨h.1.1.2, h.1.2, h.2⟩, fun h => ⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2⟩⟩

/-- …with fresh names: those without a coerced transparent application, without a step that
concludes `KD` of a term without a fresh name, and with the merges. -/
theorem Builtin.nonRedundant_iff_fresh {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hr : FreshNames.Requirements registry}
    {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads (some hr)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt :=
  ⟨fun h => ⟨h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2⟩⟩

/-- …and with both: also deconstruction before construction. -/
theorem Builtin.nonRedundant_iff_order {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {hr : FreshNames.Requirements registry}
    {ho : DeconstructionFirst.Requirements registry} {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads (some hr) (some ho)).NonRedundant dt ↔
      pairingCriterion registry heads dt ∧ freshNamesCriterion dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ DeconstructionFirst (transparentTerm registry heads) dt :=
  ⟨fun h => ⟨h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩,
    fun h => ⟨⟨⟨⟨⟨trivial, h.1⟩, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩⟩

/-- **A removal keeps the built-in criteria**: each of them is a criterion on single steps or on
ordered pairs of steps.  A criterion added on top of them with a removal discharges its composition
obligation with this, without taking the criteria apart. -/
theorem Builtin.nonRedundant_sublist {registry : GRuleRegistry Sig}
    {heads : List (TransparentHead registry)} {fresh : Option (FreshNames.Requirements registry)}
    {order : Option (DeconstructionFirst.Requirements registry)}
    {dt dt' : GDetailedTrace Sig} (hs : List.Sublist dt' dt)
    (h : (Builtin.criteria registry heads fresh order).NonRedundant dt) :
    (Builtin.criteria registry heads fresh order).NonRedundant dt' := by
  cases order with
  | none => exact Builtin.withMerges_sublist hs h
  | some _ => exact ⟨Builtin.withMerges_sublist hs h.1, PairwiseOrdered.sublist h.2 hs⟩

/-- **What the merges' evidence needs of the registry**: its rules derive the knowledge they log
or conclude alone.  Tamalean's attacker rules do, and protocol rules log no `KU` and conclude no
`KD`, so every model passes; decided once per model. -/
structure MergeFacts (registry : GRuleRegistry Sig) : Prop where
  ku : registry.kuLogDerivesB = true
  kd : registry.kdDerivesB = true

section Evidence

variable {registry : GRuleRegistry Sig} {heads : List (TransparentHead registry)}
  {fresh : Option (FreshNames.Requirements registry)}
  {order : Option (DeconstructionFirst.Requirements registry)}

/-- **On the traces the built-in criteria keep, two steps logging one `KU` are one step**
(Tamarin's N5↑). -/
theorem Builtin.kuUnique (hm : MergeFacts registry) :
    Refutation.Checker.KUUnique registry
      (Builtin.criteria registry heads fresh order).NonRedundant :=
  fun _ hv hn _ _ hi hj _ hli hlj =>
    kuLogged_unique hm.ku hv.1 (Builtin.withMerges_of_criteria hn).1.2 hi hj hli hlj

/-- **On the traces the built-in criteria keep, two steps concluding one `KD` are one step**
(Tamarin's N5↓). -/
theorem Builtin.kdUnique (hm : MergeFacts registry) :
    Refutation.Checker.KDUnique registry
      (Builtin.criteria registry heads fresh order).NonRedundant :=
  fun _ hv hn _ _ hi hj _ hci hcj =>
    kdConcluded_unique hm.kd hv.1 (Builtin.withMerges_of_criteria hn).2 hi hj hci hcj

/-- **On the traces the built-in criteria keep with deconstruction before construction, a step
concluding `KD u` comes before a step logging `KU u`, which is a `coerce` unless `u` is an
application of a transparent head** (Tamarin's N6). -/
theorem Builtin.kdBeforeKu (ho : DeconstructionFirst.Requirements registry) :
    Refutation.Checker.KDBeforeKU registry
      (Builtin.criteria registry heads fresh (some ho)).NonRedundant
      (heads.map fun h => (h.f, h.arity)) := by
  intro dt hv hn i j hi hj u hkd hku
  obtain ⟨hlt, hor⟩ := DeconstructionFirst.kdBeforeKu_of_deconstructionFirst ho hv.1 hn.2 hi hj hkd hku
  refine ⟨hlt, hor.imp_right fun ht => ?_⟩
  cases u with
  | func f args =>
      simp only [transparentTerm, Option.isSome_iff_exists] at ht
      obtain ⟨h, hh⟩ := ht
      obtain ⟨hmem, hf, hlen⟩ := headFor_spec registry heads hh
      exact ⟨(h.f, h.arity), List.mem_map_of_mem hmem, args, hlen.symm, by rw [hf]⟩
  | fresh _ => simp [transparentTerm] at ht
  | const _ => simp [transparentTerm] at ht

end Evidence

/-- **The checker's evidence for the built-in criteria**, with `MergeFacts`: eager splitting of
every transparent head (`Reduction.kuImplicit`), the merges (`Reduction.kuUnique`,
`Reduction.kdUnique`), and, with deconstruction before construction, its ordering
(`Reduction.kdBeforeKu`).  It is data; the proofs are its certificate (`Builtin.evidence_sound`,
which takes `SplitFacts` for eager splitting).  The frontend registers both for every model whose
`SplitFacts` the kernel accepts: all but those over Diffie-Hellman or xor. -/
@[instance_reducible]
def Builtin.evidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads fresh order) where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  kdBeforeKu := order.isSome

/-- **The certificate of `Builtin.evidence`**, with `SplitFacts`: every transparent head splits
(`transparentSplit`), the merges hold (`Builtin.kuUnique`, `Builtin.kdUnique`), and so does the
ordering it enables (`Builtin.kdBeforeKu`). -/
theorem Builtin.evidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hf : SplitFacts registry) (hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry
      (Builtin.criteria registry heads fresh order)
      (Builtin.evidence registry heads hm fresh order) := by
  refine @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.evidence registry heads hm fresh order) (fun p hp => ?_)
    (fun _ => Builtin.kuUnique hm) (fun _ => Builtin.kdUnique hm) (fun hk => ?_)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp
    exact (transparentSplit registry heads hf hh).weaken fun _ h =>
      Builtin.inserting_pairing (Builtin.withMerges_of_criteria h).1.1
  · cases order with
    | none => exact absurd hk Bool.false_ne_true
    | some ho => exact Builtin.kdBeforeKu ho

/-- **The checker's evidence for the built-in criteria**, with `MergeFacts` alone: the merges,
without eager splitting.  Its certificate is `Builtin.mergeEvidence_sound`.  The frontend
registers both for a model over Diffie-Hellman or xor, where a construction can cancel to a
pair. -/
@[instance_reducible]
def Builtin.mergeEvidence (registry : GRuleRegistry Sig) (heads : List (TransparentHead registry))
    (_hm : MergeFacts registry) (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads fresh order) where
  kuUnique := true
  kdUnique := true

/-- The certificate of `Builtin.mergeEvidence`: the merges hold, and it enables neither eager
splitting nor the ordering. -/
theorem Builtin.mergeEvidence_sound (registry : GRuleRegistry Sig)
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (fresh : Option (FreshNames.Requirements registry) := none)
    (order : Option (DeconstructionFirst.Requirements registry) := none) :
    @Refutation.Checker.ReductionEvidenceSound Sig registry
      (Builtin.criteria registry heads fresh order)
      (Builtin.mergeEvidence registry heads hm fresh order) :=
  @Refutation.Checker.ReductionEvidenceSound.mk Sig registry _
    (Builtin.mergeEvidence registry heads hm fresh order) (fun _ hp => nomatch hp)
    (fun _ => Builtin.kuUnique hm) (fun _ => Builtin.kdUnique hm)
    (fun hk => absurd hk Bool.false_ne_true)

end TamaleanCore
