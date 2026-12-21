module

public import Tamalean.Metatheory.Proof.Checker.RedundancyProductSplit

/-!
# Forbidden deconstructions: the criterion and its elimination

A theory may name deconstructions the attacker could replace by constructions
(`DeductionOrder.OrderClosure.forbidden`).  Under Diffie–Hellman these are Tamarin's forbidden
exponentiations (`hasForbiddenExp`, `Theory/Constraint/Solver/Contradictions.hs:359-379`): a
`d_exp_0` step that reads `KD(b^w)` and `KU(e)` and concludes `KD(g^c)`, for a `g` without a
fresh name and a `c` whose every atom is an atom of `e`; the attacker builds `g^c` from `g` and
the atoms of `e`, which it knows.  This file has the criterion that no step of a trace is
forbidden (`ForbiddenDeconstruction.criterion`), and its place among the built-in criteria, after
the product split:

* **the elimination** is the composition of the two eliminations before it: deconstruction
  before construction with fresh names (`DeductionOrder.Requirements.eliminateAt true`), whose
  first pass hands a forbidden step to the theory's block, which makes what the step concludes
  known as `KU` instead (`DeductionOrder.Requirements.eliminate_noForbidden`), then the product
  split (`DeductionOrder.SplitClosure.eliminate`), whose steps are the trace's or no
  deconstructions at a symbol of `single`, and so not forbidden
  (`DeductionOrder.SplitClosure.eliminate_noForbidden`);
* **the result meets every criterion before it**: those are what the two eliminations establish
  and keep;
* **the forbidden patterns** are the theory's (`DeductionOrder.OrderClosure.patterns`), sound on
  the traces that meet fresh names and the criterion.

A theory that forbids nothing (the default) gets a criterion every trace meets.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ForbiddenDeconstruction

/-- **No step of the trace is forbidden** by `forbidden`. -/
@[expose] def criterion (forbidden : GStep Sig → Bool) (dt : GDetailedTrace Sig) : Prop :=
  ∀ st ∈ dt, forbidden st = false

instance (forbidden : GStep Sig → Bool) (dt : GDetailedTrace Sig) :
    Decidable (criterion forbidden dt) := by
  unfold criterion
  infer_instance

/-- A removal keeps the criterion: it reads single steps. -/
theorem criterion.sublist {forbidden : GStep Sig → Bool} {dt dt' : GDetailedTrace Sig}
    (h : criterion forbidden dt) (hs : List.Sublist dt' dt) : criterion forbidden dt' :=
  fun st hst => h st (hs.subset hst)

/-- A prefix keeps the criterion. -/
theorem criterion_take {forbidden : GStep Sig → Bool} {dt : GDetailedTrace Sig}
    (h : criterion forbidden dt) (n : Nat) : criterion forbidden (dt.take n) :=
  h.sublist (List.take_sublist n dt)

/-- **Nothing forbidden**: every trace meets the criterion. -/
theorem criterion_of_false {forbidden : GStep Sig → Bool} (h : ∀ st, forbidden st = false)
    (dt : GDetailedTrace Sig) : criterion forbidden dt :=
  fun st _ => h st

end ForbiddenDeconstruction

namespace DeductionOrder

/-- **A theory without a symbol of `single` forbids nothing**: a forbidden step is a
deconstruction at such a symbol. -/
theorem OrderClosure.forbidden_of_single_nil {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : TheoryDeduction Sig} {heads : List (TransparentHead registry)}
    (cl : OrderClosure registry D heads) (hs : D.single = []) (st : GStep Sig) :
    cl.forbidden st = false := by
  cases h : cl.forbidden st with
  | false => rfl
  | true =>
      obtain ⟨⟨g, hg, -⟩, -⟩ := cl.forbidden_single st h
      rw [hs] at hg
      cases hg

/-! ## The product split keeps it -/

section Split

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)}
  (hr : NormalDeduction.Requirements registry) (S : SplitClosure registry hr.deduction heads)
  (hF : FreshFacts registry hr.deduction) {dt : GDetailedTrace Sig}
  (htr : registry.DetailedTraces dt) (hnd : normalDeduction hr.deduction dt)
  (hp : pairingCriterion registry heads dt) (hc : CommutativeDeconstruction.criterion registry dt)
  (hfirst : DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt)
  (hfr : freshNamesCriterion dt)
include hF htr hnd hp hc hfirst hfr

/-- **The product split's elimination keeps a trace free of forbidden steps**, for forbidden steps
that are deconstructions at a symbol of `single`: its steps are the trace's, no deconstructions at
such a symbol, or `coerce`s. -/
theorem SplitClosure.eliminate_noForbidden {forbidden : GStep Sig → Bool}
    (hsingle : ∀ st, forbidden st = true → IsSingle hr.deduction st)
    (h : ForbiddenDeconstruction.criterion forbidden dt) :
    ForbiddenDeconstruction.criterion forbidden (S.eliminate dt) := by
  intro b hb
  cases hfb : forbidden b with
  | false => rfl
  | true =>
      have hs := hsingle b hfb
      rcases S.mem_eliminate hr hb with hsim | ⟨hco, -⟩
      · let ⟨_, hs'⟩ := htr
        have hfrom := (S.simulate_spec hr hF hs' hnd hp hc hfirst hfr).choose_spec.2.2.2.2.2.2.1
        rcases hfrom b hsim with hb' | hns
        · rw [h b hb'] at hfb; cases hfb
        · exact absurd hs hns
      · obtain ⟨g, -, hrg⟩ := hs
        rw [hco] at hrg
        exact absurd hrg coerce_ne_kdTheoryRule

end Split

/-! ## The criterion among a model's criteria -/

/-- The elimination of `forbiddenStep`, and its facts. -/
@[expose] noncomputable def forbiddenPass {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} (R : Requirements registry heads)
    (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep.Pass registry (Builtin.splitCriteria registry heads R F).NonRedundant
      (ForbiddenDeconstruction.criterion R.closure.forbidden) where
  eliminate dt := R.split.eliminate (R.eliminateAt true dt)
  valid dt hv h :=
    (splitPass R F).valid _ ((freshPass R F).valid dt hv h.1.1)
      ⟨(freshPass R F).preserves dt hv h.1.1, (freshPass R F).establishes dt hv h.1.1⟩
  establishes dt hv h := by
    have h' := Builtin.nonRedundant_iff_deduction.mp h.1.1
    have hv₁ := (freshPass R F).valid dt hv h.1.1
    have hn₁ : (Builtin.freshOrderCriteria registry heads R F).NonRedundant
        (R.eliminateAt true dt) :=
      ⟨(freshPass R F).preserves dt hv h.1.1, (freshPass R F).establishes dt hv h.1.1⟩
    have h₁ := Builtin.nonRedundant_iff_freshOrder.mp hn₁
    exact R.split.eliminate_noForbidden R.deduction F.facts hv₁.1 h₁.2.1 h₁.2.2.1
      h₁.2.2.2.2.2.1 h₁.2.2.2.2.2.2.1 h₁.2.2.2.2.2.2.2
      (fun st hst => (R.closure.forbidden_single st hst).1)
      (fun st hst => R.eliminate_noForbidden (fun _ => F.facts) hv.1 h'.2.1 h'.2.2.1
        h'.2.2.2.2.2 rfl st hst)
  preserves dt hv h :=
    have hv₁ := (freshPass R F).valid dt hv h.1.1
    have hn₁ : (Builtin.freshOrderCriteria registry heads R F).NonRedundant
        (R.eliminateAt true dt) :=
      ⟨(freshPass R F).preserves dt hv h.1.1, (freshPass R F).establishes dt hv h.1.1⟩
    ⟨(splitPass R F).preserves _ hv₁ hn₁, (splitPass R F).establishes _ hv₁ hn₁⟩
  labels dt hv h :=
    have hv₁ := (freshPass R F).valid dt hv h.1.1
    have hn₁ : (Builtin.freshOrderCriteria registry heads R F).NonRedundant
        (R.eliminateAt true dt) :=
      ⟨(freshPass R F).preserves dt hv h.1.1, (freshPass R F).establishes dt hv h.1.1⟩
    ((splitPass R F).labels _ hv₁ hn₁).trans ((freshPass R F).labels dt hv h.1.1)

/-- **No forbidden deconstruction, as a redundancy criterion** on top of the built-in criteria up
to the product split (`Builtin.splitCriteria`): its elimination is that of deconstruction before
construction with fresh names, whose first pass replaces a forbidden step by the theory's block,
followed by that of the split; the result meets every criterion before it, and the criterion.  Its
forbidden patterns are the theory's (`OrderClosure.patterns`). -/
@[expose] def forbiddenStep {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} (R : Requirements registry heads)
    (F : FreshRequirements registry R.deduction.deduction) :
    RedundancyStep registry (Builtin.splitCriteria registry heads R F).NonRedundant where
  criterion := ForbiddenDeconstruction.criterion R.closure.forbidden
  eliminate := (forbiddenPass R F).exists
  patterns := R.closure.patterns.map (·.weaken fun _ h =>
    ⟨(Builtin.nonRedundant_iff_split.mp h.1).2.2.2.2.2.2.2.1, h.2⟩)

end DeductionOrder

/-! ## The built-in criteria -/

/-- **The built-in redundancy criteria**: those up to the product split (`Builtin.splitCriteria`:
normal construction, normal deduction, pairing, the merges, deconstruction at the first argument
of a commutative symbol, deconstruction before construction with fresh names, the product split),
then no forbidden deconstruction (`DeductionOrder.forbiddenStep`, Tamarin's forbidden
exponentiation under Diffie–Hellman), for a registry that passes their requirements
(`DeductionOrder.Requirements` and `DeductionOrder.FreshRequirements`).  The split reads the
groups the theory supplies (`DeductionOrder.Requirements.split`), the last criterion the
deconstructions it forbids (`DeductionOrder.OrderClosure.forbidden`); a theory without either
gets criteria that every trace meets. -/
@[expose] def Builtin.criteria (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    RedundancyCriteria registry :=
  (Builtin.splitCriteria registry heads R F).extend (DeductionOrder.forbiddenStep R F)

/-- The traces the built-in criteria keep: those of the criteria up to the product split
(`Builtin.nonRedundant_iff_split`) without a step the theory forbids. -/
theorem Builtin.nonRedundant_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    {dt : GDetailedTrace Sig} :
    (Builtin.criteria registry heads R F).NonRedundant dt ↔
      normalConstructionCriterion R.deduction.normal.inT dt ∧
        normalDeduction R.deduction.deduction dt ∧ pairingCriterion registry heads dt ∧
        MergedBy GFact.isKU dt ∧ MergedBy GFact.isKD dt ∧
        CommutativeDeconstruction.criterion registry dt ∧
        DeconstructionFirst (transparentTerm registry heads) registry.theory.argwise dt ∧
        freshNamesCriterion dt ∧
        GroupSplit.criterion R.split.groups dt ∧
        ForbiddenDeconstruction.criterion R.closure.forbidden dt := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := Builtin.nonRedundant_iff_split.mp h.1
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h.2⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
    exact ⟨Builtin.nonRedundant_iff_split.mpr ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩, h₁₀⟩

/-- **The checker's evidence for the built-in criteria**: that of the criteria up to the product
split (`Builtin.splitEvidence`); the last criterion contributes forbidden patterns, which are no
evidence.  Its certificate is `Builtin.evidence_sound`. -/
@[expose, instance_reducible]
def Builtin.evidence (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (_hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    Refutation.Checker.ReductionEvidence (Builtin.criteria registry heads R F)
    where
  transparent := heads.map fun h => (h.f, h.arity)
  kuUnique := true
  kdUnique := true
  kdBeforeKu := true
  freshNames := true
  splitGroups := R.split.groups
  constructionNormal := R.deduction.irreducibleAt
  constructionNormalAC := R.deduction.irreducibleACAt

/-- **The certificate of `Builtin.evidence`**, as that of `Builtin.splitEvidence`: the built-in
criteria keep fewer traces. -/
theorem Builtin.evidence_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (heads : List (TransparentHead registry)) (hm : MergeFacts registry)
    (R : DeductionOrder.Requirements registry heads)
    (F : DeductionOrder.FreshRequirements registry R.deduction.deduction) :
    @Refutation.Checker.ReductionEvidenceSound Sig _ registry _
      (Builtin.criteria registry heads R F)
      (Builtin.evidence registry heads hm R F) := by
  have hn : ∀ dt, (Builtin.criteria registry heads R F).NonRedundant dt →
      (Builtin.splitCriteria registry heads R F).NonRedundant dt :=
    fun _ h => h.1
  have h := Builtin.splitEvidence_sound registry heads hm R F
  exact @Refutation.Checker.ReductionEvidenceSound.mk Sig _ registry _ _
    (Builtin.evidence registry heads hm R F)
    (fun p hp => (h.transparent_sound p hp).weaken hn)
    (fun hk => (h.kuUnique_sound hk).weaken hn) (fun hk => (h.kdUnique_sound hk).weaken hn)
    (fun hk => (h.kdBeforeKu_sound hk).weaken hn) (fun _ hu => nomatch hu)
    (fun G hG => (h.splitGroups_sound G hG).weaken hn)
    (fun g hg => (h.constructionNormal_sound g hg).weaken hn)
    (fun g hg => (h.constructionNormalAC_sound g hg).weaken hn)

end Tamalean.Metatheory
