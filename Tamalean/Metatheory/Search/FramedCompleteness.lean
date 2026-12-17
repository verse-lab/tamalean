module

public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Metatheory.Search.FramedAccept
import Tamalean.Metatheory.Search.SeedSound

/-!
# The statements about `certify`'s answer, with the guarded settling

`Completeness.lean` proves what `certify` gets from the search (`certifyData`): a plan the
checker accepts with no obligation, which refutes the seed, or an accepted trace, or a failure
only for want of fuel (`certifyData_never_stuck`, `certifyData_plan_refutes`, `certify_proves`).
With the guarded settling (`guardedSettling`, as `tamalean.settle "slice"` runs it) the answer is
`certifyData`'s, with no pieces, or a framed plan that is accepted (`certifyGuarded_cases`).  So
those statements carry over, the plan case widened by the framed plans:

* **What is not a plan is `certifyData`'s** (`certifyGuarded_not_plan`): a trace or a failure the
  guarded answer gives is `certifyData`'s, so `certifyData_trace_accepts`,
  `certifyData_failure_rejected` and `certifyData_first_stuck` hold of it as they are.
* **A plan without pieces is `certifyData`'s** (`certifyGuarded_plan`): `leafPlanData`'s of the
  plan the search found, which `leafPlanData_accepted` is about.
* **A plan, with pieces or not, refutes the seed** (`certifyGuarded_plan_refutes`, as
  `certifyData_plan_refutes`): the framed one by the pieces' composition
  (`PiecesAccepted.not_realized_graph`).
* **`certify` is never stuck, and proves a lemma of the scope** (`certifyGuarded_never_stuck`,
  `certifyGuarded_proves`, as `certifyData_never_stuck` and `certify_proves`): a plan (of the
  search's own settling, or framed and accepted), a trace, or a failure for want of fuel.

What does not carry over: the guarded answer need not be `certifyData`'s plan (`certifyData_of_plan`
becomes "the answer is a plan", `certifyGuarded_of_plan`), and nothing says the framed plan is
the one the search found, settled: it is a plan the framed checker accepts.  The guard gives
"the answer is accepted", not "the fast path is taken".
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Guarded

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [RegistryEvidence registry]
  {D : CriteriaData Sig} {propose : Framer Sig} {lemmas : List (ReusableLemma registry)}
  {fuel : Nat} {ctx₀ : Ctx Sig} {raise : String} {want : Option (Wanted Sig)}
  {probablyFalse : List String}

/-- **What the guarded answer gives that is not a plan is `certifyData`'s**: a trace or a failure,
so `certifyData_trace_accepts`, `certifyData_failure_rejected` and the statements of
`Completeness.lean` about traces and failures hold of it. -/
theorem certifyGuarded_not_plan {a : CertifyD} {hd : Option SliceHanded}
    (h : (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx₀ raise
      want probablyFalse).finishFramed = (a, hd)) (ha : ∀ d, a ≠ .plan d) :
    certifyData registry D lemmas fuel ctx₀ raise want probablyFalse = a := by
  rcases certifyGuarded_cases propose registry D lemmas fuel ctx₀ raise want probablyFalse with
    hc | ⟨d, hd', p, hc, -, -⟩
  · rw [hc] at h
    exact (Prod.mk.inj h).1
  · rw [hc] at h
    exact absurd (Prod.mk.inj h).1.symm (ha d)

/-- **A plan the guarded answer gives without pieces is `certifyData`'s**: `leafPlanData`'s of the
plan the search found (`certifyData_plan`), which `leafPlanData_accepted` is about; and a plan with
pieces is accepted (`FramedAccepted`), where the search found a plan. -/
theorem certifyGuarded_plan {d : LeafPlanData} {hd : Option SliceHanded}
    (h : (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx₀ raise
      want probablyFalse).finishFramed = (.plan d, hd)) :
    (hd = none ∧ ∃ p, synthPlanE registry D fuel ctx₀ = .ok p ∧
        leafPlanData registry D ctx₀ p = .ok d) ∨
      ∃ h', hd = some h' ∧ FramedAccepted registry D ctx₀ d h' ∧
        ∃ p, synthPlanE registry D fuel ctx₀ = .ok p := by
  rcases certifyGuarded_cases propose registry D lemmas fuel ctx₀ raise want probablyFalse with
    hc | ⟨d', h', p, hc, hacc, hp⟩
  · rw [hc] at h
    obtain ⟨hcd, rfl⟩ := Prod.mk.inj h
    exact .inl ⟨rfl, certifyData_plan hcd⟩
  · rw [hc] at h
    obtain ⟨hdd, rfl⟩ := Prod.mk.inj h
    cases hdd
    exact .inr ⟨h', rfl, hacc, p, hp⟩

/-- **Where the search finds a plan that `leafPlanData` converts, the guarded answer is a plan**:
`certifyData`'s (`certifyData_of_plan`), with no pieces, or a framed one that is accepted. -/
theorem certifyGuarded_of_plan {p : Plan Sig} {d : LeafPlanData}
    (h : synthPlanE registry D fuel ctx₀ = .ok p) (hd : leafPlanData registry D ctx₀ p = .ok d) :
    (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx₀ raise want
        probablyFalse).finishFramed = (.plan d, none) ∨
      ∃ d' h', (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx₀
          raise want probablyFalse).finishFramed = (.plan d', some h') ∧
        FramedAccepted registry D ctx₀ d' h' := by
  rcases certifyGuarded_cases propose registry D lemmas fuel ctx₀ raise want probablyFalse with
    hc | ⟨d', h', -, hc, hacc, -⟩
  · rw [hc, certifyData_of_plan h hd]
    exact .inl rfl
  · exact .inr ⟨d', h', hc, hacc⟩

/-- **A trace the guarded answer gives is one on which the kernel's Boolean is true**
(`certifyData_trace_accepts`). -/
theorem certifyGuarded_trace_accepts {want : Wanted Sig} {d : WitnessD} {text : String}
    {hd : Option SliceHanded}
    (h : (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx₀ raise
      (some want) probablyFalse).finishFramed = (.trace d text, hd)) :
    ∃ w, encodeWitness w = some d ∧ want.accepts registry D w = true :=
  certifyData_trace_accepts (certifyGuarded_not_plan h fun _ h => nomatch h)

end Guarded

/-- **A plan `certify` gets with the guarded settling refutes the seed**, with pieces or not, as
`certifyData_plan_refutes` says of `certifyData`'s plans: on a model and a seed of the scope,
where the data the search runs with are those of criteria `R` with graph sources `G` certified as
the checkers' soundness theorems ask, no valid trace that `R` keeps realizes the seed.  A plan
without pieces is `certifyData`'s (`certifyData_plan_refutes`); a plan with pieces is accepted,
and its pieces compose (`PiecesAccepted.not_realized_graph`). -/
theorem certifyGuarded_plan_refutes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {ctx₀ : Ctx Sig}
    {heads : List (TransparentHead registry)} {Rq : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry Rq.deduction.deduction}
    (S : Scope registry D ctx₀ heads Rq F)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    (hD : D = ((R.checkerData.withGraphSources G).withHeuristic heuristic).withHypotheses
      hypotheses)
    {propose : Framer Sig} {seeded : List (ReusableLemma registry)} {fuel : Nat} {raise : String}
    {want : Option (Wanted Sig)} {probablyFalse : List String} {d : LeafPlanData}
    {hd : Option SliceHanded}
    (h : (certifyStagedWith (guardedSettling propose registry D) registry D seeded fuel ctx₀ raise
      want probablyFalse).finishFramed = (.plan d, hd))
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    ¬ CtxRealized registry dt ctx₀ := by
  rcases certifyGuarded_plan h with ⟨-, p, hp, hd'⟩ | ⟨h', -, ⟨plan, ps, -, -, -, -, hacc⟩, -⟩
  · exact certifyData_plan_refutes S R hsources hD
      ((certifyData_of_plan (lemmas := seeded) (raise := raise) (want := want)
        (probablyFalse := probablyFalse) hp hd')) hv hn
  · subst hD
    exact hacc.not_realized_graph R G hsources hv hn

/-- **`certify` with the guarded settling is never stuck**, as `certifyData_never_stuck`: on a
model and a seed of the scope, with any fuel, what the stages with the guarded settling give
`certify` when it asks for an attack on `φ` is `certifyData`'s plan, with no pieces, of which
`certifyData_never_stuck` says what it says; or a framed plan that is accepted, which hands no
leaf to Lean's context; or a trace on which the kernel's Boolean is true; or a failure, and then
only where the search failed at leaves, one at least, at every one of which it stopped for want
of fuel. -/
theorem certifyGuarded_never_stuck {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {ctx₀ : Ctx Sig} {φ : TraceFormula Sig}
    {heads : List (TransparentHead registry)} {R : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry R.deduction.deduction}
    (C : CarrierCertificate registry) (S : Scope registry D ctx₀ heads R F)
    (hlem : LemmasHold registry lemmas)
    (eval : EvaluatorGap registry D lemmas ctx₀ φ)
    (propose : Framer Sig) (fuel : Nat)
    (seeded : List (ReusableLemma registry)) (raise : String) (builtinCriteria : Bool)
    (noun : String) (probablyFalse : List String) :
    let r := (certifyStagedWith (guardedSettling propose registry D) registry D seeded fuel ctx₀
      raise (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse).finishFramed
    (∃ d, r = (.plan d, none) ∧
        certifyData registry D seeded fuel ctx₀ raise (some ⟨φ.neg, builtinCriteria, noun⟩)
          probablyFalse = .plan d ∧ d.leaves = []) ∨
      (∃ d h', r = (.plan d, some h') ∧ FramedAccepted registry D ctx₀ d h' ∧ d.leaves = []) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        r = (.trace d text, none)) ∨
      (∃ ls msg, synthPlanE registry D fuel ctx₀ = .error ls ∧ ls ≠ [] ∧
        (∀ l ∈ ls, OutOfFuel registry D l) ∧ r = (.failure msg, none)) := by
  intro r
  rcases certifyGuarded_cases propose registry D seeded fuel ctx₀ raise
      (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse with hc | ⟨d, h', -, hc, hacc, -⟩
  · rcases certifyData_never_stuck C S hlem eval fuel seeded raise builtinCriteria noun
        probablyFalse with
      ⟨-, d, -, -, -, -, hcd, -, -, hleaves, -⟩ | ⟨w, d, text, hw, ha, hcd⟩ |
        ⟨ls, msg, hs, hne, hout, hcd⟩
    · exact .inl ⟨d, by simp only [r, hc, hcd], hcd, hleaves⟩
    · exact .inr (.inr (.inl ⟨w, d, text, hw, ha, by simp only [r, hc, hcd]⟩))
    · exact .inr (.inr (.inr ⟨ls, msg, hs, hne, hout, by simp only [r, hc, hcd]⟩))
  · have hleaves : d.leaves = [] := by
      obtain ⟨_, _, _, hl, _⟩ := hacc
      exact hl
    exact .inr (.inl ⟨d, h', hc, hacc, hleaves⟩)

/-- **`certify` with the guarded settling proves a lemma of the scope, reports an attack on it, or
runs out of fuel**, as `certify_proves`: for a model and a lemma `φ` of the scope, whose search
runs with the data of criteria `R` with graph sources `G` certified as the checkers' soundness
theorems ask, with reused lemmas that hold on every valid trace and any fuel, the stages with the
guarded settling give `certify` a plan (with pieces or not) that hands no leaf to Lean's context,
and then `φ` holds over the traces `R` keeps; or a trace on which the kernel's Boolean is true; or
a failure, only where the search ran out of fuel at every leaf it failed with. -/
theorem certifyGuarded_proves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {φ : TraceFormula Sig} {lemmas : List (ReusableLemma registry)}
    {heads : List (TransparentHead registry)} {Rq : DeductionOrder.Requirements registry heads}
    {F : DeductionOrder.FreshRequirements registry Rq.deduction.deduction}
    (S : LemmaScope registry D φ lemmas heads Rq F) (hL : ∀ L ∈ lemmas, L.Holds)
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {G : List (GraphSource Sig)} (hsources : ∀ g ∈ G, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    (hD : D = ((R.checkerData.withGraphSources G).withHeuristic heuristic).withHypotheses
      hypotheses)
    (propose : Framer Sig) (fuel : Nat) (raise : String) (builtinCriteria : Bool) (noun : String)
    (probablyFalse : List String) :
    let r := (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel
      ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
      (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse).finishFramed
    (∃ d hd, r = (.plan d, hd) ∧ d.leaves = [] ∧ φ.HoldsNonRedundant registry R) ∨
      (∃ w d text, encodeWitness w = some d ∧
        Wanted.accepts registry D ⟨φ.neg, builtinCriteria, noun⟩ w = true ∧
        r = (.trace d text, none)) ∨
      (∃ ls msg,
        synthPlanE registry D fuel ((Seed.certifySeed φ lemmas).toNormal registry.theory) =
          .error ls ∧
        ls ≠ [] ∧ (∀ l ∈ ls, OutOfFuel registry D l) ∧ r = (.failure msg, none)) := by
  intro r
  rcases certifyGuarded_cases propose registry D lemmas fuel
      ((Seed.certifySeed φ lemmas).toNormal registry.theory) raise
      (some ⟨φ.neg, builtinCriteria, noun⟩) probablyFalse with hc | ⟨d, h', -, hc, hacc, -⟩
  · rcases certify_proves S hL R hsources hD fuel raise builtinCriteria noun probablyFalse with
      ⟨d, hcd, hleaves, hholds⟩ | ⟨w, d, text, hw, ha, hcd⟩ | ⟨ls, msg, hs, hne, hout, hcd⟩
    · exact .inl ⟨d, none, by simp only [r, hc, hcd], hleaves, hholds⟩
    · exact .inr (.inl ⟨w, d, text, hw, ha, by simp only [r, hc, hcd]⟩)
    · exact .inr (.inr ⟨ls, msg, hs, hne, hout, by simp only [r, hc, hcd]⟩)
  · obtain ⟨plan, ps, -, hleaves, -, -, hps⟩ := hacc
    refine .inl ⟨d, some h', hc, hleaves, fun dt hv hn => Classical.byContradiction fun hne => ?_⟩
    subst hD
    exact hps.not_realized_graph R G hsources hv hn
      (realized_certifySeed hL hv ((Tamalean.Metatheory.Refutation.Seed.seedOf_spec S.closed hv.1).mp hne))

end Tamalean.Metatheory.Refutation.Search
