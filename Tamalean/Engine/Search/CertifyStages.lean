module

public import Tamalean.Engine.Search.SearchGoals
public import Tamalean.Engine.Search.SliceHandOff

/-!
# What the search answers `certify`, in stages

`certify` and `certify_all_traces` take the search's answer from one function: `certifyData` or
`allTracesData` runs the search, settles the plan it found (`settleChain`, `foundStep`), gives
that plan an explicit leaf for every case with its hints, and encodes it (`leafPlanData`).  The
stages here are the same computation, cut where the tactics need it: the search, which answers a
trace or a failure at once, and else that it found a plan (`certifyStaged`, `allTracesStaged`);
settling that plan (`CertifyStaged.found`); and the plan with explicit leaves, encoded
(`SettledPlan.encode`).  The tactics time each stage (`tamalean.timePhases`), and under
`tamalean.check "none"` they run the search alone.

Run through, the stages give `certifyData`'s and `allTracesData`'s answer
(`certifyStaged_finish`, `allTracesStaged_finish`), so the statements about those
(`Metatheory/Search/CertifyData.lean`, `Metatheory/Search/Completeness.lean`) are about what the tactics run.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A plan the search found, settled**: its number of nodes (`planSize`), which is computed
with it, and the rest of the answer, the plan with an explicit leaf for every case and the leaves
hinted, encoded (`leafPlanData`), computed when it is asked for. -/
structure SettledPlan where
  /-- The settled plan's number of nodes. -/
  nodes : Nat
  /-- The answer: the plan with explicit, hinted leaves, encoded, or why it cannot be. -/
  encode : Unit → CertifyD
  /-- The pieces of the plan with their frames, where the settling computed them with it
  (`sliceSettled`), for the framed check of the goal; untrusted data, as the answer. -/
  framed : Unit → Option SliceHanded := fun _ => none
  /-- Where the settling proposed a framed answer and the answer is the search's own settling's
  instead (`guardedSettling`, `FramedGuard.lean`), why: for the trace. -/
  fallback : Unit → Option String := fun _ => none
  deriving Inhabited

/-- **What the search answers, in stages**: a trace or a failure, at once; or that it found a
plan, which is settled when it is asked for (`settle`). -/
inductive CertifyStaged where
  /-- A trace, or a failure: the answer as it is. -/
  | answered (d : CertifyD)
  /-- The search found a plan, settled when it is asked for. -/
  | found (settle : Unit → SettledPlan)
  deriving Inhabited

/-- The answer the stages give, run through. -/
def CertifyStaged.finish : CertifyStaged → CertifyD
  | .answered d => d
  | .found settle => (settle ()).encode ()

/-- **The plan the search found at `ctx`, settled** as `synthPlanUntil` settles it at the root
(`settleChain`), with its number of nodes, and encoded as `certifyData` encodes a plan. -/
def settledPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Thunk (FoundPlan Sig)) : SettledPlan :=
  let plan := settleChain registry D (Supply.ofCtx ctx) ctx p.get
  { nodes := planSize plan
    encode := fun _ =>
      match leafPlanData registry D ctx plan with
      | .ok d => .plan d
      | .error e => .failure s!"the synthesized plan: {e}" }

/-- **`certifyData`, in stages**: the one search (`goUntil`, as `synthPlanUntil` runs it), with
`leafTake`; a trace or a failure as `certifyData` answers them, and else the plan the search
found, settled and encoded when it is asked for (`settledPlan`). -/
def certifyStaged (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String) :
    CertifyStaged :=
  let X := StateSpec.indexed registry D
  let S := X.start (Supply.ofCtx ctx) ctx {}
  match goUntil X (leafTake registry D want) none fuel S (decideStep X S) with
  | .error (_, w) =>
      .answered <| match encodeWitness w with
        | some d => .trace d (String.intercalate "\n" (renderTrace registry w))
        | none => .failure "the trace built from a leaf could not be encoded"
  | .ok (.ok p, _) => .found fun _ => settledPlan registry D ctx p
  | .ok (.error leaves, _) =>
      let seeded := ReusableLemma.seededFormulas lemmas ctx
      -- as `certifyData` reports a failure
      let rejected := want.bind fun want =>
        (leaves.find? (!·.fuelOut)).map fun l => (want, leafTrace registry D want l)
      let (extra, reported) := match rejected with
        | some (want, .error e) =>
            ([s!"{want.noun} extraction: {e}", gapNote], stuckFailure registry D seeded leaves)
        | _ => ([], pickFailure registry D seeded leaves)
      .answered (.failure (failureReport registry D fuel raise probablyFalse extra reported))

/-- **`allTracesData`, in stages**: the one search (`goUntil`, as `synthPlanUntil` runs it), with
`firstLeafStop`; a failure as `allTracesData` answers it, and else the plan the search found,
settled and encoded when it is asked for (`settledPlan`). -/
def allTracesStaged (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (probablyFalse : List String) : CertifyStaged :=
  let X := StateSpec.indexed registry D
  let S := X.start (Supply.ofCtx ctx) ctx {}
  match goUntil X firstLeafStop none fuel S (decideStep X S) with
  | .error (l, ()) =>
      .answered (.failure (failureReport registry D fuel raise probablyFalse [stoppedNote]
        (pickFailure registry D (ReusableLemma.seededFormulas lemmas ctx) [l])))
  | .ok (.ok p, _) => .found fun _ => settledPlan registry D ctx p
  | .ok (.error leaves, _) =>
      .answered (.failure (failureReport registry D fuel raise probablyFalse []
        (pickFailure registry D (ReusableLemma.seededFormulas lemmas ctx) leaves)))

/-- **The stages of `certifyData`, run through, give its answer.** -/
theorem certifyStaged_finish (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String) :
    (certifyStaged registry D lemmas fuel ctx raise want probablyFalse).finish =
      certifyData registry D lemmas fuel ctx raise want probablyFalse := by
  unfold certifyStaged certifyData synthPlanUntil
  dsimp only
  generalize goUntil (registry := registry) _ _ _ _ _ _ = g
  rcases g with ⟨_, w⟩ | ⟨_ | p, _⟩ <;> rfl

/-- **The stages of `allTracesData`, run through, give its answer.** -/
theorem allTracesStaged_finish (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (probablyFalse : List String) :
    (allTracesStaged registry D lemmas fuel ctx raise probablyFalse).finish =
      allTracesData registry D lemmas fuel ctx raise probablyFalse := by
  unfold allTracesStaged allTracesData synthPlanUntil
  dsimp only
  generalize goUntil (registry := registry) _ _ _ _ _ _ = g
  rcases g with ⟨_, ⟨⟩⟩ | ⟨_ | p, _⟩ <;> rfl

end Tamalean.Engine.Refutation.Search
