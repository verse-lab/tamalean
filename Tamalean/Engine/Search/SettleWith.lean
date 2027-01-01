module

public import Tamalean.Engine.Search.CertifyStages

/-!
# The stages of a search, with the settling given

`certifyStaged` and `allTracesStaged` settle the plan the search found with `settledPlan`: the
search's own settling, chain by chain (`settleChain`).  The stages here are the same but for that
one stage, which is a parameter: another way to settle and encode the found plan, which the
tactics give under `tamalean.settle "slice"`: the settling by the plan's read trace
(`sliceSettled`, `SliceSettle.lean`).  With `settledPlan` they are `certifyStaged` and
`allTracesStaged` (`certifyStagedWith_settledPlan`, `allTracesStagedWith_settledPlan`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A way to settle and encode the plan the search found** at a context: `settledPlan`'s type,
its registry and criteria data given. -/
abbrev Settling (Sig : GProtocolSignature) := Ctx Sig → Thunk (FoundPlan Sig) → SettledPlan

/-- **`certifyStaged`, the found plan settled by `settled`.** -/
def certifyStagedWith (settled : Settling Sig)
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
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
  | .ok (.ok p, _) => .found fun _ => settled ctx p
  | .ok (.error leaves, _) =>
      let seeded := ReusableLemma.seededFormulas lemmas ctx
      let rejected := want.bind fun want =>
        (leaves.find? (!·.fuelOut)).map fun l => (want, leafTrace registry D want l)
      let (extra, reported) := match rejected with
        | some (want, .error e) =>
            ([s!"{want.noun} extraction: {e}", gapNote], stuckFailure registry D seeded leaves)
        | _ => ([], pickFailure registry D seeded leaves)
      .answered (.failure (failureReport registry D fuel raise probablyFalse extra reported))

/-- **`allTracesStaged`, the found plan settled by `settled`.** -/
def allTracesStagedWith (settled : Settling Sig)
    (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (probablyFalse : List String) : CertifyStaged :=
  let X := StateSpec.indexed registry D
  let S := X.start (Supply.ofCtx ctx) ctx {}
  match goUntil X firstLeafStop none fuel S (decideStep X S) with
  | .error (l, ()) =>
      .answered (.failure (failureReport registry D fuel raise probablyFalse [stoppedNote]
        (pickFailure registry D (ReusableLemma.seededFormulas lemmas ctx) [l])))
  | .ok (.ok p, _) => .found fun _ => settled ctx p
  | .ok (.error leaves, _) =>
      .answered (.failure (failureReport registry D fuel raise probablyFalse []
        (pickFailure registry D (ReusableLemma.seededFormulas lemmas ctx) leaves)))

/-- With the search's own settling, the stages are `certifyStaged`. -/
theorem certifyStagedWith_settledPlan (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (want : Option (Wanted Sig)) (probablyFalse : List String) :
    certifyStagedWith (settledPlan registry D) registry D lemmas fuel ctx raise want
        probablyFalse =
      certifyStaged registry D lemmas fuel ctx raise want probablyFalse := rfl

/-- With the search's own settling, the stages are `allTracesStaged`. -/
theorem allTracesStagedWith_settledPlan (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig)
    (raise : String) (probablyFalse : List String) :
    allTracesStagedWith (settledPlan registry D) registry D lemmas fuel ctx raise probablyFalse =
      allTracesStaged registry D lemmas fuel ctx raise probablyFalse := rfl

end Tamalean.Engine.Refutation.Search
