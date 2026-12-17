module

public import Tamalean.Metatheory.Normalized.Providers
public import Tamalean.Metatheory.Normalized.WitnessSound
public import Tamalean.Examples.Minimal.ExampleTraces
public import Tamalean.Test.Search.LeafMoves
meta import Tamalean.Metatheory.Normalized.Providers
meta import Tamalean.Metatheory.Normalized.WitnessSound
meta import Tamalean.Examples.Minimal.ExampleTraces
meta import Tamalean.Test.Search.LeafMoves

/-!
# The provider assignment of a trace

`Providers dt π` (`Tamalean/Metatheory/Normalized/Providers.lean`) gives every premise of a trace an
earlier conclusion with its fact, no linear conclusion twice.  Here, by `decide +kernel`:

* MinimalPSK's 17-step happy path (`ExampleTraces.HappyPath`) with its providers written out,
  which `providersB` accepts: the persistent `!Psk` that `registerPsk` concludes supplies two
  premises, every linear conclusion at most one.  Assignments with a wrong fact, a later provider
  or a missing premise are rejected;
* a trace of `Twice` (`Tamalean/Test/Search/LeafMoves.lean`), whose two `Use` steps each consume
  a `St($A)` that a `Start` concludes: it has a provider assignment, and the one that gives both
  `Use` steps the first `Start`'s `St($A)` is rejected.  On every provider assignment of the
  trace, that `St($A)` supplies at most one of them (`Providers.linear_supplies_one`), which is
  what an edge will use to identify the two consumers of one linear fact;
* a premise has one provider (`Providers.provider_unique`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Semantics.Providers

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Witness Tamalean.Engine.Witness

/-! ## The happy path -/

section HappyPath

open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.ExampleTraces.HappyPath

/-- The happy path is a trace of MinimalPSK. -/
theorem happyPath_trace : registry.DetailedTraces happyPath :=
  traces_of_replayD (by decide +kernel)

/-- **The providers of the happy path**: `(j, l) ↦ (i, k)` when conclusion `k` of step `i`
supplies premise `l` of step `j`.  The steps are `0 fr`, `1 registerPsk`, `2 fr`, `3 initA`,
`4 fr`, `5 initB`, `6 fr`, `7 i1Send`, `8 irecv`, `9 coerce`, `10 isend`, `11 r1Receive`,
`12 b2Send`, `13 irecv`, `14 coerce`, `15 isend`, `16 a2Receive`. -/
def happyProviders (j l : Nat) : Option (Nat × Nat) :=
  [ -- `registerPsk` takes the `Fr(~psk)` of step 0
    ((1, 0), (0, 0)),
    -- `initA` and `initB` take a fresh name each, and both read the one `!Psk` of step 1
    ((3, 0), (2, 0)), ((3, 1), (1, 0)), ((5, 0), (4, 0)), ((5, 1), (1, 0)),
    -- `i1Send` takes `Setup_I` and the nonce
    ((7, 0), (3, 0)), ((7, 1), (6, 0)),
    -- the attacker relays the first message: `Out`, `KD`, `KU`
    ((8, 0), (7, 1)), ((9, 0), (8, 0)), ((10, 0), (9, 0)),
    -- `r1Receive` takes `Setup_R` and the `In`; `b2Send` takes its state
    ((11, 0), (5, 0)), ((11, 1), (10, 0)), ((12, 0), (11, 0)),
    -- the attacker relays the reply
    ((13, 0), (12, 1)), ((14, 0), (13, 0)), ((15, 0), (14, 0)),
    -- `a2Receive` takes `St_I_1` and the `In`
    ((16, 0), (7, 0)), ((16, 1), (15, 0))].lookup (j, l)

/-- They are a provider assignment of the happy path. -/
theorem happyProviders_providers : Providers happyPath happyProviders :=
  providers_of_providersB (by decide +kernel)

/-- `happyProviders` with premise `(j, l)` given the provider `ik` instead. -/
private def redirect (j l : Nat) (ik : Option (Nat × Nat)) (j' l' : Nat) : Option (Nat × Nat) :=
  if j' = j ∧ l' = l then ik else happyProviders j' l'

-- a wrong fact: `a2Receive`'s `St_I_1` taken from `r1Receive`'s `St_R_1`
example : providersB happyPath (redirect 16 0 (some (11, 0))) = false := by decide +kernel
-- a provider that is not earlier: `irecv` at step 8 receiving the `Out` of step 12
example : providersB happyPath (redirect 8 0 (some (12, 1))) = false := by decide +kernel
-- a premise without a provider: `initA`'s `!Psk`
example : providersB happyPath (redirect 3 1 none) = false := by decide +kernel
-- a position that is no premise may have anything
example : providersB happyPath (redirect 3 2 (some (16, 0))) = true := by decide +kernel

/-- **A premise has one provider**: whatever supplies `initA`'s `!Psk` is `registerPsk`'s. -/
example {i k : Nat} (h : happyProviders 3 1 = some (i, k)) : i = 1 ∧ k = 0 :=
  Providers.provider_unique h (by decide +kernel)

end HappyPath

/-! ## Two consumers of one linear fact -/

section Twice

open Tamalean.Test.Search.LeafMoves.Twice

/-- Two `Start` steps conclude `St($A)`, then two `Use` steps consume it. -/
private def twice : GDetailedTrace protocolSig := traceOfD registry <| ofNamed registry
  [("fr", [.fresh 0]), ("Start", [.fresh 0, .const "A"]),
   ("fr", [.fresh 1]), ("Start", [.fresh 1, .const "A"]),
   ("Use", [.const "A"]), ("Use", [.const "A"])]

private theorem twice_trace : registry.DetailedTraces twice :=
  traces_of_replayD (by decide +kernel)

/-- The fact both `Use` steps consume. -/
private def stA : GFact protocolSig := .ProtoFact .St [.const "A"]

example : twice.conclusion? 1 0 = some stA ∧ twice.conclusion? 3 0 = some stA ∧
    twice.premise? 4 0 = some stA ∧ twice.premise? 5 0 = some stA := by decide +kernel

/-- The trace has a provider assignment. -/
example : ∃ π, Providers twice π := providers_exist twice_trace

/-- Each `Use` takes the `St($A)` of its own `Start`. -/
private def twiceProviders (j l : Nat) : Option (Nat × Nat) :=
  [((1, 0), (0, 0)), ((3, 0), (2, 0)), ((4, 0), (1, 0)), ((5, 0), (3, 0))].lookup (j, l)

example : Providers twice twiceProviders := providers_of_providersB (by decide +kernel)

/-- Both `Use` steps take the first `Start`'s `St($A)`: rejected, it is linear. -/
example : providersB twice (fun j l => if j = 5 ∧ l = 0 then some (1, 0) else twiceProviders j l) =
    false := by decide +kernel

/-- **A linear conclusion supplies at most one premise**: on every provider assignment of the
trace, the `St($A)` of the first `Start` supplies at most one of the two `Use` steps. -/
example {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers twice π)
    (h₄ : π 4 0 = some (1, 0)) : π 5 0 ≠ some (1, 0) := fun h₅ => by
  have := hπ.linear_supplies_one (f := stA) (g := stA) (g' := stA) (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) h₄ h₅
  omega

end Twice

end Tamalean.Test.Semantics.Providers
