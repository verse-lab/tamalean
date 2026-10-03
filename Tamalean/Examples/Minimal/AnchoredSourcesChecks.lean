import Tamalean.Examples.Minimal.AnchoredSources

/-!
# MinimalPSK: the anchoring check, pinned down

The derived atomicity flags of MinimalPSK's rules, and the registry check of
`Tamalean/Examples/Minimal/AnchoredSources.lean` on the heads it rejects.
-/

namespace Tamalean.Examples.Minimal.AnchoredSourcesChecks

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.NonceSecrecy Tamalean.Examples.Minimal.Properties
open Tamalean.Examples.Minimal.AnchoredSources Tamalean.Core.RegistrySources

/-- The derived atomicity flags: `registerPsk`'s `~psk`, `i1Send`'s `~n`, and every variable read
from a fresh position, such as the `psk` that `revealPsk`, `initA` and `initB` read from
`!Psk(A, B, psk)`. -/
example :
    (FreshPositions.freshPositions registry.rules).map (fun e => (protocolSig.factName e.1, e.2))
    = [("Psk", 2), ("Setup_I", 1), ("Setup_I", 3), ("Setup_R", 1), ("Setup_R", 3),
       ("St_I_1", 1), ("St_I_1", 3), ("St_I_1", 4), ("St_R_1", 1), ("St_R_1", 3),
       ("St_R_2", 1), ("St_R_2", 3), ("St_I_2", 1), ("St_I_2", 3), ("St_I_2", 4)] := by
  decide +kernel

/-! ### The check is not vacuous

`senc` passes, but `pair` and `hash` do not — and rightly so: `sdec` exposes the payload pair of
either output, and `snd` then exposes `h(n)`.  Flagging only the variables a side condition
makes fresh fails too, since `revealPsk`'s bare `Out(?2)` becomes an unbounded wildcard: the
fresh position of `!Psk` is load-bearing.  So the anchored heads are exactly `[senc]`.

They run on the same `outputsSafeAlong` the two decided theorems consume, so a failure here
is a failure of the real check. -/

section Regression
open Tamalean.Core.Anchoring

example : outputsSafeAlong registry axioms (registryAtomic registry) Fun.pair
    (fun f => !protocolSig.isDestructor f) = false := by decide +kernel
example : outputsSafeAlong registry axioms (registryAtomic registry) Fun.h
    (fun f => !protocolSig.isDestructor f) = false := by decide +kernel
example : outputsSafeAlong registry axioms
    (fun R x => R.sideConditions.any (fun c => match c with
      | .isFresh (.metaVar y) => decide (y = x) | _ => false)) Fun.senc
    (fun f => !protocolSig.isDestructor f) = false := by decide
example : anchoredHeads registry axioms (fun f => !protocolSig.isDestructor f) = [Fun.senc] := by
  decide +kernel

/-- The migrated carrier does **not** normalize to the identity: `sdec(senc(m,k),k)` really
reduces, so the pattern-local gate — not an identity-normalizing short-circuit — is what
carries the decision. -/
example : registry.theory.normTerm
    (.func Fun.sdec [.func Fun.senc [.const "m", .const "k"], .const "k"]) = .const "m" := by
  decide

end Regression

end Tamalean.Examples.Minimal.AnchoredSourcesChecks
