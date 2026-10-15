import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: the derived sources, pinned down

The sources the frontend derives from MinimalPSK's registry and registers as its
`DefaultSources` (`Tamalean.Core.RegistrySources`), computed: the registry checks they rest on
(the fact positions that hold a fresh name, the heads the anchoring accepts and those it
rejects), their patterns, and the cases the keyed `KD` and the constructor `KU` schemas
produce in the contexts a refutation reaches.
-/

namespace Tamalean.Test.Sources.MinimalPSKDerived

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Core.Refutation Tamalean.Core.RegistrySources

/-- The first message, `senc(<'1', t>, k)`. -/
private def firstCipherP (t k : protocolSig.GTermPattern) : protocolSig.GTermPattern :=
  sencP (pairP (constP "1") t) k

/-- The second message, `senc(<'2', h(t)>, k)`. -/
private def secondCipherP (t k : protocolSig.GTermPattern) : protocolSig.GTermPattern :=
  sencP (pairP (constP "2") (hashP t)) k

/-! ## The registry checks -/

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

They run on the same `outputsSafeAlong` the derived sources' certificate consumes, so a failure
here is a failure of the real check. -/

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

/-- The carrier does **not** normalize to the identity: `sdec(senc(m,k),k)` really reduces, so
the pattern-local gate — not an identity-normalizing short-circuit — is what carries the
decision. -/
example : registry.theory.normTerm
    (.func Fun.sdec [.func Fun.senc [.const "m", .const "k"], .const "k"]) = .const "m" := by
  decide

end Regression

/-! ## The default sources -/

/-- The frontend registered the derived list, with the anchored head `senc`, as the registry's
default (`MinimalPSK.lean`): every tactic front-end (`certify`, `refute_enter`, `chase`,
`certify_leaf`, …) works without a `using` clause wherever the model is imported; an explicit
`using refs` still overrides. -/
example : (DefaultSources.sources : List (SourceRefinement registry)) =
    derivedDefaultSourcesStructural registry axioms protocolRules [Fun.senc] rfl
      registry_sourcesCheck := rfl

/-- The schemas, in order: `KU(senc(…))` is received in an output or constructed; the two
ciphertexts' `KD` are anchored; `KU` of every other constructor application is constructed
from its arguments or extracted from an output; and the catch-all atomic `KU` and `KD` schemas
come last, after the constructor schemas they would otherwise shadow. -/
example : (DefaultSources.sources : List (SourceRefinement registry)).map (·.pattern) =
    [.KU (sencP (mv 0) (mv 1)),
     .KD (sencP (pairP (constP "1") (mv 4)) (mv 3)),
     .KD (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3)),
     .KU (hashP (mv 0)), .KU (sencP (mv 0) (mv 1)), .KU (pairP (mv 0) (mv 1)),
     .KU (mv 0), .KD (mv 0)] := by decide +kernel

section KDRegression
open Tamalean.Core.DerivedSources.Keyed

/-! ### The keyed `KD` cases, pinned down

In the contexts a refutation reaches, the nonce query gets the received case and the pinned
cipher-extraction case; the registered psk collapses to the received case alone (the freshness
gate at work). -/

/-- A context at a nonce-`KD` node: `Fr(?2)` consumed at slot 3 by a node of `i1Send`, with its
`setupI` premise, as a source reads it (`Ctx.sourceView`). -/
private def nonceKDCtx : Ctx protocolSig :=
  Ctx.sourceView [.node ⟨3⟩ ⟨i1Send, [mv 0, mv 5, mv 1, mv 7, mv 2]⟩,
    .factInState (.KD (mv 2)) ⟨4⟩]

/-- A psk-`KD` node: `Fr(?7)` consumed at slot 5 by a node of `registerPsk`. -/
private def pskKDCtx : Ctx protocolSig :=
  Ctx.sourceView [.node ⟨5⟩ ⟨registerPsk, [mv 7, mv 20, mv 21]⟩, .factInState (.KD (mv 7)) ⟨6⟩]

example : (freshKDCases registry axioms (mv 2) i1Send ⟨3⟩ (Supply.ofCtx nonceKDCtx)
    nonceKDCtx).map
    FactSourceCase.ingredientFacts
  = [[.Out (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 7)), .KU (mv 7)]] := by decide +kernel

example : (freshKDCases registry axioms (mv 7) registerPsk ⟨5⟩ (Supply.ofCtx pskKDCtx)
    pskKDCtx).map
    FactSourceCase.ingredientFacts
  = [[.Out (mv 7)]] := by decide +kernel

end KDRegression

section ConstructorKURegression
open Tamalean.Core.DerivedSources.Keyed

/-! ### The constructor cases, pinned down

`KU(<'1', ?2>)` — the payload of a first message — is constructed from `KU('1')` and `KU(?2)`
(Tamarin's split), or it is the pair the attacker decrypts out of an initiator's first message
under a key he knows.  `KU(h(?2))` is hashed, or decrypted out of a responder's reply.  A pair
no output contains at a reachable position, `KU(<'3', ?2>)`, has Tamarin's split alone.  For an
unconstrained pair `KU(<?1, ?2>)` both messages' payloads are cases; the first is linked to the
query's second component, and its tag `'1'`, facing the query's `?1`, binds nothing. -/

private def pairKUCtx : Ctx protocolSig := [.factInState (.KU (pairP (constP "1") (mv 2))) ⟨4⟩]
private def hashKUCtx : Ctx protocolSig := [.factInState (.KU (hashP (mv 2))) ⟨4⟩]
private def pair3KUCtx : Ctx protocolSig :=
  [.factInState (.KU (pairP (constP "3") (mv 2))) ⟨4⟩]
private def pairAnyKUCtx : Ctx protocolSig := [.factInState (.KU (pairP (mv 1) (mv 2))) ⟨4⟩]

example : (compoundKUCases registry axioms .pair [constP "1", mv 2]
    (Supply.ofCtx pairKUCtx)).map
    FactSourceCase.ingredientFacts
  = [[.KU (constP "1"), .KU (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 6)), .KU (mv 6)]] := by decide +kernel

example : (compoundKUCases registry axioms .h [mv 2] (Supply.ofCtx hashKUCtx)).map
    FactSourceCase.ingredientFacts
  = [[.KU (mv 2)],
     [.Out (secondCipherP (mv 2) (mv 6)), .KU (mv 6)]] := by decide +kernel

example : (compoundKUCases registry axioms .pair [constP "3", mv 2]
    (Supply.ofCtx pair3KUCtx)).map
    FactSourceCase.ingredientFacts
  = [[.KU (constP "3"), .KU (mv 2)]] := by decide +kernel

example : (compoundKUCases registry axioms .pair [mv 1, mv 2]
    (Supply.ofCtx pairAnyKUCtx)).map
    FactSourceCase.ingredientFacts
  = [[.KU (mv 1), .KU (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 6)), .KU (mv 6)],
     [.Out (secondCipherP (mv 7) (mv 6)), .KU (mv 6)]] := by decide +kernel

end ConstructorKURegression

end Tamalean.Test.Sources.MinimalPSKDerived
