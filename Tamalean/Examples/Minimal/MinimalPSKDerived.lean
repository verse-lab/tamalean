import Tamalean.Examples.Minimal.AnchoredIntegration

/-!
# MinimalPSK: the derived sources, pinned down

The source lists `Tamalean/Examples/Minimal/AnchoredIntegration.lean` derives for MinimalPSK,
computed: their patterns, the cases the keyed `KD` and the constructor `KU` schemas produce in
plan-shaped contexts, and the agreement of the derived ciphertext source with the hand-written one
(`Tamalean/Examples/Minimal/NonceSources.lean`).
-/

namespace Tamalean.Examples.Minimal.MinimalPSKDerived

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
open Tamalean.Examples.Minimal.NonceSources Tamalean.Examples.Minimal.AnchoredSources
open Tamalean.Examples.Minimal.AnchoredIntegration
open Tamalean.Core.Refutation

/-- They are the two ciphertext patterns, in rule order. -/
example : anchoredCipherKDSources.map (·.pattern) =
    [.KD (sencP (pairP (constP "1") (mv 4)) (mv 3)),
     .KD (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3))] := by decide +kernel

section KDRegression
open Tamalean.Core.DerivedSources.Keyed

/-! ### The derived cases, pinned down

In plan-shaped contexts the derived refinement computes **exactly** the hand-written case
structures: the nonce query gets the received case and the pinned cipher-extraction case; the
registered psk collapses to the received case alone (the freshness gate at work). -/

/-- A plan-shaped context at a nonce-`KD` node: `Fr(?2)` consumed at slot 3 by `i1Send`,
whose `setupI` premise view is recorded. -/
private def nonceKDCtx : Ctx protocolSig :=
  [.frPremise (mv 2) ⟨3⟩, .ruleAt i1Send ⟨3⟩,
   .premiseAt (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]) ⟨3⟩,
   .factInState (.KD (mv 2)) ⟨4⟩]

/-- A psk-`KD` node: `Fr(?7)` consumed at slot 5 by `registerPsk`. -/
private def pskKDCtx : Ctx protocolSig :=
  [.frPremise (mv 7) ⟨5⟩, .ruleAt registerPsk ⟨5⟩,
   .factInState (.KD (mv 7)) ⟨6⟩]

example : (freshKDCases registry axioms (mv 2) i1Send ⟨3⟩ nonceKDCtx).map
    FactSourceCase.ingredientFacts
  = [[.Out (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 7)), .KU (mv 7)]] := by decide +kernel

example : (freshKDCases registry axioms (mv 7) registerPsk ⟨5⟩ pskKDCtx).map
    FactSourceCase.ingredientFacts
  = [[.Out (mv 7)]] := by decide +kernel

end KDRegression

/-! ### The derived source really is the hand-written one

Not just "same shape" as prose: the alternatives agree on the nose, ingredient facts and all.
Only the `description` string differs, and the checker never reads it. -/

example (s k : protocolSig.GTermPattern) (ctx : Ctx protocolSig) :
    (some (RegistrySources.anchoredKDCases (firstCipherP s k))).map
        (List.map FactSourceCase.ingredientFacts)
      = (firstCipherKDAlternatives s k ctx).map
        (List.map FactSourceCase.ingredientFacts) := rfl

example (s k : protocolSig.GTermPattern) (ctx : Ctx protocolSig) :
    (some (RegistrySources.anchoredKDCases (secondCipherP s k))).map
        (List.map FactSourceCase.ingredientFacts)
      = (secondCipherKDAlternatives s k ctx).map
        (List.map FactSourceCase.ingredientFacts) := rfl

/-- The frontend registered exactly this list as the registry's default (`MinimalPSK.lean`):
every tactic front-end (`certify`, `refute_enter`, `chase`, `certify_leaf`, …) works without a
`using` clause wherever the model is imported; an explicit `using refs` still overrides. -/
example : (DefaultSources.sources : List (SourceRefinement registry)) = minimalPSKSourcesFlat :=
  rfl

/-- The schemas, in order. -/
example : minimalPSKSourcesFlat.map (·.pattern) =
    [.KU (sencP (mv 0) (mv 1)),
     .KD (sencP (pairP (constP "1") (mv 4)) (mv 3)),
     .KD (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3)),
     .KU (hashP (mv 0)), .KU (sencP (mv 0) (mv 1)), .KU (pairP (mv 0) (mv 1)),
     .KU (mv 0), .KD (mv 0)] := by decide +kernel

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

example : (compoundKUCases registry axioms .pair [constP "1", mv 2] pairKUCtx).map
    FactSourceCase.ingredientFacts
  = [[.KU (constP "1"), .KU (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 6)), .KU (mv 6)]] := by decide +kernel

example : (compoundKUCases registry axioms .h [mv 2] hashKUCtx).map
    FactSourceCase.ingredientFacts
  = [[.KU (mv 2)],
     [.Out (secondCipherP (mv 2) (mv 6)), .KU (mv 6)]] := by decide +kernel

example : (compoundKUCases registry axioms .pair [constP "3", mv 2] pair3KUCtx).map
    FactSourceCase.ingredientFacts
  = [[.KU (constP "3"), .KU (mv 2)]] := by decide +kernel

example : (compoundKUCases registry axioms .pair [mv 1, mv 2] pairAnyKUCtx).map
    FactSourceCase.ingredientFacts
  = [[.KU (mv 1), .KU (mv 2)],
     [.Out (firstCipherP (mv 2) (mv 6)), .KU (mv 6)],
     [.Out (secondCipherP (mv 7) (mv 6)), .KU (mv 6)]] := by decide +kernel

end ConstructorKURegression

end Tamalean.Examples.Minimal.MinimalPSKDerived
