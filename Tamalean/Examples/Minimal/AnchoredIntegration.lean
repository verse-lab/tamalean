import Tamalean.Core.Proof.Sources.AtomicSourcesSound
import Tamalean.Core.Proof.Sources.KeyedExtractionSound
import Tamalean.Core.Proof.Sources.ConstructorSourcesSound
import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Examples.Minimal.AnchoredSources
import Tamalean.Examples.Minimal.NonceSources
import Tamalean.Examples.Minimal.RefutationPlans

/-!
# The derived sources, integrated into MinimalPSK

The two hand-written ciphertext `KD` refinements in `NonceSources.lean` each rest on a
protocol-specific extraction argument (`firstCiphertext_KD_source_Out`,
`secondCiphertext_KD_source_Out`, and the `ExtractionPath` inductive they share).  Here they are
replaced by the **framework's** anchored source, and every other hand-written refinement by a
derived one.  Nothing in this file is written for MinimalPSK: the sources are the core's
(`Tamalean.Core.RegistrySources`), derived from the registry — which ciphertexts to anchor, from
the rules' `Out` conclusions, and which rule variables hold names, from the fixpoint over fact
positions — and the registry checks they rest on are one `decide`.

The `tamarin_theory` frontend registers the flat list, `derivedDefaultSources`, as the
registry's `DefaultSources` (`MinimalPSK.lean`).  `minimalPSKSourcesFlat` names it here.
`minimalPSKSourcesAnchored` is the older, non-flat list, assembled from the same core pieces.
The end of the file re-proves the protocol's real properties against both, reusing the
**existing plans verbatim** — the derived sources have the branch structure of the hand-written
ones, so nothing downstream changes.
-/

namespace Tamalean.Examples.Minimal.AnchoredIntegration

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker
  Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Examples.Minimal.NonceSources
  Tamalean.Examples.Minimal.RefutationPlans Tamalean.Examples.Minimal.AnchoredSources
open Tamalean.Core.Refutation
open Tamalean.Examples.Minimal.Properties (nonceSecrecyProperty)

/-! ## The anchored refinements, derived -/

/-- The MinimalPSK registry is standard: the default attacker over the declared axioms, with
protocol rules that conclude no attacker fact. -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- The symbols MinimalPSK's folded carrier is argument-wise at: every non-destructor.
`AnchoredSources.theory_argwiseAt` is the carrier law at exactly these, read off the registry's
`constructorStructural` flag — and it is what the derived sources below consume now that the
carrier is no longer syntactic. -/
abbrev constructorArgwise : protocolSig.FunSym → Bool := fun f => !protocolSig.isDestructor f

/-- The registry checks the derived sources rest on, with the anchored heads `[senc]`: one
kernel `decide`. -/
theorem registry_checked :
    RegistrySources.structuralCheck registry axioms protocolRules [Fun.senc] = true := by
  decide +kernel

/-- What the check gives, one field per check. -/
theorem checked :
    RegistrySources.Checked registry axioms protocolRules constructorArgwise [Fun.senc] :=
  RegistrySources.checked_of_sourcesCheck
    (RegistrySources.structuralCheck_iff.mp registry_checked).2

/-- The derived atomicity oracle, for this registry. -/
theorem registry_oracle {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt) :
    Anchoring.AtomicOracleNorm registry (RegistrySources.registryAtomic registry) dt :=
  RegistrySources.registryAtomic_oracle registry checked.payload htr

/-- **The anchored `KD` refinements**, derived: one per ciphertext the protocol outputs, from
`i1Send`'s and `b2Send`'s `Out` conclusions, sourced by `[Out t]` alone at the decided
self-anchoring.  The gate is decided on the matched query: a query carrying a destructor
declines to the raw sources rather than claiming an anchored source it cannot justify. -/
def anchoredCipherKDSources : List (SourceRefinement registry) :=
  RegistrySources.anchoredKDSchemas registry axioms protocolRules rfl registry_standard
    checked.protocol checked.flat theory_argwiseAt registry_oracle [Fun.senc] checked.heads

theorem anchoredCipherKDSources_sound : ∀ r ∈ anchoredCipherKDSources, r.Sound :=
  RegistrySources.anchoredKDSchemas_sound registry axioms protocolRules rfl registry_standard
    checked.protocol checked.flat theory_argwiseAt registry_oracle [Fun.senc] checked.heads

/-- They are the two ciphertext patterns, in rule order. -/
example : anchoredCipherKDSources.map (·.pattern) =
    [.KD (sencP (pairP (constP "1") (mv 4)) (mv 3)),
     .KD (sencP (pairP (constP "2") (hashP (mv 4))) (mv 3))] := by decide +kernel

/-! ## The derived atomic `KU` refinement

`Tamalean.Core.AtomicSources` derives the honest-fresh `KU` source generically: guarded by the
context recording an `Fr`-consumption under a non-`gen_fresh` rule, the only surviving producer
is the `KD → KU` coercion (Tamarin's three-case `!KU(~t)` source, with the `fresh` case
discharged up front by `fresh_consumed_unique` and `pub`/constructors excluded by freshness).
Only the registry facts `Standard` and `frFromFresh` are needed — both by `decide`. -/

/-- The generic atomic `KU` refinement, instantiated on MinimalPSK. -/
def derivedHonestFreshKUSources : SourceRefinement registry :=
  Tamalean.Core.AtomicSources.honestFreshKUSources_of_constructors registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide))

theorem derivedHonestFreshKUSources_sound : derivedHonestFreshKUSources.Sound :=
  Tamalean.Core.AtomicSources.honestFreshKUSources_of_constructors_sound registry
    registry_standard (GRuleRegistry.frFromFresh_of_B checked.frFresh)

/-! ## The derived compound `KU` refinement

The two hand-written ciphertext `KU` refinements are subsumed by the framework's
`derivedAlternatives` (coerce from `KD`, construct from the parts): both protocol ciphertexts
are `senc`-headed, so a single `senc`-shaped schema replaces them.  The derived construct case
carries one more ingredient than the hand-written ones did (`KU` of the payload, alongside
`KU` of the key) — reductions address facts by pattern, so the plans are unaffected by the
extra materialized constraint. -/

/-- Derived sources for any `senc`-headed `KU` query — replaces
`firstCipherKUSources` and `secondCipherKUSources`. -/
def sencKUDerivedSources : SourceRefinement registry where
  pattern := .KU (sencP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let query := GFactPattern.KU (sencP s k)
    let raw := registry.rawSources query
    if hgate : derivedGateAlong registry constructorArgwise query = true then
      { raw with
          refined := some (derivedRefinement_along registry registry_standard
            theory_argwiseAt query hgate) }
    else raw

theorem sencKUDerivedSources_sound : sencKUDerivedSources.Sound := by
  intro σ
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact derivedRefinement_along_sound registry registry_standard theory_argwiseAt _ h

/-! ## The derived atomic `KD` refinement

The last hand-written refinement falls: `Tamalean.Core.DerivedSources.Keyed.derivedFreshKD`
computes the honest-fresh `KD` cases **from the registry** — one case per reachable
metavariable position of an output, with the keys collected along the deconstruction chain,
the freshness gate dropping cases whose producing rule cannot have consumed the queried
resource (`fresh_consumed_unique`), and the recorded `premiseAt` view pinning the rule's
parameters.  On MinimalPSK this reproduces the hand-written case structures exactly: a nonce
query yields `[Out t]` and `[Out (senc(⟨'1',t⟩, ?psk)), KU ?psk]` with the psk pinned to the
context's `setupI` view, and a registered-psk query yields `[Out t]` alone.  Every hypothesis
is a registry `decide`, the atomicity oracle included: it is derived from the registry
(`RegistrySources.registryAtomic_oracle`). -/

/-- The derived atomic `KD` refinement, instantiated on MinimalPSK: the core's
`freshKDSchema` at the derived atomicity flags. -/
def derivedHonestFreshKDSources : SourceRefinement registry :=
  RegistrySources.freshKDSchema registry axioms protocolRules rfl checked.protocol checked.decon
    checked.payload checked.keyedFlat theory_argwiseAt checked.posWF
    (RegistrySources.registryAtomic registry) checked.collect registry_oracle
    (GRuleRegistry.frFromFresh_of_B checked.frFresh)

theorem derivedHonestFreshKDSources_sound : derivedHonestFreshKDSources.Sound :=
  RegistrySources.freshKDSchema_sound registry axioms protocolRules rfl checked.protocol
    checked.decon checked.payload checked.keyedFlat theory_argwiseAt checked.posWF
    (RegistrySources.registryAtomic registry) checked.collect registry_oracle
    (GRuleRegistry.frFromFresh_of_B checked.frFresh)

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

/-- `minimalPSKSources` with both hand-written ciphertext `KD` refinements replaced by the
derived anchored ones, and the hand-written honest-fresh `KU` refinement replaced by the derived
atomic one, both ciphertext `KU` refinements by the derived compound one, and the honest-fresh
`KD` refinement by the keyed-extraction one.  **Every entry is derived**: no hand-written
source lemma remains. -/
def minimalPSKSourcesAnchored : List (SourceRefinement registry) :=
  anchoredCipherKDSources
    ++ [sencKUDerivedSources, derivedHonestFreshKUSources, derivedHonestFreshKDSources]

theorem minimalPSKSourcesAnchored_sound : ∀ r ∈ minimalPSKSourcesAnchored, r.Sound := by
  simp only [minimalPSKSourcesAnchored, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false]
  rintro r (hr | rfl | rfl | rfl)
  · exact anchoredCipherKDSources_sound r hr
  · exact sencKUDerivedSources_sound
  · exact derivedHonestFreshKUSources_sound
  · exact derivedHonestFreshKDSources_sound

instance : CertifiedSources minimalPSKSourcesAnchored := ⟨minimalPSKSourcesAnchored_sound⟩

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

/-! ## The properties, re-proved against the derived source

Same plans, same tactics as `CheckVsCheckOpen` / `HybridChecks` — only the source list differs.
That the plans need no edit is the point: the derived source is a drop-in for the hand-written
one, down to its branch structure. -/

set_option maxRecDepth 8000 in
/-- **Nonce secrecy**, fully reified — the whole refutation in one kernel `decide`, now with the
ciphertext sources derived rather than hand-proved. -/
theorem secrecy_check_anchored : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlan using minimalPSKSourcesAnchored

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Nonce secrecy** again through the design-3 hybrid checker: decidable spine, native
leaves. -/
theorem secrecy_check_open_anchored : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShort using minimalPSKSourcesAnchored

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)** — the headline property, on the derived
source. -/
theorem noninjective_agreement_A_ordered_anchored :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAOrderedPlanShort using minimalPSKSourcesAnchored

/-! ## The flat source list and the shortened plans

Flattening + pruning together: the anchored flat `KU` schema
(`RegistrySources.anchoredKUFlatSchema`) fuses the `KU → KD → Out` cipher chase into one node
(`anchoredKUFlat_along`); the flat atomic `KU` schema (`RegistrySources.freshKUFlatSchema`)
fuses the atomic `KU → KD` hop (`derivedFreshKUFlat_along`); and the pruned `checkPlan`
acceptance lets the plans omit every branch the contra closer discharges. -/

/-- The flat source list: all derived (`RegistrySources.derivedDefaultSources`), with the
knowledge-chase hops fused.  `KU(senc(…))` is received in an output or constructed
(`anchoredKUFlat_along`, for every head the anchoring walk accepts — here `senc`); the two
ciphertexts' `KD` are anchored; `KU` of every other constructor application, a pair or a hash, is
constructed from its arguments or extracted from an output at a position that could be the
query (`compoundKUSchemas`, `Tamalean.Engine.Proof.Sources.ConstructorSources`); and the catch-all
atomic `KU` and `KD` schemas come last, after the constructor schemas they would otherwise
shadow.  For `KU(<'1', x>)` the constructor schema is Tamarin's split into `KU('1')` and
`KU(x)`, plus the coercion of the pair the attacker decrypts out of the first message, which
Tamarin's normal form rules out and Tamalean's traces do not. -/
def minimalPSKSourcesFlat : List (SourceRefinement registry) :=
  RegistrySources.derivedDefaultSourcesStructural registry axioms protocolRules [Fun.senc] rfl
    registry_checked

instance : CertifiedSources minimalPSKSourcesFlat :=
  ⟨RegistrySources.derivedDefaultSourcesStructural_sound registry axioms protocolRules [Fun.senc]
    rfl registry_checked⟩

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

set_option maxRecDepth 8000 in
/-- **Nonce secrecy** against the flat sources with the flattened + pruned plan. -/
theorem secrecy_check_flat : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlanFlat using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Nonce secrecy**, hybrid: flattened + pruned spine, same three open leaves. -/
theorem secrecy_check_open_flat : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check_open nonceSecrecyFullPlanShortFlat using minimalPSKSourcesFlat

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
/-- **Ordered noninjective agreement (initiator)**, flattened + pruned. -/
theorem noninjective_agreement_A_ordered_flat :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j & #j < #i)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check_open noninjectiveAgreementAOrderedPlanFlatShort using minimalPSKSourcesFlat

#print axioms secrecy_check_anchored
#print axioms secrecy_check_open_anchored
#print axioms noninjective_agreement_A_ordered_anchored
#print axioms secrecy_check_flat
#print axioms secrecy_check_open_flat
#print axioms noninjective_agreement_A_ordered_flat

end Tamalean.Examples.Minimal.AnchoredIntegration
