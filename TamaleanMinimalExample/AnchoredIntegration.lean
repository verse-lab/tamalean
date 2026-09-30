import TamaleanCore.Proof.Sources.AtomicSources
import TamaleanCore.Proof.Sources.KeyedExtraction
import TamaleanCore.Proof.Sources.ConstructorSources
import TamaleanMinimalExample.AnchoredSources
import TamaleanMinimalExample.RefutationPlans
import TamaleanMinimalExample.HybridChecks

/-!
# The derived anchored source, integrated into MinimalPSK

The two hand-written ciphertext `KD` refinements in `NonceSources.lean` each rest on a
protocol-specific extraction argument (`firstCiphertext_KD_source_Out`,
`secondCiphertext_KD_source_Out`, and the `ExtractionPath` inductive they share).  Here they are
replaced by the **framework's** anchored source: `DerivedSources.anchoredReceived_sound`, whose
only obligation is `SelfAnchored`, discharged by the `Anchoring` decision procedure.

`minimalPSKSourcesAnchored` is `minimalPSKSources` with those two entries swapped out.  The end
of the file re-proves the protocol's real properties against it, reusing the **existing plans
verbatim** — the derived source has the same single-`Out` branch structure as the hand-written
one, so nothing downstream changes.
-/

namespace TamaleanMinimalExample.AnchoredIntegration

open TamaleanCore TamaleanCore.DerivedSources TamaleanCore.Refutation.Checker
  TamaleanMinimalExample.MinimalPSK TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.NonceSources
  TamaleanMinimalExample.RefutationPlans TamaleanMinimalExample.AnchoredSources
open TamaleanCore.Refutation

/-! ## The anchored refinement, instantiated -/

/-- The MinimalPSK registry is standard: the default attacker over the declared axioms, with
protocol rules that conclude no attacker fact. -/
theorem registry_standard : registry.Standard :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

/-- The symbols MinimalPSK's folded carrier is argument-wise at: every non-destructor.
`AnchoredSources.theory_argwiseAt` is the carrier law at exactly these, read off the registry's
`constructorStructural` flag — and it is what the derived sources below consume now that the
carrier is no longer syntactic. -/
abbrev constructorArgwise : protocolSig.FunSym → Bool := fun f => !protocolSig.isDestructor f

/-- The anchored alternatives: one case, `Out t`, no deconstruct branches. -/
def anchoredKDAlternatives (t : protocolSig.GTermPattern) (_ctx : Ctx protocolSig) :
    Option (List (FactSourceCase protocolSig)) :=
  some [{ description := "received (anchored)", ingredientFacts := [.Out t] }]

/-- **The derived `KD` refinement**, for any term the framework can see is self-anchored.  No
protocol-specific extraction reasoning appears here — `anchoredReceived_sound` supplies it.

`hgate` is what the modulo-theory anchoring lemma asks of the *query* now that the carrier is
no longer syntactic: MinimalPSK's folded carrier is `constructorStructural`, so the gate holds
of every constructor-built pattern.  It is a computation on `t`, and the two schemas below
supply it from the query they actually matched. -/
def anchoredKDRefined (t : protocolSig.GTermPattern)
    (hgate : anchoredGate registry t = true)
    (hmax : ∀ {dt : GDetailedTrace protocolSig}, registry.DetailedTraces dt →
      SelfAnchored registry dt t) :
    RefinedSources registry (.KD t) where
  alternatives := anchoredKDAlternatives t
  sound := by
    intro dt htr hfu ctx cases hcases querySlot hknow hreal
    exact anchoredReceived_sound registry registry_standard t hgate htr hfu (hmax htr)
      hcases hknow hreal

/-- The first ciphertext, sourced by the derived refinement at its decided self-anchoring.
The gate is *decided on the matched query*: for a constructor-built instantiation — every
instantiation the plans produce, a metavariable included — it holds and the refinement is
attached; a query carrying a destructor declines to the raw sources rather than claiming an
anchored source it cannot justify. -/
def anchoredFirstCipherKDSources : SourceRefinement registry where
  pattern := .KD (firstCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KD (firstCipherP s k))
    if hgate : anchoredGate registry (firstCipherP s k) = true then
      { raw with refined := some (anchoredKDRefined (firstCipherP s k) hgate
          (fun htr => firstCipher_selfAnchored_decided htr s k)) }
    else raw

/-- The second ciphertext, likewise — the *same* decided check covers it. -/
def anchoredSecondCipherKDSources : SourceRefinement registry where
  pattern := .KD (secondCipherP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KD (secondCipherP s k))
    if hgate : anchoredGate registry (secondCipherP s k) = true then
      { raw with refined := some (anchoredKDRefined (secondCipherP s k) hgate
          (fun htr => secondCipher_selfAnchored_decided htr s k)) }
    else raw

/-! ## The derived atomic `KU` refinement

`TamaleanCore.AtomicSources` derives the honest-fresh `KU` source generically: guarded by the
context recording an `Fr`-consumption under a non-`gen_fresh` rule, the only surviving producer
is the `KD → KU` coercion (Tamarin's three-case `!KU(~t)` source, with the `fresh` case
discharged up front by `fresh_consumed_unique` and `pub`/constructors excluded by freshness).
Only the registry facts `Standard` and `frFromFresh` are needed — both by `decide`. -/

/-- The generic atomic `KU` refinement, instantiated on MinimalPSK. -/
def derivedHonestFreshKUSources : SourceRefinement registry :=
  TamaleanCore.AtomicSources.honestFreshKUSources_of_constructors registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide))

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

/-! ## The derived atomic `KD` refinement

The last hand-written refinement falls: `TamaleanCore.DerivedSources.Keyed.derivedFreshKD`
computes the honest-fresh `KD` cases **from the registry** — one case per reachable
metavariable position of an output, with the keys collected along the deconstruction chain,
the freshness gate dropping cases whose producing rule cannot have consumed the queried
resource (`fresh_consumed_unique`), and the recorded `premiseAt` view pinning the rule's
parameters.  On MinimalPSK this reproduces the hand-written case structures exactly: a nonce
query yields `[Out t]` and `[Out (senc(⟨'1',t⟩, ?psk)), KU ?psk]` with the psk pinned to the
context's `setupI` view, and a registered-psk query yields `[Out t]` alone.  Every hypothesis
but the atomicity oracle is a registry `decide`. -/

open TamaleanCore.DerivedSources.Keyed in
/-- The derived atomic `KD` refinement, instantiated on MinimalPSK. -/
def derivedHonestFreshKDSources : SourceRefinement registry where
  pattern := .KD (mv 0)
  sourcesFor := fun σ =>
    let t := (mv 0).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KD t)
    if hokt : t.argwiseAlong constructorArgwise = true then
      { raw with
          refined := some (derivedFreshKD_along registry axioms protocolRules rfl
            (by decide) (by decide) (by decide) (by decide) theory_argwiseAt (by decide)
            atomicMeta (by decide) (fun htr => atomicMeta_oracle htr)
            (GRuleRegistry.frFromFresh_of_B (by decide)) t hokt) }
    else raw

section KDRegression
open TamaleanCore.DerivedSources.Keyed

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
derived anchored one, and the hand-written honest-fresh `KU` refinement replaced by the derived
atomic one, both ciphertext `KU` refinements by the derived compound one, and the honest-fresh
`KD` refinement by the keyed-extraction one.  **Every entry is now derived**: no hand-written
source lemma remains. -/
def minimalPSKSourcesAnchored : List (SourceRefinement registry) :=
  [anchoredFirstCipherKDSources, anchoredSecondCipherKDSources,
    sencKUDerivedSources, derivedHonestFreshKUSources, derivedHonestFreshKDSources]

/-! ### The derived source really is the hand-written one

Not just "same shape" as prose: the alternatives agree on the nose, ingredient facts and all.
Only the `description` string differs, and the checker never reads it. -/

example (s k : protocolSig.GTermPattern) (ctx : Ctx protocolSig) :
    (anchoredKDAlternatives (firstCipherP s k) ctx).map
        (List.map FactSourceCase.ingredientFacts)
      = (firstCipherKDAlternatives s k ctx).map
        (List.map FactSourceCase.ingredientFacts) := rfl

example (s k : protocolSig.GTermPattern) (ctx : Ctx protocolSig) :
    (anchoredKDAlternatives (secondCipherP s k) ctx).map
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

Flattening + pruning together: `sencKUFlatSources` fuses the `KU → KD → Out` cipher chase
into one node (`anchoredKUFlat`); `derivedHonestFreshKUFlatSources` fuses the atomic
`KU → KD` hop (`derivedFreshKUFlat`); and the pruned `checkPlan` acceptance lets the plans
omit every branch the contra closer discharges. -/

open TamaleanCore.DerivedSources.Keyed TamaleanCore.Anchoring in
/-- Flat cipher-`KU`: `[Out (senc s k)]` or `[KU s, KU k]`, directly. -/
def sencKUFlatSources : SourceRefinement registry where
  pattern := .KU (sencP (mv 0) (mv 1))
  sourcesFor := fun σ =>
    let s := (mv 0).subst σ.toSubst
    let k := (mv 1).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU (sencP s k))
    if hgate : derivedGateAlong registry constructorArgwise
        (.KU (.func Fun.senc [s, k])) = true then
      { raw with
          refined := some (anchoredKUFlat_along registry registry_standard theory_argwiseAt
            Fun.senc [s, k] hgate
            (fun htr => selfAnchored_of_outputsSafeAlong (ps := protocolRules) rfl (by decide)
              (by decide) theory_argwiseAt (atomicMeta_oracle htr) senc_outputs_safe)) }
    else raw

open TamaleanCore.DerivedSources.Keyed in
/-- Flat atomic `KU`: the `KD`-level cases, directly. -/
def derivedHonestFreshKUFlatSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    let t := (mv 0).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    if hokt : t.argwiseAlong constructorArgwise = true then
      { raw with
          refined := some (derivedFreshKUFlat_along registry axioms protocolRules rfl
            (by decide) (by decide) (by decide) (by decide) theory_argwiseAt (by decide)
            atomicMeta (by decide) (fun htr => atomicMeta_oracle htr)
            (GRuleRegistry.frFromFresh_of_B (by decide)) t hokt) }
    else raw

open TamaleanCore.DerivedSources.Keyed in
/-- `KU` of every other constructor application — a pair, a hash — by the generic
`compoundKUSchemas`: constructed from the arguments, or extracted from an output at a position
that could be the query (`TamaleanCore.Proof.Sources.ConstructorSources`).  For `KU(<'1', x>)` that is Tamarin's
split into `KU('1')` and `KU(x)`, plus the coercion of the pair the attacker decrypts out of the
first message, which Tamarin's normal form rules out and Tamalean's traces do not.  Every
hypothesis is a registry `decide` except the atomicity oracle. -/
def constructorKUSources : List (SourceRefinement registry) :=
  compoundKUSchemas registry axioms protocolRules rfl (by decide) (by decide) (by decide)
    (by decide) theory_argwiseAt (by decide) atomicMeta (by decide)
    (fun htr => atomicMeta_oracle htr)

section ConstructorKURegression
open TamaleanCore.DerivedSources.Keyed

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

/-- The flat source list: all derived, with the knowledge-chase hops fused.  The cipher
schemas come first, the catch-all atomic `KU` schema after the constructor schemas it would
otherwise shadow. -/
def minimalPSKSourcesFlat : List (SourceRefinement registry) :=
  [sencKUFlatSources, anchoredFirstCipherKDSources, anchoredSecondCipherKDSources]
    ++ constructorKUSources
    ++ [derivedHonestFreshKUFlatSources, derivedHonestFreshKDSources]

/-- Register the derived flat sources as the registry's **default**: every tactic
front-end (`certify`, `refute_enter`, `chase`, `certify_leaf`, …) now works without a
`using` clause wherever this file is imported; an explicit `using refs` still
overrides. -/
instance : DefaultSources registry := ⟨minimalPSKSourcesFlat⟩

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

end TamaleanMinimalExample.AnchoredIntegration
