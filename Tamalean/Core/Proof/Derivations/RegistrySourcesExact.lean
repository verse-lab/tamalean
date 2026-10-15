import Tamalean.Core.Proof.Derivations.DerivationSound
import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Core.Proof.Derivations.RegistrySourcesDestructorFree

/-!
# The derived default sources are exact

Every case of the sources the frontend derives from a registry (`derivedDefaultSources`,
`RegistrySourcesSound.lean`) records its derivation, and a recorded derivation has its certificate
over a structural normalizer (`FactSourceCase.derivationSound`, `DerivationSound.lean`).  So the
derived sources of a model without an equational builtin are exact
(`derivedDefaultSourcesStructural_exact`).  The frontend registers that as the `ExactSources`
instance of every model it derives sources for, read from a `.spthy` file or written in a
`tamarin_theory` block, next to their `CertifiedSources` instance: the model proves nothing and
checks nothing for it.

The five families are taken in the order of the list: the anchored flat `KU` schemas, the
anchored `KD` schemas, the constructor `KU` schemas, the flat atomic `KU` source and the atomic
`KD` source.  For each, the cases its refinement returns are read off its definition; a matched
query outside a refinement's gate gets the raw sources, which have no case.

The same reading shows that the derived sources **record their attacker steps**
(`derivedDefaultSourcesStructural_recordsSteps`, `StepRecordingSources`): an extracted case
records the `KD` of every term its path passes through, and a construction its rule.  The
frontend registers that too.
-/

namespace Tamalean.Core.DerivedSources.Keyed

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The cases record their derivations -/

/-- Every extracted case of a compound query records its derivation, which is no extraction
modulo the equations. -/
theorem compoundKDCases_recorded (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (t : Sig.GTermPattern)
    (next : Supply) : ∀ c ∈ compoundKDCases registry axioms t next,
      ∃ d, c.derivation = some d ∧ d.modulo = false := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, -, fp, -, hc⟩ := hc
  cases fp with
  | Out op =>
      simp only [List.mem_filterMap] at hc
      obtain ⟨q, -, hq⟩ := hc
      unfold positionCase at hq
      split at hq
      · cases hq
      · cases hq
        exact ⟨_, rfl, rfl⟩
  | _ => simp at hc

/-- Every case of `KU` of a constructor application records its derivation. -/
theorem compoundKUCases_recorded (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) (next : Supply) :
    ∀ c ∈ compoundKUCases registry axioms f args next,
      ∃ d, c.derivation = some d ∧ d.modulo = false := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨_, rfl, rfl⟩
  · exact compoundKDCases_recorded registry axioms _ next c hc

/-- Every derived case of an honest fresh name records its derivation, which is no extraction
modulo the equations when `shape` gives none. -/
theorem freshKDCases_recorded (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (t : Sig.GTermPattern)
    (R : GLawfulProtocolRule Sig) (slot : TimeMetaId) (next : Supply) (ctx : Ctx Sig)
    (shape : List (Nat × Nat) → DerivationShape) (hshape : ∀ p, (shape p).modulo = false) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape,
      ∃ d, c.derivation = some d ∧ d.modulo = false := by
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, -, fp, -, hc⟩ := hc
  cases fp with
  | Out op =>
      simp only [List.mem_filterMap] at hc
      obtain ⟨q, -, hq⟩ := hc
      split at hq
      · split at hq
        · cases hq
          exact ⟨_, rfl, hshape _⟩
        · cases hq
      · cases hq
        exact ⟨_, rfl, hshape _⟩
  | _ => simp at hc

/-! ## The refinements are exact -/

section Refinements

variable (registry : GRuleRegistry Sig)
  (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (ps : List (GLawfulProtocolRule Sig))
  (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
  (hps : ps.all protoConcludesNoAttacker = true)
  (hdecon : axioms.all axiomDeconWF = true)
  (hpayload : registry.freshPayloadCheck = true)
  (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
  {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
  (hwfout : outputsPosWFAlong registry axioms argwise = true)
  (atomic : GProtocolRule Sig → TermMetaId → Bool)
  (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    Anchoring.AtomicOracleNorm registry atomic dt)
  (hs : registry.theory.ConstructorStructural)

include hs

/-- The source of `KU` of a constructor application is exact. -/
theorem compoundKUFlat_along_exact (hatomOK : subAtomicOK registry axioms atomic = true)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (compoundKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle t hokt).Exact := by
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_recorded registry axioms f args next c hc
  | metaVar _ => exact nomatch h
  | concrete _ => exact nomatch h

/-- The constructor `KU` schemas are exact. -/
theorem compoundKUSchemas_exact (hatomOK : subAtomicOK registry axioms atomic = true) :
    ∀ r ∈ compoundKUSchemas registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle, r.Exact := by
  intro r hr σ
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
  refine registry.rawSources_dite_exact _ fun h => ?_
  exact compoundKUFlat_along_exact registry axioms ps hrules hps hdecon hpayload hflat hal hwfout
    atomic horacle hs hatomOK _ h

/-- The derived atomic `KD` source is exact. -/
theorem derivedFreshKD_along_exact (hatomOK : collectAtomicOK registry axioms atomic = true)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (derivedFreshKD_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf t hokt).Exact := by
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  have h' : ((honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 next ctx)
      else none) = some cases := h
  obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp h'
  split at hsr
  · cases hsr
    exact freshKDCases_recorded registry axioms t _ _ next ctx _ (fun _ => rfl) c hc
  · cases hsr

/-- The flattened atomic `KU` source is exact. -/
theorem derivedFreshKUFlat_along_exact (hatomOK : collectAtomicOK registry axioms atomic = true)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (derivedFreshKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout
      atomic hatomOK horacle hwf t hokt).Exact := by
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  have h' : ((honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 next ctx .extractLift)
      else none) = some cases := h
  obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp h'
  split at hsr
  · cases hsr
    exact freshKDCases_recorded registry axioms t _ _ next ctx _ (fun _ => rfl) c hc
  · cases hsr

end Refinements

/-- The flattened anchored `KU` source is exact: received and lifted, or constructed. -/
theorem anchoredKUFlat_along_exact (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hgate : derivedGateAlong registry argwise (.KU (.func f args)) = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt (.func f args))
    (hs : registry.theory.ConstructorStructural) :
    (anchoredKUFlat_along registry hstd hal f args hgate hmax).Exact := by
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  have h' : some [({ description := "received (anchored, flat)",
                     ingredientFacts := [.Out (.func f args)],
                     derivation := some (.extractLift []),
                     concluded := pathSteps (.func f args) [] } : FactSourceCase Sig),
                  { description := "construct", ingredientFacts := args.map GFactPattern.KU,
                    derivation := some .construct,
                    built := some (AttackerRules.kuApplyLawful Sig f, .func f args) }] =
                some cases := h
  cases h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨_, rfl, rfl⟩

/-! ## The cases record their steps -/

/-- Every extracted case of a compound query records the steps of its extraction. -/
theorem compoundKDCases_recordsSteps (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (t : Sig.GTermPattern)
    (next : Supply) (F : GFactPattern Sig) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.RecordsSteps F := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, -, fp, -, hc⟩ := hc
  cases fp with
  | Out op =>
      simp only [List.mem_filterMap] at hc
      obtain ⟨q, -, hq⟩ := hc
      unfold positionCase at hq
      split at hq
      · cases hq
      · cases hq
        exact ⟨fun _ hG => hG, rfl⟩
  | _ => simp at hc

/-- Every case of `KU` of a constructor application records the steps of its derivation: the
construction its rule, an extraction its path's conclusions. -/
theorem compoundKUCases_recordsSteps (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) (next : Supply) :
    ∀ c ∈ compoundKUCases registry axioms f args next, c.RecordsSteps (.KU (.func f args)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · rfl
  · exact compoundKDCases_recordsSteps registry axioms _ next _ c hc

/-- Every derived case of an honest fresh name records the steps of its extraction, when `shape`
is an extraction. -/
theorem freshKDCases_recordsSteps (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (t : Sig.GTermPattern)
    (R : GLawfulProtocolRule Sig) (slot : TimeMetaId) (next : Supply) (ctx : Ctx Sig)
    (shape : List (Nat × Nat) → DerivationShape)
    (hshape : ∀ p, shape p = .extract p ∨ shape p = .extractLift p) (F : GFactPattern Sig) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.RecordsSteps F := by
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, -, fp, -, hc⟩ := hc
  cases fp with
  | Out op =>
      simp only [List.mem_filterMap] at hc
      obtain ⟨q, -, hq⟩ := hc
      split at hq
      · split at hq
        · cases hq
          unfold FactSourceCase.RecordsSteps
          rcases hshape (rulePath (moveRules registry axioms) q.path) with h | h <;>
            simp only [h] <;> exact ⟨fun _ hG => hG, trivial⟩
        · cases hq
      · cases hq
        unfold FactSourceCase.RecordsSteps
        rcases hshape (rulePath (moveRules registry axioms) q.path) with h | h <;>
          simp only [h] <;> exact ⟨fun _ hG => hG, trivial⟩
  | _ => simp at hc

/-! ## The refinements record their steps -/

section RecordsSteps

variable (registry : GRuleRegistry Sig)
  (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (ps : List (GLawfulProtocolRule Sig))
  (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
  (hps : ps.all protoConcludesNoAttacker = true)
  (hdecon : axioms.all axiomDeconWF = true)
  (hpayload : registry.freshPayloadCheck = true)
  (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
  {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
  (hwfout : outputsPosWFAlong registry axioms argwise = true)
  (atomic : GProtocolRule Sig → TermMetaId → Bool)
  (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    Anchoring.AtomicOracleNorm registry atomic dt)

/-- The source of `KU` of a constructor application records its steps. -/
theorem compoundKUFlat_along_recordsSteps (hatomOK : subAtomicOK registry axioms atomic = true)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (compoundKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle t hokt).RecordsSteps := by
  intro next ctx cases h c hc
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_recordsSteps registry axioms f args next c hc
  | metaVar _ => exact nomatch h
  | concrete _ => exact nomatch h

/-- The constructor `KU` schemas record their steps. -/
theorem compoundKUSchemas_recordsSteps (hatomOK : subAtomicOK registry axioms atomic = true) :
    ∀ r ∈ compoundKUSchemas registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle, r.RecordsSteps := by
  intro r hr σ
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
  refine registry.rawSources_dite_recordsSteps _ fun h => ?_
  exact compoundKUFlat_along_recordsSteps registry axioms ps hrules hps hdecon hpayload hflat hal
    hwfout atomic horacle hatomOK _ h

/-- The derived atomic `KD` source records its steps. -/
theorem derivedFreshKD_along_recordsSteps (hatomOK : collectAtomicOK registry axioms atomic = true)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (derivedFreshKD_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf t hokt).RecordsSteps := by
  intro next ctx cases h c hc
  have h' : ((honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 next ctx)
      else none) = some cases := h
  obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp h'
  split at hsr
  · cases hsr
    exact freshKDCases_recordsSteps registry axioms t _ _ next ctx _ (fun _ => .inl rfl) _ c hc
  · cases hsr

/-- The flattened atomic `KU` source records its steps. -/
theorem derivedFreshKUFlat_along_recordsSteps
    (hatomOK : collectAtomicOK registry axioms atomic = true)
    (hwf : registry.frFromFresh) (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (derivedFreshKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout
      atomic hatomOK horacle hwf t hokt).RecordsSteps := by
  intro next ctx cases h c hc
  have h' : ((honestFreshSlotRule? t ctx).bind fun sr =>
      if pinPatternOK (GTermPattern.argwiseAlong argwise) sr.2 sr.1 ctx then
        some (freshKDCases registry axioms t sr.2 sr.1 next ctx .extractLift)
      else none) = some cases := h
  obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp h'
  split at hsr
  · cases hsr
    exact freshKDCases_recordsSteps registry axioms t _ _ next ctx _ (fun _ => .inr rfl) _ c hc
  · cases hsr

end RecordsSteps

/-- The flattened anchored `KU` source records its steps: the receipt, and the construction's
rule. -/
theorem anchoredKUFlat_along_recordsSteps (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) {argwise : Sig.FunSym → Bool}
    (hal : ArgwiseAt registry.theory argwise) (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hgate : derivedGateAlong registry argwise (.KU (.func f args)) = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt (.func f args)) :
    (anchoredKUFlat_along registry hstd hal f args hgate hmax).RecordsSteps := by
  intro next ctx cases h c hc
  have h' : some [({ description := "received (anchored, flat)",
                     ingredientFacts := [.Out (.func f args)],
                     derivation := some (.extractLift []),
                     concluded := pathSteps (.func f args) [] } : FactSourceCase Sig),
                  { description := "construct", ingredientFacts := args.map GFactPattern.KU,
                    derivation := some .construct,
                    built := some (AttackerRules.kuApplyLawful Sig f, .func f args) }] =
                some cases := h
  cases h'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨fun _ hG => hG, rfl⟩
  · rfl

end Tamalean.Core.DerivedSources.Keyed

namespace Tamalean.Core.RegistrySources

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed
  Tamalean.Core.Anchoring Tamalean.Core.FreshPositions Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Anchors from the registry -/

/-- The anchored `KD` refinement is exact: received in an output. -/
theorem anchoredKDRefined_exact (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (t : Sig.GTermPattern) (hgate : anchoredGateAlong registry argwise t = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt t)
    (hs : registry.theory.ConstructorStructural) :
    (anchoredKDRefined registry hstd hal t hgate hmax).Exact := by
  refine RefinedSources.exact_of_recorded hs fun next ctx cases h c hc => ?_
  have h' : some (anchoredKDCases t) = some cases := h
  cases h'
  simp only [anchoredKDCases, List.mem_singleton] at hc
  subst hc
  exact ⟨_, rfl, rfl⟩

/-- The anchored `KD` schema of an output is exact. -/
theorem anchoredKDSchema_exact (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs))
    (hs : registry.theory.ConstructorStructural) :
    (anchoredKDSchema registry hstd hal f args hmax).Exact := by
  intro σ
  refine registry.rawSources_dite_exact _ fun h => ?_
  exact anchoredKDRefined_exact registry hstd hal _ h (fun htr => hmax htr _) hs

/-- The anchored flat `KU` schema of a head is exact. -/
theorem anchoredKUFlatSchema_exact (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs))
    (hs : registry.theory.ConstructorStructural) :
    (anchoredKUFlatSchema registry hstd hal f hmax).Exact := by
  intro σ
  refine registry.rawSources_dite_exact _ fun h => ?_
  exact anchoredKUFlat_along_exact registry hstd hal f _ h (fun htr => hmax htr _) hs

section Anchors

variable (registry : GRuleRegistry Sig)
  (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (ps : List (GLawfulProtocolRule Sig))
  (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
  (hstd : registry.Standard)
  (hps : ps.all protoConcludesNoAttacker = true)
  (hflat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true)
  {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
  {atomic : GProtocolRule Sig → TermMetaId → Bool}
  (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    AtomicOracleNorm registry atomic dt)
  (heads : List Sig.FunSym)
  (hheads : heads.all (fun f => outputsSafeAlong registry axioms atomic f argwise) = true)
  (hs : registry.theory.ConstructorStructural)

include hs

/-- The anchored `KD` schemas are exact. -/
theorem anchoredKDSchemas_exact :
    ∀ r ∈ anchoredKDSchemas registry axioms ps hrules hstd hps hflat hal horacle heads hheads,
      r.Exact := by
  intro r hr
  obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
  split at hfa
  · rename_i hf
    cases hfa
    exact anchoredKDSchema_exact registry hstd hal _ _
      (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
        (List.all_eq_true.mp hheads _ hf)) hs
  · cases hfa

/-- The anchored flat `KU` schemas are exact. -/
theorem anchoredKUFlatSchemas_exact :
    ∀ r ∈ anchoredKUFlatSchemas registry axioms ps hrules hstd hps hflat hal horacle heads hheads,
      r.Exact := by
  intro r hr
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
  exact anchoredKUFlatSchema_exact registry hstd hal _
    (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
      (List.all_eq_true.mp hheads _ f.2)) hs

end Anchors

/-! ## The atomic sources -/

section Atomic

variable (registry : GRuleRegistry Sig)
  (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (ps : List (GLawfulProtocolRule Sig))
  (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
  (hps : ps.all protoConcludesNoAttacker = true)
  (hdecon : axioms.all axiomDeconWF = true)
  (hpayload : registry.freshPayloadCheck = true)
  (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
  {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
  (hwfout : outputsPosWFAlong registry axioms argwise = true)
  (atomic : GProtocolRule Sig → TermMetaId → Bool)
  (hatomOK : collectAtomicOK registry axioms atomic = true)
  (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    AtomicOracleNorm registry atomic dt)
  (hwf : registry.frFromFresh)
  (hs : registry.theory.ConstructorStructural)

include hs

/-- The flat atomic `KU` schema is exact. -/
theorem freshKUFlatSchema_exact :
    (freshKUFlatSchema registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf).Exact := by
  intro σ
  refine registry.rawSources_dite_exact _ fun h => ?_
  exact derivedFreshKUFlat_along_exact registry axioms ps hrules hps hdecon hpayload hflat hal
    hwfout atomic horacle hs hatomOK hwf _ h

/-- The atomic `KD` schema is exact. -/
theorem freshKDSchema_exact :
    (freshKDSchema registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf).Exact := by
  intro σ
  refine registry.rawSources_dite_exact _ fun h => ?_
  exact derivedFreshKD_along_exact registry axioms ps hrules hps hdecon hpayload hflat hal
    hwfout atomic horacle hs hatomOK hwf _ h

end Atomic

/-! ## The default sources -/

/-- **The derived default sources are exact**, over a structural normalizer: every case of every
instantiation of each of the five families records its derivation, and a recorded derivation
runs. -/
theorem derivedDefaultSources_exact (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true)
    (hs : registry.theory.ConstructorStructural) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck, r.Exact := by
  have h := checked_of_sourcesCheck hcheck
  have hstd : registry.Standard := ⟨h.payload, axioms, ps, hrules, h.protocol, h.decon⟩
  have horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      AtomicOracleNorm registry (registryAtomic registry) dt :=
    fun htr => registryAtomic_oracle registry h.payload htr
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B h.frFresh
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · exact anchoredKUFlatSchemas_exact registry axioms ps hrules hstd h.protocol h.flat hal
      horacle heads h.heads hs r hr
  · exact anchoredKDSchemas_exact registry axioms ps hrules hstd h.protocol h.flat hal
      horacle heads h.heads hs r hr
  · exact compoundKUSchemas_exact registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) horacle hs h.sub r hr
  · exact freshKUFlatSchema_exact registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) h.collect horacle hwf hs
  · exact freshKDSchema_exact registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) h.collect horacle hwf hs

/-- **The derived default sources over a structural carrier are exact**: the derivation
certificate of the sources the frontend registers for a model without an equational builtin.
It is generic in the model: it asks nothing of it beyond the registry checks the sources
themselves rest on (`structuralCheck`, whose first check is that the carrier is structural).

The frontend registers it as the model's instance, for the list it registers as
`DefaultSources`.  It is no instance itself: the list holds the proof that the registry's rules
are the attacker's followed by the protocol's, which instance search cannot match against a
proof argument without unfolding the registry. -/
theorem derivedDefaultSourcesStructural_exact (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    ExactSources (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_exact registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2
    (GTheory.constructorStructural_spec _ (structuralCheck_iff.mp hcheck).1)⟩

/-! ## The default sources record their attacker steps -/

/-- The anchored `KD` refinement records its step: the receipt. -/
theorem anchoredKDRefined_recordsSteps (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (t : Sig.GTermPattern) (hgate : anchoredGateAlong registry argwise t = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt t) :
    (anchoredKDRefined registry hstd hal t hgate hmax).RecordsSteps := by
  intro next ctx cases h c hc
  have h' : some (anchoredKDCases t) = some cases := h
  cases h'
  simp only [anchoredKDCases, List.mem_singleton] at hc
  subst hc
  exact ⟨fun _ hG => hG, rfl⟩

section RecordsSteps

variable (registry : GRuleRegistry Sig)
  (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (ps : List (GLawfulProtocolRule Sig))
  (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)

/-- **The derived default sources record their attacker steps**: every case of every
instantiation of each of the five families. -/
theorem derivedDefaultSources_recordsSteps (heads : List Sig.FunSym)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck, r.RecordsSteps := by
  have h := checked_of_sourcesCheck hcheck
  have hstd : registry.Standard := ⟨h.payload, axioms, ps, hrules, h.protocol, h.decon⟩
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_recordsSteps _ fun hg => ?_
    exact anchoredKUFlat_along_recordsSteps registry hstd hal _ _ hg _
  · obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
    split at hfa
    · cases hfa
      intro σ
      refine registry.rawSources_dite_recordsSteps _ fun hg => ?_
      intro next ctx cases hcases c hc
      have h' : some (anchoredKDCases _) = some cases := hcases
      cases h'
      simp only [anchoredKDCases, List.mem_singleton] at hc
      subst hc
      exact ⟨fun _ hG => hG, rfl⟩
    · cases hfa
  · exact compoundKUSchemas_recordsSteps registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) _ h.sub r hr
  · intro σ
    refine registry.rawSources_dite_recordsSteps _ fun hok => ?_
    exact derivedFreshKUFlat_along_recordsSteps registry axioms ps hrules h.protocol h.decon
      h.payload h.keyedFlat hal h.posWF (registryAtomic registry) _ h.collect _ _ hok
  · intro σ
    refine registry.rawSources_dite_recordsSteps _ fun hok => ?_
    exact derivedFreshKD_along_recordsSteps registry axioms ps hrules h.protocol h.decon
      h.payload h.keyedFlat hal h.posWF (registryAtomic registry) _ h.collect _ _ hok

end RecordsSteps

/-- **The derived default sources over a structural carrier record their attacker steps**: the
requirement the statement that a solved leaf yields an attack takes of a model's sources
(`StepRecordingSources`), for the sources the frontend registers for a model without an
equational builtin.  Generic in the model, as `derivedDefaultSourcesStructural_exact`; the
frontend registers it as the model's instance. -/
theorem derivedDefaultSourcesStructural_recordsSteps (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    StepRecordingSources (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_recordsSteps registry axioms ps hrules heads
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2⟩

end Tamalean.Core.RegistrySources
