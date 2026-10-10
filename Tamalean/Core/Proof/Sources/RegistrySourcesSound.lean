import Tamalean.Engine.Proof.Sources.RegistrySources
import Tamalean.Core.Normalized.FreshPositionsSound
import Tamalean.Core.Proof.Sources.AnchoringSound
import Tamalean.Core.Proof.Sources.ConstructorSourcesSound

/-!
# Default sources derived from the registry: the proofs

The registry's atomicity oracle, and the anchored and atomic schemas and the default sources of a
registry (`derivedDefaultSources`, `derivedDefaultSourcesStructural`), whose data definitions take
or build proofs about traces, with their certificates.  The code they are about is in
`RegistrySources.lean`.
-/

namespace Tamalean.Core.RegistrySources

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed
  Tamalean.Core.Anchoring Tamalean.Core.FreshPositions Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Atomicity from the registry -/

/-- The flags of a closed position set are an atomicity oracle: in every step of a valid trace,
a flagged variable's normal form is a name. -/
theorem atomicOracle (registry : GRuleRegistry Sig)
    (hpayload : registry.freshPayloadCheck = true)
    {S : PosSet Sig} (hS : Closed registry.rules S = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    AtomicOracleNorm registry (atomicOf S) dt := by
  intro p hp _hrule x hx g gargs hcontra
  rw [atomicOf, Bool.or_eq_true] at hx
  rcases hx with hfresh | hconst
  · have := freshVar_sound registry hpayload hS htr hp hfresh
    rw [hcontra] at this
    exact this
  · have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨_s0, _s1, _hpre0, htrans⟩ := hsteps.decompose hp
    have := htrans.side _ (of_decide_eq_true hconst)
    rw [GTermCondition.evalT, htrans.theory_eq, GTermPattern.eval, hcontra] at this
    exact this

/-- **The registry's atomicity oracle**, for every registry whose `Fr` conclusions have fresh
payloads.  This is what replaces a model's hand-proved sorting facts, such as MinimalPSK's
"a registered PSK is a fresh name". -/
theorem registryAtomic_oracle (registry : GRuleRegistry Sig)
    (hpayload : registry.freshPayloadCheck = true)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    AtomicOracleNorm registry (registryAtomic registry) dt :=
  atomicOracle registry hpayload (closed_freshPositions registry.rules) htr

/-! ## Anchors from the registry -/

/-- The anchored `KD` refinement of a self-anchored term: `[Out t]` alone. -/
def anchoredKDRefined (registry : GRuleRegistry Sig) (_hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (_hal : ArgwiseAt registry.theory argwise)
    (t : Sig.GTermPattern) (_hgate : anchoredGateAlong registry argwise t = true)
    (_hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt t) :
    RefinedSources registry (.KD t) where
  alternatives := fun _ _ => some (anchoredKDCases t)

/-- The certificate of `anchoredKDRefined`. -/
theorem anchoredKDRefined_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (t : Sig.GTermPattern) (hgate : anchoredGateAlong registry argwise t = true)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      SelfAnchored registry dt t) :
    (anchoredKDRefined registry hstd hal t hgate hmax).Sound := by
  intro dt htr hfu next ctx cases hnext hcases querySlot hknow hreal
  exact anchoredReceived_sound_along registry hstd hal t hgate htr hfu (hmax htr) hnext hcases
    hknow hreal

/-- The anchored `KD` schema of one output `f(args)` whose every `f`-headed instance is
self-anchored.  A matched query outside the gate's class gets the raw sources. -/
def anchoredKDSchema (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs)) :
    SourceRefinement registry where
  pattern := .KD (.func f args)
  sourcesFor := fun σ =>
    let t : Sig.GTermPattern := .func f (GTermPattern.substList σ.toSubst args)
    let raw := registry.rawSources (GFactPattern.KD t)
    if hgate : anchoredGateAlong registry argwise t = true then
      { raw with refined := some (anchoredKDRefined registry hstd hal t hgate
          (fun htr => hmax htr _)) }
    else raw

/-- The certificate of `anchoredKDSchema`. -/
theorem anchoredKDSchema_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym) (args : List Sig.GTermPattern)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs)) :
    (anchoredKDSchema registry hstd hal f args hmax).Sound := by
  intro σ
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact anchoredKDRefined_sound registry hstd hal _ h (fun htr => hmax htr _)

/-- The anchored flat `KU` schema of a head `f` whose every application is self-anchored:
`KU(f(…))` was received in an output or constructed (`anchoredKUFlat_along`). -/
def anchoredKUFlatSchema (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs)) :
    SourceRefinement registry where
  pattern := .KU (symbolPattern f)
  sourcesFor := fun σ =>
    let args := GTermPattern.substList σ.toSubst
      ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩)
    let raw := registry.rawSources (GFactPattern.KU (.func f args))
    if hgate : derivedGateAlong registry argwise (.KU (.func f args)) = true then
      { raw with refined := some (anchoredKUFlat_along registry hstd hal f args hgate
          (fun htr => hmax htr args)) }
    else raw

/-- The certificate of `anchoredKUFlatSchema`. -/
theorem anchoredKUFlatSchema_sound (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (f : Sig.FunSym)
    (hmax : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      ∀ targs, SelfAnchored registry dt (.func f targs)) :
    (anchoredKUFlatSchema registry hstd hal f hmax).Sound := by
  intro σ
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact anchoredKUFlat_along_sound registry hstd hal f _ h (fun htr => hmax htr _)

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

/-- **The anchored `KD` schemas**: one per compound output whose head is anchored, in rule
order. -/
def anchoredKDSchemas : List (SourceRefinement registry) :=
  (outApplications registry).filterMap fun fa =>
    if hf : fa.1 ∈ heads then
      some (anchoredKDSchema registry hstd hal fa.1 fa.2
        (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
          (List.all_eq_true.mp hheads _ hf)))
    else none

/-- **The anchored flat `KU` schemas**: one per anchored head. -/
def anchoredKUFlatSchemas : List (SourceRefinement registry) :=
  heads.attach.map fun f =>
    anchoredKUFlatSchema registry hstd hal f.1
      (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
        (List.all_eq_true.mp hheads _ f.2))

/-- The certificate of `anchoredKDSchemas`. -/
theorem anchoredKDSchemas_sound :
    ∀ r ∈ anchoredKDSchemas registry axioms ps hrules hstd hps hflat hal horacle heads hheads,
      r.Sound := by
  intro r hr
  obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
  split at hfa
  · rename_i hf
    cases hfa
    exact anchoredKDSchema_sound registry hstd hal _ _
      (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
        (List.all_eq_true.mp hheads _ hf))
  · cases hfa

/-- The certificate of `anchoredKUFlatSchemas`. -/
theorem anchoredKUFlatSchemas_sound :
    ∀ r ∈ anchoredKUFlatSchemas registry axioms ps hrules hstd hps hflat hal horacle heads hheads,
      r.Sound := by
  intro r hr
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
  exact anchoredKUFlatSchema_sound registry hstd hal _
    (fun htr _ => selfAnchored_of_outputsSafeAlong hrules hps hflat hal (horacle htr)
      (List.all_eq_true.mp hheads _ f.2))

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

/-- The flat atomic `KU` schema `KU(?0)`: an honest fresh name the attacker knows was extracted
from an output (`derivedFreshKUFlat_along`).  List it after the compound `KU` schemas, which it
would otherwise shadow. -/
def freshKUFlatSchema : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    if hokt : t.argwiseAlong argwise = true then
      { raw with
          refined := some (derivedFreshKUFlat_along registry axioms ps hrules hps hdecon hpayload
            hflat hal hwfout atomic hatomOK horacle hwf t hokt) }
    else raw

/-- The atomic `KD` schema `KD(?0)` (`derivedFreshKD_along`). -/
def freshKDSchema : SourceRefinement registry where
  pattern := .KD (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KD t)
    if hokt : t.argwiseAlong argwise = true then
      { raw with
          refined := some (derivedFreshKD_along registry axioms ps hrules hps hdecon hpayload
            hflat hal hwfout atomic hatomOK horacle hwf t hokt) }
    else raw

/-- The certificate of `freshKUFlatSchema`. -/
theorem freshKUFlatSchema_sound :
    (freshKUFlatSchema registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf).Sound := by
  intro σ
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact derivedFreshKUFlat_along_sound registry axioms ps hrules hps hdecon hpayload hflat hal
    hwfout atomic hatomOK horacle hwf _ h

/-- The certificate of `freshKDSchema`. -/
theorem freshKDSchema_sound :
    (freshKDSchema registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle hwf).Sound := by
  intro σ
  refine registry.rawSources_dite_sound _ fun h => ?_
  exact derivedFreshKD_along_sound registry axioms ps hrules hps hdecon hpayload hflat hal
    hwfout atomic hatomOK horacle hwf _ h

end Atomic

/-! ## The registry checks -/

/-- What `sourcesCheck` gives, one field per check. -/
structure Checked (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (argwise : Sig.FunSym → Bool)
    (heads : List Sig.FunSym) : Prop where
  payload : registry.freshPayloadCheck = true
  frFresh : registry.frFromFreshB = true
  protocol : ps.all protoConcludesNoAttacker = true
  decon : axioms.all axiomDeconWF = true
  flat : axioms.all (fun ax => (moveOf (Sig := Sig) ax).isSome) = true
  keyedFlat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true
  posWF : outputsPosWFAlong registry axioms argwise = true
  collect : collectAtomicOK registry axioms (registryAtomic registry) = true
  sub : subAtomicOK registry axioms (registryAtomic registry) = true
  heads : heads.all (fun f => outputsSafeAlong registry axioms (registryAtomic registry) f argwise)
    = true

theorem checked_of_sourcesCheck {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {argwise : Sig.FunSym → Bool}
    {heads : List Sig.FunSym}
    (h : sourcesCheck registry axioms ps argwise heads = true) :
    Checked registry axioms ps argwise heads := by
  have get : ∀ {s : String} {b : Bool}, (s, b) ∈ checks registry axioms ps argwise heads →
      b = true := fun hm => List.all_eq_true.mp h _ hm
  have hatoms := Bool.and_eq_true _ _ |>.mp (get (List.mem_of_getElem? (i := 7) rfl))
  exact ⟨get (List.mem_of_getElem? (i := 0) rfl), get (List.mem_of_getElem? (i := 1) rfl),
    get (List.mem_of_getElem? (i := 2) rfl), get (List.mem_of_getElem? (i := 3) rfl),
    get (List.mem_of_getElem? (i := 4) rfl), get (List.mem_of_getElem? (i := 5) rfl),
    get (List.mem_of_getElem? (i := 6) rfl), hatoms.1, hatoms.2,
    get (List.mem_of_getElem? (i := 8) rfl)⟩

/-! ## The default sources -/

/-- **The default sources of a registry**, derived from it: the anchored flat `KU` schemas,
the anchored `KD` schemas, the constructor `KU` schemas, the flat atomic `KU` source and the
atomic `KD` source.  Every refinement is a core construction; the model supplies its shape
(`hrules`), the symbols its carrier is argument-wise at (`hal`), and `sourcesCheck`. -/
def derivedDefaultSources (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    List (SourceRefinement registry) :=
  have h := checked_of_sourcesCheck hcheck
  have hstd : registry.Standard := ⟨h.payload, axioms, ps, hrules, h.protocol, h.decon⟩
  have horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      AtomicOracleNorm registry (registryAtomic registry) dt :=
    fun htr => registryAtomic_oracle registry h.payload htr
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B h.frFresh
  anchoredKUFlatSchemas registry axioms ps hrules hstd h.protocol h.flat hal horacle heads h.heads
    ++ anchoredKDSchemas registry axioms ps hrules hstd h.protocol h.flat hal horacle heads h.heads
    ++ compoundKUSchemas registry axioms ps hrules h.protocol h.decon h.payload h.keyedFlat hal
        h.posWF (registryAtomic registry) h.sub horacle
    ++ [freshKUFlatSchema registry axioms ps hrules h.protocol h.decon h.payload h.keyedFlat hal
          h.posWF (registryAtomic registry) h.collect horacle hwf,
        freshKDSchema registry axioms ps hrules h.protocol h.decon h.payload h.keyedFlat hal
          h.posWF (registryAtomic registry) h.collect horacle hwf]

/-- **The derived default sources are sound.** -/
theorem derivedDefaultSources_sound (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck, r.Sound := by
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
  · exact anchoredKUFlatSchemas_sound registry axioms ps hrules hstd h.protocol h.flat hal
      horacle heads h.heads r hr
  · exact anchoredKDSchemas_sound registry axioms ps hrules hstd h.protocol h.flat hal
      horacle heads h.heads r hr
  · exact compoundKUSchemas_sound registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) h.sub horacle r hr
  · exact freshKUFlatSchema_sound registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) h.collect horacle hwf
  · exact freshKDSchema_sound registry axioms ps hrules h.protocol h.decon h.payload
      h.keyedFlat hal h.posWF (registryAtomic registry) h.collect horacle hwf

/-! ## For a structural carrier -/

/-- `checks` for a structural carrier, with the carrier's own flag first. -/
def structuralChecks (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym) : List (String × Bool) :=
  ("the carrier is structural (argument-wise at every constructor)",
      registry.theory.constructorStructural)
    :: checks registry axioms ps (constructorArgwise Sig) heads

/-- All of `structuralChecks`. -/
def structuralCheck (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym) : Bool :=
  (structuralChecks registry axioms ps heads).all (·.2)

theorem structuralCheck_iff {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)}
    {ps : List (GLawfulProtocolRule Sig)} {heads : List Sig.FunSym} :
    structuralCheck registry axioms ps heads = true ↔
      registry.theory.constructorStructural = true ∧
        sourcesCheck registry axioms ps (constructorArgwise Sig) heads = true := by
  simp only [structuralCheck, structuralChecks, sourcesCheck, List.all_cons, Bool.and_eq_true]

/-- A structural carrier is argument-wise at every constructor. -/
theorem argwiseAt_of_structural {registry : GRuleRegistry Sig}
    (h : registry.theory.constructorStructural = true) :
    ArgwiseAt registry.theory (constructorArgwise Sig) :=
  (structural_of_anchorGate (anchorGate_of_constructorStructural h)).argwiseAt

/-- **The default sources of a registry over a structural carrier**, the frontend's carrier
for a model without an equational builtin.  One `Bool`, `structuralCheck`, is all it asks. -/
def derivedDefaultSourcesStructural (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    List (SourceRefinement registry) :=
  derivedDefaultSources registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2

/-- **The derived default sources over a structural carrier are sound.** -/
theorem derivedDefaultSourcesStructural_sound (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    ∀ r ∈ derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck, r.Sound :=
  derivedDefaultSources_sound registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2

end Tamalean.Core.RegistrySources
