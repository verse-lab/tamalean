import TamaleanMinimalExample.Properties

/-!
# MinimalPSK: pre-shared-key provenance

Protocol-specific semantic inversions for the state facts that carry a PSK.
They expose the finite predecessor chains

* `StI1 -> i1Send -> SetupI -> initA -> Psk -> registerPsk -> Fr(k)`, and
* `StR1 -> r1Receive -> SetupR -> initB -> Psk -> registerPsk -> Fr(k)`.

The lemmas reason only from the concrete registry and trace semantics.  They
are intended as the semantic certificate behind stricter, user-provided source
analyses for the generic refutation checker.
-/

namespace TamaleanMinimalExample.PskProvenance

open TamaleanCore TamaleanMinimalExample.Signature TamaleanMinimalExample.Pattern
  TamaleanMinimalExample.Registry TamaleanMinimalExample.Properties

/-! ## Concrete fact-source inversions -/

/-- Only `registerPsk` concludes `Psk(A,B,k)`, and the conclusion fixes all
three rule parameters. -/
lemma psk_only_registerPsk {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {A B k : Term}
    (hC : GFact.ProtoFact Fact.psk [A, B, k] ∈ step.conclusion) :
    step.lawfulRule = registerPsk ∧
      step.valuation ⟨0⟩ = A ∧ step.valuation ⟨1⟩ = B ∧
      step.valuation ⟨2⟩ = k := by
  psk_sources hmem hC

/-- Only `initA` concludes `SetupI(I,sid,R,k)`. -/
lemma setupI_only_initA {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {I sid R k : Term}
    (hC : GFact.ProtoFact Fact.setupI [I, sid, R, k] ∈ step.conclusion) :
    step.lawfulRule = initA ∧
      step.valuation ⟨0⟩ = I ∧ step.valuation ⟨1⟩ = sid ∧
      step.valuation ⟨2⟩ = R ∧ step.valuation ⟨3⟩ = k := by
  psk_sources hmem hC

/-- Only `initB` concludes `SetupR(R,sid,I,k)`.  Notice that `initB`'s rule
parameters are ordered `(I,sid,R,k)`, while the responder fact stores
`(R,sid,I,k)`. -/
lemma setupR_only_initB {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {R sid I k : Term}
    (hC : GFact.ProtoFact Fact.setupR [R, sid, I, k] ∈ step.conclusion) :
    step.lawfulRule = initB ∧
      step.valuation ⟨0⟩ = I ∧ step.valuation ⟨1⟩ = sid ∧
      step.valuation ⟨2⟩ = R ∧ step.valuation ⟨3⟩ = k := by
  psk_sources hmem hC

/-- Only `i1Send` concludes `StI1(I,sid,R,k,n)`. -/
lemma stI1_only_i1Send {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {I sid R k n : Term}
    (hC : GFact.ProtoFact Fact.stI1 [I, sid, R, k, n] ∈ step.conclusion) :
    step.lawfulRule = i1Send ∧
      step.valuation ⟨0⟩ = I ∧ step.valuation ⟨1⟩ = sid ∧
      step.valuation ⟨2⟩ = R ∧ step.valuation ⟨3⟩ = k ∧
      step.valuation ⟨4⟩ = n := by
  psk_sources hmem hC

/-- Only `r1Receive` concludes `StR1(R,sid,I,k,n)`. -/
lemma stR1_only_r1Receive {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules) {R sid I k n : Term}
    (hC : GFact.ProtoFact Fact.stR1 [R, sid, I, k, n] ∈ step.conclusion) :
    step.lawfulRule = r1Receive ∧
      step.valuation ⟨0⟩ = R ∧ step.valuation ⟨1⟩ = sid ∧
      step.valuation ⟨2⟩ = I ∧ step.valuation ⟨3⟩ = k ∧
      step.valuation ⟨4⟩ = n := by
  psk_sources hmem hC

/-! ## One-step semantic predecessors -/

/-- An available `Psk(A,B,k)` was concluded by an earlier `registerPsk` step,
and that concrete step consumes the linear freshness resource `Fr(k)`. -/
theorem psk_origin_consumes_Fr {dt : GDetailedTrace protocolSig}
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {A B k : Term}
    (hpsk : GFact.ProtoFact Fact.psk [A, B, k] ∈ state) :
    exists p, exists hp : p < dt.length,
      p < i ∧ (dt[p]'hp).lawfulRule = registerPsk ∧
      GFact.Fr k ∈ filterLinear (dt[p]'hp).premise := by
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hpsk
  obtain ⟨heq, _hA, _hB, hk⟩ := psk_only_registerPsk hrule hconcl
  refine ⟨p, hp, hpi, heq, ?_⟩
  refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
  rw [GStep.mem_premise]
  refine ⟨.Fr (mv 2), ?_, ?_⟩
  · rw [heq]
    simp [registerPsk, registerPskRule]
  · simp [GFactPattern.eval, mv, hk]

/-- An available initiator setup fact comes from an earlier `initA` step.  Its
corresponding persistent `Psk(I,R,k)` premise was available immediately before
that step. -/
theorem setupI_origin_has_psk {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {I sid R k : Term}
    (hsetup : GFact.ProtoFact Fact.setupI [I, sid, R, k] ∈ state) :
    exists p, exists hp : p < dt.length, exists state0,
      p < i ∧ (dt[p]'hp).lawfulRule = initA ∧
      GSteps registry initialState (dt.take p) state0 ∧
      GFact.ProtoFact Fact.psk [I, R, k] ∈ state0 := by
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hsetup
  obtain ⟨heq, hI, _hsid, hR, hk⟩ := setupI_only_initA hrule hconcl
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  refine ⟨p, hp, state0, hpi, heq, hpre0, htrans.premise_avail _ ?_⟩
  rw [GStep.mem_premise]
  refine ⟨.ProtoFact .psk [mv 0, mv 2, mv 3], ?_, ?_⟩
  · rw [heq]
    simp [initA, initARule]
  · simp [GFactPattern.eval, mv, hI, hR, hk]

/-- An available responder setup fact comes from an earlier `initB` step.  Its
corresponding persistent premise is `Psk(I,R,k)` (the endpoint order is the
reverse of the stored `SetupR(R,sid,I,k)` order). -/
theorem setupR_origin_has_psk {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {R sid I k : Term}
    (hsetup : GFact.ProtoFact Fact.setupR [R, sid, I, k] ∈ state) :
    exists p, exists hp : p < dt.length, exists state0,
      p < i ∧ (dt[p]'hp).lawfulRule = initB ∧
      GSteps registry initialState (dt.take p) state0 ∧
      GFact.ProtoFact Fact.psk [I, R, k] ∈ state0 := by
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hsetup
  obtain ⟨heq, hI, _hsid, hR, hk⟩ := setupR_only_initB hrule hconcl
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  refine ⟨p, hp, state0, hpi, heq, hpre0, htrans.premise_avail _ ?_⟩
  rw [GStep.mem_premise]
  refine ⟨.ProtoFact .psk [mv 0, mv 2, mv 3], ?_, ?_⟩
  · rw [heq]
    simp [initB, initBRule]
  · simp [GFactPattern.eval, mv, hI, hR, hk]

/-- An available initiator first-message state comes from an earlier `i1Send`
step whose corresponding `SetupI` fact was available immediately beforehand. -/
theorem stI1_origin_has_setupI {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {I sid R k n : Term}
    (hst : GFact.ProtoFact Fact.stI1 [I, sid, R, k, n] ∈ state) :
    exists p, exists hp : p < dt.length, exists state0,
      p < i ∧ (dt[p]'hp).lawfulRule = i1Send ∧
      GSteps registry initialState (dt.take p) state0 ∧
      GFact.ProtoFact Fact.setupI [I, sid, R, k] ∈ state0 := by
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hst
  obtain ⟨heq, hI, hsid, hR, hk, _hn⟩ := stI1_only_i1Send hrule hconcl
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  refine ⟨p, hp, state0, hpi, heq, hpre0, htrans.premise_avail _ ?_⟩
  rw [GStep.mem_premise]
  refine ⟨.ProtoFact .setupI [mv 0, mv 1, mv 2, mv 3], ?_, ?_⟩
  · rw [heq]
    simp [i1Send, i1SendRule]
  · simp [GFactPattern.eval, mv, hI, hsid, hR, hk]

/-- An available responder first-message state comes from an earlier
`r1Receive` step whose corresponding `SetupR` fact was available immediately
beforehand. -/
theorem stR1_origin_has_setupR {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {R sid I k n : Term}
    (hst : GFact.ProtoFact Fact.stR1 [R, sid, I, k, n] ∈ state) :
    exists p, exists hp : p < dt.length, exists state0,
      p < i ∧ (dt[p]'hp).lawfulRule = r1Receive ∧
      GSteps registry initialState (dt.take p) state0 ∧
      GFact.ProtoFact Fact.setupR [R, sid, I, k] ∈ state0 := by
  obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hst
  obtain ⟨heq, hR, hsid, hI, hk, _hn⟩ := stR1_only_r1Receive hrule hconcl
  obtain ⟨_final, hsteps⟩ := htr
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  refine ⟨p, hp, state0, hpi, heq, hpre0, htrans.premise_avail _ ?_⟩
  rw [GStep.mem_premise]
  refine ⟨.ProtoFact .setupR [mv 0, mv 1, mv 2, mv 3], ?_, ?_⟩
  · rw [heq]
    simp [r1Receive, r1ReceiveRule]
  · simp [GFactPattern.eval, mv, hR, hsid, hI, hk]

/-! ## End-to-end PSK provenance -/

/-- End-to-end provenance for an initiator setup: before the `initA` producer
there is a `registerPsk` producer for the same endpoint pair and key, and that
registration consumes `Fr(k)`. -/
theorem setupI_psk_provenance {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {I sid R k : Term}
    (hsetup : GFact.ProtoFact Fact.setupI [I, sid, R, k] ∈ state) :
    exists p, exists hp : p < dt.length,
      exists q, exists hq : q < dt.length,
        p < i ∧ q < p ∧
        (dt[p]'hp).lawfulRule = initA ∧
        (dt[q]'hq).lawfulRule = registerPsk ∧
        GFact.Fr k ∈ filterLinear (dt[q]'hq).premise := by
  obtain ⟨p, hp, state0, hpi, hinit, hpre0, hpsk⟩ :=
    setupI_origin_has_psk htr hpre hsetup
  obtain ⟨q, hq, hqp, hregister, hfr⟩ :=
    psk_origin_consumes_Fr hpre0 hpsk
  exact ⟨p, hp, q, hq, hpi, hqp, hinit, hregister, hfr⟩

/-- End-to-end provenance for a responder setup.  The stored responder order
`(R,I)` is translated back to the registered key order `(I,R)`. -/
theorem setupR_psk_provenance {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {R sid I k : Term}
    (hsetup : GFact.ProtoFact Fact.setupR [R, sid, I, k] ∈ state) :
    exists p, exists hp : p < dt.length,
      exists q, exists hq : q < dt.length,
        p < i ∧ q < p ∧
        (dt[p]'hp).lawfulRule = initB ∧
        (dt[q]'hq).lawfulRule = registerPsk ∧
        GFact.Fr k ∈ filterLinear (dt[q]'hq).premise := by
  obtain ⟨p, hp, state0, hpi, hinit, hpre0, hpsk⟩ :=
    setupR_origin_has_psk htr hpre hsetup
  obtain ⟨q, hq, hqp, hregister, hfr⟩ :=
    psk_origin_consumes_Fr hpre0 hpsk
  exact ⟨p, hp, q, hq, hpi, hqp, hinit, hregister, hfr⟩

/-- The complete initiator predecessor chain from an available `StI1` fact to
the registration step that consumed the key's freshness resource. -/
theorem stI1_psk_provenance {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {I sid R k n : Term}
    (hst : GFact.ProtoFact Fact.stI1 [I, sid, R, k, n] ∈ state) :
    exists p, exists hp : p < dt.length,
      exists q, exists hq : q < dt.length,
        exists r, exists hr : r < dt.length,
          p < i ∧ q < p ∧ r < q ∧
          (dt[p]'hp).lawfulRule = i1Send ∧
          (dt[q]'hq).lawfulRule = initA ∧
          (dt[r]'hr).lawfulRule = registerPsk ∧
          GFact.Fr k ∈ filterLinear (dt[r]'hr).premise := by
  obtain ⟨p, hp, state0, hpi, hi1, hpre0, hsetup⟩ :=
    stI1_origin_has_setupI htr hpre hst
  obtain ⟨q, hq, r, hr, hqp, hrq, hinit, hregister, hfr⟩ :=
    setupI_psk_provenance htr hpre0 hsetup
  exact ⟨p, hp, q, hq, r, hr, hpi, hqp, hrq, hi1, hinit, hregister, hfr⟩

/-- The complete responder predecessor chain from an available `StR1` fact to
the registration step that consumed the key's freshness resource. -/
theorem stR1_psk_provenance {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {R sid I k n : Term}
    (hst : GFact.ProtoFact Fact.stR1 [R, sid, I, k, n] ∈ state) :
    exists p, exists hp : p < dt.length,
      exists q, exists hq : q < dt.length,
        exists r, exists hr : r < dt.length,
          p < i ∧ q < p ∧ r < q ∧
          (dt[p]'hp).lawfulRule = r1Receive ∧
          (dt[q]'hq).lawfulRule = initB ∧
          (dt[r]'hr).lawfulRule = registerPsk ∧
          GFact.Fr k ∈ filterLinear (dt[r]'hr).premise := by
  obtain ⟨p, hp, state0, hpi, hr1, hpre0, hsetup⟩ :=
    stR1_origin_has_setupR htr hpre hst
  obtain ⟨q, hq, r, hr, hqp, hrq, hinit, hregister, hfr⟩ :=
    setupR_psk_provenance htr hpre0 hsetup
  exact ⟨p, hp, q, hq, r, hr, hpi, hqp, hrq, hr1, hinit, hregister, hfr⟩

end TamaleanMinimalExample.PskProvenance
