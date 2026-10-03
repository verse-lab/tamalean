import Tamalean.Core.Proof.Sources.Deduction
import Tamalean.Core.Theory.RTheoryFreshSound
import Tamalean.Core.Proof.Sources.FreshSafeOnConstructorsSound
import Tamalean.Examples.Minimal.Properties

/-!
# MinimalPSK nonce-secrecy kernel

This file proves the small protocol-specific source facts used by the first
secrecy plan.  A manual strong induction collapses arbitrary KD destructor
chains into extraction paths with concrete decryption-key obligations.  The
resulting theorems expose only the small AND--OR fact cases consumed by
`NonceSources.lean`; no protocol rule or checker axiom is added.
-/

namespace Tamalean.Examples.Minimal.NonceSecrecy

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern
  Tamalean.Examples.Minimal.Properties

/-! ## Reachability bookkeeping

`ReachableFactBefore` stores the fact **normalized** (`SourceSets.lean`), which under
MinimalPSK's equational carrier is no longer the fact itself.  It still costs nothing to
discharge: every fact a reachable state holds is a fixed point of the normalizer
(`GSteps.state_normalized`), so membership in a reachable prefix is exactly the witness
required. -/

/-- Exhibit a `ReachableFactBefore` from plain membership in a reachable prefix state. -/
private theorem reachableFactBefore_of_mem {dt : GDetailedTrace protocolSig} {i j : Nat}
    (hji : j < i) {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take j) state)
    {f : GFact protocolSig} (hf : f ∈ state) :
    ReachableFactBefore registry dt i f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  have hnorm : registry.theory.normFact f = f := by
    rcases hf with hlinear | hpersistent
    · exact hstateNorm.1 _ hlinear
    · exact hstateNorm.2 _ hpersistent
  exact ⟨j, hji, state, hpre, by rw [hnorm]; exact hf⟩

/-- `ReachableFactBefore` sees its fact only through the normalizer. -/
private theorem reachableFactBefore_of_normFact_eq {dt : GDetailedTrace protocolSig}
    {i : Nat} {f g : GFact protocolSig}
    (hf : ReachableFactBefore registry dt i f)
    (h : registry.theory.normFact f = registry.theory.normFact g) :
    ReachableFactBefore registry dt i g := by
  obtain ⟨j, hji, state, hpre, hmem⟩ := hf
  exact ⟨j, hji, state, hpre, by rw [← h]; exact hmem⟩

/-- A fresh atom is its own normal form. -/
private theorem normTerm_of_isFresh {t : Term} (h : t.IsFresh) :
    registry.theory.normTerm t = t := by
  cases t with
  | fresh n => rfl
  | const c => exact absurd h (by simp [GTerm.IsFresh])
  | func f args => exact absurd h (by simp [GTerm.IsFresh])

/-! ## Relational KD extraction paths with recorded decryption obligations -/

/-- A destructor path extracting `result` from an original deconstruction
carrier.  The list records exactly the keys required by `sdec` edges; pair
projections add no key obligation. -/
private inductive ExtractionPath : Term -> Term -> List Term -> Prop where
  | refl (t : Term) : ExtractionPath t t []
  | fst {x y carrier keys} :
      ExtractionPath (pairT x y) carrier keys -> ExtractionPath x carrier keys
  | snd {x y carrier keys} :
      ExtractionPath (pairT x y) carrier keys -> ExtractionPath y carrier keys
  | sdec {m k carrier keys} :
      ExtractionPath (sencT m k) carrier keys ->
        ExtractionPath m carrier (k :: keys)

namespace ExtractionPath

/-- Any predicate closed under the three available destructor steps holds of
the result of an extraction whenever it holds of the original carrier. -/
private theorem holds_of_closed {P : Term -> Prop} {result carrier : Term}
    {keys : List Term} (path : ExtractionPath result carrier keys)
    (hfst : forall x y, P (pairT x y) -> P x)
    (hsnd : forall x y, P (pairT x y) -> P y)
    (hsdec : forall m k, P (sencT m k) -> P m)
    (hcarrier : P carrier) : P result := by
  induction path with
  | refl _ => exact hcarrier
  | fst path ih => exact hfst _ _ (ih hcarrier)
  | snd path ih => exact hsnd _ _ (ih hcarrier)
  | sdec path ih => exact hsdec _ _ (ih hcarrier)

/-- A fresh carrier has no constructor layer to project or decrypt, so an
extraction from it is necessarily reflexive. -/
private theorem of_fresh_carrier {result carrier : Term} {keys : List Term}
    (path : ExtractionPath result carrier keys) (hfresh : carrier.IsFresh) :
    result = carrier ∧ keys = [] := by
  induction path with
  | refl _ => exact ⟨rfl, rfl⟩
  | @fst x y carrier keys path ih =>
      obtain ⟨heq, _⟩ := ih hfresh
      exact (hfresh.not_func Fun.pair [x, y] heq.symm).elim
  | @snd x y carrier keys path ih =>
      obtain ⟨heq, _⟩ := ih hfresh
      exact (hfresh.not_func Fun.pair [x, y] heq.symm).elim
  | @sdec m k carrier keys path ih =>
      obtain ⟨heq, _⟩ := ih hfresh
      exact (hfresh.not_func Fun.senc [m, k] heq.symm).elim

/-- If an extraction result is not the encrypted carrier itself, extracting it
from `senc(message,key)` must cross an `sdec` edge, so that outer encryption key
occurs among the recorded obligations. -/
private theorem senc_key_mem_of_result_ne {result carrier : Term} {keys : List Term}
    (path : ExtractionPath result carrier keys) :
    ∀ {message key}, carrier = sencT message key -> result ≠ carrier -> key ∈ keys := by
  induction path with
  | refl t =>
      intro message key _hne hne
      exact (hne rfl).elim
  | @fst x y carrier keys path ih =>
      intro message key hcarrier _hne
      apply ih hcarrier
      intro heq
      rw [hcarrier] at heq
      simp [pairT, sencT] at heq
  | @snd x y carrier keys path ih =>
      intro message key hcarrier _hne
      apply ih hcarrier
      intro heq
      rw [hcarrier] at heq
      simp [pairT, sencT] at heq
  | @sdec m k carrier keys path ih =>
      intro message key hcarrier _hne
      by_cases heq : sencT m k = carrier
      · have hkeys : k = key := by
          rw [hcarrier] at heq
          simp [sencT] at heq
          exact heq.2
        exact List.mem_cons.mpr (.inl hkeys.symm)
      · exact List.mem_cons_of_mem _ (ih hcarrier heq)

/-- In particular a fresh atom extracted from an encrypted carrier records the
carrier's encryption key. -/
private theorem senc_key_mem_of_fresh_result {result message key : Term}
    {keys : List Term} (path : ExtractionPath result (sencT message key) keys)
    (hfresh : result.IsFresh) : key ∈ keys :=
  path.senc_key_mem_of_result_ne rfl
    (hfresh.not_func Fun.senc [message, key])

/-- Destruction of a first protocol ciphertext can expose only the ciphertext,
its tagged plaintext, the tag, or its fresh nonce. -/
private theorem first_ciphertext_cases {result nonce key : Term}
    {keys : List Term}
    (path : ExtractionPath result
      (sencT (pairT (.const "1") nonce) key) keys)
    (hnonce : nonce.IsFresh) :
    result = sencT (pairT (.const "1") nonce) key ∨
    result = pairT (.const "1") nonce ∨
    result = .const "1" ∨ result = nonce := by
  let cipher := sencT (pairT (.const "1") nonce) key
  let payload := pairT (.const "1") nonce
  let P : Term -> Prop := fun t =>
    t = cipher ∨ t = payload ∨ t = .const "1" ∨ t = nonce
  exact path.holds_of_closed
    (P := P)
    (by
      intro x y h
      rcases h with h | h | h | h
      · simp [cipher, sencT, pairT] at h
      · have hxy : x = .const "1" ∧ y = nonce := by
          simpa [payload, pairT] using h
        exact .inr (.inr (.inl hxy.1))
      · simp [pairT] at h
      · exact (hnonce.not_func Fun.pair [x, y] h.symm).elim)
    (by
      intro x y h
      rcases h with h | h | h | h
      · simp [cipher, sencT, pairT] at h
      · have hxy : x = .const "1" ∧ y = nonce := by
          simpa [payload, pairT] using h
        exact .inr (.inr (.inr hxy.2))
      · simp [pairT] at h
      · exact (hnonce.not_func Fun.pair [x, y] h.symm).elim)
    (by
      intro m k h
      rcases h with h | h | h | h
      · have hmk : m = payload := by
          simpa [cipher, sencT] using congrArg (β := Term)
            (fun t => match t with
              | .func .senc (message :: _key :: []) => message
              | _ => t) h
        exact .inr (.inl hmk)
      · simp [payload, sencT, pairT] at h
      · simp [sencT] at h
      · exact (hnonce.not_func Fun.senc [m, k] h.symm).elim)
    (.inl rfl)

/-- A fresh atom extracted from a first protocol ciphertext is exactly its
nonce payload.  In particular, the extraction crosses the outer symmetric
encryption and therefore requires its key. -/
private theorem fresh_from_first_ciphertext {result nonce key : Term}
    {keys : List Term}
    (path : ExtractionPath result
      (sencT (pairT (.const "1") nonce) key) keys)
    (hresult : result.IsFresh) (hnonce : nonce.IsFresh) :
    result = nonce ∧ key ∈ keys := by
  have heq : result = nonce := by
    rcases path.first_ciphertext_cases hnonce with h | h | h | h
    · exact (hresult.not_func Fun.senc
        [pairT (.const "1") nonce, key] (h.trans rfl)).elim
    · exact (hresult.not_func Fun.pair
        [.const "1", nonce] (h.trans rfl)).elim
    · exfalso
      apply hresult.not_const
      rw [h]
      trivial
    · exact h
  exact ⟨heq, path.senc_key_mem_of_fresh_result hresult⟩

/-- Destruction of a second protocol ciphertext stops at the opaque hash. -/
private theorem second_ciphertext_cases {result nonce key : Term}
    {keys : List Term}
    (path : ExtractionPath result
      (sencT (pairT (.const "2") (hashT nonce)) key) keys) :
    result = sencT (pairT (.const "2") (hashT nonce)) key ∨
    result = pairT (.const "2") (hashT nonce) ∨
    result = .const "2" ∨ result = hashT nonce := by
  let cipher := sencT (pairT (.const "2") (hashT nonce)) key
  let payload := pairT (.const "2") (hashT nonce)
  let hashed := hashT nonce
  let P : Term -> Prop := fun t =>
    t = cipher ∨ t = payload ∨ t = .const "2" ∨ t = hashed
  exact path.holds_of_closed
    (P := P)
    (by
      intro x y h
      rcases h with h | h | h | h
      · simp [cipher, sencT, pairT, hashT] at h
      · have hxy : x = .const "2" ∧ y = hashed := by
          simpa [payload, pairT] using h
        exact .inr (.inr (.inl hxy.1))
      · simp [pairT] at h
      · simp [hashed, pairT, hashT] at h)
    (by
      intro x y h
      rcases h with h | h | h | h
      · simp [cipher, sencT, pairT, hashT] at h
      · have hxy : x = .const "2" ∧ y = hashed := by
          simpa [payload, pairT] using h
        exact .inr (.inr (.inr hxy.2))
      · simp [pairT] at h
      · simp [hashed, pairT, hashT] at h)
    (by
      intro m k h
      rcases h with h | h | h | h
      · have hmk : m = payload := by
          simpa [cipher, sencT] using congrArg (β := Term)
            (fun t => match t with
              | .func .senc (message :: _key :: []) => message
              | _ => t) h
        exact .inr (.inl hmk)
      · simp [payload, sencT, pairT] at h
      · simp [sencT] at h
      · simp [hashed, sencT, hashT] at h)
    (.inl rfl)

/-- No fresh atom can be extracted from the responder's second ciphertext:
the nonce occurs only below the opaque hash constructor. -/
private theorem no_fresh_from_second_ciphertext {result nonce key : Term}
    {keys : List Term}
    (path : ExtractionPath result
      (sencT (pairT (.const "2") (hashT nonce)) key) keys)
    (hresult : result.IsFresh) : False := by
  rcases path.second_ciphertext_cases with h | h | h | h
  · exact (hresult.not_func Fun.senc
      [pairT (.const "2") (hashT nonce), key] (h.trans rfl)).elim
  · exact (hresult.not_func Fun.pair
      [.const "2", hashT nonce] (h.trans rfl)).elim
  · apply hresult.not_const
    rw [h]
    trivial
  · exact (hresult.not_func Fun.h [nonce] (h.trans rfl)).elim

end ExtractionPath

/-- One concrete construction-knowledge obligation imposed by a decryption
step.  It records the actual trace prefix in which the required key was
available, rather than merely remembering the key syntactically. -/
private structure KUObligation (dt : GDetailedTrace protocolSig) where
  key : Term
  stepAt : Nat
  state : GState protocolSig
  beforeSteps : GSteps registry initialState (dt.take stepAt) state
  available : GFact.KU key ∈ state

/-- Result of collapsing an arbitrary KD destructor chain.  The root carrier
was received from a genuine `Out` fact at `outAt`; `path` explains how the
requested target is extracted from it, and every decryption key in that path
has a corresponding reachable `KU` obligation. -/
private structure KDExtractionBoundary (dt : GDetailedTrace protocolSig)
    (target : Term) where
  carrier : Term
  outAt : Nat
  outBefore : GState protocolSig
  outPrefix : GSteps registry initialState (dt.take outAt) outBefore
  outAvailable : GFact.Out carrier ∈ outBefore
  obligations : List (KUObligation dt)
  path : ExtractionPath target carrier (obligations.map KUObligation.key)

/-- The only immediate producers of `KD(t)` in MinimalPSK.

Matching is *modulo the theory* (MinimalPSK's `equations:` are folded into the registry's
carrier), so what the scan pins down is the producing step's **normalized** parameter. -/
private lemma kd_only_intruder_destructors {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {t : Term}
    (hC : GFact.KD t ∈ step.conclusion) :
    (step.lawfulRule = AttackerRules.irecv protocolSig ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = t) ∨
    (step.lawfulRule = AttackerRules.kdApply protocolSig fstAxiom ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = t) ∨
    (step.lawfulRule = AttackerRules.kdApply protocolSig sndAxiom ∧
      registry.theory.normTerm (step.valuation ⟨1⟩) = t) ∨
    (step.lawfulRule = AttackerRules.kdApply protocolSig sdecAxiom ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = t) := by
  rw [GStep.mem_conclusion] at hC
  obtain ⟨fp, hfp, heval⟩ := hC
  rw [registry_rules] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    rw [h] at hfp <;>
    simp_all [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
      AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
      AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
      AttackerRules.kdApplyRule, GTermPattern.occursIn,
      GTermPattern.occursInList, fstAxiom, sndAxiom, sdecAxiom,
      registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
      initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
      b2Send, b2SendRule, a2Receive, a2ReceiveRule,
      GFactPattern.evalT, GFactPattern.eval, registry_theory]
  all_goals
    first
    | (rcases hfp with rfl|rfl|rfl|rfl|rfl <;> simp_all)

/-- Only compromise and the two honest send rules conclude network outputs. -/
lemma out_only_revealPsk_i1Send_b2Send {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {t : Term}
    (hC : GFact.Out t ∈ step.conclusion) :
    (step.lawfulRule = revealPsk ∧
      registry.theory.normTerm (step.valuation ⟨2⟩) = t) ∨
    (step.lawfulRule = i1Send ∧
      sencT (pairT (.const "1") (registry.theory.normTerm (step.valuation ⟨4⟩)))
        (registry.theory.normTerm (step.valuation ⟨3⟩)) = t) ∨
    (step.lawfulRule = b2Send ∧
      sencT (pairT (.const "2")
          (hashT (registry.theory.normTerm (step.valuation ⟨4⟩))))
        (registry.theory.normTerm (step.valuation ⟨3⟩)) = t) := by
  psk_sources hmem htheory hC <;> simp_all [sencT, pairT, hashT]

/-- Only `registerPsk` produces a PSK fact, and its key parameter is fixed by
the produced fact. -/
lemma psk_only_registerPsk {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {A B k : Term}
    (hC : GFact.ProtoFact Fact.Psk [A, B, k] ∈ step.conclusion) :
    step.lawfulRule = registerPsk ∧
      registry.theory.normTerm (step.valuation ⟨0⟩) = k := by
  psk_sources hmem htheory hC

/-- The key emitted by a concrete compromise step came from a registered PSK,
whose registration side condition makes it a fresh atom.

As everywhere below, what a premise/conclusion pins down is the **normalized**
parameter: the step stores `Psk(A↓, B↓, psk↓)`, and `registerPsk`'s `isFresh` side
condition is itself checked on the normal form. -/
theorem revealPsk_key_isFresh {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule = revealPsk) :
    (registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)).IsFresh := by
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
  have htheory := htrans.theory_eq
  have hpskPrem : GFact.ProtoFact Fact.Psk
      [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩),
       registry.theory.normTerm ((dt[p]'hp).valuation ⟨2⟩)] ∈ (dt[p]'hp).premise := by
    rw [GStep.mem_premise]
    refine ⟨.ProtoFact .Psk [mv 0, mv 1, mv 2], ?_, ?_⟩
    · rw [hrule]
      simp [revealPsk, revealPskRule, mv]
    · rw [htheory]
      rfl
  have hpsk := htrans.premise_avail _ hpskPrem
  obtain ⟨q, hq, _hqp, hconcl, hqrule, hqside⟩ :=
    fact_origin hpre0 hpsk
  have hqtheory := registry.step_theory htr hq
  obtain ⟨hregister, hkey⟩ :=
    psk_only_registerPsk hqrule hqtheory hconcl
  have hfresh := hqside (GTermCondition.isFresh (mv 0)) (by
    rw [hregister]
    simp [registerPsk, registerPskRule, mv])
  rw [← hkey]
  simpa [GTermCondition.evalT, GTermCondition.eval, hqtheory,
    registry_theory, mv] using hfresh

/-- Collapse every concrete KD chain to the network `Out` fact from which its
carrier originated.  Pair projections are retained in `path`; every symmetric
decryption crossed by the chain contributes a concrete, earlier `KU(key)`
obligation.  The proof is well-founded solely because each selected producer
lies in a strict trace prefix. -/
private theorem kd_extraction_boundary {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) :
    forall (i : Nat) {state : GState protocolSig},
      GSteps registry initialState (dt.take i) state ->
      forall {t : Term}, GFact.KD t ∈ state ->
        ∃ b : KDExtractionBoundary dt t,
          b.outAt < i ∧ ∀ o ∈ b.obligations, o.stepAt < i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro state hpre t hKD
      obtain ⟨p, hp, hpi, hconcl, hrule, _hside⟩ := fact_origin hpre hKD
      obtain ⟨sf, hsteps⟩ := htr
      obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
      have htheory := htrans.theory_eq
      rcases kd_only_intruder_destructors hrule htheory hconcl with
          ⟨heq, ht⟩ | ⟨heq, ht⟩ | ⟨heq, ht⟩ | ⟨heq, ht⟩
      · have houtPrem : GFact.Out t ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.Out (mv 0), ?_, ?_⟩
          · rw [heq]
            simp [AttackerRules.irecv, AttackerRules.x, mv]
          · rw [htheory]
            exact congrArg GFact.Out ht
        exact ⟨
          { carrier := t
            outAt := p
            outBefore := state0
            outPrefix := hpre0
            outAvailable := htrans.premise_avail _ houtPrem
            obligations := []
            path := .refl t }, hpi, by simp⟩
      · let y := registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩)
        have hcarrierPrem : GFact.KD (pairT t y) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD (pairP (mv 0) (mv 1)), ?_, ?_⟩
          · rw [heq]
            simp [AttackerRules.kdApply, AttackerRules.kdApplyRule, fstAxiom,
              GTermPattern.occursIn, GTermPattern.occursInList, pairP, mv]
          · rw [htheory]
            exact congrArg (fun z => GFact.KD (pairT z y)) ht
        have hcarrierState : GFact.KD (pairT t y) ∈ state0 :=
          htrans.premise_avail _ hcarrierPrem
        obtain ⟨boundary, hbOut, hbObl⟩ := ih p hpi hpre0 hcarrierState
        exact ⟨
          { carrier := boundary.carrier
            outAt := boundary.outAt
            outBefore := boundary.outBefore
            outPrefix := boundary.outPrefix
            outAvailable := boundary.outAvailable
            obligations := boundary.obligations
            path := .fst boundary.path },
          Nat.lt_trans hbOut hpi,
          fun o ho => Nat.lt_trans (hbObl o ho) hpi⟩
      · let x := registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩)
        have hcarrierPrem : GFact.KD (pairT x t) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD (pairP (mv 0) (mv 1)), ?_, ?_⟩
          · rw [heq]
            simp [AttackerRules.kdApply, AttackerRules.kdApplyRule, sndAxiom,
              GTermPattern.occursIn, GTermPattern.occursInList, pairP, mv]
          · rw [htheory]
            exact congrArg (fun z => GFact.KD (pairT x z)) ht
        have hcarrierState : GFact.KD (pairT x t) ∈ state0 :=
          htrans.premise_avail _ hcarrierPrem
        obtain ⟨boundary, hbOut, hbObl⟩ := ih p hpi hpre0 hcarrierState
        exact ⟨
          { carrier := boundary.carrier
            outAt := boundary.outAt
            outBefore := boundary.outBefore
            outPrefix := boundary.outPrefix
            outAvailable := boundary.outAvailable
            obligations := boundary.obligations
            path := .snd boundary.path },
          Nat.lt_trans hbOut hpi,
          fun o ho => Nat.lt_trans (hbObl o ho) hpi⟩
      · let key := registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩)
        have hcarrierPrem : GFact.KD (sencT t key) ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD (sencP (mv 0) (mv 1)), ?_, ?_⟩
          · rw [heq]
            simp [AttackerRules.kdApply, AttackerRules.kdApplyRule, sdecAxiom,
              GTermPattern.occursIn, GTermPattern.occursInList, sencP, mv]
          · rw [htheory]
            exact congrArg (fun z => GFact.KD (sencT z key)) ht
        have hkeyPrem : GFact.KU key ∈ (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KU (mv 1), ?_, ?_⟩
          · rw [heq]
            simp [AttackerRules.kdApply, AttackerRules.kdApplyRule, sdecAxiom,
              GTermPattern.occursIn, GTermPattern.occursInList, mv]
          · rw [htheory]
            rfl
        have hcarrierState : GFact.KD (sencT t key) ∈ state0 :=
          htrans.premise_avail _ hcarrierPrem
        have hkeyState : GFact.KU key ∈ state0 :=
          htrans.premise_avail _ hkeyPrem
        obtain ⟨boundary, hbOut, hbObl⟩ := ih p hpi hpre0 hcarrierState
        let obligation : KUObligation dt :=
          { key := key
            stepAt := p
            state := state0
            beforeSteps := hpre0
            available := hkeyState }
        refine ⟨
          { carrier := boundary.carrier
            outAt := boundary.outAt
            outBefore := boundary.outBefore
            outPrefix := boundary.outPrefix
            outAvailable := boundary.outAvailable
            obligations := obligation :: boundary.obligations
            path := .sdec boundary.path },
          Nat.lt_trans hbOut hpi, ?_⟩
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact hpi
        · exact Nat.lt_trans (hbObl o ho) hpi

/-- The two KD sources needed for a fresh atom.  Either the atom itself was a
network output, or it was extracted from an honest first message, which also
requires construction knowledge of that message's encryption key. -/
theorem fresh_KD_sources_firstCipher {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s : Term} (hfresh : s.IsFresh) (hKD : GFact.KD s ∈ state) :
    ReachableFactBefore registry dt i (GFact.Out s) ∨
      exists k,
        ReachableFactBefore registry dt i
          (GFact.Out (sencT (pairT (.const "1") s) k)) ∧
        ReachableFactBefore registry dt i (GFact.KU k) := by
  obtain ⟨boundary, hbOut, hbObl⟩ := kd_extraction_boundary htr i hpre hKD
  obtain ⟨p, hp, _hpo, hconcl, hrule, hside⟩ :=
    fact_origin boundary.outPrefix boundary.outAvailable
  have htheory := registry.step_theory htr hp
  rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
      ⟨hreveal, _hcarrier⟩ | ⟨_hi1, hcarrier⟩ | ⟨_hb2, hcarrier⟩
  · have hcarrierFresh : boundary.carrier.IsFresh := by
      rw [← _hcarrier]
      exact revealPsk_key_isFresh htr hp hreveal
    obtain ⟨hs, _⟩ := boundary.path.of_fresh_carrier hcarrierFresh
    left
    refine reachableFactBefore_of_mem hbOut boundary.outPrefix ?_
    exact (congrArg GFact.Out hs).symm ▸ boundary.outAvailable
  · have path' := boundary.path
    rw [← hcarrier] at path'
    have hnonceFresh :
        (registry.theory.normTerm ((dt[p]'hp).valuation ⟨4⟩)).IsFresh := by
      have h := hside (GTermCondition.isFresh (mv 4)) (by
        rw [_hi1]
        simp [i1Send, i1SendRule, mv])
      simpa [GTermCondition.evalT, GTermCondition.eval, htheory,
        registry_theory, mv] using h
    obtain ⟨hs, hkey⟩ :=
      ExtractionPath.fresh_from_first_ciphertext path' hfresh
        hnonceFresh
    obtain ⟨obligation, hob, hkeyeq⟩ := List.mem_map.mp hkey
    right
    refine ⟨registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩), ?_, ?_⟩
    · refine reachableFactBefore_of_mem hbOut boundary.outPrefix ?_
      have hterm :
          sencT (pairT (.const "1") s)
              (registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩)) =
            boundary.carrier :=
        (congrArg
          (fun nonce => sencT (pairT (.const "1") nonce)
            (registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩))) hs).trans hcarrier
      exact (congrArg GFact.Out hterm).symm ▸ boundary.outAvailable
    · exact reachableFactBefore_of_mem (hbObl _ hob) obligation.beforeSteps
        (hkeyeq ▸ obligation.available)
  · have path' := boundary.path
    rw [← hcarrier] at path'
    exact (ExtractionPath.no_fresh_from_second_ciphertext path' hfresh).elim

/-- Destruction knowledge of the responder's accepted first ciphertext comes
from an exact honest first-message output.  A compromise output is a fresh PSK
and cannot contain the structured ciphertext; the other honest output has an
incompatible tagged shape. -/
theorem firstCiphertext_KD_source_Out {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s k : Term}
    (hKD : GFact.KD (sencT (pairT (.const "1") s) k) ∈ state) :
    ReachableFactBefore registry dt i
      (GFact.Out (sencT (pairT (.const "1") s) k)) := by
  let cipher := sencT (pairT (.const "1") s) k
  obtain ⟨boundary, hbOut, _hbObl⟩ := kd_extraction_boundary htr i hpre hKD
  obtain ⟨p, hp, _hpo, hconcl, hrule, hside⟩ :=
    fact_origin boundary.outPrefix boundary.outAvailable
  have htheory := registry.step_theory htr hp
  rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
      ⟨hreveal, _hcarrier⟩ | ⟨hi1, hcarrier⟩ | ⟨_hb2, hcarrier⟩
  · have hcarrierFresh : boundary.carrier.IsFresh := by
      rw [← _hcarrier]
      exact revealPsk_key_isFresh htr hp hreveal
    obtain ⟨hcipher, _⟩ := boundary.path.of_fresh_carrier hcarrierFresh
    have hfreshCipher : cipher.IsFresh := by
      change (sencT (pairT (.const "1") s) k).IsFresh
      rw [hcipher]
      exact hcarrierFresh
    exact (hfreshCipher.not_func Fun.senc
      [pairT (.const "1") s, k] rfl).elim
  · have hnonceFresh :
        (registry.theory.normTerm ((dt[p]'hp).valuation ⟨4⟩)).IsFresh := by
      have h := hside (GTermCondition.isFresh (mv 4)) (by
        rw [hi1]
        simp [i1Send, i1SendRule, mv])
      simpa [GTermCondition.evalT, GTermCondition.eval, htheory,
        registry_theory, mv] using h
    have path' := boundary.path
    rw [← hcarrier] at path'
    rcases path'.first_ciphertext_cases hnonceFresh with
        hsame | hpair | htag | hnonce
    · refine reachableFactBefore_of_mem hbOut boundary.outPrefix ?_
      exact (congrArg GFact.Out (hsame.trans hcarrier)).symm ▸ boundary.outAvailable
    · simp [sencT, pairT] at hpair
    · simp [sencT] at htag
    · exact (hnonceFresh.not_func Fun.senc
        [pairT (.const "1") s, k] hnonce.symm).elim
  · have path' := boundary.path
    rw [← hcarrier] at path'
    rcases path'.second_ciphertext_cases with
        hsame | hpair | htag | hhash
    · simp [sencT, pairT, hashT] at hsame
    · simp [sencT, pairT, hashT] at hpair
    · simp [sencT] at htag
    · simp [sencT, hashT] at hhash

/-! ## Protocol-specific honest-fresh witnesses -/

/-- A `registerPsk` consumption is an honest freshness use. -/
theorem registerPsk_freshUse {dt : GDetailedTrace protocolSig} {k : Term}
    {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule = registerPsk)
    (hcons : GFact.Fr k ∈ filterLinear (dt[p]'hp).premise) :
    HonestFreshUse dt k := by
  refine ⟨p, hp, hcons, ?_⟩
  rw [hrule]
  intro heq
  have hname := congrArg (fun rule : GLawfulProtocolRule protocolSig =>
    rule.rule.name) heq
  simp [registerPsk, registerPskRule, AttackerRules.genFresh] at hname

/-- An `i1Send` consumption of its nonce is an honest freshness use. -/
theorem i1Send_freshUse {dt : GDetailedTrace protocolSig} {s : Term}
    {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule = i1Send)
    (hcons : GFact.Fr s ∈ filterLinear (dt[p]'hp).premise) :
    HonestFreshUse dt s := by
  refine ⟨p, hp, hcons, ?_⟩
  rw [hrule]
  intro heq
  have hname := congrArg (fun rule : GLawfulProtocolRule protocolSig =>
    rule.rule.name) heq
  simp [i1Send, i1SendRule, AttackerRules.genFresh] at hname

/-- An `i1Send` step's sole `setupI` premise pins its psk parameter: premise
*membership* (unlike state membership) determines the firing's valuation. -/
theorem i1Send_psk_of_setupI_premise {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) {p : Nat} (hp : p < dt.length)
    (hrule : (dt[p]'hp).lawfulRule = i1Send) {args : List Term}
    (hprem : GFact.ProtoFact Fact.Setup_I args ∈ (dt[p]'hp).premise)
    {k : Term} (hk : args[3]? = some k) :
    registry.theory.normTerm ((dt[p]'hp).valuation ⟨3⟩) = k := by
  have htheory := registry.step_theory htr hp
  rw [GStep.mem_premise] at hprem
  obtain ⟨fp, hfpmem, hfpeval⟩ := hprem
  rw [hrule] at hfpmem
  simp only [i1Send, i1SendRule, List.mem_cons, List.not_mem_nil, or_false] at hfpmem
  rcases hfpmem with rfl | rfl
  · simp only [GFactPattern.evalT, htheory, registry_theory,
      GTheory.ofRTheoryCS_normFact, normFact_ProtoFact, GFactPattern.eval,
      List.map_cons, List.map_nil, GTermPattern.eval_metaVar] at hfpeval
    injection hfpeval with _ hargs
    subst hargs
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hk
    exact hk
  · simp only [GFactPattern.evalT, htheory, registry_theory,
      GTheory.ofRTheoryCS_normFact, normFact_Fr, GFactPattern.eval] at hfpeval
    exact GFact.noConfusion rfl (heq_of_eq hfpeval)

/-- Pinned variant of `fresh_KD_sources_firstCipher`: when the fresh atom is
known to be consumed by a concrete `i1Send` step, the honest carrier's key is
THAT step's psk parameter — the extraction obligation names the antecedent's
key rather than an arbitrary one. -/
theorem fresh_KD_sources_firstCipher_pinned {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s k : Term} {q : Nat} (hq : q < dt.length)
    (hqrule : (dt[q]'hq).lawfulRule = i1Send)
    (hqfr : GFact.Fr s ∈ filterLinear (dt[q]'hq).premise)
    (hqkey : registry.theory.normTerm ((dt[q]'hq).valuation ⟨3⟩) = k)
    (hKD : GFact.KD s ∈ state) :
    ReachableFactBefore registry dt i (GFact.Out s) ∨
      (ReachableFactBefore registry dt i
          (GFact.Out (sencT (pairT (.const "1") s) k)) ∧
        ReachableFactBefore registry dt i (GFact.KU k)) := by
  have hfresh : s.IsFresh :=
    HonestFreshUse.isFresh (by decide) htr (i1Send_freshUse hq hqrule hqfr)
  rcases fresh_KD_sources_firstCipher htr hpre hfresh hKD with
      hout | ⟨k', houtC, hkuK⟩
  · exact .inl hout
  · -- identify the producer of the honest carrier and pin its key to `k`
    obtain ⟨j, hji, statej, hprej, houtMem⟩ := houtC
    -- the state stores the *normalized* output fact; spell that out
    have houtMem' : GFact.Out (registry.theory.normTerm
        (sencT (pairT (.const "1") s) k')) ∈ statej := houtMem
    have hnorm_s : registry.theory.normTerm s = s := normTerm_of_isFresh hfresh
    have hrhs : registry.theory.normTerm (sencT (pairT (.const "1") s) k')
        = sencT (pairT (.const "1") s) (registry.theory.normTerm k') :=
      congrArg
        (fun nonce => sencT (pairT (.const "1") nonce) (registry.theory.normTerm k'))
        hnorm_s
    obtain ⟨p, hp, _hpo, hconcl, hrule, hside⟩ := fact_origin hprej houtMem'
    have htheory := registry.step_theory htr hp
    rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
        ⟨hreveal, hcar⟩ | ⟨hi1, hcar⟩ | ⟨_hb2, hcar⟩
    · -- a compromise output is a fresh atom, not a structured ciphertext
      have hcarFresh := revealPsk_key_isFresh htr hp hreveal
      rw [hcar] at hcarFresh
      simp [sencT, pairT, GTerm.IsFresh] at hcarFresh
    · -- the honest sender: its consumed nonce is `s`, so it is the step `q`
      rw [hrhs] at hcar
      have hcar' := hcar
      simp only [sencT, pairT] at hcar'
      injection hcar' with _ hargs
      injection hargs with hpaireq hrest
      injection hrest with hk3 _
      injection hpaireq with _ hargs2
      injection hargs2 with _ hrest2
      injection hrest2 with hs4 _
      have hfrPrem : GFact.Fr s ∈ filterLinear (dt[p]'hp).premise := by
        refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
        rw [GStep.mem_premise]
        refine ⟨.Fr (mv 4), ?_, ?_⟩
        · rw [hi1]
          simp [i1Send, i1SendRule, mv]
        · rw [htheory]
          exact congrArg GFact.Fr hs4
      have hpq : p = q :=
        fresh_consumed_unique (GRuleRegistry.frFromFresh_of_B (by decide))
          htr hfu hp hq hfrPrem hqfr
      subst hpq
      -- the two keys have the same normal form, which is all reachability sees
      have hkk : registry.theory.normTerm k' = k := hk3.symm.trans hqkey
      have hknorm : registry.theory.normTerm k = k := by
        rw [← hkk]; exact registry.theory.normTerm_idempotent k'
      have hOut : GFact.Out (sencT (pairT (.const "1") s) k) ∈ statej := by
        rw [hrhs, hkk] at houtMem'
        exact houtMem'
      exact .inr ⟨reachableFactBefore_of_mem hji hprej hOut,
        reachableFactBefore_of_normFact_eq hkuK
          (congrArg GFact.KU (hkk.trans hknorm.symm))⟩
    · -- the responder's tagged output cannot match the "1" tag
      simp [sencT, pairT, hashT] at hcar

/-- **Deconstruction-complete source for a registered psk.**  A value consumed
fresh by `registerPsk` is only ever an encryption *key*, never a first-message
payload, so — mirroring Tamarin's single `Reveal_psk` source for `!KU(~psk)` —
its destruction knowledge has exactly one origin: a network output of the
value itself (which only `Reveal_psk` produces).  The cipher-extraction case
of `fresh_KD_sources_firstCipher` is impossible here, because a matching honest
`i1Send` output would force the psk to equal that step's fresh nonce, colliding
two distinct fresh consumers (`fresh_consumed_unique`) and hence identifying
`registerPsk` with `i1Send`. -/
theorem fresh_KD_sources_registeredPsk {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s : Term} {q : Nat} (hq : q < dt.length)
    (hqrule : (dt[q]'hq).lawfulRule = registerPsk)
    (hqfr : GFact.Fr s ∈ filterLinear (dt[q]'hq).premise)
    (hKD : GFact.KD s ∈ state) :
    ReachableFactBefore registry dt i (GFact.Out s) := by
  have hfresh : s.IsFresh :=
    HonestFreshUse.isFresh (by decide) htr (registerPsk_freshUse hq hqrule hqfr)
  rcases fresh_KD_sources_firstCipher htr hpre hfresh hKD with
      hout | ⟨k, houtC, _hkuK⟩
  · exact hout
  · -- the cipher-extraction case is impossible for a registered psk
    obtain ⟨j, _hji, statej, hprej, houtMem⟩ := houtC
    -- the state stores the *normalized* output fact; spell that out
    have houtMem' : GFact.Out (registry.theory.normTerm
        (sencT (pairT (.const "1") s) k)) ∈ statej := houtMem
    have hnorm_s : registry.theory.normTerm s = s := normTerm_of_isFresh hfresh
    have hrhs : registry.theory.normTerm (sencT (pairT (.const "1") s) k)
        = sencT (pairT (.const "1") s) (registry.theory.normTerm k) :=
      congrArg
        (fun nonce => sencT (pairT (.const "1") nonce) (registry.theory.normTerm k))
        hnorm_s
    obtain ⟨p, hp, _hpo, hconcl, hrule, hside⟩ := fact_origin hprej houtMem'
    have htheory := registry.step_theory htr hp
    rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
        ⟨hreveal, hcar⟩ | ⟨hi1, hcar⟩ | ⟨_hb2, hcar⟩
    · -- a compromise output is a fresh atom, not a structured ciphertext
      have hcarFresh := revealPsk_key_isFresh htr hp hreveal
      rw [hcar] at hcarFresh
      simp [sencT, pairT, GTerm.IsFresh] at hcarFresh
    · -- honest sender: its fresh nonce would equal the psk `s`, colliding two
      -- distinct fresh consumers (`registerPsk` step `q` and `i1Send` step `p`)
      rw [hrhs] at hcar
      have hcar' := hcar
      simp only [sencT, pairT] at hcar'
      injection hcar' with _ hargs
      injection hargs with hpaireq _
      injection hpaireq with _ hargs2
      injection hargs2 with _ hrest2
      injection hrest2 with hs4 _
      have hfrPrem : GFact.Fr s ∈ filterLinear (dt[p]'hp).premise := by
        refine Multiset.mem_filter.mpr ⟨?_, rfl⟩
        rw [GStep.mem_premise]
        refine ⟨.Fr (mv 4), ?_, ?_⟩
        · rw [hi1]
          simp [i1Send, i1SendRule, mv]
        · rw [htheory]
          exact congrArg GFact.Fr hs4
      have hpq : p = q :=
        fresh_consumed_unique (GRuleRegistry.frFromFresh_of_B (by decide))
          htr hfu hp hq hfrPrem hqfr
      subst hpq
      rw [hi1] at hqrule
      have hname := congrArg (fun rule : GLawfulProtocolRule protocolSig =>
        rule.rule.name) hqrule
      simp [i1Send, i1SendRule, registerPsk, registerPskRule] at hname
    · -- the responder's tagged output cannot match the "1" tag
      simp [sencT, pairT, hashT] at hcar

/-! ## Exact construction-knowledge sources -/

/-- The complete producer classification for construction knowledge in the
concrete MinimalPSK registry. -/
private lemma ku_only_coerce_pub_genFresh_or_constructor {step : GStep protocolSig}
    (hmem : step.lawfulRule ∈ registry.rules)
    (htheory : step.theory = registry.theory) {t : Term}
    (hC : GFact.KU t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.coerce protocolSig ∨
    step.lawfulRule = AttackerRules.pub protocolSig ∨
    step.lawfulRule = AttackerRules.genFresh protocolSig ∨
    step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig Fun.h ∨
    step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig Fun.senc ∨
    step.lawfulRule.rule = AttackerRules.kuApplyRule protocolSig Fun.pair := by
  psk_sources hmem htheory hC

/-- Constructing a symmetric encryption requires construction knowledge of
its concrete key. -/
private lemma senc_kuApply_key_premise {step : GStep protocolSig} {message key : Term}
    (htheory : step.theory = registry.theory)
    (hku : step.lawfulRule.rule =
      AttackerRules.kuApplyRule protocolSig Fun.senc)
    (hC : GFact.KU (sencT message key) ∈ step.conclusion) :
    GFact.KU key ∈ step.premise := by
  have heq : key = registry.theory.normTerm (step.valuation ⟨1⟩) := by
    rw [GStep.mem_conclusion, hku] at hC
    obtain ⟨fp, hfp, heval⟩ := hC
    simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hfp
    subst hfp
    rw [htheory] at heval
    -- the conclusion is the *normalized* instance, argument-wise at the `senc` head
    have heval' :
        GFact.KU (sencT (registry.theory.normTerm (step.valuation ⟨0⟩))
            (registry.theory.normTerm (step.valuation ⟨1⟩)))
          = GFact.KU (sencT message key) := heval
    injection heval' with hterm
    rw [sencT, sencT] at hterm
    injection hterm with _ hargs
    injection hargs with _ hrest
    injection hrest with h1 _
    exact h1.symm
  rw [GStep.mem_premise]
  refine ⟨.KU (mv 1), ?_, ?_⟩
  · rw [hku]
    simp [AttackerRules.kuApplyRule, protocolSig, mv]
  · rw [htheory]
    exact congrArg GFact.KU heq.symm

/-- For an honestly consumed fresh atom, the only possible immediate source of
construction knowledge is the `KD -> KU` coercion.  The returned `KD` fact is
available in the coercion step's reachable pre-state. -/
theorem honestFreshUse_KU_source_KD {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {t : Term} (huse : HonestFreshUse dt t) (hKU : GFact.KU t ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD t) := by
  have hfresh : t.IsFresh := HonestFreshUse.isFresh (by decide) htr huse
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have htheory := registry.step_theory htr hp
  rcases ku_only_coerce_pub_genFresh_or_constructor hrule htheory hconcl with
      hcoerce | hpub | hgenFresh | hhash | hsenc | hpair
  · have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = t := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : t = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [AttackerRules.coerce, AttackerRules.x,
          AttackerRules.x_id, GFactPattern.evalT, GFactPattern.eval,
          htheory, registry_theory] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD t ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]
        simp [AttackerRules.coerce]
      · rw [htheory]
        exact congrArg GFact.KD ht
    exact reachableFactBefore_of_mem hpi hpre0 (htrans.premise_avail _ hKDPrem)
  · exact (AttackerRules.pub_not_producer hp hpub hconcl hside hfresh).elim
  · obtain ⟨q, hq, hqcons, hqnotGenFresh⟩ := huse
    exact (AttackerRules.genFresh_not_producer
      (registry := registry) (GRuleRegistry.frFromFresh_of_B (by decide))
      htr hfu hp hq hgenFresh hconcl hqcons hqnotGenFresh).elim
  -- the three construction rules: `FreshSafe` is false for a destructor carrier, but the
  -- law survives at every *constructor* head, which is all `kuApply` ever uses
  · exact (AttackerRules.kuApply_not_producer_of_constructors hp hhash
      (registry.step_freshSafeOnConstructors htr hp
        (GTheory.ConstructorStructural.freshSafeOnConstructors theory_constructorStructural))
      hconcl hfresh).elim
  · exact (AttackerRules.kuApply_not_producer_of_constructors hp hsenc
      (registry.step_freshSafeOnConstructors htr hp
        (GTheory.ConstructorStructural.freshSafeOnConstructors theory_constructorStructural))
      hconcl hfresh).elim
  · exact (AttackerRules.kuApply_not_producer_of_constructors hp hpair
      (registry.step_freshSafeOnConstructors htr hp
        (GTheory.ConstructorStructural.freshSafeOnConstructors theory_constructorStructural))
      hconcl hfresh).elim

/-- Sources for construction of the responder's accepted first ciphertext.
The ciphertext either entered construction knowledge through `KD -> KU`, or
the attacker constructed it and therefore knew its key.  The already-known
`KU(s)` constructor premise is deliberately not repeated. -/
theorem firstCiphertext_KU_sources {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s k : Term}
    (hKU : GFact.KU (sencT (pairT (.const "1") s) k) ∈ state) :
    ReachableFactBefore registry dt i
      (GFact.KD (sencT (pairT (.const "1") s) k)) ∨
    ReachableFactBefore registry dt i (GFact.KU k) := by
  let cipher := sencT (pairT (.const "1") s) k
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have htheory := registry.step_theory htr hp
  rcases ku_only_coerce_pub_genFresh_or_constructor hrule htheory hconcl with
      hcoerce | hpub | hgenFresh | hhash | hsenc | hpair
  · have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = cipher := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : cipher = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [cipher, AttackerRules.coerce, AttackerRules.x,
          AttackerRules.x_id, GFactPattern.evalT, GFactPattern.eval,
          htheory, registry_theory] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD cipher ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]
        simp [AttackerRules.coerce]
      · rw [htheory]
        exact congrArg GFact.KD ht
    left
    exact reachableFactBefore_of_mem hpi hpre0 (htrans.premise_avail _ hKDPrem)
  · have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
    simp [sencT, GTerm.IsConst] at hconst
  · obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hfr := AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl
    have hfreshCipher : cipher.IsFresh := reachable_Fr_isFresh registry (by decide) hpre0
      (htrans.premise_avail _ (Multiset.mem_filter.mp hfr).1)
    exact (hfreshCipher.not_func Fun.senc
      [pairT (.const "1") s, k] rfl).elim
  · -- a hash is not an encryption, once the normalizer is pushed past the head
    rw [GStep.mem_conclusion, hhash] at hconcl
    obtain ⟨fp, hfp, heval⟩ := hconcl
    simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hfp
    subst hfp
    rw [htheory] at heval
    have heval' : GFact.KU (GTerm.func Fun.h
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩)])
        = GFact.KU cipher := heval
    simp [cipher, sencT] at heval'
  · obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    right
    exact reachableFactBefore_of_mem hpi hpre0
      (htrans.premise_avail _ (senc_kuApply_key_premise htheory hsenc hconcl))
  · -- a pair is not an encryption, once the normalizer is pushed past the head
    rw [GStep.mem_conclusion, hpair] at hconcl
    obtain ⟨fp, hfp, heval⟩ := hconcl
    simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hfp
    subst hfp
    rw [htheory] at heval
    have heval' : GFact.KU (GTerm.func Fun.pair
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩)])
        = GFact.KU cipher := heval
    simp [cipher, sencT] at heval'

/-- Destruction knowledge of the initiator's accepted second ciphertext comes
from an exact honest second-message output.  A compromise output is a fresh PSK
and cannot contain the structured ciphertext; the honest first message has an
incompatible tagged shape. -/
theorem secondCiphertext_KD_source_Out {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s k : Term}
    (hKD : GFact.KD (sencT (pairT (.const "2") (hashT s)) k) ∈ state) :
    ReachableFactBefore registry dt i
      (GFact.Out (sencT (pairT (.const "2") (hashT s)) k)) := by
  let cipher := sencT (pairT (.const "2") (hashT s)) k
  obtain ⟨boundary, hbOut, _hbObl⟩ := kd_extraction_boundary htr i hpre hKD
  obtain ⟨p, hp, _hpo, hconcl, hrule, hside⟩ :=
    fact_origin boundary.outPrefix boundary.outAvailable
  have htheory := registry.step_theory htr hp
  rcases out_only_revealPsk_i1Send_b2Send hrule htheory hconcl with
      ⟨hreveal, _hcarrier⟩ | ⟨hi1, hcarrier⟩ | ⟨_hb2, hcarrier⟩
  · have hcarrierFresh : boundary.carrier.IsFresh := by
      rw [← _hcarrier]
      exact revealPsk_key_isFresh htr hp hreveal
    obtain ⟨hcipher, _⟩ := boundary.path.of_fresh_carrier hcarrierFresh
    have hfreshCipher : cipher.IsFresh := by
      change (sencT (pairT (.const "2") (hashT s)) k).IsFresh
      rw [hcipher]
      exact hcarrierFresh
    exact (hfreshCipher.not_func Fun.senc
      [pairT (.const "2") (hashT s), k] rfl).elim
  · have hnonceFresh :
        (registry.theory.normTerm ((dt[p]'hp).valuation ⟨4⟩)).IsFresh := by
      have h := hside (GTermCondition.isFresh (mv 4)) (by
        rw [hi1]
        simp [i1Send, i1SendRule, mv])
      simpa [GTermCondition.evalT, GTermCondition.eval, htheory,
        registry_theory, mv] using h
    have path' := boundary.path
    rw [← hcarrier] at path'
    rcases path'.first_ciphertext_cases hnonceFresh with
        hsame | hpair | htag | hnonce
    · simp [sencT, pairT, hashT] at hsame
    · simp [sencT, pairT, hashT] at hpair
    · simp [sencT] at htag
    · exact (hnonceFresh.not_func Fun.senc
        [pairT (.const "2") (hashT s), k] hnonce.symm).elim
  · have path' := boundary.path
    rw [← hcarrier] at path'
    rcases path'.second_ciphertext_cases with
        hsame | hpair | htag | hhash
    · refine reachableFactBefore_of_mem hbOut boundary.outPrefix ?_
      exact (congrArg GFact.Out (hsame.trans hcarrier)).symm ▸ boundary.outAvailable
    · simp [sencT, pairT, hashT] at hpair
    · simp [sencT] at htag
    · simp [sencT, hashT] at hhash

/-- Sources for construction of the initiator's accepted second ciphertext.
The ciphertext either entered construction knowledge through `KD -> KU`, or
the attacker constructed it and therefore knew its key. -/
theorem secondCiphertext_KU_sources {dt : GDetailedTrace protocolSig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {s k : Term}
    (hKU : GFact.KU (sencT (pairT (.const "2") (hashT s)) k) ∈ state) :
    ReachableFactBefore registry dt i
      (GFact.KD (sencT (pairT (.const "2") (hashT s)) k)) ∨
    ReachableFactBefore registry dt i (GFact.KU k) := by
  let cipher := sencT (pairT (.const "2") (hashT s)) k
  obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
  have htheory := registry.step_theory htr hp
  rcases ku_only_coerce_pub_genFresh_or_constructor hrule htheory hconcl with
      hcoerce | hpub | hgenFresh | hhash | hsenc | hpair
  · have htr' := htr
    obtain ⟨_final, hsteps⟩ := htr'
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have ht : registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) = cipher := by
      rw [GStep.conclusion, hcoerce] at hconcl
      have heq : cipher = registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩) := by
        simpa [cipher, AttackerRules.coerce, AttackerRules.x,
          AttackerRules.x_id, GFactPattern.evalT, GFactPattern.eval,
          htheory, registry_theory] using hconcl
      exact heq.symm
    have hKDPrem : GFact.KD cipher ∈ (dt[p]'hp).premise := by
      rw [GStep.mem_premise]
      refine ⟨.KD AttackerRules.x, ?_, ?_⟩
      · rw [hcoerce]
        simp [AttackerRules.coerce]
      · rw [htheory]
        exact congrArg GFact.KD ht
    left
    exact reachableFactBefore_of_mem hpi hpre0 (htrans.premise_avail _ hKDPrem)
  · have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
    simp [sencT, GTerm.IsConst] at hconst
  · obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    have hfr := AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl
    have hfreshCipher : cipher.IsFresh := reachable_Fr_isFresh registry (by decide) hpre0
      (htrans.premise_avail _ (Multiset.mem_filter.mp hfr).1)
    exact (hfreshCipher.not_func Fun.senc
      [pairT (.const "2") (hashT s), k] rfl).elim
  · -- a hash is not an encryption, once the normalizer is pushed past the head
    rw [GStep.mem_conclusion, hhash] at hconcl
    obtain ⟨fp, hfp, heval⟩ := hconcl
    simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hfp
    subst hfp
    rw [htheory] at heval
    have heval' : GFact.KU (GTerm.func Fun.h
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩)])
        = GFact.KU cipher := heval
    simp [cipher, sencT] at heval'
  · obtain ⟨_final, hsteps⟩ := htr
    obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
    right
    exact reachableFactBefore_of_mem hpi hpre0
      (htrans.premise_avail _ (senc_kuApply_key_premise htheory hsenc hconcl))
  · -- a pair is not an encryption, once the normalizer is pushed past the head
    rw [GStep.mem_conclusion, hpair] at hconcl
    obtain ⟨fp, hfp, heval⟩ := hconcl
    simp only [AttackerRules.kuApplyRule, List.mem_singleton] at hfp
    subst hfp
    rw [htheory] at heval
    have heval' : GFact.KU (GTerm.func Fun.pair
        [registry.theory.normTerm ((dt[p]'hp).valuation ⟨0⟩),
         registry.theory.normTerm ((dt[p]'hp).valuation ⟨1⟩)])
        = GFact.KU cipher := heval
    simp [cipher, sencT] at heval'

end Tamalean.Examples.Minimal.NonceSecrecy
