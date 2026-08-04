import TamaleanCore.FreshSecrecy

/-!
# Generic accepted-cipher secrecy kernel

This module factors the second reusable layer of the nonce-secrecy argument.
Suppose a protocol accepts a ground constructor term `cipher` carrying a logical
`secret`, and the attacker has construction knowledge of that cipher.  Checked
`KU` sources leave four cases:

* `pub` and `gen_fresh` contradict the cipher's constructor shape;
* immediate constructor production must expose an honestly fresh `KU` premise;
* `coerce` is collapsed to a generic `KD` extraction boundary.

The two nontrivial cases are described by `AnalysisCertificate`.  Its callbacks
are deliberately local:

* `constructorSource` identifies one actual `KU` premise of the concrete
  constructor step and certifies its honest fresh use;
* `extractionBoundary` interprets the finite network-output boundary as the
  escape condition, honest freshness of the accepted secret, or an honestly
  fresh key among the already-recorded destructor obligations.

In either key case, `FreshSecrecy.honestFreshUse_and_KU_implies_escape` discharges
the recursive deduction.  A future finite analyzer/checker therefore only needs
to construct these two certificates from protocol output and accepted-message
patterns; it does not reproduce attacker-deduction induction.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

namespace AcceptedCipher

open DeductionBoundary FreshSecrecy

/-- Evidence that a ground term is a function application.  For the free term
algebra this immediately rules out both public constants and fresh atoms. -/
structure ConstructedTerm (term : Sig.GTerm) where
  head : Sig.FunSym
  args : List Sig.GTerm
  term_eq : term = .func head args

namespace ConstructedTerm

theorem notFresh {term : Sig.GTerm} (shape : ConstructedTerm term) :
    ¬ term.IsFresh := by
  rw [shape.term_eq]
  simp [GTerm.IsFresh]

theorem notConst {term : Sig.GTerm} (shape : ConstructedTerm term) :
    ¬ term.IsConst := by
  rw [shape.term_eq]
  simp [GTerm.IsConst]

end ConstructedTerm

/-- The finite, protocol-facing analysis needed for an accepted ciphertext.

`Accepted dt cipher secret` may carry trace-dependent assumptions such as the
honest freshness use of the cipher's long-term key. -/
structure AnalysisCertificate (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (Escape : GDetailedTrace Sig → Prop)
    (Accepted : GDetailedTrace Sig → Sig.GTerm → Sig.GTerm → Prop) where
  /-- If a generated constructor rule immediately produced the accepted cipher,
  one of its actual `KU` premises is an honestly consumed fresh key. -/
  constructorSource : ∀ {dt : GDetailedTrace Sig} {p : Nat}
    (hp : p < dt.length) {cipher secret : Sig.GTerm},
    Accepted dt cipher secret →
    (dt[p]'hp).lawfulRule ∈ AttackerRules.kuApplyRules Sig →
    GFact.KU cipher ∈ (dt[p]'hp).conclusion →
    ∃ key, HonestFreshUse dt key ∧ GFact.KU key ∈ (dt[p]'hp).premise
  /-- Interpreting a generic KD boundary for the accepted cipher requires only
  three outcomes: escape, honest origin of the accepted secret, or an honestly
  fresh key already present among the boundary's checked KU obligations. -/
  extractionBoundary : ∀ {dt : GDetailedTrace Sig},
    registry.DetailedTraces dt →
    ∀ {cipher secret : Sig.GTerm} {upper : Nat},
    Accepted dt cipher secret →
    (boundary : KDExtractionBoundary registry axioms dt cipher upper) →
    Escape dt ∨ HonestFreshUse dt secret ∨
      ∃ key, key ∈ boundary.obligationKeys ∧ HonestFreshUse dt key

/-- Construction knowledge of an accepted constructor ciphertext forces either
the protocol escape condition or an honest freshness origin for its logical
secret. -/
theorem acceptedCipher_KU_implies_escape_or_secretFresh
    (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (hKD : kdSourceCoverCheck registry axioms = true)
    (hKU : kuSourceCoverCheck registry = true)
    (hPayload : freshPayloadCheck registry = true)
    (hFrFromFresh : registry.frFromFreshB = true)
    (Escape : GDetailedTrace Sig → Prop)
    (freshGuard : OutputGuardCertificate registry axioms Escape)
    (Accepted : GDetailedTrace Sig → Sig.GTerm → Sig.GTerm → Prop)
    (analysis : AnalysisCertificate registry axioms Escape Accepted)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {cipher secret : Sig.GTerm}
    (haccepted : Accepted dt cipher secret)
    (hshape : ConstructedTerm cipher)
    (hConstructible : GFact.KU cipher ∈ state) :
    Escape dt ∨ HonestFreshUse dt secret := by
  obtain ⟨p, hp, _hpi, hconcl, _hrulemem, hside⟩ :=
    fact_origin hpre hConstructible
  let targetVal : Sig.TermValuation := fun _ => cipher
  have hsource : (dt[p]'hp).lawfulRule ∈ kuSourceRules Sig := by
    apply (kuSourceCoverCheck_sound registry hKU) htr hp (qv := targetVal)
    simpa [kuQuery, targetVal, GFactPattern.eval,
      GTermPattern.eval] using hconcl
  have htr' := htr
  obtain ⟨_final, hsteps⟩ := htr'
  obtain ⟨state0, _state1, hpre0, htransition⟩ := hsteps.decompose hp
  rcases List.mem_append.mp hsource with hbase | hconstructor
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases hbase with hcoerce | hpub | hgenFresh
    · obtain ⟨boundary⟩ :=
        coerce_conclusion_extraction_boundary registry axioms hKD htr hp
          hcoerce hconcl
      rcases analysis.extractionBoundary htr haccepted boundary with
          hescape | hsecretUse | ⟨key, hkey, hkeyUse⟩
      · exact .inl hescape
      · exact .inr hsecretUse
      · obtain ⟨q, keyState, _hq, _hqp, hqpre, hqKU⟩ :=
          boundary.obligation key hkey
        exact .inl (honestFreshUse_and_KU_implies_escape
          registry axioms hKD hKU hPayload hFrFromFresh Escape freshGuard
          htr hfu q keyState hqpre hkeyUse hqKU)
    · have hconst := AttackerRules.pub_concludes_const hp hpub hconcl hside
      exact (hshape.notConst hconst).elim
    · have hfr := AttackerRules.genFresh_consumes_fresh hp hgenFresh hconcl
      have hfrState : GFact.Fr cipher ∈ state0 :=
        htransition.premise_avail _ (Multiset.mem_filter.mp hfr).1
      have hfreshCipher : cipher.IsFresh :=
        reachable_Fr_isFresh registry hPayload hpre0 hfrState
      exact (hshape.notFresh hfreshCipher).elim
  · obtain ⟨key, hkeyUse, hkeyPremise⟩ :=
      analysis.constructorSource hp haccepted hconstructor hconcl
    have hkeyState : GFact.KU key ∈ state0 :=
      htransition.premise_avail _ hkeyPremise
    exact .inl (honestFreshUse_and_KU_implies_escape
      registry axioms hKD hKU hPayload hFrFromFresh Escape freshGuard
      htr hfu p state0 hpre0 hkeyUse hkeyState)

end AcceptedCipher

end TamaleanCore
