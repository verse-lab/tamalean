import Tamalean.Test.Sources.DerivedFamilies
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Test.Spthy.MinimalSpthy
import Tamalean.Core.Proof.Derivations.RegistrySourcesExact
import Tamalean.Core.Proof.Derivations.KeyedOriginExact

/-!
# Derivation certificates

The derivation a source case records runs (`DerivationShape.run_sound`), and a list of sources
whose every case records one is exact (`ExactSources`, `DerivationSound.lean`).  This file
checks:

* that the derived sources of MinimalPSK and of the model read from `minimal.spthy` are exact,
  by instance search alone: the frontend registered the instance, and neither model proves or
  checks anything for it;
* that a list with a case that records no derivation is not exact, and has no instance;
* the certificate at instances of MinimalPSK's derived cases: a received ciphertext is coerced,
  and a received pair with a fresh name inside is decrypted, projected and rebuilt, each from a
  state that has the case's ingredient facts, to a state that has the queried fact, with steps
  that meet pairing and fresh names as the model's criteria state them;
* three derivations in turn through one knowledge, as an assembly of derivations runs them: the
  third resumes at a `KD` the second concluded, after the output was consumed, and the nine
  steps derive no fact twice;
* the fresh-names branch: an extraction to `KD` of a public name yields its `KU`;
* why the instance must be well-formed: at a wrong arity a construction concludes another fact;
* the axioms of the theorems, those of the signature source's certificate and records
  (`KeyedOriginExact.lean`) among them.
-/

namespace Tamalean.Test.Sources.DerivationCertificates

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Witness
open Tamalean.Core.RegistrySources

/-! ## The derived sources are exact, by instance search

The frontend registers the instance for the list it derives, by
`derivedDefaultSourcesStructural_exact`.  A registry's `DefaultSources.sources` names that list
through its instance, which instance search does not unfold; the tactics look a certificate up
through `findCertificate`, which does, as they do for `CertifiedSources`. -/

section MinimalPSK
open Tamalean.Examples.Minimal.MinimalPSK

/-- MinimalPSK's default sources, as the frontend derived them from its registry. -/
example : ExactSources (derivedDefaultSourcesStructural registry axioms
    [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
    ([Fun.senc] : List Fun) rfl registry_sourcesCheck) := inferInstance

/-- A list that extends them by exact ones is exact. -/
example : ExactSources (derivedDefaultSourcesStructural registry axioms
    [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
    ([Fun.senc] : List Fun) rfl registry_sourcesCheck ++ []) := inferInstance

/-- They record the attacker steps of their derivations, the requirement the statement that a
solved leaf yields an attack takes (`StepRecordingSources`); the frontend registers it too. -/
example : StepRecordingSources (derivedDefaultSourcesStructural registry axioms
    [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
    ([Fun.senc] : List Fun) rfl registry_sourcesCheck) := inferInstance

end MinimalPSK

section MinimalSpthy
open Tamalean.Test.Spthy.MinimalExample

/-- The default sources of the model read from `minimal.spthy`. -/
example : ExactSources (derivedDefaultSourcesStructural registry axioms
    [Register_psk, Reveal_psk, Init_A, Init_B, I_1_send, R_1_receive, B_2_send, A_2_receive]
    ([Fun.senc] : List Fun) rfl registry_sourcesCheck) := inferInstance

end MinimalSpthy

open Lean Meta in
/-- Whether the tactics' lookup finds the derivation certificate of `registry`'s default
sources. -/
private def exactDefault (registry : Name) : MetaM Bool := do
  let refs ← mkAppOptM ``DefaultSources.sources #[none, some (mkConst registry), none]
  return (← findCertificate ``ExactSources refs).isSome

run_meta do
  for registry in [``Tamalean.Examples.Minimal.MinimalPSK.registry,
      ``Tamalean.Test.Spthy.MinimalExample.registry] do
    unless ← exactDefault registry do
      throwError "no `ExactSources` for the default sources of `{registry}`"

open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern

private abbrev S := protocolSig

/-- MinimalPSK's default sources are exact. -/
private theorem sources_exact :
    ∀ r ∈ (DefaultSources.sources : List (SourceRefinement registry)), r.Exact :=
  (inferInstance : ExactSources (derivedDefaultSourcesStructural registry axioms
    [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
    ([Fun.senc] : List Fun) rfl registry_sourcesCheck)).exact

/-! ## A case without a derivation -/

/-- A case that says the fact is known, and not how. -/
private def known : FactSourceCase S := { description := "known", ingredientFacts := [] }

/-- A refinement of `KU(?0)` with that one case. -/
private def unexplained : SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    { registry.rawSources ((GFactPattern.KU (.metaVar ⟨0⟩)).subst σ.toSubst) with
      refined := some ⟨fun _ _ => some [known]⟩ }

/-- It is not exact: its case records no derivation. -/
theorem unexplained_not_exact : ¬ unexplained.Exact := by
  intro h
  have hR : ∀ R ∈ (unexplained.sourcesFor []).refined, R.Exact := h []
  obtain ⟨d, hd, -⟩ := hR ⟨fun _ _ => some [known]⟩ rfl ⟨0, 0⟩ [] [known] rfl known
    (List.mem_singleton_self _)
  cases hd

/-- So no list that contains it is. -/
example : ¬ ExactSources (DefaultSources.sources ++ [unexplained]) :=
  fun h => unexplained_not_exact (h.exact _ (by simp))

/-- Instance search finds no certificate for such a list. -/
example : True := by
  fail_if_success (have : ExactSources [unexplained] := inferInstance)
  fail_if_success
    (have : ExactSources (derivedDefaultSourcesStructural registry axioms
      [registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send, a2Receive]
      ([Fun.senc] : List Fun) rfl registry_sourcesCheck ++ [unexplained]) := inferInstance)
  trivial

/-! ## The setting

The terms of a run of MinimalPSK's initiator, as in `Derivations.lean`. -/

/-- MinimalPSK's criteria, as the frontend declares them, and the data a derivation reads. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev D : CriteriaData S := criteria.checkerData

private def A : Term := .const "A"
private def one : Term := .const "1"
private def psk : Term := .fresh 0
private def n : Term := .fresh 3

/-- The payload of the first message, `<'1', ~n>`, and the message, `senc(<'1', ~n>, ~psk)`. -/
private def payload : Term := pairT one n
private def m1 : Term := sencT payload psk

/-- The valuation sending `?k` to the `k`-th term. -/
private def val (l : List Term) : S.TermValuation := fun id => l.getD id.val (.const "")

/-- The cases the model's default sources give the query `F` in the context `ctx`. -/
private def casesOf (F : GFactPattern S) (ctx : Ctx S) : List (FactSourceCase S) :=
  ((registry.resolveSources DefaultSources.sources F).refined.bind
    (·.alternatives (Supply.ofCtx ctx) ctx)).getD []

/-- The names of the steps' rules. -/
private def names (steps : List (StepD S)) : List String :=
  steps.map fun st => (registry.rules[st.rule]?.map (·.name)).getD "?"

private theorem structural : registry.theory.ConstructorStructural :=
  GTheory.constructorStructural_spec _ rfl

private theorem normalized (l : List (GFact S))
    (h : l.all (fun g => decide (registry.theory.normFact g = g)) = true) :
    ∀ g ∈ l, registry.theory.FactNormalized g :=
  fun g hg => (of_decide_eq_true (List.all_eq_true.mp h g hg) : registry.theory.normFact g = g)

private theorem destructorFree_KU {t : Term} (h : t.constructorOnly = true) :
    (GFact.KU t : GFact S).DestructorFree := by
  intro u hu
  simp only [GFact.terms, List.mem_singleton] at hu
  subst hu
  exact h

private theorem wellFormed_KU {t : Term} (h : t.wellFormed = true) :
    (GFact.KU t : GFact S).TermsWellFormed := by
  intro u hu
  simp only [GFact.terms, List.mem_singleton] at hu
  subst hu
  exact h

private theorem destructorFree_KD {t : Term} (h : t.constructorOnly = true) :
    (GFact.KD t : GFact S).DestructorFree := by
  intro u hu
  simp only [GFact.terms, List.mem_singleton] at hu
  subst hu
  exact h

private theorem wellFormed_KD {t : Term} (h : t.wellFormed = true) :
    (GFact.KD t : GFact S).TermsWellFormed := by
  intro u hu
  simp only [GFact.terms, List.mem_singleton] at hu
  subst hu
  exact h

private theorem some_getD {α : Type} {o : Option α} (h : o.isSome = true) (d : α) :
    o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some a => rfl

private theorem nothing_agrees (s : GState S) : ({} : Knowledge S).Agrees s :=
  ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

/-! ## The certificate at an instance of a derived case

A case of the model's default sources has its certificate, because the list is exact.  At an
instance, from a state that supplies the case's ingredient facts, the steps the case's
derivation gives are a derivation run to a state that yields the queried fact, and they meet
pairing and fresh names as MinimalPSK's criteria state them. -/

/-- The certificate of the `i`-th case of the query `F`. -/
private theorem case_certified {F : GFactPattern S} {ctx : Ctx S} {i : Nat}
    {c : FactSourceCase S} (hc : (casesOf F ctx)[i]? = some c) :
    ∃ d, c.derivation = some d ∧ ∀ D : CriteriaData S, c.DerivationSound registry D F d := by
  have hS : (registry.resolveSources DefaultSources.sources F).Exact :=
    registry.resolveSources_exact sources_exact F
  have hmem : c ∈ casesOf F ctx := List.mem_of_getElem? hc
  unfold casesOf at hmem
  cases hR : (registry.resolveSources DefaultSources.sources F).refined with
  | none => simp [hR] at hmem
  | some R =>
      cases hcs : R.alternatives (Supply.ofCtx ctx) ctx with
      | none => simp [hR, hcs] at hmem
      | some cases =>
          simp only [hR, Option.bind_some, hcs, Option.getD_some] at hmem
          exact hS R hR _ ctx cases hcs c hmem

/-- **The steps of a derived case run**: at the instance `tv` of the `i`-th case of the query
`F`, from a state that supplies the case's ingredient facts and that the knowledge agrees with,
to a state that yields the queried fact, with steps that meet pairing and fresh names. -/
private theorem case_runs {F : GFactPattern S} {ctx : Ctx S} {i : Nat} {c : FactSourceCase S}
    {tv : List Term} {known : Knowledge S} {steps : List (StepD S)} {s : GState S}
    (hc : (casesOf F ctx)[i]? = some c)
    (h : c.stepsAt registry D known F (val tv) = some steps) (hag : known.Agrees s)
    (hsup : known.Supplies s (c.ingredientFacts.map (·.evalT registry.theory (val tv))))
    (hdf : (F.evalT registry.theory (val tv)).DestructorFree)
    (hwf : (F.evalT registry.theory (val tv)).TermsWellFormed) :
    ∃ s', GSteps registry s (traceOfD registry steps) s' ∧
      Derivation.Yields D s' (F.evalT registry.theory (val tv)) ∧
      Derivation.Consumes s s' (c.ingredientFacts.map (·.evalT registry.theory (val tv))) ∧
      pairingCriterion registry [registryPairingHead] (traceOfD registry steps) ∧
      freshNamesCriterion (traceOfD registry steps) := by
  obtain ⟨d, hd, hcert⟩ := case_certified hc
  simp only [FactSourceCase.stepsAt, hd, Option.bind_some] at h
  obtain ⟨known', hrun⟩ := DerivationShape.steps_eq_some.mp h
  obtain ⟨s', hr, hy, hcons⟩ := (hcert D).run (val tv) s known known' steps hag hsup hdf hwf hrun
  have hlocal := Derivation.Run.stepLocal_builtin (heads := [registryPairingHead])
    (hm := registry_mergeFacts) (fresh := some registryFreshNames)
    (order := some registryDeconstructionFirst) (normal := none) hr
  exact ⟨s', hr.steps, hy, hcons, hlocal.1, hlocal.2 rfl⟩

/-! ### A received ciphertext is coerced -/

/-- The first case of `KU(senc(?0, ?1))`: received in an output, and lifted; the receipt's
step, which concludes `KD` of the message, is recorded. -/
private def received : FactSourceCase S :=
  { description := "received (anchored, flat)", ingredientFacts := [.Out (sencP (mv 0) (mv 1))],
    derivation := some (.extractLift []), concluded := [.KD (sencP (mv 0) (mv 1))] }

private theorem received_case : (casesOf (.KU (sencP (mv 0) (mv 1))) [])[0]? = some received := by
  decide +kernel

/-- Its steps at the first message. -/
private def cipherSteps : List (StepD S) :=
  (received.stepsAt registry D {} (.KU (sencP (mv 0) (mv 1))) (val [payload, psk])).getD []

example : names cipherSteps = ["irecv", "coerce"] := by decide +kernel

/-- From a state with the first message on the network, they run to a state with `KU` of the
message, and consume the output. -/
theorem cipher_received : ∃ s', GSteps registry ⟨{GFact.Out m1}, ∅⟩
    (traceOfD registry cipherSteps) s' ∧ GFact.KU m1 ∈ s'.persistent ∧
    pairingCriterion registry [registryPairingHead] (traceOfD registry cipherSteps) ∧
    freshNamesCriterion (traceOfD registry cipherSteps) := by
  have hq : (GFactPattern.KU (sencP (mv 0) (mv 1))).evalT registry.theory (val [payload, psk]) =
      GFact.KU m1 := by decide +kernel
  have hi : received.ingredientFacts.map (·.evalT registry.theory (val [payload, psk])) =
      [GFact.Out m1] := by decide +kernel
  have hsteps : received.stepsAt registry D {} (.KU (sencP (mv 0) (mv 1)))
      (val [payload, psk]) = some cipherSteps := some_getD (by decide +kernel) []
  obtain ⟨s', hs, hy, -, hp, hf⟩ := case_runs (s := ⟨{GFact.Out m1}, ∅⟩) received_case hsteps
    (nothing_agrees _)
    (by rw [hi]; exact ⟨.inl (Multiset.mem_singleton_self _), fun _ h => (nomatch h)⟩)
    (by rw [hq]; exact destructorFree_KU (by decide))
    (by rw [hq]; exact wellFormed_KU (by decide))
  rw [hq] at hy
  exact ⟨s', hs, hy, hp, hf⟩

/-! ### A received pair with a fresh name inside is rebuilt

`KU(<'1', ?2>)` extracted from a first message under its key.  The lift of the decrypted pair is
no `coerce`: the public component is built with `pub`, the nonce is projected and coerced, and
the pair is rebuilt. -/

private def pairCtx : Ctx S := [.factInState (.KU (pairP (constP "1") (mv 2))) ⟨4⟩]

/-- The second case of `KU(<'1', ?2>)`: extracted from an output, under a key, and lifted. -/
private def extracted : FactSourceCase S :=
  ((casesOf (.KU (pairP (constP "1") (mv 2))) pairCtx)[1]?).getD received

private theorem extracted_case :
    (casesOf (.KU (pairP (constP "1") (mv 2))) pairCtx)[1]? = some extracted :=
  some_getD (by decide +kernel) _

/-- Its steps at the first message's payload. -/
private def payloadSteps : List (StepD S) :=
  (extracted.stepsAt registry D {} (.KU (pairP (constP "1") (mv 2)))
    (val [A, A, n, A, A, A, psk])).getD []

example : names payloadSteps = ["irecv", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair"] := by
  decide +kernel

/-- From a state with the first message on the network and the key known, they run to a state
with `KU` of the payload. -/
theorem payload_extracted : ∃ s', GSteps registry ⟨{GFact.Out m1}, {GFact.KU psk}⟩
    (traceOfD registry payloadSteps) s' ∧ GFact.KU payload ∈ s'.persistent ∧
    pairingCriterion registry [registryPairingHead] (traceOfD registry payloadSteps) ∧
    freshNamesCriterion (traceOfD registry payloadSteps) := by
  have hq : (GFactPattern.KU (pairP (constP "1") (mv 2))).evalT registry.theory
      (val [A, A, n, A, A, A, psk]) = GFact.KU payload := by decide +kernel
  have hi : extracted.ingredientFacts.map (·.evalT registry.theory
      (val [A, A, n, A, A, A, psk])) = [GFact.Out m1, GFact.KU psk] := by decide +kernel
  have hsteps : extracted.stepsAt registry D {} (.KU (pairP (constP "1") (mv 2)))
      (val [A, A, n, A, A, A, psk]) = some payloadSteps := some_getD (by decide +kernel) []
  obtain ⟨s', hs, hy, -, hp, hf⟩ := case_runs (s := ⟨{GFact.Out m1}, {GFact.KU psk}⟩)
    extracted_case hsteps (nothing_agrees _)
    (by
      rw [hi]
      refine ⟨.inl (Multiset.mem_singleton_self _), fun g hg => ?_⟩
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, Finset.mem_singleton_self _⟩)
    (by rw [hq]; exact destructorFree_KU (by decide))
    (by rw [hq]; exact wellFormed_KU (by decide))
  rw [hq] at hy
  exact ⟨s', hs, hy, hp, hf⟩

/-! ## Three derivations in turn

One state, one knowledge, three derivations, as an assembly of derivations runs them: `KU(~psk)`
from the revealed key; `KU(<'1', ~n>)`, which receives the first message; and `KU(m1)` by the
received case, which is then the `coerce` alone: `KD(m1)` is known, and the output was consumed,
so the state supplies the ingredient fact without holding it.  The three runs compose, and the
composed run derives no fact twice. -/

private def piece₁ : Derivation.Piece S :=
  ((DerivationShape.extractLift []).run registry D {} (.KU psk) [.Out psk]).getD ([], {})

private def piece₂ : Derivation.Piece S :=
  ((DerivationShape.extractLift [(12, 0)]).run registry D piece₁.2 (.KU payload)
    [.Out m1, .KU psk]).getD ([], {})

private def piece₃ : Derivation.Piece S :=
  ((DerivationShape.extractLift []).run registry D piece₂.2 (.KU m1) [.Out m1]).getD ([], {})

/-- The three derivations' steps. -/
private def threaded : List (StepD S) := piece₁.1 ++ piece₂.1 ++ piece₃.1

example : names threaded = ["irecv", "coerce",
    "irecv", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair", "coerce"] := by decide +kernel

/-- The state with the revealed key and the first message on the network. -/
private def network : GState S := ⟨{GFact.Out psk, GFact.Out m1}, ∅⟩

/-- **The three derivations are one run**, from the network state with nothing known to a state
with `KU` of the message, with the knowledge the third returns. -/
theorem threaded_run : ∃ s', Derivation.Run registry D (fun _ => True) network {}
    (traceOfD registry threaded) s' piece₃.2 ∧ GFact.KU m1 ∈ s'.persistent := by
  have h₁ : (DerivationShape.extractLift []).run registry D {} (.KU psk) [.Out psk] =
      some (piece₁.1, piece₁.2) := some_getD (by decide +kernel) ([], {})
  have h₂ : (DerivationShape.extractLift [(12, 0)]).run registry D piece₁.2 (.KU payload)
      [.Out m1, .KU psk] = some (piece₂.1, piece₂.2) := some_getD (by decide +kernel) ([], {})
  have h₃ : (DerivationShape.extractLift []).run registry D piece₂.2 (.KU m1) [.Out m1] =
      some (piece₃.1, piece₃.2) := some_getD (by decide +kernel) ([], {})
  have hag := nothing_agrees network
  -- the key: received and coerced
  obtain ⟨s₁, r₁, y₁, c₁⟩ := DerivationShape.run_sound structural _ rfl hag
    (s := network) (ingredients := [GFact.Out psk])
    ⟨.inl (by simp [network]), fun _ h => (nomatch h)⟩ (normalized _ (by decide +kernel))
    (destructorFree_KU (by decide)) (wellFormed_KU (by decide)) h₁
  have hm1 : GFact.Out m1 ∈ s₁.linear := by
    rcases c₁ with h | ⟨o, ho, h⟩
    · rw [h]
      simp [network]
    · have hin : GFact.Out m1 ∈ s₁.linear + {GFact.Out o} := by
        rw [← h]
        simp [network]
      rcases Multiset.mem_add.mp hin with h | h
      · exact h
      · rw [Multiset.mem_singleton] at h
        simp only [List.head?_cons, Option.some.injEq, GFact.Out.injEq] at ho
        rw [← ho] at h
        exact absurd h (by decide)
  -- the payload: the message received, decrypted, and the pair rebuilt
  obtain ⟨s₂, r₂, -, -⟩ := DerivationShape.run_sound structural _ rfl (r₁.agrees hag)
    (ingredients := [GFact.Out m1, GFact.KU psk])
    ⟨.inl hm1, fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, y₁⟩⟩
    (normalized _ (by decide +kernel)) (destructorFree_KU (by decide))
    (wellFormed_KU (by decide)) h₂
  -- the message: its `KD` is known, so the lift alone
  obtain ⟨s₃, r₃, y₃, -⟩ := DerivationShape.run_sound structural _ rfl
    (r₂.agrees (r₁.agrees hag)) (ingredients := [GFact.Out m1])
    ⟨.inr (by decide +kernel), fun _ h => (nomatch h)⟩ (normalized _ (by decide +kernel))
    (destructorFree_KU (by decide)) (wellFormed_KU (by decide)) h₃
  refine ⟨s₃, ?_, y₃⟩
  rw [threaded, traceOfD_append, traceOfD_append]
  exact ((r₁.mono fun _ _ => trivial).append (r₂.mono fun _ _ => trivial)).append
    (r₃.mono fun _ _ => trivial)

/-- So the nine steps are a run of the registry, in which no step derives a `KU` or a `KD` fact
an earlier step concluded, no step coerces a pair, and no step concludes `KD` of a term without
a fresh name. -/
theorem threaded_criteria : (∃ s', GSteps registry network (traceOfD registry threaded) s') ∧
    MergedBy GFact.isKU (traceOfD registry threaded) ∧
    MergedBy GFact.isKD (traceOfD registry threaded) ∧
    pairingCriterion registry [registryPairingHead] (traceOfD registry threaded) ∧
    freshNamesCriterion (traceOfD registry threaded) := by
  obtain ⟨s', r, -⟩ := threaded_run
  have hlocal := Derivation.Run.stepLocal_builtin (heads := [registryPairingHead])
    (hm := registry_mergeFacts) (fresh := some registryFreshNames)
    (order := some registryDeconstructionFirst) (normal := none) r
  exact ⟨⟨s', r.steps⟩, r.mergedKU, r.mergedKD, hlocal.1, hlocal.2 rfl⟩

/-! ## An extraction to a term without a fresh name

MinimalPSK's criteria include the fresh-names criterion.  Under it the extraction of the tag
`'1'` of the first message is the construction of its `KU` from a public name, and the state it
ends in has `KU('1')`, not `KD('1')`: the output is not received. -/

private def tagPiece : Derivation.Piece S :=
  ((DerivationShape.extract [(12, 0), (10, 0)]).run registry D {} (.KD one)
    [.Out m1, .KU psk]).getD ([], {})

example : names tagPiece.1 = ["pub"] := by decide +kernel

theorem tag_built : ∃ s', GSteps registry ⟨{GFact.Out m1}, {GFact.KU psk}⟩
    (traceOfD registry tagPiece.1) s' ∧ GFact.KU one ∈ s'.persistent := by
  have h : (DerivationShape.extract [(12, 0), (10, 0)]).run registry D {} (.KD one)
      [.Out m1, .KU psk] = some (tagPiece.1, tagPiece.2) := some_getD (by decide +kernel) ([], {})
  obtain ⟨s', r, y, -⟩ := DerivationShape.run_sound structural _ rfl
    (s := ⟨{GFact.Out m1}, {GFact.KU psk}⟩) (ingredients := [GFact.Out m1, GFact.KU psk])
    (nothing_agrees _)
    ⟨.inl (Multiset.mem_singleton_self _), fun g hg => by
      rw [List.mem_singleton.mp hg]
      exact ⟨rfl, Finset.mem_singleton_self _⟩⟩
    (normalized _ (by decide +kernel)) (destructorFree_KD (by decide))
    (wellFormed_KD (by decide)) h
  have hfn : (D.freshNames && GTerm.freshFree one) = true := by decide +kernel
  rw [Derivation.Yields, ite_eq_left hfn] at y
  exact ⟨s', r.steps, y⟩

/-! ## Why the instance must be well-formed

`pair` has two arguments.  At `KU(pair(A))`, constructed from `KU(A)`, the construction is
`ku_pair` with its second parameter at the default value: the step concludes `KU(<A, ''>)`,
another fact.  The certificate is about well-formed instances. -/

example : ((DerivationShape.construct.steps registry D {} (.KU (.func .pair [A])) [.KU A]).map
    fun steps => (views registry steps).map (·.conclusions)) =
    some [[.KU (pairT A (.const ""))]] := by decide +kernel

/-! ## Axioms -/

/--
info: 'Tamalean.Core.DerivationShape.run_construct' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DerivationShape.run_construct

/--
info: 'Tamalean.Core.DerivationShape.run_lift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DerivationShape.run_lift

/--
info: 'Tamalean.Core.DerivationShape.run_extract' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DerivationShape.run_extract

/--
info: 'Tamalean.Core.DerivationShape.run_extractLift' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DerivationShape.run_extractLift

/--
info: 'Tamalean.Core.DerivationShape.run_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms DerivationShape.run_sound

/--
info: 'Tamalean.Core.FactSourceCase.derivationSound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FactSourceCase.derivationSound

/--
info: 'Tamalean.Core.RegistrySources.derivedDefaultSources_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms derivedDefaultSources_exact

/--
info: 'Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms derivedDefaultSourcesStructural_exact

/--
info: 'Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_recordsSteps' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms derivedDefaultSourcesStructural_recordsSteps

/--
info: 'Tamalean.Test.Sources.DerivationCertificates.payload_extracted' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms payload_extracted

/--
info: 'Tamalean.Test.Sources.DerivationCertificates.threaded_criteria' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threaded_criteria

/--
info: 'Tamalean.Core.KnowledgeInvariant.knowledge_induction_steps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KnowledgeInvariant.knowledge_induction_steps

/--
info: 'Tamalean.Core.KeyedOrigin.origin' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.origin

/--
info: 'Tamalean.Core.KeyedOrigin.source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.source

/--
info: 'Tamalean.Core.KeyedOrigin.sources_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.sources_sound

/--
info: 'Tamalean.Core.KeyedOrigin.sources_recordsSteps' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.sources_recordsSteps

/--
info: 'Tamalean.Core.KeyedOrigin.sources_keepsNoDestructor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.sources_keepsNoDestructor

/--
info: 'Tamalean.Core.KeyedOrigin.originKU_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.originKU_exact

/--
info: 'Tamalean.Core.KeyedOrigin.sources_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KeyedOrigin.sources_exact

end Tamalean.Test.Sources.DerivationCertificates
