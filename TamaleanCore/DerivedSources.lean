import TamaleanCore.Sources
import TamaleanCore.RawSources
import TamaleanCore.Constraint
import TamaleanCore.Origination
import TamaleanCore.Deduction

/-!
# Derived source refinement (the "prove once, instantiate per protocol" theorem)

For a **standard** registry (the default attacker rules plus protocol rules that do not
themselves conclude `KU`/`KD`) and a **compound** attacker fact `F = KU/KD (func …)`,
this **derives** the `RefinedSources` alternatives from the message-deduction structure —
`coerce`/`construct` for `KU`, `received`/`deconstruct` for `KD`.  The single generic
theorem `derivedAlternatives_sound` discharges `RefinedSources.sound` for *every* such
fact, so the structured (ciphertext-shaped) refinements a protocol would otherwise write
by hand are obtained for free.

## Why compound-only, and why a standard registry

* **Compound only.**  For `t = func f args`, the producers `pub` (needs a *constant*) and
  `genFresh` (needs a *fresh atom* `Fr t`) are structurally impossible, so `KU(func …)`
  can only arise by `coerce` or by `construct` (`kuApply`).  For an **atomic** `t` (a
  nonce), `pub`/`genFresh` are genuine and excluding them needs a context-dependent
  honest-freshness argument (`FreshUnique` + which honest rule consumes the `Fr`) that is
  inherently protocol-specific — so atomic facts return `none` and fall back to a
  user-written `SourceRefinement` (e.g. `honestFreshKU/KD`).  This is the composability
  middle-ground: built-in machinery for the structured facts, manual lemmas only for the
  atomic ones.

* **Standard registry.**  For an arbitrary registry a rogue protocol rule could itself
  conclude `KU(senc …)`, so the producer classification below would be false.
  `GRuleRegistry.Standard` pins the registry to `defaultAttackerRules ++ protocolRules`
  with the protocol rules concluding no attacker facts.

Not to be confused with Tamarin's **auto-sources** (automatic *sources-lemma generation*,
proved by induction to resolve partial deconstructions): that is deliberately out of scope.

STATUS: `KU` case proved; `KD` case (the `CyclicFactCover` growing-carrier collapse) is a
scoped `sorry`.
-/

namespace TamaleanCore.DerivedSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.RawSources

variable {Sig : GProtocolSignature}

/-! ## Standard registries -/

/-- A **standard** registry: the default attacker rules for some rewrite axioms, followed
by protocol rules that conclude no `KU`/`KD` fact directly.  This is what lets us classify
the producers of an attacker fact (any `KU`-producer is `coerce`/`pub`/`genFresh`/`kuApply`;
any `KD`-producer is `irecv`/`kdApply`). -/
def _root_.TamaleanCore.GRuleRegistry.Standard (registry : GRuleRegistry Sig) : Prop :=
  registry.freshPayloadCheck = true ∧
  ∃ (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)),
    registry.rules = defaultAttackerRules Sig axioms ++ ps ∧
    (∀ R ∈ ps, ∀ t : Sig.GTermPattern, GFactPattern.KU t ∉ R.rule.conclusions) ∧
    (∀ R ∈ ps, ∀ t : Sig.GTermPattern, GFactPattern.KD t ∉ R.rule.conclusions)

/-! ## Producer classification for a standard registry -/

/-- In a standard registry, any step concluding a `KU` fact fired one of the fixed
construction rules: `coerce`, `pub`, `genFresh`, or some `kuApply f`.  (Protocol rules
conclude no `KU`; the other attacker rules conclude `Fr`/`In`/`KD`/nothing.) -/
private theorem ku_producer_classification {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KU t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.coerce Sig ∨
    step.lawfulRule = AttackerRules.pub Sig ∨
    step.lawfulRule = AttackerRules.genFresh Sig ∨
    ∃ f, step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
  obtain ⟨_, axioms, ps, hrules, hnoKU, _⟩ := hstd
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KU p := by
    cases fp with
    | KU p => exact ⟨p, rfl⟩
    | In _ => simp [GFactPattern.eval] at hfpeval
    | Out _ => simp [GFactPattern.eval] at hfpeval
    | Fr _ => simp [GFactPattern.eval] at hfpeval
    | KD _ => simp [GFactPattern.eval] at hfpeval
    | ProtoFact _ _ => simp [GFactPattern.eval] at hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules] at hAtt
    rw [List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.irecv])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _hg⟩, _, hgeq⟩ := hKu
      exact Or.inr (Or.inr (Or.inr ⟨g, by rw [← hgeq]⟩))
    · rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, _, haxeq⟩ := hKd
      exact absurd (haxeq ▸ hfpmem)
        (by simp [AttackerRules.kdApply, AttackerRules.kdApplyRule])
  · exact absurd hfpmem (hnoKU _ hPs p)

/-- In a standard registry, any step concluding a `KD` fact fired `irecv` (network
receipt) or some `kdApply ρ` (deconstruction).  (Protocol rules conclude no `KD`; the
other attacker rules conclude `Fr`/`KU`/`In`/nothing.) -/
private theorem kd_producer_classification {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (hC : GFact.KD t ∈ step.conclusion) :
    step.lawfulRule = AttackerRules.irecv Sig ∨
    ∃ ρ, step.lawfulRule.rule = AttackerRules.kdApplyRule Sig ρ := by
  obtain ⟨_, axioms, ps, hrules, _, hnoKD⟩ := hstd
  obtain ⟨fp, hfpmem, hfpeval⟩ := GStep.mem_conclusion.mp hC
  obtain ⟨p, rfl⟩ : ∃ p, fp = GFactPattern.KD p := by
    cases fp with
    | KD p => exact ⟨p, rfl⟩
    | In _ => simp [GFactPattern.eval] at hfpeval
    | Out _ => simp [GFactPattern.eval] at hfpeval
    | Fr _ => simp [GFactPattern.eval] at hfpeval
    | KU _ => simp [GFactPattern.eval] at hfpeval
    | ProtoFact _ _ => simp [GFactPattern.eval] at hfpeval
  rw [hrules, List.mem_append] at hmem
  rcases hmem with hAtt | hPs
  · rw [defaultAttackerRules] at hAtt
    rw [List.mem_append, List.mem_append] at hAtt
    rcases hAtt with (hBase | hKu) | hKd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hBase
      rcases hBase with h | h | h | h | h | h | h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.fr])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.coerce])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.pub])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.genFresh])
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.isend])
      · exact Or.inl h
      · exact absurd (h ▸ hfpmem) (by simp [AttackerRules.iequality])
    · rw [AttackerRules.kuApplyRules, List.mem_map] at hKu
      obtain ⟨⟨g, _⟩, _, hgeq⟩ := hKu
      exact absurd (hgeq ▸ hfpmem) (by simp [AttackerRules.kuApplyRule])
    · rw [AttackerRules.kdApplyRules, List.mem_map] at hKd
      obtain ⟨ax, _, haxeq⟩ := hKd
      exact Or.inr ⟨ax.rule, by rw [← haxeq]; rfl⟩
  · exact absurd hfpmem (hnoKD _ hPs p)

/-! ## The derived alternatives (data) — compound facts only -/

/-- Does the attacker fact `F` ground (finite deconstruction), so the derived refinement
is meaningful?  Only then do we attach it (else `refined = none`, so the search's
`hasRefinement` gate declines to chase and reports `missingSource` rather than looping). -/
def factGrounds (registry : GRuleRegistry Sig) : GFactPattern Sig → Bool
  | .KU t => kuGrounds registry (kdKnowledge registry) defaultFuel t
  | .KD t => coerceable (kdKnowledge registry) t
  | _ => false

/-- The one-step message-deduction alternatives for a **compound** attacker fact.  Atomic
`KU`/`KD` (a bare metavariable or constant) returns `none` — pub/genFresh cannot be
generically excluded there, so those fall back to a user refinement. -/
def derivedAlternatives (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (ctx : Ctx Sig) : Option (List (FactSourceCase Sig)) :=
  match F with
  | .KU (.func f args) =>
      -- coerce from KD, or construct from the parts.  We always list `construct`; for a
      -- destructor-headed term it is a spurious branch that soundness never selects (the
      -- real producer is `coerce`), so completeness of the case list is unaffected.
      let t : Sig.GTermPattern := .func f args
      some [{ description := "coerce", ingredientFacts := [.KD t] },
            { description := "construct", ingredientFacts := args.map GFactPattern.KU }]
  | .KD (.func f args) =>
      -- received directly, or deconstructed via one deconstruction rule.  For soundness of
      -- the one-step obligation we must list *every* matching deconstruction (no pruning),
      -- and the parts of a rule's carrier/keys not pinned by matching `rhs` against `t`
      -- (e.g. the decryption key) become **fresh** metavariables — allocated by shifting
      -- the rule's metavariables above `ctxTermCeil ctx` — so the realize can extend the
      -- valuation to the producer's actual carrier without clashing with `ctx`.
      let t : Sig.GTermPattern := .func f args
      let ceil := ctxTermCeil ctx
      let receivedCase : FactSourceCase Sig := { description := "received", ingredientFacts := [.Out t] }
      let deconCases : List (FactSourceCase Sig) :=
        (deconstructionRules registry).filterMap fun r =>
          let shift : TermMetaId → Sig.GTermPattern := fun id => .metaVar ⟨id.val + ceil⟩
          match matchTermPat (r.rhs.subst shift) t [] with
          | some σ =>
              some { description := "deconstruct",
                     ingredientFacts :=
                       .KD ((r.carrier.subst shift).subst σ.toSubst) ::
                         r.keys.map (fun k => .KU ((k.subst shift).subst σ.toSubst)) }
          | none => none
      some (receivedCase :: deconCases)
  | _ => none   -- atomic / non-attacker facts: no refinement, fall back to rawSources

/-! ## The generic soundness theorem -/

/-- **The prove-once theorem.**  For a standard registry and a compound attacker fact `F`,
the derived alternatives satisfy the `RefinedSources.sound` obligation: whenever a realised
context holds `F` at `querySlot`, one derived source case's ingredient facts are all
reachable strictly before it, so materializing that case keeps the context realised. -/
theorem derivedAlternatives_sound (registry : GRuleRegistry Sig)
    (hstd : registry.Standard) (F : GFactPattern Sig) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      derivedAlternatives registry F ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  intro dt htr hfu ctx cases hcases querySlot hknowledge hreal
  have hfresh : registry.freshPayloadCheck = true := hstd.1
  obtain ⟨tv, iv, henv⟩ := hreal
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknowledge (by simp [Constraint.timeMetas])
  cases F with
  | KU tq =>
    cases tq with
    | func f args =>
      simp only [derivedAlternatives, Option.some.injEq] at hcases
      subst cases
      obtain ⟨state, hpre, hKU⟩ := henv _ hknowledge
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKU
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKU
      rcases ku_producer_classification hstd hrule hconcl with hco | hpub | hgf | ⟨g, hku⟩
      · -- coerce: KD(func …) reachable
        refine ⟨{ description := "coerce", ingredientFacts := [.KD (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : (dt[p]'hp).valuation ⟨0⟩ =
            GTerm.func f (args.map (fun a => a.eval tv)) := by
          rw [GStep.conclusion, hco] at hconcl
          have heq : GTerm.func f (args.map (fun a => a.eval tv)) =
              (dt[p]'hp).valuation ⟨0⟩ := by
            simpa [AttackerRules.coerce, AttackerRules.x, AttackerRules.x_id,
              GFactPattern.eval] using hconcl
          exact heq.symm
        have hKDPrem : GFact.KD (GTerm.func f (args.map (fun a => a.eval tv))) ∈
            (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.KD AttackerRules.x, ?_, ?_⟩
          · rw [hco]; simp [AttackerRules.coerce]
          · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
        simp only [GFactPattern.eval, GTermPattern.eval_func]
        exact ⟨p, hpi, state0, hpre0, htrans.premise_avail _ hKDPrem⟩
      · -- pub: a compound term is not a constant
        exact absurd (AttackerRules.pub_concludes_const hp hpub hconcl hside)
          (by simp [GTerm.IsConst])
      · -- genFresh: a compound term is not fresh
        exfalso
        have hFrPrem := AttackerRules.genFresh_consumes_fresh hp hgf hconcl
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hFrState : GFact.Fr (GTerm.func f (args.map (fun a => a.eval tv))) ∈ state0 :=
          htrans.premise_avail _ (Multiset.mem_filter.mp hFrPrem).1
        have hIsFresh := reachable_Fr_isFresh registry hfresh hpre0 hFrState
        simp [GTerm.IsFresh] at hIsFresh
      · -- kuApply: construct from the parts
        refine ⟨{ description := "construct", ingredientFacts := args.map GFactPattern.KU },
          by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        rw [List.mem_map] at hG
        obtain ⟨a, ha, rfl⟩ := hG
        simp only [GFactPattern.eval]
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        rw [GStep.conclusion, hku] at hconcl
        simp only [AttackerRules.kuApplyRule, List.map_cons, List.map_nil, Multiset.mem_coe,
          List.mem_singleton, GFactPattern.eval, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_map,
          Function.comp_def] at hconcl
        injection hconcl with hfunc
        injection hfunc with hfg hargsEq
        subst hfg
        have hmem_v : a.eval tv ∈ (List.range (Sig.funArity f)).map
            (fun i => (dt[p]'hp).valuation ⟨i⟩) := by
          rw [← hargsEq]; exact List.mem_map_of_mem ha
        rw [List.mem_map] at hmem_v
        obtain ⟨i, hi, hiEq⟩ := hmem_v
        refine ⟨p, hpi, state0, hpre0, htrans.premise_avail _ ?_⟩
        rw [GStep.mem_premise]
        refine ⟨.KU (.metaVar ⟨i⟩), ?_, ?_⟩
        · rw [hku]
          simp only [AttackerRules.kuApplyRule]
          exact List.mem_map_of_mem (List.mem_map_of_mem hi)
        · simp only [GFactPattern.eval, GTermPattern.eval_metaVar, hiEq]
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | KD tq =>
    cases tq with
    | func f args =>
      simp only [derivedAlternatives, Option.some.injEq] at hcases
      subst cases
      obtain ⟨state, hpre, hKD⟩ := henv _ hknowledge
      simp only [GFactPattern.eval, GTermPattern.eval_func] at hKD
      obtain ⟨p, hp, hpi, hconcl, hrule, hside⟩ := fact_origin hpre hKD
      rcases kd_producer_classification hstd hrule hconcl with hirecv | ⟨_ρ, _hkd⟩
      · -- irecv: received directly from the network
        refine ⟨{ description := "received", ingredientFacts := [.Out (.func f args)] }, by simp, ?_⟩
        apply FactSourceCase.realized_of_reachable_sameValuation _ tv iv henv hq
        intro G hG
        simp only [List.mem_singleton] at hG
        subst G
        obtain ⟨_final, hsteps⟩ := htr
        obtain ⟨state0, _state1, hpre0, htrans⟩ := hsteps.decompose hp
        have hvalEq : (dt[p]'hp).valuation ⟨0⟩ =
            GTerm.func f (args.map (fun a => a.eval tv)) := by
          rw [GStep.conclusion, hirecv] at hconcl
          have heq : GTerm.func f (args.map (fun a => a.eval tv)) =
              (dt[p]'hp).valuation ⟨0⟩ := by
            simpa [AttackerRules.irecv, AttackerRules.x, AttackerRules.x_id,
              GFactPattern.eval] using hconcl
          exact heq.symm
        have hOutPrem : GFact.Out (GTerm.func f (args.map (fun a => a.eval tv))) ∈
            (dt[p]'hp).premise := by
          rw [GStep.mem_premise]
          refine ⟨.Out AttackerRules.x, ?_, ?_⟩
          · rw [hirecv]; simp [AttackerRules.irecv]
          · simp [GFactPattern.eval, AttackerRules.x, AttackerRules.x_id, hvalEq]
        simp only [GFactPattern.eval, GTermPattern.eval_func]
        exact ⟨p, hpi, state0, hpre0, htrans.premise_avail _ hOutPrem⟩
      · -- kdApply: deconstruction from a larger carrier.  Sound coverage of this producer
        -- needs the deconstruct cases emitted with freshly-allocated carrier/key
        -- metavariables (à la `honestFreshKD`) plus the tv'-extension realize; that data
        -- redesign + collapse is the remaining piece.
        sorry
    | metaVar _ => simp [derivedAlternatives] at hcases
    | concrete _ => simp [derivedAlternatives] at hcases
  | In _ => simp [derivedAlternatives] at hcases
  | Out _ => simp [derivedAlternatives] at hcases
  | Fr _ => simp [derivedAlternatives] at hcases
  | ProtoFact _ _ => simp [derivedAlternatives] at hcases

/-! ## Packaging + per-fact composability -/

/-- The derived refinement for `F` under a standard registry. -/
def derivedRefinement (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (F : GFactPattern Sig) : RefinedSources registry F where
  alternatives := derivedAlternatives registry F
  sound := derivedAlternatives_sound registry hstd F

/-- Derived sources for `F`: the `rawSources` covering, refined **only when `F` grounds**
(otherwise `refined = none`, so `hasRefinement` stays false and the fact is flagged, not
chased into a loop). -/
def derivedSources (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (F : GFactPattern Sig) : Sources registry F :=
  if factGrounds registry F then
    { registry.rawSources F with refined := some (derivedRefinement registry hstd F) }
  else
    registry.rawSources F

/-- Source resolution with the derived refinement as a **middle fallback**: a matching
user refinement wins; else the derived one (where the fact grounds); else raw sources.
So manual `SourceRefinement`s are needed only for atomic / open-chain facts. -/
def resolveSourcesDerived (registry : GRuleRegistry Sig) (hstd : registry.Standard)
    (refs : List (SourceRefinement registry)) (F : GFactPattern Sig) : Sources registry F :=
  match (registry.resolveSources refs F).refined with
  | some _ => registry.resolveSources refs F   -- a user refinement matched
  | none => derivedSources registry hstd F      -- else use the derived refinement

end TamaleanCore.DerivedSources
