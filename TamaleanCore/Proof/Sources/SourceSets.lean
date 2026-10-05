import TamaleanCore.Proof.Matching.CertCheck
import TamaleanCore.Proof.Constraints.Constraint
import TamaleanCore.Proof.Matching.MatchSound

/-!
# Raw sources for the covering (message-deduction) direction

For reachability we ask *"is fact `F` producible?"* and exhibit **one** source
chain (`factSourcesIdx`, match-based).  For secrecy / message deduction we ask the
dual: *"`F` is producible **only** these ways"* — we must **cover every** producer
of `F` (each branch then leads to some action on the property side, or is
impossible).

A `Sources registry F` *is* that covering set: a list of rules.  Its certificate,
`Sources.Sound`, states that they are a **subset of the registry** and **complete** (every
producer of an `F`-match fired one of them).  `rawSources F` is the auto-computed
over-approximation — every rule whose conclusion does not `clash` `F` (the registry already
contains the materialised attacker deduction rules `kuApply`/`kdApply`/…, so this covers them);
`rawSources_sound` is its certificate.

A **source-refinement** layer (Tamarin's "sources lemmas") lets a user inject a
*smaller* `Sources` schema, with a certificate for every instantiation
(`SourceRefinement.Sound`).  It may also attach an AND-OR refinement (`RefinedSources`, with its
certificate `RefinedSources.Sound`).  The outer list is a disjunction of source cases; the facts
within one case are conjunctive ingredient facts.  The checker, rather than the refinement, turns
those facts into constraints.  Consequently a refinement can expose only source facts -- it
cannot inject an arbitrary property-specific consequence into a plan context.

**Data and certificates.**  The search and the checker read only the data: `Sources`,
`RefinedSources` and `SourceRefinement` are plain data, and every bundle that builds them is a
data definition.  What makes a list of refinements usable in a proof is a separate certificate,
`∀ r ∈ refs, r.Sound`, which the checker's soundness theorems take as a hypothesis (`hrefs`).
Each bundle's certificate is its `…_sound` theorem; the tactics find the certificate of the
refinements they use through the class `CertifiedSources`.

`resolveSources` matches schemas against the requested pattern and falls back to
`rawSources` when none applies; a refinement that declines a context with `none`
falls back to the selected immediate rules.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

open Refutation.Checker

/-- A ground fact is available in some reachable prefix of `dt`.

This is the semantic witness expected by one ingredient fact in a refined
source case; the checker chooses the fresh symbolic time slot used to name that
prefix. -/
def ReachableFact (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (fact : GFact Sig) : Prop :=
  ∃ i state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- A ground fact is available in a reachable prefix strictly below `bound`.

This is the ordering-aware refinement of `ReachableFact`: the ingredient facts
of a refined source case are all established before the step consuming the
refined query, so their fresh slots receive `ltIdx` edges below the query
slot. -/
def ReachableFactBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (bound : Nat) (fact : GFact Sig) : Prop :=
  ∃ i, i < bound ∧ ∃ state, GSteps registry initialState (dt.take i) state ∧
    registry.theory.normFact fact ∈ state

/-- A rule list `rules` **covers** the producers of a fact pattern `F`: in any
valid trace, a step concluding a fact matching `F` fired one of `rules`.  This is
the completeness contract a covering search relies on — and the soundness
obligation a refinement must discharge. -/
def GRuleRegistry.SourcesCovered (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (rules : List (GLawfulProtocolRule Sig)) : Prop :=
  ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
    ∀ {k : Nat} (hk : k < dt.length), ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[k]'hk).conclusion →
        (dt[k]'hk).lawfulRule ∈ rules

/-- One named conjunctive fact-source case.  A list of `FactSourceCase`s is
interpreted as an OR, while `ingredientFacts` is interpreted as an AND.  Facts
in the same case may share term metavariables (for example
`Out (senc ⟨1,s⟩ k)` and `KU k`).  `description` is diagnostic metadata and
does not affect materialization or soundness. -/
structure FactSourceCase (Sig : GProtocolSignature) where
  description : String
  ingredientFacts : List (GFactPattern Sig)
  deriving DecidableEq

namespace FactSourceCase

/-- Human-readable rendering used when inspecting computed source alternatives. -/
def toString (sourceCase : FactSourceCase Sig) : String :=
  let facts := String.intercalate " ∧ " (sourceCase.ingredientFacts.map (·.toString))
  if facts.isEmpty then sourceCase.description else s!"{sourceCase.description}: {facts}"

instance : ToString (FactSourceCase Sig) := ⟨toString⟩

/-- Turn conjunctive ingredient facts into checker constraints.  Each fact
gets its own fresh time slot because the facts need not coexist in one state,
plus an `ltIdx` edge placing it strictly before the consuming query slot.
The old context is retained unchanged, so shared term metavariables also remain
shared with the query and with other facts in the case. -/
def materializeFrom (querySlot : TimeMetaId) (nextSlot : Nat) :
    List (GFactPattern Sig) → Ctx Sig
  | [] => []
  | F :: rest =>
      Constraint.factInState F ⟨nextSlot⟩ :: Constraint.ltIdx ⟨nextSlot⟩ querySlot ::
        materializeFrom querySlot (nextSlot + 1) rest

def materialize (sourceCase : FactSourceCase Sig) (querySlot : TimeMetaId)
    (ctx : Ctx Sig) : Ctx Sig :=
  materializeFrom querySlot (ctxSlotCeil ctx) sourceCase.ingredientFacts ++ ctx

private theorem slot_of_mem_materializeFrom
    {querySlot : TimeMetaId} {nextSlot : Nat}
    {ingredientFacts : List (GFactPattern Sig)}
    {c : Constraint Sig}
    (hc : c ∈ materializeFrom querySlot nextSlot ingredientFacts)
    {slot : TimeMetaId} (hslot : slot ∈ c.timeMetas) :
    nextSlot ≤ slot.val ∨ slot = querySlot := by
  induction ingredientFacts generalizing nextSlot with
  | nil => simp [materializeFrom] at hc
  | cons F rest ih =>
      simp only [materializeFrom, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · simp [Constraint.timeMetas] at hslot
        subst slot
        exact Or.inl (Nat.le_refl _)
      · simp only [Constraint.ltIdx, Constraint.timeMetas, NNFFormula.timeMetas,
          NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false] at hslot
        rcases hslot with rfl | rfl
        · exact Or.inl (Nat.le_refl _)
        · exact Or.inr rfl
      · rcases ih (nextSlot := nextSlot + 1) hc with hge | hq
        · exact Or.inl (Nat.le_trans (Nat.le_succ nextSlot) hge)
        · exact Or.inr hq

private theorem materializeFrom_realized_of_reachable
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (tv : Sig.TermValuation) (iv : TimeValuation)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {querySlot : TimeMetaId} {nextSlot : Nat}
    (hnext : ctxSlotCeil ctx ≤ nextSlot) (hq : querySlot.val < nextSlot)
    (ingredientFacts : List (GFactPattern Sig))
    (hreachable : ∀ F ∈ ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv)) :
    ∃ iv', (∀ s : TimeMetaId, s.val < nextSlot → iv' s = iv s) ∧
      ∀ c ∈ materializeFrom querySlot nextSlot ingredientFacts ++ ctx,
        c.holds registry dt tv iv' := by
  induction ingredientFacts generalizing nextSlot with
  | nil =>
      refine ⟨iv, fun _ _ => rfl, ?_⟩
      simpa [materializeFrom] using hctx
  | cons F rest ih =>
      obtain ⟨atIdx, hatlt, state, hpre, hfact⟩ :=
        hreachable F (by simp)
      obtain ⟨ivTail, hagreeTail, htail⟩ := ih
        (Nat.le_trans hnext (Nat.le_succ nextSlot))
        (Nat.lt_trans hq (Nat.lt_succ_self nextSlot))
        (fun G hG => hreachable G (by simp [hG]))
      let slot : TimeMetaId := ⟨nextSlot⟩
      let iv' : TimeValuation := ivTail.set slot atIdx
      have hquntouched : iv' querySlot = iv querySlot := by
        have hne : querySlot ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail querySlot (Nat.lt_succ_of_lt hq)
      refine ⟨iv', ?_, ?_⟩
      · intro s hs
        have hne : s ≠ slot := by
          intro heq
          have := congrArg TimeMetaId.val heq
          simp only [slot] at this
          omega
        simp only [iv', TimeValuation.set]
        rw [ite_eq_right hne]
        exact hagreeTail s (Nat.lt_trans hs (Nat.lt_succ_self nextSlot))
      intro c hc
      simp only [materializeFrom, List.cons_append, List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · refine ⟨state, ?_, ?_⟩
        simpa [iv', slot, TimeValuation.set] using hpre
        simpa only [GFactPattern.evalT,
          registry.theory.normFact_idempotent] using hfact
      · -- the `ltIdx` edge: the ingredient's prefix ends before the query step
        simp only [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT,
          FormulaAtom.evalT]
        have hslotval : iv' slot = atIdx := by
          simp [iv', TimeValuation.set]
        rw [hslotval, hquntouched]
        exact hatlt
      · rw [Constraint.holds_congr_iv registry dt tv c
            (fun old hold => by
              simp only [iv', TimeValuation.set]
              rw [ite_eq_right]
              intro heq
              have holdNe : old.val ≠ nextSlot := by
                rcases List.mem_append.mp hc with hmaterialized | hctxMem
                · rcases slot_of_mem_materializeFrom hmaterialized hold with hge | rfl
                  · omega
                  · omega
                · have hlt := slot_lt_ctxSlotCeil hctxMem hold
                  omega
              exact holdNe (congrArg TimeMetaId.val heq))]
        exact htail c hc

/-- Realize an AND source case from one reachable-fact witness per ingredient.

`tv'` may assign case-local existential term metavariables.  `hagree` ensures
that this extension does not change the old context.  The theorem allocates and
assigns every fresh time slot introduced by `materialize`, so protocol source
proofs only have to provide the semantic reachable facts. -/
theorem realized_of_reachable (sourceCase : FactSourceCase Sig)
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (tv' : Sig.TermValuation)
    (hagree : ∀ c ∈ ctx, ∀ id ∈ c.termMetas, tv' id = tv id)
    (hreachable : ∀ F ∈ sourceCase.ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv')) :
    CtxRealized registry dt (sourceCase.materialize querySlot ctx) := by
  have hctx' : ∀ c ∈ ctx, c.holds registry dt tv' iv := by
    intro c hc
    rw [Constraint.holds_congr registry dt iv c (hagree c hc)]
    exact hctx c hc
  obtain ⟨iv', _, hreal⟩ := materializeFrom_realized_of_reachable
    tv' iv hctx' (Nat.le_refl _) hq sourceCase.ingredientFacts hreachable
  exact ⟨tv', iv', hreal⟩

/-- Specialization of `realized_of_reachable` when a source case introduces no
new term valuation. -/
theorem realized_of_reachable_sameValuation (sourceCase : FactSourceCase Sig)
    {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig} {ctx : Ctx Sig}
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hctx : ∀ c ∈ ctx, c.holds registry dt tv iv)
    {querySlot : TimeMetaId} (hq : querySlot.val < ctxSlotCeil ctx)
    (hreachable : ∀ F ∈ sourceCase.ingredientFacts,
      ReachableFactBefore registry dt (iv querySlot) (F.evalT registry.theory tv)) :
    CtxRealized registry dt (sourceCase.materialize querySlot ctx) :=
  sourceCase.realized_of_reachable tv iv hctx hq tv
    (by simp) hreachable

end FactSourceCase

/-- An AND-OR refinement of one source query.

`alternatives` is allowed to inspect the current context, so a protocol lemma
may apply only when its provenance hypotheses are present.  Its output is
nevertheless restricted to `FactSourceCase`: the checker itself materializes only
reachable ingredient facts at independent fresh slots.  Case-local existential
term metavariables are conventionally allocated from `ctxTermCeil ctx` onward.

This is the data the checker reads; its certificate is `RefinedSources.Sound`. -/
structure RefinedSources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) where
  alternatives : Ctx Sig → Option (List (FactSourceCase Sig))

/-- **The certificate of a refined source query**: on a valid trace, a realized context that
places `F` in a state, and for which `alternatives` returns `cases`, is realized by one of the
cases' materializations.

It is stated by matching on the refinement, so that the certificate of a definition that builds
one unfolds to a statement about that definition's own `alternatives`.  The certificate is also
the integration point for cyclic source reasoning: one normally proves it with
`CyclicFactCover.sound`, whose strong induction collapses recursive KD producer edges to the
finite alternatives returned here. -/
def RefinedSources.Sound {registry : GRuleRegistry Sig} {F : GFactPattern Sig} :
    RefinedSources registry F → Prop
  | ⟨alternatives⟩ =>
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      alternatives ctx = some cases →
      ∀ {querySlot : TimeMetaId}, Constraint.factInState F querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx)

/-- A **covering set of sources** for a fact pattern `F`: a list of rules.  A user
refinement may additionally attach a transitive AND-OR refinement; raw sources leave that
field empty and retain the immediate producer behaviour.  This is the data the checker reads;
its certificate is `Sources.Sound`. -/
structure Sources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) where
  /-- The covering rules. -/
  rules : List (GLawfulProtocolRule Sig)
  /-- Optional transitive/cyclic AND-OR source refinement. -/
  refined : Option (RefinedSources registry F) := none

/-- **The certificate of a source set**: its rules are registry rules that cover every producer
of an `F`-match (`SourcesCovered`), and its refinement, if any, is sound. -/
structure Sources.Sound {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) : Prop where
  /-- The rules are genuine registry rules. -/
  subset : S.rules ⊆ registry.rules
  /-- They cover every producer of an `F`-match in a valid trace. -/
  complete : registry.SourcesCovered F S.rules
  /-- The refinement is sound. -/
  refined : ∀ R ∈ S.refined, R.Sound

/-- A sound source set with a sound refinement attached is sound. -/
theorem Sources.Sound.withRefined {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    {S : Sources registry F} (hS : S.Sound) {R : RefinedSources registry F} (hR : R.Sound) :
    ({ S with refined := some R } : Sources registry F).Sound :=
  ⟨hS.subset, hS.complete, fun _ h => Option.some.inj h ▸ hR⟩

/-- **Auto-computed raw sources** (over-approximation): every registry rule with a
conclusion that does not `clash` `F` (sound by `rawSources_sound`). -/
def GRuleRegistry.rawSources (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    Sources registry F where
  rules := registry.rules.filter fun lr =>
    lr.rule.conclusions.any fun fp => !registry.theory.clashFact fp F

/-- **The raw sources are sound.**  A step concluding an `F`-match has a non-`clash`ing
conclusion (`clash_sound`) and fires a registered rule (`rule_mem_of_mem`), so it lands in the
filter — hence `complete`. -/
theorem GRuleRegistry.rawSources_sound (registry : GRuleRegistry Sig) (F : GFactPattern Sig) :
    (registry.rawSources F).Sound where
  subset := fun _ ha => (List.mem_filter.mp ha).1
  refined := fun _ h => nomatch h
  complete := by
    intro dt htr k hk qv hg
    obtain ⟨fp, hfpmem, hfpev⟩ := GStep.mem_conclusion.mp hg
    have htheory := registry.step_theory htr hk
    have hfpev' : fp.evalT registry.theory (dt[k]'hk).valuation =
        F.evalT registry.theory qv := by
      simpa [htheory] using hfpev
    have hncl : (!registry.theory.clashFact fp F) = true := by
      cases hc : registry.theory.clashFact fp F with
      | false => rfl
      | true => exact ((registry.theory.clashFact_sound hc
          (dt[k]'hk).valuation qv) hfpev').elim
    exact List.mem_filter.mpr ⟨registry.rule_mem_of_mem htr (List.getElem_mem hk),
      List.any_eq_true.mpr ⟨fp, hfpmem, hncl⟩⟩

/-- **The raw sources, refined under a condition, are sound** when the refinement is. -/
theorem GRuleRegistry.rawSources_dite_sound (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    {c : Prop} [Decidable c] {R : c → RefinedSources registry F} (hR : ∀ h, (R h).Sound) :
    (if h : c then ({ registry.rawSources F with refined := some (R h) } : Sources registry F)
      else registry.rawSources F).Sound := by
  by_cases h : c
  · rw [dite_eq_left h]
    exact (registry.rawSources_sound F).withRefined (hR h)
  · rw [dite_eq_right h]
    exact registry.rawSources_sound F

/-! ## Conditional producer equations

Directional projection matching cannot instantiate an open query such as
`Out ?m` from a structured producer conclusion such as `Out (senc psk body)`.
The source is still possible.  In that case the checker freshens the producer
parameters and retains the equality between the source and query arguments.
-/

/-- The argument equalities imposed when two fact patterns denote the same
ground fact.  Callers keep source and query metavariables in disjoint namespaces
before invoking this function. -/
def sourceFactEquations : GFactPattern Sig → GFactPattern Sig →
    Option (List (Sig.GTermPattern × Sig.GTermPattern))
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => some [(a, b)]
  | .ProtoFact s as, .ProtoFact t bs =>
      if s = t && as.length = bs.length then some (as.zip bs) else none
  | _, _ => none

theorem zip_eval_eq_of_map_eval_eq
    {as bs : List Sig.GTermPattern} {sourceVal queryVal : Sig.TermValuation}
    (heq : as.map (GTermPattern.eval · sourceVal) =
      bs.map (GTermPattern.eval · queryVal)) :
    ∀ {a b}, (a, b) ∈ as.zip bs → a.eval sourceVal = b.eval queryVal := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
      cases bs with
      | nil => simp at heq
      | cons b bs =>
          simp only [List.map_cons] at heq
          injection heq with hab htail
          intro x y hmem
          simp only [List.zip_cons_cons, List.mem_cons] at hmem
          rcases hmem with hhead | htailMem
          · injection hhead with hxa hyb
            subst x; subst y
            exact hab
          · exact ih htail htailMem

/-- Argument equations are a sound decomposition of equality between two
ground fact instances. -/
theorem sourceFactEquations_sound
    {source query : GFactPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {sourceVal queryVal : Sig.TermValuation}
    (hequations : sourceFactEquations source query = some equations)
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∀ equation ∈ equations,
      equation.1.eval sourceVal = equation.2.eval queryVal := by
  cases source <;> cases query <;>
    simp only [sourceFactEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GFactPattern.eval] at heval
    injection heval
  }
  case ProtoFact.ProtoFact s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GFactPattern.eval] at heval
        injection heval with _ hargs
        intro equation hmem
        exact zip_eval_eq_of_map_eval_eq hargs hmem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Theory-aware argument decomposition.  Fact normalization preserves the
outer fact constructor and applies `normTerm` pointwise, so equality of
normalized facts yields equality modulo the theory for every emitted equation. -/
theorem sourceFactEquations_soundT (T : GTheory Sig)
    {source query : GFactPattern Sig}
    {equations : List (Sig.GTermPattern × Sig.GTermPattern)}
    {sourceVal queryVal : Sig.TermValuation}
    (hequations : sourceFactEquations source query = some equations)
    (heval : source.evalT T sourceVal = query.evalT T queryVal) :
    ∀ equation ∈ equations,
      T.TermEq (equation.1.eval sourceVal) (equation.2.eval queryVal) := by
  unfold GFactPattern.evalT at heval
  rw [T.normFact_eq, T.normFact_eq] at heval
  cases source <;> cases query <;>
    simp only [sourceFactEquations] at hequations
  all_goals try { contradiction }
  all_goals try {
    simp only [Option.some.injEq] at hequations
    subst equations
    intro equation hmem
    simp only [List.mem_singleton] at hmem
    subst equation
    simp only [GFactPattern.eval, GFact.mapTerms] at heval
    injection heval
  }
  case ProtoFact.ProtoFact s as t bs =>
    by_cases hst : s = t
    · subst t
      by_cases hlen : as.length = bs.length
      · simp [hlen] at hequations
        cases hequations
        simp only [GFactPattern.eval, GFact.mapTerms, List.map_map,
          Function.comp_def] at heval
        injection heval with _ hargs
        intro equation hmem
        induction as generalizing bs with
        | nil => simp at hmem
        | cons a as ih =>
          cases bs with
          | nil => simp at hargs
          | cons b bs =>
            simp only [List.map_cons] at hargs
            injection hargs with hab htail
            simp only [List.zip_cons_cons, List.mem_cons] at hmem
            rcases hmem with hhead | htailMem
            · subst equation
              exact hab
            · exact ih bs (Nat.succ.inj hlen) htail htailMem
      · simp [hlen] at hequations
    · simp [hst] at hequations

/-- Equal ground fact instances always admit an argument-equation decomposition.
This is the completeness fact used by conditional producer branches. -/
theorem sourceFactEquations_complete_of_eval_eq
    {source query : GFactPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.eval sourceVal = query.eval queryVal) :
    ∃ equations, sourceFactEquations source query = some equations := by
  cases source <;> cases query <;>
    simp only [GFactPattern.eval] at heval
  all_goals try { exact False.elim (GFact.noConfusion rfl (heq_of_eq heval)) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoFact.ProtoFact s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [sourceFactEquations, hlen]⟩

/-- Normalized fact equality always admits the same structural list of
argument equations.  The equations themselves are interpreted via
`sourceFactEquations_soundT`, i.e. modulo the selected theory. -/
theorem sourceFactEquations_complete_of_evalT_eq (T : GTheory Sig)
    {source query : GFactPattern Sig}
    {sourceVal queryVal : Sig.TermValuation}
    (heval : source.evalT T sourceVal = query.evalT T queryVal) :
    ∃ equations, sourceFactEquations source query = some equations := by
  unfold GFactPattern.evalT at heval
  rw [T.normFact_eq, T.normFact_eq] at heval
  cases source <;> cases query <;>
    simp only [GFactPattern.eval, GFact.mapTerms] at heval
  all_goals try { exact False.elim (GFact.noConfusion rfl (heq_of_eq heval)) }
  all_goals try { exact ⟨_, rfl⟩ }
  case ProtoFact.ProtoFact s as t bs =>
    injection heval with hst hargs
    subst t
    have hlen : as.length = bs.length := by
      simpa [List.map_map] using congrArg List.length hargs
    exact ⟨as.zip bs, by simp [sourceFactEquations, hlen]⟩

/-- **One covering step** (the atom of the covering induction).  A fact `F` present
in a reachable state was produced by an *earlier* step `p` that fired one of the
covering `rules`, `p`'s side conditions held, and `p`'s own premises were
available before it — the recursion target for the next covering step.  Combines
`fact_origin`, `Sources.Sound.complete`, and `GTransition.premise_avail`.  The side
conditions are what let an *impossible* source be ruled out (e.g. `pub`'s
`isConst` cannot hold for a fresh secret). -/
theorem Sources.producer {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    {i : Nat} {s₁ : GState Sig} (hpre : GSteps registry initialState (dt.take i) s₁)
    {qv : Sig.TermValuation} (hmem : F.evalT registry.theory qv ∈ s₁) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule ∈ S.rules ∧
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion ∧
      (dt[p]'hp).sideConditionsHold ∧
      ∃ s₀, GSteps registry initialState (dt.take p) s₀ ∧ ∀ f ∈ (dt[p]'hp).premise, f ∈ s₀ := by
  obtain ⟨p, hp, hpi, hconcl, _, hside⟩ := fact_origin hpre hmem
  obtain ⟨sf, hsteps⟩ := htr
  obtain ⟨s₀, _, hpre₀, htrans⟩ := hsteps.decompose hp
  exact ⟨p, hp, hpi, hS.complete ⟨sf, hsteps⟩ hp hconcl, hconcl, hside, s₀, hpre₀,
    htrans.premise_avail⟩

/-- A fact whose covering sources are **empty** is never produced — hence never in
any reachable state.  (The base/impossible leaf of a covering search; e.g. a `KU`
goal all of whose sources `clash`.) -/
theorem Sources.unreachable_of_empty {registry : GRuleRegistry Sig} {F : GFactPattern Sig}
    (S : Sources registry F) (hS : S.Sound) (hempty : S.rules = []) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {i : Nat} {s₁ : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) s₁) {qv : Sig.TermValuation}
    (hmem : F.evalT registry.theory qv ∈ s₁) : False := by
  obtain ⟨_, _, _, hrule, _⟩ := S.producer hS htr hpre hmem
  simp [hempty] at hrule

/-- A user-provable **source-refinement schema** (Tamarin's "sources lemma").
`pattern` is matched against a producer query. For every matcher substitution,
the user supplies a possibly sharper source set for the instantiated pattern, and proves it
complete in the certificate `SourceRefinement.Sound`. Thus one refinement applies uniformly to
queries that differ in metavariable names or instantiate a schema variable with a structured
term. -/
structure SourceRefinement (registry : GRuleRegistry Sig) where
  pattern : GFactPattern Sig
  sourcesFor : (σ : Bindings Sig) → Sources registry (pattern.subst σ.toSubst)
  /-- A hint for the plan search, which no checker reads: chase the facts this schema resolves
  only where no other move applies, a bounded number of times on a path
  (`Search.lastResortMoves`).  For schemas whose cases a search rarely needs, such as the
  extracted cases of `KU` of a constructor application (`ConstructorSources`). -/
  lastResort : Bool := false

/-- **The certificate of a source-refinement schema**: the source set it gives for every
matcher substitution is sound. -/
def SourceRefinement.Sound {registry : GRuleRegistry Sig} (r : SourceRefinement registry) :
    Prop :=
  ∀ σ, (r.sourcesFor σ).Sound

/-- Try one source-refinement schema against `F`. Matcher soundness transports
the schema's instantiated source set to the exact dependent type
`Sources registry F`. -/
def SourceRefinement.resolve? {registry : GRuleRegistry Sig}
    (r : SourceRefinement registry) (F : GFactPattern Sig) : Option (Sources registry F) :=
  match h : matchFactPat r.pattern F [] with
  | none => none
  | some σ =>
      have heq : r.pattern.subst σ.toSubst = F := GFactPattern.matchFactPat_sound h
      some (heq ▸ r.sourcesFor σ)

/-- The source set a sound schema resolves to is sound. -/
theorem SourceRefinement.resolve?_sound {registry : GRuleRegistry Sig}
    {r : SourceRefinement registry} (hr : r.Sound) {F : GFactPattern Sig}
    {S : Sources registry F} (h : r.resolve? F = some S) : S.Sound := by
  have cast : ∀ {G : GFactPattern Sig} (heq : G = F) (S' : Sources registry G), S'.Sound →
      (heq ▸ S' : Sources registry F).Sound := by
    intro G heq S' hS'
    subst heq
    exact hS'
  unfold resolve? at h
  split at h
  · exact nomatch h
  · exact Option.some.inj h ▸ cast _ _ (hr _)

/-- The covering sources for `F`: the first schema that matches `F`, otherwise the
auto-computed raw sources. The returned sources always concern the
exact query `F`; with no refinements this reduces to `rawSources`. -/
def GRuleRegistry.resolveSources (registry : GRuleRegistry Sig) :
    List (SourceRefinement registry) → (F : GFactPattern Sig) → Sources registry F
  | [], F => registry.rawSources F
  | r :: rest, F =>
      match r.resolve? F with
      | some sources => sources
      | none => registry.resolveSources rest F

/-- **The resolved sources of sound refinements are sound.** -/
theorem GRuleRegistry.resolveSources_sound (registry : GRuleRegistry Sig) :
    ∀ {refs : List (SourceRefinement registry)}, (∀ r ∈ refs, r.Sound) →
      ∀ F, (registry.resolveSources refs F).Sound
  | [], _, F => registry.rawSources_sound F
  | r :: rest, hrefs, F => by
      simp only [GRuleRegistry.resolveSources]
      split
      · rename_i sources h
        exact SourceRefinement.resolve?_sound (hrefs r (List.mem_cons_self ..)) h
      · exact registry.resolveSources_sound
          (fun r' hr' => hrefs r' (List.mem_cons_of_mem _ hr')) F

/-- **A certificate for a list of refinements**, found by instance search: every refinement of
`refs` is sound.  The tactics close a goal with a plan only when they find one for the
refinements the plan was checked against: for those of a `using` clause, or for the
registry's `DefaultSources`.  A model registers one for each list it names
(`instance : CertifiedSources mySources := ⟨mySources_sound⟩`); the instances below cover the
empty list and appends, and the frontend registers one for the sources it derives. -/
class CertifiedSources {registry : GRuleRegistry Sig} (refs : List (SourceRefinement registry)) :
    Prop where
  sound : ∀ r ∈ refs, r.Sound

instance CertifiedSources.nil {registry : GRuleRegistry Sig} :
    CertifiedSources ([] : List (SourceRefinement registry)) :=
  ⟨fun _ h => nomatch h⟩

instance CertifiedSources.append {registry : GRuleRegistry Sig}
    {refs refs' : List (SourceRefinement registry)} [h : CertifiedSources refs]
    [h' : CertifiedSources refs'] : CertifiedSources (refs ++ refs') :=
  ⟨fun r hr => (List.mem_append.mp hr).elim (h.sound r) (h'.sound r)⟩

/-- The **default source refinements** of a registry.  A protocol development
registers its (typically fully derived) refinement list once:

```
instance : DefaultSources registry := ⟨mySources⟩
instance : CertifiedSources mySources := ⟨mySources_sound⟩
```

and every tactic front-end (`certify`, `refute_enter`, `chase`, `origin`, `certify_leaf`,
…) then resolves sources without a `using` clause.  The class holds the data the search and the
checker read; the certificate is the list's `CertifiedSources` instance, which a tactic needs
when it closes a goal.  The `tamarin_theory` frontend registers
the sources it derives from the registry (`RegistrySources.derivedDefaultSources`) for every
model without an equational builtin whose registry checks pass, at priority `mid`, so an
instance a model declares at the default priority overrides them.  An explicit
`using refs` *replaces* the default (the user's refinements take priority; to
*extend* the default instead, write `using myRefs ++ DefaultSources.sources`).
The low-priority blanket instance below keeps the default at `[]` — the raw
auto-computed sources — until a protocol registers one.

Two consequences to keep in mind:

* Resolution happens **per tactic invocation**, not per proof: a `using` clause
  on `refute_enter` is *not* remembered by subsequent bare `chase`/`rstep`/…
  steps — they resolve the instance again.  A proof that deviates from the
  registered default must say `using` on every step (soundness is never at
  stake — each step is checked against the refs it actually used — but branch
  shapes follow the refs).
* Registering an instance changes the meaning of every **downstream** bare
  `check`/`check_open`/step tactic for that registry.  Files whose stored plans
  were synthesized against `[]` restore it with a `local instance` of higher priority
  (see the tripwire `example`s in `TamaleanMinimalExample/RefutationPlans.lean`). -/
class DefaultSources (registry : GRuleRegistry Sig) where
  sources : List (SourceRefinement registry)

instance (priority := low) (registry : GRuleRegistry Sig) : DefaultSources registry :=
  ⟨[]⟩

/-- **Why a model has no derived sources**: the `tamarin_theory` frontend registers this for
every registry it derives no `DefaultSources` for, with the reason (an equational builtin, or
the registry checks that fail).  `certify` adds it to a report that stops for want of a source
when it ran on the raw sources alone.  It is diagnostic text: nothing reads it for a proof. -/
class SourcesDiagnostic (registry : GRuleRegistry Sig) where
  why : String

-- ============================================================================
-- Recursive covering (the message-deduction backward analysis)
-- ============================================================================

/-- **Covering** a fact pattern `F` to a terminal predicate `P` on rules, within
`fuel` recursion depth.  Every covering source of `F` is either a **terminal** rule
(`P R`), **impossible** (`Imp F R` — it cannot actually produce `F` in this trace,
e.g. `pub`/`gen_fresh`/`kuApply` for a fresh secret), or **recurses** onto one of
that rule's premises.  `P` and `Imp` are left to the property side, so the engine
stays protocol-agnostic. -/
def GRuleRegistry.Covered (registry : GRuleRegistry Sig) (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry)) : Nat → GFactPattern Sig → Prop
  | 0, F => ∀ R ∈ (registry.resolveSources refs F).rules, P R ∨ Imp F R
  | n + 1, F => ∀ R ∈ (registry.resolveSources refs F).rules,
      P R ∨ Imp F R ∨ ∃ G ∈ R.rule.premises, registry.Covered P Imp refs n G

/-- **Covering soundness.**  If `F` is covered to terminal `P` / impossible `Imp`,
then in any valid trace where `F`'s instance is reachable, some step fired a
`P`-rule.  `hImp` discharges the impossible leaves using the producer's conclusion
and side conditions (where `pub_not_producer` etc. + `IsFresh` plug in).  By
induction on fuel: `Sources.producer` gives the (earlier) producer; a terminal rule
witnesses `P`, an impossible one is refuted by `hImp`, a recursing one had its
premise available so the IH applies one step down. -/
theorem GRuleRegistry.Covered_sound (registry : GRuleRegistry Sig)
    (P : GLawfulProtocolRule Sig → Prop)
    (Imp : GFactPattern Sig → GLawfulProtocolRule Sig → Prop)
    (refs : List (SourceRefinement registry)) (hrefs : ∀ r ∈ refs, r.Sound)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    (hImp : ∀ {F : GFactPattern Sig} {p : Nat} (hp : p < dt.length),
      Imp F (dt[p]'hp).lawfulRule → ∀ {qv : Sig.TermValuation},
      F.evalT registry.theory qv ∈ (dt[p]'hp).conclusion →
      (dt[p]'hp).sideConditionsHold → False) :
    ∀ (n : Nat) (F : GFactPattern Sig), registry.Covered P Imp refs n F →
    ∀ {i : Nat} {s₁ : GState Sig}, GSteps registry initialState (dt.take i) s₁ →
    ∀ {qv : Sig.TermValuation}, F.evalT registry.theory qv ∈ s₁ →
    ∃ p, ∃ hp : p < dt.length, p < i ∧ P (dt[p]'hp).lawfulRule := by
  intro n
  induction n with
  | zero =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, _⟩ :=
      (registry.resolveSources refs F).producer (registry.resolveSources_sound hrefs F) htr hpre
        hmem
    rcases hcov _ hrule with hP | himp
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
  | succ n ih =>
    intro F hcov i s₁ hpre qv hmem
    simp only [GRuleRegistry.Covered] at hcov
    obtain ⟨p, hp, hpi, hrule, hconcl, hside, s₀, hpre₀, hprem⟩ :=
      (registry.resolveSources refs F).producer (registry.resolveSources_sound hrefs F) htr hpre
        hmem
    rcases hcov _ hrule with hP | himp | ⟨G, hGmem, hGcov⟩
    · exact ⟨p, hp, hpi, hP⟩
    · exact (hImp hp himp hconcl hside).elim
    · have hGs₀ : G.evalT registry.theory (dt[p]'hp).valuation ∈ s₀ := by
        have htheory := registry.step_theory htr hp
        rw [← htheory]
        exact hprem _ (GStep.mem_premise.mpr ⟨G, hGmem, rfl⟩)
      obtain ⟨p', hp', hp'i, hP'⟩ := ih G hGcov hpre₀ hGs₀
      exact ⟨p', hp', Nat.lt_trans hp'i hpi, hP'⟩

-- ============================================================================
-- Thin term-facing layer (message deduction, à la Tamarin)
-- ============================================================================

/-!
Refinements are most natural to *state* over **terms** — "the intruder can
construct an instance of `t` only via these ingredients" — even though the engine
reasons over facts. A user provides a `TermSourceRefinement` instance whose proof
is uniform over matcher substitutions; it expands to a fact-level schema for
`KU t`.
-/

/-- A term-facing source-refinement schema. `ingredients σ` may specialize the
covering rule set to an instantiation; the certificate `TermSourceRefinementSound` proves that
it still covers every producer of that instantiated `KU` fact. -/
class TermSourceRefinement (registry : GRuleRegistry Sig) (t : Sig.GTermPattern) where
  ingredients : Bindings Sig → List (GLawfulProtocolRule Sig)
  /-- Optional transitive AND-OR refinement for each matcher instance. -/
  refined : ∀ (σ : Bindings Sig), Option
    (RefinedSources registry (.KU (t.subst σ.toSubst))) := fun _ => none

/-- The certificate of a term-facing schema. -/
class TermSourceRefinementSound (registry : GRuleRegistry Sig) (t : Sig.GTermPattern)
    [inst : TermSourceRefinement registry t] : Prop where
  /-- The ingredients are genuine registry rules. -/
  subset : ∀ σ, inst.ingredients σ ⊆ registry.rules
  /-- They cover every producer of every matcher-instantiated `KU t`. -/
  sound : ∀ σ, registry.SourcesCovered (.KU (t.subst σ.toSubst)) (inst.ingredients σ)
  /-- Each refinement is sound. -/
  refined : ∀ σ, ∀ R ∈ inst.refined σ, R.Sound

/-- Expand a term refinement into the fact-level `SourceRefinement` for `KU t`. -/
def TermSourceRefinement.toRefinement {registry : GRuleRegistry Sig} (t : Sig.GTermPattern)
    [inst : TermSourceRefinement registry t] : SourceRefinement registry :=
  { pattern := .KU t
    sourcesFor := fun σ =>
      { rules := inst.ingredients σ
        refined := inst.refined σ } }

/-- The expansion of a certified term refinement is sound. -/
theorem TermSourceRefinement.toRefinement_sound {registry : GRuleRegistry Sig}
    (t : Sig.GTermPattern) [inst : TermSourceRefinement registry t]
    [h : TermSourceRefinementSound registry t] : (toRefinement (registry := registry) t).Sound :=
  fun σ => ⟨h.subset σ, h.sound σ, h.refined σ⟩

end TamaleanCore
