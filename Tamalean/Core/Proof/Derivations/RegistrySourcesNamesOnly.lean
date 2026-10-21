import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Core.Proof.Sources.NamesOnlySources

/-!
# The derived default sources keep a context writing names only

Every case of the sources the frontend derives from a registry (`derivedDefaultSources`) is
built from the query, the outputs of the registry's rules, the keys the destructor equations read
off them, a premise the context records, and new metavariables: on a registry whose rules write
names only as concrete terms, for a query and a context that write names only, every case writes
names only (`derivedDefaultSourcesStructural_namesOnly`).  That is what the invariant that every
context the checker reaches writes names only takes of a model's sources (`NamesOnlySources`,
`Search.Reached.namesOnly`); the frontend registers it next to `PrimeFreeSources`.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The terms an extraction path passes through a pattern that writes names only write names
only**: each is an argument of the one before. -/
theorem pathTerms_namesOnly :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.namesOnly = true →
      ∀ x ∈ pathTerms p path, x.namesOnly = true
  | p, [], hp, x, hx => by
      simp only [pathTerms, List.mem_singleton] at hx; subst hx; exact hp
  | p, (_, i) :: rest, hp, x, hx => by
      simp only [pathTerms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · split at hx
        · rename_i f args
          split at hx
          · rename_i a ha
            exact pathTerms_namesOnly a rest
              (GTermPattern.args_namesOnly hp a (List.mem_of_getElem? ha)) x hx
          · cases hx
        · cases hx

theorem pathSteps_namesOnly {p : Sig.GTermPattern} (hp : p.namesOnly = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.namesOnly = true := by
  intro F hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  exact pathTerms_namesOnly p path hp x hx

namespace DerivedSources.Keyed

mutual

/-- `alignBind` binds the parts of a query that writes names only. -/
theorem alignBind_namesOnly :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.namesOnly = true → σ.NamesOnly →
      (alignBind p t σ).NamesOnly
  | .metaVar x, t, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact hσ
      · exact List.forall_mem_cons.mpr ⟨ht, hσ⟩
  | .concrete _, _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func f ps, .func g ts, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact alignBindList_namesOnly ps ts σ (GTermPattern.args_namesOnly ht) hσ
      · exact hσ
  | .func _ _, .metaVar _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func _ _, .concrete _, σ, _, hσ => by simp only [alignBind]; exact hσ

/-- `alignBind_namesOnly`, argument by argument. -/
theorem alignBindList_namesOnly :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.namesOnly = true) → σ.NamesOnly →
      (alignBindList ps ts σ).NamesOnly
  | p :: ps, t :: ts, σ, ht, hσ => by
      simp only [alignBindList]
      exact alignBindList_namesOnly ps ts _ (fun t' h' => ht t' (List.mem_cons_of_mem _ h'))
        (alignBind_namesOnly p t σ (ht t (List.mem_cons_self ..)) hσ)
  | [], _, σ, _, hσ => by simp only [alignBindList]; exact hσ
  | _ :: _, [], σ, _, hσ => by simp only [alignBindList]; exact hσ

end

theorem linkSubst_namesOnly {p t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (ceil : Nat) : SubstNamesOnly (linkSubst (positionBind p t) ceil) := by
  have hσ : (positionBind p t).NamesOnly := fun b hb =>
    alignBind_namesOnly p t [] ht nofun b (List.mem_of_mem_filter hb)
  intro m
  unfold linkSubst
  split
  · exact hσ.toSubst m
  · rfl

mutual

/-- **The positions and the keys a walk reaches in a pattern that writes names only write names
only**: each is a part of the pattern. -/
theorem collectSub_namesOnly (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.namesOnly = true →
      ∀ q ∈ collectSub moves op, q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true
  | .metaVar _, _, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨rfl, nofun⟩
  | .concrete _, hop, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨hop, nofun⟩
  | .func g args, hop, q, hq => by
      simp only [collectSub, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hop, nofun⟩
      · exact collectSubArgs_namesOnly moves g args.length args (GTermPattern.args_namesOnly hop)
          0 args (GTermPattern.args_namesOnly hop) q hq

/-- `collectSub_namesOnly`, along the arguments. -/
theorem collectSubArgs_namesOnly (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.namesOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true
  | _, [], _, q, hq => by simp [collectSubArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectSubArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · obtain ⟨h1, h2⟩ := collectSub_namesOnly moves a (has a (List.mem_cons_self ..)) q' hq'
        refine ⟨h1, fun k hk => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact h2 k hk
      · exact collectSubArgs_namesOnly moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

mutual

/-- **The keys a walk to a metavariable crosses in a pattern that writes names only write names
only.** -/
theorem collectPos_namesOnly (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.namesOnly = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.namesOnly = true
  | .metaVar _, _, q, hq => by
      simp only [collectPos, List.mem_singleton] at hq; subst hq; exact nofun
  | .concrete _, _, q, hq => by simp [collectPos] at hq
  | .func g args, hop, q, hq => by
      simp only [collectPos] at hq
      exact collectArgs_namesOnly moves g args.length args (GTermPattern.args_namesOnly hop)
        0 args (GTermPattern.args_namesOnly hop) q hq

/-- `collectPos_namesOnly`, along the arguments. -/
theorem collectArgs_namesOnly (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.namesOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.namesOnly = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.namesOnly = true
  | _, [], _, q, hq => by simp [collectArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact collectPos_namesOnly moves a (has a (List.mem_cons_self ..)) q' hq' k hk
      · exact collectArgs_namesOnly moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

/-- **The case of a reached position writes names only**, for an output and a query that write
names only. -/
theorem positionCase_namesOnly {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.namesOnly = true)
    (ht : t.namesOnly = true)
    (hq : q.1.namesOnly = true ∧ ∀ k ∈ q.2, k.namesOnly = true) :
    c.NamesOnly := by
  unfold positionCase at h
  split at h
  · cases h
  · cases h
    have hθ := linkSubst_namesOnly (p := q.1) ht ceil
    have hop' := GTermPattern.namesOnly_subst hθ op hop
    refine ⟨fun e he => ?_, fun F hF => ?_, pathSteps_namesOnly hop' _, nofun⟩
    · unfold positionEq at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨GTermPattern.namesOnly_subst hθ _ hq.1, ht⟩
    · simp only [List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | ⟨k, hk, rfl⟩
      · exact hop'
      · exact GTermPattern.namesOnly_subst hθ k (hq.2 k hk)

/-- **The extracted cases of a query that writes names only write names only**, on a registry
whose rules write names only. -/
theorem compoundKDCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.namesOnly = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.NamesOnly := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleNamesOnly_iff.mp (hreg lr hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      exact positionCase_namesOnly hc hco ht (collectSub_namesOnly _ op hco q hq)
  | _ => simp at hc

/-- **The cases of `KU` of an application that writes names only write names only**: its
construction, whose rule `ku_f` has no concrete term, and its extracted cases. -/
theorem compoundKUCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).namesOnly = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.NamesOnly := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · have hargs := GTermPattern.args_namesOnly ht
    refine ⟨nofun, fun F hF => ?_, nofun, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hF
      exact hargs a ha
    · cases hb
      exact Node.namesOnly_iff.mpr ⟨kuApply_namesOnly f, List.all_eq_true.mpr hargs⟩
  · exact compoundKDCases_namesOnly registry hreg axioms ht next c hc

/-- The pin of a premise the context records writes names only. -/
theorem ctxPin?_namesOnly {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : NamesOnly ctx) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstNamesOnly σ.toSubst := by
  unfold ctxPin? at h
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  have hco : c.namesOnly = true := hctx c hc
  split at hcF
  · rename_i F₀ s
    split at hcF
    · obtain ⟨σ₀, hσ₀, hpair⟩ := Option.map_eq_some_iff.mp hcF
      simp only [Prod.mk.injEq] at hpair
      obtain ⟨rfl, rfl⟩ := hpair
      unfold premisePin? at hσ₀
      split at hσ₀
      · split at hσ₀
        · split at hσ₀
          · rename_i σ₁ hm
            split at hσ₀
            · cases hσ₀; exact matchFactPat_namesOnly hm hco
            · cases hσ₀
          · cases hσ₀
        · cases hσ₀
      · cases hσ₀
    · cases hcF
  · cases hcF

theorem caseSubst_namesOnly {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.namesOnly = true)
    (hpin : ∀ σ ∈ pin, SubstNamesOnly σ.toSubst) :
    SubstNamesOnly (caseSubst x pin ceil t) := by
  intro m
  unfold caseSubst
  split
  · exact ht
  · split
    · rename_i σ
      split
      · exact hpin σ rfl m
      · rfl
    · rfl

/-- **The derived cases of an honestly fresh name that writes names only write names only**, in
a context that writes names only. -/
theorem freshKDCases_namesOnly (registry : GRuleRegistry Sig) (hreg : RulesNamesOnly registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.namesOnly = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : NamesOnly ctx)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.NamesOnly := by
  have hpin : ∀ σ ∈ (ctxPin? R slot ctx).map (·.2), SubstNamesOnly σ.toSubst := by
    intro σ hσ
    obtain ⟨⟨F', σ'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hσ
    exact ctxPin?_namesOnly hctx hp
  have hcase : ∀ (θ : TermMetaId → Sig.GTermPattern), SubstNamesOnly θ →
      ∀ (op : Sig.GTermPattern), op.namesOnly = true →
      ∀ (keys : List Sig.GTermPattern), (∀ k ∈ keys, k.namesOnly = true) →
      ∀ (d : String) (path : List (Nat × Nat)),
        FactSourceCase.NamesOnly
          { description := d
            ingredientFacts := .Out (op.subst θ) :: keys.map (fun k => .KU (k.subst θ))
            derivation := some (shape path)
            concluded := pathSteps (op.subst θ) path } := by
    intro θ hθ op hop keys hkeys d path
    have hop' := GTermPattern.namesOnly_subst hθ op hop
    refine ⟨nofun, fun F hF => ?_, pathSteps_namesOnly hop' _, nofun⟩
    simp only [List.mem_cons, List.mem_map] at hF
    rcases hF with rfl | ⟨k, hk, rfl⟩
    · exact hop'
    · exact GTermPattern.namesOnly_subst hθ k (hkeys k hk)
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleNamesOnly_iff.mp (hreg lr hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      have hkeys := collectPos_namesOnly _ op hco q hq
      split at hc
      · split at hc
        · cases hc
          exact hcase _ (caseSubst_namesOnly ht hpin) op hco _ hkeys _ _
        · cases hc
      · cases hc
        exact hcase _ (caseSubst_namesOnly ht fun _ h => absurd h (Option.not_mem_none _)) op hco
          _ hkeys _ _
  | _ => simp at hc

/-- The source of `KU` of a constructor application keeps a context writing names only. -/
theorem compoundKUFlat_along_keepsNamesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig))
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hps : ps.all protoConcludesNoAttacker = true)
    (hdecon : axioms.all axiomDeconWF = true)
    (hpayload : registry.freshPayloadCheck = true)
    (hflat : axioms.all (fun ax => (keyedMoveOf (Sig := Sig) ax).isSome) = true)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hwfout : outputsPosWFAlong registry axioms argwise = true)
    (atomic : GProtocolRule Sig → TermMetaId → Bool)
    (hatomOK : subAtomicOK registry axioms atomic = true)
    (horacle : ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt →
      Anchoring.AtomicOracleNorm registry atomic dt)
    (t : Sig.GTermPattern) (hokt : t.argwiseAlong argwise = true) :
    (compoundKUFlat_along registry axioms ps hrules hps hdecon hpayload hflat hal hwfout atomic
      hatomOK horacle t hokt).KeepsNamesOnly := by
  intro hreg hF next ctx cases _ h c hc
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_namesOnly registry hreg axioms hF next c hc
  | metaVar _ => exact nomatch h
  | concrete _ => exact nomatch h

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

/-- **The derived default sources keep a context writing names only**: every refinement of each
of the five families. -/
theorem derivedDefaultSources_keepsNamesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsNamesOnly := by
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · -- the anchored flat `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsNamesOnly _ fun _ => ?_
    intro _ hF next ctx cases _ hcases c hc
    simp only [anchoredKUFlat_along, Option.some.injEq] at hcases
    subst hcases
    have hargs := GTermPattern.args_namesOnly (f := ↑f) hF
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_namesOnly hF _, nofun⟩
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨nofun, fun G hG => ?_, nofun, fun b hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hG
        exact hargs a ha
      · cases hb
        exact Node.namesOnly_iff.mpr
          ⟨kuApply_namesOnly (↑f : Sig.FunSym), List.all_eq_true.mpr hargs⟩
  · -- the anchored `KD` schemas
    obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
    split at hfa
    · cases hfa
      intro σ
      refine registry.rawSources_dite_keepsNamesOnly _ fun _ => ?_
      intro _ hF next ctx cases _ hcases c hc
      simp only [anchoredKDRefined, Option.some.injEq] at hcases
      subst hcases
      simp only [anchoredKDCases, List.mem_singleton] at hc
      subst hc
      exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_namesOnly hF _, nofun⟩
    · cases hfa
  · -- the constructor `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsNamesOnly _ fun _ => ?_
    exact compoundKUFlat_along_keepsNamesOnly registry axioms ps hrules _ _ _ _ hal _ _ _ _ _ _
  · -- the flat atomic `KU` schema
    intro σ
    refine registry.rawSources_dite_keepsNamesOnly _ fun _ => ?_
    intro hreg hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKUFlat_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_namesOnly registry hreg axioms hF _ _ next hctx _ c hc
    · cases hsr
  · -- the atomic `KD` schema
    intro σ
    refine registry.rawSources_dite_keepsNamesOnly _ fun _ => ?_
    intro hreg hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKD_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_namesOnly registry hreg axioms hF _ _ next hctx _ c hc
    · cases hsr

/-- **The derived default sources over a structural carrier keep a context writing names only**:
the requirement the invariant that every context the checker reaches writes names only takes of
a model's sources (`NamesOnlySources`), for the sources the frontend registers for a model
without an equational builtin.  Generic in the model; the frontend registers it as the model's
instance. -/
theorem derivedDefaultSourcesStructural_namesOnly (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    NamesOnlySources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_keepsNamesOnly registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2⟩

end RegistrySources

end Tamalean.Core
