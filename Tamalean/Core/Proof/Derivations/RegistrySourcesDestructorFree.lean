import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Core.Proof.Sources.DestructorFreeSources

/-!
# The derived default sources keep a context without destructors

Every case of the sources the frontend derives from a registry (`derivedDefaultSources`) is
built from the query, the outputs of the registry's rules, the keys the destructor equations read
off them, a premise the context records, and new metavariables: on a registry whose rules apply
no destructor, for a query and a context without destructors, no case applies one
(`derivedDefaultSourcesStructural_destructorFree`).  That is what the invariant that no context
the checker reaches applies a destructor takes of a model's sources (`DestructorFreeSources`,
`Search.Reached.noDestructor`); the frontend registers it next to `ExactSources` and
`StepRecordingSources`.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem matchFactPat_noDestructor {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.constructorOnly = true) :
    SubstNoDestructor σ.toSubst := by
  have hs := GFactPattern.matchFactPat_sound h
  intro m
  cases hv : σ.lookup m with
  | none => simp [Bindings.toSubst, hv]
  | some v =>
      have hm := matchFactPat_dom h m (by simp [hv])
      rw [← hs] at hF
      rw [GFactPattern.constructorOnly_eq_termArgs] at hF
      rw [GFactPattern.metas_eq_termArgs, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      have hq' : (q.subst σ.toSubst).constructorOnly = true := by
        cases F₀ <;> simp_all [GFactPattern.subst, GFactPattern.termArgs]
      exact (GTermPattern.constructorOnly_of_subst q hq').2 m hmq

/-- **The terms an extraction path passes through a pattern without destructors apply none**:
each is an argument of the one before. -/
theorem pathTerms_constructorOnly :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.constructorOnly = true →
      ∀ x ∈ pathTerms p path, x.constructorOnly = true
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
            have hargs := GTermPattern.constructorOnly_func f args ▸ hp
            simp only [Bool.and_eq_true, List.all_eq_true] at hargs
            exact pathTerms_constructorOnly a rest (hargs.2 a (List.mem_of_getElem? ha)) x hx
          · cases hx
        · cases hx

theorem pathSteps_constructorOnly {p : Sig.GTermPattern} (hp : p.constructorOnly = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.constructorOnly = true := by
  intro F hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  exact pathTerms_constructorOnly p path hp x hx

namespace DerivedSources.Keyed

theorem argsOf_constructorOnly {f : Sig.FunSym} {xs : List Sig.GTermPattern}
    (h : (GTermPattern.func f xs).constructorOnly = true) :
    Sig.isDestructor f = false ∧ ∀ x ∈ xs, x.constructorOnly = true := by
  simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h

mutual

/-- `alignBind` binds the parts of a query without destructors. -/
theorem alignBind_noDestructor :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.constructorOnly = true → σ.NoDestructor →
      (alignBind p t σ).NoDestructor
  | .metaVar x, t, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact hσ
      · exact List.forall_mem_cons.mpr ⟨ht, hσ⟩
  | .fresh _, _, σ, _, hσ | .const _, _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func f ps, .func g ts, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact alignBindList_noDestructor ps ts σ (argsOf_constructorOnly ht).2 hσ
      · exact hσ
  | .func _ _, .metaVar _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func _ _, .fresh _, σ, _, hσ | .func _ _, .const _, σ, _, hσ => by
      simp only [alignBind]; exact hσ

/-- `alignBind_noDestructor`, argument by argument. -/
theorem alignBindList_noDestructor :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.constructorOnly = true) → σ.NoDestructor →
      (alignBindList ps ts σ).NoDestructor
  | p :: ps, t :: ts, σ, ht, hσ => by
      simp only [alignBindList]
      exact alignBindList_noDestructor ps ts _ (fun t' h' => ht t' (List.mem_cons_of_mem _ h'))
        (alignBind_noDestructor p t σ (ht t (List.mem_cons_self ..)) hσ)
  | [], _, σ, _, hσ => by simp only [alignBindList]; exact hσ
  | _ :: _, [], σ, _, hσ => by simp only [alignBindList]; exact hσ

end

theorem linkSubst_noDestructor {p t : Sig.GTermPattern} (ht : t.constructorOnly = true)
    (ceil : Nat) : SubstNoDestructor (linkSubst (positionBind p t) ceil) := by
  have hσ : (positionBind p t).NoDestructor := fun b hb =>
    alignBind_noDestructor p t [] ht nofun b (List.mem_of_mem_filter hb)
  intro m
  unfold linkSubst
  split
  · exact hσ.toSubst m
  · rfl

mutual

/-- **The positions and the keys a walk reaches in a pattern without destructors apply none**:
each is a part of the pattern. -/
theorem collectSub_noDestructor (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.constructorOnly = true →
      ∀ q ∈ collectSub moves op, q.1.constructorOnly = true ∧ ∀ k ∈ q.2, k.constructorOnly = true
  | .metaVar _, _, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨rfl, nofun⟩
  | .fresh _, hop, q, hq | .const _, hop, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨hop, nofun⟩
  | .func g args, hop, q, hq => by
      simp only [collectSub, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hop, nofun⟩
      · exact collectSubArgs_noDestructor moves g args.length args (argsOf_constructorOnly hop).2
          0 args (argsOf_constructorOnly hop).2 q hq

/-- `collectSub_noDestructor`, along the arguments. -/
theorem collectSubArgs_noDestructor (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.constructorOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.constructorOnly = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.constructorOnly = true ∧ ∀ k ∈ q.2, k.constructorOnly = true
  | _, [], _, q, hq => by simp [collectSubArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectSubArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · obtain ⟨h1, h2⟩ := collectSub_noDestructor moves a (has a (List.mem_cons_self ..)) q' hq'
        refine ⟨h1, fun k hk => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact h2 k hk
      · exact collectSubArgs_noDestructor moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

mutual

/-- **The keys a walk to a metavariable crosses in a pattern without destructors apply none.** -/
theorem collectPos_noDestructor (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.constructorOnly = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.constructorOnly = true
  | .metaVar _, _, q, hq => by
      simp only [collectPos, List.mem_singleton] at hq; subst hq; exact nofun
  | .fresh _, _, q, hq | .const _, _, q, hq => by simp [collectPos] at hq
  | .func g args, hop, q, hq => by
      simp only [collectPos] at hq
      exact collectArgs_noDestructor moves g args.length args (argsOf_constructorOnly hop).2
        0 args (argsOf_constructorOnly hop).2 q hq

/-- `collectPos_noDestructor`, along the arguments. -/
theorem collectArgs_noDestructor (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.constructorOnly = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.constructorOnly = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.constructorOnly = true
  | _, [], _, q, hq => by simp [collectArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact collectPos_noDestructor moves a (has a (List.mem_cons_self ..)) q' hq' k hk
      · exact collectArgs_noDestructor moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

/-- **The case of a reached position applies no destructor**, for an output and a query without
them. -/
theorem positionCase_noDestructor {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.constructorOnly = true)
    (ht : t.constructorOnly = true)
    (hq : q.1.constructorOnly = true ∧ ∀ k ∈ q.2, k.constructorOnly = true) :
    c.NoDestructor := by
  unfold positionCase at h
  split at h
  · cases h
  · cases h
    have hθ := linkSubst_noDestructor (p := q.1) ht ceil
    have hop' := GTermPattern.constructorOnly_subst hθ op hop
    refine ⟨fun e he => ?_, fun F hF => ?_, pathSteps_constructorOnly hop' _, nofun⟩
    · unfold positionEq at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨GTermPattern.constructorOnly_subst hθ _ hq.1, ht⟩
    · simp only [List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | ⟨k, hk, rfl⟩
      · exact hop'
      · exact GTermPattern.constructorOnly_subst hθ k (hq.2 k hk)

/-- **The extracted cases of a query without destructors apply none**, on a registry whose rules
apply none. -/
theorem compoundKDCases_noDestructor (registry : GRuleRegistry Sig)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.constructorOnly = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.NoDestructor := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleConstructorOnly_iff.mp (ruleConstructorOnly_of_mem hreg hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      exact positionCase_noDestructor hc hco ht (collectSub_noDestructor _ op hco q hq)
  | _ => simp at hc

/-- **The cases of `KU` of an application without destructors apply none**: its construction,
whose rule `ku_f` is a constructor's, and its extracted cases. -/
theorem compoundKUCases_noDestructor (registry : GRuleRegistry Sig)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).constructorOnly = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.NoDestructor := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨hf, hargs⟩ := argsOf_constructorOnly ht
    refine ⟨nofun, fun F hF => ?_, nofun, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hF
      exact hargs a ha
    · cases hb
      exact Node.constructorOnly_iff.mpr ⟨kuApply_constructorOnly hf, List.all_eq_true.mpr hargs⟩
  · exact compoundKDCases_noDestructor registry hreg axioms ht next c hc

/-- The pin of a premise the context records applies no destructor. -/
theorem ctxPin?_noDestructor {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : ctx.constructorOnlyB = true) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstNoDestructor σ.toSubst := by
  unfold ctxPin? at h
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  have hco : c.constructorOnly = true := List.all_eq_true.mp hctx c hc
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
            · cases hσ₀; exact matchFactPat_noDestructor hm hco
            · cases hσ₀
          · cases hσ₀
        · cases hσ₀
      · cases hσ₀
    · cases hcF
  · cases hcF

theorem caseSubst_noDestructor {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.constructorOnly = true)
    (hpin : ∀ σ ∈ pin, SubstNoDestructor σ.toSubst) :
    SubstNoDestructor (caseSubst x pin ceil t) := by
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

/-- **The derived cases of an honestly fresh name without destructors apply none**, in a context
without destructors. -/
theorem freshKDCases_noDestructor (registry : GRuleRegistry Sig)
    (hreg : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.constructorOnly = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : ctx.constructorOnlyB = true)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.NoDestructor := by
  have hpin : ∀ σ ∈ (ctxPin? R slot ctx).map (·.2), SubstNoDestructor σ.toSubst := by
    intro σ hσ
    obtain ⟨⟨F', σ'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hσ
    exact ctxPin?_noDestructor hctx hp
  have hcase : ∀ (θ : TermMetaId → Sig.GTermPattern), SubstNoDestructor θ →
      ∀ (op : Sig.GTermPattern), op.constructorOnly = true →
      ∀ (keys : List Sig.GTermPattern), (∀ k ∈ keys, k.constructorOnly = true) →
      ∀ (d : String) (path : List (Nat × Nat)),
        FactSourceCase.NoDestructor
          { description := d
            ingredientFacts := .Out (op.subst θ) :: keys.map (fun k => .KU (k.subst θ))
            derivation := some (shape path)
            concluded := pathSteps (op.subst θ) path } := by
    intro θ hθ op hop keys hkeys d path
    have hop' := GTermPattern.constructorOnly_subst hθ op hop
    refine ⟨nofun, fun F hF => ?_, pathSteps_constructorOnly hop' _, nofun⟩
    simp only [List.mem_cons, List.mem_map] at hF
    rcases hF with rfl | ⟨k, hk, rfl⟩
    · exact hop'
    · exact GTermPattern.constructorOnly_subst hθ k (hkeys k hk)
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleConstructorOnly_iff.mp (ruleConstructorOnly_of_mem hreg hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      have hkeys := collectPos_noDestructor _ op hco q hq
      split at hc
      · split at hc
        · cases hc
          exact hcase _ (caseSubst_noDestructor ht hpin) op hco _ hkeys _ _
        · cases hc
      · cases hc
        exact hcase _ (caseSubst_noDestructor ht fun _ h => absurd h (Option.not_mem_none _)) op hco
          _ hkeys _ _
  | _ => simp at hc

/-- The source of `KU` of a constructor application keeps a context without destructors. -/
theorem compoundKUFlat_along_keepsNoDestructor (registry : GRuleRegistry Sig)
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
      hatomOK horacle t hokt).KeepsNoDestructor := by
  intro hreg hsides hF next ctx cases _ h c hc
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_noDestructor registry ⟨hreg, hsides⟩ axioms hF next c hc
  | metaVar _ => exact nomatch h
  | fresh _ | const _ => exact nomatch h

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

/-- **The derived default sources keep a context without destructors**: every refinement of each
of the five families. -/
theorem derivedDefaultSources_keepsNoDestructor (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsNoDestructor := by
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · -- the anchored flat `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsNoDestructor _ fun _ => ?_
    intro hreg _ hF next ctx cases _ hcases c hc
    simp only [anchoredKUFlat_along, Option.some.injEq] at hcases
    subst hcases
    obtain ⟨hf, hargs⟩ := argsOf_constructorOnly hF
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_constructorOnly hF _, nofun⟩
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨nofun, fun G hG => ?_, nofun, fun b hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hG
        exact hargs a ha
      · cases hb
        exact Node.constructorOnly_iff.mpr ⟨kuApply_constructorOnly hf, List.all_eq_true.mpr hargs⟩
  · -- the anchored `KD` schemas
    obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
    split at hfa
    · cases hfa
      intro σ
      refine registry.rawSources_dite_keepsNoDestructor _ fun _ => ?_
      intro hreg _ hF next ctx cases _ hcases c hc
      simp only [anchoredKDRefined, Option.some.injEq] at hcases
      subst hcases
      simp only [anchoredKDCases, List.mem_singleton] at hc
      subst hc
      exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_constructorOnly hF _, nofun⟩
    · cases hfa
  · -- the constructor `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsNoDestructor _ fun _ => ?_
    exact compoundKUFlat_along_keepsNoDestructor registry axioms ps hrules _ _ _ _ hal _ _ _ _ _ _
  · -- the flat atomic `KU` schema
    intro σ
    refine registry.rawSources_dite_keepsNoDestructor _ fun _ => ?_
    intro hreg hsides hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKUFlat_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_noDestructor registry ⟨hreg, hsides⟩ axioms hF _ _ next hctx _ c hc
    · cases hsr
  · -- the atomic `KD` schema
    intro σ
    refine registry.rawSources_dite_keepsNoDestructor _ fun _ => ?_
    intro hreg hsides hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKD_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_noDestructor registry ⟨hreg, hsides⟩ axioms hF _ _ next hctx _ c hc
    · cases hsr

/-- **The derived default sources over a structural carrier keep a context without
destructors**: the requirement the invariant that no context the checker reaches applies a
destructor takes of a model's sources (`DestructorFreeSources`), for the sources the frontend
registers for a model without an equational builtin.  Generic in the model; the frontend
registers it as the model's instance. -/
theorem derivedDefaultSourcesStructural_destructorFree (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    DestructorFreeSources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_keepsNoDestructor registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2⟩

end RegistrySources

end Tamalean.Core
