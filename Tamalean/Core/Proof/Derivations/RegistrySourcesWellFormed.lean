import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Core.Proof.Sources.WellFormedSources

/-!
# The derived default sources keep a context well formed

Every case of the sources the frontend derives from a registry (`derivedDefaultSources`) is
built from the query, the outputs of the registry's rules, the keys the destructor equations read
off them, a premise the context records, and new metavariables: for a well-formed query and a
well-formed context, every case is well formed, every application in it at its symbol's arity
(`derivedDefaultSourcesStructural_wellFormed`).  The registry's rules are well formed by their
validity.  That is what the invariant that every context the checker reaches is well formed takes
of a model's sources (`WellFormedSources`, `Search.Reached.wellFormed`); the frontend registers it
next to `DestructorFreeSources`.  The proof is the one for destructors
(`RegistrySourcesDestructorFree.lean`), lemma for lemma.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

theorem matchFactPat_wellFormed {F₀ F : GFactPattern Sig} {σ : Bindings Sig}
    (h : matchFactPat F₀ F [] = some σ) (hF : F.wellFormed = true) :
    SubstWellFormed σ.toSubst := by
  have hs := GFactPattern.matchFactPat_sound h
  intro m
  cases hv : σ.lookup m with
  | none => simp [Bindings.toSubst, hv]
  | some v =>
      have hm := matchFactPat_dom h m (by simp [hv])
      rw [← hs] at hF
      rw [GFactPattern.metas_eq_termArgs, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      have hq' : (q.subst σ.toSubst).wellFormed = true := by
        cases F₀ with
        | In t | Out t | Fr t | KD t | KU t =>
            simp only [GFactPattern.termArgs, List.mem_singleton] at hq
            subst hq
            simpa [GFactPattern.subst] using hF
        | ProtoFact a args =>
            simp only [GFactPattern.termArgs] at hq
            simp only [GFactPattern.subst, GFactPattern.wellFormed_ProtoFact,
              Bool.and_eq_true, List.all_eq_true, List.mem_map] at hF
            exact hF.2 _ ⟨q, hq, rfl⟩
      exact (GTermPattern.wellFormed_of_subst q hq').2 m hmq

/-- **The terms an extraction path passes through a well-formed pattern are well formed**: each
is an argument of the one before. -/
theorem pathTerms_wellFormed :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.wellFormed = true →
      ∀ x ∈ pathTerms p path, x.wellFormed = true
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
            have hargs := GTermPattern.wellFormed_func f args ▸ hp
            simp only [Bool.and_eq_true, List.all_eq_true] at hargs
            exact pathTerms_wellFormed a rest (hargs.2 a (List.mem_of_getElem? ha)) x hx
          · cases hx
        · cases hx

theorem pathSteps_wellFormed {p : Sig.GTermPattern} (hp : p.wellFormed = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.wellFormed = true := by
  intro F hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  exact pathTerms_wellFormed p path hp x hx

namespace DerivedSources.Keyed

theorem argsOf_wellFormed {f : Sig.FunSym} {xs : List Sig.GTermPattern}
    (h : (GTermPattern.func f xs).wellFormed = true) :
    xs.length = Sig.funArity f ∧ ∀ x ∈ xs, x.wellFormed = true :=
  ⟨GTermPattern.length_of_wellFormed h, GTermPattern.args_wellFormed h⟩

mutual

/-- `alignBind` binds the parts of a query well formed. -/
theorem alignBind_wellFormed :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.wellFormed = true → σ.WellFormed →
      (alignBind p t σ).WellFormed
  | .metaVar x, t, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact hσ
      · exact List.forall_mem_cons.mpr ⟨ht, hσ⟩
  | .fresh _, _, σ, _, hσ | .const _, _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func f ps, .func g ts, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact alignBindList_wellFormed ps ts σ (argsOf_wellFormed ht).2 hσ
      · exact hσ
  | .func _ _, .metaVar _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func _ _, .fresh _, σ, _, hσ | .func _ _, .const _, σ, _, hσ => by
      simp only [alignBind]; exact hσ

/-- `alignBind_wellFormed`, argument by argument. -/
theorem alignBindList_wellFormed :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.wellFormed = true) → σ.WellFormed →
      (alignBindList ps ts σ).WellFormed
  | p :: ps, t :: ts, σ, ht, hσ => by
      simp only [alignBindList]
      exact alignBindList_wellFormed ps ts _ (fun t' h' => ht t' (List.mem_cons_of_mem _ h'))
        (alignBind_wellFormed p t σ (ht t (List.mem_cons_self ..)) hσ)
  | [], _, σ, _, hσ => by simp only [alignBindList]; exact hσ
  | _ :: _, [], σ, _, hσ => by simp only [alignBindList]; exact hσ

end

theorem linkSubst_wellFormed {p t : Sig.GTermPattern} (ht : t.wellFormed = true)
    (ceil : Nat) : SubstWellFormed (linkSubst (positionBind p t) ceil) := by
  have hσ : (positionBind p t).WellFormed := fun b hb =>
    alignBind_wellFormed p t [] ht nofun b (List.mem_of_mem_filter hb)
  intro m
  unfold linkSubst
  split
  · exact hσ.toSubst m
  · rfl

mutual

/-- **The positions and the keys a walk reaches in a well-formed pattern are well formed**:
each is a part of the pattern. -/
theorem collectSub_wellFormed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.wellFormed = true →
      ∀ q ∈ collectSub moves op, q.1.wellFormed = true ∧ ∀ k ∈ q.2, k.wellFormed = true
  | .metaVar _, _, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨rfl, nofun⟩
  | .fresh _, hop, q, hq | .const _, hop, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨hop, nofun⟩
  | .func g args, hop, q, hq => by
      simp only [collectSub, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hop, nofun⟩
      · exact collectSubArgs_wellFormed moves g args.length args (argsOf_wellFormed hop).2
          0 args (argsOf_wellFormed hop).2 q hq

/-- `collectSub_wellFormed`, along the arguments. -/
theorem collectSubArgs_wellFormed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.wellFormed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.wellFormed = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.wellFormed = true ∧ ∀ k ∈ q.2, k.wellFormed = true
  | _, [], _, q, hq => by simp [collectSubArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectSubArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · obtain ⟨h1, h2⟩ := collectSub_wellFormed moves a (has a (List.mem_cons_self ..)) q' hq'
        refine ⟨h1, fun k hk => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact h2 k hk
      · exact collectSubArgs_wellFormed moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

mutual

/-- **The keys a walk to a metavariable crosses in a well-formed pattern are well formed.** -/
theorem collectPos_wellFormed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.wellFormed = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.wellFormed = true
  | .metaVar _, _, q, hq => by
      simp only [collectPos, List.mem_singleton] at hq; subst hq; exact nofun
  | .fresh _, _, q, hq | .const _, _, q, hq => by simp [collectPos] at hq
  | .func g args, hop, q, hq => by
      simp only [collectPos] at hq
      exact collectArgs_wellFormed moves g args.length args (argsOf_wellFormed hop).2
        0 args (argsOf_wellFormed hop).2 q hq

/-- `collectPos_wellFormed`, along the arguments. -/
theorem collectArgs_wellFormed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.wellFormed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.wellFormed = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.wellFormed = true
  | _, [], _, q, hq => by simp [collectArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact collectPos_wellFormed moves a (has a (List.mem_cons_self ..)) q' hq' k hk
      · exact collectArgs_wellFormed moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

/-- **The case of a reached position is well formed**, for a well-formed output and query. -/
theorem positionCase_wellFormed {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.wellFormed = true)
    (ht : t.wellFormed = true)
    (hq : q.1.wellFormed = true ∧ ∀ k ∈ q.2, k.wellFormed = true) :
    c.WellFormed := by
  unfold positionCase at h
  split at h
  · cases h
  · cases h
    have hθ := linkSubst_wellFormed (p := q.1) ht ceil
    have hop' := GTermPattern.wellFormed_subst hθ op hop
    refine ⟨fun e he => ?_, fun F hF => ?_, pathSteps_wellFormed hop' _, nofun⟩
    · unfold positionEq at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨GTermPattern.wellFormed_subst hθ _ hq.1, ht⟩
    · simp only [List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | ⟨k, hk, rfl⟩
      · exact hop'
      · exact GTermPattern.wellFormed_subst hθ k (hq.2 k hk)

/-- **The extracted cases of a well-formed query are well formed**: the registry's outputs are,
by the rules' validity. -/
theorem compoundKDCases_wellFormed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.wellFormed = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.WellFormed := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleWellFormed_iff lr).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      exact positionCase_wellFormed hc hco ht (collectSub_wellFormed _ op hco q hq)
  | _ => simp at hc

/-- **The cases of `KU` of a well-formed application are well formed**: its construction,
whose rule `ku_f` is a constructor's, and its extracted cases. -/
theorem compoundKUCases_wellFormed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).wellFormed = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.WellFormed := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · obtain ⟨-, hargs⟩ := argsOf_wellFormed ht
    refine ⟨nofun, fun F hF => ?_, nofun, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hF
      exact hargs a ha
    · cases hb
      exact List.all_eq_true.mpr hargs
  · exact compoundKDCases_wellFormed registry axioms ht next c hc

/-- The pin of a premise a well-formed context records is well formed. -/
theorem ctxPin?_wellFormed {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : ctx.wellFormedB = true) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstWellFormed σ.toSubst := by
  unfold ctxPin? at h
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  have hco : c.wellFormed = true := List.all_eq_true.mp hctx c hc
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
            · cases hσ₀; exact matchFactPat_wellFormed hm hco
            · cases hσ₀
          · cases hσ₀
        · cases hσ₀
      · cases hσ₀
    · cases hcF
  · cases hcF

theorem caseSubst_wellFormed {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.wellFormed = true)
    (hpin : ∀ σ ∈ pin, SubstWellFormed σ.toSubst) :
    SubstWellFormed (caseSubst x pin ceil t) := by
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

/-- **The derived cases of a well-formed honestly fresh name are well formed**, in a context
well formed. -/
theorem freshKDCases_wellFormed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.wellFormed = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : ctx.wellFormedB = true)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.WellFormed := by
  have hpin : ∀ σ ∈ (ctxPin? R slot ctx).map (·.2), SubstWellFormed σ.toSubst := by
    intro σ hσ
    obtain ⟨⟨F', σ'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hσ
    exact ctxPin?_wellFormed hctx hp
  have hcase : ∀ (θ : TermMetaId → Sig.GTermPattern), SubstWellFormed θ →
      ∀ (op : Sig.GTermPattern), op.wellFormed = true →
      ∀ (keys : List Sig.GTermPattern), (∀ k ∈ keys, k.wellFormed = true) →
      ∀ (d : String) (path : List (Nat × Nat)),
        FactSourceCase.WellFormed
          { description := d
            ingredientFacts := .Out (op.subst θ) :: keys.map (fun k => .KU (k.subst θ))
            derivation := some (shape path)
            concluded := pathSteps (op.subst θ) path } := by
    intro θ hθ op hop keys hkeys d path
    have hop' := GTermPattern.wellFormed_subst hθ op hop
    refine ⟨nofun, fun F hF => ?_, pathSteps_wellFormed hop' _, nofun⟩
    simp only [List.mem_cons, List.mem_map] at hF
    rcases hF with rfl | ⟨k, hk, rfl⟩
    · exact hop'
    · exact GTermPattern.wellFormed_subst hθ k (hkeys k hk)
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleWellFormed_iff lr).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      have hkeys := collectPos_wellFormed _ op hco q hq
      split at hc
      · split at hc
        · cases hc
          exact hcase _ (caseSubst_wellFormed ht hpin) op hco _ hkeys _ _
        · cases hc
      · cases hc
        exact hcase _ (caseSubst_wellFormed ht fun _ h => absurd h (Option.not_mem_none _)) op hco
          _ hkeys _ _
  | _ => simp at hc

/-- The source of `KU` of a constructor application keeps a context well formed. -/
theorem compoundKUFlat_along_keepsWellFormed (registry : GRuleRegistry Sig)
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
      hatomOK horacle t hokt).KeepsWellFormed := by
  intro hF next ctx cases _ h c hc
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_wellFormed registry axioms hF next c hc
  | metaVar _ => exact nomatch h
  | fresh _ | const _ => exact nomatch h

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

/-- **The derived default sources keep a context well formed**: every refinement of each
of the five families. -/
theorem derivedDefaultSources_keepsWellFormed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsWellFormed := by
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · -- the anchored flat `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsWellFormed _ fun _ => ?_
    intro hF next ctx cases _ hcases c hc
    simp only [anchoredKUFlat_along, Option.some.injEq] at hcases
    subst hcases
    obtain ⟨-, hargs⟩ := argsOf_wellFormed hF
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_wellFormed hF _, nofun⟩
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨nofun, fun G hG => ?_, nofun, fun b hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hG
        exact hargs a ha
      · cases hb
        exact List.all_eq_true.mpr hargs
  · -- the anchored `KD` schemas
    obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
    split at hfa
    · cases hfa
      intro σ
      refine registry.rawSources_dite_keepsWellFormed _ fun _ => ?_
      intro hF next ctx cases _ hcases c hc
      simp only [anchoredKDRefined, Option.some.injEq] at hcases
      subst hcases
      simp only [anchoredKDCases, List.mem_singleton] at hc
      subst hc
      exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_wellFormed hF _, nofun⟩
    · cases hfa
  · -- the constructor `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsWellFormed _ fun _ => ?_
    exact compoundKUFlat_along_keepsWellFormed registry axioms ps hrules _ _ _ _ hal _ _ _ _ _ _
  · -- the flat atomic `KU` schema
    intro σ
    refine registry.rawSources_dite_keepsWellFormed _ fun _ => ?_
    intro hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKUFlat_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_wellFormed registry axioms hF _ _ next hctx _ c hc
    · cases hsr
  · -- the atomic `KD` schema
    intro σ
    refine registry.rawSources_dite_keepsWellFormed _ fun _ => ?_
    intro hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKD_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_wellFormed registry axioms hF _ _ next hctx _ c hc
    · cases hsr

/-- **The derived default sources over a structural carrier keep a context well formed**: the
requirement the invariant that every context the checker reaches is well formed takes of a model's
sources (`WellFormedSources`), for the sources the frontend registers for a model without an
equational builtin.  Generic in the model; the frontend registers it as the model's instance. -/
theorem derivedDefaultSourcesStructural_wellFormed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    WellFormedSources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_keepsWellFormed registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2⟩

end RegistrySources

end Tamalean.Core
