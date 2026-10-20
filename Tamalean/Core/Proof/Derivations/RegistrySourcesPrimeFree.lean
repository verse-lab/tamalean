import Tamalean.Core.Proof.Sources.RegistrySourcesSound
import Tamalean.Core.Proof.Sources.PrimeFreeSources

/-!
# The derived default sources keep a context's names without a prime

Every case of the sources the frontend derives from a registry (`derivedDefaultSources`) is
built from the query, the outputs of the registry's rules, the keys the destructor equations read
off them, a premise the context records, and new metavariables: on a registry whose rules have
no name with a prime, for a query and a context that have none, no case has one
(`derivedDefaultSourcesStructural_primeFree`).  That is what the invariant that no context the
checker reaches has a name with a prime takes of a model's sources (`PrimeFreeSources`,
`Search.Reached.namesUnprimed`); the frontend registers it next to `DestructorFreeSources`.
-/

namespace Tamalean.Core

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **The terms an extraction path passes through a pattern whose names have no prime have
none**: each is an argument of the one before. -/
theorem pathTerms_unprimed :
    ∀ (p : Sig.GTermPattern) (path : List (Nat × Nat)), p.unprimed = true →
      ∀ x ∈ pathTerms p path, x.unprimed = true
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
            exact pathTerms_unprimed a rest
              (GTermPattern.args_unprimed hp a (List.mem_of_getElem? ha)) x hx
          · cases hx
        · cases hx

theorem pathSteps_unprimed {p : Sig.GTermPattern} (hp : p.unprimed = true)
    (path : List (Nat × Nat)) : ∀ F ∈ pathSteps p path, F.unprimed = true := by
  intro F hF
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF
  exact pathTerms_unprimed p path hp x hx

namespace DerivedSources.Keyed

mutual

/-- `alignBind` binds the parts of a query whose names have no prime. -/
theorem alignBind_unprimed :
    ∀ (p t : Sig.GTermPattern) (σ : Bindings Sig), t.unprimed = true → σ.Unprimed →
      (alignBind p t σ).Unprimed
  | .metaVar x, t, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact hσ
      · exact List.forall_mem_cons.mpr ⟨ht, hσ⟩
  | .concrete _, _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func f ps, .func g ts, σ, ht, hσ => by
      simp only [alignBind]
      split
      · exact alignBindList_unprimed ps ts σ (GTermPattern.args_unprimed ht) hσ
      · exact hσ
  | .func _ _, .metaVar _, σ, _, hσ => by simp only [alignBind]; exact hσ
  | .func _ _, .concrete _, σ, _, hσ => by simp only [alignBind]; exact hσ

/-- `alignBind_unprimed`, argument by argument. -/
theorem alignBindList_unprimed :
    ∀ (ps ts : List Sig.GTermPattern) (σ : Bindings Sig),
      (∀ t ∈ ts, t.unprimed = true) → σ.Unprimed →
      (alignBindList ps ts σ).Unprimed
  | p :: ps, t :: ts, σ, ht, hσ => by
      simp only [alignBindList]
      exact alignBindList_unprimed ps ts _ (fun t' h' => ht t' (List.mem_cons_of_mem _ h'))
        (alignBind_unprimed p t σ (ht t (List.mem_cons_self ..)) hσ)
  | [], _, σ, _, hσ => by simp only [alignBindList]; exact hσ
  | _ :: _, [], σ, _, hσ => by simp only [alignBindList]; exact hσ

end

theorem linkSubst_unprimed {p t : Sig.GTermPattern} (ht : t.unprimed = true)
    (ceil : Nat) : SubstUnprimed (linkSubst (positionBind p t) ceil) := by
  have hσ : (positionBind p t).Unprimed := fun b hb =>
    alignBind_unprimed p t [] ht nofun b (List.mem_of_mem_filter hb)
  intro m
  unfold linkSubst
  split
  · exact hσ.toSubst m
  · rfl

mutual

/-- **The positions and the keys a walk reaches in a pattern whose names have no prime have
none**: each is a part of the pattern. -/
theorem collectSub_unprimed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.unprimed = true →
      ∀ q ∈ collectSub moves op, q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true
  | .metaVar _, _, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨rfl, nofun⟩
  | .concrete _, hop, q, hq => by
      simp only [collectSub, List.mem_singleton] at hq; subst hq; exact ⟨hop, nofun⟩
  | .func g args, hop, q, hq => by
      simp only [collectSub, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨hop, nofun⟩
      · exact collectSubArgs_unprimed moves g args.length args (GTermPattern.args_unprimed hop)
          0 args (GTermPattern.args_unprimed hop) q hq

/-- `collectSub_unprimed`, along the arguments. -/
theorem collectSubArgs_unprimed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.unprimed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      ∀ q ∈ collectSubArgs moves g n all i as,
        q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true
  | _, [], _, q, hq => by simp [collectSubArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectSubArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · obtain ⟨h1, h2⟩ := collectSub_unprimed moves a (has a (List.mem_cons_self ..)) q' hq'
        refine ⟨h1, fun k hk => ?_⟩
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact h2 k hk
      · exact collectSubArgs_unprimed moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

mutual

/-- **The keys a walk to a metavariable crosses in a pattern whose names have no prime have
none.** -/
theorem collectPos_unprimed (moves : List (KeyedMove Sig)) :
    ∀ (op : Sig.GTermPattern), op.unprimed = true →
      ∀ q ∈ collectPos moves op, ∀ k ∈ q.2, k.unprimed = true
  | .metaVar _, _, q, hq => by
      simp only [collectPos, List.mem_singleton] at hq; subst hq; exact nofun
  | .concrete _, _, q, hq => by simp [collectPos] at hq
  | .func g args, hop, q, hq => by
      simp only [collectPos] at hq
      exact collectArgs_unprimed moves g args.length args (GTermPattern.args_unprimed hop)
        0 args (GTermPattern.args_unprimed hop) q hq

/-- `collectPos_unprimed`, along the arguments. -/
theorem collectArgs_unprimed (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) (hall : ∀ a ∈ all, a.unprimed = true) :
    ∀ (i : Nat) (as : List Sig.GTermPattern), (∀ a ∈ as, a.unprimed = true) →
      ∀ q ∈ collectArgs moves g n all i as, ∀ k ∈ q.2, k.unprimed = true
  | _, [], _, q, hq => by simp [collectArgs] at hq
  | i, a :: as, has, q, hq => by
      simp only [collectArgs, List.mem_append, List.mem_flatMap, List.mem_map] at hq
      rcases hq with ⟨m, -, q', hq', rfl⟩ | hq
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hk
          exact hall k (List.mem_of_getElem? hj)
        · exact collectPos_unprimed moves a (has a (List.mem_cons_self ..)) q' hq' k hk
      · exact collectArgs_unprimed moves g n all hall (i + 1) as
          (fun b hb => has b (List.mem_cons_of_mem _ hb)) q hq

end

/-- **The case of a reached position has no name with a prime**, for an output and a query
without one. -/
theorem positionCase_unprimed {rules : List Nat} {op t : Sig.GTermPattern} {ceil : Nat}
    {q : Reached Sig Sig.GTermPattern} {c : FactSourceCase Sig}
    (h : positionCase rules op t ceil q = some c) (hop : op.unprimed = true)
    (ht : t.unprimed = true)
    (hq : q.1.unprimed = true ∧ ∀ k ∈ q.2, k.unprimed = true) :
    c.Unprimed := by
  unfold positionCase at h
  split at h
  · cases h
  · cases h
    have hθ := linkSubst_unprimed (p := q.1) ht ceil
    have hop' := GTermPattern.unprimed_subst hθ op hop
    refine ⟨fun e he => ?_, fun F hF => ?_, pathSteps_unprimed hop' _, nofun⟩
    · unfold positionEq at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨GTermPattern.unprimed_subst hθ _ hq.1, ht⟩
    · simp only [List.mem_cons, List.mem_map] at hF
      rcases hF with rfl | ⟨k, hk, rfl⟩
      · exact hop'
      · exact GTermPattern.unprimed_subst hθ k (hq.2 k hk)

/-- **The extracted cases of a query whose names have no prime have none**, on a registry whose
rules have none. -/
theorem compoundKDCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.unprimed = true) (next : Supply) :
    ∀ c ∈ compoundKDCases registry axioms t next, c.Unprimed := by
  intro c hc
  simp only [compoundKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleUnprimed_iff.mp (hreg lr hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      exact positionCase_unprimed hc hco ht (collectSub_unprimed _ op hco q hq)
  | _ => simp at hc

/-- **The cases of `KU` of an application whose names have no prime have none**: its
construction, whose rule `ku_f` has no name, and its extracted cases. -/
theorem compoundKUCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {f : Sig.FunSym}
    {args : List Sig.GTermPattern} (ht : (GTermPattern.func f args).unprimed = true)
    (next : Supply) : ∀ c ∈ compoundKUCases registry axioms f args next, c.Unprimed := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · have hargs := GTermPattern.args_unprimed ht
    refine ⟨nofun, fun F hF => ?_, nofun, fun b hb => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hF
      exact hargs a ha
    · cases hb
      exact Node.unprimed_iff.mpr ⟨kuApply_unprimed f, List.all_eq_true.mpr hargs⟩
  · exact compoundKDCases_unprimed registry hreg axioms ht next c hc

/-- The pin of a premise the context records has no name with a prime. -/
theorem ctxPin?_unprimed {R : GLawfulProtocolRule Sig} {slot : TimeMetaId} {ctx : Ctx Sig}
    (hctx : NamesUnprimed ctx) {F' : GFactPattern Sig} {σ : Bindings Sig}
    (h : ctxPin? R slot ctx = some (F', σ)) : SubstUnprimed σ.toSubst := by
  unfold ctxPin? at h
  obtain ⟨c, hc, hcF⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? h)
  have hco : c.unprimed = true := hctx c hc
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
            · cases hσ₀; exact matchFactPat_unprimed hm hco
            · cases hσ₀
          · cases hσ₀
        · cases hσ₀
      · cases hσ₀
    · cases hcF
  · cases hcF

theorem caseSubst_unprimed {x : TermMetaId} {pin : Option (Bindings Sig)} {ceil : Nat}
    {t : Sig.GTermPattern} (ht : t.unprimed = true)
    (hpin : ∀ σ ∈ pin, SubstUnprimed σ.toSubst) :
    SubstUnprimed (caseSubst x pin ceil t) := by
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

/-- **The derived cases of an honestly fresh name whose names have no prime have none**, in a
context that has none. -/
theorem freshKDCases_unprimed (registry : GRuleRegistry Sig) (hreg : RulesUnprimed registry)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) {t : Sig.GTermPattern}
    (ht : t.unprimed = true) (R : GLawfulProtocolRule Sig) (slot : TimeMetaId)
    (next : Supply) {ctx : Ctx Sig} (hctx : NamesUnprimed ctx)
    (shape : List (Nat × Nat) → DerivationShape) :
    ∀ c ∈ freshKDCases registry axioms t R slot next ctx shape, c.Unprimed := by
  have hpin : ∀ σ ∈ (ctxPin? R slot ctx).map (·.2), SubstUnprimed σ.toSubst := by
    intro σ hσ
    obtain ⟨⟨F', σ'⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp hσ
    exact ctxPin?_unprimed hctx hp
  have hcase : ∀ (θ : TermMetaId → Sig.GTermPattern), SubstUnprimed θ →
      ∀ (op : Sig.GTermPattern), op.unprimed = true →
      ∀ (keys : List Sig.GTermPattern), (∀ k ∈ keys, k.unprimed = true) →
      ∀ (d : String) (path : List (Nat × Nat)),
        FactSourceCase.Unprimed
          { description := d
            ingredientFacts := .Out (op.subst θ) :: keys.map (fun k => .KU (k.subst θ))
            derivation := some (shape path)
            concluded := pathSteps (op.subst θ) path } := by
    intro θ hθ op hop keys hkeys d path
    have hop' := GTermPattern.unprimed_subst hθ op hop
    refine ⟨nofun, fun F hF => ?_, pathSteps_unprimed hop' _, nofun⟩
    simp only [List.mem_cons, List.mem_map] at hF
    rcases hF with rfl | ⟨k, hk, rfl⟩
    · exact hop'
    · exact GTermPattern.unprimed_subst hθ k (hkeys k hk)
  intro c hc
  simp only [freshKDCases, List.mem_flatMap] at hc
  obtain ⟨lr, hlr, fp, hfp, hc⟩ := hc
  have hco := (ruleUnprimed_iff.mp (hreg lr hlr)).2.2.1 fp hfp
  cases fp with
  | Out op =>
      obtain ⟨q, hq, hc⟩ := List.mem_filterMap.mp hc
      have hkeys := collectPos_unprimed _ op hco q hq
      split at hc
      · split at hc
        · cases hc
          exact hcase _ (caseSubst_unprimed ht hpin) op hco _ hkeys _ _
        · cases hc
      · cases hc
        exact hcase _ (caseSubst_unprimed ht fun _ h => absurd h (Option.not_mem_none _)) op hco
          _ hkeys _ _
  | _ => simp at hc

/-- The source of `KU` of a constructor application keeps a context's names without a prime. -/
theorem compoundKUFlat_along_keepsUnprimed (registry : GRuleRegistry Sig)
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
      hatomOK horacle t hokt).KeepsUnprimed := by
  intro hreg hF next ctx cases _ h c hc
  cases t with
  | func f args =>
      have h' : some (compoundKUCases registry axioms f args next) = some cases := h
      cases h'
      exact compoundKUCases_unprimed registry hreg axioms hF next c hc
  | metaVar _ => exact nomatch h
  | concrete _ => exact nomatch h

end DerivedSources.Keyed

namespace RegistrySources

open Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed

/-- **The derived default sources keep a context's names without a prime**: every refinement of
each of the five families. -/
theorem derivedDefaultSources_keepsUnprimed (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    {argwise : Sig.FunSym → Bool} (hal : ArgwiseAt registry.theory argwise)
    (hcheck : sourcesCheck registry axioms ps argwise heads = true) :
    ∀ r ∈ derivedDefaultSources registry axioms ps heads hrules hal hcheck,
      r.KeepsUnprimed := by
  intro r hr
  simp only [derivedDefaultSources, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with ((hr | hr) | hr) | rfl | rfl
  · -- the anchored flat `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsUnprimed _ fun _ => ?_
    intro _ hF next ctx cases _ hcases c hc
    simp only [anchoredKUFlat_along, Option.some.injEq] at hcases
    subst hcases
    have hargs := GTermPattern.args_unprimed (f := ↑f) hF
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_unprimed hF _, nofun⟩
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨nofun, fun G hG => ?_, nofun, fun b hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hG
        exact hargs a ha
      · cases hb
        exact Node.unprimed_iff.mpr
          ⟨kuApply_unprimed (↑f : Sig.FunSym), List.all_eq_true.mpr hargs⟩
  · -- the anchored `KD` schemas
    obtain ⟨fa, -, hfa⟩ := List.mem_filterMap.mp hr
    split at hfa
    · cases hfa
      intro σ
      refine registry.rawSources_dite_keepsUnprimed _ fun _ => ?_
      intro _ hF next ctx cases _ hcases c hc
      simp only [anchoredKDRefined, Option.some.injEq] at hcases
      subst hcases
      simp only [anchoredKDCases, List.mem_singleton] at hc
      subst hc
      exact ⟨nofun, fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hF,
        pathSteps_unprimed hF _, nofun⟩
    · cases hfa
  · -- the constructor `KU` schemas
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp hr
    intro σ
    refine registry.rawSources_dite_keepsUnprimed _ fun _ => ?_
    exact compoundKUFlat_along_keepsUnprimed registry axioms ps hrules _ _ _ _ hal _ _ _ _ _ _
  · -- the flat atomic `KU` schema
    intro σ
    refine registry.rawSources_dite_keepsUnprimed _ fun _ => ?_
    intro hreg hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKUFlat_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_unprimed registry hreg axioms hF _ _ next hctx _ c hc
    · cases hsr
  · -- the atomic `KD` schema
    intro σ
    refine registry.rawSources_dite_keepsUnprimed _ fun _ => ?_
    intro hreg hF next ctx cases hctx hcases c hc
    simp only [derivedFreshKD_along] at hcases
    obtain ⟨sr, -, hsr⟩ := Option.bind_eq_some_iff.mp hcases
    split at hsr
    · cases hsr
      exact freshKDCases_unprimed registry hreg axioms hF _ _ next hctx _ c hc
    · cases hsr

/-- **The derived default sources over a structural carrier keep a context's names without a
prime**: the requirement the invariant that no context the checker reaches has a name with a
prime takes of a model's sources (`PrimeFreeSources`), for the sources the frontend registers for
a model without an equational builtin.  Generic in the model; the frontend registers it as the
model's instance. -/
theorem derivedDefaultSourcesStructural_primeFree (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (ps : List (GLawfulProtocolRule Sig)) (heads : List Sig.FunSym)
    (hrules : registry.rules = defaultAttackerRules Sig axioms ++ ps)
    (hcheck : structuralCheck registry axioms ps heads = true) :
    PrimeFreeSources
      (derivedDefaultSourcesStructural registry axioms ps heads hrules hcheck) :=
  ⟨derivedDefaultSources_keepsUnprimed registry axioms ps heads hrules
    (argwiseAt_of_structural (structuralCheck_iff.mp hcheck).1) (structuralCheck_iff.mp hcheck).2⟩

end RegistrySources

end Tamalean.Core
