module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Laws
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Match
public import Tamalean.Metatheory.Theory.VariantsSound
public import Tamalean.Engine.Theory.SymbolNormalizerVariants

/-!
# The laws of a table's variants at the root

The tables of variants of a table's rules at the root (`SymbolNormalizer.variants`) have the laws a
rewrite theory records them with (`RTheory.variants`), for every table with its laws
(`LawfulSymbolNormalizer`):

* the covering law in every closed set of normal forms (`variants_coverIn`): on normal arguments
  the first rule that matches gives the result, a normal form by the rule's law
  (`RootLaws.normal`), at the values of the match, subterms of the arguments; where none matches
  the application is a normal form;
* the rewriting law (`variants_rewrites`): the normal forms of a rule's argument patterns, those
  that are applications normal at their roots, are the patterns at normal values, since below
  their roots only symbols normalization leaves alone occur; so the rule matches, the first rule
  that matches rewrites, and its two sides are apart (`apart_sound`);
* only the theory's symbols (`variants_inTheory`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.SymbolNormalizer (apart apartList keptPat keptPatList keptBelow isApp
  firingRules ruleOk rootRewritable ruleVariant argMetas keepVariant rootTable rootTable?)

variable {TSig : GTermSignature}

/-! ## Apart patterns -/

/-- A value of a metavariable of a pattern is no larger than the instance. -/
theorem sizeOf_le_eval (σ : TermValuation TSig) (p : GTermPattern TSig) :
    ∀ x ∈ p.metas, sizeOf (σ x) ≤ sizeOf (p.eval σ) := by
  induction p using GTermPattern.inductionOn with
  | metaVar y => intro x hx; simp at hx; subst hx; exact Nat.le_refl _
  | fresh n => intro x hx; simp at hx
  | const s => intro x hx; simp at hx
  | func g ps ih =>
      intro x hx
      rw [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      have h1 := ih q hq x hxq
      have h2 := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (GTerm.eval · σ)) hq)
      rw [GTermPattern.eval_func, GTerm.func.sizeOf_spec]
      omega

/-- A value of a metavariable of an application is smaller than the instance. -/
theorem sizeOf_lt_eval_func (σ : TermValuation TSig) (g : TSig.FunSym)
    (qs : List (GTermPattern TSig))
    {x : TermMetaId} (hx : x ∈ (GTermPattern.func g qs).metas) :
    sizeOf (σ x) < sizeOf ((GTermPattern.func g qs).eval σ) := by
  rw [GTermPattern.metas_func, List.mem_flatMap] at hx
  obtain ⟨q, hq, hxq⟩ := hx
  have h1 := sizeOf_le_eval σ q x hxq
  have h2 := List.sizeOf_lt_of_mem (List.mem_map_of_mem (f := (GTerm.eval · σ)) hq)
  rw [GTermPattern.eval_func, GTerm.func.sizeOf_spec]
  omega

/-- **Apart patterns have no common instance** (`SymbolNormalizer.apart`). -/
theorem apart_sound (σ : TermValuation TSig) :
    ∀ (p q : GTermPattern TSig), apart p q = true → p.eval σ ≠ q.eval σ := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x =>
      intro q h
      match q, h with
      | .func g qs, h =>
          have hx : x ∈ (GTermPattern.func g qs).metas := by simpa [apart] using h
          exact fun he => by
            have := sizeOf_lt_eval_func σ g qs hx
            rw [GTermPattern.eval_metaVar] at he
            rw [he] at this
            exact Nat.lt_irrefl _ this
      | .metaVar _, h => simp [apart] at h
      | .fresh _, h => simp [apart] at h
      | .const _, h => simp [apart] at h
  | fresh n =>
      intro q h
      match q, h with
      | .fresh m, h => simpa [apart] using h
      | .const _, _ => simp
      | .func _ _, _ => simp
      | .metaVar _, h => simp [apart] at h
  | const s =>
      intro q h
      match q, h with
      | .const t, h => simpa [apart] using h
      | .fresh _, _ => simp
      | .func _ _, _ => simp
      | .metaVar _, h => simp [apart] at h
  | func f ps ih =>
      intro q h
      match q, h with
      | .metaVar x, h =>
          have hx : x ∈ (GTermPattern.func f ps).metas := by simpa [apart] using h
          exact fun he => by
            have := sizeOf_lt_eval_func σ f ps hx
            rw [GTermPattern.eval_metaVar] at he
            rw [← he] at this
            exact Nat.lt_irrefl _ this
      | .fresh _, _ => simp
      | .const _, _ => simp
      | .func g qs, h =>
          simp only [apart, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
            decide_eq_false_iff_not] at h
          rw [GTermPattern.eval_func, GTermPattern.eval_func]
          intro he
          obtain ⟨hfg, hargs⟩ := GTerm.func.inj he
          rcases h with h | h
          · exact h hfg
          · exact apartList_sound ps ih qs h hargs
where
  apartList_sound : ∀ (ps : List (GTermPattern TSig)),
      (∀ p ∈ ps, ∀ q, apart p q = true → p.eval σ ≠ q.eval σ) →
      ∀ qs, apartList ps qs = true → ps.map (GTerm.eval · σ) ≠ qs.map (GTerm.eval · σ)
    | [], _, [], h => by simp [apartList] at h
    | [], _, _ :: _, _ => by simp
    | _ :: _, _, [], _ => by simp
    | p :: ps, ih, q :: qs, h => by
        simp only [apartList, Bool.or_eq_true] at h
        simp only [List.map_cons, ne_eq, List.cons.injEq, not_and]
        intro hpq
        rcases h with h | h
        · exact absurd hpq (ih p (by simp) q h)
        · exact apartList_sound ps (fun p' hp' => ih p' (by simp [hp'])) qs h

/-! ## Patterns of symbols normalization leaves alone -/

section Kept

variable {P : SymbolNormalizer TSig}

theorem keptPatList_iff : ∀ {qs : List (GTermPattern TSig)},
    keptPatList P qs = true ↔ ∀ q ∈ qs, keptPat P q = true
  | [] => by simp [keptPatList]
  | q :: qs => by
      simp only [keptPatList, Bool.and_eq_true, keptPatList_iff, List.mem_cons, forall_eq_or_imp]

/-- At a kept symbol or one outside the theory, `top` is the application. -/
theorem top_of_kept_or_opaque {g : TSig.FunSym} (h : (P.keepsArgs g || P.isOpaque g) = true)
    (args : List (GTerm TSig)) : P.top g args = .func g args := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨⟨g', k⟩, hm, he⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨rfl, hk⟩ := he
    cases k <;> simp at hk
    exact top_kept (lookup_of_mem hm) args
  · exact top_of_isOpaque h args

/-- **A pattern of symbols normalization leaves alone normalizes as its values do.** -/
theorem norm_eval_keptPat (σ : TermValuation TSig) :
    ∀ q : GTermPattern TSig, keptPat P q = true →
      norm P.top (q.eval σ) = q.eval fun m => norm P.top (σ m) := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar x => intro _; rfl
  | fresh n => intro _; rfl
  | const s => intro _; rfl
  | func g qs ih =>
      intro h
      simp only [keptPat, Bool.and_eq_true] at h
      rw [GTermPattern.eval_func, norm_func, GTermPattern.eval_func, List.map_map,
        top_of_kept_or_opaque h.1]
      congr 1
      exact List.map_congr_left fun r hr => ih r hr (keptPatList_iff.mp h.2 r hr)

end Kept

/-! ## Rules and their matches -/

/-- A rule list rewrites a term one of whose rules matches. -/
theorem rewriteBy_isSome {t : GTerm TSig} :
    ∀ {rs : List (GTermPattern TSig × GTermPattern TSig)},
      (∃ e ∈ rs, (matchPat e.1 t []).isSome) →
      (rewriteBy t rs).isSome
  | [], ⟨_, he, _⟩ => by cases he
  | (l, r) :: rs, ⟨e, he, hm⟩ => by
      simp only [rewriteBy]
      cases hl : matchPat l t [] with
      | some b => rfl
      | none =>
          rcases List.mem_cons.mp he with rfl | he
          · simp [hl] at hm
          · exact rewriteBy_isSome ⟨e, he, hm⟩

/-- A rule whose left side matches an application of `f` to `n` arguments, and is an
application, can rewrite it (`firingRules`). -/
theorem mem_firingRules {f : TSig.FunSym} {args : List (GTerm TSig)}
    {rs : List (GTermPattern TSig × GTermPattern TSig)}
    {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ rs) {b : Binding TSig} (hm : matchPat e.1 (.func f args) [] = some b)
    (happ : isApp e.1 = true) :
    e ∈ firingRules f args.length rs ∧
      ∃ ps, e.1 = .func f ps ∧ ps.map (GTerm.eval · b.val) = args := by
  obtain ⟨-, -, hev⟩ := matchPat_sound _ _ [] b hm
  match e, happ, hev, he with
  | (.func g ps, r), _, hev, he =>
      rw [GTermPattern.eval_func] at hev
      obtain ⟨rfl, hargs⟩ := GTerm.func.inj hev
      refine ⟨List.mem_filter.mpr ⟨he, ?_⟩, ps, rfl, hargs⟩
      simp [← hargs]

theorem getD_of_lt {α : Type} {l : List α} {i : Nat} (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The arguments `?0, …, ?n-1` at the values of the arguments are the arguments. -/
theorem argMetas_eval (args : List (GTerm TSig)) :
    (argMetas (TSig := TSig) args.length).map (GTerm.eval · fun m => args.getD m.val (.const "")) =
      args := by
  apply List.ext_getElem (by simp [argMetas])
  intro i h₁ h₂
  simp [argMetas, List.getElem?_eq_getElem h₂]

theorem metas_argMetas {n : Nat} {m : TermMetaId} :
    m ∈ (argMetas (TSig := TSig) n).flatMap GTerm.metas → m.val < n := by
  intro hm
  obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  simp only [GTerm.metas, List.mem_singleton] at hmq
  subst hmq
  simpa using hi

/-! ## The laws -/

variable {P : SymbolNormalizer TSig} {E rules : Equations TSig}
  (h : LawfulSymbolNormalizer P E rules) (ht : TopCanon P.top)

/-- What a table of `SymbolNormalizer.variants` is: the table of a symbol's rules at the root, at
its declared arity, which passes the checks. -/
theorem mem_variants {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    ∃ f rs, P.lookup f = some (.root (.rules rs)) ∧ V = rootTable P f (TSig.funArity f) rs ∧
      rs.all (fun e => isApp e.1) = true ∧
      (firingRules f (TSig.funArity f) rs).all (ruleOk P) = true ∧
      V.inTheory P.isOpaque = true := by
  obtain ⟨⟨f, k⟩, hm, hk⟩ := List.mem_filterMap.mp hV
  match k, hk with
  | .root (.rules rs), hk =>
      simp only [rootTable?] at hk
      split at hk
      · rename_i hc
        cases hk
        simp only [Bool.and_eq_true] at hc
        exact ⟨f, rs, lookup_of_mem hm, rfl, hc.1.1, hc.1.2, hc.2⟩
      · cases hk

/-- Every metavariable of a rule's case is one of the rule's left side. -/
theorem metas_ruleVariant {e : GTermPattern TSig × GTermPattern TSig} {f : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (hps : e.1 = .func f ps)
    (hr : e.2.metas.all (e.1.metas.contains ·) = true) {m : TermMetaId}
    (hm : m ∈ (ruleVariant P e).metas) : m ∈ e.1.metas := by
  obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hm
  have hrv : ruleVariant P e =
        { args := ps, normal := ps.filter (rootRewritable P), result := e.2 } := by
    simp only [ruleVariant, hps]
  rw [hrv] at hp
  simp only [Variant.patterns, List.flatMap_nil, List.append_nil, List.mem_append,
    List.mem_filter, List.mem_singleton] at hp
  rcases hp with (hp | ⟨hp, -⟩) | rfl
  · rw [hps, GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨p, hp, hmp⟩
  · rw [hps, GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨p, hp, hmp⟩
  · simpa using List.all_eq_true.mp hr m hmp

include h ht in
/-- **The covering law** of a table of a symbol's rules at the root, in every closed set of normal
forms: the case of the first rule that matches, at the values of the match, or the case where
none does, at the arguments. -/
theorem variants_coverIn (inTh : TSig.FunSym → Bool) {V : SymbolVariants TSig}
    (hV : V ∈ SymbolNormalizer.variants P) : V.CoverIn (norm P.top) inTh := by
  obtain ⟨f, rs, hl, rfl, happ, hok, -⟩ := mem_variants hV
  intro Q hQ args hlen hargs
  have hnorm : ∀ a ∈ args, norm P.top a = a := fun a ha => hQ.normal a (hargs a ha)
  have hcanon : ∀ a ∈ args, Canon P.top a := fun a ha =>
    (isNormalized_iff_canon ht a).mp (hnorm a ha)
  have happ_norm : norm P.top (.func f args) = P.top f args := by
    rw [norm_func, (List.map_congr_left hnorm).trans (List.map_id _)]
  have htop : P.top f args = (rewriteBy (.func f args) rs).getD (.func f args) := top_root hl args
  simp only [rootTable] at hlen ⊢
  cases hr : rewriteBy (.func f args) rs with
  | some t =>
      -- the first rule that matches
      obtain ⟨e, he, b, hm, rfl⟩ := rewriteBy_some hr
      obtain ⟨hfire, ps, hps, hpsargs⟩ :=
        mem_firingRules he hm (List.all_eq_true.mp happ e he)
      rw [hlen] at hfire
      have hokE := List.all_eq_true.mp hok e hfire
      simp only [ruleOk, Bool.and_eq_true] at hokE
      have hcanon_t : Canon P.top (e.2.eval b.val) :=
        (h.symbols f _ hl).normal args _ hcanon (by simpa [RootForm.rewrite] using hr)
      have hrv : ruleVariant P e =
        { args := ps, normal := ps.filter (rootRewritable P), result := e.2 } := by
        simp only [ruleVariant, hps]
      have harg : ∀ p ∈ ps, p.eval b.val ∈ args := fun p hp =>
        hpsargs ▸ List.mem_map_of_mem hp
      refine ⟨ruleVariant P e, List.mem_append_left _ (List.mem_map_of_mem hfire), b.val, ?_,
        ?_⟩
      · -- the values are subterms of the arguments
        intro m hmem
        have hmeta := metas_ruleVariant hps hokE.1.1 hmem
        rw [hps, GTermPattern.metas_func] at hmeta
        obtain ⟨q, hq, hmq⟩ := List.mem_flatMap.mp hmeta
        exact hQ.sub _ _ (hargs _ (harg q hq)) (isSubterm_eval b.val q m hmq)
      · rw [hrv]
        refine ⟨?_, by simp, ?_, ?_⟩
        · rw [← hpsargs]
          exact List.map_congr_left fun p hp => hnorm _ (harg p hp)
        · intro p hp
          exact hnorm _ (harg p (List.mem_filter.mp hp).1)
        · show norm P.top (.func f args) = norm P.top (e.2.eval b.val)
          rw [happ_norm, htop, hr, Option.getD_some, canon_norm_eq hcanon_t]
  | none =>
      -- no rule matches: the application is a normal form
      have hfix : norm P.top (.func f args) = .func f args := by
        rw [happ_norm, htop, hr, Option.getD_none]
      have hev : (GTermPattern.func f (argMetas (TSig.funArity f))).eval
          (fun m => args.getD m.val (.const "")) = .func f args := by
        rw [GTermPattern.eval_func, ← hlen, argMetas_eval]
      refine ⟨keepVariant f (TSig.funArity f),
        List.mem_append_right _ (List.mem_singleton_self _),
        fun m => args.getD m.val (.const ""), ?_, ?_⟩
      · intro m hm
        have hlt : m.val < args.length := by
          obtain ⟨p, hp, hmp⟩ := List.mem_flatMap.mp hm
          simp only [keepVariant, Variant.patterns, List.flatMap_nil, List.append_nil,
            List.mem_append, List.mem_singleton] at hp
          rw [hlen]
          rcases hp with (hp | rfl) | rfl
          · exact metas_argMetas (List.mem_flatMap.mpr ⟨p, hp, hmp⟩)
          · rw [GTermPattern.metas_func] at hmp; exact metas_argMetas hmp
          · rw [GTermPattern.metas_func] at hmp; exact metas_argMetas hmp
        show Q (args.getD m.val _)
        rw [getD_of_lt _ hlt]
        exact hargs _ (List.getElem_mem hlt)
      · refine ⟨?_, by simp [keepVariant], ?_, ?_⟩
        · simp only [keepVariant]
          rw [← hlen]
          conv => rhs; rw [← argMetas_eval args]
          refine List.map_congr_left fun p hp => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          have hi' : i < args.length := List.mem_range.mp hi
          simp only [GTermPattern.eval_metaVar]
          rw [getD_of_lt _ hi']
          exact hnorm _ (List.getElem_mem hi')
        · intro p hp
          simp only [keepVariant, List.mem_singleton] at hp
          subst hp
          rw [hev, hfix]
        · show norm P.top (.func f args) = norm P.top ((GTermPattern.func f _).eval _)
          rw [hev]

include h ht in
/-- **The rewriting law** of a table of a symbol's rules at the root: the arguments of a rule's
case, normalized, are its patterns at normal values, so a rule matches, and the first one that
does rewrites the application to its right side, apart from its left. -/
theorem variants_rewrites {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    V.Rewrites (norm P.top) := by
  obtain ⟨f, rs, hl, rfl, happ, hok, -⟩ := mem_variants hV
  intro c hc hk σ hroot
  simp only [rootTable, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with ⟨e, he, rfl⟩ | rfl
  · obtain ⟨heR, hfF⟩ := List.mem_filter.mp he
    obtain ⟨ps, hps, hlen⟩ : ∃ ps, e.1 = .func f ps ∧ ps.length = TSig.funArity f := by
      match e, hfF with
      | (.func g ps, r), hfF =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hfF
          exact ⟨ps, by rw [hfF.1], hfF.2⟩
    have hokE := List.all_eq_true.mp hok e he
    simp only [ruleOk, Bool.and_eq_true, hps] at hokE
    have hrv : ruleVariant P e =
        { args := ps, normal := ps.filter (rootRewritable P), result := e.2 } := by
      simp only [ruleVariant, hps]
    rw [hrv] at hroot ⊢
    show norm P.top (.func f (ps.map fun p => norm P.top (p.eval σ))) ≠
      .func f (ps.map fun p => norm P.top (p.eval σ))
    simp only at hroot
    let σ' : TermValuation TSig := fun m => norm P.top (σ m)
    -- the normal forms of the argument patterns are the patterns at normal values
    have hargs : ps.map (fun p => norm P.top (p.eval σ)) = ps.map (GTerm.eval · σ') := by
      refine List.map_congr_left fun p hp => ?_
      match p, hp with
      | .metaVar _, _ => rfl
      | .fresh _, _ => rfl
      | .const _, _ => rfl
      | .func g qs, hp =>
          have hk := List.all_eq_true.mp hokE.2 _ hp
          simp only [keptBelow] at hk
          cases hg : P.keepsArgs g || P.isOpaque g with
          | true => exact norm_eval_keptPat σ _ (by simp [keptPat, hg, hk])
          | false =>
              have hr := hroot _ hp (List.mem_filter.mpr ⟨hp, by simp [rootRewritable, hg]⟩)
              simp only [Variant.RootNormal] at hr
              rw [hr, GTermPattern.eval_func]
              congr 1
              exact List.map_congr_left fun q hq =>
                norm_eval_keptPat σ q (keptPatList_iff.mp hk q hq)
    rw [hargs]
    have hnormargs : ∀ a ∈ ps.map (GTerm.eval · σ'), norm P.top a = a := by
      rw [← hargs]
      intro a ha
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp ha
      exact norm_idempotent_of_topCanon ht _
    rw [norm_func, (List.map_congr_left hnormargs).trans (List.map_id _), top_root hl]
    have hinst : (GTerm.func f (ps.map (GTerm.eval · σ')) : GTerm TSig) = e.1.eval σ' := by
      rw [hps, GTermPattern.eval_func]
    obtain ⟨b, hb, -⟩ := matchPat_complete e.1 σ' [] (agrees_nil σ')
    have hsome : (rewriteBy (.func f (ps.map (GTerm.eval · σ'))) rs).isSome :=
      rewriteBy_isSome ⟨e, heR, by rw [hinst, hb]; rfl⟩
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hsome
    simp only [RootForm.rewrite]
    rw [ht', Option.getD_some]
    obtain ⟨e', he', b', hm', rfl⟩ := rewriteBy_some ht'
    obtain ⟨hfire', -, -, -⟩ := mem_firingRules he' hm' (List.all_eq_true.mp happ e' he')
    rw [List.length_map, hlen] at hfire'
    have hok' := List.all_eq_true.mp hok e' hfire'
    simp only [ruleOk, Bool.and_eq_true] at hok'
    have hev := (matchPat_sound _ _ [] b' hm').2.2
    intro heq
    exact apart_sound b'.val e'.1 e'.2 hok'.1.2 (hev.trans heq.symm)
  · simp [Variant.keepsApplication, keepVariant, rootTable] at hk

include h ht in
/-- **The laws a rewrite theory records its tables with** (`RTheory.variants`), for the tables of
`SymbolNormalizer.variants`. -/
theorem variants_sound {V : SymbolVariants TSig} (hV : V ∈ SymbolNormalizer.variants P) :
    V.Cover (norm P.top) ∧ V.CoverIn (norm P.top) (fun f => !P.isOpaque f) ∧
      V.inTheory P.isOpaque = true ∧ V.Rewrites (norm P.top) :=
  ⟨(variants_coverIn h ht (fun f => !P.isOpaque f) hV).cover
      (SymbolVariants.normalClosed_of_topCanon ht _),
    variants_coverIn h ht _ hV, (mem_variants hV).choose_spec.choose_spec.2.2.2.2,
    variants_rewrites h ht hV⟩

end Tamalean.Metatheory.Theories.SymbolNormalizer
