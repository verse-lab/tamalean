import Tamalean.Core.Search.SearchNames
import Tamalean.Core.Search.Invariant.NamesOnly

/-!
# The search's moves write names only where the context does

The contexts the checker reaches (`Reached`) follow only the reductions whose data write names
only as concrete terms (`Reduction.dataNamesOnly`): the bindings of an instance and the target
of a rewriting.  This module shows that every move the search takes meets that condition at a
context that writes names only and applies no destructor, over a structural carrier
(`dno_of_mem_acceptedMoves`), so that the leaves the search reaches are contexts the checker
reaches (`SearchReachable.reached`, which takes this as `SearchNamesOnly`).  It is
`SearchNames.lean` for concrete terms in place of names with a prime, and reuses its lemmas that
read neither.  The search builds its data from the context: the saturation binds a guard's
variables to parts of the context's observations and facts, after its definitions too
(`dno_of_saturationMove?`), and the rewriting of a term into its normal form proposes nothing on
a context without destructors over a structural carrier (`normalizationMove?_eq_none`).  Every
other generator supplies no data of its own, as `AttackerMoves.lean` and `FormulaMoves.lean` show
of destructors, tier by tier.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace SearchNames

open FormulaMoves AttackerMoves QuietWalk

/-! ## The saturation's bindings -/

/-- The resolution of an action that writes names only writes names only, under definitions that
write names only. -/
theorem resolveAct_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsNamesOnly defs) (n : Nat) {A : GActionPattern Sig}
    (hA : A.namesOnly = true) : (resolveAct defs n A).namesOnly = true := by
  cases A with
  | Fresh a | K a | KU a => exact hdefs.resolveN n a hA
  | ProtoAction x as =>
      simp only [resolveAct, GActionPattern.namesOnly_ProtoAction, List.all_eq_true,
        List.mem_map] at hA ⊢
      rintro _ ⟨a, ha, rfl⟩
      exact hdefs.resolveN n a (hA a ha)

/-- **What a guard can match writes names only**, where the context and its definitions do: an
observation of the context, the same after the definitions, and the `KU` or `K` of a fact in a
state. -/
theorem reuseObs_namesOnly {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hrc : NamesOnly (readCtx rc)) (hdefs : DefsNamesOnly defs)
    {o : GActionPattern Sig × TimeMetaId × ObsSrc Sig × Bool} (h : o ∈ reuseObs rc defs n) :
    o.1.namesOnly = true := by
  unfold reuseObs at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨A, s⟩, hAs, ho⟩ := List.mem_flatMap.mp h
    have hA : A.namesOnly = true := by
      obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hAs
      split at hcs
      · cases hcs; exact hrc _ hc
      · cases hcs
    dsimp only at ho
    split at ho
    · rw [List.mem_singleton.mp ho]; exact hA
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact hA
      · exact resolveAct_namesOnly hdefs n hA
  · obtain ⟨⟨F, s⟩, hFs, ho⟩ := List.mem_flatMap.mp h
    have hF : F.namesOnly = true := by
      obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hFs
      split at hcs
      · cases hcs; exact hrc _ hc
      · cases hcs
    dsimp only at ho
    split at ho
    · split at ho
      · cases ho
      · rw [List.mem_singleton.mp ho]; exact hF
    · split at ho
      · cases ho
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl <;> exact hF
    · cases ho

/-- **The matching of action guards binds patterns that write names only**, from bindings that
do, against observations that do and are matched syntactically only. -/
theorem findGuardMatch_namesOnly {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × ObsSrc Sig ×
      Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → List (ObsSrc Sig) → Option α}
    {a : α} (hobs : ∀ o ∈ obs, o.1.namesOnly = true ∧ o.2.2.2 = none) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)) (virt : List (ObsSrc Sig)),
      σ.NamesOnly → findGuardMatch obs modE same p gs σ ρ virt = some a →
      ∃ σ' ρ' virt', p σ' ρ' virt' = some a ∧ σ'.NamesOnly
  | [], σ, ρ, virt, hσ, h => ⟨σ, ρ, virt, by simpa [findGuardMatch] using h, hσ⟩
  | (G, i) :: gs, σ, ρ, virt, hσ, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, src, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hA, hAn⟩ := hobs _ hmem
      dsimp only at hA hAn h
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ₁, hσ₁, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_namesOnly hobs gs _ _ _ (matchActionPat_namesOnlyB hσ₁ hA hσ) hσ'
        · subst hAn
          simp at h

/-- **The matching of equation guards binds patterns that write names only**, syntactically, from
bindings that do, for equations and definitions that do: it matches a side against the other's
value, as it stands or after the definitions. -/
theorem matchEqGuards_namesOnly {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)}
    {defs : List (TermMetaId × Sig.GTermPattern)} (hdefs : DefsNamesOnly defs) {n : Nat}
    {xs : List TermMetaId} {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      σ.NamesOnly → (∀ a ∈ es, a.toTrace.namesOnly = true) →
      ∀ σ' ρ', (σ', ρ') ∈ matchEqGuards T acs false defs n xs is capped es σ ρ →
        σ'.NamesOnly
  | [], σ, ρ, hσ, _, σ', ρ', h => by
      simp only [matchEqGuards, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hσ
  | .mEq s t :: es, σ, ρ, hσ, hes, σ', ρ', h => by
      have hst := hes _ List.mem_cons_self
      simp only [FormulaAtom.toTrace, TraceFormula.namesOnly, Bool.and_eq_true] at hst
      have hes' : ∀ a ∈ es, a.toTrace.namesOnly = true :=
        fun a ha => hes a (List.mem_cons_of_mem _ ha)
      have hq : ∀ (fixed : Sig.GTermPattern), fixed.namesOnly = true →
          (fixed.subst σ.toSubst).namesOnly = true ∧
            (resolveN defs n (fixed.subst σ.toSubst)).namesOnly = true := fun fixed hf =>
        ⟨GTermPattern.namesOnly_subst hσ.toSubst _ hf,
          hdefs.resolveN n _ (GTermPattern.namesOnly_subst hσ.toSubst _ hf)⟩
      simp only [matchEqGuards] at h
      split at h
      · exact matchEqGuards_namesOnly hdefs es σ ρ hσ hes' σ' ρ' h
      · split at h
        · cases h
        · obtain ⟨σ₁, hσ₁, h⟩ := List.mem_flatMap.mp h
          refine matchEqGuards_namesOnly hdefs es σ₁ ρ ?_ hes' σ' ρ' h
          simp only [Bool.not_false, ↓reduceIte, List.append_nil, List.mem_eraseDups,
            List.mem_append, Option.mem_toList] at hσ₁
          split at hσ₁
          · rcases hσ₁ with hσ₁ | hσ₁
            · exact matchTermPat_namesOnly hσ₁ (hq t hst.2).1 hσ
            · exact matchTermPat_namesOnly hσ₁ (hq t hst.2).2 hσ
          · rcases hσ₁ with hσ₁ | hσ₁
            · exact matchTermPat_namesOnly hσ₁ (hq s hst.1).1 hσ
            · exact matchTermPat_namesOnly hσ₁ (hq s hst.1).2 hσ
  | .tEq i j :: es, σ, ρ, hσ, hes, σ', ρ', h => by
      have hes' : ∀ a ∈ es, a.toTrace.namesOnly = true :=
        fun a ha => hes a (List.mem_cons_of_mem _ ha)
      simp only [matchEqGuards] at h
      split at h
      · exact matchEqGuards_namesOnly hdefs es σ ρ hσ hes' σ' ρ' h
      · split at h
        · exact matchEqGuards_namesOnly hdefs es σ _ hσ hes' σ' ρ' h
        · split at h
          · exact matchEqGuards_namesOnly hdefs es σ _ hσ hes' σ' ρ' h
          · cases h
  | .action _ _ :: es, σ, ρ, hσ, hes, σ', ρ', h
  | .tLt _ _ :: es, σ, ρ, hσ, hes, σ', ρ', h => by
      simp only [matchEqGuards] at h
      exact matchEqGuards_namesOnly hdefs es σ ρ hσ
        (fun a ha => hes a (List.mem_cons_of_mem _ ha)) σ' ρ' h

/-- **The equation guards of a guarded universal write names only** where the formula does: they
are negated equations among the disjuncts of its body. -/
theorem guardedOf_eqs_namesOnly {φ : NNFFormula Sig} {g : Guarded Sig}
    (h : guardedOf φ = some g) (hφ : φ.namesOnly = true) :
    ∀ a ∈ g.eqs, a.toTrace.namesOnly = true := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : body.namesOnly = true := by
    have : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [this]
    exact namesOnly_peelAllAux φ [] [] hφ
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    have := namesOnly_of_mem_disjuncts body hbody d (mem_disjuncts_of_split (.inl hd))
    rwa [negEqAtom?_some hda] at this
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    have := namesOnly_of_mem_disjuncts body hbody d (mem_disjuncts_of_split (.inr hd))
    rwa [negEqAtom?_some hda] at this

/-! ## The other generators -/

/-- A reduction other than an instance and a rewriting supplies no data of its own. -/
theorem dno_of_ne {r : Reduction Sig} (hi : ∀ φ σ ρ, r ≠ .instantiate φ σ ρ)
    (hn : ∀ p q, r ≠ .normalize p q) : r.dataNamesOnly = true := by
  cases r <;> first | rfl | exact absurd rfl (hi _ _ _) | exact absurd rfl (hn _ _)

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dno_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataNamesOnly = true)
    (h : r ∈ l.filterMap f) : r.dataNamesOnly = true := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- The substitution supplies no data of its own. -/
theorem dno_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataNamesOnly = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · split at hx
    · cases hx
    · cases hx; rfl
  · cases hx

/-- The rewriting the search takes supplies no data, on a context without destructors over a
structural carrier: it takes none there (`normalizationMove?_eq_none`). -/
theorem dno_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hd : NoDestructor ctx)
    (h : normalizationMove? registry ctx memo next = some m) : m.1.dataNamesOnly = true := by
  rw [normalizationMove?_eq_none hT hd] at h
  cases h

/-- The collisions supply no data of their own. -/
theorem dno_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    r.dataNamesOnly = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
      · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · unfold chainUniqueMoves at h
    exact dno_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl) h
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp (mem_of_mem_dedupFirstAux hx)
      dsimp only at hx
      obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
      obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dno_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataNamesOnly = true := by
  have hfm : ∀ {α : Type} {f : α → Option (Reduction Sig)} {l : List α},
      (∀ a r, f a = some r → ∀ φ σ ρ, r ≠ .instantiate φ σ ρ) →
      (∀ a r, f a = some r → ∀ p q, r ≠ .normalize p q) →
      r ∈ l.filterMap f → r.dataNamesOnly = true := fun hi hn h => by
    obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
    exact dno_of_ne (hi a r ha) (hn a r ha)
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)
  · unfold mergeLogMoves at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact dno_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals rfl) h
  · unfold orderLogMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    exact dno_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · rcases List.mem_append.mp h with h | h <;> exact dno_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
theorem dno_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataNamesOnly = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dno_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dno_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals rfl) h

/-- **The instance the saturation proposes binds patterns that write names only, where the
context writes names only**, over a structural carrier: the guards are matched syntactically
against observations of the context, after its definitions too, and against the `KU` and `K` of
facts in its states, which write names only (`reuseObs_namesOnly`), from bindings of the guards'
free variables to their values under the definitions, which write names only
(`findGuardMatch_namesOnly`); the equation guards are matched against the value of their other
side, which writes names only (`matchEqGuards_namesOnly`, `guardedOf_eqs_namesOnly`).  The
logging of a `KU` and the sending of an `In` supply no data. -/
theorem dno_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataNamesOnly = true := by
  have hrc : NamesOnly (readCtx ctx) := hn.expand
  have hdefs := ctxDefs_namesOnly registry.theory hrc
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  have hg : guardedOf φ = some g := by
    obtain ⟨φ', -, hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hg'
  have hφ : φ.namesOnly = true := by
    obtain ⟨φ', hφ', hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', -, heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hrc _ (formula_mem_of_mem_formulaList hφ')
  dsimp only at h
  rw [hT] at h
  obtain ⟨σ', ρ', virt', hp, hσ'⟩ := findGuardMatch_namesOnly (fun o ho => by
      obtain ⟨⟨A₀, s, src, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      refine ⟨?_, by simp⟩
      show A₀.namesOnly = true
      exact reuseObs_namesOnly (rc := readCtx ctx) (o := (A₀, s, src, e)) hrc.expand hdefs
        (List.mem_filter.mp ho').1)
    _ _ _ _ (fun b hb => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      exact hdefs.resolveN _ _ rfl) h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  have hσ'' : σ''.NamesOnly := matchEqGuards_namesOnly hdefs g.eqs σ' ρ' hσ'
    (guardedOf_eqs_namesOnly hg hφ) σ'' ρ'' (by simpa using hm)
  split at hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr; rfl
      · cases hr
  · split at hr
    · cases hr
    · split at hr
      · cases hr; rfl
      · cases hr
  · simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
    obtain ⟨-, -, -, -, hr⟩ := hr
    cases hr
    simp only [Reduction.dataNamesOnly, List.all_eq_true]
    exact fun b hb => hσ'' b (List.mem_filter.mp hb).1

/-- The saturation step supplies data that write names only, where the context writes names
only, over a structural carrier: each of its two calls of the saturation move does. -/
theorem dno_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataNamesOnly = true := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact dno_of_saturationMove? hT hn h1
  | none =>
      rw [h1] at h
      exact dno_of_saturationMove? hT hn h

theorem dno_of_groupSolveMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataNamesOnly = true := by
  unfold groupSolveMove? at h
  obtain ⟨_, -, h⟩ := List.exists_of_findSome?_eq_some h
  dco_cases h

theorem dno_of_evaluationMove? {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry refs ctx next = some m) : m.1.dataNamesOnly = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataNamesOnly = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.dataNamesOnly = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry refs next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.dataNamesOnly = true := by
    intro rs
    induction rs with
    | nil => exact fun _ best hb => hb
    | cons r rs ih =>
        intro hrs best hb
        refine ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ fun b hb' => ?_
        have hr := hrs r List.mem_cons_self
        dsimp only at hb'
        split at hb'
        · split at hb'
          · split at hb'
            · cases hb'; exact hr
            · exact hb b hb'
          · cases hb'; exact hr
        · exact hb b hb'
  refine key _ (fun r hr => ?_) none (fun _ h => by cases h) m h
  unfold evaluationMoves at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact dno_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

theorem dno_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataNamesOnly = true := by
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp h with h | h <;>
      (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h; rw [List.mem_singleton.mp h]; rfl)

theorem dno_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataNamesOnly = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dno_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataNamesOnly = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dno_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataNamesOnly = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dno_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataNamesOnly = true := by
  unfold chainMoves at h
  exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dno_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : r.dataNamesOnly = true := by
  unfold formulaMoves at h
  refine dno_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dno_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataNamesOnly = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab =
      some r → r.dataNamesOnly = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dno_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dno_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem dno_of_mem_rewriteFactMoves {ctx : Ctx Sig} {renames : Bool}
    {ρ : List (TermMetaId × TermMetaId)} {explained : List (GFactPattern Sig)} {r : Reduction Sig}
    (h : r ∈ rewriteFactMoves ctx renames ρ explained) : r.dataNamesOnly = true := by
  unfold rewriteFactMoves at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
  split at h
  · cases h
  · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dno_premiseMove {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId} :
    (premiseMove refs ctx F s).dataNamesOnly = true := by
  unfold premiseMove
  split
  · rfl
  · split <;> rfl

theorem dno_of_mem_producerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true := by
  unfold producerMoves at h
  dsimp only at h
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
  exact dno_premiseMove

theorem dno_of_mem_chaseMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry refs D ctx memo next) : r.dataNamesOnly = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.dataNamesOnly = true :=
    fun _ hx => dno_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.dataNamesOnly = true :=
    fun _ hx => dno_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.dataNamesOnly = true := by
    intro x hx
    have hx := (List.mem_filter.mp (mem_of_partition hdg hx)).1
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dno_of_mem_rewriteFactMoves hx
    · exact dno_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dno_of_mem_falsumMoves h
  · exact dno_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dno_of_mem_lastResortMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ lastResortMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true := by
  unfold lastResortMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dno_of_mem_completionMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry refs ctx memo) :
    r.dataNamesOnly = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dno_of_mem_filterMap (fun _ _ h => by dco_cases h) h

/-- The split before a `KU` is chased supplies no data of its own: it splits a term of the
context on its variants where it stands (`variants t t`). -/
theorem dno_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) :
    r.dataNamesOnly = true := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals (try cases h)
  all_goals rfl

theorem dno_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry refs D ctx memo next bounded backstops) :
    r.dataNamesOnly = true := by
  unfold rawAttackerMoves at h
  refine dno_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry refs D ctx F s = some r →
      r.dataNamesOnly = true := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; exact dno_premiseMove
    · cases h
  have hlog : ∀ t s r, tableKuLog? registry D next ctx t s = some (some r) →
      r.dataNamesOnly = true := by
    intro t s r h
    unfold tableKuLog? at h
    dco_cases h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry refs D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact dno_of_kuSplit? hk
          | none =>
              rw [hk] at h
              dsimp only at h
              cases ht : tableKuLog? registry D next ctx t s with
              | none => rw [ht] at h; cases h; exact hraw _ _ _ hr
              | some o =>
                  rw [ht] at h
                  cases o with
                  | none => cases h
                  | some r'' => cases h; exact hlog _ _ _ ht
      | _ => cases h; exact hraw _ _ _ hr

theorem dno_of_mem_supplyMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves registry refs ctx) : r.dataNamesOnly = true := by
  rcases mem_supplyMoves h with ⟨s, l, rfl⟩ | ⟨F, s, rfl⟩
  · rfl
  · exact dno_premiseMove

theorem dno_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesOnly ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry refs D ctx memo next accept) :
    m.1.dataNamesOnly = true := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataNamesOnly = true) →
      m ∈ rs.filterMap accept → m.1.dataNamesOnly = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dno_of_saturationStep? hT hn hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · split at h
              · refine key _ (fun _ hr => ?_) h
                rcases mem_provenanceMoves hr with ⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩ <;> rfl
              · refine key _ (fun _ hr => ?_) h
                rcases mem_explainMoves hr with
                  ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
                · rfl
                · exact dno_premiseMove
                · rfl
                · rfl
            · refine key _ (fun _ hr => ?_) h
              obtain ⟨_, _, rfl⟩ := mem_actionMoves hr
              rfl
          · exact key _ (fun _ hr => dno_of_mem_supplyMoves hr) h
        · exact key _ (fun _ hr => dno_of_mem_rawAttackerMoves hr) h
      · exact key _ (fun _ hr => dno_of_mem_lastResortMoves hr) h
    · exact key _ (fun _ hr => dno_of_mem_producerMoves (List.mem_filter.mp hr).1) h
  · exact key _ (fun _ hr => dno_of_mem_chainMoves hr) h

theorem dno_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} (hT : registry.theory.constructorStructural = true)
    (hn : NamesOnly ctx)
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry refs D ctx memo next accept) :
    m.1.dataNamesOnly = true := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataNamesOnly = true) →
      m ∈ rs.filterMap accept → m.1.dataNamesOnly = true := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · split at h
      · exact dno_of_mem_backstopMoves hT hn ha h
      · exact key _ (fun _ hr => dno_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => dno_of_mem_lastResortMoves hr) h
  · exact key _ (fun _ hr => dno_of_mem_producerMoves (List.mem_filter.mp hr).1) h

/-- **Every move `rankedMoves` offers supplies data that write names only, where the context
writes names only**, on a context without destructors, over a structural carrier: the instances
the saturation proposes bind parts of the context (`dno_of_saturationStep?`), the rewriting
proposes nothing there (`normalizationMove?_eq_none`), and the other generators supply no data of
their own. -/
theorem dno_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ rankedMoves registry refs D ctx memo next) : m.1.dataNamesOnly = true := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataNamesOnly = true) →
      m ∈ rs.filterMap (searchAccept registry refs D next ctx) →
      m.1.dataNamesOnly = true :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dno_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact dno_of_normalizationMove? hT hd hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dno_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dno_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dno_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact dno_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact dno_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact dno_of_saturationStep? hT hn hr
  have hchase := hacc (chaseMoves registry refs D ctx memo next)
    fun _ hr => dno_of_mem_chaseMoves hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [List.mem_singleton.mp h]
      exact dno_of_groupSolveMove? hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [List.mem_singleton.mp h]
        exact dno_of_evaluationMove? hm'
      split at h
      · split at h
        · split at h
          · exact dno_of_mem_deferredMoves hT hn (fun _ _ h => searchAccept_fst h) h
          · exact hacc _ (fun _ hr => dno_of_mem_rawAttackerMoves hr) h
        · exact hacc _ (fun _ hr => dno_of_mem_completionMoves hr) h
      · exact hacc _ (fun _ hr => dno_of_mem_lastResortMoves hr) h
    · exact hacc _ (fun _ hr => dno_of_mem_variantEquationMoves hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => dno_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => dno_of_mem_splitAtomsMoves hr) h
    · exact hchase h

/-- **Every move the search takes supplies data that write names only, where the context writes
names only**, on a context without destructors, over a structural carrier: `acceptedMoves` keeps
moves of `rankedMoves` (`dno_of_mem_rankedMoves`). -/
theorem dno_of_mem_acceptedMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hT : registry.theory.constructorStructural = true) (hn : NamesOnly ctx)
    (hd : NoDestructor ctx)
    (h : m ∈ acceptedMoves registry refs D ctx memo next) : m.1.dataNamesOnly = true :=
  dno_of_mem_rankedMoves hT hn hd (List.mem_filter.mp h).1

end SearchNames

end Tamalean.Core.Refutation.Search
