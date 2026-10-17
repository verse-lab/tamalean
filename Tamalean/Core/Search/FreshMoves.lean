import Tamalean.Core.Search.OrderMoves

/-!
# The collision of a fresh name two steps take

The solved check fails a leaf where steps of two classes take one fresh name
(`PremiseFailure.freshTwice n s t`, `s ≠ t`).  The search identifies the two steps by
`freshUnique` (`collisionMoves`, from `pendingFresh`), which the checker reads off the
consumption constraints whose pattern is the name (`sameNonce`, syntactic under a structural
carrier); a premise recorded under a metavariable that the definitions define as another the
search restates first (`splitEq`), which it takes where the case `?a ≠ ?b` closes
(`collisionCases_splitEq`).  So where the search has no move, the leaf
records the name at both slots, as it resolves (`frPremise_of_resolved`), and `freshUnique` would
add their equality, which it lacks (`collisionCases_freshUnique`); unless a premise is recorded
under a pattern the search does not restate (`UnrestatedFresh`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- Resolution is the substitution applied as often as there are definitions, where they have no
cycle. -/
theorem resolveN_eq_substIter_length {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (q : Sig.GTermPattern) :
    resolveN defs (defs.length + 1) q = substIter (defsSubst defs) defs.length q := by
  obtain ⟨j, he, hk⟩ := resolveN_eq_substIter_fixed hac q
  have hL := substIter_of_fixed (substIter_fixed hac q)
  rw [he, ← hk (max j defs.length) (Nat.le_max_left _ _),
    hL (max j defs.length) (Nat.le_max_right _ _)]

/-- **Resolving a metavariable resolves its definition**, where the definitions have no
cycle. -/
theorem resolveN_metaVar_step {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (a : TermMetaId) :
    resolveN defs (defs.length + 1) (.metaVar a) =
      resolveN defs (defs.length + 1) (defsSubst defs a) := by
  rw [resolveN_eq_substIter_length hac, resolveN_eq_substIter_length hac,
    ← substIter_of_fixed (substIter_fixed hac (.metaVar a)) (defs.length + 1) (Nat.le_succ _)]
  rfl

/-- **An eager collision the search takes is a move**: where no earlier tier offers one, the
collision tier offers the first it takes. -/
theorem rankedMoves_ne_nil_of_collision {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
    (hr : r ∈ collisionMoves registry ctx next D.eagerSubstitution)
    (hc : collisionCases registry refs D next ctx r (readCtx ctx) = some cs) :
    rankedMoves registry refs D ctx memo next ≠ [] := fun h => by
  rw [(rankedMoves_eq_nil h).1 r hr] at hc
  cases hc

/-- A constraint other than a node, in front of a context, is in front of its expansion. -/
theorem readCtx_cons {ctx : Ctx Sig} {c : Constraint Sig} (hn : c.isNode = false)
    (he : Constraint.expandOne c = [c]) : readCtx (c :: ctx) = c :: readCtx ctx := by
  simp only [readCtx, Ctx.expand, List.any_cons, hn, Bool.false_or]
  by_cases h : ctx.any Constraint.isNode = true <;> simp [h, List.flatMap_cons, he]

/-- A negated equation adds no definition. -/
theorem ctxDefs_cons_neg (T : GTheory Sig) (ctx : Ctx Sig) (a b : Sig.GTermPattern) :
    ctxDefs T (.formula (.atom false (.mEq a b)) :: ctx) = ctxDefs T ctx := by
  simp [ctxDefs, ctxEqPairs]

/-- **A negated equation whose sides the definitions make one closes a context** by
`openContra`. -/
theorem openContra_of_negEq {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern}
    (hc : Constraint.formula (.atom false (.mEq a b)) ∈ ctx)
    (hab : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) a =
      resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) b) :
    openContra registry ctx = true := by
  have hneq : (a, b) ∈ negEqs ctx := List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  unfold openContra
  simp only [openCandidates, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  refine ⟨.inr (List.ne_nil_of_mem hneq), ?_⟩
  unfold openContraWith
  simp only [Bool.or_eq_true, List.any_eq_true]
  exact .inr ⟨(a, b), hneq, by rw [hab]; simp [openEq]⟩

/-- **The restatement of a fresh premise along a renaming is a move the search takes**, at a
leaf the leaf test does not close: its case `?a ≠ ?b` closes, the definitions making the two one,
and its case `?a = ?b` restates the premise under `?b`, which the leaf lacks. -/
theorem collisionCases_splitEq {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {a b : TermMetaId} {u : TimeMetaId}
    (hopen : leafCloses registry ctx = false)
    (hab : a ≠ b) (hdef : defsSubst (ctxDefs registry.theory (readCtx ctx)) a = .metaVar b)
    (ha : Constraint.frPremise (.metaVar a) u ∈ readCtx ctx)
    (hb : Constraint.frPremise (.metaVar b) u ∉ readCtx ctx) :
    ∃ cases, collisionCases registry refs D next ctx (.splitEq a b) (readCtx ctx) =
      some cases := by
  have hres : resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar a) =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) (.metaVar b) := by
    rw [resolveN_metaVar_step (ctxDefs_acyclic _ _), hdef]
  -- the case `?a ≠ ?b` closes
  have hneg : ∀ X : Ctx Sig, (∀ c ∈ readCtx ctx, c ∈ X) →
      ctxDefs registry.theory X = ctxDefs registry.theory (readCtx ctx) →
      Constraint.formula (.atom false (.mEq (.metaVar a) (.metaVar b))) ∈ X →
      openContra registry X = true := fun X _ hX hc =>
    openContra_of_negEq hc (by rw [hX]; exact hres)
  have hcloses : leafCloses registry
      ([Constraint.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ++ ctx) = true := by
    refine leafCloses_of_openContra ?_
    rw [List.singleton_append, readCtx_cons rfl rfl]
    exact hneg _ (fun c hc => List.mem_cons_of_mem _ hc) (ctxDefs_cons_neg _ _ _ _)
      List.mem_cons_self
  have hc : checkReductionFrom registry refs next ctx (.splitEq a b) =
      some [next.case (Constraint.eqTerm (.metaVar a) (.metaVar b) ::
          ctx.expand.filterMap (copyWith a b)) ctx,
        next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx] := by
    simp [checkReductionFrom, checkSplitEqReduction, hab]
  -- each case progresses: the restated premise, and the negated equation the leaf lacks
  have hprog : ∀ c ∈ [next.case (Constraint.eqTerm (.metaVar a) (.metaVar b) ::
        ctx.expand.filterMap (copyWith a b)) ctx,
      next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx],
      progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rcases List.mem_cons.mp hcm with rfl | hcm
    · refine progresses_of_mem (k := Constraint.frPremise (.metaVar b) u) ?_ rfl hb
      refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, ha, ?_⟩)
      simp [copyWith, metaSubst1]
    · rw [List.mem_singleton.mp hcm]
      refine progresses_single rfl fun hin => ?_
      have := leafCloses_of_openContra (registry := registry) (ctx := ctx)
        (hneg _ (fun _ h => h) rfl hin)
      rw [hopen] at this
      cases this
  have hcl' : leafCloses registry
      (next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx).2 = true :=
    hcloses
  unfold collisionCases
  simp only [hc, hcl', prunedCasesR, checkReductionFromR, Option.map_some, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

/-- Two members of a list, that are two, are a pair of `slotPairs`, in one order or the other. -/
theorem mem_slotPairs_of_ne {x y : TimeMetaId} :
    ∀ {L : List TimeMetaId}, x ∈ L → y ∈ L → x ≠ y → (x, y) ∈ slotPairs L ∨ (y, x) ∈ slotPairs L
  | [], hx, _, _ => by cases hx
  | z :: L, hx, hy, hne => by
      rw [slotPairs, List.mem_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl (.inl (List.mem_map.mpr ⟨y,
          (List.mem_cons.mp hy).resolve_left fun h => hne h.symm, rfl⟩))
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inr (.inl (List.mem_map.mpr ⟨x, hx', rfl⟩))
      rcases mem_slotPairs_of_ne hx' hy' hne with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- **Two slots of two classes that consume one fresh name, as recorded, give a move**: the
checker's `freshUnique` adds the equality of every two of the slots that consume it, which the
leaf lacks for these two. -/
theorem collisionCases_freshUnique {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Sig.GTermPattern} {s t : TimeMetaId}
    (hfr : registry.frFromFreshB = true)
    (h₁ : Constraint.frPremise r s ∈ readCtx ctx) (h₂ : Constraint.frPremise r t ∈ readCtx ctx)
    (hst : s ≠ t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry refs D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  unfold collisionCases
  simp only [prunedCasesR, checkReductionFromR, checkReductionFrom, checkFreshUniqueReduction,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hE : (RegistryEvidence.ofChecks registry).frFromFresh = true := hfr
  generalize hL : List.filterMap _ ctx.expand = L
  have hsL : s ∈ L := hL ▸ List.mem_filterMap.mpr ⟨_, h₁, by simp [sameNonce]⟩
  have htL : t ∈ L := hL ▸ List.mem_filterMap.mpr ⟨_, h₂, by simp [sameNonce]⟩
  -- the pair of the two slots, in one order or the other
  obtain ⟨x, y, hxy, hxyp, hne⟩ : ∃ x y, (x, y) ∈ slotPairs L ∧
      ((x = s ∧ y = t) ∨ (x = t ∧ y = s)) ∧ x ≠ y := by
    rcases mem_slotPairs_of_ne hsL htL hst with h | h
    · exact ⟨s, t, h, .inl ⟨rfl, rfl⟩, hst⟩
    · exact ⟨t, s, h, .inr ⟨rfl, rfl⟩, fun h => hst h.symm⟩
  have hmem : (x, y) ∈ (slotPairs L).filter fun p => p.1 != p.2 :=
    List.mem_filter.mpr ⟨hxy, by simpa using hne⟩
  have hnil : ((slotPairs L).filter fun p => p.1 != p.2).isEmpty = false := by
    cases h : (slotPairs L).filter fun p => p.1 != p.2 with
    | nil => rw [h] at hmem; cases hmem
    | cons _ _ => rfl
  have hprog : ∀ c ∈ [next.case (((slotPairs L).filter fun p => p.1 != p.2).map
      fun p => Constraint.eqIdx p.1 p.2) ctx], progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rw [List.mem_singleton.mp hcm]
    refine progresses_of_mem (k := Constraint.eqIdx x y)
      (List.mem_map.mpr ⟨(x, y), hmem, rfl⟩) (isNode_eqIdx x y) fun hin => hcls ?_
    have := classRep_eq_of_eqIdx hin
    rcases hxyp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm
  simp only [hE, hnil, Bool.false_eq_true, ↓reduceIte, Option.map_some]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

/-- **The group of a fresh name the search finds pending**: two consumptions of one name, after
the definitions, at two slots the leaf does not equate as recorded, with every consumption of
it. -/
theorem mem_pendingFresh {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {p₁ p₂ : Sig.GTermPattern}
    {s t : TimeMetaId} (h₁ : Constraint.frPremise p₁ s ∈ readCtx ctx)
    (h₂ : Constraint.frPremise p₂ t ∈ readCtx ctx)
    (hr : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁ =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₂) (hst : s ≠ t)
    (hts : Constraint.formula (.atom true (.tEq s t)) ∉ readCtx ctx)
    (hts' : Constraint.formula (.atom true (.tEq t s)) ∉ readCtx ctx) :
    ∃ members, (resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁, members) ∈
        pendingFresh registry (readCtx ctx) ∧
      ∀ p u, Constraint.frPremise p u ∈ readCtx ctx →
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p =
        resolveN (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁ → (p, u) ∈ members := by
  have hf₁ : (p₁, s) ∈ frPremiseList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, h₁, rfl⟩
  have hf₂ : (p₂, t) ∈ frPremiseList (readCtx ctx) := List.mem_filterMap.mpr ⟨_, h₂, rfl⟩
  have hlen : ¬(frPremiseList (readCtx ctx)).length < 2 := by
    intro hl
    match hL : frPremiseList (readCtx ctx), hl with
    | [], _ => rw [hL] at hf₁; cases hf₁
    | [x], _ =>
        rw [hL, List.mem_singleton] at hf₁ hf₂
        exact hst (Prod.mk.inj (hf₁.trans hf₂.symm)).2
  unfold pendingFresh
  simp only [SolvedForm.readCtx_readCtx, hlen, ↓reduceIte]
  refine ⟨?members, ?hmem, ?hall⟩
  case hmem =>
    refine List.mem_filterMap.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨_, hf₁, rfl⟩, rfl⟩), ?_⟩
    dsimp only
    split
    · rfl
    · rename_i hc
      refine (hc (List.any_eq_true.mpr ⟨(p₁, s), List.mem_map.mpr ⟨(_, p₁, s),
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hf₁, rfl⟩, beq_iff_eq.mpr rfl⟩, rfl⟩,
        List.any_eq_true.mpr ⟨(p₂, t), List.mem_map.mpr ⟨(_, p₂, t),
          List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hf₂, rfl⟩, beq_iff_eq.mpr hr.symm⟩, rfl⟩,
          ?_⟩⟩)).elim
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq]
      refine ⟨⟨hst, Bool.eq_false_iff.mpr fun h => ?_⟩, Bool.eq_false_iff.mpr fun h => ?_⟩
      · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hts hx
        · cases h
      · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hts' hx
        · cases h
  case hall =>
    intro p u hp hpr
    exact List.mem_map.mpr ⟨(_, p, u), List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hp, rfl⟩, rfl⟩, by simp [hpr]⟩, rfl⟩

/-- **The collision moves of a pending fresh name**, under a structural carrier: its
`freshUnique`, and the restatement of each of its consumptions recorded under a metavariable
that the definitions define as another, where the leaf lacks it. -/
theorem mem_collisionMoves_of_pendingFresh {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {sub : Bool} (hs : registry.theory.constructorStructural = true)
    {r : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (r, members) ∈ pendingFresh registry (readCtx ctx)) :
    Reduction.freshUnique r ∈ collisionMoves registry ctx next sub ∧
      ∀ a b u, ((.metaVar a : Sig.GTermPattern), u) ∈ members →
        defsSubst (ctxDefs registry.theory (readCtx ctx)) a = .metaVar b → a ≠ b →
        Constraint.frPremise (.metaVar b) u ∉ readCtx ctx →
        Reduction.splitEq a b ∈ collisionMoves registry ctx next sub := by
  constructor
  · unfold collisionMoves
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩))))
    simp [hs]
  · intro a b u hm hb hab hnb
    unfold collisionMoves
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩))))
    simp only [hs, ↓reduceIte, List.mem_append, List.mem_map, List.mem_eraseDups,
      List.mem_filterMap]
    refine .inl ⟨(a, b), ⟨_, hm, ?_⟩, rfl⟩
    simpa [hb, hab] using hnb

/-- **A consumption of the fresh name `n` that the search does not restate**: a premise `Fr p`
the leaf records, `p` resolving to `n`, where `p` is not `n` and is no metavariable that the
leaf's definitions define as another metavariable (`splitEq` restates only along those). -/
def UnrestatedFresh (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Sig.GTermPattern) :
    Prop :=
  ∃ p u, Constraint.frPremise p u ∈ readCtx ctx ∧
    resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = n ∧ p ≠ n ∧
    ∀ a, p = .metaVar a → ∀ b, defsSubst (ctxDefs registry.theory (readCtx ctx)) a ≠ .metaVar b

/-- **Where the search has no move, a pending fresh name is recorded as it resolves**, at each
slot that consumes it: a consumption recorded under a metavariable the definitions define as
another is restated under that one (`splitEq`, which the search would take otherwise), down to
the name; unless one is recorded under a pattern the search does not restate. -/
theorem frPremise_of_resolved {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {l : OpenLeaf Sig}
    (hs : registry.theory.constructorStructural = true)
    (hopen : leafCloses registry l.ctx = false)
    (hm : rankedMoves registry refs D l.ctx l.memo l.next = [])
    {n : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (n, members) ∈ pendingFresh registry (readCtx l.ctx))
    (hmem : ∀ p u, Constraint.frPremise p u ∈ readCtx l.ctx →
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n → (p, u) ∈ members)
    (hun : ¬UnrestatedFresh registry l.ctx n) :
    ∀ (k : Nat) (p : Sig.GTermPattern) (u : TimeMetaId),
      Constraint.frPremise p u ∈ readCtx l.ctx →
      resolveN (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p = n →
      substIter (defsSubst (ctxDefs registry.theory (readCtx l.ctx))) k p = n →
      Constraint.frPremise n u ∈ readCtx l.ctx := by
  intro k
  induction k with
  | zero =>
      intro p u hfp _ hk
      rw [← hk]
      exact hfp
  | succ k ih =>
      intro p u hfp hres hk
      by_cases hpn : p = n
      · rw [← hpn]; exact hfp
      cases p with
      | metaVar a =>
          cases hσ : defsSubst (ctxDefs registry.theory (readCtx l.ctx)) a with
          | metaVar b =>
              by_cases hab : a = b
              · -- an undefined metavariable resolves to itself
                subst hab
                have hfix := substIter_of_fixed (σ := defsSubst (ctxDefs registry.theory
                  (readCtx l.ctx))) (p := .metaVar a) (j := 0) (by simp [substIter, hσ])
                  (k + 1) (Nat.zero_le _)
                exact absurd (hk.symm.trans hfix) (Ne.symm hpn)
              · -- the restatement under `?b` is there: else the search would take it
                have hb : Constraint.frPremise (.metaVar b) u ∈ readCtx l.ctx := by
                  refine Classical.byContradiction fun hb => ?_
                  have hsplit := (mem_collisionMoves_of_pendingFresh (next := l.next)
                    (sub := D.eagerSubstitution) hs hp).2 a b u (hmem _ _ hfp hres) hσ hab hb
                  obtain ⟨cs, hc⟩ := collisionCases_splitEq (refs := refs) (D := D)
                    (next := l.next) hopen hab hσ hfp hb
                  exact rankedMoves_ne_nil_of_collision hsplit hc hm
                refine ih _ u hb ?_ ?_
                · rw [← hres, resolveN_metaVar_step (ctxDefs_acyclic _ _) a, hσ]
                · rw [← hk]
                  simp [substIter, hσ]
          | _ =>
              exact absurd ⟨_, u, hfp, hres, hpn, fun a' ha' b' => by
                cases ha'; rw [hσ]; nofun⟩ hun
      | _ => exact absurd ⟨_, u, hfp, hres, hpn, fun a' ha' => by cases ha'⟩ hun

/-- **A node that takes the fresh name `n` at `#s`**, after the leaf's definitions. -/
def TakesAt (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Sig.GTermPattern)
    (s : TimeMetaId) : Prop :=
  ∃ ns, Constraint.node s ns ∈ ctx ∧
    n ∈ ns.freshTaken.map (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1))

end Tamalean.Core.Refutation.Search
