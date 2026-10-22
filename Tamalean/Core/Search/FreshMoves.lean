import Tamalean.Core.Search.OrderMoves

/-!
# The collision of a fresh name two steps take, or generate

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

The check fails a leaf too where two steps of `fr` of two classes generate one fresh name.  The
same `freshUnique` on the name equates them: the checker reads the names the nodes of the context
generate after its definitions (`generatingSlots`), and the search proposes it where two of them
are at slots of two classes (`pendingGenerated`).  So such a leaf has a move
(`acceptedMoves_ne_nil_of_generated`), under every carrier.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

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
    · refine progresses_case (k := Constraint.frPremise (.metaVar b) u) ?_ rfl hb
      refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, ha, ?_⟩)
      simp [copyWith, metaSubst1]
    · rw [List.mem_singleton.mp hcm]
      refine progresses_cons rfl fun hin => ?_
      have := leafCloses_of_openContra (registry := registry) (ctx := ctx)
        (hneg _ (fun _ h => h) rfl hin)
      rw [hopen] at this
      cases this
  have hcl' : leafCloses registry
      (next.case [.formula (.atom false (.mEq (.metaVar a) (.metaVar b)))] ctx).2 = true :=
    hcloses
  unfold collisionCases
  simp only [hc, hcl', prunedCasesR, checkReductionFromG, checkReductionFromR, Option.map_some,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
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

/-- **Two slots of two classes that `freshUnique` equates give a move**: its one case adds the
equality of the two, which the leaf lacks. -/
theorem collisionCases_freshUnique_of_pair {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Sig.GTermPattern} {x y : TimeMetaId}
    (hmem : (x, y) ∈ freshPairs registry ctx r)
    (hcls : classRep (slotClasses (readCtx ctx)) x.val ≠
      classRep (slotClasses (readCtx ctx)) y.val) :
    ∃ cases, collisionCases registry refs D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  -- the one case, which adds the equality of the two
  have hc : checkReductionFromR registry refs D next ctx (.freshUnique r) =
      some [next.case ((freshPairs registry ctx r).map fun p => Constraint.eqIdx p.1 p.2) ctx] := by
    show checkFreshUniqueReduction registry next ctx r = _
    unfold checkFreshUniqueReduction
    split
    · rename_i h
      rw [h] at hmem
      cases hmem
    · rfl
  have hk : (Constraint.eqIdx x y : Constraint Sig) ∈ (freshPairs registry ctx r).map
      fun p => (Constraint.eqIdx p.1 p.2 : Constraint Sig) := List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
  generalize (freshPairs registry ctx r).map (fun p => (Constraint.eqIdx p.1 p.2 : Constraint Sig))
    = X at hc hk
  have hprog : ∀ c ∈ [next.case X ctx], progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rw [List.mem_singleton.mp hcm]
    exact progresses_case hk (isNode_eqIdx x y) fun hin => hcls (classRep_eq_of_eqIdx hin)
  unfold collisionCases
  simp only [prunedCasesR, checkReductionFromG, hc, Option.map_some, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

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
  have hE : (RegistryEvidence.ofChecks registry).frFromFresh = true := hfr
  have hsL : s ∈ takingSlots registry ctx r := List.mem_filterMap.mpr ⟨_, h₁, by simp [sameNonce]⟩
  have htL : t ∈ takingSlots registry ctx r := List.mem_filterMap.mpr ⟨_, h₂, by simp [sameNonce]⟩
  -- the pair of the two slots, in one order or the other
  have hpair : ∀ x y, (x, y) ∈ slotPairs (takingSlots registry ctx r) → x ≠ y →
      (x, y) ∈ freshPairs registry ctx r := fun x y hxy hne =>
    List.mem_filter.mpr ⟨List.mem_append_left _ (by simpa [hE] using hxy), by simpa using hne⟩
  rcases mem_slotPairs_of_ne hsL htL hst with h | h
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h hst) hcls
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h fun h => hst h.symm) fun h => hcls h.symm

/-- **Two slots of two classes that generate one fresh name, after the definitions, give a
move**: the checker's `freshUnique` on the name adds the equality of every two of the slots that
generate it, which the leaf lacks for these two. -/
theorem collisionCases_freshUnique_generated {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {r : Sig.GTermPattern} {s t : TimeMetaId}
    (h₁ : s ∈ generatingSlots registry ctx r) (h₂ : t ∈ generatingSlots registry ctx r)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry refs D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  have hst : s ≠ t := fun h => hcls (by rw [h])
  have hpair : ∀ x y, (x, y) ∈ slotPairs (generatingSlots registry ctx r) → x ≠ y →
      (x, y) ∈ freshPairs registry ctx r := fun x y hxy hne =>
    List.mem_filter.mpr ⟨List.mem_append_right _ hxy, by simpa using hne⟩
  rcases mem_slotPairs_of_ne h₁ h₂ hst with h | h
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h hst) hcls
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h fun h => hst h.symm) fun h => hcls h.symm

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
  simp only [SolvedForm.readCtx_idem, hlen, ↓reduceIte]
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
    refine .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩)))))
    simp [hs]
  · intro a b u hm hb hab hnb
    unfold collisionMoves
    simp only [List.mem_append]
    refine .inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩)))))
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
    (hm : acceptedMoves registry refs D l.ctx l.memo l.next = [])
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
                  exact SolvedForm.acceptedMoves_ne_nil_of_collision hsplit hc hm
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

/-! ## A fresh name two steps generate -/

/-- **A node that generates the fresh name `n` at `#s`**, after the leaf's definitions: it logs
the built-in `Fresh` of a pattern that resolves to `n` (`Checker.Node.freshGenerated`), as a
step of `fr` does.  Read on the context itself, as the checker reads its nodes. -/
def GeneratesAt (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (n : Sig.GTermPattern)
    (s : TimeMetaId) : Prop :=
  ∃ ns, Constraint.node s ns ∈ ctx ∧
    n ∈ ns.freshGenerated.map (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1))

/-- A node that generates a name is a generation the context records. -/
theorem mem_freshGenerations_of_node {ctx : Ctx Sig} {s : TimeMetaId} {ns : Checker.Node Sig}
    {p : Sig.GTermPattern} (hn : Constraint.node s ns ∈ ctx) (hp : p ∈ ns.freshGenerated) :
    (p, s) ∈ freshGenerations ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

/-- **The name two nodes of two classes generate is pending**: `pendingGenerated` lists it, as
it resolves. -/
theorem mem_pendingGenerated {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : GeneratesAt registry ctx n s) (ht : GeneratesAt registry ctx n t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    n ∈ pendingGenerated registry ctx := by
  obtain ⟨ns, hns, hn⟩ := hs
  obtain ⟨nt, hnt, hn'⟩ := ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hn'
  have hps := mem_freshGenerations_of_node hns hp
  have hqt := mem_freshGenerations_of_node hnt hq
  have hlen : ¬(freshGenerations ctx).length < 2 := by
    intro hl
    match hL : freshGenerations ctx, hl with
    | [], _ => rw [hL] at hps; cases hps
    | [x], _ =>
        rw [hL, List.mem_singleton] at hps hqt
        exact hcls (by rw [(Prod.mk.inj (hps.trans hqt.symm)).2])
  unfold pendingGenerated
  simp only [hlen, ↓reduceIte]
  refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,
    List.mem_map.mpr ⟨_, hps, rfl⟩, rfl⟩), ?_⟩
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  refine ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hps, rfl⟩,
    beq_iff_eq.mpr rfl⟩, rfl⟩, _, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, hqt, rfl⟩, beq_iff_eq.mpr hpq⟩, rfl⟩, hcls⟩

/-- **The collision move of a name two steps generate**: `freshUnique` on it, among the eager
collision moves. -/
theorem mem_collisionMoves_of_pendingGenerated {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {sub : Bool} {r : Sig.GTermPattern} (hp : r ∈ pendingGenerated registry ctx) :
    Reduction.freshUnique r ∈ collisionMoves registry ctx next sub := by
  unfold collisionMoves
  simp only [List.mem_append]
  exact .inr (List.mem_map.mpr ⟨r, hp, rfl⟩)

/-- **A node that generates a name, as it resolves, is at a slot of `generatingSlots`** of that
name: the checker compares the names after the same definitions, which leave a resolved name as
it is (`resolveN_ctxDefs_resolveN`). -/
theorem mem_generatingSlots_of_generatesAt {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {n : Sig.GTermPattern} {s : TimeMetaId} (hs : GeneratesAt registry ctx n s)
    (hlen : ¬(freshGenerations ctx).length < 2) :
    s ∈ generatingSlots registry ctx n := by
  obtain ⟨ns, hns, hn⟩ := hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  unfold generatingSlots
  simp only [hlen, ↓reduceIte]
  refine List.mem_filterMap.mpr ⟨_, mem_freshGenerations_of_node hns hp, ?_⟩
  simp only [resolveN_ctxDefs_resolveN, ↓reduceIte]

/-- **Two nodes of two classes that generate one fresh name give a move**: the search's eager
collision tier proposes `freshUnique` on the name (`pendingGenerated`), whose case adds the
equality of the two slots, which the leaf lacks. -/
theorem acceptedMoves_ne_nil_of_generated {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : GeneratesAt registry ctx n s) (ht : GeneratesAt registry ctx n t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    acceptedMoves registry refs D ctx memo next ≠ [] := by
  have hp := mem_pendingGenerated hs ht hcls
  have hlen : ¬(freshGenerations ctx).length < 2 := by
    intro hl
    have : pendingGenerated registry ctx = [] := by
      unfold pendingGenerated
      simp [hl]
    rw [this] at hp
    cases hp
  obtain ⟨cs, hc⟩ := collisionCases_freshUnique_generated (refs := refs) (D := D) (next := next)
    (mem_generatingSlots_of_generatesAt hs hlen) (mem_generatingSlots_of_generatesAt ht hlen) hcls
  exact SolvedForm.acceptedMoves_ne_nil_of_collision
    (mem_collisionMoves_of_pendingGenerated (next := next) (sub := D.eagerSubstitution) hp) hc

end Tamalean.Core.Refutation.Search
