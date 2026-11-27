module

public import Tamalean.Core.Search.AttackerMoves
public import Tamalean.Core.Search.Resolution

/-!
# The evaluation of a definition is a move

The search evaluates a term whose normal form a normal-form condition asks for, by the variants of
its symbol (`evaluationMove?`): `irreducible (exp(?b, ?e))` with `?b` defined as an
exponentiation no normal-form condition marks, which a split on the variants of `exp` named and
which need not be a normal form.  The move is `defVariants b t`, for the definition `?b = t`; it
comes only where no tier before it has a move (`rankedMoves`).  This file shows that it is a move
where the context's definitions resolve such a metavariable to an application of a symbol with a
table, through a definition by an application that is an equation of the context as it stands
(`acceptedMoves_ne_nil_of_unevaluated`):

* where `rankedMoves` offers no move, the evaluation offers none
  (`evaluationMove?_eq_none_of_rankedMoves`), so the checker refuses every term to evaluate
  (`prunedCases_eq_none_of_evaluationMove?`);
* the definition is among the terms to evaluate (`defVariants_mem_evaluationMoves`): it is asked,
  since a normal-form condition mentions its metavariable, and it resolves to what the
  metavariable resolves to (`resolveN_metaVar_eq`), an application of a symbol with a table that
  no normal-form condition marks;
* the checker accepts it (`checkDefVariantsReduction_isSome`): the context has the equation, and
  the definition is an application of a symbol with a table at its number of arguments.

Tamarin's counterpart: its variants are substitutions, applied at once, and the normal-form
condition N1 checks the instance (`substCreatesNonNormalTerms`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker AttackerMoves

variable {Sig : GProtocolSignature}

/-! ## The tier of the evaluation -/

/-- **Where `rankedMoves` offers no move, the evaluation offers none**: the search takes the
evaluation alone where every tier before it has no move, and with the other tiers where a
heuristic ranks across tiers (`acrossTierMoves`). -/
theorem evaluationMove?_eq_none_of_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) : evaluationMove? registry ctx next = none := by
  unfold rankedMoves at h
  split at h
  · cases h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    cases h
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    split at hr
    · cases hr; cases h
    · split at hr
      · cases hr; cases h
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hms
    split at hr
    · cases hr; cases h
    · split at hr
      · cases hr; cases h
      · cases hr
    · cases hr
  split at h
  · rename_i ms hms
    obtain ⟨r, -, hr⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr
    cases h
  split at h
  · -- the moves of every tier at once
    unfold acrossTierMoves at h
    simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff] at h
    exact h.1.1.2
  split at h
  · rename_i hw
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    exact absurd (List.append_eq_nil_iff.mp h).1 hw
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · rename_i hev
        exact hev
    · rename_i hne; exact absurd h hne
  · rename_i hne; exact absurd h hne

/-- **Where the evaluation offers no move, the checker refuses every term to evaluate**: the fold
keeps a move once it has one. -/
theorem prunedCases_eq_none_of_evaluationMove? {registry : GRuleRegistry Sig}
    [RegistryEvidence registry] {ctx : Ctx Sig} {next : Supply}
    (h : evaluationMove? registry ctx next = none) :
    ∀ r ∈ evaluationMoves registry ctx, prunedCases registry next ctx r = none := by
  unfold evaluationMove? at h
  generalize evaluationMoves registry ctx = rs at h ⊢
  have key : ∀ (rs : List (Reduction Sig)) (init : Option (Reduction Sig × List (Supply × Ctx Sig))),
      rs.foldl (init := init) (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) = none →
      init = none ∧ ∀ r ∈ rs, prunedCases registry next ctx r = none := by
    intro rs
    induction rs with
    | nil => intro init h; exact ⟨h, fun _ h => by cases h⟩
    | cons r rs ih =>
        intro init h
        simp only [List.foldl_cons] at h
        obtain ⟨h₁, h₂⟩ := ih _ h
        have hr : prunedCases registry next ctx r = none ∧ init = none := by
          revert h₁
          cases hp : prunedCases registry next ctx r with
          | none => intro h₁; exact ⟨rfl, h₁⟩
          | some cases =>
              cases init with
              | none => intro h₁; cases h₁
              | some b =>
                  obtain ⟨_, least⟩ := b
                  dsimp only
                  split <;> intro h₁ <;> cases h₁
        refine ⟨hr.2, fun r' hr' => ?_⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact hr.1
        · exact h₂ r' hr'
  exact (key rs none h).2

/-! ## The terms to evaluate -/

/-- A list of metavariables is among those the definitions rename it to (`renamedTo`). -/
theorem subset_renamedTo (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (k : Nat) (ms : List TermMetaId), ∀ m ∈ ms, m ∈ renamedTo defs k ms
  | 0, _, _, h => h
  | k + 1, ms, m, h => by
      unfold renamedTo
      dsimp only
      split
      · exact h
      · exact subset_renamedTo defs k _ m (List.mem_append_left _ h)

/-- **A metavariable resolves to what its definition resolves to.** -/
theorem resolveN_metaVar_eq {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (m : TermMetaId) :
    resolveN defs (defs.length + 1) (.metaVar m) =
      resolveN defs (defs.length + 1) (defsSubst defs m) := by
  obtain ⟨j₁, he₁, hk₁⟩ := resolveN_eq_substIter_fixed hac (.metaVar m)
  obtain ⟨j₂, he₂, hk₂⟩ := resolveN_eq_substIter_fixed hac (defsSubst defs m)
  rw [he₁, he₂, ← hk₁ (j₁ + j₂ + 1) (by omega), ← hk₂ (j₁ + j₂) (by omega)]
  rfl

/-- A metavariable whose substitute is an application has that definition. -/
theorem mem_of_defsSubst_eq_func {defs : List (TermMetaId × Sig.GTermPattern)} {m : TermMetaId}
    {h : Sig.FunSym} {as : List Sig.GTermPattern} (hd : defsSubst defs m = .func h as) :
    (m, GTermPattern.func h as) ∈ defs := by
  unfold defsSubst at hd
  split at hd
  · rename_i d hfd
    have hm := List.mem_of_find?_eq_some hfd
    have hx := List.find?_some hfd
    simp only [beq_iff_eq] at hx
    obtain ⟨x, t⟩ := d
    simp only at hx hd
    subst hx hd
    exact hm
  · cases hd

/-- **A definition by an application that resolves to an application of a symbol with a table,
which no normal-form condition marks, is a term to evaluate** (`evaluationMoves`), where a
normal-form condition mentions its metavariable and the context has the equation as it stands. -/
theorem defVariants_mem_evaluationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {p : Sig.GTermPattern} (hi : Constraint.irreducible p ∈ ctx) {m : TermMetaId}
    (hm : m ∈ p.metas) {h : Sig.FunSym} {as : List Sig.GTermPattern}
    (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as) {g : Sig.FunSym}
    {bs : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar m) = .func g bs)
    (hsplit : (splitVariantsOf registry.theory g bs.length).isSome = true)
    (hun : GTermPattern.func g bs ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true) :
    Reduction.defVariants m (.func h as) ∈ evaluationMoves registry ctx := by
  have hvar : registry.theory.variants.isEmpty = false := by
    cases hv : registry.theory.variants with
    | nil => simp [splitVariantsOf, variantsOf, hv] at hsplit
    | cons _ _ => rfl
  have hres' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.func h as) = .func g bs := by
    rw [← hd, ← resolveN_metaVar_eq (ctxDefs_acyclic _ _), hres]
  have hmem := mem_of_defsSubst_eq_func hd
  have hasked : m ∈ renamedTo (ctxDefs registry.theory ctx) (ctxDefs registry.theory ctx).length
      (atomMetas (readCtx ctx) ++ (irreducibles ctx).flatMap (·.metas)).eraseDups :=
    subset_renamedTo _ _ _ m (List.mem_eraseDups.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨p, List.mem_filterMap.mpr ⟨_, hi, rfl⟩, hm⟩)))
  unfold evaluationMoves
  simp only [hvar, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(m, .func h as),
    List.mem_reverse.mpr hmem, ?_⟩)
  obtain ⟨c, hc, hce⟩ := heq
  have hany : ctx.any (isEquationOf (.func h as) (.metaVar m)) = true :=
    List.any_eq_true.mpr ⟨c, hc, hce⟩
  simp only [hres', hsplit, hany, Bool.true_and, Bool.and_true, ite_eq_left_iff,
    List.elem_eq_mem, decide_eq_true_eq, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  intro hn
  exact absurd ⟨hun, hasked⟩ hn

/-- **The checker accepts the evaluation of a definition by an application of a symbol with a
table** (`checkDefVariantsReduction`), where the context has the equation as it stands. -/
theorem checkDefVariantsReduction_isSome {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {x : TermMetaId} {h : Sig.FunSym} {as : List Sig.GTermPattern}
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar x) c = true)
    (htab : (variantsOf registry.theory h as.length).isSome = true) :
    (checkDefVariantsReduction registry next ctx x (.func h as)).isSome = true := by
  obtain ⟨c, hc, hce⟩ := heq
  have hany : ctx.any (isEquationOf (.func h as) (.metaVar x)) = true :=
    List.any_eq_true.mpr ⟨c, hc, hce⟩
  unfold checkDefVariantsReduction
  simp only [hany, ↓reduceIte]
  obtain ⟨bs, hbs, hl⟩ := resolveN_func (ctxDefs registry.theory
    (ctx.filter fun c => !isEquationOf (.func h as) (.metaVar x) c)) h
    ((ctxDefs registry.theory
      (ctx.filter fun c => !isEquationOf (.func h as) (.metaVar x) c)).length + 1) as
  rw [hbs]
  dsimp only
  rw [hl]
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp htab
  simp [hV]

/-- **An unevaluated definition has a move**: a metavariable of a normal-form condition of the
context resolves to an application of a symbol with a table that no normal-form condition marks,
through its definition by an application, an equation of the context as it stands.  The checker
accepts the evaluation of the definition (`checkDefVariantsReduction_isSome`), which is a term to
evaluate (`defVariants_mem_evaluationMoves`), so the evaluation offers a move
(`prunedCases_eq_none_of_evaluationMove?`), and so does `rankedMoves`
(`evaluationMove?_eq_none_of_rankedMoves`). -/
theorem acceptedMoves_ne_nil_of_unevaluated {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {p : Sig.GTermPattern} (hi : Constraint.irreducible p ∈ ctx) {m : TermMetaId}
    (hm : m ∈ p.metas) {h : Sig.FunSym} {as : List Sig.GTermPattern}
    (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as) {g : Sig.FunSym}
    {bs : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar m) = .func g bs)
    (hsplit : (splitVariantsOf registry.theory g bs.length).isSome = true)
    (hun : GTermPattern.func g bs ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hmem := defVariants_mem_evaluationMoves hi hm hd hres hsplit hun heq
  have hnone := prunedCases_eq_none_of_evaluationMove? (evaluationMove?_eq_none_of_rankedMoves hr)
    _ hmem
  -- the definition resolves to an application of `h`, with as many arguments as `g`'s
  have hres' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.func h as) = .func g bs := by
    rw [← hd, ← resolveN_metaVar_eq (ctxDefs_acyclic _ _), hres]
  obtain ⟨bs', hbs', hl⟩ := resolveN_func (ctxDefs registry.theory ctx) h
    ((ctxDefs registry.theory ctx).length + 1) as
  rw [hres'] at hbs'
  cases hbs'
  have htab : (variantsOf registry.theory h as.length).isSome = true := by
    rw [← hl]
    revert hsplit
    simp only [splitVariantsOf, Option.isSome_filter]
    intro hs
    cases hv : variantsOf registry.theory h bs.length with
    | none => rw [hv] at hs; cases hs
    | some _ => rfl
  have hc := checkDefVariantsReduction_isSome (next := next) heq htab
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
  simp [prunedCases, checkReductionFrom, hcs] at hnone

end Tamalean.Core.Refutation.Search
