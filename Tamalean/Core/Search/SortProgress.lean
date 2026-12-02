module

public import Tamalean.Core.Search.EvaluationProgress
public import Tamalean.Core.Theory.NamesKept
import Tamalean.Core.Proof.Constraints.ExpandSound

/-!
# Progress at a sort condition the closers by argument-wise heads leave undecided

The check fails a leaf whose sort condition's term, after the definitions, is an application
(`sortMet`).  Where its head is one at which the carrier normalizes argument-wise, the closer by
heads closes the leaf (`sortedClash`); elsewhere, at Diffie–Hellman's `exp`, `mult`, `inv`, `one`
and `DH-neutral`, and at a ground equation's `verify` and `true`, the term may still be a name
modulo the theory.  This file proves the moves and closers that answer such a condition, over
every carrier, each from what the carrier records of the head (its table of variants, its groups)
and the certificate's law that normal forms invent no name (`GTheory.NamesKept`):

* **a constant** (`one`, `DH-neutral`, `true`): its normal form names nothing, so it is an
  application, which no renaming of names makes a name, and the distinct-names closer closes the
  leaf (`atomDistinctClash_of_nullary`, through `openSortClash`);
* **an application of a symbol whose table has a head in every case** (a ground equation's
  `verify`, which normalizes to `true()` or to itself): the closer on a sorted application with a
  table closes the leaf (`variantSortClash_of_headed`);
* **an application a normal-form condition marks** (`isFresh(exp(?b, ?e))` with
  `irreducible (exp(?b, ?e))`): it is its own normal form, an application, and the search's
  irreducibility test closes the leaf (`irreducibleClash_of_sortedMarked`);
* **the condition on an application of a symbol with a table the search splits on**
  (`isFresh(exp(?b, ?e))`): its evaluation by the symbol's variants is a move, where no
  normal-form condition marks the application (`acceptedMoves_ne_nil_of_sortVariants`);
* **the condition on a metavariable the leaf defines by such an application**, an equation of the
  leaf as it stands (`isFresh(?x)` with `?x = exp(?b, ?e)`): the evaluation of the definition is a
  move (`acceptedMoves_ne_nil_of_sortedDef`);
* **the condition on an application of a symbol of a group the carrier records**
  (`isFresh(?x·?y)`): its naming is a move (`acceptedMoves_ne_nil_of_nameTerm`), whose new
  equation the solution in the group then solves where a metavariable has coefficient `1` or
  `-1`.

What the search leaves is assembled in `Completeness.lean` (`sort_residual`).  Tamarin meets none of
these questions: its unification is sorted, so a fresh variable is bound only to a term of its
sort, never to a product or an exponentiation (`elim`, which guards with `sortGeqLTerm`,
`lib/term/src/Term/Unification.hs:314` and `:366`), and its normal-form condition N1 keeps every
term a normal form (`substCreatesNonNormalTerms`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker AttackerMoves

variable {Sig : GProtocolSignature}

/-! ## Closers -/

/-- **The normal form of a constant without destructors is an application**, over a carrier whose
normal forms invent no name: a name of the normal form would be one of an argument's, and there
is none. -/
theorem isApp_normTerm_const {T : GTheory Sig} (hK : T.NamesKept) {f : Sig.FunSym}
    (hf : Sig.isDestructor f = false) : isApp (T.normTerm (.func f [])) = true := by
  have hco : (GTerm.func f [] : Sig.GTerm).constructorOnly = true := by
    simp [GTerm.constructorOnly_func, hf]
  generalize hn : T.normTerm (.func f []) = n
  cases n with
  | func _ _ => rfl
  | fresh k =>
      obtain ⟨a, ha, -⟩ := hK.fresh f [] hco k (by rw [hn]; exact .refl _)
      cases ha
  | const s =>
      obtain ⟨a, ha, -⟩ := hK.const f [] hco s (by rw [hn]; exact .refl _)
      cases ha

/-- **A sort condition on a constant is closed** by the distinct-names closer (`openSortClash`),
over a carrier whose normal forms invent no name: the constant's normal form is an application
(`isApp_normTerm_const`), which no renaming of names makes a name.  `true()`, whose normal form is
itself, and Diffie–Hellman's `one`. -/
theorem atomDistinctClash_of_nullary {registry : GRuleRegistry Sig} (hK : registry.theory.NamesKept)
    {ctx : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx) {f : Sig.FunSym}
    (hq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func f [])
    (hf : Sig.isDestructor f = false) : atomDistinctClash registry ctx = true := by
  have happ := isApp_normTerm_const hK hf
  unfold atomDistinctClash
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, ?_⟩))
  simp only [openSortClash, hq]
  simp [pairwiseDistinct, GTermPattern.freshCeil, GTermPattern.freshCeilList,
    GTermPattern.encodeMetas, happ]

/-- **A sort condition on an application of a symbol whose table has a head in every case is
closed** by the closer on a sorted application with a table (`variantSortClash`): every instance
normalizes as a case's result does, which has a head, so it is no name.  A ground equation's
`verify`, whose cases are `true()` and the application itself. -/
theorem variantSortClash_of_headed {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {f : Sig.FunSym} {as : List Sig.GTermPattern}
    (hq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func f as)
    {V : SymbolVariants Sig.toGTermSignature} (hV : variantsOf registry.theory f as.length = some V)
    (hall : ∀ v ∈ V.cases, (variantArgHead registry.theory v v.result).isSome = true) :
    variantSortClash registry ctx = true := by
  unfold variantSortClash
  refine List.any_eq_true.mpr ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, ?_⟩
  simp only [hq, hV]
  simp [List.all_eq_true.mpr hall]

/-- **A sort condition on an application a normal-form condition marks is closed** by the search's
irreducibility test (`irreducibleClash`): a marked application is its own normal form, an
application, and so no name.  The test reads the conditions on applications, as the checker
writes every one (`Invariant.normalConditions`). -/
theorem irreducibleClash_of_sortedMarked {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {g : Sig.FunSym} {qs : List Sig.GTermPattern} (hi : Constraint.irreducible (.func g qs) ∈ ctx)
    (heq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.func g qs) = resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) (condPattern c)) :
    irreducibleClash registry ctx = true := by
  have hmem : GTermPattern.func g qs ∈ irreducibleApps ctx := List.mem_filterMap.mpr ⟨_, hi, rfl⟩
  obtain ⟨bs, hbs, -⟩ := resolveN_func (ctxDefs registry.theory ctx) g
    ((ctxDefs registry.theory ctx).length + 1) qs
  unfold irreducibleClash
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  refine ⟨List.ne_nil_of_mem hmem, List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩⟩
  rw [hbs]
  simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  refine .inl (.inl ⟨_, List.mem_map.mpr ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, rfl⟩, ?_⟩)
  rw [← heq, hbs]

/-! ## The evaluation of a sorted application -/

/-- **A sort condition on an application that resolves to an application of a symbol with a table
the search splits on, which no normal-form condition marks, is a term to evaluate**
(`evaluationMoves`): `sortVariants c`. -/
theorem sortVariants_mem_evaluationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {h : Sig.FunSym} {ps : List Sig.GTermPattern} (hp : condPattern c = .func h ps)
    {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (hsplit : (splitVariantsOf registry.theory g as.length).isSome = true)
    (hun : GTermPattern.func g as ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1))) :
    Reduction.sortVariants c ∈ evaluationMoves registry ctx := by
  have hvar : registry.theory.variants.isEmpty = false := by
    cases hv : registry.theory.variants with
    | nil => simp [splitVariantsOf, variantsOf, hv] at hsplit
    | cons _ _ => rfl
  unfold evaluationMoves
  simp only [hvar, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr
    ⟨List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hc, rfl⟩), ?_⟩, rfl⟩)
  rw [hp] at hres ⊢
  simp only [hres, hsplit, Bool.true_and, Bool.not_eq_true', List.elem_eq_mem,
    decide_eq_false_iff_not]
  exact hun

/-- **The checker accepts the evaluation of a sort condition** (`checkSortVariantsReduction`) on a
term that resolves to an application of a symbol with a table. -/
theorem checkSortVariantsReduction_isSome {registry : GRuleRegistry Sig} {next : Supply}
    {ctx : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx) {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (htab : (variantsOf registry.theory g as.length).isSome = true) :
    (checkSortVariantsReduction registry next ctx c).isSome = true := by
  unfold checkSortVariantsReduction
  have hcon : ctx.contains (Constraint.termCondition c) = true := List.contains_iff_mem.mpr hc
  simp only [hcon, ↓reduceIte, hres]
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp htab
  simp [hV]

/-- A symbol with a table the search splits on has a table. -/
theorem isSome_variantsOf_of_split {T : GTheory Sig} {g : Sig.FunSym} {n : Nat}
    (h : (splitVariantsOf T g n).isSome = true) : (variantsOf T g n).isSome = true := by
  revert h
  simp only [splitVariantsOf, Option.isSome_filter]
  intro hs
  cases hv : variantsOf T g n with
  | none => rw [hv] at hs; cases hs
  | some _ => rfl

/-- **A sort condition on an application of a symbol with a table the search splits on has a
move**, where no normal-form condition marks the application: its evaluation by the symbol's
variants (`sortVariants_mem_evaluationMoves`), which the checker accepts
(`checkSortVariantsReduction_isSome`), so the evaluation offers a move
(`prunedCases_eq_none_of_evaluationMove?`), and so does `rankedMoves`
(`evaluationMove?_eq_none_of_rankedMoves`). -/
theorem acceptedMoves_ne_nil_of_sortVariants {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {h : Sig.FunSym} {ps : List Sig.GTermPattern} (hp : condPattern c = .func h ps)
    {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (hsplit : (splitVariantsOf registry.theory g as.length).isSome = true)
    (hun : GTermPattern.func g as ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1))) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := prunedCases_eq_none_of_evaluationMove? (evaluationMove?_eq_none_of_rankedMoves hr)
    _ (sortVariants_mem_evaluationMoves hc hp hres hsplit hun)
  have hck := checkSortVariantsReduction_isSome (next := next) hc hres
    (isSome_variantsOf_of_split hsplit)
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hck
  simp [prunedCases, checkReductionFrom, hcs] at hnone

/-- **A definition of a metavariable the leaf sorts is a term to evaluate** (`evaluationMoves`),
where it is an application that resolves to an application of a symbol with a table the search
splits on, which no normal-form condition marks, and the leaf has the equation as it stands: the
search asks for the normal form of a metavariable of a sort condition (`atomMetas`). -/
theorem defVariants_mem_evaluationMoves_of_sorted {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {m : TermMetaId} (hx : m ∈ atomMetas (readCtx ctx)) {h : Sig.FunSym}
    {as : List Sig.GTermPattern} (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as)
    {g : Sig.FunSym} {bs : List Sig.GTermPattern}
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
    subset_renamedTo _ _ _ m (List.mem_eraseDups.mpr (List.mem_append_left _ hx))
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

/-- **A metavariable the leaf sorts, defined by an application of a symbol with a table the
search splits on, has a move**, where no normal-form condition marks the application and the leaf
has the definition's equation as it stands: the evaluation of the definition
(`defVariants_mem_evaluationMoves_of_sorted`), which the checker accepts
(`checkDefVariantsReduction_isSome`).  `isFresh(?x)` with `?x = exp(?b, ?e)`, the end of a chain
of deconstruction steps equated with a fresh name. -/
theorem acceptedMoves_ne_nil_of_sortedDef {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : TermMetaId} (hx : m ∈ atomMetas (readCtx ctx)) {h : Sig.FunSym}
    {as : List Sig.GTermPattern} (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as)
    {g : Sig.FunSym} {bs : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar m) = .func g bs)
    (hsplit : (splitVariantsOf registry.theory g bs.length).isSome = true)
    (hun : GTermPattern.func g bs ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := prunedCases_eq_none_of_evaluationMove? (evaluationMove?_eq_none_of_rankedMoves hr)
    _ (defVariants_mem_evaluationMoves_of_sorted hx hd hres hsplit hun heq)
  have hres' : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.func h as) = .func g bs := by
    rw [← hd, ← resolveN_metaVar_eq (ctxDefs_acyclic _ _), hres]
  obtain ⟨bs', hbs', hl⟩ := resolveN_func (ctxDefs registry.theory ctx) h
    ((ctxDefs registry.theory ctx).length + 1) as
  rw [hres'] at hbs'
  cases hbs'
  have htab : (variantsOf registry.theory h as.length).isSome = true := by
    rw [← hl]
    exact isSome_variantsOf_of_split hsplit
  have hc := checkDefVariantsReduction_isSome (next := next) heq htab
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hc
  simp [prunedCases, checkReductionFrom, hcs] at hnone

/-! ## The naming of a sorted group term -/

/-- **Where `rankedMoves` offers no move, the naming offers none**: the search takes the naming
alone where every tier before it has no move, and with the other tiers where a heuristic ranks
across tiers (`acrossTierMoves`). -/
theorem nameTermMove?_eq_none_of_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) : nameTermMove? registry ctx next = none := by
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
    exact h.1.1.1.2
  split at h
  · rename_i hw
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hw
    exact absurd (List.append_eq_nil_iff.mp h).1 hw
  split at h
  · split at h
    · cases h
    · rename_i hnt
      exact hnt
  · rename_i hne; exact absurd h hne

/-- **A sort condition on an application of a symbol of a group the carrier records has a move**:
its naming (`nameTermMove?`), whose case has the condition on the next metavariable of the
supply, which the context, bounded by the supply, does not have. -/
theorem acceptedMoves_ne_nil_of_nameTerm {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hb : next.Bounds ctx) {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx)
    (hg : registry.theory.groups.any (·.headed (condPattern c)) = true) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := nameTermMove?_eq_none_of_rankedMoves hr
  have hgne : registry.theory.groups.isEmpty = false := by
    cases hgs : registry.theory.groups with
    | nil => rw [hgs] at hg; cases hg
    | cons _ _ => rfl
  have hmem : Reduction.nameTerm c ∈ (nameTermMoves registry ctx).filter (·.dataChecked) := by
    refine List.mem_filter.mpr ⟨?_, rfl⟩
    unfold nameTermMoves
    simp only [hgne, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_map.mpr ⟨c, List.mem_filter.mpr
      ⟨List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_, hc, rfl⟩), hg⟩, rfl⟩
  unfold nameTermMove? at hnone
  have h := List.findSome?_eq_none_iff.mp hnone _ hmem
  have hcon : ctx.contains (Constraint.termCondition c) = true := List.contains_iff_mem.mpr hc
  simp only [checkNameTermReduction, hcon, hg, Bool.and_self, ↓reduceIte] at h
  split at h
  · rename_i heq
    -- the case's first constraint, the condition on the new metavariable, is in the context
    have hk : Constraint.termCondition (sortOn c (.metaVar ⟨next.term⟩)) ∈ ctx := by
      have hin : Constraint.termCondition (sortOn c (.metaVar ⟨next.term⟩)) ∈
          (next.case registry.theory [Constraint.termCondition (sortOn c (.metaVar ⟨next.term⟩)),
            Constraint.eqTerm (condPattern c) (.metaVar ⟨next.term⟩)]
            (ctx.filter fun d => !(d == Constraint.termCondition c))).2 := by
        have hn : (Constraint.termCondition (sortOn c (.metaVar ⟨next.term⟩))).toNormal
            registry.theory = Constraint.termCondition (sortOn c (.metaVar ⟨next.term⟩)) := by
          cases c <;> simp [Constraint.toNormal, sortOn, Constraint.argwiseOnly, evalNormal]
        simp only [Supply.case, List.map_cons, List.cons_append]
        rw [hn]
        exact List.mem_cons_self ..
      rw [beq_iff_eq.mp heq] at hin
      exact hin
    have hlt := le_ctxTermCeil_of_mem hk (id := ⟨next.term⟩) (by
      cases c <;> simp [sortOn, Constraint.termMetas, GTermCondition.metas, GTermPattern.metas])
    have := hb.1
    simp at hlt
    omega
  · cases h

end Tamalean.Core.Refutation.Search
