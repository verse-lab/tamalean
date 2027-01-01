module

public import Tamalean.Metatheory.Search.EvaluationProgress
public import Tamalean.Metatheory.Theory.NamesKept
public import Tamalean.Metatheory.Search.SearchConcrete
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Theory.GroupsSound
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.EquationMoves
import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Search.MatchModuloShapes
import Tamalean.Metatheory.Normalized.NodeNormalSound
public import Tamalean.Metatheory.Search.LinearSolutions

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
* **the condition on a metavariable the leaf defines by a group term**, an equation of the leaf
  with an unsorted metavariable `?y` of coefficient `1` or `-1` (`isFresh(?x)` with
  `?x = ?y·~a`): the search's solution for `?y`, the open normal form `t` of `?y·?x·(?y·~a)⁻¹`, is
  a move (`acceptedMoves_ne_nil_of_groupSolution`).  The step accepts it, since `?y · t⁻¹` and
  `?x · (?y·~a)⁻¹` are equal open terms in a commutative group (`openEq_divP_solution`, from the
  carrier's group law `SymbolGroup.Law`).

What the search leaves is assembled in `Completeness.lean` (`sort_residual`).  Tamarin meets none of
these questions: its unification is sorted, so a fresh variable is bound only to a term of its
sort, never to a product or an exponentiation (`elim`, which guards with `sortGeqLTerm`,
`lib/term/src/Term/Unification.hs:314` and `:366`), and its normal-form condition N1 keeps every
term a normal form (`substCreatesNonNormalTerms`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:161`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Metatheory.Refutation.Search.AttackerMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Closers -/

/-- **The normal form of a constant without destructors is an application**, over a carrier whose
normal forms invent no name: a name of the normal form would be one of an argument's, and there
is none. -/
theorem isApp_normTerm_const {T : GTheory Sig} (hK : T.NamesKept) {f : Sig.FunSym}
    (hf : Sig.isDestructor f = false) : isApp (T.normTerm (.func f [])) = true := by
  have hco : (GTerm.func f [] : Sig.GTerm).constructorOnly = true := by
    simp [hf]
  generalize hn : T.normTerm (.func f []) = n
  cases n with
  | metaVar e => exact e.elim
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
theorem atomDistinctClash_of_nullary {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hK : registry.theory.NamesKept)
    {ctx : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx) {f : Sig.FunSym}
    (hq : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func f [])
    (hf : Sig.isDestructor f = false) : atomDistinctClash registry ctx = true := by
  have happ := isApp_normTerm_const hK hf
  unfold atomDistinctClash
  refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨c, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, ?_⟩))
  refine openSortSplit_of_clash ?_ _
  simp only [openSortClash, hq]
  simp [pairwiseDistinct, GTerm.freshCeil, GTerm.freshCeilList,
    GTermPattern.encodeMetas, happ]

/-- **A sort condition on an application of a symbol whose table has a head in every case is
closed** by the closer on a sorted application with a table (`variantSortClash`): every instance
normalizes as a case's result does, which has a head, so it is no name.  A ground equation's
`verify`, whose cases are `true()` and the application itself. -/
theorem variantSortClash_of_headed {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
theorem irreducibleClash_of_sortedMarked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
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
theorem sortVariants_mem_evaluationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {h : Sig.FunSym} {ps : List Sig.GTermPattern} (hp : condPattern c = .func h ps)
    {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (hsplit : (splitVariantsOf registry.theory g as.length).isSome = true)
    (hun : GTermPattern.func g as ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) :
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
  simp only [hres, hsplit, AttackerMoves.splitBounded_of_noKeep hk,
    AttackerMoves.outOfOrder_of_noKeep hk, Bool.not_false, Bool.true_and, Bool.and_true,
    Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not, Bool.or_eq_true]
  exact .inl hun

/-- **The checker accepts the evaluation of a sort condition** (`checkSortVariantsReduction`) on a
term that resolves to an application of a symbol with a table. -/
theorem checkSortVariantsReduction_isSome {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx) {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (htab : (variantsOf registry.theory g as.length).isSome = true) :
    (checkSortVariantsReduction registry next ctx c).isSome = true := by
  unfold checkSortVariantsReduction
  have hcon : ctx.contains (Constraint.termCondition c) = true := List.contains_iff_mem.mpr hc
  simp only [hcon, ↓reduceIte, hres]
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (sortTableOf_isSome htab)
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
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ ctx)
    {h : Sig.FunSym} {ps : List Sig.GTermPattern} (hp : condPattern c = .func h ps)
    {g : Sig.FunSym} {as : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (condPattern c) = .func g as)
    (hsplit : (splitVariantsOf registry.theory g as.length).isSome = true)
    (hun : GTermPattern.func g as ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := prunedCases_eq_none_of_evaluationMove? (evaluationMove?_eq_none_of_rankedMoves hr)
    _ (sortVariants_mem_evaluationMoves hc hp hres hsplit hun hk)
  have hck := checkSortVariantsReduction_isSome (next := next) hc hres
    (isSome_variantsOf_of_split hsplit)
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp hck
  simp [prunedCases, checkReductionFrom, hcs] at hnone

/-- **A definition of a metavariable the leaf sorts is a term to evaluate** (`evaluationMoves`),
where it is an application that resolves to an application of a symbol with a table the search
splits on, which no normal-form condition marks, and the leaf has the equation as it stands: the
search asks for the normal form of a metavariable of a sort condition (`atomMetas`). -/
theorem defVariants_mem_evaluationMoves_of_sorted {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
    {m : TermMetaId} (hx : m ∈ atomMetas (readCtx ctx)) {h : Sig.FunSym}
    {as : List Sig.GTermPattern} (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as)
    {g : Sig.FunSym} {bs : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar m) = .func g bs)
    (hsplit : (splitVariantsOf registry.theory g bs.length).isSome = true)
    (hun : GTermPattern.func g bs ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true)
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) :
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
  simp only [hres', hsplit, hany, AttackerMoves.splitBounded_of_noKeep hk,
    AttackerMoves.outOfOrder_of_noKeep hk, and_true, Bool.true_and,
    Bool.and_true, ite_eq_left_iff,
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
theorem acceptedMoves_ne_nil_of_sortedDef {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : TermMetaId} (hx : m ∈ atomMetas (readCtx ctx)) {h : Sig.FunSym}
    {as : List Sig.GTermPattern} (hd : defsSubst (ctxDefs registry.theory ctx) m = .func h as)
    {g : Sig.FunSym} {bs : List Sig.GTermPattern}
    (hres : resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (.metaVar m) = .func g bs)
    (hsplit : (splitVariantsOf registry.theory g bs.length).isSome = true)
    (hun : GTermPattern.func g bs ∉ (irreducibles ctx).map
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)))
    (heq : ∃ c ∈ ctx, isEquationOf (.func h as) (.metaVar m) c = true)
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := prunedCases_eq_none_of_evaluationMove? (evaluationMove?_eq_none_of_rankedMoves hr)
    _ (defVariants_mem_evaluationMoves_of_sorted hx hd hres hsplit hun heq hk)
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
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) : nameTermMove? registry ctx next = none :=
  (acrossTierMoves_eq_nil (AttackerMoves.rankedMoves_eq_nil h).2).2.1

/-- **A sort condition on an application of a symbol of a group the carrier records has a move**:
its naming (`nameTermMove?`), whose case has the condition on the next metavariable of the
supply, which the context, bounded by the supply, does not have. -/
theorem acceptedMoves_ne_nil_of_nameTerm {registry : GRuleRegistry Sig} [RegistryCarrier registry]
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
  have hmem : Reduction.nameTerm c ∈
      (linearMoves registry ctx ++ nameTermMoves registry ctx).filter (·.dataChecked) := by
    refine List.mem_filter.mpr ⟨List.mem_append_right _ ?_, rfl⟩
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
      cases c <;> simp [sortOn, Constraint.termMetas, GTermCondition.metas, GTerm.metas])
    have := hb.1
    simp at hlt
    omega
  · cases h

/-! ## The solution of a group equation that defines a sorted metavariable -/

/-- **The metavariables the solution in a group leaves alone** (`groupEquationMoves`): those with
a sort condition, and those the context's definitions identify with one. -/
@[expose] def groupSorted (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (m : TermMetaId) :
    Bool :=
  (closeUnderDefs (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
      (atomMetas ctx)).contains m ||
    match resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.metaVar m) with
    | .metaVar m' => (closeUnderDefs (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) (atomMetas ctx)).contains m'
    | _ => false

/-- A metavariable with a sort condition is one the solution leaves alone. -/
theorem groupSorted_of_mem_atomMetas {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {m : TermMetaId} (h : m ∈ atomMetas ctx) : groupSorted registry ctx m = true := by
  unfold groupSorted closeUnderDefs
  simp [h]

/-- **Where `rankedMoves` offers no move, the solution in a group or cancellation in a ring offers
none**: it is the second simplification tier, after the substitution (`simplificationMove?`). -/
theorem groupSolveMove?_eq_none_of_rankedMoves {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (h : rankedMoves registry D ctx memo next = []) : groupSolveMove? registry ctx next = none := by
  have hs := (AttackerMoves.rankedMoves_eq_nil h).1
  unfold simplificationMove? at hs
  split at hs
  · cases hs
  · unfold laterSimplificationMove? at hs
    split at hs
    · cases hs
    · rename_i hg
      exact hg

/-- **The open normal form of a pattern without destructors at its arities is one**, over a
carrier with the construction laws. -/
theorem normPat_constructorOnly_wellFormed {T : GTheory Sig} (hL : T.ConstructionLaws)
    {p : Sig.GTermPattern} (hco : p.constructorOnly = true) (hwf : p.wellFormed = true) :
    (normPat T p).constructorOnly = true ∧ (normPat T p).wellFormed = true := by
  obtain ⟨hco', hwf'⟩ := hL.constructible _ (encode_constructorOnly p hco) (encode_wellFormed p hwf)
  exact decode_constructorOnly_wellFormed _ hco' hwf'

/-- **`?y·b·a⁻¹` applies no destructor and has its applications at their arities** where `a` and
`b` do, the group's operation and inverse are no destructors (the shape law), and they are
binary and unary. -/
theorem divP_solution_shape {G : SymbolGroup Sig.toGTermSignature}
    (hd : Sig.isDestructor G.op = false ∧ G.inv.all (fun i => !Sig.isDestructor i) = true)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    (y : TermMetaId) {a b : Sig.GTermPattern} (ha : a.constructorOnly = true ∧ a.wellFormed = true)
    (hb : b.constructorOnly = true ∧ b.wellFormed = true) :
    (G.divP (.func G.op [.metaVar y, b]) a).constructorOnly = true ∧
      (G.divP (.func G.op [.metaVar y, b]) a).wellFormed = true := by
  obtain ⟨hdo, hdi⟩ := hd
  unfold SymbolGroup.divP
  cases hi : G.inv with
  | none =>
      simp [hdo, hop, ha, hb, GTerm.constructorOnly, GTerm.wellFormed]
  | some i =>
      have hdi' : Sig.isDestructor i = false := by simpa [hi] using hdi
      simp [hdo, hdi', hop, hinv i hi, ha, hb, GTerm.constructorOnly,
        GTerm.wellFormed]

/-- **The solution the search reads off the normalizer passes the step's comparison**, in a
group with its law: `?y · t⁻¹` and `a · b⁻¹` are equal open terms for `t` the open normal form of
`?y·b·a⁻¹`, whatever `?y`'s coefficient (`SymbolGroup.Law.div_solution`). -/
theorem openEq_divP_solution {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    (hlaw : G.Law T.normTerm) (y : TermMetaId) (a b : Sig.GTermPattern) :
    openEq T (G.divP (.metaVar y) (normPat T (G.divP (.func G.op [.metaVar y, b]) a)))
      (G.divP a b) = true := by
  have hc : SymbolGroup.Congruence T.normTerm := T.normFunc_congr
  refine SolvedForm.openEq_of_evalT_eq fun θ => ?_
  simp only [GTermPattern.evalT, SymbolGroup.divP_eval]
  rw [SymbolGroup.mulT_congr hc rfl (SymbolGroup.invT_congr hc (normTerm_eval_normPat T _ θ)),
    SymbolGroup.divP_eval]
  exact hlaw.div_solution hc _ _ _

/-- The normal form of an equation whose left side is a metavariable has that left side. -/
theorem toNormal_eqTerm_metaVar (T : GTheory Sig) (y : TermMetaId) (t : Sig.GTermPattern) :
    ∃ s, (Constraint.eqTerm (.metaVar y) t).toNormal T = Constraint.eqTerm (.metaVar y) s := by
  unfold Constraint.toNormal
  split
  · exact ⟨t, rfl⟩
  · refine ⟨t.normFree T [], ?_⟩
    simp [Constraint.eqTerm, NNFFormula.toNormal, FormulaAtom.toNormal, normNodeTerm_metaVar]

/-- **The normal form of an equation whose left side is a metavariable has that left side, and a
right side with no metavariable the right side lacks.** -/
theorem toNormal_eqTerm_metaVar_metas (T : GTheory Sig) (y : TermMetaId) (t : Sig.GTermPattern) :
    ∃ s, (Constraint.eqTerm (.metaVar y) t).toNormal T = Constraint.eqTerm (.metaVar y) s ∧
      ∀ m ∈ s.metas, m ∈ t.metas := by
  unfold Constraint.toNormal
  split
  · exact ⟨t, rfl, fun _ h => h⟩
  · refine ⟨t.normFree T [], ?_, fun _ h => mem_metas_normFree T [] h⟩
    simp [Constraint.eqTerm, NNFFormula.toNormal, FormulaAtom.toNormal, normNodeTerm_metaVar]

/-- **Replacing an equation by a constraint that is not the equation changes the context.** -/
theorem cons_filter_ne {ctx : Ctx Sig} {l r : Sig.GTermPattern} {a : Constraint Sig}
    (hlr : ∃ c ∈ ctx, isEquationOf l r c = true) (ha : isEquationOf l r a = false) :
    a :: ctx.filter (fun c => !isEquationOf l r c) ≠ ctx := by
  intro h
  have hpos : 0 < ctx.countP (isEquationOf l r) := List.countP_pos_iff.mpr hlr
  have h0 : (ctx.filter fun c => !isEquationOf l r c).countP (isEquationOf l r) = 0 :=
    List.countP_eq_zero.mpr fun c hc => by
      have := (List.mem_filter.mp hc).2
      simpa using this
  have h1 := congrArg (List.countP (isEquationOf l r)) h
  rw [List.countP_cons, h0, ha] at h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  omega

/-- **The sides of an equation in normal form are their own open normal forms**, over a carrier
that invents no name and has the construction laws, where they apply no destructor and are at
their symbols' arities: the checker writes each as the engine reads it (`normNodeTerm`), which is
its open normal form (`normNodeTerm_eq_normPat`), or as it stands where it is one by its shape
(`normPat_of_evalNormal`). -/
theorem normPat_eq_of_normal_eqTerm {T : GTheory Sig} (hK : T.NamesKept) (hL : T.ConstructionLaws)
    {a b : Sig.GTermPattern}
    (hn : (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a b)
    (ha : a.constructorOnly = true ∧ a.wellFormed = true)
    (hb : b.constructorOnly = true ∧ b.wellFormed = true) :
    normPat T a = a ∧ normPat T b = b := by
  unfold Constraint.toNormal at hn
  split at hn
  · rename_i hs
    rcases Bool.or_eq_true_iff.mp hs with hs | hs
    · rw [← normNodeTerm_eq_normPat hK hL ha.1 ha.2, ← normNodeTerm_eq_normPat hK hL hb.1 hb.2]
      simp [normNodeTerm, hs]
    · simp only [Constraint.argwiseOnly, NNFFormula.argwiseOnly, Constraint.eqTerm,
        Bool.and_eq_true] at hs
      exact ⟨normPat_of_evalNormal T hs.1, normPat_of_evalNormal T hs.2⟩
  · simp only [Constraint.eqTerm, NNFFormula.toNormal, FormulaAtom.toNormal,
      Constraint.formula.injEq, NNFFormula.atom.injEq, FormulaAtom.mEq.injEq, true_and,
      GTermPattern.normFree_nil] at hn
    rw [← normNodeTerm_eq_normPat hK hL ha.1 ha.2, ← normNodeTerm_eq_normPat hK hL hb.1 hb.2]
    exact hn

/-- **An equation of a leaf in normal form between a metavariable and an application is not one
of equal open terms**: the application is its own open normal form
(`normPat_eq_of_normal_eqTerm`), which is no metavariable. -/
theorem openEq_eq_false_of_normal {T : GTheory Sig} (hK : T.NamesKept) (hL : T.ConstructionLaws)
    {a b : Sig.GTermPattern}
    (hn : (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a b)
    (ha : a.constructorOnly = true ∧ a.wellFormed = true)
    (hb : b.constructorOnly = true ∧ b.wellFormed = true)
    (hab : (∃ x, a = .metaVar x) ∧ (∃ f bs, b = .func f bs) ∨
      (∃ f bs, a = .func f bs) ∧ (∃ x, b = .metaVar x)) :
    openEq T a b = false := by
  obtain ⟨hfa, hfb⟩ := normPat_eq_of_normal_eqTerm hK hL hn ha hb
  cases he : openEq T a b
  · rfl
  · have := normPat_eq_of_openEq he
    rw [hfa, hfb] at this
    subst this
    rcases hab with ⟨⟨x, rfl⟩, ⟨f, bs, h⟩⟩ | ⟨⟨f, bs, rfl⟩, ⟨x, h⟩⟩ <;> cases h

/-- **A group equation of the context with an unsorted metavariable of coefficient `1` or `-1`
has a move**: the search's solution for it (`groupSolutions`), the normal form `t` of `?y·r·l⁻¹`
from which `?y` cancels, or of `?y·l·r⁻¹`.  Over a carrier with the shape law (its group's
symbols are no destructors) and the construction laws, the solution applies no destructor and is
at its symbols' arities where the group's operation is binary and its inverse unary; the step
accepts it, since `?y · t⁻¹` and `l · r⁻¹` are equal open terms in a commutative group
(`openEq_divP_solution`); and its case, which replaces the equation by the definition of `?y`,
differs from the context where neither side of the equation is `?y`, or where a side that is `?y`
has the other side mention `?y` (`?0 = ?0·?0`, solved by `?0 = one`), which `t` does not. -/
theorem acceptedMoves_ne_nil_of_groupSolution {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hsh : Passes ShapeTest.scope ctx)
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hdef : isDefinition (groupSorted registry ctx) (l, r) = false)
    (hopen : openEq registry.theory l r = false)
    (hhead : (G.headed l || G.headed r) = true)
    {y : TermMetaId} (hy : y ∈ l.metas ++ r.metas) (hys : groupSorted registry ctx y = false)
    (hly : l = .metaVar y → y ∈ r.metas) (hry : r = .metaVar y → y ∈ l.metas)
    (hsol : y ∉ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas ∨
      y ∉ (normPat registry.theory (G.divP (.func G.op [.metaVar y, l]) r)).metas) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := groupSolveMove?_eq_none_of_rankedMoves hr
  have hlaw := (registry.theory.groups_sound G hG).1
  have hshG := hsearch.shapes.groups G hG
  have hpl := hsh _ hlr
  rw [Constraint.passes_eqTerm, Bool.and_eq_true] at hpl
  have hls : l.constructorOnly = true ∧ l.wellFormed = true :=
    ⟨GTermPattern.constructorOnly_of_scope hpl.1, GTermPattern.wellFormed_of_scope hpl.1⟩
  have hrs : r.constructorOnly = true ∧ r.wellFormed = true :=
    ⟨GTermPattern.constructorOnly_of_scope hpl.2, GTermPattern.wellFormed_of_scope hpl.2⟩
  have hex : ∃ c ∈ ctx, isEquationOf l r c = true := ⟨_, hlr, by simp [isEquationOf]⟩
  -- the search's solution for `?y`, in the orientation in which `?y` cancels
  have hgne : registry.theory.groups.isEmpty = false := by
    cases hgs : registry.theory.groups with
    | nil => rw [hgs] at hG; cases hG
    | cons _ _ => rfl
  suffices key : ∀ a b, ((a, b) = (l, r) ∨ (a, b) = (r, l)) →
      y ∉ (normPat registry.theory (G.divP (.func G.op [.metaVar y, b]) a)).metas →
      Reduction.solveFor a b y (normPat registry.theory (G.divP (.func G.op [.metaVar y, b]) a)) ∈
        groupSolutions registry.theory (groupSorted registry ctx) G l r → False by
    have hxs : y ∈ sortBy (fun a b => b.val ≤ a.val)
        ((l.metas ++ r.metas).eraseDups.filter (!groupSorted registry ctx ·)) := by
      rw [mem_sortBy]
      exact List.mem_filter.mpr ⟨List.mem_eraseDups.mpr hy, by simp [hys]⟩
    by_cases h1 : y ∈ (normPat registry.theory (G.divP (.func G.op [.metaVar y, r]) l)).metas
    · have h2 := hsol.resolve_left (not_not.mpr h1)
      exact key r l (.inr rfl) h2 (List.mem_filterMap.mpr ⟨y, hxs, by simp [h1, h2]⟩)
    · exact key l r (.inl rfl) h1 (List.mem_filterMap.mpr ⟨y, hxs, by simp [h1]⟩)
  intro a b hab hsol' hsols
  have has : a.constructorOnly = true ∧ a.wellFormed = true := by
    rcases hab with h | h <;> cases h <;> assumption
  have hbs : b.constructorOnly = true ∧ b.wellFormed = true := by
    rcases hab with h | h <;> cases h <;> assumption
  generalize ht : normPat registry.theory (G.divP (.func G.op [.metaVar y, b]) a) = t at hsol' hsols
  -- the search proposes it
  have hmem : Reduction.solveFor a b y t ∈ groupEquationMoves registry ctx := by
    unfold groupEquationMoves
    simp only [hgne, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨G, hG, List.mem_flatMap.mpr ⟨(l, r), ?_, ?_⟩⟩
    · refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hlr, rfl⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hdef, hopen⟩
    · simp only [hhead, ↓reduceIte]
      exact hsols
  unfold groupSolveMove? at hnone
  have h := List.findSome?_eq_none_iff.mp hnone _ (List.mem_append_left _ hmem)
  simp only at h
  have hdc : (Reduction.solveFor a b y t).dataChecked = true := by
    obtain ⟨hco, hwf⟩ := normPat_constructorOnly_wellFormed (T := registry.theory) hL
      (divP_solution_shape hshG hop hinv y has hbs).1 (divP_solution_shape hshG hop hinv y has hbs).2
    rw [ht] at hco hwf
    simp [Reduction.dataChecked, Reduction.dataPasses, GTermPattern.passes_noDestructor,
      GTermPattern.passes_wellFormed, hco, hwf]
  have hexab : ctx.any (isEquationOf a b) = true := by
    obtain ⟨c, hc, he⟩ := hex
    refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
    rcases hab with h | h <;> cases h
    · exact he
    · simp only [isEquationOf, Bool.or_eq_true] at he ⊢
      exact he.symm
  have hck : registry.theory.groups.any (fun G' => openEq registry.theory
      (G'.divP (.metaVar y) t) (G'.divP a b)) = true :=
    List.any_eq_true.mpr ⟨G, hG, ht ▸ openEq_divP_solution hlaw y a b⟩
  have hcont : t.metas.contains y = false := by
    cases hc : t.metas.contains y
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hsol'
  simp only [hdc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, checkSolveForReduction,
    hcont, hexab, hck, Bool.not_false, Bool.and_self, replacingMove?] at h
  split at h
  · rename_i heq
    obtain ⟨s, hs, hsm⟩ := toNormal_eqTerm_metaVar_metas registry.theory y t
    have hexab' : ∃ c ∈ ctx, isEquationOf a b c = true := List.any_eq_true.mp hexab
    -- the definition is neither orientation of the equation: a side that is `?y` has the other
    -- side mention `?y`, which `s` does not
    have hsl : ∀ {u v : Sig.GTermPattern}, (u = .metaVar y → y ∈ v.metas) →
        ¬ (GTermPattern.metaVar y = u ∧ s = v) := fun huv ⟨h₁, h₂⟩ =>
      hsol' (hsm y (h₂ ▸ huv h₁.symm))
    refine cons_filter_ne hexab' (a := Constraint.eqTerm (.metaVar y) s) ?_ ?_
    · rcases hab with h | h <;> cases h <;> unfold isEquationOf <;>
        refine Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_⟩ <;>
        simp only [Constraint.eqTerm, ne_eq, Constraint.formula.injEq, NNFFormula.atom.injEq,
          FormulaAtom.mEq.injEq, true_and] <;>
        first | exact hsl hly | exact hsl hry
    · have := beq_iff_eq.mp heq
      simpa [Supply.case, hs] using this
  · cases h

/-! ## The linear moves on a group equation -/

/-- **`?a · ?b⁻¹` applies no destructor and has its applications at their arities** where `a` and
`b` do, the group's operation and inverse are no destructors, and they are binary and unary. -/
theorem divP_shape {G : SymbolGroup Sig.toGTermSignature}
    (hd : Sig.isDestructor G.op = false ∧ G.inv.all (fun i => !Sig.isDestructor i) = true)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true ∧ a.wellFormed = true)
    (hb : b.constructorOnly = true ∧ b.wellFormed = true) :
    (G.divP a b).constructorOnly = true ∧ (G.divP a b).wellFormed = true := by
  obtain ⟨hdo, hdi⟩ := hd
  unfold SymbolGroup.divP
  cases hi : G.inv with
  | none =>
      simp [hdo, hop, ha, hb, GTerm.constructorOnly, GTerm.wellFormed]
  | some i =>
      have hdi' : Sig.isDestructor i = false := by simpa [hi] using hdi
      simp [hdo, hdi', hop, hinv i hi, ha, hb, GTerm.constructorOnly,
        GTerm.wellFormed]

/-- The metavariables of a power of a metavariable are that one. -/
theorem metas_groupZPow {G : SymbolGroup Sig.toGTermSignature} (y : TermMetaId) (n : Int) :
    ∀ m ∈ (groupZPow G (.metaVar y) n).metas, m = y := by
  have hpow : ∀ (p : Sig.GTermPattern), (∀ m ∈ p.metas, m = y) →
      ∀ k, ∀ m ∈ (groupPow1 G p k).metas, m = y := by
    intro p hp k
    induction k with
    | zero => exact hp
    | succ k ih =>
        intro m hm
        simp only [groupPow1, GTerm.metas, GTerm.metasList, List.mem_append,
          List.append_nil] at hm
        rcases hm with hm | hm
        · exact hp m hm
        · exact ih m (by simpa [GTerm.metas] using hm)
  unfold groupZPow
  split
  · refine hpow _ ?_ _
    split
    · intro m hm
      simpa [GTerm.metas, GTerm.metasList] using hm
    · intro m hm
      simpa [GTerm.metas] using hm
  · exact hpow _ (fun m hm => by simpa [GTerm.metas] using hm) _

/-- The metavariables of a power of a pattern are the pattern's. -/
theorem metas_groupZPow_sub {G : SymbolGroup Sig.toGTermSignature} {P : TermMetaId → Prop}
    {p : Sig.GTermPattern} (hp : ∀ m ∈ p.metas, P m) (n : Int) :
    ∀ m ∈ (groupZPow G p n).metas, P m := by
  have hpow : ∀ (p : Sig.GTermPattern), (∀ m ∈ p.metas, P m) →
      ∀ k, ∀ m ∈ (groupPow1 G p k).metas, P m := by
    intro p hp k
    induction k with
    | zero => exact hp
    | succ k ih =>
        intro m hm
        simp only [groupPow1, GTerm.metas, GTerm.metasList, List.mem_append,
          List.append_nil] at hm
        rcases hm with hm | hm
        · exact hp m hm
        · exact ih m (by simpa [GTerm.metas] using hm)
  unfold groupZPow
  split
  · refine hpow _ ?_ _
    split
    · intro m hm
      exact hp m (by simpa [GTerm.metas, GTerm.metasList] using hm)
    · exact hp
  · exact hpow _ hp _

/-- The metavariables of a product of powers of atoms are the atoms'. -/
theorem metas_groupProd_sub {G : SymbolGroup Sig.toGTermSignature} {P : TermMetaId → Prop} :
    ∀ (a : Sig.GTermPattern × Int) (rest : List (Sig.GTermPattern × Int)),
      (∀ m ∈ a.1.metas, P m) → (∀ e ∈ rest, ∀ m ∈ e.1.metas, P m) →
      ∀ m ∈ (groupProd G a rest).metas, P m
  | a, [], ha, _ => metas_groupZPow_sub ha a.2
  | a, b :: rest, ha, hr => by
      intro m hm
      simp only [groupProd, GTerm.metas, GTerm.metasList, List.mem_append,
        List.append_nil] at hm
      rcases hm with hm | hm
      · exact metas_groupZPow_sub ha a.2 m hm
      · exact metas_groupProd_sub b rest (hr b List.mem_cons_self)
          (fun e he => hr e (List.mem_cons_of_mem _ he)) m (by simpa [GTerm.metas] using hm)

/-- **The unit a root writes mentions no metavariable**: the open normal form of `?x · ?x⁻¹` does
not mention `?x`, over a carrier whose normal forms invent no name.  It has the value of
`?y · ?y⁻¹` for any other `?y`, the unit's, so it carries what that one carries
(`Carries.of_evalT`), and that one carries `?y` at most (`Carries.mem_metas`). -/
theorem not_mem_metas_normPat_divP_self {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    (hK : T.NamesKept) (hlaw : G.Law T.normTerm)
    (hco : ∀ y : TermMetaId,
      (G.divP (.metaVar y) (.metaVar y) : Sig.GTermPattern).constructorOnly = true)
    (x : TermMetaId) : x ∉ (normPat T (G.divP (.metaVar x) (.metaVar x))).metas := by
  intro hx
  have hy : Carries T x (G.divP (.metaVar ⟨x.val + 1⟩) (.metaVar ⟨x.val + 1⟩)) :=
    Carries.of_evalT (fun θ => by
      simp only [GTermPattern.evalT, SymbolGroup.divP_eval]
      rw [hlaw.inv_right, hlaw.inv_right]) hx
  have hm := Carries.mem_metas hK (hco _) hy
  unfold SymbolGroup.divP at hm
  cases hi : G.inv <;> simp [hi, GTerm.metas, GTerm.metasList] at hm <;>
    have := congrArg TermMetaId.val hm <;> simp at this

/-- **The term a root defines its metavariable by does not mention it**, over a carrier whose
normal forms invent no name: the product of the other atoms, which do not mention the root's
metavariable (`linearMove` leaves an equation alone otherwise), or the unit, the open normal form
of `?x · ?x⁻¹` (`not_mem_metas_normPat_divP_self`). -/
theorem not_mem_metas_of_linearMove_root {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}
    (hK : T.NamesKept) (hlaw : G.Law T.normTerm)
    (hco : ∀ y : TermMetaId,
      (G.divP (.metaVar y) (.metaVar y) : Sig.GTermPattern).constructorOnly = true)
    {sorted defined : TermMetaId → Bool} {l r : Sig.GTermPattern} {m : Reduction Sig}
    (h : linearMove T sorted defined G l r = some m) {l' r' b : Sig.GTermPattern} {x : TermMetaId}
    {g : Nat} (hm : m = .root l' r' (.metaVar x) b g) : x ∉ b.metas := by
  subst hm
  set cs := groupCoefs G (normPat T (G.divP l r)) with hcs
  unfold linearMove at h
  dsimp only at h
  rw [← hcs] at h
  split at h
  · cases h
  rename_i hguard
  split at h
  · cases h
  · rename_i x₀ g₀ hsort
    have hvars : linearVars sorted cs = [(x₀, g₀)] := by
      have hp := perm_sortBy (fun a b : TermMetaId × Int => decide (a.2.natAbs ≤ b.2.natAbs))
        (linearVars sorted cs)
      rw [hsort] at hp
      exact List.perm_singleton.mp hp.symm
    -- the other atoms do not mention `?x₀`
    have hoth : ∀ e ∈ linearOthers sorted cs, x₀ ∉ e.1.metas := by
      intro e he hxe
      apply hguard
      simp only [hvars, Bool.or_eq_true, List.any_eq_true]
      exact .inr ⟨e, he, by simpa using List.contains_iff_mem.mpr hxe⟩
    have hb : x₀ ∉ (linearRootTerm T G x₀ g₀ (linearOthers sorted cs)).metas := by
      generalize linearOthers sorted cs = os at hoth
      match os, hoth with
      | [], _ => exact not_mem_metas_normPat_divP_self hK hlaw hco x₀
      | o :: os, hoth =>
          intro hx
          rw [linearRootTerm] at hx
          exact metas_groupProd_sub (G := G) (P := fun m => m ≠ x₀) (o.1, -(o.2 / g₀))
            (os.map fun e => (e.1, -(e.2 / g₀)))
            (fun m hm hmx => hoth o List.mem_cons_self (hmx ▸ hm))
            (fun e he m hm hmx => by
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
              exact hoth e' (List.mem_cons_of_mem _ he') (hmx ▸ hm))
            x₀ hx rfl
    split at h
    · cases h
    split at h <;> cases h <;> exact hb
  · cases h

/-- **A group equation of the context whose linear move the search proposes has a move**, in a
torsion-free group (`linearMove`).  The move's data pass the search's tests, over a carrier with
the shape law and the construction laws, where the group's operation is binary and its inverse
unary (`SearchNames.linearMove_dataPasses`).  The step accepts a change of variables, whose
metavariables are
the equation's and so below the supply, and a root, whose comparison holds in every commutative
group (`openEq_of_linearMove_root`).  The case of a change of variables adds a definition, and
that of a root replaces the equation by the definition of an unsorted metavariable `?x` by a term
that does not mention it, over a carrier whose normal forms invent no name
(`not_mem_metas_of_linearMove_root`).  That definition is not the equation where no side is an
unsorted metavariable the other side does not mention (`hsides`): `?0 = inv(?0)`, whose root is
`?0 = one`, has one. -/
theorem acceptedMoves_ne_nil_of_linearMove {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hsearch : SearchFacts registry) (hL : registry.theory.ConstructionLaws)
    (hK : registry.theory.NamesKept)
    (hb : next.Bounds ctx) (hsh : Passes ShapeTest.scope ctx)
    {G : SymbolGroup Sig.toGTermSignature} (hG : G ∈ registry.theory.groups)
    (htf : registry.theory.torsionFree G = true)
    (hop : Sig.funArity G.op = 2) (hinv : ∀ i, G.inv = some i → Sig.funArity i = 1)
    {l r : Sig.GTermPattern} (hlr : Constraint.eqTerm l r ∈ ctx)
    (hdef : isDefinition (groupSorted registry ctx) (l, r) = false)
    (hopen : openEq registry.theory l r = false)
    (hhead : (G.headed l || G.headed r) = true)
    (hsides : ∀ y, groupSorted registry ctx y = false →
      (l = .metaVar y → y ∈ r.metas) ∧ (r = .metaVar y → y ∈ l.metas))
    {m : Reduction Sig}
    (hm : linearMove registry.theory (groupSorted registry ctx)
      (hasDef (ctxDefs registry.theory ctx)) G l r = some m) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  rw [acceptedMoves_eq_rankedMoves]
  intro hr
  have hnone := nameTermMove?_eq_none_of_rankedMoves hr
  have hlaw := (registry.theory.groups_sound G hG).1
  have hshG := hsearch.shapes.groups G hG
  have hpl := hsh _ hlr
  rw [Constraint.passes_eqTerm, Bool.and_eq_true] at hpl
  have hls : l.constructorOnly = true ∧ l.wellFormed = true :=
    ⟨GTermPattern.constructorOnly_of_scope hpl.1, GTermPattern.wellFormed_of_scope hpl.1⟩
  have hrs : r.constructorOnly = true ∧ r.wellFormed = true :=
    ⟨GTermPattern.constructorOnly_of_scope hpl.2, GTermPattern.wellFormed_of_scope hpl.2⟩
  have hgne : registry.theory.groups.isEmpty = false := by
    cases hgs : registry.theory.groups with
    | nil => rw [hgs] at hG; cases hG
    | cons _ _ => rfl
  -- the search proposes it
  have hmem : m ∈ linearMoves registry ctx := by
    unfold linearMoves
    simp only [hgne, Bool.false_eq_true, ↓reduceIte]
    refine List.mem_flatMap.mpr ⟨G, List.mem_filter.mpr ⟨hG, htf⟩,
      List.mem_filterMap.mpr ⟨(l, r), ?_, ?_⟩⟩
    · refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, hlr, rfl⟩, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨hdef, hopen⟩
    · simp only [hhead, ↓reduceIte]
      exact hm
  -- its data pass the search's tests
  have hn := normPat_constructorOnly_wellFormed (T := registry.theory) hL
    (divP_shape hshG hop hinv hls hrs).1 (divP_shape hshG hop hinv hls hrs).2
  have hu : ∀ x : TermMetaId,
      (normPat registry.theory (G.divP (.metaVar x) (.metaVar x))).constructorOnly = true ∧
      (normPat registry.theory (G.divP (.metaVar x) (.metaVar x))).wellFormed = true := fun x =>
    normPat_constructorOnly_wellFormed (T := registry.theory) hL
      (divP_shape hshG hop hinv ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1
      (divP_shape hshG hop hinv ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).2
  have hdc : m.dataChecked = true := by
    unfold Reduction.dataChecked
    rw [Bool.and_eq_true]
    have hinvd : ∀ i, G.inv = some i → ShapeTest.noDestructor.app i 1 = true := fun i hi => by
      have := hshG.2
      rw [hi] at this
      simpa using this
    exact ⟨SearchNames.linearMove_dataPasses (P := (.noDestructor : ShapeTest Sig)) (by simp [hshG.1]) hinvd
        (by rw [GTermPattern.passes_noDestructor]; exact hn.1)
        (fun x => by rw [GTermPattern.passes_noDestructor]; exact (hu x).1) hm,
      SearchNames.linearMove_dataPasses (P := .wellFormed) (by simp [hop])
        (fun i hi => by simp [hinv i hi])
        (by rw [GTermPattern.passes_wellFormed]; exact hn.2)
        (fun x => by rw [GTermPattern.passes_wellFormed]; exact (hu x).2) hm⟩
  unfold nameTermMove? at hnone
  have h := List.findSome?_eq_none_iff.mp hnone m
    (List.mem_filter.mpr ⟨List.mem_append_left _ hmem, hdc⟩)
  have hex : ∃ c ∈ ctx, isEquationOf l r c = true := ⟨_, hlr, by simp [isEquationOf]⟩
  rcases linearMove_cases hm with ⟨x, f, s, rfl⟩ | ⟨l', r', a, b, g, rfl⟩
  · obtain ⟨rfl, hx, y, n, rfl, hy⟩ := linearMove_changeVar hm rfl
    have hlt : ∀ z ∈ l.metas ++ r.metas, z.val < next.term := fun z hz =>
      hb.term_lt hlr (by simpa [Constraint.eqTerm, Constraint.termMetas, NNFFormula.termMetas,
        NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.termMetas] using hz)
    have hxk : (x != (⟨next.term⟩ : TermMetaId)) = true := by
      have := hlt x hx
      simp only [bne_iff_ne, ne_eq]
      intro hk
      rw [hk] at this
      exact Nat.lt_irrefl _ this
    have hsk : (groupZPow G (.metaVar y) n).metas.contains ⟨next.term⟩ = false := by
      cases hc : (groupZPow G (.metaVar y) n).metas.contains ⟨next.term⟩
      · rfl
      · have := metas_groupZPow y n _ (List.contains_iff_mem.mp hc)
        have hy' := hlt y hy
        rw [← this] at hy'
        exact absurd hy' (Nat.lt_irrefl _)
    have hop' : registry.theory.groups.any (·.op == G.op) = true :=
      List.any_eq_true.mpr ⟨G, hG, by simp⟩
    simp only [checkChangeVarReduction, hxk, hsk, hop', Bool.not_false, Bool.and_self,
      ↓reduceIte] at h
    split at h
    · rename_i heq
      have := congrArg List.length (beq_iff_eq.mp heq)
      simp [Supply.case] at this
    · cases h
  · obtain ⟨hcmp, hg, hor, x, rfl, hx⟩ := openEq_of_linearMove_root hlaw hm rfl
    have hexab : ctx.any (isEquationOf l' r') = true := by
      obtain ⟨c, hc, he⟩ := hex
      refine List.any_eq_true.mpr ⟨c, hc, ?_⟩
      rcases hor with h | h <;> cases h
      · exact he
      · simp only [isEquationOf, Bool.or_eq_true] at he ⊢
        exact he.symm
    have hck : registry.theory.groups.any (fun G' => registry.theory.torsionFree G' &&
        openEq registry.theory (G'.divP l' r') (G'.powP (G'.divP (.metaVar x) b) g)) = true :=
      List.any_eq_true.mpr ⟨G, hG, by simp [htf, hcmp]⟩
    simp only [checkRootReduction, decide_eq_true hg, hexab, hck, Bool.and_self,
      ↓reduceIte] at h
    split at h
    · rename_i heq
      obtain ⟨s, hs, hsm⟩ := toNormal_eqTerm_metaVar_metas registry.theory x b
      have hexab' : ∃ c ∈ ctx, isEquationOf l' r' c = true := List.any_eq_true.mp hexab
      -- the root's definition is neither orientation of the equation: its right side does not
      -- mention `?x`, which the other side of an equation with the side `?x` does
      have hxs : x ∉ s.metas := fun h' => not_mem_metas_of_linearMove_root hK hlaw
        (fun _ => (divP_shape hshG hop hinv ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1) hm rfl (hsm x h')
      have hne : ∀ {u v : Sig.GTermPattern}, (u = .metaVar x → x ∈ v.metas) →
          Constraint.eqTerm (.metaVar x) s ≠ Constraint.eqTerm u v := by
        intro u v huv he
        simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
          FormulaAtom.mEq.injEq, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        exact hxs (huv rfl)
      obtain ⟨hlx, hrx⟩ := hsides x hx
      refine cons_filter_ne hexab' (a := Constraint.eqTerm (.metaVar x) s) ?_ ?_
      · unfold isEquationOf
        rcases hor with h | h <;> cases h <;>
          refine Bool.or_eq_false_iff.mpr ⟨beq_eq_false_iff_ne.mpr ?_, beq_eq_false_iff_ne.mpr ?_⟩ <;>
          first | exact hne hlx | exact hne hrx
      · have := beq_iff_eq.mp heq
        simpa [Supply.case, hs] using this
    · cases h

end Tamalean.Metatheory.Refutation.Search
