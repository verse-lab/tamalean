module

public import Tamalean.Metatheory.Search.Completeness
public import Tamalean.Metatheory.Search.GroundProgress

/-!
# Sort conditions and the check's failures at the heads of ground equations

The cases of `GroundProgress.lean` at the level of the solved check's failures, and the sort
conditions at the ground heads, which read the closers of sort conditions (`SortUndecided`,
`SortsClosed`, `leafCloses_of_sort'`) and the eager resolution of equations (`resolved_of_eager`)
of `Completeness.lean`.  The progress statement reads the equations' cases directly
(`equation_residual`), so `GroundProgress.lean` comes before `Completeness.lean`, and these cases
after it.

* **a sort condition** the leaf does not meet is closed (`leafCloses_of_groundSort`): on an
  application of a rule head by `variantSortClash` (both variants of the head's table have a
  head), on a right-hand side's constant by `atomDistinctClash` (its normal form is an
  application) (`leafCloses_of_groundSortUndecided`), and at a base's head by the base's closers
  (the hook).  So the closers judge every sort condition (`sortsClosed_of_ground`), which is what
  `resolved_of_eager` reads of the carrier.  The progress statement does not read these: over
  every carrier, a sort condition at a head where the carrier is not argument-wise is closed, has
  a move, or is a residual case (`sort_residual`), by the same two closers
  (`variantSortClash_of_headed`, `atomDistinctClash_of_nullary`);
* **an equation failure** at a leaf without a move is answered by the base's progress cases or is
  a residual case (`groundEquation_of_failure`), where the sort conditions at the base's heads are
  closed; the progress statement reads instead `groundEquation_of_noMove` with the sort
  conditions' residual cases, and reads a side an irreducible pattern denotes only modulo the
  theory as a residual case of the normal-form conditions (`equation_residual`,
  `EquationResidual`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.Refutation.Search.FormulaMoves
  Tamalean.Metatheory.Refutation.Search.AttackerMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Sort conditions at the ground heads -/

/-- A sort condition of the context is among its sort conditions. -/
theorem mem_sortConds {ctx : Ctx Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ ctx) : c ∈ sortConds ctx :=
  List.mem_filterMap.mpr ⟨_, hc, rfl⟩

/-- **A sort condition at a head of the base**: after the definitions, its term is an application
of one of the base's heads `B`.  The progress cases of the base answer it. -/
@[expose] def SortAtBase (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (B : Sig.FunSym → Bool) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Prop :=
  match resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) with
  | .func f _ => B f = true
  | .metaVar _ | .fresh _ | .const _ => False

/-- A base without heads has no sort condition at one. -/
theorem not_sortAtBase_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry] {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} : ¬SortAtBase registry (fun _ => false) ctx c := by
  unfold SortAtBase
  split <;> simp

/-- **A sort condition whose term the closers by argument-wise heads do not judge is closed**,
over a carrier with ground equations, in a context without destructors, where its term is at
none of the base's heads: after the definitions its term is an application of a ground head.  Of
a rule head, every variant of the head's table has a result with a head, the right-hand side's
or the head's own, so `variantSortClash` closes it; of a right-hand-side head, it is a constant
whose normal form is an application, which `atomDistinctClash` closes (`openSortClash`). -/
theorem leafCloses_of_groundSortUndecided {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool}
    (hG : GroundHeads registry.theory G B) {ctx : Ctx Sig}
    (hsh : Passes ShapeTest.scope ctx) {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ readCtx ctx) (hu : SortUndecided registry ctx c)
    (hB : ¬SortAtBase registry B ctx c) :
    leafCloses registry ctx = true := by
  have hco : (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c)).constructorOnly =
        true := by
    refine (hsh.expand.resolveN_constructorOnly registry.theory _ ?_ :)
    have := Constraint.constructorOnly_of_scope (hsh.expand _ hc)
    cases c <;> exact this
  have hwf : (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c)).wellFormed =
        true := by
    refine (hsh.expand.resolveN_wellFormed registry.theory _ ?_ :)
    have := Constraint.wellFormed_of_scope (hsh.expand _ hc)
    cases c <;> exact this
  unfold SortUndecided at hu
  unfold SortAtBase at hB
  generalize hq : resolveN (ctxDefs registry.theory (readCtx ctx))
    ((ctxDefs registry.theory (readCtx ctx)).length + 1) (condPattern c) = q at hu hco hwf hB
  cases q with
  | metaVar _ | fresh _ | const _ => exact hu.elim
  | func f as =>
      simp only at hu hB
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_true'] at hco
      simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at hwf
      cases hr : G.hasRule f
      · -- a right-hand-side head: a constant, whose normal form is an application
        have hrhs : G.isRhsHead f = true := by
          cases h : G.isRhsHead f
          · simp [headKept, hG.argwise f hco.1 hr h (by simpa using hB)] at hu
          · rfl
        obtain ⟨h0, -, hn⟩ := hG.rhsHead f hrhs
        have has : as = [] := List.eq_nil_of_length_eq_zero (hwf.1.trans h0)
        subst has
        have hcl : atomDistinctClash registry (readCtx ctx) = true := by
          unfold atomDistinctClash
          refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨c, mem_sortConds hc, ?_⟩))
          simp [openSortClash, hq, pairwiseDistinct, hn, isApp, GTerm.freshCeil,
            GTerm.freshCeilList]
        rw [leafCloses_eq]
        simp [hcl]
      · -- a rule head: its table's variants both have a head
        obtain ⟨r, hrf⟩ := G.hasRule_iff.mp hr
        obtain ⟨hrm, rfl⟩ := G.ruleFor_some hrf
        obtain ⟨-, har, htab⟩ := hG.ruleHead r hrm
        obtain ⟨d, hd⟩ := hG.rhs r hrm
        obtain ⟨-, -, hdn⟩ := hG.rhsHead d (G.isRhsHead_of_mem hrm hd)
        have hcl : variantSortClash registry (readCtx ctx) = true := by
          unfold variantSortClash
          refine List.any_eq_true.mpr ⟨c, mem_sortConds hc, ?_⟩
          simp only [hq, hwf.1.trans har, htab]
          simp [GroundRules.ruleVariants, variantArgHead, hd, hdn, headOf, GroundRules.bareApp]
        rw [leafCloses_eq]
        simp [hcl]

/-- **The sort conditions of a leaf without destructors over a carrier with ground equations are
judged by the closers**, where those at the base's heads are (`hbase`): at a ground head, by
`leafCloses_of_groundSortUndecided`. -/
theorem sortsClosed_of_ground {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B) {ctx : Ctx Sig}
    (hsh : Passes ShapeTest.scope ctx)
    (hbase : ∀ c, Constraint.termCondition c ∈ readCtx ctx → SortUndecided registry ctx c →
      SortAtBase registry B ctx c → leafCloses registry ctx = true) :
    SortsClosed registry ctx := fun c hc hu => by
  by_cases hB : SortAtBase registry B ctx c
  · exact hbase c hc hu hB
  · exact leafCloses_of_groundSortUndecided hG hsh hc hu hB

/-! ## The failures of the solved check at the ground heads -/

/-- **A sort failure is closed**, over a carrier with ground equations, at a leaf without
destructors, where the sort conditions at the base's heads are (`hbase`): a sort condition of the
leaf it does not meet is closed by the closers of names and argument-wise heads
(`leafCloses_of_sort`) or by those at the ground heads (`leafCloses_of_groundSortUndecided`).  The
case of `sort` in `SearchReachable.move_of_unsolved`, after `sort_of_firstFailure`. -/
theorem leafCloses_of_groundSort {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {G : GroundRules Sig.toGTermSignature} {B : Sig.FunSym → Bool}
    (hG : GroundHeads registry.theory G B) {ctx : Ctx Sig}
    (hsh : Passes ShapeTest.scope ctx) {cert : Certificate Sig}
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ readCtx ctx)
    (hm : sortMet (View.of registry (readCtx ctx) cert) c = false)
    (hbase : ∀ c, Constraint.termCondition c ∈ readCtx ctx → SortUndecided registry ctx c →
      SortAtBase registry B ctx c → leafCloses registry ctx = true) :
    leafCloses registry ctx = true :=
  leafCloses_of_sort' hc hm (sortsClosed_of_ground hG hsh hbase)

/-- **An equation failure at a leaf without a move is answered by the base's progress cases or is
a residual case**, over a carrier with ground equations over a base with heads `B`, where the
search substitutes definitions: the case of `equation` in `SearchReachable.move_of_unsolved`.  The
equation's sides are left alone by the definitions (`resolved_of_eager`, whose sort conditions the
closers at the ground heads judge, and the base's at its heads, `hbaseSort`), so
`groundEquation_of_noMove` applies. -/
theorem groundEquation_of_failure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {G : GroundRules Sig.toGTermSignature}
    {B : Sig.FunSym → Bool} (hG : GroundHeads registry.theory G B)
    (he : D.eagerSubstitution = true) {l : OpenLeaf Sig}
    (hb : l.next.Bounds l.ctx) (hsh : Passes ShapeTest.scope l.ctx)
    (hnorm : EqSidesNormal registry l.ctx) (hopen : leafCloses registry l.ctx = false)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = []) {cert : Certificate Sig}
    {a b : Sig.GTermPattern}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.equations (.equation a b)))
    {Res : Prop}
    (hbaseSort : ∀ c, Constraint.termCondition c ∈ readCtx l.ctx →
      SortUndecided registry l.ctx c → SortAtBase registry B l.ctx c →
      leafCloses registry l.ctx = true)
    (hbase : ∀ n, (∀ k < n, ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
        equated registry (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
        sizeOf (resolvedIn registry l.ctx p) + sizeOf (resolvedIn registry l.ctx q) ≤ k → Res) →
      ∀ p q, Constraint.eqTerm p q ∈ readCtx l.ctx →
        equated registry (ctxDefs registry.theory (readCtx l.ctx))
          ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) p q = false →
        resolvedIn registry l.ctx p = p → resolvedIn registry l.ctx q = q →
        checkDecomposeTermEqReduction registry l.next l.ctx p q = none →
        HeadsClash registry l.ctx p q = false →
        (∃ f as, (p = .func f as ∨ q = .func f as) ∧ B f = true) →
        sizeOf p + sizeOf q ≤ n → Res)
    (hbaseOccurs : ∀ m R, (Constraint.eqTerm (.metaVar m) R ∈ readCtx l.ctx ∨
        Constraint.eqTerm R (.metaVar m) ∈ readCtx l.ctx) →
      equated registry (ctxDefs registry.theory (readCtx l.ctx))
        ((ctxDefs registry.theory (readCtx l.ctx)).length + 1) (.metaVar m) R = false →
      resolvedIn registry l.ctx (.metaVar m) = .metaVar m → resolvedIn registry l.ctx R = R →
      R ≠ .metaVar m → occursPair registry.theory.argwise (.metaVar m) R = false →
      (∃ f as, R = .func f as ∧ B f = true) → Res)
    (hground : GroundResidual registry l.ctx l.memo → Res)
    (hcovered : ∀ s f is, CoveredModulo registry l.ctx s f is → Res)
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) : Res := by
  obtain ⟨hab, hne⟩ := equation_of_firstFailure hff
  exact groundEquation_of_noMove hG hm hopen hsh hnorm hb
    (fun _ _ hp hne' => resolved_of_eager he (sortsClosed_of_ground hG hsh hbaseSort) hopen hm hp
      hne')
    hbase hbaseOccurs hground hcovered hk _ a b hab hne le_rfl

/-- **Over a base without heads of its own, an equation failure at a leaf without a move is a
residual case** (`groundEquation_of_failure`, whose hooks at the base's heads are vacuous), or a
side an irreducible pattern of the leaf denotes only modulo the theory (`CoveredModulo`), as for
`builtins: signing` over free constructors. -/
theorem groundEquation_of_failure_free {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {G : GroundRules Sig.toGTermSignature}
    (hG : GroundHeads registry.theory G fun _ => false)
    (he : D.eagerSubstitution = true) {l : OpenLeaf Sig}
    (hb : l.next.Bounds l.ctx) (hsh : Passes ShapeTest.scope l.ctx)
    (hnorm : EqSidesNormal registry l.ctx) (hopen : leafCloses registry l.ctx = false)
    (hm : acceptedMoves registry D l.ctx l.memo l.next = []) {cert : Certificate Sig}
    {a b : Sig.GTermPattern}
    (hff : firstFailure registry D lemmas l.ctx cert l.next = some (.equations (.equation a b)))
    (hk : ∀ V ∈ registry.theory.variants, ∀ c ∈ V.cases, c.mayKeep = false) :
    GroundResidual registry l.ctx l.memo ∨ ∃ s f is, CoveredModulo registry l.ctx s f is :=
  groundEquation_of_failure hG he hb hsh hnorm hopen hm hff
    (fun _ _ _ h => absurd h not_sortAtBase_nil)
    (fun _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, h⟩ _ => nomatch h)
    (fun _ _ _ _ _ _ _ _ ⟨_, _, _, h⟩ => nomatch h) .inl (fun s f is h => .inr ⟨s, f, is, h⟩) hk

end Tamalean.Metatheory.Refutation.Search
