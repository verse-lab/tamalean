module

public import Tamalean.Core.Search.Invariant.Decompositions
public import Tamalean.Core.Search.Invariant.Shape
public import Tamalean.Core.Search.ReachedSound
import Tamalean.Core.Proof.Checker.SolveForSound
import Tamalean.Core.Proof.Checker.GroupMovesSound
import Tamalean.Core.Proof.Checker.DefVariantsSound
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Proof.Constraints.IrreducibleSound
import Tamalean.Core.Theory.GroupsSound
import Tamalean.Core.Theory.VariantsSound
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.RedundancyCheckerSound

/-!
# The reductions of an equational theory that replace a constraint

Five reductions of an equational theory drop a constraint of their context and put in front what
implies it (`Replaced`, `ReplaceFits`):

* `solveFor l r x t` replaces the equation `l = r` of a group by the definition `?x = t`, which
  implies it back by the group's law (`solveFor_replaced`);
* `root l r a b g` replaces the equation `l = r` of a torsion-free group by its root `a = b`,
  which implies it back by the group's law (`root_replaced`);
* `defVariants x t` replaces the definition of `?x` by `t` by the case of a variant of the
  application `t` resolves to, by the definitions of the context it keeps
  (`defVariants_replaced`);
* `variants l r` replaces the equations that hold the pair `l = r` by their other argument-wise
  pairs and the case of a variant of the application `l` resolves to, by the definitions of the
  context it keeps, whose equation of the result with `r` and those pairs imply them back
  (`variants_replaced`, `splitOffPair_solves`);
* `sortVariants c` replaces the sort condition `c` on a term by the case of a variant of the
  application the term resolves to, with the condition on the variant's result
  (`sortVariants_replaced`);
* `nameTerm c` replaces the sort condition `c` on a group term by the same condition on a new
  metavariable `?k`, with the equation of the term with `?k`, which give `?k` the term's normal
  form (`nameTerm_replaced`).

A variant's case implies what it replaces where the table says what the application is
(`TableLaws.sound`): its equations of the arguments and its side equations give the application
the normal form of the variant's result (`variant_result`), which the case equates with the
replaced definition's metavariable, or gives the replaced sort.  Its patterns pass the shape tests
of the scope where the table's do (`TableLaws.shaped`) and the context's do.

With them, every case of every reduction is pieces in front of its context, a rewrite of it or a
replacement of some of its constraints (`checkReductionFrom_decomposition`), the moves of a group
included (the split of two atoms of a group equation is pieces, `splitGroupAtoms_decomposition`),
and an invariant that every piece, the substitution and the replacements keep, and that is kept
respelled (`LocalInv.Respells`: the checker writes what it adds in normal form), holds of every
context the checker reaches from a seed it holds of (`Reached.holds`), over every carrier.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The case of a variant -/

/-- Two lists of one length whose zip relates their elements by `f` and `g` have the same
images. -/
theorem variant_map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length →
      (∀ a b, (a, b) ∈ as.zip bs → f a = g b) → as.map f = bs.map g
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h a b (by simp), variant_map_eq_of_zip (by simpa using hl)
        fun x y hxy => h x y (List.mem_cons_of_mem _ hxy)⟩

/-- **The application a table splits has the normal form of a variant's result**, under a
valuation that gives the arguments the normal forms of the variant's argument patterns and
satisfies its side equations, where the table says what the application is (`TableLaws.sound`)
and the variant has the symbol's number of arguments (`TableLaws.shaped`). -/
theorem variant_result {registry : GRuleRegistry Sig} (hT : TableLaws registry)
    {f : Sig.FunSym} {args : List Sig.GTermPattern} {V : SymbolVariants Sig.toGTermSignature}
    (hV : variantsOf registry.theory f args.length = some V)
    {c : Variant Sig.toGTermSignature} (hc : c ∈ V.cases) {k : Nat} {θ : Sig.TermValuation}
    (hargs : ∀ a b, (a, b) ∈ args.zip
        (c.args.map (·.subst (variantSubst registry.theory k c.args args))) →
      registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ))
    (hside : ∀ e ∈ c.eqs,
      registry.theory.normTerm ((e.1.subst (variantSubst registry.theory k c.args args)).eval θ) =
        registry.theory.normTerm ((e.2.subst (variantSubst registry.theory k c.args args)).eval θ)) :
    registry.theory.normTerm ((GTermPattern.func f args).eval θ) =
      registry.theory.normTerm
        ((c.result.subst (variantSubst registry.theory k c.args args)).eval θ) := by
  have hVmem := List.mem_of_find?_eq_some hV
  have hVf := List.find?_some hV
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hVf
  obtain ⟨hsym, harity⟩ := hVf
  have hlen := (hT.shaped V hVmem c hc).1
  have hs := hT.sound V hVmem c hc (fun m => (variantSubst registry.theory k c.args args m).eval θ)
    fun e he => by
      have := hside e he
      rwa [GTermPattern.eval_subst, GTermPattern.eval_subst] at this
  rw [GTermPattern.eval_subst, ← hs, hsym, GTermPattern.eval_func]
  refine registry.theory.normFunc_congr _ _ _ ?_
  rw [List.map_map, List.map_map]
  refine variant_map_eq_of_zip (by rw [hlen, harity]) fun a b hab => ?_
  have := hargs a (b.subst (variantSubst registry.theory k c.args args)) (by
    rw [List.zip_map_right]
    exact List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
  simp only [Function.comp_apply]
  rw [this, GTermPattern.eval_subst]

/-- **The constraints a variant's case puts in front, but its last, pass the shape tests of the
scope**, where the arguments do and the table's patterns do: the equations of the arguments with
the variant's argument patterns, its side equations and its normal-form conditions. -/
theorem variantFront_passes {T : GTheory Sig} {k : Nat} {args : List Sig.GTermPattern}
    {c : Variant Sig.toGTermSignature} (hargs : ∀ a ∈ args, a.passes ShapeTest.scope = true)
    (hc : ∀ p ∈ c.patterns, p.passes ShapeTest.scope = true) :
    ∀ d ∈ ((args.zip (c.args.map (·.subst (variantSubst T k c.args args)))).filter
          fun ap => !decide (ap.1 = ap.2)).map (fun ap => Constraint.eqTerm ap.1 ap.2)
        ++ c.eqs.map (fun e => Constraint.eqTerm (e.1.subst (variantSubst T k c.args args))
          (e.2.subst (variantSubst T k c.args args)))
        ++ c.normal.map (fun p => Constraint.irreducible (p.subst (variantSubst T k c.args args))),
      d.passes ShapeTest.scope = true := by
  have hθ := variantSubst_passes (T := T) (k := k) (cargs := c.args) hargs
  intro d hd
  simp only [List.mem_append] at hd
  rcases hd with (hd | hd) | hd
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hd
    rw [List.zip_map_right] at hab
    obtain ⟨⟨a', p⟩, hap, he⟩ := List.mem_map.mp (List.mem_filter.mp hab).1
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Constraint.passes_eqTerm, Bool.and_eq_true]
    exact ⟨hargs a' (List.of_mem_zip hap).1, GTermPattern.passes_subst hθ p
      (hc p (Variant.mem_patterns_of_args (List.of_mem_zip hap).2))⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    rw [Constraint.passes_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.passes_subst hθ _ (hc _ (Variant.mem_patterns_of_eqs he).1),
      GTermPattern.passes_subst hθ _ (hc _ (Variant.mem_patterns_of_eqs he).2)⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact GTermPattern.passes_subst hθ p (hc p (Variant.mem_patterns_of_normal hp))

/-- **Under a valuation that gives the two sides of every equation of a variant's case one normal
form, the application has the normal form of the variant's result** (`variant_result`). -/
theorem variant_result_of_eqs {registry : GRuleRegistry Sig} (hT : TableLaws registry)
    {f : Sig.FunSym} {args : List Sig.GTermPattern} {V : SymbolVariants Sig.toGTermSignature}
    (hV : variantsOf registry.theory f args.length = some V)
    {c : Variant Sig.toGTermSignature} (hc : c ∈ V.cases) {k : Nat} {θ : Sig.TermValuation}
    {C : Ctx Sig}
    (hfront : ∀ d ∈ ((args.zip (c.args.map (·.subst (variantSubst registry.theory k c.args args)))).filter
          fun ap => !decide (ap.1 = ap.2)).map (fun ap => Constraint.eqTerm ap.1 ap.2)
        ++ c.eqs.map (fun e => Constraint.eqTerm (e.1.subst (variantSubst registry.theory k c.args args))
          (e.2.subst (variantSubst registry.theory k c.args args))), d ∈ C)
    (heqs : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ C →
      registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ)) :
    registry.theory.normTerm ((GTermPattern.func f args).eval θ) =
      registry.theory.normTerm
        ((c.result.subst (variantSubst registry.theory k c.args args)).eval θ) := by
  refine variant_result hT hV hc (fun a b hab => ?_) fun e he => ?_
  · by_cases h : a = b
    · rw [h]
    · exact heqs a b (hfront _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨(a, b), List.mem_filter.mpr ⟨hab, by simpa using h⟩, rfl⟩)))
  · exact heqs _ _ (hfront _ (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))

/-! ## What a replacement adds, in normal form

A replacement writes what it adds in normal form (`Supply.case`).  A constraint in normal form
keeps its category and its shape (`DataPass.normNodeTerm`), its equations have the values of the
constraint's, and it holds where the constraint does (`Constraint.holds_toNormal`): so a
replacement that fits with what it adds as given fits with it in normal form
(`ReplaceFits.map_toNormal`). -/

/-- A constraint in normal form is a last position where the constraint is one. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.isLast_toNormal (T : GTheory Sig)
    (c : Constraint Sig) : (c.toNormal T).isLast = c.isLast := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c <;> rfl

/-- A constraint in normal form has the constraint's category. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.cat_toNormal (T : GTheory Sig)
    (c : Constraint Sig) : (c.toNormal T).cat = c.cat := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c with
    | formula φ =>
        cases φ with
        | atom b a =>
            cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
        | _ => rfl
    | _ => rfl

/-- A term with its largest subterms without a bound variable in normal form passes the test
where the term does, and where the data do (`DataPass.normNodeTerm`). -/
theorem DataPass.normFree {P : ShapeTest Sig} (hdata : DataPass P) (T : GTheory Sig)
    (bound : List TermMetaId) : ∀ {p : Sig.GTermPattern}, p.passes P = true →
      (p.normFree T bound).passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp
      by_cases h : (GTermPattern.func f args).metas.any bound.contains = true
      · rw [GTermPattern.normFree_func_of_bound T h]
        simp only [GTermPattern.passes_func, List.length_map, Bool.and_eq_true, List.all_eq_true,
          List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hp ⊢
        exact ⟨hp.1, fun q hq => ih q hq (hp.2 q hq)⟩
      · rw [GTermPattern.normFree_of_free T (Bool.eq_false_iff.mpr h)]
        exact hdata.normNodeTerm T hp
  | metaVar _ =>
      intro hp
      rw [GTermPattern.normFree]
      split
      · exact hp
      · exact hdata.normNodeTerm T hp
  | fresh _ | const _ =>
      intro hp
      rw [GTermPattern.normFree]
      exact hdata.normNodeTerm T hp

/-- An action so read passes the test where the action does. -/
theorem DataPass.actionNormFree {P : ShapeTest Sig} (hdata : DataPass P) (T : GTheory Sig)
    (bound : List TermMetaId) {A : GActionPattern Sig} (h : A.passes P = true) :
    (A.normFree T bound).passes P = true := by
  cases A with
  | ProtoAction a args =>
      simp only [GActionPattern.normFree, GActionPattern.passes_ProtoAction, List.length_map,
        Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at h ⊢
      exact ⟨h.1, fun a ha => hdata.normFree T bound (h.2 a ha)⟩
  | _ => exact hdata.normFree T bound h

/-- A formula in normal form passes a test of the data where the formula does. -/
theorem _root_.Tamalean.Core.NNFFormula.passes_toNormal {P : ShapeTest Sig} (hdata : DataPass P)
    (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), φ.passes P = true →
      (φ.toNormal T bound).passes P = true
  | .tt, _, h | .ff, _, h => h
  | .atom b a, bound, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal]
          exact hdata.actionNormFree T bound h
      | mEq l r =>
          simp only [NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
            Bool.and_eq_true] at h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal, NNFFormula.passes,
            FormulaAtom.toTrace, TraceFormula.passes, hdata.normFree T bound h.1,
            hdata.normFree T bound h.2, Bool.and_self]
      | tLt i j => exact h
      | tEq i j => exact h
  | .and l r, bound, h | .or l r, bound, h => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [NNFFormula.toNormal, NNFFormula.passes, l.passes_toNormal hdata T bound h.1,
        r.passes_toNormal hdata T bound h.2, Bool.and_self]
  | .allM _ x f, bound, h | .exM _ x f, bound, h => f.passes_toNormal hdata T (x :: bound) h
  | .allT _ f, bound, h | .exT _ f, bound, h => f.passes_toNormal hdata T bound h

/-- **A constraint in normal form passes a test of the data where the constraint does.** -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.passes_toNormal {P : ShapeTest Sig}
    (hdata : DataPass P) (T : GTheory Sig) {c : Constraint Sig} (h : c.passes P = true) :
    (c.toNormal T).passes P = true := by
  unfold Constraint.toNormal
  split
  · exact h
  · cases c with
    | formula φ | solved φ => exact φ.passes_toNormal hdata T [] h
    | termCondition c => cases c <;> exact hdata.normNodeTerm T h
    | node s n =>
        simp only [Constraint.passes, Node.passes, Bool.and_eq_true, List.all_eq_true] at h ⊢
        refine ⟨h.1, fun p hp => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hdata.normNodeTerm T (h.2 q hq)
    | _ => exact h

/-- **An equation in normal form is an equation of terms of the same values.** -/
theorem eqTerm_toNormal (T : GTheory Sig) (a b : Sig.GTermPattern) :
    ∃ a' b', (Constraint.formula (.atom true (.mEq a b))).toNormal T =
        .formula (.atom true (.mEq a' b')) ∧
      ∀ θ : Sig.TermValuation, T.normTerm (a'.eval θ) = T.normTerm (a.eval θ) ∧
        T.normTerm (b'.eval θ) = T.normTerm (b.eval θ) := by
  unfold Constraint.toNormal
  split
  · exact ⟨a, b, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨a.normFree T [], b.normFree T [], by
      simp [NNFFormula.toNormal, FormulaAtom.toNormal],
      fun θ => ⟨normTerm_eval_normFree T [] θ a, normTerm_eval_normFree T [] θ b⟩⟩

/-- **A sort condition in normal form is the condition on a term of the same value.** -/
theorem sortOn_toNormal (T : GTheory Sig) (d : GTermCondition Sig.toGTermSignature)
    (q : Sig.GTermPattern) :
    ∃ q', (Constraint.termCondition (sortOn d q)).toNormal T = .termCondition (sortOn d q') ∧
      ∀ θ : Sig.TermValuation, T.normTerm (q'.eval θ) = T.normTerm (q.eval θ) := by
  unfold Constraint.toNormal
  split
  · exact ⟨q, rfl, fun _ => rfl⟩
  · cases d <;> exact ⟨normNodeTerm T q, by simp [sortOn, GTermCondition.toNormal],
      fun θ => normTerm_eval_normNodeTerm T q θ⟩

/-- **A replacement that fits with what it adds as given fits with it in normal form.** -/
theorem ReplaceFits.map_toNormal {registry : GRuleRegistry Sig} {ctx X : Ctx Sig}
    {keep : Constraint Sig → Bool} (h : ReplaceFits registry ctx X keep) :
    ReplaceFits registry ctx (X.map (Constraint.toNormal registry.theory)) keep := by
  -- a solution of the equations in normal form solves them as given
  have heqs : ∀ θ : Sig.TermValuation, (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈
        X.map (Constraint.toNormal registry.theory) ++ ctx.filter keep →
        a.evalT registry.theory θ = b.evalT registry.theory θ) →
      ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ X ++ ctx.filter keep →
        a.evalT registry.theory θ = b.evalT registry.theory θ := by
    intro θ hθ a b hab
    rcases List.mem_append.mp hab with hab | hab
    · obtain ⟨a', b', he, hv⟩ := eqTerm_toNormal registry.theory a b
      have := hθ a' b' (List.mem_append_left _ (he ▸ List.mem_map_of_mem hab))
      simp only [GTermPattern.evalT] at this ⊢
      rw [← (hv θ).1, ← (hv θ).2]
      exact this
    · exact hθ a b (List.mem_append_right _ hab)
  exact {
    dropped := h.dropped
    positive := h.positive
    added := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      rw [Constraint.cat_toNormal]
      exact h.added d hd
    shape := fun hs c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact Constraint.passes_toNormal DataPass.scope _ (h.shape hs d hd)
    solves := fun θ hθ => h.solves θ (heqs θ hθ)
    sortsKept := fun d hd hk => by
      obtain ⟨q, hq, hv⟩ := h.sortsKept d hd hk
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q', he, hq'⟩ := sortOn_toNormal registry.theory d q
        refine ⟨q', List.mem_append_left _ (he ▸ List.mem_map_of_mem hq), fun θ hθ => ?_⟩
        rw [hv θ (heqs θ hθ)]
        exact (hq' θ).symm
      · exact ⟨q, List.mem_append_right _ hq, fun θ hθ => hv θ (heqs θ hθ)⟩
    normal := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      rw [Constraint.normalShapedB_toNormal]
      exact h.normal d hd
    tabled := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      exact (h.tabled d hd).toNormal
    realizes := fun hall => h.realizes fun d hd hl => by
      rcases List.mem_append.mp hd with hd | hd
      · exact (Constraint.holds_toNormal registry _ _ _ d).mp
          (hall _ (List.mem_append_left _ (List.mem_map_of_mem hd))
            ((Constraint.isLast_toNormal _ d).trans hl))
      · exact hall d (List.mem_append_right _ hd) hl }

/-! ## The four replacements -/

/-- The equations of a context that a realization of it, its last positions aside, realizes hold
modulo the theory. -/
theorem eqs_of_holds {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {π : Nat → Nat → Option (Nat × Nat)}
    {C : Ctx Sig} (h : ∀ d ∈ C, d.isLast = false → d.holds registry dt tv iv π) :
    ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ C →
      registry.theory.normTerm (a.eval tv) = registry.theory.normTerm (b.eval tv) :=
  fun a b hab => (eqTerm_holds_iff registry dt tv iv a b).mp (h _ hab rfl)

/-- A constraint that is the equation `l = r`, in either orientation. -/
theorem isEquationOf_cases {l r : Sig.GTermPattern} {c : Constraint Sig}
    (h : isEquationOf l r c = true) : c = Constraint.eqTerm l r ∨ c = Constraint.eqTerm r l := by
  simpa only [isEquationOf, Bool.or_eq_true, beq_iff_eq] using h

/-- The sides of an equation, in either orientation, have one normal form where those of `l = r`
do. -/
theorem eq_of_isEquationOf {T : GTheory Sig} {θ : Sig.TermValuation} {l r a b : Sig.GTermPattern}
    (h : isEquationOf l r (Constraint.formula (.atom true (.mEq a b))) = true)
    (hlr : T.normTerm (l.eval θ) = T.normTerm (r.eval θ)) :
    T.normTerm (a.eval θ) = T.normTerm (b.eval θ) := by
  rcases isEquationOf_cases h with he | he <;>
    simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.mEq.injEq, true_and] at he <;> obtain ⟨rfl, rfl⟩ := he
  · exact hlr
  · exact hlr.symm

/-- **`solveFor` replaces an equation of a group by the definition it solves for**: the
definition implies the equation back by the group's law (`SymbolGroup.Law`), and its term passes
the shape tests of the scope where the reduction's data do (`Reduction.dataPasses`). -/
theorem solveFor_replaced (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
    {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (hd : (Reduction.solveFor l r x t).dataPasses ShapeTest.scope = true)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  obtain ⟨rfl, -, G, hG, hcmp⟩ := checkSolveForReduction_cases h
  have hlaw := (registry.theory.groups_sound G hG).1
  have hcg : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  -- the definition implies the equation it replaces
  have hback : ∀ θ : Sig.TermValuation,
      registry.theory.normTerm ((GTermPattern.metaVar x : Sig.GTermPattern).eval θ) =
        registry.theory.normTerm (t.eval θ) →
      registry.theory.normTerm (l.eval θ) = registry.theory.normTerm (r.eval θ) := fun θ hxt =>
    hlaw.eq_of_div_eq_unit hcg ((hcmp θ).symm.trans (hlaw.div_eq_unit hcg hxt))
  intro c hc
  rw [List.mem_singleton.mp hc]
  refine ⟨[Constraint.eqTerm (.metaVar x) t].map (Constraint.toNormal registry.theory),
    fun c => !isEquationOf l r c, rfl, ReplaceFits.map_toNormal ?_,
      Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ c, (!isEquationOf l r c) = false → isEquationOf l r c = true := by simp
  exact {
    dropped := fun c _ hk => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact .inl rfl
    positive := fun c _ hk _ => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact ⟨_, _, rfl⟩
    added := fun c hc => by rw [List.mem_singleton.mp hc]; exact .inl rfl
    shape := fun _ c hc => by
      rw [List.mem_singleton.mp hc, Constraint.passes_eqTerm]
      simpa [Reduction.dataPasses] using hd
    solves := fun θ hθ a b hab => by
      cases hk : isEquationOf l r (Constraint.formula (.atom true (.mEq a b)))
      · exact hθ a b (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hab, by simp [hk]⟩))
      · exact eq_of_isEquationOf hk (hback θ (hθ _ _ List.mem_cons_self))
    sortsKept := fun _ _ hk => by
      rcases isEquationOf_cases (hkeep _ hk) with h | h <;> simp [Constraint.eqTerm] at h
    normal := fun c hc => by rw [List.mem_singleton.mp hc]; rfl
    tabled := fun c hc => by rw [List.mem_singleton.mp hc]; trivial
    realizes := fun hall d _ hk => by
      have hlr := hback _ (eqs_of_holds hall _ _ List.mem_cons_self)
      rcases isEquationOf_cases (hkeep d hk) with rfl | rfl
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr hlr
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr hlr.symm }

/-- **`root` replaces an equation of a torsion-free group by its root**: the root implies the
equation back by the group's law (`SymbolGroup.Law.pow_unit`), and its sides pass the shape tests
of the scope where the reduction's data do (`Reduction.dataPasses`). -/
theorem root_replaced (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
    {l r a b : Sig.GTermPattern} {g : Nat} {cases : List (Supply × Ctx Sig)}
    (hd : (Reduction.root l r a b g).dataPasses ShapeTest.scope = true)
    (h : checkRootReduction registry next ctx l r a b g = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  obtain ⟨rfl, -, n, rfl, G, hG, -, hcmp⟩ := checkRootReduction_cases h
  have hlaw := (registry.theory.groups_sound G hG).1
  have hcg : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  -- the root implies the equation it replaces
  have hback : ∀ θ : Sig.TermValuation,
      registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ) →
      registry.theory.normTerm (l.eval θ) = registry.theory.normTerm (r.eval θ) := fun θ hab =>
    hlaw.eq_of_div_eq_unit hcg
      ((hcmp θ).trans (hlaw.pow_unit hcg (hlaw.div_eq_unit hcg hab) (n + 1)))
  intro c hc
  rw [List.mem_singleton.mp hc]
  refine ⟨[Constraint.eqTerm a b].map (Constraint.toNormal registry.theory),
    fun c => !isEquationOf l r c, rfl, ReplaceFits.map_toNormal ?_,
      Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ c, (!isEquationOf l r c) = false → isEquationOf l r c = true := by simp
  exact {
    dropped := fun c _ hk => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact .inl rfl
    positive := fun c _ hk _ => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact ⟨_, _, rfl⟩
    added := fun c hc => by rw [List.mem_singleton.mp hc]; exact .inl rfl
    shape := fun _ c hc => by
      rw [List.mem_singleton.mp hc, Constraint.passes_eqTerm]
      simpa [Reduction.dataPasses] using hd
    solves := fun θ hθ a' b' hab => by
      cases hk : isEquationOf l r (Constraint.formula (.atom true (.mEq a' b')))
      · exact hθ a' b' (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hab, by simp [hk]⟩))
      · exact eq_of_isEquationOf hk (hback θ (hθ _ _ List.mem_cons_self))
    sortsKept := fun _ _ hk => by
      rcases isEquationOf_cases (hkeep _ hk) with h | h <;> simp [Constraint.eqTerm] at h
    normal := fun c hc => by rw [List.mem_singleton.mp hc]; rfl
    tabled := fun c hc => by rw [List.mem_singleton.mp hc]; trivial
    realizes := fun hall d _ hk => by
      have hlr := hback _ (eqs_of_holds hall _ _ List.mem_cons_self)
      rcases isEquationOf_cases (hkeep d hk) with rfl | rfl
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr hlr
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr hlr.symm }

/-- The arguments of an application that passes a test pass it. -/
theorem args_passes_of_func {P : ShapeTest Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : (GTermPattern.func f args).passes P = true) : ∀ a ∈ args, a.passes P = true := by
  simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2

/-- **`defVariants` replaces a definition by the case of a variant**: the case's equations of the
arguments and its side equations give the application its definition resolves to the normal form
of the variant's result (`variant_result_of_eqs`), which the case equates with the metavariable;
the definitions of the context the case keeps resolve the definition's term to the application
(`checkDefVariantsReduction`), and hold where the case's equations do. -/
theorem defVariants_replaced (registry : GRuleRegistry Sig) (hT : TableLaws registry)
    {next : Supply} {ctx : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    {cases : List (Supply × Ctx Sig)}
    (h : checkDefVariantsReduction registry next ctx x t = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  unfold checkDefVariantsReduction at h
  dsimp only at h
  split_ifs at h with hmem
  obtain ⟨c₀, hc₀, he₀⟩ := List.any_eq_true.mp hmem
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  have hVmem := List.mem_of_find?_eq_some hV
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++
    (GTermPattern.metaVar x : Sig.GTermPattern).metas)) = k
  refine ⟨(defVariantAdded registry.theory k args x v).map (Constraint.toNormal registry.theory),
    fun c => !isEquationOf t (.metaVar x) c, rfl, ReplaceFits.map_toNormal ?_,
      Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ c, (!isEquationOf t (.metaVar x) c) = false →
      isEquationOf t (.metaVar x) c = true := by simp
  -- under a valuation that solves the case's equations, `t` has the normal form of `?x`
  have hback : ∀ θ : Sig.TermValuation,
      (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈
          defVariantAdded registry.theory k args x v ++
            ctx.filter (fun c => !isEquationOf t (.metaVar x) c) →
        registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ)) →
      registry.theory.normTerm (t.eval θ) =
        registry.theory.normTerm ((GTermPattern.metaVar x : Sig.GTermPattern).eval θ) := by
    intro θ hθ
    have hres := resolveN_sound registry.theory θ (ctxDefs_sound_of registry.theory θ
      fun a b hab => hθ a b (List.mem_append_right _ hab))
      ((ctxDefs registry.theory (ctx.filter fun c => !isEquationOf t (.metaVar x) c)).length + 1) t
    rw [hl] at hres
    have hvar := variant_result_of_eqs hT hV hvV (k := k) (θ := θ)
      (C := defVariantAdded registry.theory k args x v ++
        ctx.filter (fun c => !isEquationOf t (.metaVar x) c))
      (fun d hd => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))
      hθ
    rw [← hres, hvar]
    exact hθ _ _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
  exact {
    dropped := fun c _ hk => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact .inl rfl
    positive := fun c _ hk _ => by
      rcases isEquationOf_cases (hkeep c hk) with rfl | rfl <;> exact ⟨_, _, rfl⟩
    added := fun c hc => by
      simp only [defVariantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inr (.inr rfl)
      · exact .inl rfl
    shape := fun hsh c hc => by
      -- the definition's term, its resolution and its arguments pass
      have ht0 : t.passes ShapeTest.scope = true := by
        have := hsh c₀ hc₀
        rcases isEquationOf_cases he₀ with rfl | rfl <;>
          simp only [Constraint.passes_eqTerm, Bool.and_eq_true] at this
        exacts [this.1, this.2]
      have hres := DefsPasses.resolveN (ctxDefs_passes registry.theory (P := ShapeTest.scope)
        (ctx := ctx.filter fun c => !isEquationOf t (.metaVar x) c)
        (fun d hd => hsh d (List.mem_filter.mp hd).1))
        ((ctxDefs registry.theory (ctx.filter fun c => !isEquationOf t (.metaVar x) c)).length + 1)
        t ht0
      rw [hl] at hres
      have hargs := args_passes_of_func hres
      have hpats := (hT.shaped V hVmem v hvV).2
      simp only [defVariantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_left _ hc))
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_right _ hc))
      · exact variantFront_passes hargs hpats c (List.mem_append_right _ hc)
      · rw [Constraint.passes_eqTerm, Bool.and_eq_true]
        exact ⟨GTermPattern.passes_subst (variantSubst_passes hargs) _
          (hpats _ v.result_mem_patterns), rfl⟩
    solves := fun θ hθ a b hab => by
      cases hk' : isEquationOf t (.metaVar x) (Constraint.formula (.atom true (.mEq a b)))
      · exact hθ a b (List.mem_append_right _ (List.mem_filter.mpr ⟨hab, by simp [hk']⟩))
      · exact eq_of_isEquationOf hk' (hback θ hθ)
    sortsKept := fun _ _ hk' => by
      rcases isEquationOf_cases (hkeep _ hk') with h | h <;> simp [Constraint.eqTerm] at h
    normal := fun d hd => by
      simp only [defVariantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact variantCondition_normalShapedB hT.normalApplied hV hvV hp _ _ _
      · rfl
    tabled := fun d hd => by
      simp only [defVariantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact ⟨V, hVmem, v, hvV, p, hp, _, rfl⟩
      · trivial
    realizes := fun hall d _ hk' => by
      have htx := hback _ (eqs_of_holds hall)
      rcases isEquationOf_cases (hkeep d hk') with rfl | rfl
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr htx
      · exact (eqTerm_holds_iff registry _ _ _ _ _).mpr htx.symm }

/-- Two lists of one length whose zip relates each pair map alike. -/
private theorem map_eq_map_of_zip' {α β : Type _} {g h : α → β} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ p ∈ as.zip bs, g p.1 = h p.2) →
      as.map g = bs.map h
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, hp => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨hp (a, b) (by simp), map_eq_map_of_zip' (by simpa using hl)
        fun p hp' => hp p (by simp [hp'])⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- **The equation `a = b` holds where its argument-wise parts but the pair do and the pair does**
(`splitOffPair`): the normal form of an application is determined by its arguments' normal forms
(`normFunc_congr`). -/
theorem splitOffPair_solves (T : GTheory Sig) (θ : Sig.TermValuation) {l r : Sig.GTermPattern}
    (hlr : T.normTerm (l.eval θ) = T.normTerm (r.eval θ)) :
    ∀ (n : Nat) (a b : Sig.GTermPattern),
      (∀ e ∈ splitOffPair T.argwise l r n a b, T.normTerm (e.1.eval θ) = T.normTerm (e.2.eval θ)) →
      T.normTerm (a.eval θ) = T.normTerm (b.eval θ)
  | 0, a, b, h => h (a, b) (by simp [splitOffPair])
  | n + 1, a, b, h => by
      unfold splitOffPair at h
      by_cases hp : (decide ((a, b) = (l, r)) || decide ((a, b) = (r, l))) = true
      · simp only [Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hlr
        · exact hlr.symm
      rw [ite_eq_right hp] at h
      cases a with
      | func f as =>
          cases b with
          | func g bs =>
              dsimp only at h
              by_cases hc : (decide (f = g) && T.argwise f && as.length == bs.length
                  && (alignArgwise T.argwise (n + 1) (.func f as) (.func g bs)).any
                    (fun e => decide (e = (l, r)) || decide (e = (r, l)))) = true
              · rw [ite_eq_left hc] at h
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
                obtain ⟨⟨⟨rfl, -⟩, hlen⟩, -⟩ := hc
                rw [GTermPattern.eval_func, GTermPattern.eval_func]
                apply T.normFunc_congr
                rw [List.map_map, List.map_map]
                exact map_eq_map_of_zip' hlen fun p hp' => splitOffPair_solves T θ hlr n p.1 p.2
                  fun e he => h e (List.mem_flatMap.mpr ⟨p, hp', he⟩)
              · rw [ite_eq_right hc] at h
                exact h _ (List.mem_singleton_self _)
          | metaVar _ | fresh _ | const _ => exact h _ (List.mem_singleton_self _)
      | metaVar _ | fresh _ | const _ => exact h _ (List.mem_singleton_self _)

/-- **The argument-wise parts of an equation pass a test where its sides do** (`splitOffPair`):
each part is a pair of subterms of the sides. -/
theorem splitOffPair_passes {P : ShapeTest Sig} (argwise : Sig.FunSym → Bool) (l r : Sig.GTermPattern) :
    ∀ (n : Nat) (a b : Sig.GTermPattern), a.passes P = true → b.passes P = true →
      ∀ e ∈ splitOffPair argwise l r n a b, e.1.passes P = true ∧ e.2.passes P = true
  | 0, a, b, ha, hb, e, he => by
      simp only [splitOffPair, List.mem_singleton] at he
      subst he
      exact ⟨ha, hb⟩
  | n + 1, a, b, ha, hb, e, he => by
      unfold splitOffPair at he
      by_cases hp : (decide ((a, b) = (l, r)) || decide ((a, b) = (r, l))) = true
      · rw [ite_eq_left hp] at he
        cases he
      rw [ite_eq_right hp] at he
      cases a with
      | func f as =>
          cases b with
          | func g bs =>
              dsimp only at he
              by_cases hc : (decide (f = g) && argwise f && as.length == bs.length
                  && (alignArgwise argwise (n + 1) (.func f as) (.func g bs)).any
                    (fun e => decide (e = (l, r)) || decide (e = (r, l)))) = true
              · rw [ite_eq_left hc] at he
                obtain ⟨⟨a', b'⟩, hp', he⟩ := List.mem_flatMap.mp he
                exact splitOffPair_passes argwise l r n a' b'
                  (GTermPattern.args_passes ha a' (List.of_mem_zip hp').1)
                  (GTermPattern.args_passes hb b' (List.of_mem_zip hp').2) e he
              · rw [ite_eq_right hc] at he
                simp only [List.mem_singleton] at he
                subst he
                exact ⟨ha, hb⟩
          | metaVar _ | fresh _ | const _ =>
              simp only [List.mem_singleton] at he
              subst he
              exact ⟨ha, hb⟩
      | metaVar _ | fresh _ | const _ =>
          simp only [List.mem_singleton] at he
          subst he
          exact ⟨ha, hb⟩

/-- An equation of the context that holds a pair is an equation. -/
theorem holdsPair_eq {T : GTheory Sig} {l r : Sig.GTermPattern} {c : Constraint Sig}
    (h : holdsPair T l r c = true) : ∃ a b, c = .formula (.atom true (.mEq a b)) := by
  unfold holdsPair at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

/-- **The split of an equation by variants replaces it by the case of a variant**: the equations
that held the pair give way to their other argument-wise pairs (`keptOfPair`), and the case adds
the variant's equations, its normal-form conditions and the equation of its result with `r`
(`variantAdded`).  `l` resolves to the application by the definitions of what the case keeps of
the context, so under every solution of the case's equations it has the normal form of the
variant's result (`variant_result_of_eqs`), which the case equates with `r`; with the kept parts
that gives every dropped equation back (`splitOffPair_solves`). -/
theorem variants_replaced (registry : GRuleRegistry Sig) (hT : TableLaws registry)
    {next : Supply} {ctx : Ctx Sig} {l r : Sig.GTermPattern} {cases : List (Supply × Ctx Sig)}
    (hr : (Reduction.variants l r).dataPasses ShapeTest.scope = true) (hlr : l ≠ r)
    (h : checkVariantsReduction registry next ctx l r = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  unfold checkVariantsReduction at h
  by_cases hmem : (decide (l = r) || (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (l, r)) || decide (e = (r, l)))) = true
  swap
  · rw [ite_eq_right hmem] at h
    cases h
  rw [ite_eq_left hmem] at h
  have hd : decide (l = r) = false := by simp [hlr]
  simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  have hVmem := List.mem_of_find?_eq_some hV
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas)) = k
  refine ⟨(keptOfPair registry.theory l r ctx ++ variantAdded registry.theory k args r v).map
      (Constraint.toNormal registry.theory), fun c => !holdsPair registry.theory l r c, rfl,
    ReplaceFits.map_toNormal ?_, Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ c, (!holdsPair registry.theory l r c) = false →
      holdsPair registry.theory l r c = true := by simp
  -- the kept parts of a dropped equation are among the case's equations
  have hkept : ∀ c ∈ ctx, holdsPair registry.theory l r c = true → ∀ a b,
      c = .formula (.atom true (.mEq a b)) → ∀ e ∈ splitOffPair registry.theory.argwise l r
        alignDepth a b, Constraint.eqTerm e.1 e.2 ∈ keptOfPair registry.theory l r ctx := by
    intro c hc hh a b hab e he
    subst hab
    exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hc, hh⟩, List.mem_map.mpr ⟨e, he, rfl⟩⟩
  -- under a valuation that solves the case's equations, `l` has the normal form of `r`
  have hback : ∀ θ : Sig.TermValuation,
      (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈
          (keptOfPair registry.theory l r ctx ++ variantAdded registry.theory k args r v) ++
            ctx.filter (fun c => !holdsPair registry.theory l r c) →
        registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ)) →
      registry.theory.normTerm (l.eval θ) = registry.theory.normTerm (r.eval θ) := by
    intro θ hθ
    have hres := resolveN_sound registry.theory θ (ctxDefs_sound_of registry.theory θ
      fun a b hab => hθ a b (List.mem_append_right _ hab))
      ((ctxDefs registry.theory (ctx.filter fun c => !holdsPair registry.theory l r c)).length + 1) l
    rw [hl] at hres
    have hvar := variant_result_of_eqs hT hV hvV (k := k) (θ := θ)
      (C := (keptOfPair registry.theory l r ctx ++ variantAdded registry.theory k args r v) ++
        ctx.filter (fun c => !holdsPair registry.theory l r c))
      (fun d hd => List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_append_left _ hd))))
      hθ
    rw [← hres, hvar]
    exact hθ _ _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_singleton_self _))))
  -- and every equation the case drops
  have hdrop : ∀ θ : Sig.TermValuation,
      (∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈
          (keptOfPair registry.theory l r ctx ++ variantAdded registry.theory k args r v) ++
            ctx.filter (fun c => !holdsPair registry.theory l r c) →
        registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ)) →
      ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
        holdsPair registry.theory l r (.formula (.atom true (.mEq a b))) = true →
        registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ) := by
    intro θ hθ a b hab hh
    exact splitOffPair_solves registry.theory θ (hback θ hθ) alignDepth a b fun e he =>
      hθ e.1 e.2 (List.mem_append_left _ (List.mem_append_left _
        (hkept _ hab hh a b rfl e he)))
  -- the sides of the split and the context the case keeps pass the scope's tests
  have hdpass := hr
  simp only [Reduction.dataPasses, Bool.and_eq_true] at hdpass
  exact {
    dropped := fun c _ hk => by
      obtain ⟨a, b, rfl⟩ := holdsPair_eq (hkeep c hk)
      exact .inl rfl
    positive := fun c _ hk _ => holdsPair_eq (hkeep c hk)
    added := fun c hc => by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨_, -, hc⟩ := List.mem_flatMap.mp hc
        split at hc
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
        · cases hc
      simp only [variantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inr (.inr rfl)
      · exact .inl rfl
    shape := fun hsh c hc => by
      have hkpass : ∀ d ∈ keptOfPair registry.theory l r ctx, d.passes ShapeTest.scope = true := by
        intro d hd
        obtain ⟨c0, hc0, hd⟩ := List.mem_flatMap.mp hd
        have hc0p := hsh c0 (List.mem_filter.mp hc0).1
        split at hd
        · rename_i a b
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
          change (Constraint.eqTerm a b).passes ShapeTest.scope = true at hc0p
          rw [Constraint.passes_eqTerm, Bool.and_eq_true] at hc0p ⊢
          exact splitOffPair_passes _ l r alignDepth a b hc0p.1 hc0p.2 e he
        · cases hd
      -- the side, its resolution by the definitions the case keeps and its arguments pass
      have hres := DefsPasses.resolveN (ctxDefs_passes registry.theory (P := ShapeTest.scope)
        (ctx := ctx.filter fun c => !holdsPair registry.theory l r c)
        (fun d hd => hsh d (List.mem_filter.mp hd).1))
        ((ctxDefs registry.theory (ctx.filter fun c => !holdsPair registry.theory l r c)).length + 1)
        l hdpass.1
      rw [hl] at hres
      have hargs := args_passes_of_func hres
      have hpats := (hT.shaped V hVmem v hvV).2
      rcases List.mem_append.mp hc with hc | hc
      · exact hkpass c hc
      simp only [variantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_left _ hc))
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_right _ hc))
      · exact variantFront_passes hargs hpats c (List.mem_append_right _ hc)
      · rw [Constraint.passes_eqTerm, Bool.and_eq_true]
        exact ⟨GTermPattern.passes_subst (variantSubst_passes hargs) _
          (hpats _ v.result_mem_patterns), hdpass.2⟩
    solves := fun θ hθ a b hab => by
      cases hk' : holdsPair registry.theory l r (Constraint.formula (.atom true (.mEq a b)))
      · exact hθ a b (List.mem_append_right _ (List.mem_filter.mpr ⟨hab, by simp [hk']⟩))
      · exact hdrop θ hθ a b hab hk'
    sortsKept := fun d _ hk' => by
      have := hkeep _ hk'
      simp [holdsPair] at this
    normal := fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨_, -, hd⟩ := List.mem_flatMap.mp hd
        split at hd
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
        · cases hd
      simp only [variantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact variantCondition_normalShapedB hT.normalApplied hV hvV hp _ _ _
      · rfl
    tabled := fun d hd => by
      rcases List.mem_append.mp hd with hd | hd
      · obtain ⟨_, -, hd⟩ := List.mem_flatMap.mp hd
        split at hd
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
        · cases hd
      simp only [variantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact ⟨V, hVmem, v, hvV, p, hp, _, rfl⟩
      · trivial
    realizes := fun hall d hd hk' => by
      obtain ⟨a, b, rfl⟩ := holdsPair_eq (hkeep d hk')
      exact (eqTerm_holds_iff registry _ _ _ _ _).mpr
        (hdrop _ (eqs_of_holds hall) a b hd (hkeep _ hk')) }

/-- **`sortVariants` replaces a sort condition by the case of a variant**: the case's equations
give the application the condition's term resolves to the normal form of the variant's result
(`variant_result_of_eqs`), on which the case puts the condition; the case keeps every equation of
the context, so its definitions resolve the term as they did. -/
theorem sortVariants_replaced (registry : GRuleRegistry Sig) (hT : TableLaws registry)
    {next : Supply} {ctx : Ctx Sig} {cond : GTermCondition Sig.toGTermSignature}
    {cases : List (Supply × Ctx Sig)}
    (h : checkSortVariantsReduction registry next ctx cond = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  unfold checkSortVariantsReduction at h
  dsimp only at h
  split_ifs at h with hmem
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  have hVmem := List.mem_of_find?_eq_some hV
  have hcond : Constraint.termCondition cond ∈ ctx := List.contains_iff_mem.mp hmem
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++
    (condPattern cond).metas)) = k
  refine ⟨(sortVariantAdded registry.theory k args cond v).map
      (Constraint.toNormal registry.theory),
    fun d => !(d == Constraint.termCondition cond), rfl, ReplaceFits.map_toNormal ?_,
      Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ d, (!(d == Constraint.termCondition cond)) = false →
      d = Constraint.termCondition cond := by simp
  -- the case keeps every equation of the context
  have heqk : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      Constraint.formula (.atom true (.mEq a b)) ∈
        ctx.filter (fun d => !(d == Constraint.termCondition cond)) :=
    fun a b hab => List.mem_filter.mpr ⟨hab, by simp⟩
  exact {
    dropped := fun d _ hk' => by rw [hkeep d hk']; exact .inr rfl
    positive := fun d _ hk' hc => by rw [hkeep d hk'] at hc; cases hc
    added := fun c hc => by
      simp only [sortVariantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inl rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
    shape := fun hsh c hc => by
      have hq : (condPattern cond).passes ShapeTest.scope = true := by
        have := hsh _ hcond
        cases cond <;> exact this
      have hres := DefsPasses.resolveN (ctxDefs_passes registry.theory (P := ShapeTest.scope) hsh)
        ((ctxDefs registry.theory ctx).length + 1) _ hq
      rw [hl] at hres
      have hargs := args_passes_of_func hres
      have hpats := (hT.shaped V hVmem v hvV).2
      simp only [sortVariantAdded, List.mem_append, List.mem_singleton] at hc
      rcases hc with ((hc | hc) | hc) | rfl
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_left _ hc))
      · exact variantFront_passes hargs hpats c
          (List.mem_append_left _ (List.mem_append_right _ hc))
      · exact variantFront_passes hargs hpats c (List.mem_append_right _ hc)
      · have hr := GTermPattern.passes_subst
          (variantSubst_passes (T := registry.theory) (k := k) (cargs := v.args) hargs) _
          (hpats _ v.result_mem_patterns)
        cases cond <;> exact hr
    solves := fun θ hθ a b hab => hθ a b (List.mem_append_right _ (heqk a b hab))
    sortsKept := fun d _ hk' => by
      have hd := hkeep _ hk'
      simp only [Constraint.termCondition.injEq] at hd
      subst hd
      refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)),
        fun θ hθ => ?_⟩
      have hres := resolveN_sound registry.theory θ
        (ctxDefs_sound_of registry.theory θ fun a b hab =>
          hθ a b (List.mem_append_right _ (heqk a b hab)))
        ((ctxDefs registry.theory ctx).length + 1) (condPattern d)
      rw [hl] at hres
      have hvar := variant_result_of_eqs hT hV hvV (k := k) (θ := θ)
        (C := sortVariantAdded registry.theory k args d v ++
          ctx.filter (fun c => !(c == Constraint.termCondition d)))
        (fun c hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc)))
        hθ
      exact (hvar.symm.trans hres).symm
    normal := fun d hd => by
      simp only [sortVariantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; rfl
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact variantCondition_normalShapedB hT.normalApplied hV hvV hp _ _ _
      · cases cond <;> rfl
    tabled := fun d hd => by
      simp only [sortVariantAdded, List.mem_append, List.mem_singleton] at hd
      rcases hd with ((hd | hd) | hd) | rfl
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hd; trivial
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
        exact ⟨V, hVmem, v, hvV, p, hp, _, rfl⟩
      · trivial
    realizes := fun {dt tv iv π} hall d _ hk' => by
      rw [hkeep d hk']
      have heqs := eqs_of_holds hall
      have hres := resolveN_sound registry.theory tv
        (ctxDefs_sound_of registry.theory tv fun a b hab =>
          heqs a b (List.mem_append_right _ (heqk a b hab)))
        ((ctxDefs registry.theory ctx).length + 1) (condPattern cond)
      rw [hl] at hres
      have hvar := variant_result_of_eqs hT hV hvV (k := k) (θ := tv)
        (C := sortVariantAdded registry.theory k args cond v ++
          ctx.filter (fun d => !(d == Constraint.termCondition cond)))
        (fun d hd => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hd)))
        heqs
      have hlast := hall _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))) rfl
      exact (sortOn_evalT registry.theory cond (hvar.symm.trans hres)).mp hlast }

/-- **`nameTerm` replaces a sort condition on a group term by the same condition on a new
metavariable, with the equation of the term with it**: every solution of that equation gives the
metavariable the normal form of the term, so the condition on it says what the dropped one says
(`sortOn_evalT`).  The case keeps every other constraint of the context, and what it adds passes
the shape tests where the context does: the term is the dropped condition's, and the other side a
metavariable. -/
theorem nameTerm_replaced (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
    {cond : GTermCondition Sig.toGTermSignature} {cases : List (Supply × Ctx Sig)}
    (h : checkNameTermReduction registry next ctx cond = some cases) :
    ∀ c ∈ cases, Replaced registry ctx c.2 := by
  simp only [checkNameTermReduction] at h
  split_ifs at h with hmem
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true] at hmem
  have hcond : Constraint.termCondition cond ∈ ctx := List.contains_iff_mem.mp hmem.1
  intro c hc
  rw [List.mem_singleton.mp hc]
  refine ⟨[Constraint.termCondition (sortOn cond (.metaVar ⟨next.term⟩)),
      Constraint.eqTerm (condPattern cond) (.metaVar ⟨next.term⟩)].map
      (Constraint.toNormal registry.theory),
    fun d => !(d == Constraint.termCondition cond), rfl, ReplaceFits.map_toNormal ?_,
      Ctx.normal_map_toNormal _ _⟩
  have hkeep : ∀ d, (!(d == Constraint.termCondition cond)) = false →
      d = Constraint.termCondition cond := by simp
  -- the case keeps every equation of the context, and adds the one of the term with `?k`
  have heqk : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      Constraint.formula (.atom true (.mEq a b)) ∈
        ctx.filter (fun d => !(d == Constraint.termCondition cond)) :=
    fun a b hab => List.mem_filter.mpr ⟨hab, by simp⟩
  have hnew : Constraint.formula (.atom true (.mEq (condPattern cond) (.metaVar ⟨next.term⟩))) ∈
      [Constraint.termCondition (sortOn cond (.metaVar ⟨next.term⟩)),
        Constraint.eqTerm (condPattern cond) (.metaVar ⟨next.term⟩)] ++
        ctx.filter (fun d => !(d == Constraint.termCondition cond)) :=
    List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  exact {
    dropped := fun d _ hk => by rw [hkeep d hk]; exact .inr rfl
    positive := fun d _ hk hc => by rw [hkeep d hk] at hc; cases hc
    added := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inl rfl
    shape := fun hsh d hd => by
      have hq : (condPattern cond).passes ShapeTest.scope = true := by
        have := hsh _ hcond
        cases cond <;> exact this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · cases cond <;> rfl
      · rw [Constraint.passes_eqTerm, hq]
        rfl
    solves := fun θ hθ a b hab => hθ a b (List.mem_append_right _ (heqk a b hab))
    sortsKept := fun d _ hk => by
      have hd := hkeep _ hk
      simp only [Constraint.termCondition.injEq] at hd
      subst hd
      exact ⟨_, List.mem_append_left _ List.mem_cons_self, fun θ hθ => hθ _ _ hnew⟩
    normal := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
    tabled := fun d hd => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> trivial
    realizes := fun hall d _ hk => by
      rw [hkeep d hk]
      have hk' := (eqTerm_holds_iff registry _ _ _ _ _).mp (hall _ hnew rfl)
      exact (sortOn_evalT registry.theory cond hk'.symm).mp
        (hall _ (List.mem_append_left _ List.mem_cons_self) rfl) }

/-! ## Every reduction -/

/-- **Every case of a reduction is pieces in front of the context, a rewrite of it, or a
replacement of some of its constraints**, as the checker writes it, where the tables of variants
have their laws (`TableLaws`), over every carrier.  The moves of a group are among them: the split
of two atoms of a group equation is pieces, the naming of a sorted group term and the solution of
a group equation are replacements. -/
theorem checkReductionFrom_decomposition (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ht : TableLaws registry)
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true) (h : checkReductionFrom registry next ctx r = some cases) :
    ∀ c ∈ cases, ReductionCase registry sources next ctx c := by
  have d : (∀ c ∈ cases, Decomposed registry sources next ctx c) →
      ∀ c ∈ cases, ReductionCase registry sources next ctx c := fun hd c hc => .inl (hd c hc)
  cases r with
  | substitute x t pos =>
      exact fun c hc => .inr (.inl (substitute_decomposition registry h c hc))
  | substituteSlot s t =>
      have h' : checkSubstituteSlotReduction next ctx s t = some cases := h
      exact fun c hc => .inr (.inl (substituteSlot_rewritten registry h' c hc))
  | solveFor l r x t =>
      have h' : checkSolveForReduction registry next ctx l r x t = some cases := h
      exact fun c hc => .inr (.inr (solveFor_replaced registry hr h' c hc))
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      exact fun c hc => .inr (.inr (defVariants_replaced registry ht h' c hc))
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      exact fun c' hc => .inr (.inr (sortVariants_replaced registry ht h' c' hc))
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      by_cases hlr : l = r
      · exact d (variants_decomposition registry hlr hr h')
      · exact fun c hc => .inr (.inr (variants_replaced registry ht hr hlr h' c hc))
  | splitGroupAtoms l r u v =>
      have h' : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases := h
      exact d (splitGroupAtoms_decomposition registry h')
  | nameTerm c =>
      have h' : checkNameTermReduction registry next ctx c = some cases := h
      exact fun c' hc => .inr (.inr (nameTerm_replaced registry h' c' hc))
  | root l r a b g =>
      have h' : checkRootReduction registry next ctx l r a b g = some cases := h
      exact fun c hc => .inr (.inr (root_replaced registry hr h' c hc))
  | changeVar x f s =>
      have h' : checkChangeVarReduction registry next ctx x f s = some cases := h
      exact d (changeVar_decomposition registry hr h')
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact d (freshUnique_decomposition registry h)
  | openExistsAction φ => exact d (openExistsAction_decomposition registry h)
  | decomposeFormula φ => exact d (decomposeFormula_decomposition registry h)
  | rewriteObserved A src dst => exact d (rewriteObserved_decomposition registry h)
  | decomposeTermEq l r => exact d (decomposeTermEq_decomposition registry h)
  | openExistsFormula φ => exact d (openExistsFormula_decomposition registry h)
  | chainUnique A n chain off => exact d (chainUnique_decomposition registry h)
  | splitEq a b => exact d (splitEq_decomposition registry h)
  | consumerCollide n chain off => exact d (consumerCollide_decomposition registry h)
  | splitAtoms l r => exact d (splitAtoms_decomposition registry h)
  | instantiate φ σ ρ => exact d (instantiate_decomposition registry hr h)
  | openExistsMsg φ => exact d (openExistsMsg_decomposition registry h)
  | splitNotBefore i j => exact d (splitNotBefore_decomposition registry h)
  | injectiveEdge s k t l j => exact d (injectiveEdge_decomposition registry h)
  | injectiveMono i l j l' p => exact d (injectiveMono_decomposition registry h)
  | nodeEq s t => exact d (nodeEq_decomposition registry h)
  | solvePremise t l => exact d (solvePremise_decomposition registry h)
  | edgeUnique e₁ e₂ => exact d (edgeUnique_decomposition registry h)
  | solveAction s A => exact d (solveAction_decomposition registry h)
  | irreducibleEq l r p q => exact d (irreducibleEq_decomposition registry h)
  | chainStep s k t l => exact d (chainStep_decomposition registry h)

/-- **A case of the framework, with the normal-form condition of a construction node at a
table's head in front or not**: a case of the framework (`ReductionCase`), or one with the
condition that `solveAction` and `solvePremise` add where they insert such a node
(`MarkedAtTable`, `withConstructionNormal`). -/
@[expose] def TableCase (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) :
    Prop :=
  ReductionCase registry sources next ctx c ∨
    ∃ c₀, ReductionCase registry sources next ctx c₀ ∧ MarkedAtTable registry c₀.1 c₀.2 c

/-- **A case of a reduction**, of the reduction `r`: a case of the framework, with the normal-form
condition of a construction node at a table's head in front or not (`TableCase`), or, where `r`
marks a construction node irreducible, the marking (`Marked`). -/
@[expose] def CaseOf (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sources : List (GraphSource Sig)) (next : Supply) (ctx : Ctx Sig) (r : Reduction Sig)
    (c : Supply × Ctx Sig) : Prop :=
  TableCase registry sources next ctx c ∨
    (r.marksConstruction = true ∧ Marked registry next ctx c)

/-- **A case of the framework, with the condition at a table's head in front or not, keeps an
invariant that its pieces, the substitution, the replacements and the condition keep, and that is
kept respelled.** -/
theorem TableCase.holds {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry sources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hm : I.MarksAtTables registry.theory)
    (hn : I.Respells registry.theory)
    {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : TableCase registry sources next ctx c) (hI : I.Holds ctx) : I.Holds c.2 := by
  rcases h with h | ⟨c₀, h₀, h⟩
  · exact h.holds hk hr hp hn hI
  · exact h.holds hm hn (h₀.holds hk hr hp hn hI)

/-- **A case of a reduction keeps an invariant that its pieces, the substitution, the replacements
and the marking keep, and that is kept respelled.** -/
theorem CaseOf.holds {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry sources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hm : I.Marks registry) (hn : I.Respells registry.theory)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {c : Supply × Ctx Sig}
    (h : CaseOf registry sources next ctx r c) (hI : I.Holds ctx) : I.Holds c.2 := by
  rcases h with (h | ⟨c₀, h₀, h⟩) | ⟨-, h⟩
  · exact h.holds hk hr hp hn hI
  · exact h.marked.holds hm hn (h₀.holds hk hr hp hn hI)
  · exact h.holds hm hn hI

/-- **A case of a reduction that marks no construction node is a case of the framework, with the
normal-form condition of a construction node at a table's head in front or not.** -/
theorem CaseOf.of_unmarked {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : CaseOf registry sources next ctx r c)
    (hu : r.marksConstruction = false) : TableCase registry sources next ctx c := by
  rcases h with h | ⟨hm, -⟩
  · exact h
  · rw [hu] at hm; cases hm

/-- **A case of the framework with the normal-form condition of the node inserted at `s`** is a
case of a reduction (`withConstructionNormal`): the case as it is, or the condition at a table's
head in front of it (`insertedCondition?_spec`). -/
theorem CaseOf.withConstructionNormal {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {c : Supply × Ctx Sig} (h : ReductionCase registry sources next ctx c)
    (syms : List Sig.FunSym) (s : TimeMetaId) :
    CaseOf registry sources next ctx r (Checker.withConstructionNormal registry syms s c) := by
  unfold Checker.withConstructionNormal
  cases hd : insertedCondition? registry syms c.2 s with
  | none => exact .inl (.inl h)
  | some d =>
      obtain ⟨hcn, g, args, rfl, hg, -⟩ := insertedCondition?_spec hd
      exact .inl (.inr ⟨c, h, syms, s, g, args, hg, hcn, rfl⟩)

/-- **Every case of a reduction over the traces the criteria keep is pieces in front of the
context, a rewrite of it, a replacement, or the marking of a construction node**, with the
conditions of `checkReductionFrom_decomposition`. -/
theorem checkReductionFromR_decomposition (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (ht : TableLaws registry)
    {D : CriteriaData Sig} {sources : List (GraphSource Sig)}
    {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true) (h : checkReductionFromR registry D next ctx r = some cases) :
    ∀ c ∈ cases, CaseOf registry sources next ctx r c := by
  have d : (∀ c ∈ cases, Decomposed registry sources next ctx c) →
      ∀ c ∈ cases, CaseOf registry sources next ctx r c :=
    fun hd c hc => .inl (.inl (.inl (hd c hc)))
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          cases hu : checkKuUnionReduction registry D.unions next ctx t j with
          | some y =>
              rw [hu] at h
              cases h
              exact d (kuUnion_decomposition registry hu)
          | none =>
              rw [hu] at h
              exact d (kuGroup_decomposition registry h)
      | some x =>
          rw [hi] at h
          cases h
          exact d (kuImplicit_decomposition registry hi)
  | kuUnique t i j => exact d (kuUnique_decomposition registry h)
  | kdUnique t i j => exact d (kdUnique_decomposition registry h)
  | kdBeforeKu t i j => exact d (kdBeforeKu_decomposition registry h)
  | constructionNormal s =>
      have h' : checkConstructionNormalReduction registry _ _ next ctx s = some cases := h
      exact fun c hc => .inr ⟨rfl, constructionNormal_marked registry h' c hc⟩
  | chainStep s k t l => exact d (chainStepR_decomposition registry h)
  | solveAction s A =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact .withConstructionNormal (checkReductionFrom_decomposition registry ht hr hcs c₀ hc₀) _ _
  | solvePremise t l =>
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp h
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact .withConstructionNormal (checkReductionFrom_decomposition registry ht hr hcs c₀ hc₀) _ _
  | _ =>
      simp only [checkReductionFromR] at h
      exact fun c hc => .inl (.inl (checkReductionFrom_decomposition registry ht hr h c hc))

/-- **Every case of a reduction of a plan is pieces in front of the context, a rewrite of it, a
replacement, or the marking of a construction node**, where the data's graph sources are action
sources: a case of a graph source is a piece (`graphActionCases?_decomposition`), and every other
case is the checker's (`checkReductionFromG_cases_of_actions`). -/
theorem checkReductionFromG_decomposition (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (ht : TableLaws registry)
    {D : CriteriaData Sig} (hD : ∀ g ∈ D.graphSources, g.premise = none) {next : Supply}
    {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true) (h : checkReductionFromG registry D next ctx r = some cases) :
    ∀ c ∈ cases, CaseOf registry D.graphSources next ctx r c := by
  rcases checkReductionFromG_cases_of_actions hD h with ⟨s, A, rfl, hg⟩ | h
  · exact fun c hc => .inl (.inl (.inl (graphActionCases?_decomposition registry hg c hc)))
  · exact checkReductionFromR_decomposition registry ht hr h

/-- **Every case of a reduction of a plan keeps an invariant that every piece, the substitution,
the replacements and the marking keep, and that is kept respelled**, with the conditions of
`checkReductionFromG_decomposition`. -/
theorem checkReductionFromG_holds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ht : TableLaws registry)
    {D : CriteriaData Sig} (hD : ∀ g ∈ D.graphSources, g.premise = none)
    {I : LocalInv Sig} (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I)
    (hr : I.Rewrites registry) (hp : I.Replaces registry) (hm : I.Marks registry)
    (hn : I.Respells registry.theory)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hd : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromG registry D next ctx r = some cases) :
    ∀ c ∈ cases, I.Holds ctx → I.Holds c.2 := fun c hc =>
  (checkReductionFromG_decomposition registry ht hD hd h c hc).holds hk hr hp hm hn

/-! ## Premise sources -/

/-- **Only a case of an action source reads the graph sources**, at a use at an action
(`GraphSource.useAtAction?`), which only an action source has: a piece that fits with the graph
sources fits with their action sources. -/
theorem Piece.fits_actionSources {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {next : Supply} {ctx C : Ctx Sig} {p : Piece Sig}
    (h : p.Fits registry sources next ctx C) :
    p.Fits registry (sources.filter (·.premise.isNone)) next ctx C := by
  cases p with
  | imported g n u leaf =>
      obtain ⟨hn, hg, cs, hcs, hl, happ, A, s, hu⟩ := h
      refine ⟨hn, List.mem_filter.mpr ⟨hg, ?_⟩, cs, hcs, hl, happ, A, s, hu⟩
      rw [GraphSource.premise_eq_none_of_useAtAction? hu]
      rfl
  | _ => exact h

/-- **A piece that keeps an invariant with the action sources keeps it with every graph source**
(`Piece.fits_actionSources`). -/
theorem Piece.Keeps.ofActionSources {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {I : LocalInv Sig} {p : Piece Sig}
    (h : p.Keeps registry (sources.filter (·.premise.isNone)) I) : p.Keeps registry sources I :=
  fun hf => h (Piece.fits_actionSources hf)

/-- **Every case of a reduction of a plan is pieces in front of the context, a rewrite of it, a
replacement, the marking of a construction node, or a case of a premise source**
(`PremiseImported`), whatever the data's graph sources: a case of an action source is a piece (`graphActionCases?_decomposition`), one of a
premise source is a case of it at its use (`graphPremiseCases?_imported`), and every other case is
the checker's (`checkReductionFromG_cases`). -/
theorem checkReductionFromG_decompositionP (registry : GRuleRegistry Sig)
    [RegistryEvidence registry] (ht : TableLaws registry)
    {D : CriteriaData Sig} {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hr : r.dataPasses ShapeTest.scope = true)
    (h : checkReductionFromG registry D next ctx r = some cases) :
    ∀ c ∈ cases, CaseOf registry D.graphSources next ctx r c ∨
      PremiseImported registry D.graphSources next ctx c := by
  rcases checkReductionFromG_cases h with ⟨s, A, rfl, hg⟩ | ⟨t, l, rfl, hg⟩ | h
  · exact fun c hc => .inl (.inl (.inl (.inl (graphActionCases?_decomposition registry hg c hc))))
  · exact fun c hc => .inr (graphPremiseCases?_imported hg c hc)
  · exact fun c hc => .inl (checkReductionFromR_decomposition registry ht hr h c hc)

/-- **An invariant that every piece, the substitution, the replacements and the marking keep, that
is kept respelled, and that every case of a premise source keeps, holds of every context the
checker reaches from a seed it holds of**, where the tables of variants have their laws
(`TableLaws`), over every carrier.  The case of a premise source is the invariant's own obligation (`hprem`): it
renames a leaf into the using context at a node of it, whose step the source's goal is, and what
holds of that node the using context says.  Where every graph source is an action source, there
is none, only a premise source having a use at a premise
(`GraphSource.premise_ne_none_of_useAtPremise?`), and this is `Reached.holds`. -/
theorem Reached.holdsP {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (ht : TableLaws registry) {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hm : I.Marks registry) (hn : I.Respells registry.theory)
    (hprem : ∀ {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig},
      PremiseImported registry D.graphSources next ctx c → I.Holds ctx → I.Holds c.2)
    (hseed : I.Holds ctx₀) (h : Reached registry D ctx₀ ctx) : I.Holds ctx := by
  induction h with
  | seed => exact hseed
  | step _ hd _ hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · exact h.holds hk hr hp hm hn ih
      · exact hprem h ih

/-- **An invariant that every piece, the substitution, the replacements and the marking keep, and
that is kept respelled, holds of every context the checker reaches from a seed it holds of**, where
the tables of variants have their laws (`TableLaws`) and the data's graph sources are action
sources, over every carrier: the checker writes what it adds in normal form, which respells the
case as its pieces and the substitution give it (`LocalInv.Respells`). -/
theorem Reached.holds {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry)
    (hD : ∀ g ∈ D.graphSources, g.premise = none) {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hm : I.Marks registry) (hn : I.Respells registry.theory)
    (hseed : I.Holds ctx₀) (h : Reached registry D ctx₀ ctx) : I.Holds ctx := by
  induction h with
  | seed => exact hseed
  | step _ hd _ hcs hc ih =>
      exact checkReductionFromG_holds registry ht hD hk hr hp hm hn hd hcs _ hc ih

end Tamalean.Core.Refutation.Search
