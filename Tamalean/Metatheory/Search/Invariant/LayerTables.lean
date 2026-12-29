module

public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.Theory.TableArgs
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Proof.Constraints.IrreducibleSound

/-!
# The argument patterns of a model's tables of variants, by construction

The closer of irreducible applications reads a case of a table off the arguments of an
application, and the completeness proof asks of every case of the carrier's tables that its
argument patterns are as the closer reads them (`TableLaws.argsNormal`, `caseArgsB`).  The
carrier of every model of the frontend is a layer of the model's equations over the builtin's
rewrite theory (`RTheory.withDestructors`), and has the law from its parts
(`TablesArgsNormal.withDestructors`):

* the tables of the theory below have it as the theory states it (`RTheory.CaseArgs`): the layer
  keeps the theory's symbols where its carrier is not argument-wise, finds the theory's tables
  before its own, and normalizes a closed term of the theory's symbols as the theory does
  (`destrTop_pat`);
* the table of a ground equation's head has two cases, the equation and the application to
  metavariables.  The equation's argument patterns are constructor patterns, normal forms at
  normal values; the closer reads them so where each is closed (`norm_c_constructor`) or
  mentions no head of a ground right-hand side, where the carrier is argument-wise
  (`DestructorRules.groundArgsB`).

So the frontend gets the law of every model over Diffie–Hellman (`DHGroup.rtheory_caseArgs`), xor,
multiset union or no builtin (`RTheory.caseArgs_of_nil`) from one decision about its ground
equations' argument patterns, which reads no normalizer.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A pattern over a theory's symbols has no fresh name. -/
theorem freshFree_of_patInTheory {isOpaque : Sig.FunSym → Bool} :
    ∀ p : Sig.GTermPattern, patInTheory isOpaque p = true → p.freshFree = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh _ => intro h; simp [patInTheory] at h
  | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.freshFree_func, List.all_eq_true]
      exact fun q hq => ih q hq (patInTheory_of_func h q hq)

/-- **A constructor pattern of a layer that mentions no head of a ground right-hand side has
normal-form instances under normal values** (`evalNormal`): the layer's carrier is argument-wise
at each of its symbols (`destrOpaque`). -/
theorem evalNormal_of_patConstructor {T : GTheory Sig} {R : RTheory Sig.toGTermSignature}
    {D : DestructorRules Sig.toGTermSignature} (hw : T.argwise = destrOpaque R D) :
    ∀ p : Sig.GTermPattern, patConstructor R.isOpaque (fun g => (D.ruleFor g).isSome) p = true →
      patAvoids D.isRhsHead p = true → evalNormal T p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _ _; rfl
  | func f args ih =>
      intro hc ha
      simp only [patConstructor, patAvoids, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hc ha
      rw [evalNormal_func, hw, Bool.and_eq_true, List.all_eq_true]
      refine ⟨by simp [destrOpaque, hc.1.1, hc.1.2, ha.1], fun q hq => ih q hq
        (patConstructorList_iff.mp hc.2 q hq) (patAvoidsList_iff.mp ha.2 q hq)⟩

/-- **The carrier of a layer finds the table of the theory below it that the search splits on**
(`RTheory.splitTableOf`): the layer puts its own tables after the theory's. -/
theorem splitVariantsOf_append {T : GTheory Sig} {R : RTheory Sig.toGTermSignature}
    {L : List (SymbolVariants Sig.toGTermSignature)} (hv : T.variants = R.variants ++ L)
    {g : Sig.FunSym} {n : Nat} (h : (R.splitTableOf g n).isSome = true) :
    splitVariantsOf T g n = R.splitTableOf g n := by
  unfold splitVariantsOf variantsOf RTheory.splitTableOf at *
  rw [hv, List.find?_append]
  cases hf : R.variants.find? (fun V => decide (V.sym = g) && V.arity == n) with
  | none => rw [hf] at h; cases h
  | some W => rfl

/-- **The tables of a model's carrier have their argument patterns as the closer of irreducible
applications reads them** (`TablesArgsNormal`), for every carrier of a layer of equations `D`
over a composable theory `R` (`RTheory.withDestructors`): the carrier of the layer, or its
structural variant, read through its argument-wise symbols, its tables and its normalizer.  The
theory's tables have the law as the theory states it (`RTheory.CaseArgs`), and the argument
patterns of the ground equations are closed or mention no head of a ground right-hand side
(`DestructorRules.groundArgsB`).

* A case of a table of the theory: its argument patterns are over the theory's symbols, so they
  have no fresh name, and the layer's carrier is argument-wise at none of their symbols.  A
  normal-form pattern among them is at a symbol whose table of the theory the search splits on,
  which the layer's carrier finds first (`splitVariantsOf_append`); a metavariable has
  normal-form instances; a closed pattern is normalized by the layer as by the theory
  (`destrTop_pat`), so is its own normal form.
* A case of the table of a ground equation's head: the equation's argument patterns are
  constructor patterns without fresh names; one that mentions no head of a ground right-hand side
  has symbols at which the carrier is argument-wise (`evalNormal_of_patConstructor`), and a closed
  one is its own normal form (`norm_c_constructor`).  The case of the application to
  metavariables has metavariables for arguments. -/
theorem TablesArgsNormal.withDestructors {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hv : registry.theory.variants =
      (R.withDestructors D hc hd).variants ++ (R.withDestructors D hc hd).topVariants)
    (hw : registry.theory.argwise = (R.withDestructors D hc hd).isOpaque)
    (hn : registry.theory.normTerm = (R.withDestructors D hc hd).rNorm)
    (hR : R.CaseArgs) (hG : D.groundArgsB = true) : TablesArgsNormal registry := by
  change registry.theory.variants = R.variants ++ D.groundVariants at hv
  change registry.theory.argwise = destrOpaque R D at hw
  change registry.theory.normTerm = norm (destrTop R D) at hn
  intro V hV c hcV
  rw [hv] at hV
  unfold caseArgsB
  rw [Bool.and_eq_true, List.all_eq_true]
  refine ⟨?_, fun p hp => ?_⟩
  · rcases List.mem_append.mp hV with hV | hV
    · have hRc := hR V hV c hcV
      unfold RTheory.caseArgsB at hRc
      exact ((Bool.and_eq_true _ _).mp hRc).1
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hV
      simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hcV
      rcases hcV with rfl | rfl <;> rfl
  rcases List.mem_append.mp hV with hV | hV
  · -- a case of a table of the theory
    have hin : patInTheory R.isOpaque p = true :=
      (SymbolVariants.patInTheory_of_inTheory (R.variants_sound V hV).2.2.1).2 c hcV p
        (Variant.mem_patterns_of_args hp)
    have hRc := hR V hV c hcV
    unfold RTheory.caseArgsB at hRc
    have hbp := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hRc).2 p hp
    rw [freshFree_of_patInTheory p hin, Bool.true_and]
    by_cases hnp : c.normal.contains p = true
    · simp only [hnp, ↓reduceIte] at hbp ⊢
      cases p with
      | func g qs =>
          have hg : R.isOpaque g = false := by
            simp only [patInTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
              Bool.not_true] at hin
            exact hin.1
          simp only at hbp ⊢
          rw [hw, splitVariantsOf_append hv hbp, hbp]
          simp [destrOpaque, hg]
      | _ => simp at hbp
    · simp only [hnp, Bool.false_eq_true, ↓reduceIte] at hbp ⊢
      unfold argNormalB
      cases p with
      | metaVar _ => rfl
      | func g qs =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hbp
          obtain ⟨hm, hnorm⟩ := hbp
          have he : (GTermPattern.func g qs).eval
              (fun m => norm (destrTop R D) ((fun _ => (GTerm.const "" : Sig.GTerm)) m)) =
              (GTermPattern.func g qs).eval fun _ => .const "" :=
            GTermPattern.eval_congr _ fun m h => by rw [hm] at h; cases h
          have hlayer := destrTop_pat R D hc hd hin (fun _ => .const "")
          rw [he] at hlayer
          simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
          exact .inr ⟨hm, by rw [hn, hlayer]; exact hnorm⟩
      | fresh _ | const _ => simp [patInTheory] at hin
  · -- a case of the table of a ground equation's head
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hV
    have hrm := (D.mem_groundRules.mp hr).1
    simp only [GroundRules.ruleVariants, List.mem_cons, List.not_mem_nil, or_false] at hcV
    rcases hcV with rfl | rfl
    · -- the equation
      have hfresh : p.freshFree = true := by
        have := D.args_freshFree r hrm
        rw [GTermPattern.freshFreeList_eq, List.all_eq_true] at this
        exact this p hp
      have hcons := patConstructorList_iff.mp (hd.args_constructor r hrm) p hp
      have hgp := List.all_eq_true.mp (List.all_eq_true.mp hG r hr) p hp
      simp only [hfresh, List.contains_nil, Bool.false_eq_true, ite_false, Bool.true_and]
      unfold argNormalB
      rcases Bool.or_eq_true_iff.mp hgp with hm | ha
      · have hclosed := norm_c_constructor R D hc hd (τ := fun _ => .const "")
          (fun _ => canon_const _) hcons
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact .inr ⟨hm, by rw [hn]; exact hclosed⟩
      · rw [evalNormal_of_patConstructor hw p hcons ha, Bool.true_or]
    · -- the application to metavariables
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      simp only [GTerm.freshFree, GroundRules.bareApp, List.contains_cons,
        List.contains_nil, Bool.or_false, Bool.true_and]
      have hne : (GTermPattern.metaVar (V := TermMetaId) ⟨i⟩ == GTermPattern.func r.head
          ((List.range r.args.length).map fun i => GTermPattern.metaVar ⟨i⟩)) = false := by simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rfl

end Tamalean.Metatheory.Refutation.Search
