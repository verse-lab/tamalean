module

public import Tamalean.Engine.Normalized.ConstraintNormal
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Metatheory.Normalized.NodeNormalSound

/-!
# A constraint in normal form: the proofs

A constraint and its normal form (`Constraint.toNormal`) hold together, under every valuation
(`Constraint.holds_toNormal`): every term written in normal form evaluates like the term, up to
the carrier's normalizer (`normTerm_eval_normNodeTerm`), and that is how a constraint reads its
terms.  An atom of a formula is so under every valuation, so under every binder too, whether the
atom is written in normal form or only its subterms without a bound variable are
(`normTerm_eval_normFree`).  So a context is realized exactly when its normal form is
(`CtxRealized.toNormal`).  The normal form names no metavariable the constraint does not, and
the same slots (`Constraint.mem_termMetas_toNormal`, `Constraint.timeMetas_toNormal`).  The code
they are about is in `ConstraintNormal.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The largest subterms without a bound variable -/

theorem _root_.Tamalean.Spec.GTermPattern.normFreeList_eq_map (T : GTheory Sig)
    (bound : List TermMetaId) :
    ∀ ps : List Sig.GTermPattern,
      GTermPattern.normFreeList T bound ps = ps.map (·.normFree T bound)
  | [] => rfl
  | p :: ps => by
      rw [GTermPattern.normFreeList,
        Tamalean.Spec.GTermPattern.normFreeList_eq_map T bound ps, List.map_cons]

/-- A term that mentions no variable of `bound` is read in normal form. -/
theorem _root_.Tamalean.Spec.GTermPattern.normFree_of_free (T : GTheory Sig)
    {bound : List TermMetaId} {p : Sig.GTermPattern} (h : p.metas.any bound.contains = false) :
    p.normFree T bound = normNodeTerm T p := by
  cases p with
  | func f args =>
      have h' : (GTerm.metasList args).any bound.contains = false := h
      rw [GTermPattern.normFree, h']; rfl
  | metaVar m => rw [GTermPattern.normFree]; simp only [h, Bool.false_eq_true, ↓reduceIte]
  | fresh _ | const _ => rw [GTermPattern.normFree]

/-- Without bound variables, a term is read in normal form. -/
@[simp] theorem _root_.Tamalean.Spec.GTermPattern.normFree_nil (T : GTheory Sig)
    (p : Sig.GTermPattern) : p.normFree T [] = normNodeTerm T p :=
  GTermPattern.normFree_of_free T (by simp)

/-- An application that mentions a variable of `bound` keeps its head, its arguments read so. -/
theorem _root_.Tamalean.Spec.GTermPattern.normFree_func_of_bound (T : GTheory Sig)
    {bound : List TermMetaId} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : (GTermPattern.func f args).metas.any bound.contains = true) :
    (GTermPattern.func f args).normFree T bound = .func f (args.map (·.normFree T bound)) := by
  have h' : (GTerm.metasList args).any bound.contains = true := h
  rw [GTermPattern.normFree, h', GTermPattern.normFreeList_eq_map]; rfl

/-- A metavariable of `bound` stays. -/
theorem _root_.Tamalean.Spec.GTermPattern.normFree_metaVar_of_bound (T : GTheory Sig)
    {bound : List TermMetaId} {m : TermMetaId}
    (h : (GTermPattern.metaVar m : Sig.GTermPattern).metas.any bound.contains = true) :
    (GTermPattern.metaVar m : Sig.GTermPattern).normFree T bound = .metaVar m := by
  rw [GTermPattern.normFree]; simp only [h, ↓reduceIte]

/-- **A term with its largest subterms without a bound variable in normal form evaluates like
the term**, up to the carrier's normalizer, which is a congruence (`GTheory.normFunc_congr`). -/
theorem normTerm_eval_normFree (T : GTheory Sig) (bound : List TermMetaId)
    (tv : Sig.TermValuation) (p : Sig.GTermPattern) :
    T.normTerm ((p.normFree T bound).eval tv) = T.normTerm (p.eval tv) := by
  by_cases h : p.metas.any bound.contains = true
  · induction p using GTermPattern.inductionOn with
    | metaVar m => rw [GTermPattern.normFree_metaVar_of_bound T h]
    | fresh _ | const _ => simp at h
    | func f args ih =>
        rw [GTermPattern.normFree_func_of_bound T h, GTermPattern.eval_func,
          GTermPattern.eval_func]
        apply T.normFunc_congr
        simp only [List.map_map]
        refine List.map_congr_left fun q hq => ?_
        by_cases hq' : q.metas.any bound.contains = true
        · exact ih q hq hq'
        · simp only [Function.comp_apply,
            GTermPattern.normFree_of_free T (Bool.eq_false_iff.mpr hq'),
            normTerm_eval_normNodeTerm]
  · rw [GTermPattern.normFree_of_free T (Bool.eq_false_iff.mpr h), normTerm_eval_normNodeTerm]

/-- **A term so read mentions only metavariables of the term.** -/
theorem mem_metas_normFree (T : GTheory Sig) (bound : List TermMetaId) {m : TermMetaId} :
    ∀ {p : Sig.GTermPattern}, m ∈ (p.normFree T bound).metas → m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hm
      by_cases h : (GTermPattern.func f args).metas.any bound.contains = true
      · rw [GTermPattern.normFree_func_of_bound T h] at hm
        simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hm ⊢
        obtain ⟨_, ⟨q, hq, rfl⟩, hm⟩ := hm
        exact ⟨q, hq, ih q hq hm⟩
      · rw [GTermPattern.normFree_of_free T (Bool.eq_false_iff.mpr h)] at hm
        exact mem_metas_normNodeTerm T hm
  | metaVar _ =>
      intro hm
      rw [GTermPattern.normFree] at hm
      split at hm
      · exact hm
      · exact mem_metas_normNodeTerm T hm
  | fresh _ | const _ =>
      intro hm
      rw [GTermPattern.normFree] at hm
      exact mem_metas_normNodeTerm T hm

/-- **A term so read mentions a variable of `bound` exactly when the term does**: such a
variable stays where it is. -/
theorem any_bound_normFree (T : GTheory Sig) (bound : List TermMetaId) :
    ∀ p : Sig.GTermPattern,
      (p.normFree T bound).metas.any bound.contains = p.metas.any bound.contains := by
  intro p
  by_cases h : p.metas.any bound.contains = true
  · rw [h]
    induction p using GTermPattern.inductionOn with
    | metaVar m => rw [GTermPattern.normFree_metaVar_of_bound T h, h]
    | fresh _ | const _ => simp at h
    | func f args ih =>
        rw [GTermPattern.normFree_func_of_bound T h]
        simp only [GTermPattern.metas_func, List.any_flatMap, List.any_map,
          List.any_eq_true] at h ⊢
        obtain ⟨q, hq, hq'⟩ := h
        exact ⟨q, hq, by simpa using ih q hq (List.any_eq_true.mpr hq')⟩
  · have h' := Bool.eq_false_iff.mpr h
    rw [h', Bool.eq_false_iff]
    intro hc
    obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp hc
    exact h (List.any_eq_true.mpr ⟨m, mem_metas_normFree T bound hm, hb⟩)

/-- **A variable of `bound` that a term mentions, the term so read mentions too**: such a
variable stays where it is. -/
theorem mem_metas_normFree_of_bound (T : GTheory Sig) {bound : List TermMetaId} {m : TermMetaId}
    (hb : m ∈ bound) : ∀ {p : Sig.GTermPattern}, m ∈ p.metas → m ∈ (p.normFree T bound).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hm
      have h : (GTermPattern.func f args).metas.any bound.contains = true :=
        List.any_eq_true.mpr ⟨m, hm, List.contains_iff_mem.mpr hb⟩
      rw [GTermPattern.normFree_func_of_bound T h]
      simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hm ⊢
      obtain ⟨q, hq, hmq⟩ := hm
      exact ⟨_, ⟨q, hq, rfl⟩, ih q hq hmq⟩
  | metaVar n =>
      intro hm
      have h : (GTermPattern.metaVar n : Sig.GTermPattern).metas.any bound.contains = true :=
        List.any_eq_true.mpr ⟨m, hm, List.contains_iff_mem.mpr hb⟩
      rw [GTermPattern.normFree_metaVar_of_bound T h]
      exact hm
  | fresh _ | const _ => intro hm; simp at hm

/-- **A term so read mentions a variable of `bound` exactly where the term does.** -/
theorem mem_metas_normFree_iff_of_bound (T : GTheory Sig) {bound : List TermMetaId}
    {m : TermMetaId} (hb : m ∈ bound) {p : Sig.GTermPattern} :
    m ∈ (p.normFree T bound).metas ↔ m ∈ p.metas :=
  ⟨mem_metas_normFree T bound, mem_metas_normFree_of_bound T hb⟩

/-- **A term so read is read as itself.** -/
theorem normFree_idem (T : GTheory Sig) (bound : List TermMetaId) (p : Sig.GTermPattern) :
    (p.normFree T bound).normFree T bound = p.normFree T bound := by
  by_cases h : p.metas.any bound.contains = true
  · induction p using GTermPattern.inductionOn with
    | metaVar m => rw [GTermPattern.normFree_metaVar_of_bound T h,
        GTermPattern.normFree_metaVar_of_bound T h]
    | fresh _ | const _ => simp at h
    | func f args ih =>
        have h' := h
        rw [← any_bound_normFree T bound, GTermPattern.normFree_func_of_bound T h] at h'
        rw [GTermPattern.normFree_func_of_bound T h, GTermPattern.normFree_func_of_bound T h',
          List.map_map]
        congr 1
        refine List.map_congr_left fun q hq => ?_
        show (q.normFree T bound).normFree T bound = q.normFree T bound
        by_cases hq' : q.metas.any bound.contains = true
        · exact ih q hq hq'
        · have hf := Bool.eq_false_iff.mpr hq'
          have hf' : (q.normFree T bound).metas.any bound.contains = false :=
            (any_bound_normFree T bound q).trans hf
          rw [GTermPattern.normFree_of_free T hf', GTermPattern.normFree_of_free T hf,
            normNodeTerm_idem]
  · have hf := Bool.eq_false_iff.mpr h
    have hf' : (p.normFree T bound).metas.any bound.contains = false :=
      (any_bound_normFree T bound p).trans hf
    rw [GTermPattern.normFree_of_free T hf', GTermPattern.normFree_of_free T hf, normNodeTerm_idem]

/-- **A term without destructors is read as it stands**, over a carrier that normalizes an
application of a constructor argument by argument (`normNodeTerm_of_constructorOnly`). -/
theorem normFree_of_constructorOnly {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    (bound : List TermMetaId) :
    ∀ {p : Sig.GTermPattern}, p.constructorOnly = true → p.normFree T bound = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp
      by_cases h : (GTermPattern.func f args).metas.any bound.contains = true
      · rw [GTermPattern.normFree_func_of_bound T h]
        rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hp
        congr 1
        exact (List.map_congr_left fun q hq => ih q hq (hp.2 q hq)).trans (List.map_id _)
      · rw [GTermPattern.normFree_of_free T (Bool.eq_false_iff.mpr h),
          normNodeTerm_of_constructorOnly hT hp]
  | metaVar _ =>
      intro hp
      rw [GTermPattern.normFree]
      split
      · rfl
      · exact normNodeTerm_of_constructorOnly hT hp
  | fresh _ | const _ =>
      intro hp
      rw [GTermPattern.normFree]
      exact normNodeTerm_of_constructorOnly hT hp

/-- An action so read has the action's normalized evaluation. -/
theorem _root_.Tamalean.Spec.GActionPattern.evalT_normFree (T : GTheory Sig)
    (bound : List TermMetaId) (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    (A.normFree T bound).evalT T tv = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> simp [GActionPattern.normFree, GAction.eval, GAction.mapTerms, List.map_map,
    Function.comp_def, normTerm_eval_normFree]

/-- A metavariable of an action so read is one of the action. -/
theorem _root_.Tamalean.Spec.GActionPattern.mem_metas_normFree (T : GTheory Sig)
    (bound : List TermMetaId) {A : GActionPattern Sig} {m : TermMetaId}
    (h : m ∈ (A.normFree T bound).metas) : m ∈ A.metas := by
  cases A with
  | Fresh t | K t | KU t => exact Checker.mem_metas_normFree T bound h
  | ProtoAction a args =>
      simp only [GActionPattern.normFree, GAction.metas, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := h
      exact ⟨t, ht, Checker.mem_metas_normFree T bound hm⟩

/-- An action so read mentions a variable of `bound` exactly when the action does. -/
theorem _root_.Tamalean.Spec.GActionPattern.any_bound_normFree (T : GTheory Sig)
    (bound : List TermMetaId) (A : GActionPattern Sig) :
    (A.normFree T bound).metas.any bound.contains = A.metas.any bound.contains := by
  cases A with
  | Fresh t | K t | KU t => exact Checker.any_bound_normFree T bound t
  | ProtoAction a args =>
      simp only [GActionPattern.normFree, GAction.metas, List.any_flatMap, List.any_map,
        Function.comp_def, Checker.any_bound_normFree]

/-- An action so read is read as itself. -/
theorem _root_.Tamalean.Spec.GActionPattern.normFree_idem (T : GTheory Sig)
    (bound : List TermMetaId) (A : GActionPattern Sig) :
    (A.normFree T bound).normFree T bound = A.normFree T bound := by
  cases A <;> simp [GActionPattern.normFree, Checker.normFree_idem, List.map_map, Function.comp_def]

/-- An action without destructors is read as it stands. -/
theorem _root_.Tamalean.Spec.GActionPattern.normFree_of_constructorOnly {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) (bound : List TermMetaId) {A : GActionPattern Sig}
    (hA : A.constructorOnly = true) : A.normFree T bound = A := by
  rw [GActionPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hA
  cases A <;> simp only [GActionPattern.termArgs, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hA <;> simp only [GActionPattern.normFree]
  all_goals first
    | rw [Checker.normFree_of_constructorOnly hT bound hA]
    | congr 1
      exact (List.map_congr_left fun a ha =>
        Checker.normFree_of_constructorOnly hT bound (hA a ha)).trans (List.map_id _)

/-! ## Holding together -/

/-- **An atom in normal form holds exactly when it does.** -/
theorem _root_.Tamalean.Engine.FormulaAtom.evalT_toNormal (T : GTheory Sig)
    (dt : GDetailedTrace Sig) (bound : List TermMetaId) (tv : Sig.TermValuation)
    (iv : TimeValuation) (a : FormulaAtom Sig) :
    (a.toNormal T bound).evalT T dt tv iv ↔ a.evalT T dt tv iv := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.toNormal, FormulaAtom.evalT, GActionPattern.evalT_normFree]
  | mEq l r =>
      simp only [FormulaAtom.toNormal, FormulaAtom.evalT, GTheory.TermEq, normTerm_eval_normFree]
  | tLt i j => exact Iff.rfl
  | tEq i j => exact Iff.rfl

/-- **A formula in normal form holds exactly when it does**, under every valuation, whatever
the variables taken as bound. -/
theorem _root_.Tamalean.Engine.NNFFormula.evalT_toNormal (T : GTheory Sig)
    (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (tv : Sig.TermValuation)
      (iv : TimeValuation), (φ.toNormal T bound).evalT T dt tv iv ↔ φ.evalT T dt tv iv
  | .tt, _, _, _ => Iff.rfl
  | .ff, _, _, _ => Iff.rfl
  | .atom true a, bound, tv, iv => a.evalT_toNormal T dt bound tv iv
  | .atom false a, bound, tv, iv => not_congr (a.evalT_toNormal T dt bound tv iv)
  | .and l r, bound, tv, iv =>
      and_congr (l.evalT_toNormal T dt bound tv iv) (r.evalT_toNormal T dt bound tv iv)
  | .or l r, bound, tv, iv =>
      or_congr (l.evalT_toNormal T dt bound tv iv) (r.evalT_toNormal T dt bound tv iv)
  | .allM _ x b, bound, _, iv =>
      forall_congr' fun _ => imp_congr_right fun _ => b.evalT_toNormal T dt (x :: bound) _ iv
  | .exM _ x b, bound, _, iv =>
      exists_congr fun _ => and_congr_right fun _ => b.evalT_toNormal T dt (x :: bound) _ iv
  | .allT _ b, bound, tv, _ => forall_congr' fun _ => b.evalT_toNormal T dt bound tv _
  | .exT _ b, bound, tv, _ => exists_congr fun _ => b.evalT_toNormal T dt bound tv _

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A parameter of a node in normal form keeps its value**, up to the normalizer. -/
theorem Node.toNormal_σ_eval (T : GTheory Sig) (tv : Sig.TermValuation) (n : Node Sig)
    (m : TermMetaId) :
    T.normTerm (((n.toNormal T).σ m).eval tv) = T.normTerm ((n.σ m).eval tv) := by
  simp only [Node.σ, Node.toNormal, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some t => exact normTerm_eval_normNodeTerm T t tv

/-- **A constraint in normal form holds exactly when it does**, with the same valuations and
provider assignment. -/
theorem Constraint.holds_toNormal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (c : Constraint Sig) :
    (c.toNormal registry.theory).holds registry dt tv iv π ↔ c.holds registry dt tv iv π := by
  unfold Constraint.toNormal
  split
  · exact Iff.rfl
  · cases c with
    | formula φ | solved φ => exact φ.evalT_toNormal registry.theory dt [] tv iv
    | termCondition c =>
        cases c <;>
          simp only [GTermCondition.toNormal, Constraint.holds, GTermCondition.evalT,
            normTerm_eval_normNodeTerm]
    | node s n =>
        simp only [Constraint.holds]
        refine exists_congr fun hs => and_congr_right fun _ => forall₂_congr fun x _ => ?_
        rw [Node.toNormal_σ_eval registry.theory tv n x]
    | edge s k u l => exact Iff.rfl
    | chain s k u l => exact Iff.rfl
    | irreducible p => exact Iff.rfl
    | irreducibleAC p => exact Iff.rfl
    | last s => exact Iff.rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A context is realized exactly when its normal form is.** -/
theorem CtxRealized.toNormal_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} :
    CtxRealized registry dt (ctx.map (Constraint.toNormal registry.theory)) ↔
      CtxRealized registry dt ctx := by
  unfold CtxRealized
  refine exists_congr fun tv => exists_congr fun iv => exists_congr fun π =>
    and_congr_right fun _ => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun c _ => Constraint.holds_toNormal registry dt tv iv c

/-- **A realized context realizes its normal form**, from which the search starts. -/
theorem CtxRealized.toNormal {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (h : CtxRealized registry dt ctx) :
    CtxRealized registry dt (ctx.map (Constraint.toNormal registry.theory)) :=
  CtxRealized.toNormal_iff.mpr h

/-! ## Over a carrier whose constructors have no equations -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **Over a carrier whose constructors have no equations, a constraint is written as it is.** -/
theorem Constraint.toNormal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (c : Constraint Sig) : c.toNormal T = c := by
  simp [Constraint.toNormal, h]

/-- **A constraint whose terms apply symbols at which the carrier normalizes argument-wise only
is written as it is.** -/
theorem Constraint.toNormal_of_argwiseOnly {T : GTheory Sig} {c : Constraint Sig}
    (h : c.argwiseOnly T = true) : c.toNormal T = c := by
  simp [Constraint.toNormal, h]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The constraints of a context, written as they are there. -/
theorem map_toNormal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (ctx : Ctx Sig) : ctx.map (Constraint.toNormal T) = ctx := by
  conv => rhs; rw [← List.map_id ctx]
  exact List.map_congr_left fun c _ => Constraint.toNormal_of_structural h c

/-! ## Constraints without terms -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A time atom, an edge and a chain are written as they are. -/
theorem Constraint.toNormal_tLt (T : GTheory Sig) (b : Bool) (i j : TimeMetaId) :
    (Constraint.formula (.atom b (.tLt i j))).toNormal T = .formula (.atom b (.tLt i j)) := by
  unfold Constraint.toNormal; split <;> rfl

theorem Constraint.toNormal_tEq (T : GTheory Sig) (b : Bool) (i j : TimeMetaId) :
    (Constraint.formula (.atom b (.tEq i j))).toNormal T = .formula (.atom b (.tEq i j)) := by
  unfold Constraint.toNormal; split <;> rfl

theorem Constraint.toNormal_eqIdx (T : GTheory Sig) (i j : TimeMetaId) :
    (Constraint.eqIdx i j : Constraint Sig).toNormal T = Constraint.eqIdx i j := by
  unfold Constraint.eqIdx; split <;> exact Constraint.toNormal_tEq T _ _ _

theorem Constraint.toNormal_ltIdx (T : GTheory Sig) (i j : TimeMetaId) :
    (Constraint.ltIdx i j : Constraint Sig).toNormal T = Constraint.ltIdx i j :=
  Constraint.toNormal_tLt T _ _ _

theorem Constraint.toNormal_edge (T : GTheory Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.edge s k t l : Constraint Sig).toNormal T = .edge s k t l := by
  unfold Constraint.toNormal; split <;> rfl

theorem Constraint.toNormal_chain (T : GTheory Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : (Constraint.chain s k t l : Constraint Sig).toNormal T = .chain s k t l := by
  unfold Constraint.toNormal; split <;> rfl

/-- A normal-form condition is written as it is: it says the pattern as written is a normal
form. -/
theorem Constraint.toNormal_irreducible (T : GTheory Sig) (p : Sig.GTermPattern) :
    (Constraint.irreducible p).toNormal T = .irreducible p := by
  unfold Constraint.toNormal; split <;> rfl

/-- A node in normal form is a node at its slot, of its rule. -/
theorem Constraint.toNormal_node (T : GTheory Sig) (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).toNormal T =
      .node s (if T.constructorStructural || (Constraint.node s n).argwiseOnly T then n
        else n.toNormal T) := by
  unfold Constraint.toNormal; split <;> simp_all

/-- **The normal form of a constraint** is the constraint, or a formula, a sort condition or a
node in normal form. -/
theorem Constraint.toNormal_cases (T : GTheory Sig) (c : Constraint Sig) :
    c.toNormal T = c ∨ (∃ φ, c = .formula φ ∧ c.toNormal T = .formula (φ.toNormal T [])) ∨
      (∃ d, c = .termCondition d ∧ c.toNormal T = .termCondition (d.toNormal T)) ∨
      (∃ s n, c = .node s n ∧ c.toNormal T = .node s (n.toNormal T)) ∨
      ∃ φ, c = .solved φ ∧ c.toNormal T = .solved (φ.toNormal T []) := by
  unfold Constraint.toNormal
  by_cases h : (T.constructorStructural || c.argwiseOnly T) = true
  · simp only [h, ↓reduceIte, true_or]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | formula φ => exact .inr (.inl ⟨φ, rfl, rfl⟩)
    | termCondition d => exact .inr (.inr (.inl ⟨d, rfl, rfl⟩))
    | node s n => exact .inr (.inr (.inr (.inl ⟨s, n, rfl, rfl⟩)))
    | solved φ => exact .inr (.inr (.inr (.inr ⟨φ, rfl, rfl⟩)))
    | _ => exact .inl rfl

/-- A constraint in normal form is a node exactly when the constraint is. -/
theorem Constraint.isNode_toNormal (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).isNode = c.isNode := by
  unfold Constraint.toNormal; split
  · rfl
  · cases c <;> rfl

/-! ## The parts of a formula -/

/-- **A formula is written as it is** exactly over a carrier whose constructors have no equations,
where each of its atoms is argument-wise only, or where its normal form is itself. -/
theorem Constraint.toNormal_formula_eq_iff (T : GTheory Sig) (φ : NNFFormula Sig) :
    (Constraint.formula φ).toNormal T = .formula φ ↔
      (T.constructorStructural = true ∨ φ.argwiseOnly T = true ∨ φ.toNormal T [] = φ) := by
  unfold Constraint.toNormal
  split
  · rename_i h
    simp only [Bool.or_eq_true, Constraint.argwiseOnly] at h
    simp only [true_iff]
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rename_i h
    simp only [Bool.or_eq_true, Constraint.argwiseOnly, not_or] at h
    dsimp only
    simp only [Constraint.formula.injEq]
    constructor
    · exact fun e => .inr (.inr e)
    · rintro (e | e | e)
      · exact absurd e h.1
      · exact absurd e h.2
      · exact e

/-- **The parts of a conjunction or a disjunction written as it is are written as they are**: the
normal form of a formula is that of each part, under the same binders. -/
theorem Constraint.toNormal_formula_parts {T : GTheory Sig} {a b : NNFFormula Sig}
    (h : (Constraint.formula (.and a b)).toNormal T = .formula (.and a b) ∨
      (Constraint.formula (.or a b)).toNormal T = .formula (.or a b)) :
    (Constraint.formula a).toNormal T = .formula a ∧
      (Constraint.formula b).toNormal T = .formula b := by
  simp only [Constraint.toNormal_formula_eq_iff] at h ⊢
  rcases h with (h | h | h) | (h | h | h)
  · exact ⟨.inl h, .inl h⟩
  · simp only [NNFFormula.argwiseOnly, Bool.and_eq_true] at h
    exact ⟨.inr (.inl h.1), .inr (.inl h.2)⟩
  · simp only [NNFFormula.toNormal, NNFFormula.and.injEq] at h
    exact ⟨.inr (.inr h.1), .inr (.inr h.2)⟩
  · exact ⟨.inl h, .inl h⟩
  · simp only [NNFFormula.argwiseOnly, Bool.and_eq_true] at h
    exact ⟨.inr (.inl h.1), .inr (.inl h.2)⟩
  · simp only [NNFFormula.toNormal, NNFFormula.or.injEq] at h
    exact ⟨.inr (.inr h.1), .inr (.inr h.2)⟩

/-! ## Equations -/

/-- **An equation is written as it is, or with each side as the engine reads a term**
(`normNodeTerm`): it binds no variable. -/
theorem Constraint.toNormal_eqTerm (T : GTheory Sig) (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a b ∨
      (Constraint.eqTerm a b).toNormal T =
        Constraint.eqTerm (normNodeTerm T a) (normNodeTerm T b) := by
  unfold Constraint.toNormal
  split
  · exact .inl rfl
  · right
    simp [Constraint.eqTerm, NNFFormula.toNormal, FormulaAtom.toNormal]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A pattern without a destructor has a normal form as its instance under normal forms**
(`evalNormal`), over a carrier argument-wise at every symbol that is no destructor. -/
theorem evalNormal_of_constructorOnly {T : GTheory Sig}
    (hargwise : ∀ f, Sig.isDestructor f = false → T.argwise f = true) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → evalNormal T p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.all_eq_true] at h
      have hl : ∀ ps : List Sig.GTermPattern, (∀ a ∈ ps, evalNormal T a = true) →
          evalNormalList T ps = true := by
        intro ps hps
        induction ps with
        | nil => rfl
        | cons q qs ihq =>
            simp only [evalNormalList, Bool.and_eq_true]
            exact ⟨hps q List.mem_cons_self, ihq fun a ha => hps a (List.mem_cons_of_mem _ ha)⟩
      have hf : T.argwise f = true := hargwise f h.1
      show (T.argwise f && evalNormalList T args) = true
      rw [hf, hl args fun a ha => ih a ha (h.2 a ha)]
      rfl

/-- The arguments of an application whose instance under normal forms is a normal form by its
shape (`evalNormal`) are so, at a symbol at which the carrier normalizes argument-wise. -/
theorem evalNormal_func_parts {T : GTheory Sig} {f : Sig.FunSym} {args : List Sig.GTermPattern}
    (h : evalNormal T (.func f args) = true) :
    T.argwise f = true ∧ ∀ a ∈ args, evalNormal T a = true := by
  have h' : (T.argwise f && evalNormalList T args) = true := h
  rw [Bool.and_eq_true] at h'
  refine ⟨h'.1, ?_⟩
  have hl : ∀ ps : List Sig.GTermPattern, evalNormalList T ps = true →
      ∀ a ∈ ps, evalNormal T a = true := by
    intro ps hps
    induction ps with
    | nil => intro _ ha; cases ha
    | cons q qs ihq =>
        simp only [evalNormalList, Bool.and_eq_true] at hps
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hps.1
        · exact ihq hps.2 a ha
  exact hl args h'.2

/-- **The encoding of a pattern whose instance under normal forms is a normal form by its shape
(`evalNormal`) is a normal form**: the carrier fixes the atoms, and normalizes an application at
such a symbol argument by argument (`GTheory.argwise_sound`). -/
theorem normTerm_encode_of_evalNormal (T : GTheory Sig) :
    ∀ p : Sig.GTermPattern, evalNormal T p = true → T.normTerm p.encode = p.encode := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact T.atomsFixed.1 _
  | fresh n => intro _; exact T.atomsFixed.1 _
  | const c => intro _; exact T.atomsFixed.2 c
  | func f args ih =>
      intro h
      obtain ⟨hf, ha⟩ := evalNormal_func_parts h
      rw [GTermPattern.encode_func, T.argwise_sound f hf, List.map_map]
      congr 1
      exact List.map_congr_left fun a hm => ih a hm (ha a hm)

/-- A pattern with a normal form as its instance under normal forms by its shape (`evalNormal`)
is its own open normal form. -/
theorem normPat_of_evalNormal (T : GTheory Sig) {t : Sig.GTermPattern}
    (ht : evalNormal T t = true) : Search.normPat T t = t := by
  unfold Search.normPat
  rw [normTerm_encode_of_evalNormal T _ ht, GTermPattern.decode_encode]

/-- **A pattern with a normal form as its instance under normal forms by its shape (`evalNormal`)
is read as it stands** (`normBelow`): it is its own open normal form, and so are its
arguments. -/
theorem normBelow_of_evalNormal (T : GTheory Sig) :
    ∀ {t : Sig.GTermPattern}, evalNormal T t = true → normBelow T t = t := by
  intro t
  induction t using GTermPattern.inductionOn with
  | func f args ih =>
      intro ht
      rw [normBelow_eq, normPat_of_evalNormal T ht]
      split
      · rfl
      · obtain ⟨-, ha⟩ := evalNormal_func_parts ht
        show GTermPattern.func f (args.map (normBelow T)) = _
        congr 1
        exact (List.map_congr_left fun q hq => ih q hq (ha q hq)).trans (List.map_id _)
  | metaVar _ | fresh _ | const _ =>
      intro ht
      rw [normBelow_eq, normPat_of_evalNormal T ht]
      split <;> rfl

/-- **A pattern with a normal form as its instance under normal forms by its shape
(`evalNormal`) is read as it stands** (`normNodeTerm`), over every carrier. -/
theorem normNodeTerm_of_evalNormal (T : GTheory Sig) {t : Sig.GTermPattern}
    (ht : evalNormal T t = true) : normNodeTerm T t = t := by
  unfold normNodeTerm
  split
  · rfl
  · exact normBelow_of_evalNormal T ht

/-- **Every term of the instance of a node in normal form is read as it stands**
(`normNodeTerm`): the node is its own normal form (`Constraint.toNormal`), written as it is where
each term of its instance has a normal form as its instance by its shape (`evalNormal`), or with
each term read so. -/
theorem normNodeTerm_inst_of_normal {T : GTheory Sig} {s : TimeMetaId} {n : Node Sig}
    (h : (Constraint.node s n).toNormal T = .node s n) {t : Sig.GTermPattern} (ht : t ∈ n.inst) :
    normNodeTerm T t = t := by
  by_cases hs : T.constructorStructural = true
  · simp only [normNodeTerm, hs, ↓reduceIte]
  by_cases ha : (Constraint.node s n).argwiseOnly T = true
  · have hl : evalNormalList T n.inst = true := ha
    have hall : ∀ ps : List Sig.GTermPattern, evalNormalList T ps = true →
        ∀ a ∈ ps, evalNormal T a = true := by
      intro ps hps
      induction ps with
      | nil => intro _ ha; cases ha
      | cons q qs ihq =>
          simp only [evalNormalList, Bool.and_eq_true] at hps
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hps.1
          · exact ihq hps.2 a ha
    exact normNodeTerm_of_evalNormal T (hall _ hl t ht)
  · rw [Constraint.toNormal_node] at h
    simp only [hs, ha, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Constraint.node.injEq,
      true_and] at h
    have hi : n.inst.map (normNodeTerm T) = n.inst := congrArg Node.inst h
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    have := congrArg (·[k]?) hi
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some,
      Option.some.injEq] at this
    exact this

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **An equation without destructors is written as it is**, over a carrier argument-wise at
every symbol that is no destructor: every application in it is at such a symbol
(`Constraint.toNormal_of_argwiseOnly`). -/
theorem Constraint.toNormal_eqTerm_of_constructorOnly {T : GTheory Sig}
    (hargwise : ∀ f, Sig.isDestructor f = false → T.argwise f = true) {a b : Sig.GTermPattern}
    (ha : a.constructorOnly = true) (hb : b.constructorOnly = true) :
    (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a b :=
  Constraint.toNormal_of_argwiseOnly (by
    simp only [Constraint.eqTerm, Constraint.argwiseOnly, NNFFormula.argwiseOnly,
      Bool.and_eq_true]
    exact ⟨evalNormal_of_constructorOnly hargwise a ha, evalNormal_of_constructorOnly hargwise b hb⟩)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The names -/

/-- A metavariable of an action in normal form is one of the action. -/
theorem _root_.Tamalean.Spec.GActionPattern.mem_metas_normNode (T : GTheory Sig)
    {A : GActionPattern Sig} {m : TermMetaId} (h : m ∈ (A.normNode T).metas) : m ∈ A.metas := by
  cases A with
  | Fresh t | K t | KU t => exact mem_metas_normNodeTerm T h
  | ProtoAction a args =>
      simp only [GActionPattern.normNode, GAction.metas, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := h
      exact ⟨t, ht, mem_metas_normNodeTerm T hm⟩

/-- A metavariable of an atom in normal form is one of the atom. -/
theorem _root_.Tamalean.Engine.FormulaAtom.mem_termMetas_toNormal (T : GTheory Sig)
    (bound : List TermMetaId) {a : FormulaAtom Sig} {m : TermMetaId}
    (h : m ∈ (a.toNormal T bound).toTrace.termMetas) : m ∈ a.toTrace.termMetas := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.toNormal] at h
      exact GActionPattern.mem_metas_normFree T bound h
  | mEq l r =>
      simp only [FormulaAtom.toNormal, FormulaAtom.toTrace, TraceFormula.termMetas,
        List.mem_append] at h ⊢
      exact h.imp (mem_metas_normFree T bound) (mem_metas_normFree T bound)
  | tLt i j => exact h
  | tEq i j => exact h

/-- A metavariable of a formula in normal form is one of the formula. -/
theorem _root_.Tamalean.Engine.NNFFormula.mem_termMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) {m : TermMetaId},
      m ∈ (φ.toNormal T bound).termMetas → m ∈ φ.termMetas
  | .tt, _, _, h => h
  | .ff, _, _, h => h
  | .atom true a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .atom false a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .and l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_termMetas_toNormal T bound) (r.mem_termMetas_toNormal T bound)
  | .or l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.termMetas, NNFFormula.toTrace,
        TraceFormula.termMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_termMetas_toNormal T bound) (r.mem_termMetas_toNormal T bound)
  | .allM _ x b, bound, _, h => b.mem_termMetas_toNormal T (x :: bound) h
  | .exM _ x b, bound, _, h => b.mem_termMetas_toNormal T (x :: bound) h
  | .allT _ b, bound, _, h => b.mem_termMetas_toNormal T bound h
  | .exT _ b, bound, _, h => b.mem_termMetas_toNormal T bound h

/-- The slots of a formula in normal form are the formula's. -/
theorem _root_.Tamalean.Engine.NNFFormula.timeMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId),
      (φ.toNormal T bound).timeMetas = φ.timeMetas
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom true a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
  | .atom false a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> rfl
  | .and l r, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas]
      rw [← NNFFormula.timeMetas, ← NNFFormula.timeMetas, l.timeMetas_toNormal T bound,
        r.timeMetas_toNormal T bound, NNFFormula.timeMetas, NNFFormula.timeMetas]
  | .or l r, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.timeMetas, NNFFormula.toTrace,
        TraceFormula.timeMetas]
      rw [← NNFFormula.timeMetas, ← NNFFormula.timeMetas, l.timeMetas_toNormal T bound,
        r.timeMetas_toNormal T bound, NNFFormula.timeMetas, NNFFormula.timeMetas]
  | .allM _ x b, bound => b.timeMetas_toNormal T (x :: bound)
  | .exM _ x b, bound => b.timeMetas_toNormal T (x :: bound)
  | .allT _ b, bound => b.timeMetas_toNormal T bound
  | .exT _ b, bound => b.timeMetas_toNormal T bound

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A metavariable of a constraint in normal form is one of the constraint.** -/
theorem Constraint.mem_termMetas_toNormal (T : GTheory Sig) {c : Constraint Sig}
    {m : TermMetaId} (h : m ∈ (c.toNormal T).termMetas) : m ∈ c.termMetas := by
  unfold Constraint.toNormal at h
  split at h
  · exact h
  · cases c with
    | formula φ | solved φ => exact φ.mem_termMetas_toNormal T [] h
    | termCondition c =>
        cases c <;> exact mem_metas_normNodeTerm T h
    | node s n =>
        simp only [Constraint.termMetas, Node.metas, List.mem_flatMap] at h ⊢
        obtain ⟨x, hx, hm⟩ := h
        refine ⟨x, hx, ?_⟩
        simp only [Node.σ, Node.toNormal, List.getD_eq_getElem?_getD, List.getElem?_map] at hm ⊢
        cases hi : n.inst[x.val]? with
        | none => rw [hi] at hm; exact hm
        | some t => rw [hi] at hm; exact mem_metas_normNodeTerm T hm
    | edge s k u l => exact h
    | chain s k u l => exact h
    | irreducible p => exact h
    | irreducibleAC p => exact h
    | last s => exact h

/-- **The slots of a constraint in normal form are the constraint's.** -/
theorem Constraint.timeMetas_toNormal (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).timeMetas = c.timeMetas := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c with
    | formula φ | solved φ => exact φ.timeMetas_toNormal T []
    | _ => rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Without destructors, as written

Over a carrier that normalizes an application of a constructor argument by argument, a term without
destructors is its own reading (`normNodeTerm_of_constructorOnly`), so a formula without
destructors is its own normal form. -/

/-- **A formula without destructors is its own normal form**, over a carrier that normalizes an
application of a constructor argument by argument. -/
theorem _root_.Tamalean.Engine.NNFFormula.toNormal_of_noDestructor {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), φ.passes .noDestructor = true →
      φ.toNormal T bound = φ
  | .tt, _, _ => rfl
  | .ff, _, _ => rfl
  | .atom b a, bound, h => by
      cases a with
      | action A i =>
          have hA : A.constructorOnly = true := by
            rw [← GActionPattern.passes_noDestructor]; exact h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal,
            GActionPattern.normFree_of_constructorOnly hT bound hA]
      | mEq l r =>
          simp only [NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
            Bool.and_eq_true, GTermPattern.passes_noDestructor] at h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal,
            normFree_of_constructorOnly hT bound h.1, normFree_of_constructorOnly hT bound h.2]
      | tLt i j => rfl
      | tEq i j => rfl
  | .and l r, bound, h => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [NNFFormula.toNormal, l.toNormal_of_noDestructor hT bound h.1,
        r.toNormal_of_noDestructor hT bound h.2]
  | .or l r, bound, h => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [NNFFormula.toNormal, l.toNormal_of_noDestructor hT bound h.1,
        r.toNormal_of_noDestructor hT bound h.2]
  | .allM k x f, bound, h => by
      simp only [NNFFormula.toNormal, f.toNormal_of_noDestructor hT (x :: bound) h]
  | .exM k x f, bound, h => by
      simp only [NNFFormula.toNormal, f.toNormal_of_noDestructor hT (x :: bound) h]
  | .allT i f, bound, h => by simp only [NNFFormula.toNormal, f.toNormal_of_noDestructor hT bound h]
  | .exT i f, bound, h => by simp only [NNFFormula.toNormal, f.toNormal_of_noDestructor hT bound h]

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A formula constraint without destructors is written as it is**, over a carrier that
normalizes an application of a constructor argument by argument. -/
theorem Constraint.toNormal_formula_of_noDestructor {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {φ : NNFFormula Sig} (h : φ.passes .noDestructor = true) :
    (Constraint.formula φ).toNormal T = .formula φ := by
  unfold Constraint.toNormal
  split
  · rfl
  · dsimp only
    rw [φ.toNormal_of_noDestructor hT [] h]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Written once, written for good

Every part of the normal form is read as itself again (`normNodeTerm_idem`, `normFree_idem`, which
reads the bound variables where they are, `mem_metas_normFree_iff_of_bound`): so the normal form of
a constraint is its own normal form (`Constraint.toNormal_idem`). -/

/-- An action in normal form is its own normal form. -/
theorem _root_.Tamalean.Spec.GActionPattern.normNode_idem (T : GTheory Sig)
    (A : GActionPattern Sig) : (A.normNode T).normNode T = A.normNode T := by
  cases A <;> simp [GActionPattern.normNode, normNodeTerm_idem, List.map_map, Function.comp_def]

/-- **An atom in normal form is its own normal form.** -/
theorem _root_.Tamalean.Engine.FormulaAtom.toNormal_idem (T : GTheory Sig)
    (bound : List TermMetaId) (a : FormulaAtom Sig) :
    (a.toNormal T bound).toNormal T bound = a.toNormal T bound := by
  cases a with
  | action A i => simp only [FormulaAtom.toNormal, GActionPattern.normFree_idem]
  | mEq l r => simp only [FormulaAtom.toNormal, normFree_idem]
  | tLt i j => rfl
  | tEq i j => rfl

/-- **A formula in normal form is its own normal form.** -/
theorem _root_.Tamalean.Engine.NNFFormula.toNormal_idem (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId),
      (φ.toNormal T bound).toNormal T bound = φ.toNormal T bound
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b a, bound => by
      simp only [NNFFormula.toNormal, FormulaAtom.toNormal_idem]
  | .and l r, bound => by
      simp only [NNFFormula.toNormal, l.toNormal_idem T bound, r.toNormal_idem T bound]
  | .or l r, bound => by
      simp only [NNFFormula.toNormal, l.toNormal_idem T bound, r.toNormal_idem T bound]
  | .allM k x f, bound => by simp only [NNFFormula.toNormal, f.toNormal_idem T (x :: bound)]
  | .exM k x f, bound => by simp only [NNFFormula.toNormal, f.toNormal_idem T (x :: bound)]
  | .allT i f, bound => by simp only [NNFFormula.toNormal, f.toNormal_idem T bound]
  | .exT i f, bound => by simp only [NNFFormula.toNormal, f.toNormal_idem T bound]

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **A constraint in normal form is its own normal form.** -/
theorem Constraint.toNormal_idem (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).toNormal T = c.toNormal T := by
  by_cases h : (T.constructorStructural || c.argwiseOnly T) = true
  · have hc : c.toNormal T = c := by simp only [Constraint.toNormal, h, ↓reduceIte]
    rw [hc, hc]
  · -- the normal form of a constraint the normal form gives is that constraint, or the normal form
    -- of its parts again, which are their own
    have again : ∀ d : Constraint Sig,
        (∀ _ : ¬(T.constructorStructural || d.argwiseOnly T) = true, d.toNormal T = d) →
        d.toNormal T = d := by
      intro d hd
      by_cases h' : (T.constructorStructural || d.argwiseOnly T) = true
      · simp only [Constraint.toNormal, h', ↓reduceIte]
      · exact hd h'
    cases c with
    | formula φ =>
        have hc : (Constraint.formula φ).toNormal T = .formula (φ.toNormal T []) := by
          simp only [Constraint.toNormal, h, Bool.false_eq_true, ↓reduceIte]
        rw [hc]
        refine again _ fun h' => ?_
        simp only [Constraint.toNormal, h', Bool.false_eq_true, ↓reduceIte,
          NNFFormula.toNormal_idem]
    | termCondition c =>
        have hc : (Constraint.termCondition c).toNormal T = .termCondition (c.toNormal T) := by
          simp only [Constraint.toNormal, h, Bool.false_eq_true, ↓reduceIte]
        rw [hc]
        refine again _ fun _ => ?_
        cases c <;> simp [Constraint.toNormal, GTermCondition.toNormal, normNodeTerm_idem]
    | node s n =>
        have hc : (Constraint.node s n).toNormal T = .node s (n.toNormal T) := by
          simp only [Constraint.toNormal, h, Bool.false_eq_true, ↓reduceIte]
        rw [hc]
        refine again _ fun _ => ?_
        simp [Constraint.toNormal, Node.toNormal, Function.comp_def, normNodeTerm_idem]
    | solved φ =>
        have hc : (Constraint.solved φ).toNormal T = .solved (φ.toNormal T []) := by
          simp only [Constraint.toNormal, h, Bool.false_eq_true, ↓reduceIte]
        rw [hc]
        refine again _ fun h' => ?_
        simp only [Constraint.toNormal, h', Bool.false_eq_true, ↓reduceIte,
          NNFFormula.toNormal_idem]
    | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ | last _ =>
        simp only [Constraint.toNormal, ite_self]

/-! ## Normal contexts -/

/-- **Every constraint of the context is in normal form**: it is its own normal form
(`Constraint.toNormal`).  What the normal form leaves as written is so by definition: a
normal-form condition, an edge, a chain, a term of an atom of a formula over a variable the
formula binds (its subterms over none are in normal form), and the head of a term whose normal
form `normNodeTerm` does not take. -/
@[expose] def Ctx.Normal (T : GTheory Sig) (ctx : Ctx Sig) : Prop := ∀ c ∈ ctx, c.toNormal T = c

theorem Ctx.Normal.append {T : GTheory Sig} {X ctx : Ctx Sig} (hX : Ctx.Normal T X)
    (h : Ctx.Normal T ctx) : Ctx.Normal T (X ++ ctx) := fun c hc =>
  (List.mem_append.mp hc).elim (hX c) (h c)

theorem Ctx.Normal.of_subset {T : GTheory Sig} {ctx ctx' : Ctx Sig} (h : Ctx.Normal T ctx)
    (hs : ∀ c ∈ ctx', c ∈ ctx) : Ctx.Normal T ctx' := fun c hc => h c (hs c hc)

theorem Ctx.Normal.filter {T : GTheory Sig} {ctx : Ctx Sig} (h : Ctx.Normal T ctx)
    (keep : Constraint Sig → Bool) : Ctx.Normal T (ctx.filter keep) :=
  h.of_subset fun _ hc => (List.mem_filter.mp hc).1

/-- Constraints written in normal form are in normal form. -/
theorem Ctx.normal_map_toNormal (T : GTheory Sig) (X : Ctx Sig) :
    Ctx.Normal T (X.map (Constraint.toNormal T)) := by
  intro c hc
  obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
  exact Constraint.toNormal_idem T d

/-- **A context written in normal form is in normal form** (`Ctx.toNormal`), as the tactics write
the context a search starts from, the seed of a lemma among them. -/
theorem Ctx.normal_toNormal (T : GTheory Sig) (ctx : Ctx Sig) : Ctx.Normal T (ctx.toNormal T) :=
  Ctx.normal_map_toNormal T ctx

/-- **Over a carrier whose constructors have no equations, every context is in normal form.** -/
theorem Ctx.normal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (ctx : Ctx Sig) : Ctx.Normal T ctx := fun c _ => Constraint.toNormal_of_structural h c

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- The Boolean test of normal form (`ctxNormalB`) decides it. -/
theorem ctxNormalB_iff (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxNormalB T ctx = true ↔ Ctx.Normal T ctx := by
  simp [ctxNormalB, Ctx.Normal, List.all_eq_true]

/-! ## A formula as given, or in normal form -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- A constraint of the context the context has, as given or in normal form. -/
theorem Ctx.containsNormal_of_mem {T : GTheory Sig} {ctx : Ctx Sig} {c : Constraint Sig}
    (h : c ∈ ctx) : ctx.containsNormal T c = true := by
  simp [Ctx.containsNormal, h]

/-- **A formula the context has, as given or in normal form** (`Ctx.containsNormal`): the
context has the formula, or its normal form under no binder, which holds exactly when the formula
does (`NNFFormula.evalT_toNormal`). -/
theorem Ctx.mem_of_containsNormal {T : GTheory Sig} {ctx : Ctx Sig} {ψ : NNFFormula Sig}
    (h : ctx.containsNormal T (.formula ψ) = true) :
    ∃ ψ', Constraint.formula ψ' ∈ ctx ∧ (ψ' = ψ ∨ ψ' = ψ.toNormal T []) := by
  simp only [Ctx.containsNormal, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · exact ⟨ψ, h, .inl rfl⟩
  · rcases Constraint.toNormal_cases T (.formula ψ) with
      e | ⟨_, he, e⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ | ⟨_, he, -⟩
    · rw [e] at h; exact ⟨ψ, h, .inl rfl⟩
    · cases he; rw [e] at h; exact ⟨_, h, .inr rfl⟩
    · cases he
    · cases he
    · cases he

end Tamalean.Engine.Refutation.Checker
