module

public import Tamalean.Metatheory.Search.Invariant.FormulaSim
public import Tamalean.Metatheory.Normalized.TraceEvalDecided
import Tamalean.Metatheory.Theory.FreshSubstSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound

/-!
# What the witness evaluator reads of a quantifier survives a capture-free substitution

Whether the witness evaluator decides a formula (`TraceEval.decidesB`) reads, of each atom under
a quantifier: whether a bound variable sits at an argument-wise position of an action or of a side
of an equation (`argwisePath?`), which bound variables the other side of an equation mentions
(`fixedB`), and whether a slot is a bound one (`tEqGuard`).  Two formulas of one skeleton whose
atoms agree on all of that (`ESim`, an instance of `FSim`) are decided alike
(`ESim.decidesB_eq`).  A capture-free substitution (`decidesB_subst`), the canonical orientation of
time equalities (`esim_canonTEqAll`) and a formula's normal form (`esim_toNormal`) give such
formulas.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-! ## Argument-wise positions -/

section Paths

variable {TSig : GTermSignature} [Destructors TSig] (arg : TSig.FunSym → Bool)

theorem argwisePathList_isSome (x : TermMetaId) :
    ∀ (ps : List (GTermPattern TSig)) (n : Nat),
      (argwisePathList arg x n ps).isSome = ps.any fun p => (argwisePath? arg x p).isSome
  | [], _ => rfl
  | p :: ps, n => by
      rw [argwisePathList]
      split
      · rename_i π hπ
        simp [hπ]
      · rename_i hπ
        simp [hπ, argwisePathList_isSome x ps (n + 1)]

theorem argwisePath?_func_isSome (x : TermMetaId) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (argwisePath? arg x (.func f args)).isSome =
      (arg f && args.any fun p => (argwisePath? arg x p).isSome) := by
  rw [argwisePath?]
  split <;> simp_all [argwisePathList_isSome]

theorem argwisePath?_metaVar_isSome (x y : TermMetaId) :
    (argwisePath? arg x (.metaVar y : GTermPattern TSig)).isSome = decide (y = x) := by
  rw [argwisePath?]
  split <;> simp_all

theorem argwisePath?_fresh (x : TermMetaId) (n : Nat) :
    argwisePath? arg x (.fresh n : GTermPattern TSig) = none := by
  rw [argwisePath?]

theorem argwisePath?_const (x : TermMetaId) (c : String) :
    argwisePath? arg x (.const c : GTermPattern TSig) = none := by
  rw [argwisePath?]

/-- A pattern without `x` has no path to it. -/
theorem argwisePath?_isSome_of_not_mem {x : TermMetaId} :
    ∀ P : GTermPattern TSig, x ∉ P.metas → (argwisePath? arg x P).isSome = false := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      rw [argwisePath?_metaVar_isSome]
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at h
      simp [Ne.symm h]
  | fresh _ => intro _; rw [argwisePath?_fresh]; rfl
  | const _ => intro _; rw [argwisePath?_const]; rfl
  | func f args ih =>
      intro h
      rw [argwisePath?_func_isSome]
      simp only [GTermPattern.metas_func, List.mem_flatMap, not_exists, not_and] at h
      simp only [Bool.and_eq_false_iff, List.any_eq_false, Bool.not_eq_true]
      exact .inr fun a ha => ih a ha (h a ha)

/-- **A substitution that fixes `x` and brings it in nowhere keeps whether a pattern has an
argument-wise path to `x`.** -/
theorem argwisePath?_subst_isSome {σ : TermMetaId → GTermPattern TSig} {x : TermMetaId}
    (hx : σ x = .metaVar x) :
    ∀ P : GTermPattern TSig, (∀ y ∈ P.metas, y ≠ x → x ∉ (σ y).metas) →
      (argwisePath? arg x (P.subst σ)).isSome = (argwisePath? arg x P).isSome := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      rw [GTermPattern.subst_metaVar, argwisePath?_metaVar_isSome]
      by_cases hy : y = x
      · subst hy
        rw [hx, argwisePath?_metaVar_isSome]
      · rw [argwisePath?_isSome_of_not_mem arg _ (h y (by simp) hy)]
        simp [hy]
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTermPattern.subst_func, argwisePath?_func_isSome, argwisePath?_func_isSome,
        List.any_map]
      congr 1
      refine any_congr_mem fun a ha => ?_
      exact ih a ha fun y hy => h y (by
        rw [GTermPattern.metas_func]; exact List.mem_flatMap.mpr ⟨a, ha, hy⟩)

end Paths

theorem actionPath?_isSome (arg : Sig.FunSym → Bool) (x : TermMetaId) (A : GActionPattern Sig) :
    (actionPath? arg x A).isSome = match A with
      | .Fresh t | .K t | .KU t => (argwisePath? arg x t).isSome
      | .ProtoAction _ args => args.any fun p => (argwisePath? arg x p).isSome := by
  cases A <;> simp [actionPath?, argwisePathList_isSome]

theorem actionPath?_subst_isSome (arg : Sig.FunSym → Bool) {σ : TermMetaId → Sig.GTermPattern}
    {x : TermMetaId} (hx : σ x = .metaVar x) (A : GActionPattern Sig)
    (h : ∀ y ∈ A.metas, y ≠ x → x ∉ (σ y).metas) :
    (actionPath? arg x (A.subst σ)).isSome = (actionPath? arg x A).isSome := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GAction.subst, actionPath?_isSome]
      exact argwisePath?_subst_isSome arg hx t h
  | ProtoAction a args =>
      simp only [GAction.subst, actionPath?_isSome, List.any_map]
      refine any_congr_mem fun t ht => argwisePath?_subst_isSome arg hx t fun y hy => h y ?_
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
      exact ⟨t, ht, hy⟩

/-! ## Formulas of one skeleton that the evaluator reads alike -/

/-- The patterns have argument-wise paths to the same variables of `E`. -/
def PathAgree (arg : Sig.FunSym → Bool) (E : List TermMetaId) (p p' : Sig.GTermPattern) : Prop :=
  ∀ x ∈ E, (argwisePath? arg x p).isSome = (argwisePath? arg x p').isSome

/-- What the evaluator reads of an action at the bound variables `E`: to which of them it has
argument-wise paths. -/
@[expose] def EvalAct (arg : Sig.FunSym → Bool) (E : List TermMetaId) (G G' : GActionPattern Sig) :
    Prop :=
  ∀ x ∈ E, (actionPath? arg x G).isSome = (actionPath? arg x G').isSome

/-- What the evaluator reads of a side of an equation at the bound variables `E`: which of them it
mentions, and to which of them it has argument-wise paths. -/
@[expose] def EvalPat (arg : Sig.FunSym → Bool) (E : List TermMetaId) (p p' : Sig.GTermPattern) :
    Prop :=
  ListAgree E p.metas p'.metas ∧ PathAgree arg E p p'

/-- **Two formulas of one skeleton whose atoms the evaluator reads alike.** -/
abbrev ESim (arg : Sig.FunSym → Bool) :
    List TermMetaId → List TimeMetaId → NNFFormula Sig → NNFFormula Sig → Prop :=
  FSim (EvalAct arg) (EvalPat arg)

/-! ## The guards the evaluator reads, alike -/

theorem preferGuards_isSome {G : Type} (cost : G → Nat) (a b : Option (List G)) :
    (preferGuards cost a b).isSome = (a.isSome || b.isSome) := by
  cases a <;> cases b <;> simp only [preferGuards] <;> (try split) <;> rfl

theorem bindAppend_isSome {G : Type} (a b : Option (List G)) :
    (do let gs ← a; let hs ← b; pure (gs ++ hs)).isSome = (a.isSome && b.isSome) := by
  cases a <;> cases b <;> rfl

theorem guardsUnder_isSome {V G : Type} [DecidableEq V] (subst : V → List G → List G → List G)
    (guards : V → List V → Option (List G)) (x y : V) (bound : List V) :
    (guardsUnder subst guards x y bound).isSome =
      (decide (y ≠ x) && ((guards x (y :: bound)).isSome ||
        ((guards x bound).isSome && (guards y (x :: bound)).isSome))) := by
  unfold guardsUnder
  by_cases hyx : y = x
  · simp [hyx]
  · simp only [hyx, ↓reduceIte, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    split
    · rename_i gs h; simp [h]
    · rename_i h
      cases h1 : guards x bound <;> cases h2 : guards y (x :: bound) <;> simp_all

theorem eqGuard_isSome (T : GTheory Sig) (x : TermMetaId) (bound : List TermMetaId)
    (a b : Sig.GTermPattern) :
    (eqGuard T x bound a b).isSome =
      (((argwisePath? T.argwise x a).isSome && fixedB x bound b) ||
        ((argwisePath? T.argwise x b).isSome && fixedB x bound a)) := by
  unfold eqGuard
  cases ha : argwisePath? T.argwise x a <;> cases hb : argwisePath? T.argwise x b <;>
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.true_and,
      Bool.false_or, Bool.or_false] <;>
    split <;> (try split) <;> simp_all

theorem fixedB_iff {x : TermMetaId} {bound : List TermMetaId} {s : Sig.GTermPattern} :
    fixedB x bound s = true ↔ ∀ z ∈ s.metas, z ≠ x ∧ z ∉ bound := by
  simp [fixedB, List.all_eq_true]

theorem fixedB_eq_of_agree {E : List TermMetaId} {x : TermMetaId} {bound : List TermMetaId}
    (hx : x ∈ E) (hb : ∀ z ∈ bound, z ∈ E) {s s' : Sig.GTermPattern}
    (h : ListAgree E s.metas s'.metas) : fixedB x bound s = fixedB x bound s' := by
  apply Bool.eq_iff_iff.mpr
  rw [fixedB_iff, fixedB_iff]
  constructor
  · intro hs z hz
    by_cases hzE : z ∈ E
    · exact hs z ((h z hzE).mpr hz)
    · exact ⟨fun e => hzE (e ▸ hx), fun hzb => hzE (hb z hzb)⟩
  · intro hs z hz
    by_cases hzE : z ∈ E
    · exact hs z ((h z hzE).mp hz)
    · exact ⟨fun e => hzE (e ▸ hx), fun hzb => hzE (hb z hzb)⟩

theorem tEqGuard_isSome (i : TimeMetaId) (bound : List TimeMetaId) (a b : TimeMetaId) :
    (tEqGuard (Sig := Sig) i bound a b).isSome =
      (decide (a = i ∧ b ≠ i ∧ b ∉ bound) ||
        decide (b = i ∧ a ≠ i ∧ a ∉ bound)) := by
  unfold tEqGuard
  split
  · rename_i h; simp [h]
  · rename_i h
    split
    · rename_i h'; simp [h']
    · rename_i h'; simp [h, h']

theorem tEqGuard_isSome_agree {T : List TimeMetaId} {i : TimeMetaId} {bound : List TimeMetaId}
    (hi : i ∈ T) (hb : ∀ u ∈ bound, u ∈ T) {a b a' b' : TimeMetaId}
    (h : (TAgree T a a' ∧ TAgree T b b') ∨ (TAgree T a b' ∧ TAgree T b a')) :
    (tEqGuard (Sig := Sig) i bound a b).isSome = (tEqGuard (Sig := Sig) i bound a' b').isSome := by
  rw [tEqGuard_isSome, tEqGuard_isSome]
  rcases h with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · have e1 : a = i ↔ a' = i := ⟨fun h => (ha i hi).mp h.symm |>.symm,
      fun h => ((ha i hi).mpr h.symm).symm⟩
    have e2 : b = i ↔ b' = i := ⟨fun h => (hb' i hi).mp h.symm |>.symm,
      fun h => ((hb' i hi).mpr h.symm).symm⟩
    have e3 := ha.mem_iff hb
    have e4 := hb'.mem_iff hb
    simp only [ne_eq, e1, e2, e3, e4]
  · have e1 : a = i ↔ b' = i := ⟨fun h => (ha i hi).mp h.symm |>.symm,
      fun h => ((ha i hi).mpr h.symm).symm⟩
    have e2 : b = i ↔ a' = i := ⟨fun h => (hb' i hi).mp h.symm |>.symm,
      fun h => ((hb' i hi).mpr h.symm).symm⟩
    have e3 := ha.mem_iff hb
    have e4 := hb'.mem_iff hb
    simp only [ne_eq, e1, e2, e3, e4, Bool.or_comm]

variable {T : GTheory Sig}

/-- **Formulas the evaluator reads alike have positive guards for the same variables.** -/
theorem ESim.posGuards_isSome {E : List TermMetaId} {Tm : List TimeMetaId}
    {φ φ' : NNFFormula Sig} (h : ESim T.argwise E Tm φ φ') :
    ∀ x ∈ E, ∀ bound, (∀ z ∈ bound, z ∈ E) →
      (posGuards T x bound φ).isSome = (posGuards T x bound φ').isSome := by
  induction h with
  | tt => intros; rfl
  | ff => intros; rfl
  | atom b ha =>
      rename_i E Tm a a'
      intro x hx bound hb
      cases b with
      | false => cases a <;> cases a' <;> rfl
      | true =>
          cases a <;> cases a' <;> simp only [AtomSim] at ha <;>
            first
            | rfl
            | (simp only [posGuards, Option.isSome_map]; exact ha.1 x hx)
            | (simp only [posGuards, eqGuard_isSome]
               rw [ha.1.2 x hx, ha.2.2 x hx, fixedB_eq_of_agree hx hb ha.1.1,
                 fixedB_eq_of_agree hx hb ha.2.1])
  | and _ _ ihl ihr =>
      intro x hx bound hb
      simp only [posGuards, preferGuards_isSome, ihl x hx bound hb, ihr x hx bound hb]
  | or _ _ ihl ihr =>
      intro x hx bound hb
      simp only [posGuards, bindAppend_isSome, ihl x hx bound hb, ihr x hx bound hb]
  | allM => intros; rfl
  | exM s y _ ih =>
      intro x hx bound hb
      simp only [posGuards, guardsUnder_isSome]
      rw [ih x (List.mem_cons_of_mem _ hx) (y :: bound) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb z hz)),
        ih x (List.mem_cons_of_mem _ hx) bound (fun z hz => List.mem_cons_of_mem _ (hb z hz)),
        ih y List.mem_cons_self (x :: bound) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_of_mem _ hx
          · exact List.mem_cons_of_mem _ (hb z hz))]
  | allT => intros; rfl
  | exT i _ ih =>
      intro x hx bound hb
      simp only [posGuards]
      exact ih x hx bound hb

/-- **Formulas the evaluator reads alike have negative guards for the same variables.** -/
theorem ESim.negGuards_isSome {E : List TermMetaId} {Tm : List TimeMetaId}
    {φ φ' : NNFFormula Sig} (h : ESim T.argwise E Tm φ φ') :
    ∀ x ∈ E, ∀ bound, (∀ z ∈ bound, z ∈ E) →
      (negGuards T x bound φ).isSome = (negGuards T x bound φ').isSome := by
  induction h with
  | tt => intros; rfl
  | ff => intros; rfl
  | atom b ha =>
      rename_i E Tm a a'
      intro x hx bound hb
      cases b with
      | true => cases a <;> cases a' <;> rfl
      | false =>
          cases a <;> cases a' <;> simp only [AtomSim] at ha <;>
            first
            | rfl
            | (simp only [negGuards, Option.isSome_map]; exact ha.1 x hx)
            | (simp only [negGuards, eqGuard_isSome]
               rw [ha.1.2 x hx, ha.2.2 x hx, fixedB_eq_of_agree hx hb ha.1.1,
                 fixedB_eq_of_agree hx hb ha.2.1])
  | and _ _ ihl ihr =>
      intro x hx bound hb
      simp only [negGuards, bindAppend_isSome, ihl x hx bound hb, ihr x hx bound hb]
  | or _ _ ihl ihr =>
      intro x hx bound hb
      simp only [negGuards, preferGuards_isSome, ihl x hx bound hb, ihr x hx bound hb]
  | exM => intros; rfl
  | allM s y _ ih =>
      intro x hx bound hb
      simp only [negGuards, guardsUnder_isSome]
      rw [ih x (List.mem_cons_of_mem _ hx) (y :: bound) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb z hz)),
        ih x (List.mem_cons_of_mem _ hx) bound (fun z hz => List.mem_cons_of_mem _ (hb z hz)),
        ih y List.mem_cons_self (x :: bound) (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_of_mem _ hx
          · exact List.mem_cons_of_mem _ (hb z hz))]
  | exT => intros; rfl
  | allT i _ ih =>
      intro x hx bound hb
      simp only [negGuards]
      exact ih x hx bound hb

/-- **Formulas the evaluator reads alike have positive guards for the same slots.** -/
theorem ESim.posTimeGuards_isSome {E : List TermMetaId} {Tm : List TimeMetaId}
    {φ φ' : NNFFormula Sig} (h : ESim T.argwise E Tm φ φ') :
    ∀ i ∈ Tm, ∀ bound, (∀ u ∈ bound, u ∈ Tm) →
      (posTimeGuards (Sig := Sig) i bound φ).isSome =
        (posTimeGuards (Sig := Sig) i bound φ').isSome := by
  induction h with
  | tt => intros; rfl
  | ff => intros; rfl
  | atom b ha =>
      rename_i E Tm a a'
      intro i hi bound hb
      cases b with
      | false => cases a <;> cases a' <;> rfl
      | true =>
          cases a <;> cases a' <;> simp only [AtomSim] at ha <;>
            first
            | rfl
            | (rename_i G j G' j'
               simp only [posTimeGuards]
               by_cases hj : j = i
               · simp only [hj, (ha.2.eq_iff hi).mp hj, ↓reduceIte, Option.isSome_some]
               · have hj' : ¬ j' = i := fun h => hj ((ha.2.eq_iff hi).mpr h)
                 simp only [hj, hj', ↓reduceIte])
            | (simp only [posTimeGuards]; exact tEqGuard_isSome_agree hi hb ha)
  | and _ _ ihl ihr =>
      intro i hi bound hb
      simp only [posTimeGuards, preferGuards_isSome, ihl i hi bound hb, ihr i hi bound hb]
  | or _ _ ihl ihr =>
      intro i hi bound hb
      simp only [posTimeGuards, bindAppend_isSome, ihl i hi bound hb, ihr i hi bound hb]
  | allM s y _ ih =>
      intro i hi bound hb
      cases s with
      | msg => simp only [posTimeGuards]; exact ih i hi bound hb
      | fresh | pub => rfl
  | exM s y _ ih =>
      intro i hi bound hb
      simp only [posTimeGuards]
      exact ih i hi bound hb
  | allT j _ ih =>
      intro i hi bound hb
      simp only [posTimeGuards]
      split
      · rfl
      · exact ih i (List.mem_cons_of_mem _ hi) (j :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb u hu))
  | exT j _ ih =>
      intro i hi bound hb
      simp only [posTimeGuards, guardsUnder_isSome]
      rw [ih i (List.mem_cons_of_mem _ hi) (j :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb u hu)),
        ih i (List.mem_cons_of_mem _ hi) bound (fun u hu => List.mem_cons_of_mem _ (hb u hu)),
        ih j List.mem_cons_self (i :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_of_mem _ hi
          · exact List.mem_cons_of_mem _ (hb u hu))]

/-- **Formulas the evaluator reads alike have negative guards for the same slots.** -/
theorem ESim.negTimeGuards_isSome {E : List TermMetaId} {Tm : List TimeMetaId}
    {φ φ' : NNFFormula Sig} (h : ESim T.argwise E Tm φ φ') :
    ∀ i ∈ Tm, ∀ bound, (∀ u ∈ bound, u ∈ Tm) →
      (negTimeGuards (Sig := Sig) i bound φ).isSome =
        (negTimeGuards (Sig := Sig) i bound φ').isSome := by
  induction h with
  | tt => intros; rfl
  | ff => intros; rfl
  | atom b ha =>
      rename_i E Tm a a'
      intro i hi bound hb
      cases b with
      | true => cases a <;> cases a' <;> rfl
      | false =>
          cases a <;> cases a' <;> simp only [AtomSim] at ha <;>
            first
            | rfl
            | (rename_i G j G' j'
               simp only [negTimeGuards]
               by_cases hj : j = i
               · simp only [hj, (ha.2.eq_iff hi).mp hj, ↓reduceIte, Option.isSome_some]
               · have hj' : ¬ j' = i := fun h => hj ((ha.2.eq_iff hi).mpr h)
                 simp only [hj, hj', ↓reduceIte])
            | (simp only [negTimeGuards]; exact tEqGuard_isSome_agree hi hb ha)
  | and _ _ ihl ihr =>
      intro i hi bound hb
      simp only [negTimeGuards, bindAppend_isSome, ihl i hi bound hb, ihr i hi bound hb]
  | or _ _ ihl ihr =>
      intro i hi bound hb
      simp only [negTimeGuards, preferGuards_isSome, ihl i hi bound hb, ihr i hi bound hb]
  | allM s y _ ih =>
      intro i hi bound hb
      simp only [negTimeGuards]
      exact ih i hi bound hb
  | exM => intros; rfl
  | exT j _ ih =>
      intro i hi bound hb
      simp only [negTimeGuards]
      split
      · rfl
      · exact ih i (List.mem_cons_of_mem _ hi) (j :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb u hu))
  | allT j _ ih =>
      intro i hi bound hb
      simp only [negTimeGuards, guardsUnder_isSome]
      rw [ih i (List.mem_cons_of_mem _ hi) (j :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hb u hu)),
        ih i (List.mem_cons_of_mem _ hi) bound (fun u hu => List.mem_cons_of_mem _ (hb u hu)),
        ih j List.mem_cons_self (i :: bound) (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_of_mem _ hi
          · exact List.mem_cons_of_mem _ (hb u hu))]

/-- **Formulas the evaluator reads alike are decided alike.** -/
theorem ESim.decidesB_eq {E : List TermMetaId} {Tm : List TimeMetaId} {φ φ' : NNFFormula Sig}
    (h : ESim T.argwise E Tm φ φ') : decidesB T φ = decidesB T φ' := by
  induction h with
  | tt => rfl
  | ff => rfl
  | atom => rfl
  | and _ _ ihl ihr => simp only [decidesB, ihl, ihr]
  | or _ _ ihl ihr => simp only [decidesB, ihl, ihr]
  | allM s x hb ih =>
      simp only [decidesB, ih,
        ESim.negGuards_isSome hb x List.mem_cons_self [] (fun _ h => nomatch h)]
  | exM s x hb ih =>
      simp only [decidesB, ih,
        ESim.posGuards_isSome hb x List.mem_cons_self [] (fun _ h => nomatch h)]
  | allT i hb ih =>
      simp only [decidesB, ih,
        ESim.negTimeGuards_isSome hb i List.mem_cons_self [] (fun _ h => nomatch h)]
  | exT i hb ih =>
      simp only [decidesB, ih,
        ESim.posTimeGuards_isSome hb i List.mem_cons_self [] (fun _ h => nomatch h)]

/-! ## Substitution and orientation -/

theorem evalPat_subst (arg : Sig.FunSym → Bool) {E : List TermMetaId}
    {σ : TermMetaId → Sig.GTermPattern} (hE : ∀ x ∈ E, σ x = .metaVar x) (P : Sig.GTermPattern)
    (hfree : ∀ y ∈ P.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) : EvalPat arg E P (P.subst σ) := by
  refine ⟨listAgree_subst hE P hfree, fun x hx => ?_⟩
  refine (argwisePath?_subst_isSome arg (hE x hx) P fun y hy hyx => ?_).symm
  by_cases hyE : y ∈ E
  · rw [hE y hyE]
    simpa using Ne.symm hyx
  · exact hfree y hy hyE x hx

theorem evalAct_subst (arg : Sig.FunSym → Bool) {E : List TermMetaId}
    {σ : TermMetaId → Sig.GTermPattern} (hE : ∀ x ∈ E, σ x = .metaVar x) (A : GActionPattern Sig)
    (hfree : ∀ y ∈ A.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) : EvalAct arg E A (A.subst σ) := by
  refine fun x hx => (actionPath?_subst_isSome arg (hE x hx) A fun y hy hyx => ?_).symm
  by_cases hyE : y ∈ E
  · rw [hE y hyE]
    simpa using Ne.symm hyx
  · exact hfree y hy hyE x hx

/-- **A capture-free substitution keeps a formula one the evaluator decides.** -/
theorem decidesB_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) :
    decidesB T (φ.subst σ ρ) = decidesB T φ :=
  (ESim.decidesB_eq (fsim_subst_nil (evalAct_subst T.argwise) (evalPat_subst T.argwise) hc)).symm

theorem esim_canonTEqAll (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId)
    (φ : NNFFormula Sig) : ESim arg E T φ (canonTEqAll φ) :=
  fsim_canonTEqAll (fun _ _ _ _ => rfl) (fun _ _ => ⟨ListAgree.refl _ _, fun _ _ => rfl⟩) E T φ

/-! ## The normal form -/

/-- **A term so read has an argument-wise path to a bound variable exactly where the term has
one**: a subterm that mentions a bound variable keeps its head, and one that mentions none
mentions none in normal form. -/
theorem argwisePath?_normFree_isSome (arg : Sig.FunSym → Bool) (T : GTheory Sig)
    (bound : List TermMetaId) {x : TermMetaId} (hx : x ∈ bound) :
    ∀ p : Sig.GTermPattern,
      (argwisePath? arg x (p.normFree T bound)).isSome = (argwisePath? arg x p).isSome := by
  intro p
  by_cases h : p.metas.any bound.contains = true
  · induction p using GTermPattern.inductionOn with
    | metaVar m => rw [GTermPattern.normFree_metaVar_of_bound T h]
    | fresh _ | const _ => simp at h
    | func f args ih =>
        rw [GTermPattern.normFree_func_of_bound T h, argwisePath?_func_isSome,
          argwisePath?_func_isSome, List.any_map]
        congr 1
        refine any_congr_mem fun a ha => ?_
        by_cases ha' : a.metas.any bound.contains = true
        · exact ih a ha ha'
        · have hxa : x ∉ a.metas := fun hm =>
            ha' (List.any_eq_true.mpr ⟨x, hm, List.contains_iff_mem.mpr hx⟩)
          rw [Function.comp_apply, argwisePath?_isSome_of_not_mem arg _ hxa,
            argwisePath?_isSome_of_not_mem arg _ fun hm => hxa (mem_metas_normFree T bound hm)]
  · have hxp : x ∉ p.metas := fun hm =>
      h (List.any_eq_true.mpr ⟨x, hm, List.contains_iff_mem.mpr hx⟩)
    rw [argwisePath?_isSome_of_not_mem arg _ hxp,
      argwisePath?_isSome_of_not_mem arg _ fun hm => hxp (mem_metas_normFree T bound hm)]

/-- **A formula in normal form is read by the witness evaluator as the formula is.** -/
theorem esim_toNormal (T : GTheory Sig) (φ : NNFFormula Sig) (bound : List TermMetaId)
    (Tm : List TimeMetaId) : ESim T.argwise bound Tm φ (φ.toNormal T bound) := by
  refine fsim_toNormal T (fun bound G x hx => ?_) (fun bound p =>
    ⟨fun _ hu => (mem_metas_normFree_iff_of_bound T hu).symm,
      fun _ hx => (argwisePath?_normFree_isSome _ T bound hx p).symm⟩) φ bound Tm
  cases G with
  | Fresh t | K t | KU t =>
      simp only [GActionPattern.normFree, actionPath?_isSome]
      exact (argwisePath?_normFree_isSome _ T bound hx t).symm
  | ProtoAction a args =>
      simp only [GActionPattern.normFree, actionPath?_isSome, List.any_map]
      exact any_congr_mem fun t _ => (argwisePath?_normFree_isSome _ T bound hx t).symm

end Tamalean.Metatheory.Refutation.Search
