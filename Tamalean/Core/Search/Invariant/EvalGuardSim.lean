module

public import Tamalean.Core.Search.Invariant.InstanceSim
public import Tamalean.Core.Normalized.TraceEvalDecided
public import Tamalean.Core.Theory.FreshSubstSound

/-!
# What the witness evaluator reads of a quantifier survives a capture-free substitution

Whether the witness evaluator decides a formula (`TraceEval.decidesB`) reads, of each atom under
a quantifier: whether a bound variable sits at an argument-wise position of an action or of a side
of an equation (`argwisePath?`), which bound variables the other side of an equation mentions
(`fixedB`), and whether a slot is a bound one (`tEqGuard`).  Two formulas of one skeleton whose
atoms agree on all of that (`ESim`) are decided alike (`ESim.decidesB_eq`).  A capture-free
substitution (`esim_subst`), the canonical orientation of time equalities (`esim_canonTEqAll`)
and a rewriting into a pattern of the same positions (`esim_replaceFormula`) give such formulas,
as `Sim` has them for the check's reading of a universal (`GuardSim.lean`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature}

theorem any_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.any_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-! ## Argument-wise positions -/

section Paths

variable {TSig : GTermSignature} (arg : TSig.FunSym → Bool)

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

/-- **A rewriting into a pattern with paths to the same variables keeps whether a pattern has
one.** -/
theorem argwisePath?_replaceP_isSome {p q : GTermPattern TSig} {x : TermMetaId}
    (hpq : (argwisePath? arg x p).isSome = (argwisePath? arg x q).isSome) :
    ∀ P : GTermPattern TSig,
      (argwisePath? arg x (P.replaceP p q)).isSome = (argwisePath? arg x P).isSome := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; rw [h, hpq]
      · rfl
  | fresh _ | const _ =>
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; rw [h, hpq]
      · rfl
  | func f args ih =>
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i h; rw [h, hpq]
      · rw [argwisePath?_func_isSome, argwisePath?_func_isSome, List.any_map]
        congr 1
        exact any_congr_mem fun a ha => ih a ha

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
      simp only [GActionPattern.subst, actionPath?_isSome]
      exact argwisePath?_subst_isSome arg hx t h
  | ProtoAction a args =>
      simp only [GActionPattern.subst, actionPath?_isSome, List.any_map]
      refine any_congr_mem fun t ht => argwisePath?_subst_isSome arg hx t fun y hy => h y ?_
      simp only [GActionPattern.metas_ProtoAction, List.mem_flatMap]
      exact ⟨t, ht, hy⟩

theorem actionPath?_replaceP_isSome (arg : Sig.FunSym → Bool) {p q : Sig.GTermPattern}
    {x : TermMetaId} (hpq : (argwisePath? arg x p).isSome = (argwisePath? arg x q).isSome)
    (A : GActionPattern Sig) :
    (actionPath? arg x (A.replaceP p q)).isSome = (actionPath? arg x A).isSome := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GActionPattern.replaceP, actionPath?_isSome]
      exact argwisePath?_replaceP_isSome arg hpq t
  | ProtoAction a args =>
      simp only [GActionPattern.replaceP, actionPath?_isSome, List.any_map]
      exact any_congr_mem fun t _ => argwisePath?_replaceP_isSome arg hpq t

/-! ## Paths read through an encoding of the metavariables -/

section Encoding

variable {TSig : GTermSignature} (arg : TSig.FunSym → Bool)

mutual
/-- The term has the term `a` at an argument-wise position. -/
def argwiseHas (a : GTerm TSig) : GTerm TSig → Bool
  | .func f args => decide (GTerm.func f args = a) || (arg f && argwiseHasList a args)
  | t => decide (t = a)
/-- `argwiseHas` in some term of the list. -/
def argwiseHasList (a : GTerm TSig) : List (GTerm TSig) → Bool
  | [] => false
  | t :: ts => argwiseHas a t || argwiseHasList a ts
end

theorem argwiseHasList_eq (a : GTerm TSig) (ts : List (GTerm TSig)) :
    argwiseHasList arg a ts = ts.any (argwiseHas arg a) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [argwiseHasList, ih]

/-- A term has a fresh name at an argument-wise position only below its ceiling. -/
theorem lt_freshCeil_of_argwiseHas {n : Nat} :
    ∀ t : GTerm TSig, argwiseHas arg (.fresh n) t = true → n < t.freshCeil := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh m =>
      intro h
      simp only [argwiseHas, decide_eq_true_eq, GTerm.fresh.injEq] at h
      subst h
      simp [GTerm.freshCeil]
  | const c => intro h; simp [argwiseHas] at h
  | func f args ih =>
      intro h
      simp only [argwiseHas, reduceCtorEq, decide_false, Bool.false_or, Bool.and_eq_true,
        argwiseHasList_eq, List.any_eq_true] at h
      obtain ⟨-, t, ht, htn⟩ := h
      have := ih t ht htn
      show n < GTerm.freshCeilList args
      exact Nat.lt_of_lt_of_le this (GTerm.freshCeil_le_of_mem ht)

/-- **A pattern has an argument-wise path to `x` exactly when its encoding has `x`'s name at an
argument-wise position**, the names of the encoding above those of the pattern. -/
theorem argwisePath?_isSome_encode {off : Nat} (x : TermMetaId) :
    ∀ P : GTermPattern TSig, P.freshCeil ≤ off →
      (argwisePath? arg x P).isSome =
        argwiseHas arg (.fresh (off + x.val)) (P.encodeMetas off) := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar y =>
      intro _
      rw [argwisePath?_metaVar_isSome]
      simp only [GTermPattern.encodeMetas, argwiseHas, GTerm.fresh.injEq, Nat.add_left_cancel_iff]
      exact decide_eq_decide.mpr ⟨fun h => h ▸ rfl, fun h => by cases x; cases y; simp_all⟩
  | fresh n =>
      intro h
      rw [argwisePath?_fresh]
      simp only [GTermPattern.encodeMetas, Option.isSome_none]
      cases hc : argwiseHas arg (.fresh (off + x.val)) (.fresh n : GTerm TSig)
      · rfl
      · have := lt_freshCeil_of_argwiseHas arg (.fresh n) hc
        simp only [GTermPattern.freshCeil] at h
        simp only [GTerm.freshCeil] at this
        omega
  | const c =>
      intro _
      rw [argwisePath?_const]
      simp only [GTermPattern.encodeMetas, Option.isSome_none]
      cases hc : argwiseHas arg (.fresh (off + x.val)) (.const c : GTerm TSig)
      · rfl
      · have := lt_freshCeil_of_argwiseHas arg (.const c) hc
        simp [GTerm.freshCeil] at this
  | func f args ih =>
      intro h
      rw [argwisePath?_func_isSome, GTermPattern.encodeMetas_func]
      simp only [argwiseHas, reduceCtorEq, decide_false, Bool.false_or, argwiseHasList_eq,
        List.any_map]
      congr 1
      refine any_congr_mem fun a ha => ih a ha ?_
      have h' : GTermPattern.freshCeilList args ≤ off := h
      exact Nat.le_trans (GTermPattern.freshCeil_le_of_mem ha) h'

/-- **Two patterns of one encoding have argument-wise paths to the same variables.** -/
theorem argwisePath?_isSome_of_encode_eq {p q : GTermPattern TSig}
    (h : p.encodeMetas (max p.freshCeil q.freshCeil) = q.encodeMetas (max p.freshCeil q.freshCeil))
    (x : TermMetaId) : (argwisePath? arg x p).isSome = (argwisePath? arg x q).isSome := by
  rw [argwisePath?_isSome_encode arg x p (Nat.le_max_left _ _),
    argwisePath?_isSome_encode arg x q (Nat.le_max_right _ _), h]

end Encoding

/-! ## Formulas of one skeleton that the evaluator reads alike -/

/-- The patterns have argument-wise paths to the same variables of `E`. -/
def PathAgree (arg : Sig.FunSym → Bool) (E : List TermMetaId) (p p' : Sig.GTermPattern) : Prop :=
  ∀ x ∈ E, (argwisePath? arg x p).isSome = (argwisePath? arg x p').isSome

/-- **Two atoms the evaluator reads alike at the bound variables `E` and slots `T`**: of one
constructor, an action with paths to the same variables of `E` at slots that agree on `T`, an
equation whose sides mention the same variables of `E` and have paths to the same ones, time
atoms at slots that agree on `T`, a time equality possibly turned round. -/
def EAtomAgree (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    FormulaAtom Sig → FormulaAtom Sig → Prop
  | .action G i, .action G' i' =>
      (∀ x ∈ E, (actionPath? arg x G).isSome = (actionPath? arg x G').isSome) ∧ TAgree T i i'
  | .mEq s t, .mEq s' t' =>
      ListAgree E s.metas s'.metas ∧ ListAgree E t.metas t'.metas ∧ PathAgree arg E s s' ∧
        PathAgree arg E t t'
  | .tEq i j, .tEq i' j' =>
      (TAgree T i i' ∧ TAgree T j j') ∨ (TAgree T i j' ∧ TAgree T j i')
  | .tLt i j, .tLt i' j' => TAgree T i i' ∧ TAgree T j j'
  | _, _ => False

/-- **Two formulas of one skeleton whose atoms the evaluator reads alike**, at the variables and
slots of `E` and `T` and those bound on the way to the atom. -/
inductive ESim (arg : Sig.FunSym → Bool) :
    List TermMetaId → List TimeMetaId → NNFFormula Sig → NNFFormula Sig → Prop
  | tt (E T) : ESim arg E T .tt .tt
  | ff (E T) : ESim arg E T .ff .ff
  | atom {E T} (b : Bool) {a a' : FormulaAtom Sig} : EAtomAgree arg E T a a' →
      ESim arg E T (.atom b a) (.atom b a')
  | and {E T} {l l' r r' : NNFFormula Sig} : ESim arg E T l l' → ESim arg E T r r' →
      ESim arg E T (.and l r) (.and l' r')
  | or {E T} {l l' r r' : NNFFormula Sig} : ESim arg E T l l' → ESim arg E T r r' →
      ESim arg E T (.or l r) (.or l' r')
  | allM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : ESim arg (x :: E) T b b' →
      ESim arg E T (.allM s x b) (.allM s x b')
  | exM {E T} (s : VarSort) (x : TermMetaId) {b b' : NNFFormula Sig} : ESim arg (x :: E) T b b' →
      ESim arg E T (.exM s x b) (.exM s x b')
  | allT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : ESim arg E (i :: T) b b' →
      ESim arg E T (.allT i b) (.allT i b')
  | exT {E T} (i : TimeMetaId) {b b' : NNFFormula Sig} : ESim arg E (i :: T) b b' →
      ESim arg E T (.exT i b) (.exT i b')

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
    (try split) <;> (try split) <;> simp_all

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
    (tEqGuard i bound a b).isSome =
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
    (tEqGuard i bound a b).isSome = (tEqGuard i bound a' b').isSome := by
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

theorem TAgree.eq_iff {T : List TimeMetaId} {i i' u : TimeMetaId} (h : TAgree T i i')
    (hu : u ∈ T) : i = u ↔ i' = u :=
  ⟨fun e => ((h u hu).mp e.symm).symm, fun e => ((h u hu).mpr e.symm).symm⟩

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
          cases a <;> cases a' <;> simp only [EAtomAgree] at ha <;>
            first
            | rfl
            | (simp only [posGuards, Option.isSome_map]; exact ha.1 x hx)
            | (simp only [posGuards, eqGuard_isSome]
               rw [ha.2.2.1 x hx, ha.2.2.2 x hx, fixedB_eq_of_agree hx hb ha.1,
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
          cases a <;> cases a' <;> simp only [EAtomAgree] at ha <;>
            first
            | rfl
            | (simp only [negGuards, Option.isSome_map]; exact ha.1 x hx)
            | (simp only [negGuards, eqGuard_isSome]
               rw [ha.2.2.1 x hx, ha.2.2.2 x hx, fixedB_eq_of_agree hx hb ha.1,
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
          cases a <;> cases a' <;> simp only [EAtomAgree] at ha <;>
            first
            | rfl
            | (rename_i G j G' j'
               simp only [posTimeGuards]
               by_cases hj : j = i
               · simp only [hj, (ha.2.eq_iff hi).mp hj, ↓reduceIte]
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
          cases a <;> cases a' <;> simp only [EAtomAgree] at ha <;>
            first
            | rfl
            | (rename_i G j G' j'
               simp only [negTimeGuards]
               by_cases hj : j = i
               · simp only [hj, (ha.2.eq_iff hi).mp hj, ↓reduceIte]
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
      simp only [decidesB, ih, hb.negGuards_isSome x List.mem_cons_self [] (fun _ h => nomatch h)]
  | exM s x hb ih =>
      simp only [decidesB, ih, hb.posGuards_isSome x List.mem_cons_self [] (fun _ h => nomatch h)]
  | allT i hb ih =>
      simp only [decidesB, ih,
        hb.negTimeGuards_isSome i List.mem_cons_self [] (fun _ h => nomatch h)]
  | exT i hb ih =>
      simp only [decidesB, ih,
        hb.posTimeGuards_isSome i List.mem_cons_self [] (fun _ h => nomatch h)]

/-! ## Substitution, orientation and rewriting -/

theorem pathAgree_subst (arg : Sig.FunSym → Bool) {E : List TermMetaId}
    {σ : TermMetaId → Sig.GTermPattern} (hE : ∀ x ∈ E, σ x = .metaVar x)
    {L : List TermMetaId}
    (P : Sig.GTermPattern) (hL : ∀ y ∈ P.metas, y ∈ L)
    (hfree : ∀ y ∈ L, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) :
    PathAgree arg E P (P.subst σ) := by
  intro x hx
  refine (argwisePath?_subst_isSome arg (hE x hx) P fun y hy hyx => ?_).symm
  by_cases hyE : y ∈ E
  · rw [hE y hyE]
    simpa using Ne.symm hyx
  · exact hfree y (hL y hy) hyE x hx

/-- **A capture-free substitution gives a formula the evaluator reads alike**, where it fixes the
bound variables of `E` and `T` and brings none of them in. -/
theorem esim_subst (arg : Sig.FunSym → Bool) :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} {E : List TermMetaId} {T : List TimeMetaId},
    (∀ x ∈ E, σ x = .metaVar x) → (∀ u ∈ T, ρ u = u) →
    (∀ y ∈ φ.freeTermMetas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas) →
    (∀ j ∈ φ.freeTimeMetas, j ∉ T → ρ j ∉ T) → φ.captureFree σ ρ = true →
    ESim arg E T φ (φ.subst σ ρ)
  | .tt, _, _, _, _, _, _, _, _, _ => .tt _ _
  | .ff, _, _, _, _, _, _, _, _, _ => .ff _ _
  | .atom b a, σ, ρ, E, T, hE, hT, hM, hI, _ => by
      refine .atom b ?_
      cases a with
      | action A i =>
          refine ⟨fun x hx => (actionPath?_subst_isSome arg (hE x hx) A fun y hy hyx => ?_).symm,
            tAgree_rename hT fun h => hI i (by simp [NNFFormula.freeTimeMetas,
              FormulaAtom.toTrace, TraceFormula.timeMetas]) h⟩
          by_cases hyE : y ∈ E
          · rw [hE y hyE]
            simpa using Ne.symm hyx
          · exact hM y hy hyE x hx
      | mEq s t =>
          have hM' : ∀ y ∈ s.metas ++ t.metas, y ∉ E → ∀ x ∈ E, x ∉ (σ y).metas := hM
          exact ⟨listAgree_subst hE s (fun y hy => List.mem_append_left _ hy) hM',
            listAgree_subst hE t (fun y hy => List.mem_append_right _ hy) hM',
            pathAgree_subst arg hE s (fun y hy => List.mem_append_left _ hy) hM',
            pathAgree_subst arg hE t (fun y hy => List.mem_append_right _ hy) hM'⟩
      | tEq i j =>
          refine .inl
            ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
      | tLt i j =>
          refine ⟨tAgree_rename hT fun h => hI i ?_ h, tAgree_rename hT fun h => hI j ?_ h⟩ <;>
            simp [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]
  | .and l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .and
        (esim_subst arg l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (esim_subst arg r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .or l r, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true] at hc
      exact .or
        (esim_subst arg l hE hT (fun y hy => hM y (List.mem_append_left _ hy))
          (fun j hj => hI j (List.mem_append_left _ hj)) hc.1)
        (esim_subst arg r hE hT (fun y hy => hM y (List.mem_append_right _ hy))
          (fun j hj => hI j (List.mem_append_right _ hj)) hc.2)
  | .allM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .allM s x (esim_subst arg b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .exM s x b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      refine .exM s x (esim_subst arg b (shadowT_fix hE x) hT (fun y hy hyE x' hx' => ?_)
        (fun j hj => hI j hj) hc.2)
      have hyx : y ≠ x := fun h => hyE (h ▸ List.mem_cons_self)
      have hyE' : y ∉ E := fun h => hyE (List.mem_cons_of_mem _ h)
      unfold shadowT
      simp only [hyx, ↓reduceIte]
      rcases List.mem_cons.mp hx' with rfl | hx'
      · have := (hc.1 y hy).resolve_left hyx
        simpa using this
      · exact hM y (by simp [NNFFormula.freeTermMetas, hy, hyx]) hyE' x' hx'
  | .allT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .allT i (esim_subst arg b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h
  | .exT i b, σ, ρ, E, T, hE, hT, hM, hI, hc => by
      simp only [NNFFormula.captureFree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hc
      refine .exT i (esim_subst arg b hE (shadowI_fix hT i) (fun y hy => hM y hy)
        (fun j hj hjT => ?_) hc.2)
      have hji : j ≠ i := fun h => hjT (h ▸ List.mem_cons_self)
      have hjT' : j ∉ T := fun h => hjT (List.mem_cons_of_mem _ h)
      unfold shadowI
      simp only [hji, ↓reduceIte]
      have h1 := hI j (by simp [NNFFormula.freeTimeMetas, hj, hji]) hjT'
      have h2 := (hc.1 j hj).resolve_left hji
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · exact h2 h
      · exact h1 h

/-- **A capture-free substitution keeps a formula one the evaluator decides.** -/
theorem decidesB_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) :
    decidesB T (φ.subst σ ρ) = decidesB T φ :=
  ((esim_subst T.argwise φ (E := []) (T := []) nofun nofun (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) hc).decidesB_eq).symm

theorem EAtomAgree.refl (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ a : FormulaAtom Sig, EAtomAgree arg E T a a
  | .action _ _ => ⟨fun _ _ => rfl, TAgree.refl _ _⟩
  | .mEq _ _ => ⟨ListAgree.refl _ _, ListAgree.refl _ _, fun _ _ => rfl, fun _ _ => rfl⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

theorem esim_canonTEqAll (arg : Sig.FunSym → Bool) (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ φ : NNFFormula Sig, ESim arg E T φ (canonTEqAll φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b a => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq]
          split
          · exact .atom b (.inr ⟨TAgree.refl _ _, TAgree.refl _ _⟩)
          · exact .atom b (EAtomAgree.refl _ _ _ _)
      | _ => exact .atom b (EAtomAgree.refl _ _ _ _)
  | .and l r => .and (esim_canonTEqAll arg E T l) (esim_canonTEqAll arg E T r)
  | .or l r => .or (esim_canonTEqAll arg E T l) (esim_canonTEqAll arg E T r)
  | .allM s x b => .allM s x (esim_canonTEqAll arg (x :: E) T b)
  | .exM s x b => .exM s x (esim_canonTEqAll arg (x :: E) T b)
  | .allT i b => .allT i (esim_canonTEqAll arg E (i :: T) b)
  | .exT i b => .exT i (esim_canonTEqAll arg E (i :: T) b)

/-- **A rewriting of a pattern into one with the same metavariables and paths to the same
variables gives a formula the evaluator reads alike.** -/
theorem esim_replaceFormula (arg : Sig.FunSym → Bool) {p q : Sig.GTermPattern}
    (hpq : ∀ x, x ∈ p.metas ↔ x ∈ q.metas)
    (hpath : ∀ x, (argwisePath? arg x p).isSome = (argwisePath? arg x q).isSome)
    (E : List TermMetaId) (T : List TimeMetaId) :
    ∀ φ : NNFFormula Sig, ESim arg E T φ (replaceFormula p q φ)
  | .tt => .tt _ _
  | .ff => .ff _ _
  | .atom b (.action A _) =>
      .atom b ⟨fun x _ => (actionPath?_replaceP_isSome arg (hpath x) A).symm, TAgree.refl _ _⟩
  | .atom b (.mEq l r) => .atom b ⟨fun x _ => (mem_metas_replaceP hpq l x).symm,
      fun x _ => (mem_metas_replaceP hpq r x).symm,
      fun x _ => (argwisePath?_replaceP_isSome arg (hpath x) l).symm,
      fun x _ => (argwisePath?_replaceP_isSome arg (hpath x) r).symm⟩
  | .atom b (.tLt _ _) => .atom b (EAtomAgree.refl _ _ _ _)
  | .atom b (.tEq _ _) => .atom b (EAtomAgree.refl _ _ _ _)
  | .and l r => .and (esim_replaceFormula arg hpq hpath E T l)
      (esim_replaceFormula arg hpq hpath E T r)
  | .or l r => .or (esim_replaceFormula arg hpq hpath E T l)
      (esim_replaceFormula arg hpq hpath E T r)
  | .allM s x b => .allM s x (esim_replaceFormula arg hpq hpath (x :: E) T b)
  | .exM s x b => .exM s x (esim_replaceFormula arg hpq hpath (x :: E) T b)
  | .allT i b => .allT i (esim_replaceFormula arg hpq hpath E (i :: T) b)
  | .exT i b => .exT i (esim_replaceFormula arg hpq hpath E (i :: T) b)

end Tamalean.Core.Refutation.Search
