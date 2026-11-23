module

public import Tamalean.Engine.Normalized.ConstraintNormal
public import Tamalean.Core.Normalized.ConstraintLanguageSound
public import Tamalean.Core.Normalized.NodeNormalSound

/-!
# A constraint in normal form: the proofs

A constraint and its normal form (`Constraint.toNormal`) hold together, under every valuation
(`Constraint.holds_toNormal`): every term written in normal form evaluates like the term, up to
the carrier's normalizer (`normTerm_eval_normNodeTerm`), and that is how a constraint reads its
terms.  An atom of a formula is so under every valuation, so under every binder too, whether the
atom is written in normal form or not.  So a context is realized exactly when its normal form is
(`CtxRealized.toNormal`).  The normal form names no metavariable the constraint does not, and
the same slots (`Constraint.mem_termMetas_toNormal`, `Constraint.timeMetas_toNormal`).  The code
they are about is in `ConstraintNormal.lean`.
-/

public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Holding together -/

/-- **An atom in normal form holds exactly when it does.** -/
theorem _root_.Tamalean.Core.FormulaAtom.evalT_toNormal (T : GTheory Sig)
    (dt : GDetailedTrace Sig) (bound : List TermMetaId) (tv : Sig.TermValuation)
    (iv : TimeValuation) (a : FormulaAtom Sig) :
    (a.toNormal T bound).evalT T dt tv iv ↔ a.evalT T dt tv iv := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.toNormal]
      split
      · exact Iff.rfl
      · simp only [FormulaAtom.evalT, GActionPattern.evalT_normNode]
  | mEq l r =>
      simp only [FormulaAtom.toNormal]
      split
      · exact Iff.rfl
      · simp only [FormulaAtom.evalT, GTheory.TermEq, normTerm_eval_normNodeTerm]
  | tLt i j => exact Iff.rfl
  | tEq i j => exact Iff.rfl

/-- **A formula in normal form holds exactly when it does**, under every valuation, whatever
the variables taken as bound. -/
theorem _root_.Tamalean.Core.NNFFormula.evalT_toNormal (T : GTheory Sig)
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
theorem Constraint.holds_toNormal (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (c : Constraint Sig) :
    (c.toNormal registry.theory).holds registry dt tv iv π ↔ c.holds registry dt tv iv π := by
  unfold Constraint.toNormal
  split
  · exact Iff.rfl
  · cases c with
    | formula φ => exact φ.evalT_toNormal registry.theory dt [] tv iv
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

/-- **A context is realized exactly when its normal form is.** -/
theorem CtxRealized.toNormal_iff {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} :
    CtxRealized registry dt (ctx.map (Constraint.toNormal registry.theory)) ↔
      CtxRealized registry dt ctx := by
  unfold CtxRealized
  refine exists_congr fun tv => exists_congr fun iv => exists_congr fun π =>
    and_congr_right fun _ => ?_
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun c _ => Constraint.holds_toNormal registry dt tv iv c

/-- **A realized context realizes its normal form**, from which the search starts. -/
theorem CtxRealized.toNormal {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} (h : CtxRealized registry dt ctx) :
    CtxRealized registry dt (ctx.map (Constraint.toNormal registry.theory)) :=
  CtxRealized.toNormal_iff.mpr h

/-! ## Over a carrier whose constructors have no equations -/

/-- **Over a carrier whose constructors have no equations, a constraint is written as it is.** -/
theorem Constraint.toNormal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (c : Constraint Sig) : c.toNormal T = c := by
  simp [Constraint.toNormal, h]

/-- **A constraint whose terms apply symbols at which the carrier normalizes argument-wise only
is written as it is.** -/
theorem Constraint.toNormal_of_argwiseOnly {T : GTheory Sig} {c : Constraint Sig}
    (h : c.argwiseOnly T = true) : c.toNormal T = c := by
  simp [Constraint.toNormal, h]

/-- The constraints of a context, written as they are there. -/
theorem map_toNormal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (ctx : Ctx Sig) : ctx.map (Constraint.toNormal T) = ctx := by
  conv => rhs; rw [← List.map_id ctx]
  exact List.map_congr_left fun c _ => Constraint.toNormal_of_structural h c

/-! ## Constraints without terms -/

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

/-! ## The names -/

/-- A metavariable of an action in normal form is one of the action. -/
theorem _root_.Tamalean.Core.GActionPattern.mem_metas_normNode (T : GTheory Sig)
    {A : GActionPattern Sig} {m : TermMetaId} (h : m ∈ (A.normNode T).metas) : m ∈ A.metas := by
  cases A with
  | Fresh t | K t | KU t => exact mem_metas_normNodeTerm T h
  | ProtoAction a args =>
      simp only [GActionPattern.normNode, GActionPattern.metas, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨t, ht, rfl⟩, hm⟩ := h
      exact ⟨t, ht, mem_metas_normNodeTerm T hm⟩

/-- A metavariable of an atom in normal form is one of the atom. -/
theorem _root_.Tamalean.Core.FormulaAtom.mem_termMetas_toNormal (T : GTheory Sig)
    (bound : List TermMetaId) {a : FormulaAtom Sig} {m : TermMetaId}
    (h : m ∈ (a.toNormal T bound).toTrace.termMetas) : m ∈ a.toTrace.termMetas := by
  cases a with
  | action A i =>
      simp only [FormulaAtom.toNormal] at h
      split at h
      · exact h
      · exact GActionPattern.mem_metas_normNode T h
  | mEq l r =>
      simp only [FormulaAtom.toNormal] at h
      split at h
      · exact h
      · simp only [FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append] at h ⊢
        exact h.imp (mem_metas_normNodeTerm T) (mem_metas_normNodeTerm T)
  | tLt i j => exact h
  | tEq i j => exact h

/-- A metavariable of a formula in normal form is one of the formula. -/
theorem _root_.Tamalean.Core.NNFFormula.mem_termMetas_toNormal (T : GTheory Sig) :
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
theorem _root_.Tamalean.Core.NNFFormula.timeMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId),
      (φ.toNormal T bound).timeMetas = φ.timeMetas
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom true a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> (try split) <;> rfl
  | .atom false a, bound => by
      cases a <;> simp only [NNFFormula.toNormal, FormulaAtom.toNormal] <;> (try split) <;> rfl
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

/-- **A metavariable of a constraint in normal form is one of the constraint.** -/
theorem Constraint.mem_termMetas_toNormal (T : GTheory Sig) {c : Constraint Sig}
    {m : TermMetaId} (h : m ∈ (c.toNormal T).termMetas) : m ∈ c.termMetas := by
  unfold Constraint.toNormal at h
  split at h
  · exact h
  · cases c with
    | formula φ => exact φ.mem_termMetas_toNormal T [] h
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

/-- **The slots of a constraint in normal form are the constraint's.** -/
theorem Constraint.timeMetas_toNormal (T : GTheory Sig) (c : Constraint Sig) :
    (c.toNormal T).timeMetas = c.timeMetas := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c with
    | formula φ => exact φ.timeMetas_toNormal T []
    | _ => rfl

/-! ## Without destructors, as written

Over a carrier that normalizes an application of a constructor argument by argument, a term without
destructors is its own reading (`normNodeTerm_of_constructorOnly`), so a formula without
destructors is its own normal form. -/

/-- **A formula without destructors is its own normal form**, over a carrier that normalizes an
application of a constructor argument by argument. -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_of_noDestructor {T : GTheory Sig}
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
            GActionPattern.normNode_of_constructorOnly hT hA, ite_self]
      | mEq l r =>
          simp only [NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
            Bool.and_eq_true, GTermPattern.passes_noDestructor] at h
          simp only [NNFFormula.toNormal, FormulaAtom.toNormal,
            normNodeTerm_of_constructorOnly hT h.1, normNodeTerm_of_constructorOnly hT h.2,
            ite_self]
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

/-! ## Written once, written for good

Every part of the normal form is read as itself again (`normNodeTerm_idem`), and an atom the
normal form leaves as written for a bound variable still mentions it, while one it normalizes
mentions none: so the normal form of a constraint is its own normal form
(`Constraint.toNormal_idem`). -/

/-- An action in normal form is its own normal form. -/
theorem _root_.Tamalean.Core.GActionPattern.normNode_idem (T : GTheory Sig)
    (A : GActionPattern Sig) : (A.normNode T).normNode T = A.normNode T := by
  cases A <;> simp [GActionPattern.normNode, normNodeTerm_idem, List.map_map, Function.comp_def]

/-- A list of metavariables none of which is bound stays so in normal form. -/
private theorem any_bound_false {l l' : List TermMetaId} {bound : List TermMetaId}
    (hsub : ∀ m ∈ l', m ∈ l) (h : ¬ l.any bound.contains = true) :
    l'.any bound.contains = false := by
  rw [Bool.eq_false_iff]
  intro hc
  obtain ⟨m, hm, hb⟩ := List.any_eq_true.mp hc
  exact h (List.any_eq_true.mpr ⟨m, hsub m hm, hb⟩)

/-- **An atom in normal form is its own normal form.** -/
theorem _root_.Tamalean.Core.FormulaAtom.toNormal_idem (T : GTheory Sig)
    (bound : List TermMetaId) (a : FormulaAtom Sig) :
    (a.toNormal T bound).toNormal T bound = a.toNormal T bound := by
  cases a with
  | action A i =>
      by_cases h : A.metas.any bound.contains = true
      · simp only [FormulaAtom.toNormal, h, ↓reduceIte]
      · have h' := any_bound_false (fun m hm => GActionPattern.mem_metas_normNode T hm) h
        simp only [FormulaAtom.toNormal, h, h', Bool.false_eq_true, ↓reduceIte,
          GActionPattern.normNode_idem]
  | mEq l r =>
      by_cases h : (l.metas.any bound.contains || r.metas.any bound.contains) = true
      · simp only [FormulaAtom.toNormal, h, ↓reduceIte]
      · simp only [Bool.or_eq_true, not_or] at h
        have hl := any_bound_false (fun m hm => mem_metas_normNodeTerm T hm) h.1
        have hr := any_bound_false (fun m hm => mem_metas_normNodeTerm T hm) h.2
        simp only [FormulaAtom.toNormal, Bool.or_eq_true, h.1, h.2, hl, hr, or_self,
          Bool.false_eq_true, ↓reduceIte, normNodeTerm_idem]
  | tLt i j => rfl
  | tEq i j => rfl

/-- **A formula in normal form is its own normal form.** -/
theorem _root_.Tamalean.Core.NNFFormula.toNormal_idem (T : GTheory Sig) :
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
    | edge _ _ _ _ | chain _ _ _ _ | irreducible _ | irreducibleAC _ =>
        simp only [Constraint.toNormal, ite_self]

/-! ## Normal contexts -/

/-- **Every constraint of the context is in normal form**: it is its own normal form
(`Constraint.toNormal`).  What the normal form leaves as written is so by definition: a
normal-form condition, an edge, a chain, an atom of a formula over a variable the formula binds,
and a term whose normal form `normNodeTerm` refuses. -/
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

/-- **Over a carrier whose constructors have no equations, every context is in normal form.** -/
theorem Ctx.normal_of_structural {T : GTheory Sig} (h : T.constructorStructural = true)
    (ctx : Ctx Sig) : Ctx.Normal T ctx := fun c _ => Constraint.toNormal_of_structural h c

/-- The Boolean test of normal form (`ctxNormalB`) decides it. -/
theorem ctxNormalB_iff (T : GTheory Sig) (ctx : Ctx Sig) :
    ctxNormalB T ctx = true ↔ Ctx.Normal T ctx := by
  simp [ctxNormalB, Ctx.Normal, List.all_eq_true]

end Tamalean.Core.Refutation.Checker
