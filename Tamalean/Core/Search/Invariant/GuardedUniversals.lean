import Tamalean.Core.Search.Invariant.InstanceSim
import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Proof.Constraints.Extending

/-!
# Every universal of a context the checker reaches is one the check decides

A universal the check decides is guarded by actions other than `KU` and `Fresh`, or states that
no step lies between two slots (`universalDecided`).  The reductions add parts of the context's
formulas (`decomposeFormula`), their bodies with a bound variable renamed (`openExistsMsg`,
`openExistsFormula`), and the instances of their universals (`instantiate`), every one through a
substitution the checker asks to be capture-free, which keeps what the check reads of a
universal (`universalsDecided_subst`); a substitution of a definition is capture-checked too
(`Checker.substFormula`); a rewriting (`normalize`), in a context without destructors over a
structural carrier, rewrites a pattern into one with the same metavariables
(`metas_iff_of_openEq`); and the one universal a reduction makes up is the statement that no
step lies between a slot of the context and a new one (`kuFact`), whose bound slot is new where
the supply bounds the context (`Reached`).  So every universal of a context the checker reaches
from a seed whose universals are decided is one the check decides (`Reached.guardedUniversals`),
where the source table's leaves are so too.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Contexts whose universals are decided -/

/-- The constraint is no formula, or a formula whose universals the check decides. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.guardOK : Constraint Sig → Bool
  | .formula φ => universalsDecided false φ
  | _ => true

/-- **Every universal of `X` is one the check decides.** -/
def GuardedIn (X : Ctx Sig) : Prop := ∀ c ∈ X, c.guardOK = true

/-- **Every universal is one the check decides** (`Ctx.guardedUniversalsB`). -/
def GuardedUniversals (ctx : Ctx Sig) : Prop := ctx.guardedUniversalsB = true

theorem guardedIn_iff {ctx : Ctx Sig} : GuardedIn ctx ↔ GuardedUniversals ctx := by
  simp only [GuardedIn, GuardedUniversals, Ctx.guardedUniversalsB, List.all_eq_true]
  constructor <;> intro h c hc <;> have := h c hc <;> cases c <;> exact this

section

@[simp] theorem Constraint.guardOK_atom (b : Bool) (a : FormulaAtom Sig) :
    (Constraint.formula (.atom b a)).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).guardOK = true := by
  unfold Constraint.eqIdx; split <;> rfl

@[simp] theorem Constraint.guardOK_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).guardOK = true := by
  unfold Constraint.neIdx; split <;> rfl

@[simp] theorem Constraint.guardOK_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).guardOK = true := rfl

@[simp] theorem Constraint.guardOK_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).guardOK = true := rfl

end

@[simp] theorem guardedIn_nil : GuardedIn ([] : Ctx Sig) := nofun

@[simp] theorem guardedIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    GuardedIn (c :: X) ↔ c.guardOK = true ∧ GuardedIn X :=
  List.forall_mem_cons

@[simp] theorem guardedIn_append {X Y : Ctx Sig} :
    GuardedIn (X ++ Y) ↔ GuardedIn X ∧ GuardedIn Y :=
  List.forall_mem_append

@[simp] theorem guardedIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    GuardedIn (L.map f) ↔ ∀ a ∈ L, (f a).guardOK = true :=
  List.forall_mem_map

theorem guardedIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.guardOK = true) : GuardedIn (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem guardedIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, GuardedIn (f a)) : GuardedIn (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem guardedIn_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : GuardedIn A)
    (hB : GuardedIn B) : GuardedIn (if c then A else B) := by
  split <;> assumption

theorem GuardedIn.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : GuardedIn X) :
    GuardedIn (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

/-! ## The residual of an instance -/

theorem universalsDecided_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, universalsDecided false d = true) →
      universalsDecided false (orList ds) = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, universalsDecided, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        universalsDecided_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem universalsDecided_of_mem_disjuncts :
    ∀ (B : NNFFormula Sig), universalsDecided false B = true → ∀ d ∈ B.disjuncts,
      universalsDecided false d = true
  | .or l r, h, d, hd => by
      simp only [universalsDecided, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact universalsDecided_of_mem_disjuncts l h.1 d hd
      · exact universalsDecided_of_mem_disjuncts r h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

/-- The flag of `universalsDecided` matters at universals only. -/
theorem universalsDecided_true_eq {B : NNFFormula Sig}
    (hM : ∀ s x b, B ≠ .allM s x b) (hT : ∀ i b, B ≠ .allT i b) :
    universalsDecided true B = universalsDecided false B := by
  cases B with
  | allM s x b => exact absurd rfl (hM s x b)
  | allT i b => exact absurd rfl (hT i b)
  | _ => rfl

/-- The prefix the check peels, from a formula whose universals are decided: the body has its
universals decided under the flag of a prefix, or is the formula. -/
theorem peelAllAux_universalsDecided : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId) (f : Bool), universalsDecided f φ = true →
    universalsDecided true (φ.peelAllAux X0 I0).2.2 = true ∨ (φ.peelAllAux X0 I0).2.2 = φ
  | .allM s x b, X0, I0, f, h => by
      cases s with
      | msg =>
          simp only [universalsDecided, Bool.and_eq_true] at h
          rcases peelAllAux_universalsDecided b (x :: X0) I0 true h.2 with h' | h'
          · exact .inl h'
          · left; show universalsDecided true (b.peelAllAux (x :: X0) I0).2.2 = true
            rw [h']; exact h.2
      | fresh | pub => exact .inr rfl
  | .allT i b, X0, I0, f, h => by
      simp only [universalsDecided, Bool.and_eq_true] at h
      rcases peelAllAux_universalsDecided b X0 (i :: I0) true h.2 with h' | h'
      · exact .inl h'
      · left; show universalsDecided true (b.peelAllAux X0 (i :: I0)).2.2 = true
        rw [h']; exact h.2
  | .tt, _, _, _, _ | .ff, _, _, _, _ | .atom _ _, _, _, _, _ | .and _ _, _, _, _, _
  | .or _ _, _, _, _, _ | .exM _ _ _, _, _, _, _ | .exT _ _, _, _, _, _ => .inr rfl

theorem peelAllAux_body_not_msg : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId), (∀ x b, (φ.peelAllAux X0 I0).2.2 ≠ .allM .msg x b) ∧
      ∀ i b, (φ.peelAllAux X0 I0).2.2 ≠ .allT i b
  | .allM s x b, X0, I0 => by
      cases s with
      | msg => exact peelAllAux_body_not_msg b (x :: X0) I0
      | fresh => exact ⟨fun _ _ h => (by simp [NNFFormula.peelAllAux] at h),
        fun _ _ h => (by simp [NNFFormula.peelAllAux] at h)⟩
      | pub => exact ⟨fun _ _ h => (by simp [NNFFormula.peelAllAux] at h),
        fun _ _ h => (by simp [NNFFormula.peelAllAux] at h)⟩
  | .allT i b, X0, I0 => peelAllAux_body_not_msg b X0 (i :: I0)
  | .tt, _, _ | .ff, _, _ | .atom _ _, _, _ | .and _ _, _, _ | .or _ _, _, _
  | .exM _ _ _, _, _ | .exT _ _, _, _ => ⟨fun _ _ h => (by simp [NNFFormula.peelAllAux] at h),
        fun _ _ h => (by simp [NNFFormula.peelAllAux] at h)⟩

/-- A universal whose prefix the check peels down to a universal of another sort is no
guarded universal and no adjacency statement. -/
theorem universalDecided_of_body_allM {φ : NNFFormula Sig} {X : List TermMetaId}
    {I : List TimeMetaId} {s : VarSort} {x : TermMetaId} {b : NNFFormula Sig}
    (hp : φ.peelAll = (X, I, .allM s x b)) : universalDecided φ = false := by
  rw [universalDecided_eq_match, guardedOf_eq φ hp]
  have hadj : SolvedForm.isAdjacency φ = false := by
    apply isAdjacency_eq_false
    rintro ⟨k, a, k', k'', c, rfl⟩
    simp [NNFFormula.peelAll, NNFFormula.peelAllAux] at hp
  split
  · rename_i heq
    split at heq
    · cases heq
    · simp [gAssemble, gGuards, gGuard, gSplit, NNFFormula.disjuncts, negEqAtom?, bindingEqs]
        at heq
  · exact hadj

/-- **Every disjunct of the body of a formula whose universals are decided has its universals
decided**: the body the check peels is no universal, so the flag of its prefix does not
matter. -/
theorem universalsDecided_of_mem_peel_disjuncts {φ : NNFFormula Sig}
    (h : universalsDecided false φ = true) :
    ∀ d ∈ φ.peelAll.2.2.disjuncts, universalsDecided false d = true := by
  have hnot := peelAllAux_body_not_msg φ [] []
  rcases peelAllAux_universalsDecided φ [] [] false h with hB | hB
  · -- a prefix was peeled
    apply universalsDecided_of_mem_disjuncts
    generalize hP : φ.peelAll = P at hnot hB
    obtain ⟨X, I, B⟩ := P
    simp only [NNFFormula.peelAll] at hP
    rw [hP] at hnot hB
    simp only at hnot hB ⊢
    cases B with
    | allM s x b =>
        cases s with
        | msg => exact absurd rfl (hnot.1 x b)
        | fresh | pub =>
            exfalso
            -- the head of `φ` is checked, and fails
            cases φ with
            | allM s' x' b' =>
                simp only [universalsDecided, Bool.false_or, Bool.and_eq_true] at h
                rw [universalDecided_of_body_allM hP] at h
                exact absurd h.1 (by simp)
            | allT i' b' =>
                simp only [universalsDecided, Bool.false_or, Bool.and_eq_true] at h
                rw [universalDecided_of_body_allM hP] at h
                exact absurd h.1 (by simp)
            | _ => simp [NNFFormula.peelAllAux] at hP
    | allT i b => exact absurd rfl (hnot.2 i b)
    | _ => rw [← universalsDecided_true_eq (fun _ _ _ h => by cases h) (fun _ _ h => by cases h)]
           exact hB
  · rw [show φ.peelAll.2.2 = φ from hB]
    exact universalsDecided_of_mem_disjuncts φ h

/-- **The residual of an instance of a formula whose universals are decided has its universals
decided**: a disjunction of capture-free instances of disjuncts of its body. -/
theorem instantiateE_universalsDecided {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : universalsDecided false φ = true) : universalsDecided false ψ = true := by
  unfold instantiateE at h
  dsimp only at h
  split at h
  · rename_i hcf
    cases h
    refine universalsDecided_orList _ fun d hd => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    have hc := List.all_eq_true.mp hcf d₀ hd₀
    simp only [Function.comp]
    rw [← (sim_canonTEqAll [] [] _).universalsDecided_eq, universalsDecided_subst hc]
    exact universalsDecided_of_mem_peel_disjuncts hφ d₀ (List.mem_filter.mp hd₀).1
  · cases h

/-! ## A rewriting keeps the metavariables of a pattern -/

mutual
/-- The fresh name `n` occurs in the term. -/
def _root_.Tamalean.Core.GTerm.freshIn {TSig : GTermSignature} (n : Nat) : GTerm TSig → Bool
  | .fresh k => k == n
  | .const _ => false
  | .func _ args => GTerm.freshInList n args
/-- `GTerm.freshIn` in a list of terms. -/
def _root_.Tamalean.Core.GTerm.freshInList {TSig : GTermSignature} (n : Nat) :
    List (GTerm TSig) → Bool
  | [] => false
  | t :: ts => GTerm.freshIn n t || GTerm.freshInList n ts
end

theorem GTerm.freshInList_eq {TSig : GTermSignature} (n : Nat) (ts : List (GTerm TSig)) :
    GTerm.freshInList n ts = ts.any (GTerm.freshIn n) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.freshInList, ih]

theorem GTerm.freshIn_of_freshBelow {TSig : GTermSignature} {b n : Nat} (hn : b ≤ n) :
    ∀ t : GTerm TSig, t.freshBelow b = true → t.freshIn n = false := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh k =>
      intro h
      simp only [GTerm.freshBelow, decide_eq_true_eq] at h
      simp only [GTerm.freshIn, beq_eq_false_iff_ne]
      omega
  | const c => intro _; rfl
  | func f args ih =>
      intro h
      rw [GTerm.freshBelow_func, List.all_eq_true] at h
      simp only [GTerm.freshIn, GTerm.freshInList_eq, List.any_eq_false]
      intro a ha
      simp [ih a ha (h a ha)]

theorem freshIn_encodeMetas {off : Nat} {m : TermMetaId} :
    ∀ p : Sig.GTermPattern, p.freshBelow off = true →
      ((p.encodeMetas off).freshIn (off + m.val) = true ↔ m ∈ p.metas) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro _
      simp only [GTermPattern.encodeMetas, GTerm.freshIn, beq_iff_eq, GTermPattern.metas_metaVar,
        List.mem_singleton]
      constructor
      · intro h; obtain ⟨mv⟩ := m; obtain ⟨iv⟩ := id; simp only [TermMetaId.mk.injEq] at h ⊢; omega
      · intro h; subst h; rfl
  | fresh n =>
      intro h
      simp only [GTermPattern.encodeMetas, GTermPattern.metas_fresh, List.not_mem_nil,
        iff_false]
      rw [GTerm.freshIn_of_freshBelow (Nat.le_add_right off m.val) (.fresh n) h]
      simp
  | const c =>
      intro _
      simp [GTermPattern.encodeMetas, GTerm.freshIn]
  | func f args ih =>
      intro h
      rw [GTermPattern.freshBelow_func, List.all_eq_true] at h
      simp only [GTermPattern.encodeMetas_func, GTerm.freshIn, GTerm.freshInList_eq, List.any_map,
        List.any_eq_true, Function.comp, GTermPattern.metas_func, List.mem_flatMap]
      exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, ha, (ih a ha (h a ha)).mp hx⟩,
        fun ⟨a, ha, hx⟩ => ⟨a, ha, (ih a ha (h a ha)).mpr hx⟩⟩

theorem normTerm_eq_of_constructorOnly {T : GTheory Sig} (hT : T.constructorStructural = true) :
    ∀ t : Sig.GTerm, t.constructorOnly = true → T.normTerm t = t := by
  have hs := T.constructorStructural_sound hT
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact hs.1 n
  | const c => intro _; exact hs.2.1 c
  | func f args ih =>
      intro h
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [hs.2.2 f (by simpa using h.1) args]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => ih a ha (h.2 a ha)

theorem encodeMetas_constructorOnly (off : Nat) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → (p.encodeMetas off).constructorOnly = true
        := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id => intro _; rfl
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.encodeMetas_func, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

/-- **Two patterns without destructors that a structural carrier equates as open terms have the
same metavariables**: their encodings are normal forms, so equal, and an encoding mentions the
fresh name of each metavariable. -/
theorem metas_iff_of_openEq {T : GTheory Sig} (hT : T.constructorStructural = true)
    {p q : Sig.GTermPattern} (hp : p.constructorOnly = true) (hq : q.constructorOnly = true)
    (h : openEq T p q = true) : ∀ m, m ∈ p.metas ↔ m ∈ q.metas := by
  unfold openEq at h
  simp only [decide_eq_true_eq] at h
  rw [normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ p hp),
    normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ q hq)] at h
  intro m
  rw [← freshIn_encodeMetas p (GTermPattern.freshBelow_of_freshCeil_le p (Nat.le_max_left _ _)),
    ← freshIn_encodeMetas q (GTermPattern.freshBelow_of_freshCeil_le q (Nat.le_max_right _ _)), h]

theorem GTermPattern.replaceP_of_constructorOnly {p q : Sig.GTermPattern}
    (hp : p.constructorOnly = false) :
    ∀ P : Sig.GTermPattern, P.constructorOnly = true → P.replaceP p q = P := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar id =>
      intro _
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; subst h; simp at hp
      · rfl
  | fresh _ | const _ =>
      intro hP
      simp only [GTermPattern.replaceP]
      split
      · rename_i h; subst h; rw [hP] at hp; cases hp
      · rfl
  | func f args ih =>
      intro hP
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i h; subst h; rw [hP] at hp; cases hp
      · rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hP
        congr 1
        conv => rhs; rw [← List.map_id args]
        exact List.map_congr_left fun a ha => ih a ha (hP.2 a ha)

theorem GActionPattern.replaceP_of_constructorOnly {p q : Sig.GTermPattern}
    (hp : p.constructorOnly = false) (A : GActionPattern Sig) (hA : A.constructorOnly = true) :
    A.replaceP p q = A := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [GActionPattern.replaceP]
      rw [GTermPattern.replaceP_of_constructorOnly hp t hA]
  | ProtoAction s args =>
      simp only [GActionPattern.constructorOnly_ProtoAction, List.all_eq_true] at hA
      simp only [GActionPattern.replaceP]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun a ha => GTermPattern.replaceP_of_constructorOnly hp a (hA a ha)

theorem replaceFormula_of_constructorOnly {p q : Sig.GTermPattern}
    (hp : p.constructorOnly = false) :
    ∀ φ : NNFFormula Sig, φ.constructorOnly = true → replaceFormula p q φ = φ
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .atom b (.action A i), h => by
      simp only [replaceFormula]
      rw [GActionPattern.replaceP_of_constructorOnly hp A h]
  | .atom b (.mEq l r), h => by
      simp only [NNFFormula.constructorOnly, FormulaAtom.toTrace, TraceFormula.constructorOnly,
        Bool.and_eq_true] at h
      simp only [replaceFormula, GTermPattern.replaceP_of_constructorOnly hp l h.1,
        GTermPattern.replaceP_of_constructorOnly hp r h.2]
  | .atom b (.tLt i j), _ => rfl
  | .atom b (.tEq i j), _ => rfl
  | .and l r, h => by
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true] at h
      simp only [replaceFormula, replaceFormula_of_constructorOnly hp l h.1,
        replaceFormula_of_constructorOnly hp r h.2]
  | .or l r, h => by
      simp only [NNFFormula.constructorOnly, Bool.and_eq_true] at h
      simp only [replaceFormula, replaceFormula_of_constructorOnly hp l h.1,
        replaceFormula_of_constructorOnly hp r h.2]
  | .allM s x b, h => by simp only [replaceFormula, replaceFormula_of_constructorOnly hp b h]
  | .exM s x b, h => by simp only [replaceFormula, replaceFormula_of_constructorOnly hp b h]
  | .allT i b, h => by simp only [replaceFormula, replaceFormula_of_constructorOnly hp b h]
  | .exT i b, h => by simp only [replaceFormula, replaceFormula_of_constructorOnly hp b h]

/-! ## The statement that no step lies between two slots -/

/-- **The adjacency statement `kuFact` adds is a universal the check decides**, where its bound
slot is neither of the two slots. -/
theorem adjacent_guardOK {j p k : TimeMetaId} (hj : j ≠ k) (hp : p ≠ k) :
    (Constraint.adjacent j p k : Constraint Sig).guardOK = true := by
  have hpeel : (NNFFormula.allT k (.or (.atom false (.tLt j k)) (.atom false (.tLt k p))) :
      NNFFormula Sig).peelAll = ([], [k], .or (.atom false (.tLt j k)) (.atom false (.tLt k p))) :=
    rfl
  have hg : guardedOf (NNFFormula.allT k (.or (.atom false (.tLt j k))
      (.atom false (.tLt k p))) : NNFFormula Sig) = none := by
    rfl
  simp only [Constraint.adjacent, Constraint.guardOK, universalsDecided, Bool.false_or,
    Bool.and_true, universalDecided_eq_match, hg, isAdjacency_shape]
  simp [hj, hp]

/-! ## The constraints the reductions add -/

theorem guardedIn_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : GuardedIn (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem guardedIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    GuardedIn (u.equations off) :=
  guardedIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem guardedIn_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : GuardedIn (unifiedRuleBody lr u off p) :=
  guardedIn_append.mpr ⟨guardedIn_matchedRuleBody _ _ _ _,
    guardedIn_unifiedEquations _ _⟩

theorem guardedIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    GuardedIn (exploitPremises registry n s base) := by
  refine guardedIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine guardedIn_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem guardedIn_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : GuardedIn body) (base : Nat) :
    GuardedIn (withExploit registry body base) := by
  unfold withExploit
  split
  · exact guardedIn_append.mpr ⟨h, guardedIn_exploitPremises _ _ _ _⟩
  · exact h

theorem guardedIn_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : GuardedIn (stepRecord lr σ d) := by
  simp [stepRecord]

theorem guardedIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), GuardedIn (kuImplicitAdded c j k as)
  | _, [] => guardedIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, guardedIn_cons, Constraint.guardOK_observed,
        Constraint.guardOK_ltIdx, true_and]
      exact guardedIn_kuImplicitAdded c j (k + 1) as

theorem guardedIn_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    GuardedIn (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem guardedIn_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      GuardedIn (FactSourceCase.materializeFrom q k Fs)
  | _, [] => guardedIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, guardedIn_cons,
        Constraint.guardOK_factInState, Constraint.guardOK_ltIdx, true_and]
      exact guardedIn_materializeFrom q (k + 1) Fs

theorem guardedIn_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      GuardedIn (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => guardedIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, guardedIn_cons,
        Constraint.guardOK_conclusionAt, Constraint.guardOK_ltIdx, true_and]
      exact guardedIn_materializeConcluded q (k + 1) Fs

/-- **A source case adds no normal-form condition**: what it adds are facts in a state,
recorded conclusions, equations and the node of the step that builds its fact. -/
theorem guardedIn_added (sc : FactSourceCase Sig)
    (q : TimeMetaId) (k : Nat) : GuardedIn (sc.added q k) := by
  simp only [FactSourceCase.added, guardedIn_append, guardedIn_map,
    Constraint.guardOK_eqTerm, implies_true, true_and]
  refine ⟨⟨guardedIn_materializeFrom _ _ _, guardedIn_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact guardedIn_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`guardedIn_added`), and the exploitation of its building step's premises. -/
theorem guardedIn_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) : GuardedIn (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (guardedIn_added sc q k) fun s nd _ =>
    guardedIn_exploitPremises registry nd s _

/-! ## Each reduction keeps a context without a normal-form condition -/

/-- **Every case puts constraints in front of the context, none of them a normal-form
condition.** -/
def AddsGuarded (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ GuardedIn X

theorem AddsGuarded.case {ctx X : Ctx Sig} {next : Supply} (h : GuardedIn X) :
    AddsGuarded ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsGuarded.nil {ctx : Ctx Sig} : AddsGuarded ctx [] := nofun

theorem AddsGuarded.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsGuarded ctx A) (hB : AddsGuarded ctx B) :
    AddsGuarded ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **No case of a reduction has a normal-form condition.** -/
def CasesGuarded (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, GuardedIn c.2

theorem AddsGuarded.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsGuarded ctx cases) (hctx : GuardedIn ctx) : CasesGuarded cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact guardedIn_append.mpr ⟨hnd, hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_guardOK {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.guardOK = true := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_guardOK {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.guardOK = true := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_guarded [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsGuarded ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, guardedIn_withExploit _ (guardedIn_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_guarded (n : Node Sig) (A : GActionPattern Sig) :
    AddsGuarded ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_guarded [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsGuarded ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, guardedIn_cons.mpr
        ⟨rfl, guardedIn_withExploit _ (guardedIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem solvePremiseBranches_guarded [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsGuarded ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, guardedIn_cons.mpr
        ⟨rfl, guardedIn_withExploit _ (guardedIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem producerCases_guarded [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsGuarded ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, guardedIn_checked registry _ _ _⟩
    · exact producerBranches_guarded registry refs F slot
  · exact producerBranches_guarded registry refs F slot

theorem freshUnique_guarded [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsGuarded ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem splitEq_guarded {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsGuarded ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, guardedIn_cons.mpr
        ⟨rfl, guardedIn_filterMap fun _ _ _ hd => copyWith_guardOK hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_guarded [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsGuarded ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem splitAtoms_guarded {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsGuarded ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [guardedIn_append]
    refine ⟨⟨by simp, guardedIn_filterMap fun _ _ _ hd => copyAssigned_guardOK hd⟩,
      guardedIn_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_guarded (hctx : GuardedIn ctx) {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsGuarded ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : universalsDecided false φ = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsGuarded.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsGuarded.case (guardedIn_cons.mpr
        ⟨instantiateE_universalsDecided hψ hφc, guardedIn_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_guarded (hctx : GuardedIn ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsGuarded ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : universalsDecided false φ = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · rename_i hcf
        cases h
        refine AddsGuarded.case (guardedIn_cons.mpr ⟨?_, ?_⟩)
        · show universalsDecided false (body.subst _ _) = true
          rw [universalsDecided_subst hcf]
          exact hφc
        · unfold sortConditions
          split <;> simp
      · cases h
    · cases h
  · cases h

theorem kuLog_guarded [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsGuarded ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem kuFact_guarded [RegistryEvidence registry] (hnext : next.Bounds ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsGuarded ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have hj : j.val < next.slot := hnext.slot_lt_expand hc.2 (by
      simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas])
    refine AddsGuarded.case (by
      simp only [guardedIn_cons, guardedIn_nil, and_true, Constraint.guardOK_factInState,
        Constraint.guardOK_ltIdx, true_and]
      exact adjacent_guardOK (fun e => by rw [e] at hj; exact absurd hj (by simp))
        (fun e => by simp [TimeMetaId.mk.injEq] at e))
  · cases h

theorem inLog_guarded [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsGuarded ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem producer_guarded [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : AddsGuarded ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_guarded registry refs F _
  · cases h

theorem producerAt_guarded [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsGuarded ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_guarded registry refs F _
  · cases h

theorem openExistsAction_guarded {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsGuarded ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem decomposeFormula_guarded (hctx : GuardedIn ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsGuarded ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : universalsDecided false φ = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [universalsDecided, Bool.and_eq_true] at hφc
      exact AddsGuarded.case (X := [.formula l, .formula r]) (by
        simp only [guardedIn_cons, guardedIn_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [universalsDecided, Bool.and_eq_true] at hφc
      exact AddsGuarded.append
        (AddsGuarded.case (X := [.formula l]) (guardedIn_cons.mpr ⟨hφc.1, guardedIn_nil⟩))
        (AddsGuarded.case (X := [.formula r]) (guardedIn_cons.mpr ⟨hφc.2, guardedIn_nil⟩))
    · cases h
  · cases h

theorem rewriteObserved_guarded {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsGuarded ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem rewriteFact_guarded {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsGuarded ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem decomposeTermEq_guarded {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsGuarded ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem openExistsFormula_guarded (hctx : GuardedIn ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsGuarded ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : universalsDecided false φ = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · cases h
        exact AddsGuarded.case (guardedIn_map.mpr fun _ _ => rfl)
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · rename_i hcf
          cases h
          refine AddsGuarded.case (guardedIn_cons.mpr ⟨?_, guardedIn_nil⟩)
          show universalsDecided false (body.subst _ _) = true
          rw [universalsDecided_subst hcf]
          exact hφc
        · cases h
    · cases h
  · cases h

theorem chainUnique_guarded [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsGuarded ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem nodeEq_guarded {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsGuarded ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsGuarded.case (by simp)
  · exact AddsGuarded.nil

theorem solvePremise_guarded [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsGuarded ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsGuarded.case (guardedIn_append.mpr ⟨guardedIn_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_guarded registry _ _ _

theorem edgeUnique_guarded {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsGuarded ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsGuarded.nil | exact AddsGuarded.case (by simp)

theorem solveAction_guarded [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : AddsGuarded ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_guarded registry _ _
  · exact actionOriginBranches_guarded registry _ _

theorem splitNotBefore_guarded {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsGuarded ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsGuarded.append (AddsGuarded.case (by simp)) (AddsGuarded.case (by simp))
  · cases h

theorem chainStep_guarded [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsGuarded ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsGuarded.append ?_ ?_
  · split
    · exact AddsGuarded.case (by simp)
    · exact AddsGuarded.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, guardedIn_cons.mpr ⟨rfl, guardedIn_append.mpr ⟨guardedIn_append.mpr
            ⟨guardedIn_withExploit _ (guardedIn_stepRecord _ _ _) _,
              guardedIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_guarded {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsGuarded ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (by simp)

theorem kuImplicit_guarded {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsGuarded ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (guardedIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_guarded {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsGuarded ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (guardedIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_guarded {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsGuarded ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsGuarded.case (by simp)
  · cases h

theorem kdUnique_guarded {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsGuarded ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsGuarded.case (by simp)
  · cases h

theorem kdBeforeKu_guarded {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsGuarded ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsGuarded.case (guardedIn_cons.mpr ⟨by simp, guardedIn_coerceAtSlot _ _ _ _⟩)


theorem substitute_guarded {x : TermMetaId} {t : Sig.GTermPattern} (hctx : GuardedIn ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesGuarded cases := by
  have hY : GuardedIn (ctx.map (Constraint.substitute registry.theory x t)) := by
    refine guardedIn_map.mpr fun c hc => ?_
    have := hctx c hc
    cases c with
    | formula φ =>
        simp only [Constraint.substitute, Constraint.guardOK, substFormula]
        split
        · exact this
        · split
          · rename_i hcf
            rw [universalsDecided_subst hcf]
            exact this
          · exact this
    | irreducible p => simp only [Constraint.substitute]; split <;> rfl
    | irreducibleAC p => simp only [Constraint.substitute]; split <;> rfl
    | _ => rfl
  unfold checkSubstituteReduction at h
  repeat' split at h
  all_goals (try cases h)
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact hY
  · intro c hc
    rw [List.mem_singleton.mp hc]
    exact guardedIn_append.mpr ⟨by simp, hY⟩

theorem solveFor_guarded {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : GuardedIn ctx) (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesGuarded cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact guardedIn_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

theorem normalize_guarded (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hctx : GuardedIn ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesGuarded cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    intro c hc'
    rw [List.mem_singleton.mp hc']
    refine guardedIn_map.mpr fun d hd => ?_
    have hg := hctx d hd
    cases d with
    | formula φ =>
        show universalsDecided false (replaceFormula p q φ) = true
        cases hp : p.constructorOnly
        · rw [replaceFormula_of_constructorOnly hp φ (hnd _ hd)]
          exact hg
        · have hq : q.constructorOnly = true := by
            simpa [Reduction.dataConstructorOnly, hp] using hpq
          rw [← (sim_replaceFormula (metas_iff_of_openEq hT hp hq hc.2) [] []
            φ).universalsDecided_eq]
          exact hg
    | termCondition c => cases c <;> rfl
    | _ => rfl
  · cases h

end Checkers

/-- **The universals of the leaves of a source table are ones the check decides.**  The empty
table is so. -/
def TableGuarded (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, GuardedIn leaf

theorem tableSolveActionCases?_guarded (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableGuarded table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsGuarded ctx cases := by
  unfold tableSolveActionCases? tableCasesAt? at h
  split at h
  · cases h
  split at h
  · obtain ⟨e, he, hcs⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨u, -, hu⟩ := Option.bind_eq_some_iff.mp hcs
    unfold SourceEntry.casesAt? at hu
    split at hu
    · rename_i happ
      cases hu
      have hsafe : SourceEntry.casesSafe registry.theory e next u = true := by
        simp only [SourceEntry.appliesAt, Bool.and_eq_true] at happ
        exact happ.1.2
      intro c hc
      obtain ⟨leaf, hleaf, rfl⟩ := List.mem_map.mp hc
      refine ⟨_, rfl, GuardedIn.filter _ (guardedIn_map.mpr fun d hd => ?_)⟩
      have hg := ht e he leaf hleaf d hd
      have hs := List.all_eq_true.mp (List.all_eq_true.mp hsafe leaf hleaf) d hd
      cases d with
      | formula φ =>
          show universalsDecided false (φ.subst _ _) = true
          rw [universalsDecided_subst hs]
          exact hg
      | _ => rfl
    · cases hu
  · cases h

/-! ## Every reduction keeps the universals decided -/

/-- **Every case of a reduction whose data apply no destructor, from a supply that bounds the
context, has its universals decided**, from a context that has and applies no destructor, over a
structural carrier without a table of variants. -/
theorem checkReductionFrom_guarded (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx) (hctx : GuardedIn ctx)
    (hr : r.dataConstructorOnly = true) (hnext : next.Bounds ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesGuarded cases := by
  cases r with
  | producer F => exact (producer_guarded registry refs h).cases hctx
  | producerAt F slot => exact (producerAt_guarded registry refs h).cases hctx
  | substitute x t => exact substitute_guarded registry hctx h
  | solveFor l r x t => exact solveFor_guarded registry hctx h
  | defVariants x t =>
      have h' : checkDefVariantsReduction registry next ctx x t = some cases := h
      rw [defVariants_eq_none registry hv] at h'
      cases h'
  | sortVariants c =>
      have h' : checkSortVariantsReduction registry next ctx c = some cases := h
      rw [sortVariants_eq_none registry hv] at h'
      cases h'
  | variants l r =>
      have h' : checkVariantsReduction registry next ctx l r = some cases := h
      rw [variants_eq_none registry hv] at h'
      cases h'
  | normalize p q => exact normalize_guarded registry hT hnd hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_guarded registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_guarded h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_guarded hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_guarded h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_guarded h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_guarded registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_guarded hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_guarded registry h).cases hctx
  | splitEq a b => exact (splitEq_guarded h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_guarded registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_guarded registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_guarded registry hctx h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_guarded hctx h).cases hctx
  | kuLog t s => exact (kuLog_guarded registry h).cases hctx
  | kuFact t j => exact (kuFact_guarded registry hnext h).cases hctx
  | inLog t s => exact (inLog_guarded registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_guarded h).cases hctx
  | nodeEq s t => exact (nodeEq_guarded h).cases hctx
  | solvePremise t l => exact (solvePremise_guarded registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_guarded h).cases hctx
  | solveAction s A => exact (solveAction_guarded registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_guarded registry h).cases hctx
  | chainStep s k t l => exact (chainStep_guarded registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep has its universals decided**,
with the conditions of `checkReductionFrom_guarded`, where the source table's leaves have. -/
theorem checkReductionFromR_guarded (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ht : TableGuarded D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnd : NoDestructor ctx) (hctx : GuardedIn ctx) (hr : r.dataConstructorOnly = true)
    (hnext : next.Bounds ctx) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesGuarded cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_guarded registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_guarded registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_guarded registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_guarded registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_guarded registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_guarded registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_guarded registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_guarded registry hT hv refs hnd hctx hr hnext h

/-! ## The contexts the checker reaches -/

/-- **Every universal of a context the checker reaches is one the check decides**: guarded by
actions other than `KU` and `Fresh`, or a statement that no step lies between two slots.  Over a
structural carrier without a table of variants, from a seed whose universals are decided and a
source table whose leaves' are, given that no context the checker reaches applies a destructor
(`Reached.noDestructor`).  Every reduction `Reached` follows is taken from a supply that bounds
its context, so the slot `kuFact` binds is new. -/
theorem Reached.guardedUniversals {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hseed : ctx₀.guardedUniversalsB = true) (ht : TableGuarded D.table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : GuardedUniversals ctx := by
  suffices GuardedIn ctx from guardedIn_iff.mp this
  induction h with
  | seed => exact guardedIn_iff.mpr hseed
  | step hr hd _ hb hcs hc ih =>
      exact checkReductionFromR_guarded registry hT hv refs D ht (hnd _ hr) ih hd hb hcs _ hc

end Tamalean.Core.Refutation.Search
