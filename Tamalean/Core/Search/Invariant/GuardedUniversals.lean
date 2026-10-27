import Tamalean.Core.Search.Invariant.RenameSim
import Tamalean.Core.Search.Invariant.Shape
import Tamalean.Core.Proof.Constraints.Extending

/-!
# Every universal of a context the checker reaches is one the check decides

A universal the check decides is guarded by actions other than `KU` and `Fresh`, or states that
no step lies between two slots (`universalDecided`).  The invariant is one of the framework's, an
invariant of formulas (`guardedInv`, `LocalInv.ofFormulas`): the pieces that add formulas add
parts of the context's formulas, their bodies with a bound variable renamed, through a
substitution the checker asks to be capture-free, which keeps what the check reads of a universal
(`universalsDecided_subst`), the residuals of instances of their universals, which rename their
binders apart where one would capture (`universalsDecided_substApart`), and a source table's
leaves renamed, capture-free; a substitution of a definition is capture-checked too
(`Checker.substFormula`); and a rewriting, in a context that passes the shape tests over a
structural carrier, rewrites a pattern into one with the same metavariables
(`metas_iff_of_openEq`), so it runs where the shape tests hold (`guarded_rewrites`).  No piece
makes up a universal.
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
decided**: a disjunction of instances of disjuncts of its body, with their binders renamed apart
where one would capture. -/
theorem instantiateE_universalsDecided {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : universalsDecided false φ = true) : universalsDecided false ψ = true := by
  unfold instantiateE at h
  cases h
  refine universalsDecided_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp]
  rw [← (sim_canonTEqAll [] [] _).universalsDecided_eq, universalsDecided_substApart]
  exact universalsDecided_of_mem_peel_disjuncts hφ d₀ (List.mem_filter.mp hd₀).1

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

/-! ## The invariant -/

/-- **The invariant**: a formula is good where the check decides its universals.  It constrains
formulas. -/
def guardedInv : LocalInv Sig := .ofFormulas (universalsDecided false) fun _ _ => rfl

theorem holds_guardedInv {ctx : Ctx Sig} : (guardedInv (Sig := Sig)).Holds ctx ↔ GuardedIn ctx :=
  ⟨fun h c hc => by cases c <;> first | rfl | exact h _ hc _ rfl,
    fun h _ hc φ he => by subst he; exact h _ hc⟩

/-- **Every piece keeps the invariant**: a conjunct or a disjunct of a formula whose universals
are decided has them decided, and so has the body of an existential, through a capture-free
substitution, and the residual of an instance; a case of the table renames a leaf that keeps it. -/
theorem guarded_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : guardedInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table guardedInv :=
  LocalInv.ofFormulas_keeps registry
    (fun hp h => by
      cases hp <;> simp only [universalsDecided, Bool.and_eq_true] at h <;>
        first | exact h.1 | exact h.2)
    (fun h => h) (fun h => h) (fun hcf h => (universalsDecided_subst hcf false).trans h)
    (fun hψ h => instantiateE_universalsDecided hψ h) ht

/-- **Both rewrites keep the invariant, with the shape tests**: a rewriting of a context that passes
them, over a structural carrier, rewrites a pattern into one with the same metavariables, or none
of the context's patterns. -/
theorem guarded_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (guardedInv (Sig := Sig)).RewritesWhere registry (shapeInv ShapeTest.scope) :=
  LocalInv.ofFormulas_rewritesWhere registry (fun hcf h => (universalsDecided_subst hcf false).trans h)
    fun {_ p q φ} hf hsh hφ h => by
      cases hp : p.passes ShapeTest.scope
      · rw [replaceFormula_of_passes hp φ (hsh _ hφ)]
        exact h
      · have hq := Reduction.normalize_scope hf.2.2 hp
        rw [← (sim_replaceFormula (metas_iff_of_openEq hT (GTermPattern.constructorOnly_of_scope hp)
          (GTermPattern.constructorOnly_of_scope hq) hf.2.1) [] [] φ).universalsDecided_eq]
        exact h

/-! ## The contexts the checker reaches -/

/-- **Every universal of a context the checker reaches is one the check decides**: guarded by
actions other than `KU` and `Fresh`, or a statement that no step lies between two slots.  Over a
structural carrier without a table of variants and without a group, on a registry whose rules pass
the shape tests of the scope, from a seed whose universals are decided and that passes the tests,
with a source table whose leaves keep both: the shape tests run with it, since a rewriting keeps
it only in a context that passes them. -/
theorem Reached.guardedUniversals {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hrules : RulesPass ShapeTest.scope registry)
    (hseed : ctx₀.guardedUniversalsB = true) (hseedPass : Passes ShapeTest.scope ctx₀)
    (hD : GraphTable D table) (ht : guardedInv.OnTable table)
    (htPass : TablePasses ShapeTest.scope table)
    (h : Reached registry D ctx₀ ctx) : GuardedUniversals ctx :=
  guardedIn_iff.mp (holds_guardedInv.mp (LocalInv.holds_and.mp (h.holds hv hg hD
    (fun p => Piece.Keeps.and (shape_keeps registry hrules .scope htPass p)
      (guarded_keeps registry ht p))
    ((shape_rewrites registry .scope).andWhere (guarded_rewrites registry hT))
    (LocalInv.holds_and.mpr ⟨hseedPass, holds_guardedInv.mpr (guardedIn_iff.mpr hseed)⟩))).2)

end Tamalean.Core.Refutation.Search
