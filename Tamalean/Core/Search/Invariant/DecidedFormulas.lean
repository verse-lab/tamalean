import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.Invariant.EvalGuardSim

/-!
# Every formula of a context the checker reaches is one the witness evaluator decides

The witness evaluator decides a formula every quantifier of which has the guards it reads its
candidates from (`TraceEval.decidesB`, `TraceEval.evalG_isSome`), and the constraint evaluator
also decides a statement that no step lies between two slots by its shape
(`Witness.adjacentSlots?`).  The invariant is one of the framework's, an invariant of formulas
(`decidedInv`, `LocalInv.ofFormulas`): the pieces that add formulas add parts of the context's
formulas, their bodies with a bound variable renamed, through a substitution the checker asks to
be capture-free, which keeps what the evaluator reads of a quantifier (`decidesB_subst`,
`EvalGuardSim.lean`), the residuals of instances of their universals, and a source table's leaves
renamed, capture-free; a substitution of a definition is capture-checked too
(`Checker.substFormula`); and a rewriting, in a context that passes the shape tests over a
structural carrier, rewrites a pattern into one of the same encoding, with paths to the same
variables (`argwisePath?_isSome_of_encode_eq`), so it runs where the shape tests hold
(`decided_rewrites`).

The seed's part is the scope's (`Ctx.guardedExistentialsB`, `Ctx.decidedUniversalsB`): every
existential and every universal of every formula has the guards the evaluator reads
(`decidedIn_of_seed`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature} {T : GTheory Sig}

/-! ## The seed's quantifiers -/

/-- The evaluator decides a formula whose existentials and universals it decides. -/
theorem decidesB_eq (T : GTheory Sig) :
    ∀ φ : NNFFormula Sig, decidesB T φ = (existentialsDecided T φ && universalsEvaluated T φ)
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by
      simp only [decidesB, existentialsDecided, universalsEvaluated, decidesB_eq T a,
        decidesB_eq T b]
      cases existentialsDecided T a <;> cases existentialsDecided T b <;>
        cases universalsEvaluated T a <;> cases universalsEvaluated T b <;> rfl
  | .exM _ x b => by
      simp only [decidesB, existentialsDecided, universalsEvaluated, decidesB_eq T b,
        Bool.and_assoc]
  | .exT i b => by
      simp only [decidesB, existentialsDecided, universalsEvaluated, decidesB_eq T b,
        Bool.and_assoc]
  | .allM _ x b => by
      simp only [decidesB, existentialsDecided, universalsEvaluated, decidesB_eq T b]
      cases (negGuards T x [] b).isSome <;> cases existentialsDecided T b <;>
        cases universalsEvaluated T b <;> rfl
  | .allT i b => by
      simp only [decidesB, existentialsDecided, universalsEvaluated, decidesB_eq T b]
      cases (negTimeGuards (Sig := Sig) i [] b).isSome <;> cases existentialsDecided T b <;>
        cases universalsEvaluated T b <;> rfl

/-! ## Contexts whose formulas are decided -/

/-- The constraint is no formula, or a formula the witness evaluator decides
(`TraceEval.decidesB`), or a statement that no step lies between two slots, which the constraint
evaluator decides by its shape (`Witness.adjacentSlots?`). -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.decOK (T : GTheory Sig) :
    Constraint Sig → Bool
  | .formula φ => decidesB T φ || (Witness.adjacentSlots? φ).isSome
  | _ => true

/-- **Every formula of `X` is one the evaluators decide.** -/
def DecidedIn (T : GTheory Sig) (X : Ctx Sig) : Prop := ∀ c ∈ X, c.decOK T = true

theorem Constraint.decOK_of_decidesB {φ : NNFFormula Sig} (h : decidesB T φ = true) :
    (Constraint.formula φ).decOK T = true := by
  simp [Constraint.decOK, h]

/-- **A seed whose existentials and universals the evaluator decides has its formulas
decided.** -/
theorem decidedIn_of_seed {ctx : Ctx Sig} (h₁ : ctx.guardedExistentialsB T = true)
    (h₂ : ctx.decidedUniversalsB T = true) : DecidedIn T ctx := by
  intro c hc
  have e := List.all_eq_true.mp h₁ c hc
  have u := List.all_eq_true.mp h₂ c hc
  cases c with
  | formula φ =>
      refine Constraint.decOK_of_decidesB ?_
      rw [decidesB_eq]
      exact Bool.and_eq_true_iff.mpr ⟨e, u⟩
  | _ => rfl

/-! ## The residual of an instance -/

theorem decidesB_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, decidesB T d = true) →
      decidesB T (orList ds) = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, decidesB, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        decidesB_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem decidesB_of_mem_disjuncts :
    ∀ (B : NNFFormula Sig), decidesB T B = true → ∀ d ∈ B.disjuncts, decidesB T d = true
  | .or l r, h, d, hd => by
      simp only [decidesB, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact decidesB_of_mem_disjuncts l h.1 d hd
      · exact decidesB_of_mem_disjuncts r h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

/-- The body the check peels of a decided formula is decided. -/
theorem decidesB_peelAllAux : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId), decidesB T φ = true → decidesB T (φ.peelAllAux X0 I0).2.2 = true
  | .allM s x b, X0, I0, h => by
      cases s with
      | msg =>
          simp only [decidesB, Bool.and_eq_true] at h
          exact decidesB_peelAllAux b (x :: X0) I0 h.2
      | fresh | pub => exact h
  | .allT i b, X0, I0, h => by
      simp only [decidesB, Bool.and_eq_true] at h
      exact decidesB_peelAllAux b X0 (i :: I0) h.2
  | .tt, _, _, h | .ff, _, _, h | .atom _ _, _, _, h | .and _ _, _, _, h
  | .or _ _, _, _, h | .exM _ _ _, _, _, h | .exT _ _, _, _, h => h

/-- **Every disjunct of the body the check peels of a decided formula is decided**: of a
statement that no step lies between two slots, its two atoms. -/
theorem decidesB_of_mem_peel_disjuncts {φ : NNFFormula Sig}
    (h : (Constraint.formula φ).decOK T = true) :
    ∀ d ∈ φ.peelAll.2.2.disjuncts, decidesB T d = true := by
  simp only [Constraint.decOK, Bool.or_eq_true] at h
  rcases h with h | h
  · exact decidesB_of_mem_disjuncts _ (decidesB_peelAllAux φ [] [] h)
  · obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨k, rfl, -, -⟩ := Witness.adjacentSlots?_eq_some hab
    intro d hd
    simp only [NNFFormula.peelAll, NNFFormula.peelAllAux, NNFFormula.disjuncts, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> rfl

/-- **The residual of an instance of a decided formula is decided**: a disjunction of instances
of disjuncts of its body, with their binders renamed apart where one would capture. -/
theorem instantiateE_decided {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : (Constraint.formula φ).decOK T = true) : decidesB T ψ = true := by
  unfold instantiateE at h
  cases h
  refine decidesB_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp]
  rw [← (esim_canonTEqAll T.argwise [] [] _).decidesB_eq, decidesB_substApart]
  exact decidesB_of_mem_peel_disjuncts hφ d₀ (List.mem_filter.mp hd₀).1

/-! ## The statement that no step lies between two slots -/

/-- A capture-free substitution keeps a statement that no step lies between two slots one. -/
theorem adjacentSlots?_subst_isSome {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (h : (Witness.adjacentSlots? φ).isSome = true)
    (hc : φ.captureFree σ ρ = true) :
    (Witness.adjacentSlots? (φ.subst σ ρ)).isSome = true := by
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨k, rfl, ha, hb⟩ := Witness.adjacentSlots?_eq_some hab
  simp only [NNFFormula.captureFree, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
    TraceFormula.timeMetas, Bool.and_true, List.all_eq_true, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hra : ρ a ≠ k := (hc a (.inl (.inl rfl))).resolve_left ha
  have hrb : ρ b ≠ k := (hc b (.inr (.inr rfl))).resolve_left hb
  simp [NNFFormula.subst, FormulaAtom.subst, shadowI, ha, hb, Witness.adjacentSlots?, hra, hrb]

/-- A rewriting keeps a statement that no step lies between two slots as it is. -/
theorem adjacentSlots?_replaceFormula_isSome {φ : NNFFormula Sig} {p q : Sig.GTermPattern}
    (h : (Witness.adjacentSlots? φ).isSome = true) :
    (Witness.adjacentSlots? (replaceFormula p q φ)).isSome = true := by
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨k, rfl, ha, hb⟩ := Witness.adjacentSlots?_eq_some hab
  simp [replaceFormula, Witness.adjacentSlots?, ha, hb]

/-- Two patterns without destructors that a structural carrier compares equal as open terms have
one encoding. -/
theorem encode_eq_of_openEq {T' : GTheory Sig} (hT : T'.constructorStructural = true)
    {p q : Sig.GTermPattern} (hp : p.constructorOnly = true) (hq : q.constructorOnly = true)
    (h : openEq T' p q = true) :
    p.encodeMetas (max p.freshCeil q.freshCeil) = q.encodeMetas (max p.freshCeil q.freshCeil) := by
  unfold openEq at h
  simp only [decide_eq_true_eq] at h
  rwa [normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ p hp),
    normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ q hq)] at h

/-! ## The invariant -/

/-- A formula the evaluators decide. -/
def decidedOK (T : GTheory Sig) (φ : NNFFormula Sig) : Bool :=
  decidesB T φ || (Witness.adjacentSlots? φ).isSome

/-- **The invariant**: a formula is good where the witness evaluator decides it, or where it
states that no step lies between two slots.  It constrains formulas. -/
def decidedInv (T : GTheory Sig) : LocalInv Sig := .ofFormulas (decidedOK T) fun _ _ => rfl

theorem holds_decidedInv {ctx : Ctx Sig} : (decidedInv T).Holds ctx ↔ DecidedIn T ctx :=
  ⟨fun h c hc => by cases c <;> first | rfl | exact h _ hc _ rfl,
    fun h _ hc φ he => by subst he; exact h _ hc⟩

theorem decidedOK_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hcf : φ.captureFree σ ρ = true) (h : decidedOK T φ = true) :
    decidedOK T (φ.subst σ ρ) = true := by
  simp only [decidedOK, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact .inl (by rw [decidesB_subst hcf]; exact h)
  · exact .inr (adjacentSlots?_subst_isSome h hcf)

/-- **Every piece keeps the invariant**: a conjunct or a disjunct of a decided formula is decided,
and so is the body of an existential, through a capture-free substitution, and the residual of an
instance; a case of the table renames a leaf that keeps it. -/
theorem decided_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : (decidedInv registry.theory).OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table (decidedInv registry.theory) :=
  LocalInv.ofFormulas_keeps registry
    (fun hp h => by
      cases hp <;> simp only [decidedOK, decidesB, Witness.adjacentSlots?, Option.isSome_none,
        Bool.or_false, Bool.and_eq_true] at h <;> simp [decidedOK, h])
    (fun h => by
      simp only [decidedOK, decidesB, Witness.adjacentSlots?, Option.isSome_none, Bool.or_false,
        Bool.and_eq_true] at h
      simp [decidedOK, h.2])
    (fun h => by
      simp only [decidedOK, decidesB, Witness.adjacentSlots?, Option.isSome_none, Bool.or_false,
        Bool.and_eq_true] at h
      simp [decidedOK, h.2])
    decidedOK_subst (fun hψ h => by simp [decidedOK, instantiateE_decided hψ h]) ht

/-- **Both rewrites keep the invariant, with the shape tests**: a rewriting of a context that passes
them, over a structural carrier, rewrites a pattern into one of the same encoding, or none of the
context's patterns. -/
theorem decided_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (decidedInv registry.theory).RewritesWhere registry (shapeInv ShapeTest.scope) :=
  LocalInv.ofFormulas_rewritesWhere registry decidedOK_subst fun {_ p q φ} hf hsh hφ h => by
    cases hp' : p.passes ShapeTest.scope
    · rw [replaceFormula_of_passes hp' φ (hsh _ hφ)]
      exact h
    · have hp := GTermPattern.constructorOnly_of_scope hp'
      have hq := GTermPattern.constructorOnly_of_scope (Reduction.normalize_scope hf.2.2 hp')
      have hE := esim_replaceFormula registry.theory.argwise
        (metas_iff_of_openEq hT hp hq hf.2.1)
        (argwisePath?_isSome_of_encode_eq registry.theory.argwise
          (encode_eq_of_openEq hT hp hq hf.2.1)) [] [] φ
      simp only [decidedOK, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inl (by rw [← hE.decidesB_eq]; exact h)
      · exact .inr (adjacentSlots?_replaceFormula_isSome h)

/-! ## The contexts the checker reaches -/

/-- **Every formula of a context the checker reaches is decided**: one the witness evaluator
decides, or a statement that no step lies between two slots.  Over a structural carrier without a
table of variants and without a group, on a registry whose rules pass the shape tests of the
scope, from a seed whose formulas are decided and that passes the tests, with a source table whose
leaves keep both: the shape tests run with it, since a rewriting keeps it only in a context that
passes them. -/
theorem Reached.decidedFormulas {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hrules : RulesPass ShapeTest.scope registry)
    (hseed : DecidedIn registry.theory ctx₀) (hseedPass : Passes ShapeTest.scope ctx₀)
    (hD : GraphTable D table) (ht : (decidedInv registry.theory).OnTable table)
    (htPass : TablePasses ShapeTest.scope table)
    (h : Reached registry D ctx₀ ctx) : DecidedIn registry.theory ctx :=
  holds_decidedInv.mp (LocalInv.holds_and.mp (h.holds hv hg hD
    (fun p => Piece.Keeps.and (shape_keeps registry hrules .scope htPass p)
      (decided_keeps registry ht p))
    ((shape_rewrites registry .scope).andWhere (decided_rewrites registry hT))
    (LocalInv.holds_and.mpr ⟨hseedPass, holds_decidedInv.mpr hseed⟩))).2

end Tamalean.Core.Refutation.Search
