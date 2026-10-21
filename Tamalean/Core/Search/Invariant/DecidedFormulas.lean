import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.Invariant.EvalGuardSim

/-!
# Every formula of a context the checker reaches is one the witness evaluator decides

The witness evaluator decides a formula every quantifier of which has the guards it reads its
candidates from (`TraceEval.decidesB`, `TraceEval.evalG_isSome`), and the constraint evaluator
also decides a statement that no step lies between two slots by its shape
(`Witness.adjacentSlots?`).  The reductions add parts of the context's formulas
(`decomposeFormula`), their bodies with a bound variable renamed (`openExistsMsg`,
`openExistsFormula`), and the instances of their universals (`instantiate`), every one through a
substitution the checker asks to be capture-free, which keeps what the evaluator reads of a
quantifier (`decidesB_subst`, `EvalGuardSim.lean`); a substitution of a definition is
capture-checked too (`Checker.substFormula`); a rewriting (`normalize`), in a context without
destructors over a structural carrier, rewrites a pattern into one of the same encoding, with
paths to the same variables (`argwisePath?_isSome_of_encode_eq`); the cases of a source table
rename its leaves' formulas, capture-free; the one universal a reduction makes up is the
statement that no step lies between a slot of the context and a new one (`kuFact`); and every
other constraint a reduction adds is an atom or no formula.  So every formula of a context the
checker reaches from a seed whose formulas are decided is decided (`Reached.decidedFormulas`),
where the source table's leaves are so too.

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

section

@[simp] theorem Constraint.decOK_atom (b : Bool) (a : FormulaAtom Sig) :
    (Constraint.formula (.atom b a)).decOK T = true := rfl

@[simp] theorem Constraint.decOK_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).decOK T = true := rfl

@[simp] theorem Constraint.decOK_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).decOK T = true := rfl

@[simp] theorem Constraint.decOK_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).decOK T = true := by
  unfold Constraint.eqIdx; split <;> rfl

@[simp] theorem Constraint.decOK_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).decOK T = true := by
  unfold Constraint.neIdx; split <;> rfl

@[simp] theorem Constraint.decOK_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).decOK T = true := rfl

@[simp] theorem Constraint.decOK_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).decOK T = true := rfl

@[simp] theorem Constraint.decOK_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).decOK T = true := rfl

@[simp] theorem Constraint.decOK_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).decOK T = true := rfl

@[simp] theorem Constraint.decOK_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).decOK T = true := rfl

@[simp] theorem Constraint.decOK_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).decOK T = true := rfl

@[simp] theorem Constraint.decOK_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).decOK T = true := rfl

end

@[simp] theorem decidedIn_nil : DecidedIn T ([] : Ctx Sig) := nofun

@[simp] theorem decidedIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    DecidedIn T (c :: X) ↔ c.decOK T = true ∧ DecidedIn T X :=
  List.forall_mem_cons

@[simp] theorem decidedIn_append {X Y : Ctx Sig} :
    DecidedIn T (X ++ Y) ↔ DecidedIn T X ∧ DecidedIn T Y :=
  List.forall_mem_append

@[simp] theorem decidedIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    DecidedIn T (L.map f) ↔ ∀ a ∈ L, (f a).decOK T = true :=
  List.forall_mem_map

theorem decidedIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.decOK T = true) : DecidedIn T (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem decidedIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, DecidedIn T (f a)) : DecidedIn T (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem decidedIn_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : DecidedIn T A)
    (hB : DecidedIn T B) : DecidedIn T (if c then A else B) := by
  split <;> assumption

theorem DecidedIn.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : DecidedIn T X) :
    DecidedIn T (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1

/-! ## The residual of an instance -/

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

/-- **The residual of an instance of a decided formula is decided**: a disjunction of
capture-free instances of disjuncts of its body. -/
theorem instantiateE_decided {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : (Constraint.formula φ).decOK T = true) : decidesB T ψ = true := by
  unfold instantiateE at h
  dsimp only at h
  split at h
  · rename_i hcf
    cases h
    refine decidesB_orList _ fun d hd => ?_
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    have hc := List.all_eq_true.mp hcf d₀ hd₀
    simp only [Function.comp]
    rw [← (esim_canonTEqAll T.argwise [] [] _).decidesB_eq, decidesB_subst hc]
    exact decidesB_of_mem_peel_disjuncts hφ d₀ (List.mem_filter.mp hd₀).1
  · cases h

/-! ## The statement that no step lies between two slots -/

/-- **The adjacency statement `kuFact` adds is one the constraint evaluator decides**, where its
bound slot is neither of the two slots. -/
theorem adjacent_decOK {j p k : TimeMetaId} (hj : j ≠ k) (hp : p ≠ k) :
    (Constraint.adjacent j p k : Constraint Sig).decOK T = true := by
  simp [Constraint.adjacent, Constraint.decOK, Witness.adjacentSlots?, hj, hp]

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

/-! ## The constraints the reductions add -/

theorem decidedIn_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : DecidedIn T (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem decidedIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    DecidedIn T (u.equations off) :=
  decidedIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem decidedIn_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : DecidedIn T (unifiedRuleBody lr u off p) :=
  decidedIn_append.mpr ⟨decidedIn_matchedRuleBody _ _ _ _,
    decidedIn_unifiedEquations _ _⟩

theorem decidedIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    DecidedIn T (exploitPremises registry n s base) := by
  refine decidedIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine decidedIn_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem decidedIn_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : DecidedIn T body) (base : Nat) :
    DecidedIn T (withExploit registry body base) := by
  unfold withExploit
  split
  · exact decidedIn_append.mpr ⟨h, decidedIn_exploitPremises _ _ _ _⟩
  · exact h

theorem decidedIn_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : DecidedIn T (stepRecord lr σ d) := by
  simp [stepRecord]

theorem decidedIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), DecidedIn T (kuImplicitAdded c j k as)
  | _, [] => decidedIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, decidedIn_cons, Constraint.decOK_observed,
        Constraint.decOK_ltIdx, true_and]
      exact decidedIn_kuImplicitAdded c j (k + 1) as

theorem decidedIn_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    DecidedIn T (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem decidedIn_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      DecidedIn T (FactSourceCase.materializeFrom q k Fs)
  | _, [] => decidedIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, decidedIn_cons,
        Constraint.decOK_factInState, Constraint.decOK_ltIdx, true_and]
      exact decidedIn_materializeFrom q (k + 1) Fs

theorem decidedIn_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      DecidedIn T (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => decidedIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, decidedIn_cons,
        Constraint.decOK_conclusionAt, Constraint.decOK_ltIdx, true_and]
      exact decidedIn_materializeConcluded q (k + 1) Fs

/-- **What a source case adds is decided**: facts in a state, recorded conclusions, equations
and the node of the step that builds its fact. -/
theorem decidedIn_added (sc : FactSourceCase Sig)
    (q : TimeMetaId) (k : Nat) : DecidedIn T (sc.added q k) := by
  simp only [FactSourceCase.added, decidedIn_append, decidedIn_map,
    Constraint.decOK_eqTerm, implies_true, true_and]
  refine ⟨⟨decidedIn_materializeFrom _ _ _, decidedIn_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact decidedIn_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`decidedIn_added`), and the exploitation of its building step's premises. -/
theorem decidedIn_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) : DecidedIn T (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (decidedIn_added sc q k) fun s nd _ =>
    decidedIn_exploitPremises registry nd s _

/-! ## Each reduction keeps the formulas decided -/

/-- **Every case puts constraints in front of the context, every formula among them one the
evaluator decides.** -/
def AddsDecided (T : GTheory Sig) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ DecidedIn T X

theorem AddsDecided.case {ctx X : Ctx Sig} {next : Supply} (h : DecidedIn T X) :
    AddsDecided T ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsDecided.nil {ctx : Ctx Sig} : AddsDecided T ctx [] := nofun

theorem AddsDecided.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsDecided T ctx A) (hB : AddsDecided T ctx B) :
    AddsDecided T ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every formula of every case of a reduction is one the evaluator decides.** -/
def CasesDecided (T : GTheory Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, DecidedIn T c.2

theorem AddsDecided.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsDecided T ctx cases) (hctx : DecidedIn T ctx) : CasesDecided T cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact decidedIn_append.mpr ⟨hnd, hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_decOK {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.decOK T = true := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_decOK {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.decOK T = true := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_decided [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsDecided T ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, decidedIn_withExploit _ (decidedIn_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_decided (n : Node Sig) (A : GActionPattern Sig) :
    AddsDecided T ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_decided [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsDecided T ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, decidedIn_cons.mpr
        ⟨rfl, decidedIn_withExploit _ (decidedIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem solvePremiseBranches_decided [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsDecided T ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, decidedIn_cons.mpr
        ⟨rfl, decidedIn_withExploit _ (decidedIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem producerCases_decided [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsDecided T ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, decidedIn_checked registry _ _ _⟩
    · exact producerBranches_decided registry refs F slot
  · exact producerBranches_decided registry refs F slot

theorem freshUnique_decided [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsDecided T ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem splitEq_decided {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsDecided T ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, decidedIn_cons.mpr
        ⟨rfl, decidedIn_filterMap fun _ _ _ hd => copyWith_decOK hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_decided [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsDecided T ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem splitAtoms_decided {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    AddsDecided T ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [decidedIn_append]
    refine ⟨⟨by simp, decidedIn_filterMap fun _ _ _ hd => copyAssigned_decOK hd⟩,
      decidedIn_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_decided (hctx : DecidedIn T ctx) {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsDecided T ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsDecided.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsDecided.case (decidedIn_cons.mpr
        ⟨Constraint.decOK_of_decidesB (instantiateE_decided hψ hφc), decidedIn_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_decided (hctx : DecidedIn T ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsDecided T ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · rename_i hcf
        cases h
        have hb : decidesB T body = true := by
          simp only [Constraint.decOK, decidesB, Witness.adjacentSlots?, Option.isSome_none,
            Bool.or_false, Bool.and_eq_true] at hφc
          exact hφc.2
        refine AddsDecided.case (decidedIn_cons.mpr ⟨?_, ?_⟩)
        · exact Constraint.decOK_of_decidesB (by rw [decidesB_subst hcf]; exact hb)
        · unfold sortConditions
          split <;> simp
      · cases h
    · cases h
  · cases h

theorem kuLog_decided [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsDecided T ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem kuFact_decided [RegistryEvidence registry] (hnext : next.Bounds ctx)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsDecided T ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    cases h
    have hj : j.val < next.slot := hnext.slot_lt_expand hc.2 (by
      simp [Constraint.observed, Constraint.timeMetas, NNFFormula.timeMetas, NNFFormula.toTrace,
        FormulaAtom.toTrace, TraceFormula.timeMetas])
    refine AddsDecided.case (by
      simp only [decidedIn_cons, decidedIn_nil, and_true, Constraint.decOK_factInState,
        Constraint.decOK_ltIdx, true_and]
      exact adjacent_decOK (fun e => by rw [e] at hj; exact absurd hj (by simp))
        (fun e => by simp [TimeMetaId.mk.injEq] at e))
  · cases h

theorem inLog_decided [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkInLogReduction registry next ctx t s = some cases) : AddsDecided T ctx cases := by
  unfold checkInLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem producer_decided [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) :
    AddsDecided T ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_decided registry refs F _
  · cases h

theorem producerAt_decided [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsDecided T ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_decided registry refs F _
  · cases h

theorem openExistsAction_decided {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsDecided T ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem decomposeFormula_decided (hctx : DecidedIn T ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsDecided T ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [Constraint.decOK, decidesB, Witness.adjacentSlots?, Option.isSome_none,
        Bool.or_false, Bool.and_eq_true] at hφc
      exact AddsDecided.case (X := [.formula l, .formula r]) (by
        simp only [decidedIn_cons, decidedIn_nil, and_true]
        exact ⟨Constraint.decOK_of_decidesB hφc.1, Constraint.decOK_of_decidesB hφc.2⟩)
    · rename_i l r
      cases h
      simp only [Constraint.decOK, decidesB, Witness.adjacentSlots?, Option.isSome_none,
        Bool.or_false, Bool.and_eq_true] at hφc
      exact AddsDecided.append
        (AddsDecided.case (X := [.formula l])
          (decidedIn_cons.mpr ⟨Constraint.decOK_of_decidesB hφc.1, decidedIn_nil⟩))
        (AddsDecided.case (X := [.formula r])
          (decidedIn_cons.mpr ⟨Constraint.decOK_of_decidesB hφc.2, decidedIn_nil⟩))
    · cases h
  · cases h

theorem rewriteObserved_decided {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsDecided T ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem rewriteFact_decided {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsDecided T ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem decomposeTermEq_decided {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsDecided T ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem openExistsFormula_decided (hctx : DecidedIn T ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsDecided T ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · cases h
        exact AddsDecided.case (decidedIn_map.mpr fun _ _ => rfl)
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · rename_i hcf
          cases h
          have hb : decidesB T body = true := by
            simp only [Constraint.decOK, decidesB, Witness.adjacentSlots?, Option.isSome_none,
              Bool.or_false, Bool.and_eq_true] at hφc
            exact hφc.2
          refine AddsDecided.case (decidedIn_cons.mpr ⟨?_, decidedIn_nil⟩)
          exact Constraint.decOK_of_decidesB (by rw [decidesB_subst hcf]; exact hb)
        · cases h
    · cases h
  · cases h

theorem chainUnique_decided [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsDecided T ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem nodeEq_decided {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsDecided T ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsDecided.case (by simp)
  · exact AddsDecided.nil

theorem solvePremise_decided [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsDecided T ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsDecided.case (decidedIn_append.mpr ⟨decidedIn_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_decided registry _ _ _

theorem edgeUnique_decided {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsDecided T ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsDecided.nil | exact AddsDecided.case (by simp)

theorem solveAction_decided [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) :
    AddsDecided T ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_decided registry _ _
  · exact actionOriginBranches_decided registry _ _

theorem splitNotBefore_decided {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsDecided T ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsDecided.append (AddsDecided.case (by simp)) (AddsDecided.case (by simp))
  · cases h

theorem chainStep_decided [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsDecided T ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsDecided.append ?_ ?_
  · split
    · exact AddsDecided.case (by simp)
    · exact AddsDecided.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, decidedIn_cons.mpr ⟨rfl, decidedIn_append.mpr ⟨decidedIn_append.mpr
            ⟨decidedIn_withExploit _ (decidedIn_stepRecord _ _ _) _,
              decidedIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_decided {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsDecided T ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsDecided.case (by simp)

theorem kuImplicit_decided {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsDecided T ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (decidedIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_decided {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsDecided T ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsDecided.case (decidedIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_decided {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsDecided T ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsDecided.case (by simp)
  · cases h

theorem kdUnique_decided {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsDecided T ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsDecided.case (by simp)
  · cases h

theorem kdBeforeKu_decided {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsDecided T ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact
    AddsDecided.case (decidedIn_cons.mpr ⟨by simp, decidedIn_coerceAtSlot _ _ _ _⟩)


theorem substitute_decided {x : TermMetaId} {t : Sig.GTermPattern} (hctx : DecidedIn T ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesDecided T cases := by
  have hY : DecidedIn T (ctx.map (Constraint.substitute registry.theory x t)) := by
    refine decidedIn_map.mpr fun c hc => ?_
    have := hctx c hc
    cases c with
    | formula φ =>
        simp only [Constraint.substitute, substFormula]
        split
        · exact this
        · split
          · rename_i hcf
            simp only [Constraint.decOK, Bool.or_eq_true] at this ⊢
            rcases this with h1 | h1
            · exact .inl (by rw [decidesB_subst hcf]; exact h1)
            · exact .inr (adjacentSlots?_subst_isSome h1 hcf)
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
    exact decidedIn_append.mpr ⟨by simp, hY⟩

theorem solveFor_decided {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : DecidedIn T ctx) (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesDecided T cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact decidedIn_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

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

theorem normalize_decided (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hctx : DecidedIn T ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesDecided T cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    intro c hc'
    rw [List.mem_singleton.mp hc']
    refine decidedIn_map.mpr fun d hd => ?_
    have hg := hctx d hd
    cases d with
    | formula φ =>
        show (Constraint.formula (replaceFormula p q φ)).decOK T = true
        cases hp : p.constructorOnly
        · rw [replaceFormula_of_constructorOnly hp φ (hnd _ hd)]
          exact hg
        · have hq : q.constructorOnly = true := by
            simpa [Reduction.dataConstructorOnly, hp] using hpq
          have hE := esim_replaceFormula T.argwise (metas_iff_of_openEq hT hp hq hc.2)
            (argwisePath?_isSome_of_encode_eq T.argwise (encode_eq_of_openEq hT hp hq hc.2))
            [] [] φ
          simp only [Constraint.decOK, Bool.or_eq_true] at hg ⊢
          rcases hg with hg | hg
          · exact .inl (by rw [← hE.decidesB_eq]; exact hg)
          · exact .inr (adjacentSlots?_replaceFormula_isSome hg)
    | termCondition c => cases c <;> rfl
    | _ => rfl
  · cases h

end Checkers

/-- **The formulas of the leaves of a source table are decided.**  The empty table's are. -/
def TableDecided (T : GTheory Sig) (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, DecidedIn T leaf

theorem tableSolveActionCases?_decided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableDecided T table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsDecided T ctx cases := by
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
      refine ⟨_, rfl, DecidedIn.filter _ (decidedIn_map.mpr fun d hd => ?_)⟩
      have hg := ht e he leaf hleaf d hd
      have hs := List.all_eq_true.mp (List.all_eq_true.mp hsafe leaf hleaf) d hd
      cases d with
      | formula φ =>
          show (Constraint.formula (φ.subst _ _)).decOK T = true
          simp only [Constraint.decOK, Bool.or_eq_true] at hg ⊢
          rcases hg with hg | hg
          · exact .inl (by rw [decidesB_subst hs]; exact hg)
          · exact .inr (adjacentSlots?_subst_isSome hg hs)
      | _ => rfl
    · cases hu
  · cases h

/-! ## Every reduction keeps the formulas decided -/

/-- **Every case of a reduction whose data apply no destructor, from a supply that bounds the
context, has its formulas decided**, from a context that has and applies no destructor, over a
structural carrier without a table of variants. -/
theorem checkReductionFrom_decided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx) (hctx : DecidedIn T ctx)
    (hr : r.dataConstructorOnly = true) (hnext : next.Bounds ctx)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesDecided T cases := by
  cases r with
  | producer F => exact (producer_decided registry refs h).cases hctx
  | producerAt F slot => exact (producerAt_decided registry refs h).cases hctx
  | substitute x t => exact substitute_decided registry hctx h
  | solveFor l r x t => exact solveFor_decided registry hctx h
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
  | normalize p q => exact normalize_decided registry hT hnd hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_decided registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_decided h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_decided hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_decided h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_decided h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_decided registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_decided hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_decided registry h).cases hctx
  | splitEq a b => exact (splitEq_decided h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_decided registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_decided registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_decided registry hctx h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_decided hctx h).cases hctx
  | kuLog t s => exact (kuLog_decided registry h).cases hctx
  | kuFact t j => exact (kuFact_decided registry hnext h).cases hctx
  | inLog t s => exact (inLog_decided registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_decided h).cases hctx
  | nodeEq s t => exact (nodeEq_decided h).cases hctx
  | solvePremise t l => exact (solvePremise_decided registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_decided h).cases hctx
  | solveAction s A => exact (solveAction_decided registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_decided registry h).cases hctx
  | chainStep s k t l => exact (chainStep_decided registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep has its formulas decided**,
with the conditions of `checkReductionFrom_decided`, where the source table's leaves have. -/
theorem checkReductionFromR_decided (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ht : TableDecided T D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnd : NoDestructor ctx) (hctx : DecidedIn T ctx) (hr : r.dataConstructorOnly = true)
    (hnext : next.Bounds ctx) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesDecided T cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_decided registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_decided registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_decided registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_decided registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_decided registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_decided registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_decided registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_decided registry hT hv refs hnd hctx hr hnext h

/-! ## The contexts the checker reaches -/

/-- **Every formula of a context the checker reaches is one the evaluators decide**: the witness
evaluator, or the constraint evaluator by the shape of a statement that no step lies between two
slots.  Over a structural carrier without a table of variants, from a seed whose formulas are
decided and a source table whose leaves' are, given that no context the checker reaches applies
a destructor (`Reached.noDestructor`).  Every reduction `Reached` follows is taken from a supply
that bounds its context, so the slot `kuFact` binds is new. -/
theorem Reached.decidedFormulas {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hseed : DecidedIn T ctx₀) (ht : TableDecided T D.table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : DecidedIn T ctx := by
  induction h with
  | seed => exact hseed
  | step hr hd _ hb hcs hc ih =>
      exact checkReductionFromR_decided registry hT hv refs D ht (hnd _ hr) ih hd hb hcs _ hc

end Tamalean.Core.Refutation.Search
