import Tamalean.Core.Search.Invariant.GuardedUniversals

/-!
# Every binder of a context the checker reaches occurs in its body

A quantifier's variable occurs free in the quantifier's body in a guarded formula: Tamarin asks
every bound variable to occur in a guard.  This module calls a formula whose quantifiers all have
this property one whose binders occur (`NNFFormula.bindersOccur`).  The property matters for the
opening of an existential.  The checker opens `∃x. ψ` at the supply's next metavariable `?k`, and
`∃#i. ψ` at the supply's next slot `#p`.

* The opening is capture-free.  A binder of `ψ` occurs in `ψ`, so its name is below the context's
  ceilings, below `?k` and `#p`.
* The opening's case adds a constraint the context lacks.  The bound variable occurs in `ψ`, so
  the instance mentions `?k` or `#p`.

The reductions keep the property, as they keep the universals the check decides
(`GuardedUniversals.lean`).

* A reduction adds parts of the context's formulas (`decomposeFormula`).
* It adds bodies of the context's formulas with a bound variable renamed (`openExistsMsg`,
  `openExistsFormula`), and instances of their universals (`instantiate`).  Each of these goes
  through a substitution that the checker asks to be capture-free, and such a substitution keeps
  the bound variables of every atom (`Sim`, `bindersOccur_subst`).  An instance whose substitution
  would capture first renames its binders by injective maps, which keeps them occurring too
  (`bindersOccur_substApart`).
* A substitution of a definition is capture-checked too (`Checker.substFormula`).
* A rewriting (`normalize`) in a context without destructors over a structural carrier rewrites
  a pattern into one with the same metavariables (`metas_iff_of_openEq`).
* The one universal a reduction makes up states that no step lies between two slots (`kuFact`).
  Its bound slot occurs in its body.

So every binder of a context the checker reaches occurs in its body (`Reached.bindersOccur`),
from a seed whose binders occur and a source table whose leaves' binders occur.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Formulas whose binders occur -/

/-- **Every binder of the formula occurs free in its body**: the variable of each quantifier is a
free variable of the quantifier's body. -/
def _root_.Tamalean.Core.NNFFormula.bindersOccur : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.bindersOccur && b.bindersOccur
  | .allM _ x b | .exM _ x b => b.freeTermMetas.contains x && b.bindersOccur
  | .allT i b | .exT i b => b.freeTimeMetas.contains i && b.bindersOccur

/-- The constraint is no formula, or a formula whose binders occur. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.bindersOK : Constraint Sig → Bool
  | .formula φ => φ.bindersOccur
  | _ => true

/-- **Every binder of the context's formulas occurs in its body** (`NNFFormula.bindersOccur`).
A guarded formula has this property: Tamarin asks every bound variable to occur in a guard. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.bindersOccurB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.bindersOK

/-- **Every binder of the formulas of `X` occurs in its body.** -/
def BindersIn (X : Ctx Sig) : Prop := ∀ c ∈ X, c.bindersOK = true

theorem bindersIn_iff {ctx : Ctx Sig} : BindersIn ctx ↔ ctx.bindersOccurB = true := by
  simp only [BindersIn, Ctx.bindersOccurB, List.all_eq_true]

/-! ## Formulas of one skeleton -/

/-- The free metavariables of an atom are its metavariables. -/
theorem freeTermMetas_atom (b : Bool) (a : FormulaAtom Sig) :
    (NNFFormula.atom b a).freeTermMetas = a.toTrace.termMetas := rfl

/-- **Two formulas of one skeleton whose atoms agree on the bound variables have the same free
bound variables**: a variable of `E` is free in one exactly when it is free in the other. -/
theorem Sim.freeTermMetas_iff {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : ∀ u ∈ E, u ∈ φ.freeTermMetas ↔ u ∈ ψ.freeTermMetas := by
  induction h with
  | tt => exact fun _ _ => Iff.rfl
  | ff => exact fun _ _ => Iff.rfl
  | atom b ha =>
      rename_i E T a a'
      intro u hu
      cases a <;> cases a' <;> simp only [AtomAgree] at ha <;>
        simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas,
          List.mem_append, List.not_mem_nil]
      · exact ha.2.1 u hu
      · exact or_congr (ha.1 u hu) (ha.2 u hu)
  | and _ _ ihl ihr | or _ _ ihl ihr =>
      intro u hu
      simp only [NNFFormula.freeTermMetas, List.mem_append]
      exact or_congr (ihl u hu) (ihr u hu)
  | allM s x _ ih | exM s x _ ih =>
      intro u hu
      simp only [NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq]
      exact and_congr_left fun _ => ih u (List.mem_cons_of_mem _ hu)
  | allT i _ ih | exT i _ ih =>
      intro u hu
      simp only [NNFFormula.freeTermMetas]
      exact ih u hu

/-- **Two formulas of one skeleton whose atoms agree on the bound slots have the same free bound
slots**: a slot of `T` is free in one exactly when it is free in the other. -/
theorem Sim.freeTimeMetas_iff {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : ∀ u ∈ T, u ∈ φ.freeTimeMetas ↔ u ∈ ψ.freeTimeMetas := by
  induction h with
  | tt => exact fun _ _ => Iff.rfl
  | ff => exact fun _ _ => Iff.rfl
  | atom b ha =>
      rename_i E T a a'
      intro u hu
      cases a <;> cases a' <;> simp only [AtomAgree] at ha <;>
        simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false]
      · exact ha.2.2 u hu
      · exact or_congr (ha.1 u hu) (ha.2 u hu)
      · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact or_congr (h1 u hu) (h2 u hu)
        · rw [h1 u hu, h2 u hu]; exact or_comm
  | and _ _ ihl ihr | or _ _ ihl ihr =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas, List.mem_append]
      exact or_congr (ihl u hu) (ihr u hu)
  | allM s x _ ih | exM s x _ ih =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas]
      exact ih u hu
  | allT i _ ih | exT i _ ih =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas, List.mem_filter, decide_eq_true_eq]
      exact and_congr_left fun _ => ih u (List.mem_cons_of_mem _ hu)

/-- **Two formulas of one skeleton whose atoms agree on the bound variables have their binders
occur alike.** -/
theorem Sim.bindersOccur_eq {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : φ.bindersOccur = ψ.bindersOccur := by
  induction h with
  | tt => rfl
  | ff => rfl
  | atom => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp only [NNFFormula.bindersOccur, ihl, ihr]
  | allM s x hb ih | exM s x hb ih =>
      simp only [NNFFormula.bindersOccur, ih]
      congr 1
      exact Bool.eq_iff_iff.mpr (by
        simpa only [List.contains_iff_mem] using hb.freeTermMetas_iff x List.mem_cons_self)
  | allT i hb ih | exT i hb ih =>
      simp only [NNFFormula.bindersOccur, ih]
      congr 1
      exact Bool.eq_iff_iff.mpr (by
        simpa only [List.contains_iff_mem] using hb.freeTimeMetas_iff i List.mem_cons_self)

/-- **A capture-free substitution keeps the binders of a formula occurring.** -/
theorem bindersOccur_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) :
    (φ.subst σ ρ).bindersOccur = φ.bindersOccur :=
  (sim_subst φ (E := []) (T := []) nofun nofun (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) hc).bindersOccur_eq.symm

/-- **A renaming by injective maps keeps the binders of a formula occurring.** -/
theorem bindersOccur_mapVars {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).bindersOccur = φ.bindersOccur
  | .tt | .ff | .atom _ _ => rfl
  | .and l r | .or l r => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg l,
        bindersOccur_mapVars hf hg r]
  | .allM _ x b | .exM _ x b => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg b,
        NNFFormula.freeTermMetas_mapVars hf g b, contains_map hf]
  | .allT i b | .exT i b => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg b,
        NNFFormula.freeTimeMetas_mapVars f hg b, contains_map hg]

/-- **Substitution with the binders renamed apart keeps the binders of a formula occurring.** -/
theorem bindersOccur_substApart (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (φ : NNFFormula Sig) : (φ.substApart σ ρ).bindersOccur = φ.bindersOccur := by
  obtain ⟨f, g, τ, ρ', hf, hg, he, hc, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he, bindersOccur_subst hc, bindersOccur_mapVars hf hg]

/-! ## The residual of an instance -/

theorem bindersOccur_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.bindersOccur = true) →
      (orList ds).bindersOccur = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.bindersOccur, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        bindersOccur_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem bindersOccur_of_mem_disjuncts :
    ∀ (B : NNFFormula Sig), B.bindersOccur = true → ∀ d ∈ B.disjuncts, d.bindersOccur = true
  | .or l r, h, d, hd => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact bindersOccur_of_mem_disjuncts l h.1 d hd
      · exact bindersOccur_of_mem_disjuncts r h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

/-- The body the check peels off a formula whose binders occur has its binders occurring. -/
theorem bindersOccur_peelAllAux : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId), φ.bindersOccur = true → (φ.peelAllAux X0 I0).2.2.bindersOccur = true
  | .allM s x b, X0, I0, h => by
      cases s with
      | msg =>
          simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
          exact bindersOccur_peelAllAux b (x :: X0) I0 h.2
      | fresh | pub => exact h
  | .allT i b, X0, I0, h => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
      exact bindersOccur_peelAllAux b X0 (i :: I0) h.2
  | .tt, _, _, h | .ff, _, _, h | .atom _ _, _, _, h | .and _ _, _, _, h
  | .or _ _, _, _, h | .exM _ _ _, _, _, h | .exT _ _, _, _, h => h

/-- **The residual of an instance of a formula whose binders occur has its binders occurring**:
a disjunction of instances of disjuncts of its body, with their binders renamed apart where one
would capture. -/
theorem instantiateE_bindersOccur {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : φ.bindersOccur = true) : ψ.bindersOccur = true := by
  unfold instantiateE at h
  cases h
  refine bindersOccur_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp]
  rw [← (sim_canonTEqAll [] [] _).bindersOccur_eq, bindersOccur_substApart]
  exact bindersOccur_of_mem_disjuncts _ (bindersOccur_peelAllAux φ [] [] hφ) d₀
    (List.mem_filter.mp hd₀).1

/-! ## The statement that no step lies between two slots -/

/-- **The bound slot of the adjacency statement `kuFact` adds occurs in its body.** -/
theorem adjacent_bindersOK (j p k : TimeMetaId) :
    (Constraint.adjacent j p k : Constraint Sig).bindersOK = true := by
  simp [Constraint.adjacent, Constraint.bindersOK, NNFFormula.bindersOccur,
    NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas]

/-! ## Contexts whose binders occur -/

section

@[simp] theorem Constraint.bindersOK_atom (b : Bool) (a : FormulaAtom Sig) :
    (Constraint.formula (.atom b a)).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).bindersOK = true := by
  unfold Constraint.eqIdx; split <;> rfl

@[simp] theorem Constraint.bindersOK_neIdx (s t : TimeMetaId) :
    (Constraint.neIdx s t : Constraint Sig).bindersOK = true := by
  unfold Constraint.neIdx; split <;> rfl

@[simp] theorem Constraint.bindersOK_ruleAt (R : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    (Constraint.ruleAt R s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_factInState (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.factInState F s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_frPremise (n : Sig.GTermPattern) (s : TimeMetaId) :
    (Constraint.frPremise n s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_premiseAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.premiseAt F s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_conclusionAt (F : GFactPattern Sig) (s : TimeMetaId) :
    (Constraint.conclusionAt F s).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p).bindersOK = true := rfl

@[simp] theorem Constraint.bindersOK_irreducibleAC (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).bindersOK = true := rfl

end

@[simp] theorem bindersIn_nil : BindersIn ([] : Ctx Sig) := nofun

@[simp] theorem bindersIn_cons {c : Constraint Sig} {X : Ctx Sig} :
    BindersIn (c :: X) ↔ c.bindersOK = true ∧ BindersIn X :=
  List.forall_mem_cons

@[simp] theorem bindersIn_append {X Y : Ctx Sig} :
    BindersIn (X ++ Y) ↔ BindersIn X ∧ BindersIn Y :=
  List.forall_mem_append

@[simp] theorem bindersIn_map {α : Type} {f : α → Constraint Sig} {L : List α} :
    BindersIn (L.map f) ↔ ∀ a ∈ L, (f a).bindersOK = true :=
  List.forall_mem_map

theorem bindersIn_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.bindersOK = true) : BindersIn (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem bindersIn_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, BindersIn (f a)) : BindersIn (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem bindersIn_ite {c : Prop} [Decidable c] {A B : Ctx Sig} (hA : BindersIn A)
    (hB : BindersIn B) : BindersIn (if c then A else B) := by
  split <;> assumption

theorem BindersIn.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : BindersIn X) :
    BindersIn (X.filter p) :=
  fun c hc => h c (List.mem_filter.mp hc).1


/-! ## The constraints the reductions add -/

theorem bindersIn_matchedRuleBody (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (off : Nat) (p : TimeMetaId) : BindersIn (matchedRuleBody lr σ off p) := by
  simp [matchedRuleBody]

theorem bindersIn_unifiedEquations (u : Unified Sig) (off : Nat) :
    BindersIn (u.equations off) :=
  bindersIn_filterMap fun e _ c hc => by
    dsimp only at hc
    split at hc
    · cases hc
    · cases hc; rfl

theorem bindersIn_unifiedRuleBody (lr : GLawfulProtocolRule Sig) (u : Unified Sig) (off : Nat)
    (p : TimeMetaId) : BindersIn (unifiedRuleBody lr u off p) :=
  bindersIn_append.mpr ⟨bindersIn_matchedRuleBody _ _ _ _,
    bindersIn_unifiedEquations _ _⟩

theorem bindersIn_exploitPremises (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (n : Node Sig) (s : TimeMetaId) (base : Nat) :
    BindersIn (exploitPremises registry n s base) := by
  refine bindersIn_flatMap fun ⟨P, l⟩ _ => ?_
  cases P <;> simp only [exploitAt] <;>
    first | (refine bindersIn_ite ?_ ?_ <;> simp [nodeBody]) | simp

theorem bindersIn_withExploit (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {body : Ctx Sig} (h : BindersIn body) (base : Nat) :
    BindersIn (withExploit registry body base) := by
  unfold withExploit
  split
  · exact bindersIn_append.mpr ⟨h, bindersIn_exploitPremises _ _ _ _⟩
  · exact h

theorem bindersIn_stepRecord (lr : GLawfulProtocolRule Sig)
    (σ : TermMetaId → Sig.GTermPattern) (d : TimeMetaId) : BindersIn (stepRecord lr σ d) := by
  simp [stepRecord]

theorem bindersIn_kuImplicitAdded (c : Nat) (j : TimeMetaId) :
    ∀ (k : Nat) (as : List Sig.GTermPattern), BindersIn (kuImplicitAdded c j k as)
  | _, [] => bindersIn_nil
  | k, _ :: as => by
      simp only [kuImplicitAdded, bindersIn_cons, Constraint.bindersOK_observed,
        Constraint.bindersOK_ltIdx, true_and]
      exact bindersIn_kuImplicitAdded c j (k + 1) as

theorem bindersIn_coerceAtSlot (registry : GRuleRegistry Sig)
    (heads : List (Sig.FunSym × Nat)) (t : Sig.GTermPattern) (j : TimeMetaId) :
    BindersIn (coerceAtSlot registry heads t j) := by
  unfold coerceAtSlot
  split <;> simp

theorem bindersIn_materializeFrom (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      BindersIn (FactSourceCase.materializeFrom q k Fs)
  | _, [] => bindersIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeFrom, bindersIn_cons,
        Constraint.bindersOK_factInState, Constraint.bindersOK_ltIdx, true_and]
      exact bindersIn_materializeFrom q (k + 1) Fs

theorem bindersIn_materializeConcluded (q : TimeMetaId) :
    ∀ (k : Nat) (Fs : List (GFactPattern Sig)),
      BindersIn (FactSourceCase.materializeConcluded q k Fs)
  | _, [] => bindersIn_nil
  | k, _ :: Fs => by
      simp only [FactSourceCase.materializeConcluded, bindersIn_cons,
        Constraint.bindersOK_conclusionAt, Constraint.bindersOK_ltIdx, true_and]
      exact bindersIn_materializeConcluded q (k + 1) Fs

/-- **A source case adds no formula with a binder**: what it adds are facts in a state, recorded
conclusions, equations and the node of the step that builds its fact. -/
theorem bindersIn_added (sc : FactSourceCase Sig)
    (q : TimeMetaId) (k : Nat) : BindersIn (sc.added q k) := by
  simp only [FactSourceCase.added, bindersIn_append, bindersIn_map,
    Constraint.bindersOK_eqTerm, implies_true, true_and]
  refine ⟨⟨bindersIn_materializeFrom _ _ _, bindersIn_materializeConcluded _ _ _⟩, ?_⟩
  cases sc.built with
  | none => exact bindersIn_nil
  | some n => simp [FactSourceCase.materializeBuilt, nodeBody]

/-- **A source case, as the checker adds it** (`FactSourceCase.checked`): its materialization
(`bindersIn_added`), and the exploitation of its building step's premises. -/
theorem bindersIn_checked (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (sc : FactSourceCase Sig) (q : TimeMetaId) (k : Nat) : BindersIn (sc.checked registry q k) :=
  FactSourceCase.forall_checked registry (bindersIn_added sc q k) fun s nd _ =>
    bindersIn_exploitPremises registry nd s _

/-! ## Each reduction keeps the binders occurring -/

/-- **Every case puts constraints in front of the context, each a formula whose binders occur or
no formula.** -/
def AddsBinders (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, ∃ X, c.2 = X ++ ctx ∧ BindersIn X

theorem AddsBinders.case {ctx X : Ctx Sig} {next : Supply} (h : BindersIn X) :
    AddsBinders ctx [next.case X ctx] := fun c hc => by
  rw [List.mem_singleton.mp hc]
  exact ⟨X, rfl, h⟩

theorem AddsBinders.nil {ctx : Ctx Sig} : AddsBinders ctx [] := nofun

theorem AddsBinders.append {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : AddsBinders ctx A) (hB : AddsBinders ctx B) :
    AddsBinders ctx (A ++ B) := fun c hc =>
  (List.mem_append.mp hc).elim (hA c) (hB c)

/-- **Every binder of every case of a reduction occurs in its body.** -/
def CasesBinders (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, BindersIn c.2

theorem AddsBinders.cases {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    (h : AddsBinders ctx cases) (hctx : BindersIn ctx) : CasesBinders cases :=
  fun c hc => by
    obtain ⟨X, hX, hnd⟩ := h c hc
    rw [hX]
    exact bindersIn_append.mpr ⟨hnd, hctx⟩

section Checkers

variable (registry : GRuleRegistry Sig) {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem copyWith_bindersOK {a b : TermMetaId} {c d : Constraint Sig}
    (h : copyWith a b c = some d) : d.bindersOK = true := by
  unfold copyWith at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem copyAssigned_bindersOK {A : List (TermMetaId × TermMetaId)} {c d : Constraint Sig}
    (h : copyAssigned A c = some d) : d.bindersOK = true := by
  unfold copyAssigned at h
  split at h <;> (try split at h) <;> first | (cases h; rfl) | cases h

theorem actionOriginBranches_binders [RegistryEvidence registry] (A : GActionPattern Sig)
    (slot : TimeMetaId) :
    AddsBinders ctx (actionOriginBranches registry next ctx A slot) := fun c hc => by
  simp only [actionOriginBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ap, -, hap⟩ := hc
  split at hap
  · cases hap
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hap
    exact ⟨_, rfl, bindersIn_withExploit _ (bindersIn_unifiedRuleBody _ _ _ _) _⟩

theorem nodeActionBranches_binders (n : Node Sig) (A : GActionPattern Sig) :
    AddsBinders ctx (nodeActionBranches registry next ctx n A) := fun c hc => by
  simp only [nodeActionBranches, List.mem_filterMap] at hc
  obtain ⟨a, -, ha⟩ := hc
  split at ha
  · cases ha
  · obtain ⟨eqs, -, rfl⟩ := Option.map_eq_some_iff.mp ha
    exact ⟨_, rfl, by simp⟩

theorem producerBranches_binders [RegistryEvidence registry]
    (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsBinders ctx (producerBranches registry refs next ctx F slot) := fun c hc => by
  simp only [producerBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, fp, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, bindersIn_cons.mpr
        ⟨rfl, bindersIn_withExploit _ (bindersIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem solvePremiseBranches_binders [RegistryEvidence registry] (P : GFactPattern Sig)
    (t : TimeMetaId) (l : Nat) :
    AddsBinders ctx (solvePremiseBranches registry next ctx P t l) := fun c hc => by
  simp only [solvePremiseBranches, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨lr, -, ⟨fp, k⟩, -, hfp⟩ := hc
  split at hfp
  · cases hfp
  · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp hfp
    exact ⟨_, rfl, bindersIn_cons.mpr
        ⟨rfl, bindersIn_withExploit _ (bindersIn_unifiedRuleBody _ _ _ _)
      _⟩⟩

theorem producerCases_binders [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    (F : GFactPattern Sig) (slot : TimeMetaId) :
    AddsBinders ctx (producerCases registry refs next ctx F slot) := by
  unfold producerCases
  split
  · split
    · intro c hc
      simp only [refinedSourceBranches, List.mem_map] at hc
      obtain ⟨sc, -, rfl⟩ := hc
      exact ⟨_, rfl, bindersIn_checked registry _ _ _⟩
    · exact producerBranches_binders registry refs F slot
  · exact producerBranches_binders registry refs F slot

theorem freshUnique_binders [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) : AddsBinders ctx cases := by
  unfold checkFreshUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem splitEq_binders {a b : TermMetaId}
    (h : checkSplitEqReduction next ctx a b = some cases) : AddsBinders ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, rfl, bindersIn_cons.mpr
        ⟨rfl, bindersIn_filterMap fun _ _ _ hd => copyWith_bindersOK hd⟩⟩
    · exact ⟨_, rfl, by simp⟩

theorem consumerCollide_binders [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)}
    {off : Nat} (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    AddsBinders ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem splitAtoms_binders {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) : AddsBinders ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · obtain ⟨As, -, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, -, rfl⟩ := List.mem_map.mp hc
    refine ⟨_, rfl, ?_⟩
    simp only [bindersIn_append]
    refine ⟨⟨by simp, bindersIn_filterMap fun _ _ _ hd => copyAssigned_bindersOK hd⟩,
      bindersIn_flatMap fun _ _ => by simp⟩
  · cases h

theorem instantiate_binders (hctx : BindersIn ctx) {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    AddsBinders ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hφ
    have hφc : φ.bindersOccur = true := hctx _ (List.contains_iff_mem.mp hφ)
    dsimp only at h
    split at h
    · cases h; exact AddsBinders.nil
    · rename_i ψ _ hψ
      cases h
      exact AddsBinders.case (bindersIn_cons.mpr
        ⟨instantiateE_bindersOccur hψ hφc, bindersIn_nil⟩)
    · cases h
  · cases h

theorem openExistsMsg_binders (hctx : BindersIn ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg next ctx φ = some cases) : AddsBinders ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hφ
    have hφc : φ.bindersOccur = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i srt x body
      dsimp only at h
      split at h
      · rename_i hcf
        cases h
        refine AddsBinders.case (bindersIn_cons.mpr ⟨?_, ?_⟩)
        · show (body.subst _ _).bindersOccur = true
          rw [bindersOccur_subst hcf]
          simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hφc
          exact hφc.2
        · unfold sortConditions
          split <;> simp
      · cases h
    · cases h
  · cases h

theorem kuLog_binders [RegistryEvidence registry] {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : checkKuLogReduction registry next ctx t s = some cases) : AddsBinders ctx cases := by
  unfold checkKuLogReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem kuFact_binders [RegistryEvidence registry] {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuFactReduction registry next ctx t j = some cases) : AddsBinders ctx cases := by
  unfold checkKuFactReduction at h
  split at h
  · cases h
    refine AddsBinders.case (by
      simp only [bindersIn_cons, bindersIn_nil, and_true, Constraint.bindersOK_factInState,
        Constraint.bindersOK_ltIdx, true_and]
      exact adjacent_bindersOK _ _ _)
  · cases h

theorem producer_binders [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig}
    (h : checkProducerReduction registry refs next ctx F = some cases) : AddsBinders ctx cases := by
  unfold checkProducerReduction at h
  split at h
  · cases h
    exact producerCases_binders registry refs F _
  · cases h

theorem producerAt_binders [RegistryEvidence registry] (refs : List (SourceRefinement registry))
    {F : GFactPattern Sig} {slot : TimeMetaId}
    (h : checkProducerAtReduction registry refs next ctx F slot = some cases) :
    AddsBinders ctx cases := by
  unfold checkProducerAtReduction at h
  split at h
  · cases h
    exact producerCases_binders registry refs F _
  · cases h

theorem openExistsAction_binders {φ : NNFFormula Sig}
    (h : checkOpenExistsAction next ctx φ = some cases) : AddsBinders ctx cases := by
  unfold checkOpenExistsAction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem decomposeFormula_binders (hctx : BindersIn ctx) {φ : NNFFormula Sig}
    (h : checkDecomposeFormula next ctx φ = some cases) : AddsBinders ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.bindersOccur = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i l r
      cases h
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hφc
      exact AddsBinders.case (X := [.formula l, .formula r]) (by
        simp only [bindersIn_cons, bindersIn_nil, and_true]; exact hφc)
    · rename_i l r
      cases h
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hφc
      exact AddsBinders.append
        (AddsBinders.case (X := [.formula l]) (bindersIn_cons.mpr ⟨hφc.1, bindersIn_nil⟩))
        (AddsBinders.case (X := [.formula r]) (bindersIn_cons.mpr ⟨hφc.2, bindersIn_nil⟩))
    · cases h
  · cases h

theorem rewriteObserved_binders {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction next ctx A src dst = some cases) :
    AddsBinders ctx cases := by
  unfold checkRewriteObservedReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem rewriteFact_binders {F : GFactPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteFactReduction next ctx F src dst = some cases) : AddsBinders ctx cases := by
  unfold checkRewriteFactReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem decomposeTermEq_binders {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    AddsBinders ctx cases := by
  unfold checkDecomposeTermEqReduction decomposeResolved at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem openExistsFormula_binders (hctx : BindersIn ctx) {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula next ctx φ = some cases) : AddsBinders ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hφ
    have hφc : φ.bindersOccur = true := hctx _ (List.contains_iff_mem.mp hφ)
    split at h
    · rename_i bound body
      split at h
      · cases h
        exact AddsBinders.case (bindersIn_map.mpr fun _ _ => rfl)
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · rename_i hcf
          cases h
          refine AddsBinders.case (bindersIn_cons.mpr ⟨?_, bindersIn_nil⟩)
          show (body.subst _ _).bindersOccur = true
          rw [bindersOccur_subst hcf]
          simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at hφc
          exact hφc.2
        · cases h
    · cases h
  · cases h

theorem chainUnique_binders [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    AddsBinders ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem nodeEq_binders {s t : TimeMetaId}
    (h : checkNodeEqReduction next ctx s t = some cases) : AddsBinders ctx cases := by
  unfold checkNodeEqReduction nodeEqBranches at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsBinders.case (by simp)
  · exact AddsBinders.nil

theorem solvePremise_binders [RegistryEvidence registry] {t : TimeMetaId} {l : Nat}
    (h : checkSolvePremiseReduction registry next ctx t l = some cases) :
    AddsBinders ctx cases := by
  unfold checkSolvePremiseReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact AddsBinders.case (bindersIn_append.mpr ⟨bindersIn_stepRecord _ _ _, by simp⟩)
  · exact solvePremiseBranches_binders registry _ _ _

theorem edgeUnique_binders {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction next ctx e₁ e₂ = some cases) : AddsBinders ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals first | exact AddsBinders.nil | exact AddsBinders.case (by simp)

theorem solveAction_binders [RegistryEvidence registry] {s : TimeMetaId} {A : GActionPattern Sig}
    (h : checkSolveActionReduction registry next ctx s A = some cases) : AddsBinders ctx cases := by
  unfold checkSolveActionReduction at h
  repeat' split at h
  all_goals (try cases h)
  · exact nodeActionBranches_binders registry _ _
  · exact actionOriginBranches_binders registry _ _

theorem splitNotBefore_binders {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction next ctx i j = some cases) : AddsBinders ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  split at h
  · cases h
    exact AddsBinders.append (AddsBinders.case (by simp)) (AddsBinders.case (by simp))
  · cases h

theorem chainStep_binders [RegistryEvidence registry] {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat}
    (h : checkChainStepAtReduction registry next ctx s k t l = some cases) :
    AddsBinders ctx cases := by
  unfold checkChainStepAtReduction at h
  repeat' split at h
  all_goals (try cases h)
  unfold chainStepAtBranches
  refine AddsBinders.append ?_ ?_
  · split
    · exact AddsBinders.case (by simp)
    · exact AddsBinders.nil
  · intro c hc
    obtain ⟨lr, -, hlr⟩ := List.mem_flatMap.mp hc
    split at hlr
    · obtain ⟨⟨P, kd⟩, -, hP⟩ := List.mem_filterMap.mp hlr
      dsimp only at hP
      split at hP
      · split at hP
        · cases hP
        · obtain ⟨found, -, rfl⟩ := Option.map_eq_some_iff.mp hP
          refine ⟨_, rfl, bindersIn_cons.mpr ⟨rfl, bindersIn_append.mpr ⟨bindersIn_append.mpr
            ⟨bindersIn_withExploit _ (bindersIn_stepRecord _ _ _) _,
              bindersIn_unifiedEquations _ _⟩, by simp⟩⟩⟩
      · cases hP
    · cases hlr

theorem irreducibleEq_binders {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    AddsBinders ctx cases := by
  unfold checkIrreducibleEqReduction at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by simp)

theorem kuImplicit_binders {transparent : List (Sig.FunSym × Nat)} {t : Sig.GTermPattern}
    {j : TimeMetaId}
    (h : checkKuImplicitReduction registry transparent next ctx t j = some cases) :
    AddsBinders ctx cases := by
  unfold checkKuImplicitReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (bindersIn_kuImplicitAdded _ _ _ _)

theorem kuUnion_binders {unions : List Sig.FunSym} {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : checkKuUnionReduction registry unions next ctx t j = some cases) :
    AddsBinders ctx cases := by
  unfold checkKuUnionReduction at h
  repeat' split at h
  all_goals (try cases h)
  all_goals exact AddsBinders.case (bindersIn_kuImplicitAdded _ _ _ _)

theorem kuUnique_binders {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKuUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsBinders ctx cases := by
  unfold checkKuUniqueReduction at h
  split at h
  · cases h
    exact AddsBinders.case (by simp)
  · cases h

theorem kdUnique_binders {enabled : Bool} {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdUniqueReduction registry enabled next ctx t i j = some cases) :
    AddsBinders ctx cases := by
  unfold checkKdUniqueReduction at h
  split at h
  · cases h
    exact AddsBinders.case (by simp)
  · cases h

theorem kdBeforeKu_binders {enabled : Bool} {heads : List (Sig.FunSym × Nat)}
    {t : Sig.GTermPattern} {i j : TimeMetaId}
    (h : checkKdBeforeKuReduction registry enabled heads next ctx t i j = some cases) :
    AddsBinders ctx cases := by
  unfold checkKdBeforeKuReduction kdBeforeKuAfter at h
  repeat' (first | split at h | dsimp only at h)
  all_goals (try cases h)
  all_goals exact AddsBinders.case (by
    first
    | exact bindersIn_coerceAtSlot _ _ _ _
    | exact bindersIn_cons.mpr ⟨by simp, bindersIn_coerceAtSlot _ _ _ _⟩)


theorem substitute_binders {x : TermMetaId} {t : Sig.GTermPattern} (hctx : BindersIn ctx)
    (h : checkSubstituteReduction registry next ctx x t = some cases) : CasesBinders cases := by
  have hY : BindersIn (ctx.map (Constraint.substitute registry.theory x t)) := by
    refine bindersIn_map.mpr fun c hc => ?_
    have := hctx c hc
    cases c with
    | formula φ =>
        simp only [Constraint.substitute, Constraint.bindersOK, substFormula]
        split
        · exact this
        · split
          · rename_i hcf
            rw [bindersOccur_subst hcf]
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
    exact bindersIn_append.mpr ⟨by simp, hY⟩

theorem solveFor_binders {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hctx : BindersIn ctx) (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesBinders cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    intro c hc
    rw [List.mem_singleton.mp hc]
    exact bindersIn_append.mpr ⟨by simp, hctx.filter _⟩
  · cases h

theorem normalize_binders (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hctx : BindersIn ctx) {p q : Sig.GTermPattern}
    (hpq : (Reduction.normalize p q).dataConstructorOnly = true)
    (h : checkNormalizeReduction registry next ctx p q = some cases) : CasesBinders cases := by
  unfold checkNormalizeReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    intro c hc'
    rw [List.mem_singleton.mp hc']
    refine bindersIn_map.mpr fun d hd => ?_
    have hg := hctx d hd
    cases d with
    | formula φ =>
        show (replaceFormula p q φ).bindersOccur = true
        cases hp : p.constructorOnly
        · rw [replaceFormula_of_constructorOnly hp φ (hnd _ hd)]
          exact hg
        · have hq : q.constructorOnly = true := by
            simpa [Reduction.dataConstructorOnly, hp] using hpq
          rw [← (sim_replaceFormula (metas_iff_of_openEq hT hp hq hc.2) [] []
            φ).bindersOccur_eq]
          exact hg
    | termCondition c => cases c <;> rfl
    | _ => rfl
  · cases h

end Checkers

/-- **The binders of the leaves of a source table occur in their bodies.**  The empty table's
do. -/
def TableBinders (table : List (SourceEntry Sig)) : Prop :=
  ∀ e ∈ table, ∀ leaf ∈ e.cases, BindersIn leaf

theorem tableSolveActionCases?_binders (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {next : Supply} {ctx : Ctx Sig} {cases : List (Supply × Ctx Sig)}
    {table : List (SourceEntry Sig)} (ht : TableBinders table) {s : TimeMetaId}
    {A : GActionPattern Sig} (h : tableSolveActionCases? registry table next ctx s A = some cases) :
    AddsBinders ctx cases := by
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
      refine ⟨_, rfl, BindersIn.filter _ (bindersIn_map.mpr fun d hd => ?_)⟩
      have hg := ht e he leaf hleaf d hd
      have hs := List.all_eq_true.mp (List.all_eq_true.mp hsafe leaf hleaf) d hd
      cases d with
      | formula φ =>
          show (φ.subst _ _).bindersOccur = true
          rw [bindersOccur_subst hs]
          exact hg
      | _ => rfl
    · cases hu
  · cases h

/-! ## Every reduction keeps the binders occurring -/

/-- **Every case of a reduction whose data apply no destructor has its binders occurring**, from a
context that has them occurring and applies no destructor, over a structural carrier without a
table of variants. -/
theorem checkReductionFrom_binders (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig}
    {cases : List (Supply × Ctx Sig)} (hnd : NoDestructor ctx) (hctx : BindersIn ctx)
    (hr : r.dataConstructorOnly = true)
    (h : checkReductionFrom registry refs next ctx r = some cases) : CasesBinders cases := by
  cases r with
  | producer F => exact (producer_binders registry refs h).cases hctx
  | producerAt F slot => exact (producerAt_binders registry refs h).cases hctx
  | substitute x t => exact substitute_binders registry hctx h
  | solveFor l r x t => exact solveFor_binders registry hctx h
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
  | normalize p q => exact normalize_binders registry hT hnd hctx hr h
  | kuImplicit _ _ | kuUnique _ _ _ | kdUnique _ _ _ | kdBeforeKu _ _ _
  | constructionNormal _ => cases h
  | freshUnique n => exact (freshUnique_binders registry h).cases hctx
  | openExistsAction φ => exact (openExistsAction_binders h).cases hctx
  | decomposeFormula φ => exact (decomposeFormula_binders hctx h).cases hctx
  | rewriteObserved A src dst => exact (rewriteObserved_binders h).cases hctx
  | rewriteFact F src dst => exact (rewriteFact_binders h).cases hctx
  | decomposeTermEq l r => exact (decomposeTermEq_binders registry h).cases hctx
  | openExistsFormula φ => exact (openExistsFormula_binders hctx h).cases hctx
  | chainUnique A n chain off => exact (chainUnique_binders registry h).cases hctx
  | splitEq a b => exact (splitEq_binders h).cases hctx
  | consumerCollide n chain off => exact (consumerCollide_binders registry h).cases hctx
  | splitAtoms l r => exact (splitAtoms_binders registry h).cases hctx
  | instantiate φ σ ρ => exact (instantiate_binders registry hctx h).cases hctx
  | openExistsMsg φ => exact (openExistsMsg_binders hctx h).cases hctx
  | kuLog t s => exact (kuLog_binders registry h).cases hctx
  | kuFact t j => exact (kuFact_binders registry h).cases hctx
  | splitNotBefore i j => exact (splitNotBefore_binders h).cases hctx
  | nodeEq s t => exact (nodeEq_binders h).cases hctx
  | solvePremise t l => exact (solvePremise_binders registry h).cases hctx
  | edgeUnique e₁ e₂ => exact (edgeUnique_binders h).cases hctx
  | solveAction s A => exact (solveAction_binders registry h).cases hctx
  | irreducibleEq l r p q => exact (irreducibleEq_binders registry h).cases hctx
  | chainStep s k t l => exact (chainStep_binders registry h).cases hctx

/-- **Every case of a reduction over the traces the criteria keep has its binders occurring**,
with the conditions of `checkReductionFrom_binders`, where the source table's leaves have. -/
theorem checkReductionFromR_binders (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (refs : List (SourceRefinement registry)) (D : CriteriaData Sig) (ht : TableBinders D.table)
    {next : Supply} {ctx : Ctx Sig} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
    (hnd : NoDestructor ctx) (hctx : BindersIn ctx) (hr : r.dataConstructorOnly = true)
    (h : checkReductionFromR registry refs D next ctx r = some cases) :
    CasesBinders cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact (kuUnion_binders registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (kuImplicit_binders registry hi).cases hctx
  | kuUnique t i j => exact (kuUnique_binders registry h).cases hctx
  | kdUnique t i j => exact (kdUnique_binders registry h).cases hctx
  | kdBeforeKu t i j => exact (kdBeforeKu_binders registry h).cases hctx
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact (solveAction_binders registry h).cases hctx
      | some x =>
          rw [hi] at h
          cases h
          exact (tableSolveActionCases?_binders registry ht hi).cases hctx
  | _ =>
      simp only [checkReductionFromR] at h
      exact checkReductionFrom_binders registry hT hv refs hnd hctx hr h

/-! ## The reductions that keep the context -/

/-- **The reduction rewrites the context**: the substitution of a definition, the solution of an
equation in a group, or the rewriting of a term into its normal form.  The case of any other
reduction is the context with constraints in front (`checkReductionFromR_adds`). -/
def _root_.Tamalean.Core.Refutation.Reduction.rewritesCtx : Reduction Sig → Bool
  | .substitute _ _ | .solveFor _ _ _ _ | .normalize _ _ => true
  | _ => false

/-- **Every case of a reduction that does not rewrite the context is the context with
constraints in front**, each a formula whose binders occur or no formula, from a context whose
binders occur, over a carrier without a table of variants, where the source table's leaves have
their binders occurring. -/
theorem checkReductionFromR_adds (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (hv : registry.theory.variants = []) (refs : List (SourceRefinement registry))
    (D : CriteriaData Sig) (ht : TableBinders D.table) {next : Supply} {ctx : Ctx Sig}
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hctx : BindersIn ctx)
    (hr : r.rewritesCtx = false) (h : checkReductionFromR registry refs D next ctx r = some cases) :
    AddsBinders ctx cases := by
  cases r with
  | kuImplicit t j =>
      simp only [checkReductionFromR] at h
      cases hi : checkKuImplicitReduction registry D.transparent next ctx t j with
      | none =>
          rw [hi] at h
          exact kuUnion_binders registry h
      | some x =>
          rw [hi] at h
          cases h
          exact kuImplicit_binders registry hi
  | kuUnique t i j => exact kuUnique_binders registry h
  | kdUnique t i j => exact kdUnique_binders registry h
  | kdBeforeKu t i j => exact kdBeforeKu_binders registry h
  | constructionNormal s => exact absurd hv (checkConstructionNormalReduction_eq_some h).1
  | solveAction s A =>
      simp only [checkReductionFromR] at h
      cases hi : tableSolveActionCases? registry D.table next ctx s A with
      | none =>
          rw [hi] at h
          exact solveAction_binders registry h
      | some x =>
          rw [hi] at h
          cases h
          exact tableSolveActionCases?_binders registry ht hi
  | substitute _ _ | solveFor _ _ _ _ | normalize _ _ => cases hr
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
  | producer F => exact producer_binders registry refs h
  | producerAt F slot => exact producerAt_binders registry refs h
  | freshUnique n => exact freshUnique_binders registry h
  | openExistsAction φ => exact openExistsAction_binders h
  | decomposeFormula φ => exact decomposeFormula_binders hctx h
  | rewriteObserved A src dst => exact rewriteObserved_binders h
  | rewriteFact F src dst => exact rewriteFact_binders h
  | decomposeTermEq l r => exact decomposeTermEq_binders registry h
  | openExistsFormula φ => exact openExistsFormula_binders hctx h
  | chainUnique A n chain off => exact chainUnique_binders registry h
  | splitEq a b => exact splitEq_binders h
  | consumerCollide n chain off => exact consumerCollide_binders registry h
  | splitAtoms l r => exact splitAtoms_binders registry h
  | instantiate φ σ ρ => exact instantiate_binders registry hctx h
  | openExistsMsg φ => exact openExistsMsg_binders hctx h
  | kuLog t s => exact kuLog_binders registry h
  | kuFact t j => exact kuFact_binders registry h
  | splitNotBefore i j => exact splitNotBefore_binders h
  | nodeEq s t => exact nodeEq_binders h
  | solvePremise t l => exact solvePremise_binders registry h
  | edgeUnique e₁ e₂ => exact edgeUnique_binders h
  | irreducibleEq l r p q => exact irreducibleEq_binders registry h
  | chainStep s k t l => exact chainStep_binders registry h

/-! ## The contexts the checker reaches -/

/-- **Every binder of a context the checker reaches occurs in its body**, over a structural
carrier without a table of variants, from a seed whose binders occur and a source table whose
leaves' binders occur, given that no context the checker reaches applies a destructor
(`Reached.noDestructor`). -/
theorem Reached.bindersOccur {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig}
    {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hseed : ctx₀.bindersOccurB = true) (hD : GraphTable D table)
    (ht : TableBinders table)
    (hnd : ∀ ctx, Reached registry refs D ctx₀ ctx → NoDestructor ctx)
    (h : Reached registry refs D ctx₀ ctx) : BindersIn ctx := by
  induction h with
  | seed => exact bindersIn_iff.mpr hseed
  | step hr hd _ _ _ hcs hc ih =>
      rw [hD.checkReductionFromG_eq] at hcs
      exact checkReductionFromR_binders registry hT hv refs
        (D.withTable table) ht (hnd _ hr) ih hd hcs _ hc

end Tamalean.Core.Refutation.Search
