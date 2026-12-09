module

public import Tamalean.Core.Search.SearchMetas
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Proof.Checker.InstantiateSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Search.SearchConcrete
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Proof.Checker.NodeEqSound
import Tamalean.Core.Proof.Constraints.AtomPartitionSound
import Tamalean.Core.Proof.Checker.SubstituteSound
import Tamalean.Core.Proof.Checker.SubstituteSlotSound
import Tamalean.Core.Search.Invariant.SplitRecordsKept
import Tamalean.Core.Proof.Checker.DefVariantsSound

/-!
# The names a checked case brings in

A case of a reduction takes its new names from the supply of its context, from the supply up
(`Supply.case`): a metavariable that a case has free and that is below the supply is one its
context has free (`CaseFrom`, with the case's supply at least the context's), where the
reduction's data mention only metavariables the context has free and an instance binds every
binder of its universal (`Reduction.NamesFrom`).  This file shows it for the reductions that add
parts of the context's formulas and their instances, equations and orderings read off the
context, the identifications of its atoms, and for the substitution of a term and of a slot;
`CaseNamesSteps.lean` for the steps of rules, the chains, the splits by variants and the
reductions over the traces the criteria keep.

The one place where a case could bring in a name below the supply is a reduction's data, which
the checker does not always read from the context: the two names `splitEq` equates, the bindings
of an instance and its binders (an unbound binder stays where it is, `instSubst`), the variable a
group equation is solved for, and the terms of a split by variants.  The search supplies such data
from the context (`SearchMetas.lean`).
-/
public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Free names below the supply -/

/-- **Every metavariable below the supply that the constraints `X` have free is one the context
`ctx` has free.** -/
@[expose] def FreeBelow (next : Supply) (ctx X : Ctx Sig) : Prop :=
  ∀ c ∈ X, ∀ m ∈ c.freeMetas, m.val < next.term → CtxFree ctx m

/-- **A case that brings in no name below its context's supply that the context lacks**: its
supply is at least the context's, and every metavariable below the context's supply that the
case has free the context has free. -/
@[expose] def CaseFrom (next : Supply) (ctx : Ctx Sig) (c : Supply × Ctx Sig) : Prop :=
  next.term ≤ c.1.term ∧ FreeBelow next ctx c.2

theorem FreeBelow.nil {next : Supply} {ctx : Ctx Sig} : FreeBelow next ctx [] := nofun

theorem FreeBelow.cons {next : Supply} {ctx X : Ctx Sig} {c : Constraint Sig}
    (hc : ∀ m ∈ c.freeMetas, m.val < next.term → CtxFree ctx m) (hX : FreeBelow next ctx X) :
    FreeBelow next ctx (c :: X) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc
  · exact hX d hd

theorem FreeBelow.append {next : Supply} {ctx X Y : Ctx Sig} (hX : FreeBelow next ctx X)
    (hY : FreeBelow next ctx Y) : FreeBelow next ctx (X ++ Y) := fun c hc =>
  (List.mem_append.mp hc).elim (hX c) (hY c)

theorem FreeBelow.of_subset {next : Supply} {ctx X : Ctx Sig} (h : ∀ c ∈ X, c ∈ ctx) :
    FreeBelow next ctx X := fun c hc _ hm _ => ⟨c, h c hc, hm⟩

theorem FreeBelow.of_forall {next : Supply} {ctx X : Ctx Sig}
    (h : ∀ c ∈ X, ∀ m ∈ c.freeMetas, CtxFree ctx m) : FreeBelow next ctx X :=
  fun c hc m hm _ => h c hc m hm

theorem FreeBelow.single {next : Supply} {ctx : Ctx Sig} {c : Constraint Sig}
    (hc : ∀ m ∈ c.freeMetas, m.val < next.term → CtxFree ctx m) : FreeBelow next ctx [c] :=
  FreeBelow.nil.cons hc

/-! ## Free metavariables in normal form -/

/-- **A free metavariable of a formula in normal form is one of the formula.** -/
theorem _root_.Tamalean.Core.NNFFormula.mem_freeTermMetas_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) {m : TermMetaId},
      m ∈ (φ.toNormal T bound).freeTermMetas → m ∈ φ.freeTermMetas
  | .tt, _, _, h => h
  | .ff, _, _, h => h
  | .atom true a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .atom false a, bound, _, h => a.mem_termMetas_toNormal T bound h
  | .and l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_freeTermMetas_toNormal T bound) (r.mem_freeTermMetas_toNormal T bound)
  | .or l r, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      exact h.imp (l.mem_freeTermMetas_toNormal T bound) (r.mem_freeTermMetas_toNormal T bound)
  | .allM _ x b, bound, _, h | .exM _ x b, bound, _, h => by
      simp only [NNFFormula.toNormal, NNFFormula.freeTermMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      exact ⟨b.mem_freeTermMetas_toNormal T (x :: bound) h.1, h.2⟩
  | .allT _ b, bound, _, h | .exT _ b, bound, _, h =>
      b.mem_freeTermMetas_toNormal T bound h

/-- A constraint that is no formula, in normal form, has free every metavariable it has. -/
theorem freeMetas_toNormal_of_not_formula (T : GTheory Sig) {c : Constraint Sig}
    (hf : ∀ φ, c ≠ .formula φ) (hs : ∀ φ, c ≠ .solved φ) :
    (c.toNormal T).freeMetas = (c.toNormal T).termMetas := by
  unfold Constraint.toNormal
  split
  · cases c <;> first | exact absurd rfl (hf _) | exact absurd rfl (hs _) | rfl
  · cases c <;> first | exact absurd rfl (hf _) | exact absurd rfl (hs _) | rfl

/-- **A free metavariable of a constraint in normal form is one of the constraint.** -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.mem_freeMetas_toNormal
    (T : GTheory Sig) {c : Constraint Sig} {m : TermMetaId} (h : m ∈ (c.toNormal T).freeMetas) :
    m ∈ c.freeMetas := by
  cases c with
  | formula φ | solved φ =>
      unfold Constraint.toNormal at h
      split at h
      · exact h
      · exact φ.mem_freeTermMetas_toNormal T [] h
  | _ =>
      rw [freeMetas_toNormal_of_not_formula T (fun _ h => by cases h) (fun _ h => by cases h)]
        at h
      exact Constraint.mem_termMetas_toNormal T h

theorem FreeBelow.toNormal {next : Supply} {ctx X : Ctx Sig} (T : GTheory Sig)
    (h : FreeBelow next ctx X) : FreeBelow next ctx (X.map (Constraint.toNormal T)) := by
  intro c hc m hm hlt
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact h c₀ hc₀ m (Constraint.mem_freeMetas_toNormal T hm) hlt

/-- **A case that adds constraints with no name below the supply that the context lacks brings in
none**: the supply is raised, and the constraints are put in normal form, which names no
metavariable they do not (`Constraint.mem_freeMetas_toNormal`). -/
theorem CaseFrom.case {next : Supply} {ctx X : Ctx Sig} (T : GTheory Sig)
    (h : FreeBelow next ctx X) : CaseFrom next ctx (next.case T X ctx) :=
  ⟨Nat.le_max_left _ _, (h.toNormal T).append (FreeBelow.of_subset fun _ hc => hc)⟩

/-- **A case that adds constraints in front of part of its context brings in no name below the
supply that the context lacks**, where the constraints bring in none. -/
theorem CaseFrom.caseFilter {next : Supply} {ctx X : Ctx Sig} (T : GTheory Sig)
    (keep : Constraint Sig → Bool) (h : FreeBelow next ctx X) :
    CaseFrom next ctx (next.case T X (ctx.filter keep)) :=
  ⟨Nat.le_max_left _ _, (h.toNormal T).append
    (FreeBelow.of_subset fun _ hc => (List.mem_filter.mp hc).1)⟩

/-! ## The free metavariables of the constraints a case adds -/

@[simp] theorem freeMetas_eqTerm (a b : Sig.GTermPattern) :
    (Constraint.eqTerm a b).freeMetas = a.metas ++ b.metas := by
  simp [Constraint.eqTerm, Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
    TraceFormula.termMetas]

@[simp] theorem freeMetas_neqTerm (a b : Sig.GTermPattern) :
    (Constraint.formula (.atom false (.mEq a b)) : Constraint Sig).freeMetas =
      a.metas ++ b.metas := by
  simp [Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
    TraceFormula.termMetas]

@[simp] theorem freeMetas_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).freeMetas = A.metas := by
  simp [Constraint.observed, Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
    TraceFormula.termMetas]

@[simp] theorem freeMetas_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).freeMetas = [] := by
  unfold Constraint.eqIdx
  split <;> simp [Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
    TraceFormula.termMetas]

@[simp] theorem freeMetas_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).freeMetas = [] := by
  simp [Constraint.ltIdx, Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
    TraceFormula.termMetas]

@[simp] theorem freeMetas_edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.edge s k t l : Constraint Sig).freeMetas = [] := rfl

@[simp] theorem freeMetas_chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) :
    (Constraint.chain s k t l : Constraint Sig).freeMetas = [] := rfl

@[simp] theorem freeMetas_node (s : TimeMetaId) (n : Node Sig) :
    (Constraint.node s n).freeMetas = n.metas := rfl

@[simp] theorem freeMetas_irreducible (p : Sig.GTermPattern) :
    (Constraint.irreducible p : Constraint Sig).freeMetas = p.metas := rfl

@[simp] theorem freeMetas_termCondition (c : GTermCondition Sig.toGTermSignature) :
    (Constraint.termCondition c : Constraint Sig).freeMetas = c.metas := rfl

@[simp] theorem freeMetas_formula (φ : NNFFormula Sig) :
    (Constraint.formula φ).freeMetas = φ.freeTermMetas := rfl

@[simp] theorem freeMetas_solved (φ : NNFFormula Sig) :
    (Constraint.solved φ).freeMetas = φ.freeTermMetas := rfl

/-- A constraint without a free metavariable brings in none. -/
theorem freeBelow_of_nil {next : Supply} {ctx : Ctx Sig} {X : Ctx Sig}
    (h : ∀ c ∈ X, c.freeMetas = []) : FreeBelow next ctx X := fun c hc m hm _ => by
  rw [h c hc] at hm
  cases hm

/-- The equations between the patterns of two lists whose metavariables the context has free. -/
theorem freeBelow_zipEqs {next : Supply} {ctx : Ctx Sig} {as bs : List Sig.GTermPattern}
    (ha : ∀ a ∈ as, MetasIn (CtxFree ctx) a) (hb : ∀ b ∈ bs, MetasIn (CtxFree ctx) b) :
    FreeBelow next ctx ((as.zip bs).map fun e => Constraint.eqTerm e.1 e.2) := by
  intro c hc m hm _
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hc
  rw [freeMetas_eqTerm, List.mem_append] at hm
  rcases hm with hm | hm
  · exact ha a (List.of_mem_zip hab).1 m hm
  · exact hb b (List.of_mem_zip hab).2 m hm

/-! ## Free metavariables of a substituted formula -/

/-- **A free metavariable of a substituted formula is one of what the substitution puts for a free
metavariable of the formula**: a binder is substituted by itself under its scope (`shadowT`), and
a variable a binder captures is no longer free. -/
theorem _root_.Tamalean.Core.NNFFormula.mem_freeTermMetas_subst :
    ∀ (φ : NNFFormula Sig) (σ : TermMetaId → Sig.GTermPattern)
      (ρ : TimeMetaId → TimeMetaId) {m : TermMetaId}, m ∈ (φ.subst σ ρ).freeTermMetas →
        ∃ y ∈ φ.freeTermMetas, m ∈ (σ y).metas
  | .tt, _, _, _, h | .ff, _, _, _, h => by
      simp [NNFFormula.subst, NNFFormula.freeTermMetas] at h
  | .atom b a, σ, ρ, m, h => by
      cases a with
      | action A i =>
          simp only [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas] at h ⊢
          exact GActionPattern.mem_metas_subst_of σ A h
      | tLt i j | tEq i j =>
          simp [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas] at h
      | mEq p q =>
          simp only [NNFFormula.subst, NNFFormula.freeTermMetas, FormulaAtom.subst,
            FormulaAtom.toTrace, TraceFormula.termMetas, List.mem_append] at h ⊢
          rcases h with h | h
          · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ p h
            exact ⟨y, .inl hy, hm⟩
          · obtain ⟨y, hy, hm⟩ := GTermPattern.mem_metas_subst_of σ q h
            exact ⟨y, .inr hy, hm⟩
  | .and l r, σ, ρ, m, h | .or l r, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_append] at h ⊢
      rcases h with h | h
      · obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst l σ ρ h
        exact ⟨y, .inl hy, hm⟩
      · obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst r σ ρ h
        exact ⟨y, .inr hy, hm⟩
  | .allM _ x b, σ, ρ, m, h | .exM _ x b, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas, List.mem_filter,
        decide_eq_true_eq] at h ⊢
      obtain ⟨y, hy, hm⟩ := mem_freeTermMetas_subst b _ ρ h.1
      by_cases hyx : y = x
      · subst hyx
        simp only [shadowT, ite_true, GTermPattern.metas, List.mem_singleton] at hm
        exact absurd hm h.2
      · simp only [shadowT, hyx, ite_false] at hm
        exact ⟨y, ⟨hy, hyx⟩, hm⟩
  | .allT i b, σ, ρ, m, h | .exT i b, σ, ρ, m, h => by
      simp only [NNFFormula.subst, NNFFormula.freeTermMetas] at h ⊢
      exact mem_freeTermMetas_subst b σ _ h

/-- **A free metavariable of a formula substituted with its binders renamed apart is one of what
the substitution puts for a free metavariable of the formula** (`NNFFormula.substApart_eq`). -/
theorem _root_.Tamalean.Core.NNFFormula.mem_freeTermMetas_substApart
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig)
    {m : TermMetaId} (h : m ∈ (φ.substApart σ ρ).freeTermMetas) :
    ∃ y ∈ φ.freeTermMetas, m ∈ (σ y).metas := by
  obtain ⟨f, g, τ, ρ', hf, -, he, -, hτ, -, -, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he] at h
  obtain ⟨z, hz, hm⟩ := NNFFormula.mem_freeTermMetas_subst _ τ ρ' h
  rw [NNFFormula.freeTermMetas_mapVars hf g] at hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact ⟨y, hy, by rw [← hτ y]; exact hm⟩

/-! ## The data a case reads -/

/-- **The data of a reduction that the checker does not read from the context mention only
metavariables the context has free**, and an instance binds every binder of its universal: the
bindings and binders of an instance (an unbound binder stays where it is, `instSubst`), the two
names `splitEq` equates, the variable and the term of a solution of a group equation, the
variable and the term of a change of variables in a group, the two sides of a root, and the terms
of a split by variants.  The search takes such data from its context. -/
@[expose] def _root_.Tamalean.Core.Refutation.Reduction.NamesFrom (ctx : Ctx Sig) :
    Reduction Sig → Prop
  | .instantiate φ σ _ => BindMetasIn (CtxFree ctx) σ ∧
      ∀ x ∈ φ.peelAll.1, (Bindings.lookup σ x).isSome
  | .splitEq a b => CtxFree ctx a ∧ CtxFree ctx b
  | .solveFor _ _ x t => CtxFree ctx x ∧ MetasIn (CtxFree ctx) t
  | .changeVar x _ s => CtxFree ctx x ∧ MetasIn (CtxFree ctx) s
  | .root _ _ a b _ => MetasIn (CtxFree ctx) a ∧ MetasIn (CtxFree ctx) b
  | .variants l r => MetasIn (CtxFree ctx) l ∧ MetasIn (CtxFree ctx) r
  | _ => True

/-! ## An instance -/

theorem _root_.Tamalean.Core.NNFFormula.mem_freeTermMetas_orList :
    ∀ (ds : List (NNFFormula Sig)) {m : TermMetaId}, m ∈ (orList ds).freeTermMetas →
      ∃ d ∈ ds, m ∈ d.freeTermMetas
  | [], _, h => by simp [orList, NNFFormula.freeTermMetas] at h
  | [d], _, h => ⟨d, List.mem_singleton_self d, h⟩
  | d :: e :: ds, m, h => by
      simp only [orList, NNFFormula.freeTermMetas, List.mem_append] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨d', hd', hm⟩ := NNFFormula.mem_freeTermMetas_orList (e :: ds) h
        exact ⟨d', List.mem_cons_of_mem _ hd', hm⟩

theorem _root_.Tamalean.Core.NNFFormula.freeTermMetas_canonTEqAll :
    ∀ φ : NNFFormula Sig, (canonTEqAll φ).freeTermMetas = φ.freeTermMetas
  | .atom b a => by
      cases a with
      | tEq i j =>
          simp only [canonTEqAll, canonTEq]
          split <;> simp [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas]
      | _ => rfl
  | .and l r | .or l r => by
      simp [canonTEqAll, NNFFormula.freeTermMetas, freeTermMetas_canonTEqAll l,
        freeTermMetas_canonTEqAll r]
  | .allM _ _ b | .exM _ _ b => by
      simp [canonTEqAll, NNFFormula.freeTermMetas, freeTermMetas_canonTEqAll b]
  | .allT _ b | .exT _ b => by
      simp [canonTEqAll, NNFFormula.freeTermMetas, freeTermMetas_canonTEqAll b]
  | .tt | .ff => rfl

/-- **An instance has free only metavariables the context has free**, where its formula does,
its bindings bind patterns whose metavariables the context has free, and it binds every binder of
the formula: a free metavariable of the residual is one of a binding, or one of the formula's
body that no binder binds, which is free in the formula (`mem_freeTermMetas_peelAllAux`). -/
theorem freeIn_of_instantiateE {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {rc ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    (hφ : ∀ m ∈ φ.freeTermMetas, CtxFree ctx m) (hσ : BindMetasIn (CtxFree ctx) σ)
    (hb : ∀ x ∈ φ.peelAll.1, (σ.lookup x).isSome)
    (h : instantiateE registry defs n rc φ σ ρ = some ψ) :
    ∀ m ∈ ψ.freeTermMetas, CtxFree ctx m := by
  intro m hm
  unfold instantiateE at h
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨_, hd, hmd⟩ := NNFFormula.mem_freeTermMetas_orList _ hm
  obtain ⟨d, hdk, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp, NNFFormula.freeTermMetas_canonTEqAll] at hmd
  obtain ⟨y, hy, hmy⟩ := NNFFormula.mem_freeTermMetas_substApart _ _ d hmd
  have hy' := mem_freeTermMetas_peelAllAux φ [] []
    (mem_freeTermMetas_of_mem_disjuncts' (List.mem_filter.mp hdk).1 hy)
  by_cases hyx : y ∈ φ.peelAll.1
  · simp only [instSubst, hyx, ite_true, Bindings.toSubst] at hmy
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hb y hyx)
    rw [hv, Option.getD_some] at hmy
    exact hσ.lookup hv m hmy
  · simp only [instSubst, hyx, ite_false, GTermPattern.metas, List.mem_singleton] at hmy
    subst hmy
    exact hφ _ (hy'.resolve_right hyx)

/-! ## The cases of the checker's reductions -/

/-- **Every case of the list brings in no name below the supply that the context lacks.** -/
@[expose] def CasesFrom (next : Supply) (ctx : Ctx Sig) (cases : List (Supply × Ctx Sig)) : Prop :=
  ∀ c ∈ cases, CaseFrom next ctx c

theorem CasesFrom.nil {next : Supply} {ctx : Ctx Sig} : CasesFrom next ctx [] := nofun

theorem CasesFrom.single {next : Supply} {ctx X : Ctx Sig} {T : GTheory Sig}
    (h : FreeBelow next ctx X) : CasesFrom next ctx [next.case T X ctx] := fun _ hc =>
  List.mem_singleton.mp hc ▸ CaseFrom.case T h

theorem CasesFrom.append {next : Supply} {ctx : Ctx Sig} {A B : List (Supply × Ctx Sig)}
    (hA : CasesFrom next ctx A) (hB : CasesFrom next ctx B) : CasesFrom next ctx (A ++ B) :=
  fun c hc => (List.mem_append.mp hc).elim (hA c) (hB c)

theorem CasesFrom.cons {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    {A : List (Supply × Ctx Sig)} (hc : CaseFrom next ctx c) (hA : CasesFrom next ctx A) :
    CasesFrom next ctx (c :: A) := fun d hd =>
  (List.mem_cons.mp hd).elim (fun h => h ▸ hc) (hA d)

/-- A free metavariable of a formula of the context is one the context has free. -/
theorem freeIn_of_formula_mem {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : Constraint.formula φ ∈ ctx) : ∀ m ∈ φ.freeTermMetas, CtxFree ctx m :=
  fun _ hm => ⟨_, h, hm⟩

/-- A metavariable of a pattern of a metavariable's pattern is one the context has free, where
both sides have theirs free. -/
theorem freeBelow_eqTerm {next : Supply} {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (ha : MetasIn (CtxFree ctx) a) (hb : MetasIn (CtxFree ctx) b) :
    ∀ m ∈ (Constraint.eqTerm a b).freeMetas, m.val < next.term → CtxFree ctx m := by
  intro m hm _
  rw [freeMetas_eqTerm, List.mem_append] at hm
  exact hm.elim (ha m) (hb m)

/-- A metavariable of a node of the context is one the context has free. -/
theorem metasIn_of_node_mem {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ ctx) : ∀ m ∈ n.metas, CtxFree ctx m :=
  fun _ hm => ⟨_, h, hm⟩

theorem metasIn_of_mem_nodesAt {ctx : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : n ∈ nodesAt ctx s) : ∀ m ∈ n.metas, CtxFree ctx m := by
  obtain ⟨c, hc, hn⟩ := List.mem_filterMap.mp h
  split at hn
  · split at hn
    · cases hn; exact metasIn_of_node_mem hc
    · cases hn
  · cases hn

/-- A metavariable of a premise of a node is one the node mentions. -/
theorem Node.mem_metas_of_mem_premises {n : Node Sig} {F : GFactPattern Sig}
    (hF : F ∈ n.premises) {m : TermMetaId} (hm : m ∈ F.metas) : m ∈ n.metas := by
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of _ F₀ hm
  exact Node.mem_metas_of_param (Node.mem_params_of_premise hF₀ x hx) hmx

theorem Node.mem_metas_of_premise? {n : Node Sig} {l : Nat} {F : GFactPattern Sig}
    (hF : n.premise? l = some F) {m : TermMetaId} (hm : m ∈ F.metas) : m ∈ n.metas := by
  obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨x, hx, hmx⟩ := GFactPattern.mem_metas_subst_of _ F₀ hm
  exact Node.mem_metas_of_param
    (Node.mem_params_of_premise (List.mem_of_getElem? hF₀) x hx) hmx

theorem Node.mem_metas_of_mem_actions {n : Node Sig} {A : GActionPattern Sig}
    (hA : A ∈ n.actions) {m : TermMetaId} (hm : m ∈ A.metas) : m ∈ n.metas := by
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  obtain ⟨x, hx, hmx⟩ := GActionPattern.mem_metas_subst_of _ A₀ hm
  exact Node.mem_metas_of_param (Node.mem_params_of_action hA₀ x hx) hmx

theorem Node.mem_metas_of_mem_sides {n : Node Sig} {c : GTermCondition Sig.toGTermSignature}
    (hc : c ∈ n.sides) {m : TermMetaId} (hm : m ∈ c.metas) : m ∈ n.metas := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  obtain ⟨x, hx, hmx⟩ := GTermCondition.mem_metas_subst_of _ c₀ hm
  exact Node.mem_metas_of_param (Node.mem_params_of_side hc₀ x hx) hmx

section Checkers

variable {registry : GRuleRegistry Sig} {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)}

theorem freshUnique_from [RegistryEvidence registry] {n : Sig.GTermPattern}
    (h : checkFreshUniqueReduction registry next ctx n = some cases) :
    CasesFrom next ctx cases := by
  unfold checkFreshUniqueReduction at h
  split at h
  · cases h
  · cases h
    exact CasesFrom.single (freeBelow_of_nil fun c hc => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc; exact freeMetas_eqIdx _ _)

theorem splitEq_from {a b : TermMetaId} (ha : CtxFree ctx a) (hb : CtxFree ctx b)
    (h : checkSplitEqReduction registry.theory next ctx a b = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSplitEqReduction at h
  split at h
  · cases h
  · cases h
    have hab : ∀ m ∈ (GTermPattern.metaVar a : Sig.GTermPattern).metas ++
        (GTermPattern.metaVar b : Sig.GTermPattern).metas, CtxFree ctx m := by
      intro m hm
      simp only [GTermPattern.metas, List.mem_append, List.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact ha
      · exact hb
    refine CasesFrom.cons (CaseFrom.case _ (FreeBelow.of_forall fun c hc => ?_))
      (CasesFrom.single (FreeBelow.of_forall fun c hc => ?_))
    · rw [List.mem_singleton.mp hc, freeMetas_eqTerm]; exact hab
    · rw [List.mem_singleton.mp hc, freeMetas_neqTerm]; exact hab

theorem consumerCollide_from [RegistryEvidence registry] {n : Sig.GTermPattern}
    {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkConsumerCollideReduction registry next ctx n chain off = some cases) :
    CasesFrom next ctx cases := by
  unfold checkConsumerCollideReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesFrom.single (freeBelow_of_nil fun c hc => by
    rw [List.mem_singleton.mp hc]; exact freeMetas_eqIdx _ _)

theorem chainUnique_from [RegistryEvidence registry] {A : GActionPattern Sig}
    {n : Sig.GTermPattern} {chain : List (GFactPattern Sig)} {off : Nat}
    (h : checkChainUniqueReduction registry next ctx A n chain off = some cases) :
    CasesFrom next ctx cases := by
  unfold checkChainUniqueReduction at h
  repeat' split at h
  all_goals cases h
  exact CasesFrom.single (freeBelow_of_nil fun c hc => by
    rw [List.mem_singleton.mp hc]; exact freeMetas_eqIdx _ _)

theorem splitNotBefore_from {i j : TimeMetaId}
    (h : checkSplitNotBeforeReduction registry.theory next ctx i j = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSplitNotBeforeReduction at h
  repeat' split at h
  all_goals cases h
  all_goals intro c hc
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  all_goals rcases hc with rfl | rfl <;>
    exact CaseFrom.case _ (freeBelow_of_nil fun c hc => by rw [List.mem_singleton.mp hc]; simp)

theorem edgeUnique_from {e₁ e₂ : EdgePos}
    (h : checkEdgeUniqueReduction registry.theory next ctx e₁ e₂ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkEdgeUniqueReduction at h
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact CasesFrom.nil
    | exact CasesFrom.single (freeBelow_of_nil fun c hc => by
        rw [List.mem_singleton.mp hc]; exact freeMetas_eqIdx _ _)

theorem injectiveEdge_from [RegistryEvidence registry] {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : checkInjectiveEdgeReduction registry next ctx s k t l j = some cases) :
    CasesFrom next ctx cases := by
  unfold checkInjectiveEdgeReduction at h
  split at h
  · cases h
    intro c hc
    simp only [List.mem_append, List.mem_ite_nil_left, List.mem_singleton] at hc
    rcases hc with ((⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩) | rfl <;>
      exact CaseFrom.case _ (freeBelow_of_nil fun c hc => by
        rw [List.mem_singleton.mp hc]
        first | exact freeMetas_eqIdx _ _ | exact freeMetas_ltIdx _ _)
  · cases h

theorem openExistsAction_from {φ : NNFFormula Sig}
    (h : checkOpenExistsAction registry.theory next ctx φ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkOpenExistsAction at h
  split at h
  · rename_i hc
    split at h
    · split at h
      · cases h
        have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
        refine CasesFrom.single (FreeBelow.of_forall fun c hc => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · intro m hm
          rw [freeMetas_observed] at hm
          exact hφ m (by simpa [NNFFormula.freeTermMetas, FormulaAtom.toTrace,
            TraceFormula.termMetas] using hm)
        · exact hφ
      · cases h
    · cases h
  · cases h

theorem decomposeFormula_from {φ : NNFFormula Sig}
    (h : checkDecomposeFormula registry.theory next ctx φ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkDecomposeFormula at h
  split at h
  · rename_i hc
    split at h
    · cases h
      have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
      refine CasesFrom.single (FreeBelow.of_forall fun c hc => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> intro m hm <;> rw [freeMetas_formula] at hm <;>
        exact hφ m (by simp [NNFFormula.freeTermMetas, hm])
    · cases h
      have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
      refine CasesFrom.cons (CaseFrom.case _ (FreeBelow.of_forall fun c hc => ?_))
        (CasesFrom.single (FreeBelow.of_forall fun c hc => ?_)) <;>
      · rw [List.mem_singleton.mp hc]
        intro m hm
        rw [freeMetas_formula] at hm
        exact hφ m (by simp [NNFFormula.freeTermMetas, hm])
    · cases h
  · cases h

theorem openExistsMsg_from {φ : NNFFormula Sig}
    (h : checkOpenExistsMsg registry.theory next ctx φ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkOpenExistsMsg at h
  split at h
  · rename_i hc
    split at h
    · rename_i s x body
      dsimp only at h
      split at h
      · cases h
        have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
        refine CasesFrom.single (FreeBelow.cons ?_ (FreeBelow.append ?_
          (FreeBelow.single fun m hm _ => hφ m hm)))
        · intro m hm hlt
          obtain ⟨y, hy, hmy⟩ := NNFFormula.mem_freeTermMetas_subst _ _ _ hm
          by_cases hyx : y = x
          · simp only [openMsgSubst, hyx, ite_true, GTermPattern.metas,
              List.mem_singleton] at hmy
            subst hmy
            exact absurd hlt (Nat.lt_irrefl _)
          · simp only [openMsgSubst, hyx, ite_false, GTermPattern.metas,
              List.mem_singleton] at hmy
            subst hmy
            exact hφ m (by simp [NNFFormula.freeTermMetas, hy, hyx])
        · intro c hc m hm hlt
          unfold sortConditions at hc
          split at hc <;> simp at hc <;> subst hc <;>
            simp [GTermCondition.metas, GTermPattern.metas] at hm <;> subst hm <;>
            exact absurd hlt (Nat.lt_irrefl _)
      · cases h
    · cases h
  · cases h

theorem _root_.Tamalean.Core.Refutation.Checker.mem_freeTermMetas_of_mem_conjSignedAtoms :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → ∀ sa ∈ atoms, ∀ m ∈ sa.2.toTrace.termMetas,
        m ∈ φ.freeTermMetas
  | .atom b a, atoms, h, sa, hsa, m, hm => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      rw [List.mem_singleton.mp hsa] at hm
      exact hm
  | .and l r, atoms, h, sa, hsa, m, hm => by
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        simp only [Option.some.injEq] at h
        subst h
        simp only [NNFFormula.freeTermMetas, List.mem_append]
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact .inl (mem_freeTermMetas_of_mem_conjSignedAtoms hl sa hsa m hm)
        · exact .inr (mem_freeTermMetas_of_mem_conjSignedAtoms hr sa hsa m hm)
      · cases h
  | .tt, _, h, _, _, _, _ | .ff, _, h, _, _, _, _ | .or _ _, _, h, _, _, _, _
  | .allM _ _ _, _, h, _, _, _, _ | .exM _ _ _, _, h, _, _, _, _ | .allT _ _, _, h, _, _, _, _
  | .exT _ _, _, h, _, _, _, _ => by simp [conjSignedAtoms] at h

theorem openExistsFormula_from {φ : NNFFormula Sig}
    (h : checkOpenExistsFormula registry.theory next ctx φ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkOpenExistsFormula at h
  split at h
  · rename_i hc
    split at h
    · rename_i bound body
      have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
      have hb : ∀ m ∈ body.freeTermMetas, CtxFree ctx m := fun m hm =>
        hφ m (by simpa [NNFFormula.freeTermMetas] using hm)
      split at h
      · rename_i atoms hatoms
        cases h
        refine CasesFrom.single (FreeBelow.append (FreeBelow.of_forall fun c hc => ?_)
          (FreeBelow.single fun m hm _ => hφ m hm))
        obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp hc
        intro m hm
        refine hb m (mem_freeTermMetas_of_mem_conjSignedAtoms hatoms sa hsa m ?_)
        cases hs : sa.2 <;> simp_all [Constraint.freeMetas, NNFFormula.freeTermMetas,
          FormulaAtom.renameSlot, FormulaAtom.toTrace, TraceFormula.termMetas]
      · unfold openExistsGeneral at h
        dsimp only at h
        split at h
        · cases h
          refine CasesFrom.single (FreeBelow.cons (fun m hm _ => ?_)
            (FreeBelow.single fun m hm _ => hφ m hm))
          obtain ⟨y, hy, hmy⟩ := NNFFormula.mem_freeTermMetas_subst _ _ _ hm
          simp only [GTermPattern.metas, List.mem_singleton] at hmy
          subst hmy
          exact hb _ hy
        · cases h
    · cases h
  · cases h

/-- A metavariable of an action with one pattern replaced by another is one of the action or of
the replacement. -/
theorem _root_.Tamalean.Core.GTermPattern.mem_metas_replaceP {src dst : Sig.GTermPattern}
    {m : TermMetaId} : ∀ p : Sig.GTermPattern, m ∈ (p.replaceP src dst).metas →
      m ∈ p.metas ∨ m ∈ dst.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro h
      unfold GTermPattern.replaceP at h
      split at h
      · exact .inr h
      · exact .inl h
  | func f args ih =>
      intro h
      unfold GTermPattern.replaceP at h
      split at h
      · exact .inr h
      · simp only [GTermPattern.replacePList_eq, GTermPattern.metas_func, List.mem_flatMap,
          List.mem_map] at h
        obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := h
        rcases ih a ha hm with hm | hm
        · exact .inl (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨a, ha, hm⟩)
        · exact .inr hm

theorem _root_.Tamalean.Core.GActionPattern.mem_metas_replaceP {src dst : Sig.GTermPattern}
    {m : TermMetaId} (A : GActionPattern Sig) (h : m ∈ (A.replaceP src dst).metas) :
    m ∈ A.metas ∨ m ∈ dst.metas := by
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.replaceP, GActionPattern.metas_Fresh, GActionPattern.metas_K,
        GActionPattern.metas_KU] at h ⊢
      exact GTermPattern.mem_metas_replaceP p h
  | ProtoAction a args =>
      simp only [GActionPattern.replaceP, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map] at h ⊢
      obtain ⟨_, ⟨p, hp, rfl⟩, hm⟩ := h
      exact (GTermPattern.mem_metas_replaceP p hm).imp (fun hm => ⟨p, hp, hm⟩) id

/-- An action the context's expansion observes has its metavariables free in the context. -/
theorem actMetasIn_of_observed_expand {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.observed A s ∈ ctx.expand) : ActMetasIn (CtxFree ctx) A :=
  fun m hm => CtxFree.of_expand ⟨_, h, by rw [freeMetas_observed]; exact hm⟩

theorem rewriteObserved_from {A : GActionPattern Sig} {src dst : Sig.GTermPattern}
    (h : checkRewriteObservedReduction registry.theory next ctx A src dst = some cases) :
    CasesFrom next ctx cases := by
  unfold checkRewriteObservedReduction at h
  split at h
  · cases h
  · rename_i slot hslot
    split at h
    · rename_i he
      cases h
      obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hslot)
      have hA : ActMetasIn (CtxFree ctx) A := by
        split at hcs
        · split at hcs
          · cases hcs
            rename_i A' _ hA'
            subst hA'
            exact actMetasIn_of_observed_expand hc
          · cases hcs
        · cases hcs
      have hdst : MetasIn (CtxFree ctx) dst := by
        rcases Bool.or_eq_true_iff.mp he with he | he
        · exact (metasIn_of_eq_mem (List.contains_iff_mem.mp he)).2
        · exact (metasIn_of_eq_mem (List.contains_iff_mem.mp he)).1
      refine CasesFrom.single (FreeBelow.of_forall fun c hc => ?_)
      rw [List.mem_singleton.mp hc, freeMetas_observed]
      intro m hm
      exact (GActionPattern.mem_metas_replaceP A hm).elim (hA m) (hdst m)
    · cases h

/-- The sides of the context's equations after its definitions have their metavariables free in
the context (`metasIn_ctxDefs`). -/
theorem metasIn_resolveN_ctxDefs {T : GTheory Sig} {ctx : Ctx Sig} {p : Sig.GTermPattern}
    (hp : MetasIn (CtxFree ctx) p) (n : Nat) :
    MetasIn (CtxFree ctx) (resolveN (ctxDefs T ctx) n p) :=
  MetasIn.resolveN (metasIn_ctxDefs T ctx) n hp

theorem decomposeResolved_from {l r : Sig.GTermPattern}
    (h : decomposeResolved registry next ctx l r = some cases) : CasesFrom next ctx cases := by
  unfold decomposeResolved at h
  split at h
  · rename_i he
    dsimp only at h
    have hlr : MetasIn (CtxFree ctx) l ∧ MetasIn (CtxFree ctx) r := by
      rcases Bool.or_eq_true_iff.mp he with he | he
      · exact metasIn_of_eq_mem (List.contains_iff_mem.mp he)
      · exact (metasIn_of_eq_mem (List.contains_iff_mem.mp he)).symm
    have hl := metasIn_resolveN_ctxDefs (T := registry.theory) hlr.1
      ((ctxDefs registry.theory ctx).length + 1)
    have hr := metasIn_resolveN_ctxDefs (T := registry.theory) hlr.2
      ((ctxDefs registry.theory ctx).length + 1)
    generalize resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) l = L at h hl
    generalize resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) r = R at h hr
    have hone := CasesFrom.single (next := next) (T := registry.theory)
      (FreeBelow.single (freeBelow_eqTerm (next := next) hl hr))
    cases L with
    | func f as =>
        cases R with
        | func g bs =>
            simp only at h
            split at h
            · cases h
              exact CasesFrom.single (freeBelow_zipEqs (fun a ha => hl.arg ha)
                (fun b hb => hr.arg hb))
            · cases h
        | metaVar b => simp only at h; cases h; exact hone
        | fresh _ | const _ => simp only at h; cases h
    | metaVar a => simp only at h; cases h; exact hone
    | fresh _ | const _ =>
        cases R with
        | metaVar b => simp only at h; cases h; exact hone
        | _ => simp only at h; cases h
  · cases h

theorem decomposeTermEq_from {l r : Sig.GTermPattern}
    (h : checkDecomposeTermEqReduction registry next ctx l r = some cases) :
    CasesFrom next ctx cases := by
  unfold checkDecomposeTermEqReduction at h
  split at h
  · rename_i f as g bs
    split at h
    · rename_i he
      have hlr : MetasIn (CtxFree ctx) (.func f as) ∧ MetasIn (CtxFree ctx) (.func g bs) := by
        rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).2 with he | he
        · exact metasIn_of_eq_mem (List.contains_iff_mem.mp he)
        · exact (metasIn_of_eq_mem (List.contains_iff_mem.mp he)).symm
      split at h
      · cases h
        exact CasesFrom.single (freeBelow_zipEqs (fun a ha => hlr.1.arg ha)
          (fun b hb => hlr.2.arg hb))
      · cases h
    · cases h
  · exact decomposeResolved_from h

theorem nodeEq_from {s t : TimeMetaId}
    (h : checkNodeEqReduction registry.theory next ctx s t = some cases) :
    CasesFrom next ctx cases := by
  unfold checkNodeEqReduction at h
  split at h
  · generalize hps : nodePairs ctx s t = ps at h
    cases ps with
    | nil => cases h
    | cons p₀ ps₀ =>
      simp only [Option.some.injEq] at h
      subst h
      unfold nodeEqBranches
      split
      · rename_i hall
        refine CasesFrom.single (FreeBelow.of_forall fun c hc => ?_)
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
        obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
        have hp' : p ∈ nodePairs ctx s t := by rw [hps]; exact hp
        have hn : (∀ m ∈ p.1.metas, CtxFree ctx m) ∧ ∀ m ∈ p.2.metas, CtxFree ctx m := by
          unfold nodePairs instancePairs at hp'
          split at hp'
          · obtain ⟨h1, h2⟩ := unorderedPairs_mem hp'
            exact ⟨metasIn_of_mem_nodesAt h1, metasIn_of_mem_nodesAt h2⟩
          · obtain ⟨x, hx, hp'⟩ := List.mem_flatMap.mp hp'
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp'
            exact ⟨metasIn_of_mem_nodesAt hx, metasIn_of_mem_nodesAt hy⟩
        obtain ⟨x, hx, hex⟩ := List.mem_filterMap.mp he
        split at hex
        · cases hex
        · cases hex
          intro m hm
          rw [freeMetas_eqTerm, List.mem_append] at hm
          rcases hm with hm | hm
          · exact hn.1 m (Node.mem_metas_of_param hx hm)
          · have hrule : p.1.rule = p.2.rule := of_decide_eq_true (List.all_eq_true.mp hall p hp)
            exact hn.2 m (Node.mem_metas_of_param (hrule ▸ hx) hm)
      · exact CasesFrom.nil
  · cases h

/-- A premise of a node of the context has its metavariables free in the context. -/
theorem metas_of_mem_nodePremisesAt {ctx : Ctx Sig} {s : TimeMetaId} {l : Nat}
    {P : GFactPattern Sig} (h : P ∈ nodePremisesAt ctx s l) :
    ∀ m ∈ P.metas, CtxFree ctx m := by
  obtain ⟨n, hn, hP⟩ := List.mem_filterMap.mp h
  exact fun m hm => metasIn_of_mem_nodesAt hn m (Node.mem_metas_of_premise? hP hm)

theorem injectiveMono_from [RegistryEvidence registry] {i : TimeMetaId} {l : Nat}
    {j : TimeMetaId} {l' p : Nat}
    (h : checkInjectiveMonoReduction registry next ctx i l j l' p = some cases) :
    CasesFrom next ctx cases := by
  unfold checkInjectiveMonoReduction at h
  split at h
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    refine CasesFrom.single (FreeBelow.single ?_)
    unfold injectiveMonoCase at hc
    obtain ⟨P, hP, hc⟩ := List.exists_of_findSome?_eq_some hc
    obtain ⟨Q, hQ, hc⟩ := List.exists_of_findSome?_eq_some hc
    have hPm := metas_of_mem_nodePremisesAt hP
    have hQm := metas_of_mem_nodePremisesAt hQ
    split at hc
    · rename_i f u as g v bs
      split at hc
      · split at hc
        · rename_i s t hs ht
          have hsM : MetasIn (CtxFree ctx) s := fun m hm => hPm m (by
            simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]
            exact ⟨s, List.mem_of_getElem? hs, hm⟩)
          have htM : MetasIn (CtxFree ctx) t := fun m hm => hQm m (by
            simp only [GFactPattern.metas_ProtoFact, List.mem_flatMap]
            exact ⟨t, List.mem_of_getElem? ht, hm⟩)
          repeat' split at hc
          all_goals cases hc
          · exact freeBelow_eqTerm hsM htM
          all_goals intro m hm; simp at hm
        · cases hc
      · cases hc
    · cases hc
  · cases h

theorem irreducibleEq_from {l r p q : Sig.GTermPattern}
    (h : checkIrreducibleEqReduction registry next ctx l r p q = some cases) :
    CasesFrom next ctx cases := by
  unfold checkIrreducibleEqReduction at h
  split at h
  · rename_i hc
    have hp := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp hc).1).2
    have hq := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).2
    split at h
    · rename_i f as g bs
      dsimp only at h
      split at h
      · cases h
        refine CasesFrom.single (freeBelow_zipEqs (fun a ha m hm => ⟨_, hp, ?_⟩)
          (fun b hb m hm => ⟨_, hq, ?_⟩))
        · simp only [freeMetas_irreducible, GTermPattern.metas_func, List.mem_flatMap]
          exact ⟨a, ha, hm⟩
        · simp only [freeMetas_irreducible, GTermPattern.metas_func, List.mem_flatMap]
          exact ⟨b, hb, hm⟩
      · cases h
    · cases h
  · cases h

/-- **An atom of a pattern in a group is a part of it**, with its metavariables. -/
theorem mem_metas_of_mem_atomsP (G : SymbolGroup Sig.toGTermSignature) :
    ∀ (p : Sig.GTermPattern) {u : Sig.GTermPattern}, u ∈ G.atomsP p → ∀ m ∈ u.metas,
      m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ =>
      intro u hu m hm
      simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
      subst hu; exact hm
  | func f args ih =>
      intro u hu m hm
      match args, ih with
      | [a, b], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_cons,
              List.not_mem_nil, or_false]
            rcases List.mem_append.mp hu with hu | hu
            · exact ⟨a, .inl rfl, ih a (by simp) hu m hm⟩
            · exact ⟨b, .inr rfl, ih b (by simp) hu m hm⟩
          · rw [List.mem_singleton.mp hu] at hm; exact hm
      | [a], ih =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_singleton]
            exact ⟨a, rfl, ih a (by simp) hu m hm⟩
          · rw [List.mem_singleton.mp hu] at hm; exact hm
      | [], _ =>
          simp only [SymbolGroup.atomsP] at hu
          split at hu
          · cases hu
          · rw [List.mem_singleton.mp hu] at hm; exact hm
      | a :: b :: c :: rest, _ =>
          simp only [SymbolGroup.atomsP, List.mem_singleton] at hu
          subst hu; exact hm

theorem splitGroupAtoms_from {l r u v : Sig.GTermPattern}
    (h : checkSplitGroupAtomsReduction registry next ctx l r u v = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSplitGroupAtomsReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    obtain ⟨⟨-, he⟩, hg⟩ :=
      And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc)
    obtain ⟨e, he, hle⟩ := List.any_eq_true.mp he
    have hlr : MetasIn (CtxFree ctx) l ∧ MetasIn (CtxFree ctx) r := by
      unfold isEquationOf at hle
      rcases Bool.or_eq_true_iff.mp hle with hle | hle
      · rw [beq_iff_eq.mp hle] at he; exact metasIn_of_eq_mem he
      · rw [beq_iff_eq.mp hle] at he; exact (metasIn_of_eq_mem he).symm
    have hl := metasIn_resolveN_ctxDefs (T := registry.theory) hlr.1
      ((ctxDefs registry.theory ctx).length + 1)
    have hr := metasIn_resolveN_ctxDefs (T := registry.theory) hlr.2
      ((ctxDefs registry.theory ctx).length + 1)
    obtain ⟨G, -, hG⟩ := List.any_eq_true.mp hg
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hG
    have hatom : ∀ w ∈ G.atomsP (resolveN (ctxDefs registry.theory ctx)
        ((ctxDefs registry.theory ctx).length + 1) l) ++ G.atomsP (resolveN
        (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) r),
        MetasIn (CtxFree ctx) w := by
      intro w hw m hm
      rcases List.mem_append.mp hw with hw | hw
      · exact hl m (mem_metas_of_mem_atomsP G _ hw m hm)
      · exact hr m (mem_metas_of_mem_atomsP G _ hw m hm)
    have huM := hatom u hG.1
    have hvM := hatom v hG.2
    refine CasesFrom.cons (CaseFrom.case _ ?_) (CasesFrom.single (FreeBelow.single ?_))
    · unfold atomEquations
      split
      · split
        · exact freeBelow_zipEqs (fun a ha => huM.arg ha) (fun b hb => hvM.arg hb)
        · exact FreeBelow.single (freeBelow_eqTerm huM hvM)
      · exact FreeBelow.single (freeBelow_eqTerm huM hvM)
    · intro m hm _
      rw [freeMetas_neqTerm, List.mem_append] at hm
      exact hm.elim (huM m) (hvM m)
  · cases h

theorem solveFor_from {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (hx : CtxFree ctx x) (ht : MetasIn (CtxFree ctx) t)
    (h : checkSolveForReduction registry next ctx l r x t = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSolveForReduction at h
  dsimp only at h
  split at h
  · cases h
    refine fun c hc => List.mem_singleton.mp hc ▸ CaseFrom.caseFilter _ _ (FreeBelow.single ?_)
    refine freeBelow_eqTerm (fun m hm => ?_) ht
    simp only [GTermPattern.metas, List.mem_singleton] at hm
    exact hm ▸ hx
  · cases h

theorem nameTerm_from {c : GTermCondition Sig.toGTermSignature}
    (h : checkNameTermReduction registry next ctx c = some cases) :
    CasesFrom next ctx cases := by
  unfold checkNameTermReduction at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    have hcM : MetasIn (CtxFree ctx) (condPattern c) := fun m hm =>
      ⟨_, List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hc).1, by
        cases c <;> exact hm⟩
    refine fun d hd => List.mem_singleton.mp hd ▸ CaseFrom.caseFilter _ _ ?_
    refine FreeBelow.cons (fun m hm hlt => ?_) (FreeBelow.single fun m hm hlt => ?_)
    · cases c <;> simp [sortOn, GTermCondition.metas, GTermPattern.metas] at hm <;> subst hm <;>
        exact absurd hlt (Nat.lt_irrefl _)
    · rw [freeMetas_eqTerm, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hcM m hm
      · simp only [GTermPattern.metas, List.mem_singleton] at hm
        subst hm; exact absurd hlt (Nat.lt_irrefl _)
  · cases h

/-- **A change of variables in a group adds a definition of a metavariable the context has free**,
by a term with the next metavariable of the supply. -/
theorem changeVar_from {x : TermMetaId} {f : Sig.FunSym} {s : Sig.GTermPattern}
    (hx : CtxFree ctx x) (hs : MetasIn (CtxFree ctx) s)
    (h : checkChangeVarReduction registry next ctx x f s = some cases) :
    CasesFrom next ctx cases := by
  unfold checkChangeVarReduction at h
  dsimp only at h
  split at h
  · cases h
    refine fun c hc => List.mem_singleton.mp hc ▸
      CaseFrom.case _ (FreeBelow.single fun m hm hlt => ?_)
    rw [freeMetas_eqTerm, List.mem_append] at hm
    rcases hm with hm | hm
    · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      exact hm ▸ hx
    · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hm
      obtain ⟨p, hp, hmp⟩ := hm
      rcases hp with rfl | rfl
      · simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hmp
        subst hmp
        exact absurd hlt (Nat.lt_irrefl _)
      · exact hs m hmp
  · cases h

/-- **A root of an equation in a group replaces it by an equation between data the context has
free.** -/
theorem root_from {l r a b : Sig.GTermPattern} {g : Nat}
    (ha : MetasIn (CtxFree ctx) a) (hb : MetasIn (CtxFree ctx) b)
    (h : checkRootReduction registry next ctx l r a b g = some cases) :
    CasesFrom next ctx cases := by
  unfold checkRootReduction at h
  dsimp only at h
  split at h
  · cases h
    exact fun c hc => List.mem_singleton.mp hc ▸
      CaseFrom.caseFilter _ _ (FreeBelow.single (freeBelow_eqTerm ha hb))
  · cases h

theorem instantiate_from {φ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (hσ : BindMetasIn (CtxFree ctx) σ)
    (hb : ∀ x ∈ φ.peelAll.1, (σ.lookup x).isSome)
    (h : checkInstantiateReduction registry next ctx φ σ ρ = some cases) :
    CasesFrom next ctx cases := by
  unfold checkInstantiateReduction at h
  split at h
  · rename_i hc
    have hφ := freeIn_of_formula_mem (List.contains_iff_mem.mp hc)
    dsimp only at h
    split at h
    · cases h; exact CasesFrom.nil
    · rename_i ψ _ hψ
      cases h
      exact CasesFrom.single (FreeBelow.single fun m hm _ =>
        freeIn_of_instantiateE hφ hσ hb hψ m hm)
    · cases h
  · cases h

/-! ### Identifications of atoms -/

/-- **Every pair of an identification of the elements of a list is of elements of the list**, or
of the identification it extends. -/
theorem mem_assignAux_pairs {α : Type} [DecidableEq α] {M : α → Prop} :
    ∀ (ms : List α) (A₀ A : List (α × α)), (∀ p ∈ A₀, M p.1 ∧ M p.2) →
      (∀ m ∈ ms, M m) →
      A ∈ assignAux A₀ ms → ∀ p ∈ A, M p.1 ∧ M p.2
  | [], A₀, A, h0, _, hA => by
      simp only [assignAux, List.mem_singleton] at hA
      subst hA; exact h0
  | m :: rest, A₀, A, h0, hms, hA => by
      simp only [assignAux, List.mem_flatMap] at hA
      obtain ⟨r, hr, hA⟩ := hA
      have hrM : M r := by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hms _ List.mem_cons_self
        · exact (h0 _ (mem_repsOf.mp hr)).1
      exact mem_assignAux_pairs rest _ A (fun p hp => by
          rcases List.mem_append.mp hp with hp | hp
          · exact h0 p hp
          · rw [List.mem_singleton.mp hp]; exact ⟨hms m List.mem_cons_self, hrM⟩)
        (fun m' hm' => hms m' (List.mem_cons_of_mem _ hm')) hA

theorem splitAtoms_from {l r : Sig.GTermPattern}
    (h : checkSplitAtomsReduction registry next ctx l r = some cases) :
    CasesFrom next ctx cases := by
  unfold checkSplitAtomsReduction at h
  split at h
  · rename_i hlr
    dsimp only at h
    obtain ⟨e, he, hel⟩ := List.any_eq_true.mp hlr
    have hel' : e = (l, r) := of_decide_eq_true hel
    subst hel'
    have hl : MetasIn (CtxFree ctx) l := fun m hm => freeMetas_of_mem_ctxEqPairs he (.inl hm)
    have hr : MetasIn (CtxFree ctx) r := fun m hm => freeMetas_of_mem_ctxEqPairs he (.inr hm)
    have hlR := metasIn_resolveN_ctxDefs (T := registry.theory) hl
      ((ctxDefs registry.theory ctx).length + 1)
    have hrR := metasIn_resolveN_ctxDefs (T := registry.theory) hr
      ((ctxDefs registry.theory ctx).length + 1)
    obtain ⟨As, hAs, rfl⟩ := Option.map_eq_some_iff.mp h
    intro c hc
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hc
    unfold fittingAssignments at hAs
    dsimp only at hAs
    split at hAs
    · have hAs' := Option.some.inj hAs
      subst hAs'
      have hA' : A ∈ assignments (eqMetas
          (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) l)
          (resolveN (ctxDefs registry.theory ctx)
            ((ctxDefs registry.theory ctx).length + 1) r)) := by
        split at hA
        · exact (List.mem_filter.mp hA).1
        · cases hA
      have hpairs := mem_assignAux_pairs (M := CtxFree ctx) _ [] A nofun (fun m hm => by
        unfold eqMetas at hm
        rcases List.mem_append.mp (List.mem_eraseDups.mp (mem_sortByVal.mp hm)) with hm | hm
        · exact hlR m hm
        · exact hrR m hm) hA'
      unfold assignmentBranch
      refine CaseFrom.case _ (FreeBelow.of_forall fun c hc => ?_)
      have hmeta : ∀ a b : TermMetaId, CtxFree ctx a → CtxFree ctx b →
          ∀ m ∈ (GTermPattern.metaVar a : Sig.GTermPattern).metas ++
            (GTermPattern.metaVar b : Sig.GTermPattern).metas, CtxFree ctx m := by
        intro a b ha hb m hm
        simp only [GTermPattern.metas, List.mem_append, List.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ha
        · exact hb
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        rw [freeMetas_eqTerm]
        exact hmeta _ _ (hpairs p (List.mem_filter.mp hp).1).1
          (hpairs p (List.mem_filter.mp hp).1).2
      · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
        rw [freeMetas_neqTerm]
        exact hmeta _ _ (hpairs _ (mem_repsOf.mp ha)).1
          (hpairs _ (mem_repsOf.mp (List.mem_filter.mp hb).1)).1
    · cases hAs
  · cases h

/-! ### The substitution of a term and of a slot -/

/-- A node with its instance substituted names only its own metavariables and those of what
is put for them. -/
theorem Node.mem_metas_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern} {m : TermMetaId}
    (h : m ∈ (n.subst θ).metas) : m ∈ n.metas ∨ ∃ z ∈ n.metas, m ∈ (θ z).metas := by
  simp only [Node.metas, List.mem_flatMap] at h
  obtain ⟨y, hy, hm⟩ := h
  simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map] at hm
  cases hi : n.inst[y.val]? with
  | none =>
      rw [hi] at hm
      refine .inl ?_
      simp only [Node.metas, List.mem_flatMap]
      exact ⟨y, hy, by simp only [Node.σ, List.getD_eq_getElem?_getD, hi]; exact hm⟩
  | some q =>
      rw [hi] at hm
      obtain ⟨z, hz, hmz⟩ := GTermPattern.mem_metas_subst_of θ q hm
      refine .inr ⟨z, ?_, hmz⟩
      simp only [Node.metas, List.mem_flatMap]
      exact ⟨y, hy, by simp only [Node.σ, List.getD_eq_getElem?_getD, hi]; exact hz⟩

theorem mem_metas_substAt {x z : TermMetaId} {t : Sig.GTermPattern} {m : TermMetaId}
    (h : m ∈ (substAt x t z).metas) : m ∈ t.metas ∨ m = z := by
  unfold substAt at h
  split at h
  · exact .inl h
  · simp only [GTermPattern.metas, List.mem_singleton] at h
    exact .inr h

/-- **A constraint the substitution rewrites names only its own free metavariables and those of
`t`.** -/
theorem mem_freeMetas_substituteNormal (T : GTheory Sig) {x : TermMetaId} {t : Sig.GTermPattern}
    {c : Constraint Sig} {m : TermMetaId} (h : m ∈ (c.substituteNormal T x t).freeMetas) :
    m ∈ c.freeMetas ∨ m ∈ t.metas := by
  have hsub : ∀ c' : Constraint Sig, c.substitute? T x t = some c' → m ∈ c'.freeMetas →
      m ∈ c.freeMetas ∨ m ∈ t.metas := by
    intro c' hc' hm
    have hφ : ∀ φ ψ : NNFFormula Sig, substFormula? x t φ = some ψ →
        m ∈ ψ.freeTermMetas →
        m ∈ φ.freeTermMetas ∨ m ∈ t.metas := by
      intro φ ψ hψ hm
      unfold substFormula? at hψ
      split at hψ
      · cases hψ
      · split at hψ
        · cases hψ
          obtain ⟨y, hy, hmy⟩ := NNFFormula.mem_freeTermMetas_subst _ _ _ hm
          rcases mem_metas_substAt hmy with hmy | rfl
          · exact .inr hmy
          · exact .inl hy
        · cases hψ
    cases c with
    | formula φ =>
        obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp hc'
        exact hφ φ ψ hψ hm
    | solved φ =>
        obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.mp hc'
        exact hφ φ ψ hψ hm
    | termCondition d =>
        simp only [Constraint.substitute?, Option.some.injEq] at hc'
        subst hc'
        obtain ⟨z, hz, hmz⟩ := GTermCondition.mem_metas_subst_of _ d hm
        rcases mem_metas_substAt hmz with hmz | rfl
        · exact .inr hmz
        · exact .inl hz
    | node s n =>
        simp only [Constraint.substitute?, Option.some.injEq] at hc'
        subst hc'
        rcases Node.mem_metas_subst hm with hm | ⟨z, hz, hmz⟩
        · exact .inl hm
        · rcases mem_metas_substAt hmz with hmz | rfl
          · exact .inr hmz
          · exact .inl hz
    | irreducible p | irreducibleAC p =>
        simp only [Constraint.substitute?] at hc'
        split at hc'
        · simp only [Option.some.injEq] at hc'
          subst hc'
          obtain ⟨z, hz, hmz⟩ := GTermPattern.mem_metas_subst_of _ p hm
          rcases mem_metas_substAt hmz with hmz | rfl
          · exact .inr hmz
          · exact .inl hz
        · cases hc'
    | edge _ _ _ _ | chain _ _ _ _ | last _ => simp [Constraint.substitute?] at hc'
  unfold Constraint.substituteNormal at h
  split at h
  · exact .inl h
  · split at h
    · exact .inl h
    · rename_i c' hc'
      split at h
      · exact hsub c' hc' h
      · exact hsub c' hc' (Constraint.mem_freeMetas_toNormal T h)

theorem substitute_from {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    (h : checkSubstituteReduction registry next ctx x t pos = some cases) :
    CasesFrom next ctx cases := by
  rcases checkSubstituteReduction_cases h with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · have ht : MetasIn (CtxFree ctx) t := by
      rcases hin with hin | hin
      · exact (metasIn_of_eq_mem hin).2
      · exact (metasIn_of_eq_mem hin).1
    refine CasesFrom.cons ⟨Nat.le_refl _, ?_⟩ CasesFrom.nil
    intro c hc m hm _
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (mem_of_mem_dropDefinition hc)
    rcases mem_freeMetas_substituteNormal _ hm with hm | hm
    · exact ⟨d, hd, hm⟩
    · exact ht m hm
  · have hxt : MetasIn (CtxFree ctx) (GTermPattern.metaVar x : Sig.GTermPattern) ∧
        MetasIn (CtxFree ctx) t := by
      rcases hin with hin | hin
      · exact ⟨fun m hm => freeMetas_of_mem_ctxEqPairs hin (.inl hm),
          fun m hm => freeMetas_of_mem_ctxEqPairs hin (.inr hm)⟩
      · exact ⟨fun m hm => freeMetas_of_mem_ctxEqPairs hin (.inr hm),
          fun m hm => freeMetas_of_mem_ctxEqPairs hin (.inl hm)⟩
    refine CasesFrom.cons ⟨Nat.le_max_left _ _, ?_⟩ CasesFrom.nil
    intro c hc m hm _
    have hc' := mem_of_mem_dropDefinition hc
    change c ∈ _ ++ _ at hc'
    rcases List.mem_append.mp hc' with hc' | hc'
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      rw [List.mem_singleton.mp hd] at hm
      have hm' := Constraint.mem_freeMetas_toNormal _ hm
      rw [freeMetas_eqTerm, List.mem_append] at hm'
      exact hm'.elim (hxt.1 m) (hxt.2 m)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      rcases mem_freeMetas_substituteNormal _ hm with hm | hm
      · exact ⟨d, hd, hm⟩
      · exact hxt.2 m hm

/-- **Renaming a slot names no metavariable the constraint does not have free.** -/
theorem mem_freeMetas_slotMap {s t : TimeMetaId} {c : Constraint Sig} {m : TermMetaId}
    (h : m ∈ (slotMap s t c).freeMetas) : m ∈ c.freeMetas := by
  have hf : ∀ φ : NNFFormula Sig, m ∈ (renameSlotFormula s t φ).freeTermMetas →
      m ∈ φ.freeTermMetas := by
    intro φ hφ
    unfold renameSlotFormula at hφ
    split at hφ
    · obtain ⟨y, hy, hmy⟩ := NNFFormula.mem_freeTermMetas_subst _ _ _ hφ
      simp only [GTermPattern.metas, List.mem_singleton] at hmy
      subst hmy; exact hy
    · exact hφ
  unfold slotMap renameSlotTagged at h
  split at h
  · exact h
  · cases c <;> first | exact hf _ h | exact h

theorem substituteSlot_from {s t : TimeMetaId}
    (h : checkSubstituteSlotReduction next ctx s t = some cases) : CasesFrom next ctx cases := by
  obtain ⟨-, rfl⟩ := checkSubstituteSlotReduction_cases h
  refine CasesFrom.cons ⟨Nat.le_refl _, fun c hc m hm _ => ?_⟩ CasesFrom.nil
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (substituteSlotCtx_subset.1 hc)
  exact ⟨d, hd, mem_freeMetas_slotMap hm⟩

end Checkers

end Tamalean.Core.Refutation.Search
