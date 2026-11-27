module

public import Tamalean.Core.Search.Invariant.Replacements
public import Tamalean.Core.Search.Invariant.NodesOfRegistry
public import Tamalean.Core.Search.Invariant.TakersCover
public import Tamalean.Core.Search.Invariant.SidesRecorded
public import Tamalean.Core.Search.Invariant.Unified
public import Tamalean.Core.Search.Invariant.KULogged
public import Tamalean.Core.Search.Invariant.NoNormalForm
public import Tamalean.Core.Search.Invariant.ChainStarts
public import Tamalean.Core.Search.Invariant.ChainsAtKD
public import Tamalean.Core.Search.Invariant.Followed
public import Tamalean.Core.Search.Invariant.GuardedUniversals
public import Tamalean.Core.Search.Invariant.DecidedFormulas
public import Tamalean.Core.Search.Invariant.BindersOccur
public import Tamalean.Core.Search.Invariant.EvalGuardSim
import Tamalean.Core.Normalized.ConstraintEvalSound
import Tamalean.Core.Search.Invariant.InstanceSim
import Tamalean.Core.Normalized.ConstraintNormalSound
import Tamalean.Core.Normalized.NodeSound

/-!
# Every invariant is kept with the constraints written in normal form

The checker writes what a case adds in normal form (`Supply.case`), and each constraint a
substitution changes (`Constraint.substituteNormal`), as Tamarin keeps the terms of its constraint
systems normal (`substSystem`, `Theory/Constraint/Solver/Reduction.hs`).  So a case is the case as
its pieces and the substitution give it, respelled (`Respelled`): each constraint as it is or in
normal form.  Each field of the invariant is kept respelled (`LocalInv.Respells`), over every
carrier, because the normal form of a constraint (`Constraint.toNormal`) keeps what the field
reads of it:

* its kind, a node's slot, rule and length of instance, an edge, a chain, an ordering and a last
  position, which it leaves as they are (`Constraint.toNormal_cases`): the invariants of the graph;
* the value of each term under every valuation, modulo the carrier's theory
  (`normTerm_eval_normFree`, `Node.toNormal_σ_eval`): the side conditions, the actions, the edges
  and the logged `KU` premises, which are stated over every solution of the context's equations
  modulo the theory, and the equations' solutions themselves (`Respelled.unifies`);
* the shape tests of the scope (`Constraint.passes_toNormal`);
* of a formula, its skeleton and, of each atom, which bound variables it mentions and where its
  argument-wise paths reach them, since the normal form keeps a bound variable where it stands
  (`GTermPattern.normFree`): what the check reads of a universal (`sim_toNormal`), what the
  witness evaluator reads of a quantifier (`esim_toNormal`), and whether every binder occurs.

A normal-form condition (`irreducible`) is written as it is, so whether a context has one is kept
too.
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.TraceEval

variable {Sig : GProtocolSignature} {T : GTheory Sig}

/-! ## A constraint respelled -/

/-- **The normal form of a constraint** is the constraint, or a formula, a sort condition or a
node in normal form. -/
theorem _root_.Tamalean.Core.Refutation.Checker.Constraint.toNormal_cases (T : GTheory Sig)
    (c : Constraint Sig) :
    c.toNormal T = c ∨ (∃ φ, c = .formula φ ∧ c.toNormal T = .formula (φ.toNormal T [])) ∨
      (∃ d, c = .termCondition d ∧ c.toNormal T = .termCondition (d.toNormal T)) ∨
      ∃ s n, c = .node s n ∧ c.toNormal T = .node s (n.toNormal T) := by
  unfold Constraint.toNormal
  by_cases h : (T.constructorStructural || c.argwiseOnly T) = true
  · simp only [h, ↓reduceIte, true_or]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases c with
    | formula φ => exact .inr (.inl ⟨φ, rfl, rfl⟩)
    | termCondition d => exact .inr (.inr (.inl ⟨d, rfl, rfl⟩))
    | node s n => exact .inr (.inr (.inr ⟨s, n, rfl, rfl⟩))
    | _ => exact .inl rfl

/-- **A constraint without a term is written as it is**: an edge, a chain, a last position and a
normal-form condition. -/
theorem toNormal_eq_self_of {c : Constraint Sig} (hf : ∀ φ, c ≠ .formula φ)
    (hs : ∀ d, c ≠ .termCondition d) (hn : ∀ s n, c ≠ .node s n) : c.toNormal T = c := by
  rcases Constraint.toNormal_cases T c with h | ⟨φ, rfl, -⟩ | ⟨d, rfl, -⟩ | ⟨s, n, rfl, -⟩
  · exact h
  · exact absurd rfl (hf φ)
  · exact absurd rfl (hs d)
  · exact absurd rfl (hn s n)

/-- A constraint in normal form is a formula, a sort condition or a node exactly where the
constraint is; any other constraint in normal form is the constraint. -/
theorem eq_of_toNormal_eq {c d : Constraint Sig} (h : c.toNormal T = d) (hf : ∀ φ, d ≠ .formula φ)
    (hs : ∀ e, d ≠ .termCondition e) (hn : ∀ s n, d ≠ .node s n) : c = d := by
  rcases Constraint.toNormal_cases T c with he | ⟨φ, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨s, n, rfl, he⟩
  · exact he ▸ h
  · exact absurd (h ▸ he) (hf _)
  · exact absurd (h ▸ he) (hs _)
  · exact absurd (h ▸ he) (hn _ _)

section Respell

variable {c c' : Constraint Sig}

/-- **A respelled constraint that names no term is the constraint**, and conversely. -/
theorem respell_eq_iff (h : c' = c ∨ c' = c.toNormal T) {d : Constraint Sig}
    (hf : ∀ φ, d ≠ .formula φ) (hs : ∀ e, d ≠ .termCondition e) (hn : ∀ s n, d ≠ .node s n) :
    c' = d ↔ c = d := by
  rcases h with rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun he => eq_of_toNormal_eq he hf hs hn,
      fun he => he ▸ toNormal_eq_self_of (he ▸ hf) (he ▸ hs) (he ▸ hn)⟩

theorem respell_edge_iff (h : c' = c ∨ c' = c.toNormal T) {s t : TimeMetaId} {k l : Nat} :
    c' = .edge s k t l ↔ c = .edge s k t l :=
  respell_eq_iff h (fun _ => nofun) (fun _ => nofun) (fun _ _ => nofun)

theorem respell_chain_iff (h : c' = c ∨ c' = c.toNormal T) {s t : TimeMetaId} {k l : Nat} :
    c' = .chain s k t l ↔ c = .chain s k t l :=
  respell_eq_iff h (fun _ => nofun) (fun _ => nofun) (fun _ _ => nofun)

/-- An ordering respelled is the ordering. -/
theorem respell_ltIdx (h : c' = c ∨ c' = c.toNormal T) {i j : TimeMetaId}
    (hc : c = Constraint.ltIdx i j) : c' = Constraint.ltIdx i j := by
  rcases h with rfl | rfl
  · exact hc
  · rw [hc, Constraint.toNormal_ltIdx]

/-- **A node respelled is a node at its slot**, with its instance as it is or in normal form. -/
theorem respell_node (h : c' = c ∨ c' = c.toNormal T) {s : TimeMetaId} {n : Node Sig}
    (hc : c = .node s n) : ∃ n', c' = .node s n' ∧ (n' = n ∨ n' = n.toNormal T) := by
  rcases h with rfl | rfl
  · exact ⟨n, hc, .inl rfl⟩
  · subst hc
    rw [Constraint.toNormal_node]
    refine ⟨_, rfl, ?_⟩
    split
    · exact .inl rfl
    · exact .inr rfl

/-- **A respelled node is a node respelled.** -/
theorem respell_node_of (h : c' = c ∨ c' = c.toNormal T) {s : TimeMetaId} {n' : Node Sig}
    (hc : c' = .node s n') : ∃ n, c = .node s n ∧ (n' = n ∨ n' = n.toNormal T) := by
  rcases h with rfl | rfl
  · exact ⟨n', hc, .inl rfl⟩
  · rcases Constraint.toNormal_cases T c with he | ⟨φ, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨s₀, n₀, rfl, he⟩
    · exact ⟨n', he ▸ hc, .inl rfl⟩
    · rw [he] at hc; cases hc
    · rw [he] at hc; cases hc
    · rw [he] at hc
      simp only [Constraint.node.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨n₀, rfl, .inr rfl⟩

/-- **A formula respelled is the formula, as it is or in normal form.** -/
theorem respell_formula (h : c' = c ∨ c' = c.toNormal T) {φ : NNFFormula Sig}
    (hc : c = .formula φ) : c' = .formula φ ∨ c' = .formula (φ.toNormal T []) := by
  rcases h with rfl | rfl
  · exact .inl hc
  · subst hc
    rcases Constraint.toNormal_cases T (.formula φ) with he | ⟨ψ, he', he⟩ | ⟨e, he', -⟩ |
        ⟨s, n, he', -⟩
    · exact .inl he
    · cases he'; exact .inr he
    · cases he'
    · cases he'

/-- **A respelled formula is a formula respelled.** -/
theorem respell_formula_of (h : c' = c ∨ c' = c.toNormal T) {ψ : NNFFormula Sig}
    (hc : c' = .formula ψ) : ∃ φ, c = .formula φ ∧ (ψ = φ ∨ ψ = φ.toNormal T []) := by
  rcases h with rfl | rfl
  · exact ⟨ψ, hc, .inl rfl⟩
  · rcases Constraint.toNormal_cases T c with he | ⟨φ, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨s, n, rfl, he⟩
    · exact ⟨ψ, he ▸ hc, .inl rfl⟩
    · rw [he] at hc
      simp only [Constraint.formula.injEq] at hc
      exact ⟨φ, rfl, .inr hc.symm⟩
    · rw [he] at hc; cases hc
    · rw [he] at hc; cases hc

/-- **An equation respelled is an equation of terms of the same values** (`eqTerm_toNormal`). -/
theorem respell_eq (h : c' = c ∨ c' = c.toNormal T) {a b : Sig.GTermPattern}
    (hc : c = .formula (.atom true (.mEq a b))) :
    ∃ a' b', c' = .formula (.atom true (.mEq a' b')) ∧
      ∀ θ : Sig.TermValuation, a'.evalT T θ = a.evalT T θ ∧ b'.evalT T θ = b.evalT T θ := by
  rcases h with rfl | rfl
  · exact ⟨a, b, hc, fun _ => ⟨rfl, rfl⟩⟩
  · subst hc
    obtain ⟨a', b', he, hv⟩ := eqTerm_toNormal T a b
    exact ⟨a', b', he, hv⟩

/-- **An observed action respelled is an observation at the same slot of an action of the same
value.** -/
theorem respell_observed (h : c' = c ∨ c' = c.toNormal T) {B : GActionPattern Sig}
    {j : TimeMetaId} (hc : c = Constraint.observed B j) :
    ∃ B', c' = Constraint.observed B' j ∧ ∀ θ : Sig.TermValuation, B'.evalT T θ = B.evalT T θ := by
  rcases respell_formula h hc with he | he
  · exact ⟨B, he, fun _ => rfl⟩
  · refine ⟨B.normFree T [], he, fun θ => GActionPattern.evalT_normFree T [] B θ⟩

/-- **A sort condition respelled is the condition of the same kind on a term of the same
value** (`sortOn_toNormal`). -/
theorem respell_sort (h : c' = c ∨ c' = c.toNormal T) {d : GTermCondition Sig.toGTermSignature}
    {q : Sig.GTermPattern} (hc : c = .termCondition (sortOn d q)) :
    ∃ q', c' = .termCondition (sortOn d q') ∧
      ∀ θ : Sig.TermValuation, q'.evalT T θ = q.evalT T θ := by
  rcases h with rfl | rfl
  · exact ⟨q, hc, fun _ => rfl⟩
  · subst hc
    obtain ⟨q', he, hv⟩ := sortOn_toNormal T d q
    exact ⟨q', he, hv⟩

/-- **A respelled constraint is a normal-form condition exactly where the constraint is.** -/
theorem respell_isIrreducible (h : c' = c ∨ c' = c.toNormal T) :
    c'.isIrreducible = c.isIrreducible := by
  rcases h with rfl | rfl
  · rfl
  · rcases Constraint.toNormal_cases T c with he | ⟨φ, rfl, he⟩ | ⟨e, rfl, he⟩ | ⟨s, n, rfl, he⟩ <;>
      rw [he] <;> rfl

end Respell

/-! ## A node respelled -/

section NodeRespell

variable {n n' : Node Sig}

theorem nodeRespell_rule (h : n' = n ∨ n' = n.toNormal T) : n'.rule = n.rule := by
  rcases h with rfl | rfl <;> rfl

theorem nodeRespell_length (h : n' = n ∨ n' = n.toNormal T) : n'.inst.length = n.inst.length := by
  rcases h with rfl | rfl
  · rfl
  · simp [Node.toNormal]

/-- **A parameter of a node respelled keeps its value**, modulo the theory. -/
theorem nodeRespell_σ (h : n' = n ∨ n' = n.toNormal T) (θ : Sig.TermValuation) (m : TermMetaId) :
    T.normTerm ((n'.σ m).eval θ) = T.normTerm ((n.σ m).eval θ) := by
  rcases h with rfl | rfl
  · rfl
  · exact Node.toNormal_σ_eval T θ n m

/-- A fact of the rule under a node respelled has its value under the node. -/
theorem nodeRespell_fact (h : n' = n ∨ n' = n.toNormal T) (F : GFactPattern Sig)
    (θ : Sig.TermValuation) : (F.subst n'.σ).evalT T θ = (F.subst n.σ).evalT T θ := by
  rw [GFactPattern.evalT_subst, GFactPattern.evalT_subst]
  exact GFactPattern.evalT_congr_normal T F fun m _ => nodeRespell_σ h θ m

/-- An action of the rule under a node respelled has its value under the node. -/
theorem nodeRespell_action (h : n' = n ∨ n' = n.toNormal T) (A : GActionPattern Sig)
    (θ : Sig.TermValuation) : (A.subst n'.σ).evalT T θ = (A.subst n.σ).evalT T θ := by
  rw [GActionPattern.evalT_subst, GActionPattern.evalT_subst]
  exact GActionPattern.evalT_congr_normal T A fun m _ => nodeRespell_σ h θ m

end NodeRespell

/-! ## A context respelled -/

section Respelled

variable {C C' : Ctx Sig}

/-- **Every solution of the equations of a context respelled solves those of the context**: an
equation respelled has sides of the same values. -/
theorem Respelled.unifies (hC : Respelled T C C') {θ : Sig.TermValuation} (h : Unifies T θ C') :
    Unifies T θ C := fun a b hab => by
  obtain ⟨c', hc', he⟩ := hC.fwd _ hab
  obtain ⟨a', b', rfl, hv⟩ := respell_eq he rfl
  rw [← (hv θ).1, ← (hv θ).2]
  exact h a' b' hc'

/-- A node of a context is one of the context respelled, at its slot, respelled. -/
theorem Respelled.node (hC : Respelled T C C') {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ C) :
    ∃ n', Constraint.node s n' ∈ C' ∧ (n' = n ∨ n' = n.toNormal T) := by
  obtain ⟨c', hc', he⟩ := hC.fwd _ h
  obtain ⟨n', rfl, hn⟩ := respell_node he rfl
  exact ⟨n', hc', hn⟩

/-- A node of a context respelled is one of the context, respelled. -/
theorem Respelled.node_of (hC : Respelled T C C') {s : TimeMetaId} {n' : Node Sig}
    (h : Constraint.node s n' ∈ C') :
    ∃ n, Constraint.node s n ∈ C ∧ (n' = n ∨ n' = n.toNormal T) := by
  obtain ⟨c, hc, he⟩ := hC.bwd _ h
  obtain ⟨n, rfl, hn⟩ := respell_node_of he rfl
  exact ⟨n, hc, hn⟩

theorem Respelled.edge (hC : Respelled T C C') {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.edge s k t l ∈ C) : Constraint.edge s k t l ∈ C' := by
  obtain ⟨c', hc', he⟩ := hC.fwd _ h
  exact (respell_edge_iff he).mpr rfl ▸ hc'

theorem Respelled.edge_of (hC : Respelled T C C') {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.edge s k t l ∈ C') : Constraint.edge s k t l ∈ C := by
  obtain ⟨c, hc, he⟩ := hC.bwd _ h
  exact (respell_edge_iff he).mp rfl ▸ hc

theorem Respelled.chain (hC : Respelled T C C') {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.chain s k t l ∈ C) : Constraint.chain s k t l ∈ C' := by
  obtain ⟨c', hc', he⟩ := hC.fwd _ h
  exact (respell_chain_iff he).mpr rfl ▸ hc'

theorem Respelled.chain_of (hC : Respelled T C C') {s t : TimeMetaId} {k l : Nat}
    (h : Constraint.chain s k t l ∈ C') : Constraint.chain s k t l ∈ C := by
  obtain ⟨c, hc, he⟩ := hC.bwd _ h
  exact (respell_chain_iff he).mp rfl ▸ hc

theorem Respelled.observed (hC : Respelled T C C') {B : GActionPattern Sig} {j : TimeMetaId}
    (h : Constraint.observed B j ∈ C) :
    ∃ B', Constraint.observed B' j ∈ C' ∧ ∀ θ : Sig.TermValuation, B'.evalT T θ = B.evalT T θ := by
  obtain ⟨c', hc', he⟩ := hC.fwd _ h
  obtain ⟨B', rfl, hv⟩ := respell_observed he rfl
  exact ⟨B', hc', hv⟩

theorem Respelled.orderedIn (hC : Respelled T C C') {j s : TimeMetaId} (h : OrderedIn C j s) :
    OrderedIn C' j s := by
  rcases h with h | ⟨k, l, h | h⟩
  · obtain ⟨c', hc', he⟩ := hC.fwd _ h
    exact .inl (respell_ltIdx he rfl ▸ hc')
  · exact .inr ⟨k, l, .inl (hC.edge h)⟩
  · exact .inr ⟨k, l, .inr (hC.chain h)⟩

/-- **An invariant whose goodness reads no context and survives the normal form is kept
respelled.** -/
theorem LocalInv.respells_of_pointwise {I : LocalInv Sig}
    (hctx : ∀ {C D : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good D c)
    (hn : ∀ {C : Ctx Sig} {c : Constraint Sig}, I.Good C c → I.Good C (c.toNormal T)) :
    I.Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    rcases he with rfl | rfl
    · exact hctx (h _ hc)
    · exact hctx (hn (h _ hc))⟩

/-- **An invariant of formulas whose test survives the normal form is kept respelled.** -/
theorem LocalInv.ofFormulas_respells {ok : NNFFormula Sig → Bool}
    {hatom : ∀ b a, ok (.atom b a) = true}
    (hok : ∀ φ, ok φ = true → ok (φ.toNormal T []) = true) :
    (LocalInv.ofFormulas ok hatom).Respells T :=
  ⟨fun hC h c' hc' ψ hψ => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    obtain ⟨φ, rfl, he' | he'⟩ := respell_formula_of he hψ <;> rw [he']
    · exact h _ hc φ rfl
    · exact hok φ (h _ hc φ rfl)⟩

end Respelled

/-! ## The formulas' skeletons -/

/-- A bound variable is a variable of a term exactly where it is one of the action so read. -/
theorem listAgree_actionNormFree (T : GTheory Sig) (bound : List TermMetaId)
    (A : GActionPattern Sig) : ListAgree bound A.metas (A.normFree T bound).metas := by
  intro u hu
  cases A with
  | Fresh t | K t | KU t => exact (mem_metas_normFree_iff_of_bound T hu).symm
  | ProtoAction a args =>
      simp only [GActionPattern.normFree, GActionPattern.metas_ProtoAction, List.mem_flatMap,
        List.mem_map]
      constructor
      · rintro ⟨t, ht, hm⟩
        exact ⟨_, ⟨t, ht, rfl⟩, mem_metas_normFree_of_bound T hu hm⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hm⟩
        exact ⟨t, ht, mem_metas_normFree T bound hm⟩

theorem guardKind_normFree (T : GTheory Sig) (bound : List TermMetaId) (A : GActionPattern Sig) :
    guardKind (A.normFree T bound) = guardKind A := by
  cases A <;> rfl

/-- **An atom in normal form agrees with the atom on the bound variables.** -/
theorem atomAgree_toNormal (T : GTheory Sig) (bound : List TermMetaId) (Tm : List TimeMetaId) :
    ∀ a : FormulaAtom Sig, AtomAgree bound Tm a (a.toNormal T bound)
  | .action G _ => ⟨(guardKind_normFree T bound G).symm, listAgree_actionNormFree T bound G,
      TAgree.refl _ _⟩
  | .mEq _ _ => ⟨fun _ hu => (mem_metas_normFree_iff_of_bound T hu).symm,
      fun _ hu => (mem_metas_normFree_iff_of_bound T hu).symm⟩
  | .tEq _ _ => .inl ⟨TAgree.refl _ _, TAgree.refl _ _⟩
  | .tLt _ _ => ⟨TAgree.refl _ _, TAgree.refl _ _⟩

/-- **A formula in normal form has the formula's skeleton, and its atoms agree on the bound
variables**: the normal form keeps a bound variable where it stands. -/
theorem sim_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId) (Tm : List TimeMetaId),
      Sim bound Tm φ (φ.toNormal T bound)
  | .tt, _, _ => .tt _ _
  | .ff, _, _ => .ff _ _
  | .atom b a, bound, Tm => .atom b (atomAgree_toNormal T bound Tm a)
  | .and l r, bound, Tm => .and (sim_toNormal T l bound Tm) (sim_toNormal T r bound Tm)
  | .or l r, bound, Tm => .or (sim_toNormal T l bound Tm) (sim_toNormal T r bound Tm)
  | .allM s x f, bound, Tm => .allM s x (sim_toNormal T f (x :: bound) Tm)
  | .exM s x f, bound, Tm => .exM s x (sim_toNormal T f (x :: bound) Tm)
  | .allT i f, bound, Tm => .allT i (sim_toNormal T f bound (i :: Tm))
  | .exT i f, bound, Tm => .exT i (sim_toNormal T f bound (i :: Tm))

/-! ## Each field of the invariant, respelled -/

/-- **The shape tests**: a constraint in normal form passes them where the constraint does
(`Constraint.passes_toNormal`). -/
theorem shape_respells (T : GTheory Sig) : (shapeInv (ShapeTest.scope (Sig := Sig))).Respells T :=
  LocalInv.respells_of_pointwise (fun h => h)
    fun h => Constraint.passes_toNormal DataPass.scope T h

/-- **Nodes of the registry**: a node respelled is of the node's rule. -/
theorem nodesOfRegistry_respells (registry : GRuleRegistry Sig) (T : GTheory Sig) :
    (nodesOfRegistryInv registry).Respells T :=
  ⟨fun hC h c' hc' s n' he => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨n, rfl, hn⟩ := respell_node_of hr he
    rw [nodeRespell_rule hn]
    exact h _ hc s n rfl⟩

/-- **Instances cover their rules' parameters**: a node respelled has the node's rule and the
length of its instance. -/
theorem takersCover_respells (T : GTheory Sig) : (takersCoverInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' s n' he m hm => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨n, rfl, hn⟩ := respell_node_of hr he
    rw [nodeRespell_rule hn] at hm
    rw [nodeRespell_length hn]
    exact h _ hc s n rfl m hm⟩

/-- **Side conditions recorded**: a node respelled has the node's side conditions and the values
of its parameters, its sort conditions are respelled to conditions on terms of the same values,
and every solution of the context respelled solves the context. -/
theorem sidesRecorded_respells (T : GTheory Sig) : (sidesRecordedInv T).Respells T :=
  ⟨fun {C C'} hC h => by
    refine holds_sidesRecordedInv.mpr fun s n' hn' d hd => ?_
    obtain ⟨n, hn, hr⟩ := hC.node_of hn'
    rw [nodeRespell_rule hr] at hd
    have := holds_sidesRecordedInv.mp h s n hn d hd
    rcases d with (p | p) <;> cases p <;> simp only [SideRecorded] at this ⊢
    all_goals
      obtain ⟨hm, q, hq, hu⟩ := this
      refine ⟨by rw [nodeRespell_length hr]; exact hm, ?_⟩
      first
        | (obtain ⟨c', hc', he⟩ := hC.fwd _ hq
           obtain ⟨q', rfl, hv⟩ := respell_sort (d := .isFresh q) he rfl
           refine ⟨q', hc', fun θ hθ => ?_⟩
           rw [hv θ, ← hu θ (hC.unifies hθ)]
           exact nodeRespell_σ hr θ _)
        | (obtain ⟨c', hc', he⟩ := hC.fwd _ hq
           obtain ⟨q', rfl, hv⟩ := respell_sort (d := .isConst q) he rfl
           refine ⟨q', hc', fun θ hθ => ?_⟩
           rw [hv θ, ← hu θ (hC.unifies hθ)]
           exact nodeRespell_σ hr θ _)⟩

/-- **Actions observed and edges joined**: a node respelled has the node's actions with their
values, an observation respelled observes an action of the same value at the same slot, an edge
respelled is the edge, between the nodes respelled, and every solution of the context respelled
solves the context. -/
theorem unified_respells (T : GTheory Sig) : (unifiedInv T).Respells T :=
  ⟨fun {C C'} hC h => by
    have hu := holds_unifiedInv.mp h
    refine holds_unifiedInv.mpr ⟨fun s k t l he => ?_, fun s n' hn' A' hA' => ?_⟩
    · obtain ⟨n, m, F, G, hn, hm, hF, hG, hFG⟩ := hu.1 s k t l (hC.edge_of he)
      obtain ⟨n', hn', hrn⟩ := hC.node hn
      obtain ⟨m', hm', hrm⟩ := hC.node hm
      obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hF
      obtain ⟨G₀, hG₀, rfl⟩ := Option.map_eq_some_iff.mp hG
      refine ⟨n', m', F₀.subst n'.σ, G₀.subst m'.σ, hn', hm', ?_, ?_, fun θ hθ => ?_⟩
      · show (n'.rule.rule.conclusions[k]?).map _ = _
        rw [nodeRespell_rule hrn, hF₀]
        rfl
      · show (m'.rule.rule.premises[l]?).map _ = _
        rw [nodeRespell_rule hrm, hG₀]
        rfl
      · rw [nodeRespell_fact hrn, nodeRespell_fact hrm]
        exact hFG θ (hC.unifies hθ)
    · obtain ⟨n, hn, hr⟩ := hC.node_of hn'
      obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA'
      rw [nodeRespell_rule hr] at hA₀
      obtain ⟨B, hB, hAB⟩ := hu.2 s n hn _ (List.mem_map_of_mem hA₀)
      obtain ⟨B', hB', hv⟩ := hC.observed hB
      refine ⟨B', hB', fun θ hθ => ?_⟩
      rw [nodeRespell_action hr, hv θ]
      exact hAB θ (hC.unifies hθ)⟩

/-- **`KU` premises logged before their node**: a node respelled has the node's `KU` premises with
their values, an observation respelled observes an action of the same value at the same slot, an
ordering, an edge and a chain respelled are themselves, and every solution of the context
respelled solves the context. -/
theorem kuLogged_respells (T : GTheory Sig) : (kuLoggedInv T).Respells T :=
  ⟨fun {C C'} hC h => by
    refine holds_kuLoggedInv.mpr fun s n' hn' l t' hl => ?_
    obtain ⟨n, hn, hr⟩ := hC.node_of hn'
    obtain ⟨P₀, hP₀, hP⟩ := Option.map_eq_some_iff.mp hl
    rw [nodeRespell_rule hr] at hP₀
    have hP' : P₀.subst n'.σ = .KU t' := hP
    cases P₀ <;> simp only [GFactPattern.subst, reduceCtorEq, GFactPattern.KU.injEq] at hP'
    rename_i u
    subst hP'
    obtain ⟨B, j, hB, hu, ho⟩ := holds_kuLoggedInv.mp h s n hn l (u.subst n.σ)
      (by show (n.rule.rule.premises[l]?).map _ = _; rw [hP₀]; rfl)
    obtain ⟨B', hB', hv⟩ := hC.observed hB
    refine ⟨B', j, hB', fun θ hθ => ?_, hC.orderedIn ho⟩
    rw [hv θ]
    have := nodeRespell_action hr (.KU u) θ
    simp only [GActionPattern.subst] at this
    rw [this]
    exact hu θ (hC.unifies hθ)⟩

/-- **No normal-form condition**: the normal form makes no constraint one and keeps one as it
is. -/
theorem noNormalForm_respells (T : GTheory Sig) : (noNormalFormInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    exact (respell_isIrreducible he).trans (h c hc)⟩

/-- **Chains start at deconstructions**: a chain respelled is the chain, and a node respelled has
the node's rule. -/
theorem chainStarts_respells (T : GTheory Sig) : (chainStartsInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' s k t l he => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨n, hn, hs⟩ := h c hc s k t l ((respell_chain_iff hr).mp he)
    obtain ⟨n', hn', hrn⟩ := hC.node hn
    exact ⟨n', hn', (nodeRespell_rule hrn).symm ▸ hs⟩⟩

/-- **Chains run between `KD` positions**: a chain respelled is the chain, and a node respelled has
the node's rule. -/
theorem chainsAtKD_respells (T : GTheory Sig) : (chainsAtKDInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' s k t l he => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨⟨n, hn, hk⟩, m, hm, hl⟩ := h c hc s k t l ((respell_chain_iff hr).mp he)
    obtain ⟨n', hn', hrn⟩ := hC.node hn
    obtain ⟨m', hm', hrm⟩ := hC.node hm
    refine ⟨⟨n', hn', ?_⟩, m', hm', ?_⟩
    · unfold ConcludesKDAt; rw [nodeRespell_rule hrn]; exact hk
    · unfold KDPremiseAt; rw [nodeRespell_rule hrm]; exact hl⟩

/-- **Steps without actions followed**: a node respelled has the node's rule, and an edge and a
chain respelled are themselves. -/
theorem followed_respells (T : GTheory Sig) : (followedInv (Sig := Sig)).Respells T :=
  ⟨fun hC h c' hc' s n' he ha hkd => by
    obtain ⟨c, hc, hr⟩ := hC.bwd c' hc'
    obtain ⟨n, rfl, hn⟩ := respell_node_of hr he
    rw [nodeRespell_rule hn] at ha hkd
    obtain ⟨k, t, l, h' | h'⟩ := h _ hc s n rfl ha hkd
    · exact ⟨k, t, l, .inl (hC.edge h')⟩
    · exact ⟨k, t, l, .inr (hC.chain h')⟩⟩

/-- **Universals decided**: a formula in normal form has the formula's skeleton and its atoms
agree on the bound variables (`sim_toNormal`), which is what the check reads of a universal. -/
theorem guarded_respells (T : GTheory Sig) : (guardedInv (Sig := Sig)).Respells T :=
  LocalInv.ofFormulas_respells fun φ h => by
    rw [← (sim_toNormal T φ [] []).universalsDecided_eq]
    exact h

/-- **Formulas decided**: a formula in normal form is read by the witness evaluator as the formula
is (`esim_toNormal`). -/
theorem decided_respells (T : GTheory Sig) (adj : Bool) :
    (decidedInv T adj).Respells T :=
  LocalInv.ofFormulas_respells fun φ h => by
    simp only [decidedOK, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | h
    · exact .inl ((esim_toNormal T φ [] []).decidesB_eq ▸ h)
    · obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h.2
      obtain ⟨k, rfl, -, -⟩ := Witness.adjacentSlots?_eq_some hab
      exact .inr ⟨h.1, by simpa [NNFFormula.toNormal, FormulaAtom.toNormal] using h.2⟩

/-- **Binders occur**: a formula in normal form keeps every bound variable where it stands
(`sim_toNormal`). -/
theorem binders_respells (T : GTheory Sig) : (bindersInv (Sig := Sig)).Respells T :=
  LocalInv.ofFormulas_respells fun φ h => by
    rw [← (sim_toNormal T φ [] []).bindersOccur_eq]
    exact h

end Tamalean.Core.Refutation.Search
