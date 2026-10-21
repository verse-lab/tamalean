import Tamalean.Core.Search.Invariant.GuardedUniversals
import Tamalean.Core.Search.Invariant.SidesRecorded

/-!
# The solutions of a context's equations

A context keeps its equations and does not substitute them: a reader resolves them when it looks,
by the definitions the equations give (`ctxDefs`, `resolveN`, `OpenEquality.lean`).  Which
equation becomes a definition depends on the order the context records them in, and a
substitution (`Reduction.substitute`) can change it.  So two facts equal after the definitions of
one context need not be after those of the next: where the context defines `?x` as `f(?w)`, an
equation `f(?z') = ?x` added later is no definition, and `F(f(?z'))` and `F(?x)` differ after the
definitions until the equation is decomposed.

What does not depend on that choice is **solving** the equations: a valuation `θ`, a ground term
for every metavariable, solves the context (`Unifies`) when it gives the two sides of every
positive equation one value.  Two facts with one value under every such `θ` (`FactsUnified`)
have it whatever the definitions are, and keep it when the context grows (the solutions only
become fewer) or when it substitutes a definition (a solution of the substituted context, which
keeps the defining equation, does not see the substitution).  That is the form the invariant of
reached contexts carries for its edges and its nodes' actions (`EdgesUnified`, `ActionsUnified`,
`Invariant/Unified.lean`).

Three facts connect it to the definitions and to the unifications the checker runs:

* **A solution does not see the definitions** (`eval_resolveN_of_unifies`): every definition is
  an orientation of a part of an equation of the context (`ctxEqPairs`), which a solution solves,
  so substituting the definitions, any number of times, changes no value under it.  It needs
  neither that the definitions are acyclic nor that the resolution reaches its fixed point; and
  the resolution is one substitution, whatever the definitions (`resolveN_eq_subst`), which the
  construction's reading of a leaf after its definitions rests on.
* **What a unification keeps makes its two patterns one** (`unifyTerm_equates`,
  `unifyFact_equates`, `unifyPartsN_equates`): under a solution of the equations it keeps, the
  rule's pattern, under the instance it found, has the goal's value.  The converse of
  `unifyTerm_sound`, which goes from values to what the unification finds.
* **Two patterns without destructors equal as open terms over a structural carrier have one
  value** (`eval_eq_of_openEq`), so that, in the scope, the comparison of the solved check and
  of the rewriting by `normalize` is one of values.

Values, and not patterns, are compared.  `Unifies` is the form in the free term algebra, which
suffices over a structural
carrier without variants and groups, the scope of the completeness statements.  A later
equational theory replaces it by its semantic version, the two sides' values equal modulo the
theory; the lemmas about each reduction keep their structure.
-/

namespace Tamalean.Core

/-! ## Substitutions compose -/

namespace GTermPattern

variable {TSig : GTermSignature}

/-- **Two substitutions in a row are one**: the second applied to what the first gives. -/
theorem subst_subst (σ τ : TermMetaId → GTermPattern TSig) :
    ∀ p : GTermPattern TSig, (p.subst σ).subst τ = p.subst fun m => (σ m).subst τ := by
  intro p
  induction p using inductionOn with
  | metaVar m => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [subst_func, List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

/-- **A substitution reads only the pattern's metavariables.** -/
theorem subst_congr {σ τ : TermMetaId → GTermPattern TSig} :
    ∀ p : GTermPattern TSig, (∀ m ∈ p.metas, σ m = τ m) → p.subst σ = p.subst τ := by
  intro p
  induction p using inductionOn with
  | metaVar m => intro h; exact h m (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [subst_func]
      congr 1
      exact List.map_congr_left fun q hq =>
        ih q hq fun m hm => h m (by simp only [metas_func, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

/-- Substituting every metavariable by itself changes nothing. -/
theorem subst_metaVar_self : ∀ p : GTermPattern TSig, p.subst .metaVar = p := by
  intro p
  induction p using inductionOn with
  | metaVar m => rfl
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [subst_func]
      congr 1
      conv => rhs; rw [← List.map_id args]
      exact List.map_congr_left fun q hq => ih q hq

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

theorem subst_subst (σ τ : TermMetaId → Sig.GTermPattern) (F : GFactPattern Sig) :
    (F.subst σ).subst τ = F.subst fun m => (σ m).subst τ := by
  cases F <;> simp [subst, GTermPattern.subst_subst, List.map_map, Function.comp_def]

theorem subst_congr {σ τ : TermMetaId → Sig.GTermPattern} (F : GFactPattern Sig)
    (h : ∀ m ∈ F.metas, σ m = τ m) : F.subst σ = F.subst τ := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [subst]
      rw [GTermPattern.subst_congr t fun m hm => h m (by simpa using hm)]
  | ProtoFact s args =>
      simp only [subst]
      congr 1
      exact List.map_congr_left fun q hq => GTermPattern.subst_congr q fun m hm =>
        h m (by simp only [metas_ProtoFact, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

end GFactPattern

namespace GActionPattern

variable {Sig : GProtocolSignature}

theorem subst_subst (σ τ : TermMetaId → Sig.GTermPattern) (A : GActionPattern Sig) :
    (A.subst σ).subst τ = A.subst fun m => (σ m).subst τ := by
  cases A <;> simp [subst, GTermPattern.subst_subst, List.map_map, Function.comp_def]

theorem subst_congr {σ τ : TermMetaId → Sig.GTermPattern} (A : GActionPattern Sig)
    (h : ∀ m ∈ A.metas, σ m = τ m) : A.subst σ = A.subst τ := by
  cases A with
  | Fresh t | K t | KU t =>
      simp only [subst]
      rw [GTermPattern.subst_congr t fun m hm => h m (by simpa using hm)]
  | ProtoAction s args =>
      simp only [subst]
      congr 1
      exact List.map_congr_left fun q hq => GTermPattern.subst_congr q fun m hm =>
        h m (by simp only [metas_ProtoAction, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

end GActionPattern

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The resolution after definitions is one substitution -/

/-- A pattern the definitions' substitution leaves as it is stays so, however often it is
applied. -/
theorem iterate_subst_fixed {σ : TermMetaId → Sig.GTermPattern} {p : Sig.GTermPattern}
    (h : p.subst σ = p) : ∀ k, (fun q => q.subst σ)^[k] p = p
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, h, iterate_subst_fixed h k]

/-- **`resolveN` is the definitions' substitution iterated**: it stops early only at a pattern the
substitution leaves as it is, which every further round would leave too. -/
theorem resolveN_eq_iterate (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (k : Nat) (p : Sig.GTermPattern),
      resolveN defs k p = (fun q => q.subst (defsSubst defs))^[k] p
  | 0, p => rfl
  | k + 1, p => by
      simp only [resolveN]
      split
      · rename_i h
        rw [Function.iterate_succ_apply, h, iterate_subst_fixed h k]
      · rw [Function.iterate_succ_apply, resolveN_eq_iterate defs k]

/-- A substitution iterated is one substitution: that of the metavariables iterated. -/
theorem iterate_subst_eq (σ : TermMetaId → Sig.GTermPattern) :
    ∀ (k : Nat) (p : Sig.GTermPattern),
      (fun q => q.subst σ)^[k] p = p.subst fun m => (fun q => q.subst σ)^[k] (.metaVar m)
  | 0, p => (GTermPattern.subst_metaVar_self p).symm
  | k + 1, p => by
      simp only [Function.iterate_succ_apply]
      rw [iterate_subst_eq σ k, GTermPattern.subst_subst]
      congr 1
      funext m
      exact (iterate_subst_eq σ k (σ m)).symm

/-- **`resolveN` is one substitution**, whatever the definitions: each metavariable resolved. -/
theorem resolveN_eq_subst (defs : List (TermMetaId × Sig.GTermPattern)) (k : Nat)
    (p : Sig.GTermPattern) :
    resolveN defs k p = p.subst fun m => resolveN defs k (.metaVar m) := by
  rw [resolveN_eq_iterate, iterate_subst_eq]
  congr 1
  funext m
  exact (resolveN_eq_iterate defs k _).symm

/-! ## The expansion has the context's equations and observations -/

/-- **A positive atom of the expansion that is no ordering is one of the context**: a node's record
has no formula, and what an edge or a chain adds is an ordering. -/
theorem mem_of_mem_expand_atom {ctx : Ctx Sig} {a : FormulaAtom Sig} (ha : ∀ i j, a ≠ .tLt i j)
    (h : Constraint.formula (.atom true a) ∈ ctx.expand) :
    Constraint.formula (.atom true a) ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨s, n, -, h⟩ | ⟨s, k, t, l, -, he⟩
  · exact h
  · simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append, List.mem_flatMap,
      List.mem_map, false_or] at h
    rcases h with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
    · cases F <;> simp [Node.recordPremise] at hF
    · cases hF
  · simp only [Constraint.ltIdx, Constraint.formula.injEq, NNFFormula.atom.injEq, true_and] at he
    exact absurd he (ha s t)

/-- A positive atom of the context is one of its expansion. -/
theorem mem_expand_of_mem_atom {ctx : Ctx Sig} {b : Bool} {a : FormulaAtom Sig}
    (h : Constraint.formula (.atom b a) ∈ ctx) : Constraint.formula (.atom b a) ∈ ctx.expand :=
  Ctx.mem_expand_of_mem h rfl

/-- An action the expansion observes is one the context observes. -/
theorem observed_of_mem_expand {ctx : Ctx Sig} {A : GActionPattern Sig} {s : TimeMetaId}
    (h : Constraint.observed A s ∈ ctx.expand) : Constraint.observed A s ∈ ctx :=
  mem_of_mem_expand_atom (fun _ _ => nofun) h

/-! ## The nodes of an instance, of a substitution and of a rewriting -/

/-- A pattern of a rule, under the node of an instance of the rule, is the pattern under the
instance. -/
theorem Node.subst_ofSubst {lr : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern}
    {F : GFactPattern Sig} (hF : ∀ x ∈ F.metas, x ∈ lr.rule.params) :
    F.subst (Node.ofSubst lr θ).σ = F.subst θ :=
  GFactPattern.subst_congr F fun x hx => Node.ofSubst_σ (hF x hx)

/-- **The conclusion of the node of an instance is the rule's under the instance.** -/
theorem Node.conclusion?_ofSubst (lr : GLawfulProtocolRule Sig)
    (θ : TermMetaId → Sig.GTermPattern) (k : Nat) :
    (Node.ofSubst lr θ).conclusion? k = (lr.rule.conclusions[k]?).map (·.subst θ) := by
  show (lr.rule.conclusions[k]?).map (·.subst (Node.ofSubst lr θ).σ) = _
  cases hC : lr.rule.conclusions[k]? with
  | none => rfl
  | some C =>
      simp only [Option.map_some]
      exact congrArg some (Node.subst_ofSubst
        (Node.mem_params_of_conclusion (n := Node.ofSubst lr θ) (List.mem_of_getElem? hC)))

/-- **The premise of the node of an instance is the rule's under the instance.** -/
theorem Node.premise?_ofSubst (lr : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern)
    (l : Nat) : (Node.ofSubst lr θ).premise? l = (lr.rule.premises[l]?).map (·.subst θ) := by
  show (lr.rule.premises[l]?).map (·.subst (Node.ofSubst lr θ).σ) = _
  cases hP : lr.rule.premises[l]? with
  | none => rfl
  | some P =>
      simp only [Option.map_some]
      exact congrArg some (Node.subst_ofSubst
        (Node.mem_params_of_premise (n := Node.ofSubst lr θ) (List.mem_of_getElem? hP)))

/-- **The actions of the node of an instance are the rule's under the instance.** -/
theorem Node.actions_ofSubst (lr : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) :
    (Node.ofSubst lr θ).actions = lr.rule.actions.map (·.subst θ) := by
  simp only [Node.actions]
  exact List.map_congr_left fun A hA => GActionPattern.subst_congr A fun x hx =>
    Node.ofSubst_σ (Node.mem_params_of_action (n := Node.ofSubst lr θ) hA x hx)

/-- The premise of a node at a position of its premises' list, with its index. -/
theorem Node.premise?_of_mem_zipIdx {n : Node Sig} {P : GFactPattern Sig} {l : Nat}
    (h : (P, l) ∈ n.premises.zipIdx) : n.premise? l = some P := by
  have := List.mem_zipIdx_iff_getElem?.mp h
  simp only [Node.premises, List.getElem?_map] at this
  exact this

/-- **A parameter of a node whose instance is substituted by `ρ` has its value under a valuation
that does not see `ρ`**: inside the instance its pattern is substituted, beyond it both stand for
the parameter itself. -/
theorem Node.eval_subst_σ {θ : Sig.TermValuation} {ρ : TermMetaId → Sig.GTermPattern}
    (hρ : ∀ m, (ρ m).eval θ = θ m) (n : Node Sig) (m : TermMetaId) :
    ((n.subst ρ).σ m).eval θ = (n.σ m).eval θ := by
  simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some p =>
      simp only [Option.map_some, Option.getD_some, GTermPattern.eval_subst]
      congr 1
      funext x
      exact hρ x

/-- **A parameter of a node whose instance is rewritten keeps its value**, where the rewriting
keeps the value of every pattern of the instance. -/
theorem Node.eval_replaceP_σ {θ : Sig.TermValuation} {p q : Sig.GTermPattern} (n : Node Sig)
    (h : ∀ P ∈ n.inst, (P.replaceP p q).eval θ = P.eval θ) (m : TermMetaId) :
    ((n.replaceP p q).σ m).eval θ = (n.σ m).eval θ := by
  simp only [Node.σ, Node.replaceP, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some P => exact h P (List.mem_of_getElem? hm)

/-- A fact of a node whose instance is substituted by `ρ` has, under a valuation that does not
see `ρ`, the value it has of the node itself. -/
theorem Node.eval_fact_subst {θ : Sig.TermValuation} {ρ : TermMetaId → Sig.GTermPattern}
    (hρ : ∀ m, (ρ m).eval θ = θ m) (n : Node Sig) (F : GFactPattern Sig) :
    (F.subst (n.subst ρ).σ).eval θ = (F.subst n.σ).eval θ := by
  rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
  congr 1
  funext m
  exact Node.eval_subst_σ hρ n m

/-- An action of a node whose instance is substituted by `ρ` has, under a valuation that does not
see `ρ`, the value it has of the node itself. -/
theorem Node.eval_action_subst {θ : Sig.TermValuation} {ρ : TermMetaId → Sig.GTermPattern}
    (hρ : ∀ m, (ρ m).eval θ = θ m) (n : Node Sig) (A : GActionPattern Sig) :
    (A.subst (n.subst ρ).σ).eval θ = (A.subst n.σ).eval θ := by
  rw [GActionPattern.eval_subst, GActionPattern.eval_subst]
  congr 1
  funext m
  exact Node.eval_subst_σ hρ n m

/-- A fact of a node whose instance is rewritten keeps its value, where the rewriting keeps the
value of every pattern of the instance. -/
theorem Node.eval_fact_replaceP {θ : Sig.TermValuation} {p q : Sig.GTermPattern} (n : Node Sig)
    (h : ∀ P ∈ n.inst, (P.replaceP p q).eval θ = P.eval θ) (F : GFactPattern Sig) :
    (F.subst (n.replaceP p q).σ).eval θ = (F.subst n.σ).eval θ := by
  rw [GFactPattern.eval_subst, GFactPattern.eval_subst]
  congr 1
  funext m
  exact Node.eval_replaceP_σ n h m

/-- An action of a node whose instance is rewritten keeps its value, where the rewriting keeps the
value of every pattern of the instance. -/
theorem Node.eval_action_replaceP {θ : Sig.TermValuation} {p q : Sig.GTermPattern} (n : Node Sig)
    (h : ∀ P ∈ n.inst, (P.replaceP p q).eval θ = P.eval θ) (A : GActionPattern Sig) :
    (A.subst (n.replaceP p q).σ).eval θ = (A.subst n.σ).eval θ := by
  rw [GActionPattern.eval_subst, GActionPattern.eval_subst]
  congr 1
  funext m
  exact Node.eval_replaceP_σ n h m

/-- **The conclusion of a renamed node is the node's, renamed** (`Constraint.rename`). -/
theorem Node.conclusion?_rename (n : Node Sig) (σ : TermMetaId → Sig.GTermPattern) (k : Nat) :
    (Node.ofSubst n.rule fun m => (n.σ m).subst σ).conclusion? k =
      (n.conclusion? k).map (·.subst σ) := by
  rw [Node.conclusion?_ofSubst]
  simp only [Node.conclusion?, Option.map_map]
  congr 1
  funext C
  exact (GFactPattern.subst_subst _ _ C).symm

/-- **The premise of a renamed node is the node's, renamed.** -/
theorem Node.premise?_rename (n : Node Sig) (σ : TermMetaId → Sig.GTermPattern) (l : Nat) :
    (Node.ofSubst n.rule fun m => (n.σ m).subst σ).premise? l =
      (n.premise? l).map (·.subst σ) := by
  rw [Node.premise?_ofSubst]
  simp only [Node.premise?, Option.map_map]
  congr 1
  funext C
  exact (GFactPattern.subst_subst _ _ C).symm

/-- **The actions of a renamed node are the node's, renamed.** -/
theorem Node.actions_rename (n : Node Sig) (σ : TermMetaId → Sig.GTermPattern) :
    (Node.ofSubst n.rule fun m => (n.σ m).subst σ).actions = n.actions.map (·.subst σ) := by
  rw [Node.actions_ofSubst]
  simp only [Node.actions, List.map_map]
  exact List.map_congr_left fun A _ => (GActionPattern.subst_subst _ _ A).symm

end Tamalean.Core.Refutation.Checker

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Unifiers -/

/-- **`θ` solves the context's equations**: a ground substitution, a value for every
metavariable, that gives the two sides of every positive equation of the context one value, in
the free term algebra.

This is **the one definition a later equational theory replaces** by its semantic version: every
valuation that satisfies the equations modulo the theory (the two sides' normal forms equal).
Over a structural carrier without variants and groups, the scope of the completeness statements,
the free algebra suffices; every other definition below is stated through this one, so that what
each reduction keeps (`Invariant/Unified.lean`) keeps its structure when it is replaced.

Values, and not patterns, are compared because a rewriting into a term of the same value
(`Reduction.normalize`) changes a pattern and keeps its value. -/
def Unifies (θ : Sig.TermValuation) (ctx : Ctx Sig) : Prop :=
  ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx → a.eval θ = b.eval θ

/-- **Two facts are one under every solution of the context's equations** (`Unifies`). -/
def FactsUnified (ctx : Ctx Sig) (F G : GFactPattern Sig) : Prop :=
  ∀ θ, Unifies θ ctx → F.eval θ = G.eval θ

/-- **Two actions are one under every solution of the context's equations** (`Unifies`). -/
def ActsUnified (ctx : Ctx Sig) (A B : GActionPattern Sig) : Prop :=
  ∀ θ, Unifies θ ctx → A.eval θ = B.eval θ

/-- **The edge from conclusion `k` of `#s` to premise `l` of `#t` joins, in `C`, two facts that
every solution of `C`'s equations makes one**: the conclusion of a node `C` records at `#s` and
the premise of one it records at `#t` (`FactsUnified`). -/
def EdgeJoins (C : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat) : Prop :=
  ∃ n n' F G, Constraint.node s n ∈ C ∧ Constraint.node t n' ∈ C ∧
    n.conclusion? k = some F ∧ n'.premise? l = some G ∧ FactsUnified C F G

/-- **The actions of the node `n` at `#s` are observed in `C`**, each at `#s`, as an action that
every solution of `C`'s equations makes one with it (`ActsUnified`). -/
def ActionsLogged (C : Ctx Sig) (s : TimeMetaId) (n : Node Sig) : Prop :=
  ∀ A ∈ n.actions, ∃ B, Constraint.observed B s ∈ C ∧ ActsUnified C A B

/-- **Every edge joins two facts that every solution of the equations makes one**: the conclusion
and the premise of nodes at its two slots (`EdgeJoins`).  A conjunct of the invariant of reached
contexts (`Invariant.edgesUnified`). -/
def EdgesUnified (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.edge s k t l ∈ ctx → EdgeJoins ctx s k t l

/-- **Every node's actions are observed at the node's slot**, each as an action that every
solution of the equations makes one with it (`ActionsLogged`).  A conjunct of the invariant of
reached contexts (`Invariant.actionsUnified`). -/
def ActionsUnified (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → ActionsLogged ctx s n

/-- **The edges and the nodes of the part `X` of `C` keep both conjuncts in `C`**: each edge of `X`
joins in `C` (`EdgeJoins`), and each node of `X` has its actions logged in `C`
(`ActionsLogged`).  A context keeps both when it does so of itself (`unifiedIn_self_iff`); a case
that puts `X` in front of a context that keeps both keeps both when `X` does so in the case
(`UnifiedIn.append_self`). -/
def UnifiedIn (C X : Ctx Sig) : Prop :=
  (∀ s k t l, Constraint.edge s k t l ∈ X → EdgeJoins C s k t l) ∧
    ∀ s n, Constraint.node s n ∈ X → ActionsLogged C s n

theorem unifiedIn_self_iff {ctx : Ctx Sig} :
    UnifiedIn ctx ctx ↔ EdgesUnified ctx ∧ ActionsUnified ctx := Iff.rfl

/-! ## The solutions only become fewer -/

theorem Unifies.of_append {θ : Sig.TermValuation} {X ctx : Ctx Sig} (h : Unifies θ (X ++ ctx)) :
    Unifies θ ctx :=
  fun a b hm => h a b (List.mem_append_right _ hm)

/-- A solution of a context's equations solves those of every context whose equations it has. -/
theorem Unifies.mono {θ : Sig.TermValuation} {C D : Ctx Sig} (h : Unifies θ D)
    (hCD : ∀ c ∈ C, c ∈ D) : Unifies θ C :=
  fun a b hm => h a b (hCD _ hm)

theorem FactsUnified.mono {C D : Ctx Sig} {F G : GFactPattern Sig} (h : FactsUnified C F G)
    (hCD : ∀ c ∈ C, c ∈ D) : FactsUnified D F G :=
  fun θ hθ => h θ (hθ.mono hCD)

theorem ActsUnified.mono {C D : Ctx Sig} {A B : GActionPattern Sig} (h : ActsUnified C A B)
    (hCD : ∀ c ∈ C, c ∈ D) : ActsUnified D A B :=
  fun θ hθ => h θ (hθ.mono hCD)

theorem EdgeJoins.mono {C D : Ctx Sig} {s t : TimeMetaId} {k l : Nat} (h : EdgeJoins C s k t l)
    (hCD : ∀ c ∈ C, c ∈ D) : EdgeJoins D s k t l := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h
  exact ⟨n, n', F, G, hCD _ hn, hCD _ hn', hF, hG, hu.mono hCD⟩

theorem ActionsLogged.mono {C D : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ActionsLogged C s n) (hCD : ∀ c ∈ C, c ∈ D) : ActionsLogged D s n := by
  intro A hA
  obtain ⟨B, hB, hu⟩ := h A hA
  exact ⟨B, hCD _ hB, hu.mono hCD⟩

theorem UnifiedIn.mono {C D X : Ctx Sig} (h : UnifiedIn C X) (hCD : ∀ c ∈ C, c ∈ D) :
    UnifiedIn D X :=
  ⟨fun s k t l he => (h.1 s k t l he).mono hCD, fun s n hn => (h.2 s n hn).mono hCD⟩

theorem UnifiedIn.sub {C X Y : Ctx Sig} (h : UnifiedIn C Y) (hXY : ∀ c ∈ X, c ∈ Y) :
    UnifiedIn C X :=
  ⟨fun s k t l he => h.1 s k t l (hXY _ he), fun s n hn => h.2 s n (hXY _ hn)⟩

@[simp] theorem unifiedIn_nil {C : Ctx Sig} : UnifiedIn C [] :=
  ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem unifiedIn_append {C X Y : Ctx Sig} :
    UnifiedIn C (X ++ Y) ↔ UnifiedIn C X ∧ UnifiedIn C Y :=
  ⟨fun h => ⟨h.sub fun _ hc => List.mem_append_left _ hc,
      h.sub fun _ hc => List.mem_append_right _ hc⟩,
    fun ⟨hX, hY⟩ => ⟨fun s k t l he => (List.mem_append.mp he).elim (hX.1 s k t l) (hY.1 s k t l),
      fun s n hn => (List.mem_append.mp hn).elim (hX.2 s n) (hY.2 s n)⟩⟩

theorem unifiedIn_cons {C X : Ctx Sig} {c : Constraint Sig} :
    UnifiedIn C (c :: X) ↔ UnifiedIn C [c] ∧ UnifiedIn C X :=
  unifiedIn_append (X := [c])

/-- **A case that puts `X` in front of a context that keeps both conjuncts keeps them**, where the
edges and nodes of `X` keep them in the case. -/
theorem UnifiedIn.append_self {X ctx : Ctx Sig} (hX : UnifiedIn (X ++ ctx) X)
    (hctx : UnifiedIn ctx ctx) : UnifiedIn (X ++ ctx) (X ++ ctx) :=
  unifiedIn_append.mpr ⟨hX, hctx.mono fun _ hc => List.mem_append_right _ hc⟩

/-! ## A solution does not see the definitions -/

/-- A list that a map makes one with another has the pairs of their zip made one. -/
theorem map_eq_zip_mem {α β : Type} {f g : α → β} : ∀ {as bs : List α},
    as.map f = bs.map g → ∀ {x y}, (x, y) ∈ as.zip bs → f x = g y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact map_eq_zip_mem h.2 hm

/-- A solution of an equation solves the parts it splits into. -/
theorem alignArgwise_unifies (argwise : Sig.FunSym → Bool) (θ : Sig.TermValuation) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.eval θ = r.eval θ →
      ∀ p ∈ alignArgwise argwise n l r, p.1.eval θ = p.2.eval θ := by
  intro n
  induction n with
  | zero =>
      intro l r h p hp
      simp only [alignArgwise, List.mem_singleton] at hp
      subst hp
      exact h
  | succ n ih =>
      intro l r h p hp
      simp only [alignArgwise, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h
      · split at hp
        · rename_i f as g bs
          split_ifs at hp with hc
          · obtain ⟨rfl, -, -⟩ := hc
            obtain ⟨⟨x, y⟩, hxy, hp⟩ := List.mem_flatMap.mp hp
            refine ih x y ?_ p hp
            simp only [GTermPattern.eval_func, GTerm.func.injEq, true_and] at h
            exact map_eq_zip_mem h hxy
          · simp at hp
        · simp at hp

/-- A solution of the context's equations solves every part of them (`ctxEqPairs`). -/
theorem ctxEqPairs_unifies (T : GTheory Sig) {θ : Sig.TermValuation} {ctx : Ctx Sig}
    (h : Unifies θ ctx) : ∀ p ∈ ctxEqPairs T ctx, p.1.eval θ = p.2.eval θ := by
  intro p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  · rename_i a b
    exact alignArgwise_unifies T.argwise θ alignDepth a b (h a b hc) p hp
  · simp at hp

/-- A definition read off a part that `θ` solves holds under `θ`. -/
theorem orientWith_unifies {θ : Sig.TermValuation} (defs : List (TermMetaId × Sig.GTermPattern))
    {p : Sig.GTermPattern × Sig.GTermPattern} (hp : p.1.eval θ = p.2.eval θ)
    {d : TermMetaId × Sig.GTermPattern} (hd : orientWith defs p = some d) :
    θ d.1 = d.2.eval θ := by
  obtain ⟨l, r⟩ := p
  cases l with
  | metaVar a =>
      cases r with
      | metaVar b =>
          simp only [orientWith] at hd
          split_ifs at hd <;>
            first
            | (simp at hd; done)
            | (cases hd; exact hp)
            | (cases hd; exact hp.symm)
      | fresh _ | const _ => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp
      | func f as => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp
  | fresh _ | const _ =>
      cases r with
      | metaVar b =>
          simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.symm
      | fresh _ | const _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd
  | func f as =>
      cases r with
      | metaVar b =>
          simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.symm
      | fresh _ | const _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd

/-- The definitions `addDef` keeps hold under a solution of the parts they are read off. -/
theorem foldl_addDef_unifies {θ : Sig.TermValuation} :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (∀ p ∈ ps, p.1.eval θ = p.2.eval θ) → (∀ d ∈ defs, θ d.1 = d.2.eval θ) →
      ∀ d ∈ ps.foldl addDef defs, θ d.1 = d.2.eval θ
  | [], _, _, hdefs => hdefs
  | p :: ps, defs, hps, hdefs => by
      refine foldl_addDef_unifies ps (addDef defs p)
        (fun q hq => hps q (List.mem_cons_of_mem _ hq)) fun d hd => ?_
      unfold addDef at hd
      split at hd
      · exact hdefs d hd
      · rename_i d' hor
        split_ifs at hd
        · exact hdefs d hd
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact orientWith_unifies defs (hps p List.mem_cons_self) hor
          · exact hdefs d hd

/-- **Every definition of the context holds under a solution of its equations.** -/
theorem ctxDefs_unifies (T : GTheory Sig) {θ : Sig.TermValuation} {ctx : Ctx Sig}
    (h : Unifies θ ctx) : ∀ d ∈ ctxDefs T ctx, θ d.1 = d.2.eval θ :=
  foldl_addDef_unifies _ [] (fun p hp => ctxEqPairs_unifies T h p (List.mem_reverse.mp hp))
    (by simp)

/-- Definitions that hold under `θ` substitute nothing it sees. -/
theorem defsSubst_unifies {θ : Sig.TermValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, θ d.1 = d.2.eval θ) (m : TermMetaId) :
    (defsSubst defs m).eval θ = θ m := by
  unfold defsSubst
  split
  · rename_i d hfind
    have hid : d.1 = m := by simpa using List.find?_some hfind
    rw [← hid]
    exact (hdefs d (List.mem_of_find?_eq_some hfind)).symm
  · rfl

/-- Substituting definitions that hold under `θ`, any number of times, changes no value under
`θ`. -/
theorem resolveN_unifies {θ : Sig.TermValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, θ d.1 = d.2.eval θ) :
    ∀ (k : Nat) (p : Sig.GTermPattern), (resolveN defs k p).eval θ = p.eval θ := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
      intro p
      simp only [resolveN]
      split
      · rfl
      · rw [ih, GTermPattern.eval_subst]
        congr 1
        funext m
        exact defsSubst_unifies hdefs m

/-- **A solution of the context's equations does not see its definitions**: substituting them, any
number of times, changes no value under it.  Every definition is an orientation of a part of an
equation (`ctxEqPairs`), which the solution solves (`ctxDefs_unifies`).  No acyclicity of the
definitions and no fixed point of the resolution is needed. -/
theorem eval_resolveN_of_unifies (T : GTheory Sig) {ctx : Ctx Sig} {θ : Sig.TermValuation}
    (h : Unifies θ ctx) (k : Nat) (p : Sig.GTermPattern) :
    (resolveN (ctxDefs T ctx) k p).eval θ = p.eval θ :=
  resolveN_unifies (ctxDefs_unifies T h) k p

/-! ## The expansion has the context's equations -/

/-- **The expansion has the context's equations**, so the two have the same solutions. -/
theorem unifies_expand_iff {θ : Sig.TermValuation} {ctx : Ctx Sig} :
    Unifies θ ctx.expand ↔ Unifies θ ctx :=
  ⟨fun h a b hm => h a b (mem_expand_of_mem_atom hm),
    fun h a b hm => h a b (mem_of_mem_expand_atom (fun _ _ => nofun) hm)⟩

/-! ## Equal as open terms, in the scope -/

/-- **Two patterns without destructors that a structural carrier equates as open terms have one
value under every valuation**: their encodings are normal forms (`normTerm_eq_of_constructorOnly`),
so equal, and putting the valuation back in for the encoding's atoms gives each pattern's value
(`GTermPattern.encodeMetas_substFresh`). -/
theorem eval_eq_of_openEq {T : GTheory Sig} (hT : T.constructorStructural = true)
    {p q : Sig.GTermPattern} (hp : p.constructorOnly = true) (hq : q.constructorOnly = true)
    (h : openEq T p q = true) (θ : Sig.TermValuation) : p.eval θ = q.eval θ := by
  unfold openEq at h
  simp only [decide_eq_true_eq] at h
  rw [normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ p hp),
    normTerm_eq_of_constructorOnly hT _ (encodeMetas_constructorOnly _ q hq)] at h
  rw [← GTermPattern.encodeMetas_substFresh _ θ p
      (GTermPattern.freshBelow_of_freshCeil_le p (Nat.le_max_left _ _)),
    ← GTermPattern.encodeMetas_substFresh _ θ q
      (GTermPattern.freshBelow_of_freshCeil_le q (Nat.le_max_right _ _)), h]

/-! ## What a unification keeps makes its two patterns one -/

/-- **What a unification found extends what it started from**: a parameter bound stays bound to
the same pattern, and an equation kept stays kept. -/
def UnifiedExtends (u u' : Unified Sig) : Prop :=
  (∀ x q, u.1.lookup x = some q → u'.1.lookup x = some q) ∧ ∀ e ∈ u.2, e ∈ u'.2

theorem UnifiedExtends.refl (u : Unified Sig) : UnifiedExtends u u :=
  ⟨fun _ _ h => h, fun _ h => h⟩

theorem UnifiedExtends.trans {u₁ u₂ u₃ : Unified Sig} (h₁ : UnifiedExtends u₁ u₂)
    (h₂ : UnifiedExtends u₂ u₃) : UnifiedExtends u₁ u₃ :=
  ⟨fun x q h => h₂.1 x q (h₁.1 x q h), fun e he => h₂.2 e (h₁.2 e he)⟩

theorem UnifiedExtends.keep (u : Unified Sig) (e : Sig.GTermPattern × Sig.GTermPattern) :
    UnifiedExtends u (u.1, e :: u.2) :=
  ⟨fun _ _ h => h, fun _ h => List.mem_cons_of_mem _ h⟩

mutual

theorem unifyTerm_extends (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (l r : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted l r u = some u' →
      UnifiedExtends u u'
  | .metaVar x, q, u, u', h => by
      simp only [unifyTerm] at h
      split at h
      · rename_i hl
        split at h
        · cases h; exact UnifiedExtends.keep _ _
        · cases h
          refine ⟨fun y q' hy => ?_, fun _ he => he⟩
          rw [Bindings.lookup_cons]
          split
          · rename_i hxy
            subst hxy
            rw [hl] at hy
            cases hy
          · exact hy
      · split at h
        · cases h; exact UnifiedExtends.refl _
        · split at h
          · cases h
          · cases h; exact UnifiedExtends.keep _ _
  | .fresh _, .fresh _, u, u', h | .const _, .const _, u, u', h => by
      simp only [unifyTerm] at h
      split at h
      · cases h; exact UnifiedExtends.refl _
      · cases h; exact UnifiedExtends.keep _ _
  | .func f xs, .func g ys, u, u', h => by
      simp only [unifyTerm] at h
      split at h
      · exact unifyTermList_extends T sorted xs ys u u' h
      · cases h; exact UnifiedExtends.keep _ _
  | .fresh _, .metaVar _, u, u', h | .fresh _, .const _, u, u', h
  | .fresh _, .func _ _, u, u', h | .const _, .metaVar _, u, u', h
  | .const _, .fresh _, u, u', h | .const _, .func _ _, u, u', h
  | .func _ _, .metaVar _, u, u', h | .func _ _, .fresh _, u, u', h
  | .func _ _, .const _, u, u', h => by
      simp only [unifyTerm] at h
      cases h
      exact UnifiedExtends.keep _ _

theorem unifyTermList_extends (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (ls rs : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted ls rs u = some u' → UnifiedExtends u u'
  | [], [], u, u', h => by
      simp only [unifyTermList, Option.some.injEq] at h
      subst h
      exact UnifiedExtends.refl _
  | x :: xs, y :: ys, u, u', h => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact (unifyTerm_extends T sorted x y u u₁ h₁).trans
        (unifyTermList_extends T sorted xs ys u₁ u' h₂)
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [unifyTermList] at h

end

/-- **The substitution `τ` and the solution `θ` agree with what a unification found**: each
parameter it bound is `τ`'s pattern for it, and each equation it kept is solved by `θ` with `τ`
on the rule's side. -/
def UnifiedEquates (τ : TermMetaId → Sig.GTermPattern) (θ : Sig.TermValuation) (u : Unified Sig) :
    Prop :=
  (∀ x q, u.1.lookup x = some q → τ x = q) ∧ ∀ e ∈ u.2, (e.1.subst τ).eval θ = e.2.eval θ

theorem UnifiedEquates.of_extends {τ : TermMetaId → Sig.GTermPattern} {θ : Sig.TermValuation}
    {u u' : Unified Sig} (h : UnifiedEquates τ θ u') (he : UnifiedExtends u u') :
    UnifiedEquates τ θ u :=
  ⟨fun x q hx => h.1 x q (he.1 x q hx), fun e he' => h.2 e (he.2 e he')⟩

mutual

theorem unifyTerm_equates_of (T : GTheory Sig) (sorted : List TermMetaId)
    {τ : TermMetaId → Sig.GTermPattern} {θ : Sig.TermValuation} :
    ∀ (l r : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted l r u = some u' →
      UnifiedEquates τ θ u' → (l.subst τ).eval θ = r.eval θ
  | .metaVar x, q, u, u', h, hq => by
      simp only [unifyTerm] at h
      split at h
      · split at h
        · cases h; exact hq.2 _ List.mem_cons_self
        · cases h
          have := hq.1 x q (by rw [Bindings.lookup_cons]; simp)
          simp [this]
      · rename_i old hl
        split at h
        · rename_i he
          cases h
          have := hq.1 x old hl
          simp [this, he]
        · split at h
          · cases h
          · cases h; exact hq.2 _ List.mem_cons_self
  | .fresh _, .fresh _, u, u', h, hq | .const _, .const _, u, u', h, hq => by
      simp only [unifyTerm] at h
      split at h
      · rename_i hst; subst hst; rfl
      · cases h; exact hq.2 _ List.mem_cons_self
  | .func f xs, .func g ys, u, u', h, hq => by
      simp only [unifyTerm] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, -⟩ := hc
        simp only [GTermPattern.subst_func, GTermPattern.eval_func, List.map_map]
        congr 1
        exact unifyTermList_equates_of T sorted xs ys u u' h hq
      · cases h; exact hq.2 _ List.mem_cons_self
  | .fresh _, .metaVar _, u, u', h, hq | .fresh _, .const _, u, u', h, hq
  | .fresh _, .func _ _, u, u', h, hq | .const _, .metaVar _, u, u', h, hq
  | .const _, .fresh _, u, u', h, hq | .const _, .func _ _, u, u', h, hq
  | .func _ _, .metaVar _, u, u', h, hq | .func _ _, .fresh _, u, u', h, hq
  | .func _ _, .const _, u, u', h, hq => by
      simp only [unifyTerm] at h
      cases h
      exact hq.2 _ List.mem_cons_self

theorem unifyTermList_equates_of (T : GTheory Sig) (sorted : List TermMetaId)
    {τ : TermMetaId → Sig.GTermPattern} {θ : Sig.TermValuation} :
    ∀ (ls rs : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted ls rs u = some u' → UnifiedEquates τ θ u' →
      ls.map ((fun p => p.eval θ) ∘ fun p => p.subst τ) = rs.map fun p => p.eval θ
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, u, u', h, hq => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨unifyTerm_equates_of T sorted x y u u₁ h₁
          (hq.of_extends (unifyTermList_extends T sorted xs ys u₁ u' h₂)),
        unifyTermList_equates_of T sorted xs ys u₁ u' h₂ hq⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [unifyTermList] at h

end

/-- What a unification found, with its unbound parameters renamed above `off`
(`Bindings.toSubstOffset`), agrees with every solution of the equations it leaves
(`Unified.equations`). -/
theorem unifiedEquates_of_equations {u : Unified Sig} {off : Nat} {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.eval θ = b.eval θ) :
    UnifiedEquates (u.1.toSubstOffset off) θ u := by
  refine ⟨fun x q hx => by simp [Bindings.toSubstOffset, hx], fun e he => ?_⟩
  by_cases hs : e.1.subst (u.1.toSubstOffset off) = e.2
  · rw [hs]
  · refine hθ _ _ ?_
    simp only [Unified.equations, List.mem_filterMap, List.mem_reverse]
    exact ⟨e, he, by simp [hs]⟩

/-- **What `unifyTerm` keeps makes its two patterns one**: the converse of `unifyTerm_sound`, for
the substitution the unification found (its unbound parameters renamed above `off`) and a
solution of the equations it leaves. -/
theorem unifyTerm_equates {T : GTheory Sig} {sorted : List TermMetaId} {p q : Sig.GTermPattern}
    {u : Unified Sig} (h : unifyTerm T sorted p q ([], []) = some u) {off : Nat}
    {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.eval θ = b.eval θ) :
    (p.subst (u.1.toSubstOffset off)).eval θ = q.eval θ :=
  unifyTerm_equates_of T sorted p q _ u h (unifiedEquates_of_equations hθ)

/-- **What `unifyFact` keeps makes its two facts one** (`unifyTerm_equates`). -/
theorem unifyFact_equates {T : GTheory Sig} {sorted : List TermMetaId} {F P : GFactPattern Sig}
    {u : Unified Sig} (h : unifyFact T sorted F P = some u) {off : Nat} {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.eval θ = b.eval θ) :
    (F.subst (u.1.toSubstOffset off)).eval θ = P.eval θ := by
  have hq := unifiedEquates_of_equations hθ
  cases F <;> cases P <;> simp only [unifyFact, reduceCtorEq] at h
  case ProtoFact.ProtoFact s as t bs =>
    split at h
    · rename_i hst
      subst hst
      have := unifyTermList_equates_of T sorted as bs _ u h hq
      simp only [GFactPattern.subst, GFactPattern.eval, List.map_map]
      rw [this]
    · cases h
  all_goals
    simp only [GFactPattern.subst, GFactPattern.eval]
    rw [unifyTerm_equates_of T sorted _ _ _ u h hq]

/-- **The equations between the parts of two patterns make them one**, where they are solved: the
converse of `unifyPartsN`, which keeps an equation whole wherever it does not split it. -/
theorem unifyPartsN_equates {argwise : Sig.FunSym → Bool} {θ : Sig.TermValuation} :
    ∀ (n : Nat) (a b : Sig.GTermPattern),
      (∀ e ∈ unifyPartsN argwise n a b, e.1.eval θ = e.2.eval θ) → a.eval θ = b.eval θ
  | 0, a, b, h => by
      simp only [unifyPartsN] at h
      split at h
      · rename_i hab; rw [hab]
      · exact h _ List.mem_cons_self
  | n + 1, a, b, h => by
      by_cases hab : a = b
      · rw [hab]
      have hkeep : (a, b) ∈ unifyPartsN argwise (n + 1) a b →  a.eval θ = b.eval θ :=
        fun hm => h _ hm
      cases a with
      | func f as =>
          cases b with
          | func g bs =>
              by_cases hc : f = g ∧ argwise f = true ∧ as.length = bs.length
              · obtain ⟨rfl, haw, hlen⟩ := hc
                have hparts : unifyPartsN argwise (n + 1) (.func f as) (.func f bs) =
                    (as.zip bs).flatMap fun p => unifyPartsN argwise n p.1 p.2 := by
                  simp only [unifyPartsN, hab, ↓reduceIte, haw, hlen, and_self]
                rw [hparts] at h
                simp only [GTermPattern.eval_func]
                congr 1
                refine List.ext_getElem (by simpa using hlen) fun i hi hi' => ?_
                simp only [List.getElem_map]
                have hi₁ : i < as.length := by simpa using hi
                have hi₂ : i < bs.length := by simpa using hi'
                refine unifyPartsN_equates (argwise := argwise) n _ _ fun e he => h e ?_
                refine List.mem_flatMap.mpr ⟨(as[i], bs[i]), ?_, he⟩
                exact List.mem_iff_getElem.mpr ⟨i, by simp [hi₁, hi₂], by simp⟩
              · exact hkeep (by simp [unifyPartsN, hab, hc])
          | _ => exact hkeep (by simp [unifyPartsN, hab])
      | _ => exact hkeep (by simp [unifyPartsN, hab])

end Tamalean.Core.Refutation.Search
