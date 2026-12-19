module

import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
public import Tamalean.Metatheory.Normalized.DestructorFreeSound
public import Tamalean.Metatheory.Proof.Checker.InstantiateSound
public import Tamalean.Engine.Proof.Checker.KdChains
public import Tamalean.Engine.Proof.Matching.MatchSound
public import Tamalean.Metatheory.Proof.Checker.SubstituteSlotSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Normalized.NodeSound
public import Mathlib.Data.List.GetD

/-!
# The solutions of a context's equations

A context keeps its equations and does not substitute them: a reader resolves them when it looks,
by the definitions the equations give (`ctxDefs`, `resolveN`, `OpenEquality.lean`).  Which
equation becomes a definition depends on the order the context records them in, and a
substitution (`Reduction.substitute`) can change it.  So two facts equal after the definitions of
one context need not be after those of the next: where the context defines `?x` as `f(?w)`, an
equation `f(?z') = ?x` added later is no definition, and `F(f(?z'))` and `F(?x)` differ after the
definitions until the equation is decomposed.

What does not depend on that choice is **solving** the equations modulo the carrier's theory: a
valuation `θ`, a ground term for every metavariable, solves the context (`Unifies`) when it gives
the two sides of every positive equation one normal form, as Tamarin's solutions make a
constraint system's equations hold modulo its equations.  Two facts with one normal form under
every such `θ` (`FactsUnified`) have it whatever the definitions are, and keep it when the
context grows (the solutions only become fewer), when it substitutes a definition (a solution of
the substituted context, which keeps the defining equation, does not see the substitution), and
when it rewrites a term into one equal modulo the theory (normalization is a congruence,
`GTheory.normFunc_congr`).  That is the form the invariant of reached contexts carries for its
edges and its nodes' actions (`EdgesUnified`, `ActionsUnified`, `Invariant/Unified.lean`), for
every carrier.

Three facts connect it to the definitions and to the unifications the checker runs:

* **A solution does not see the definitions** (`eval_resolveN_of_unifies`): every definition is
  an orientation of a part of an equation of the context (`ctxEqPairs`), which a solution solves,
  the parts split at argument-wise symbols only (`GTheory.argwise_sound`), so substituting the
  definitions, any number of times, changes no normal form under it.  It needs
  neither that the definitions are acyclic nor that the resolution reaches its fixed point; and
  the resolution is one substitution, whatever the definitions (`resolveN_eq_subst`), which the
  construction's reading of a leaf after its definitions rests on.
* **What a unification keeps makes its two patterns one** (`unifyTerm_equates`,
  `unifyFact_equates`, `unifyPartsN_equates`): under a solution of the equations it keeps, the
  rule's pattern, under the instance it found, has the goal's normal form.  The converse of
  `unifyTerm_sound`, which goes from values to what the unification finds.
* **Two patterns the check equates have one normal form** under every valuation (`openEq_sound`),
  for every carrier, so that at a leaf that passes the solved check's condition on equations the
  resolution by the definitions is a solution (`SolvedForm.unifies_resolve`).  Over a carrier
  that commutes with every constructor, two patterns without destructors with one normal form
  under every valuation are one pattern (`GTermPattern.eq_of_evalT_eq`), which is how the
  construction of a trace reads a leaf of free constructors.

Normal forms of values, and not patterns, are compared: a substitution of a definition, written
in normal form, changes a pattern and keeps its normal form, and so does Tamarin's normalization
of a constraint system.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine

/-! ## Substitutions compose -/

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature} [Destructors TSig]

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
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro h; exact h m (by simp)
  | fresh _ | const _ => intro _; rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func]
      congr 1
      exact List.map_congr_left fun q hq =>
        ih q hq fun m hm => h m (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

end GTermPattern

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem subst_subst (σ τ : TermMetaId → Sig.GTermPattern) (F : GFactPattern Sig) :
    (F.subst σ).subst τ = F.subst fun m => (σ m).subst τ := by
  cases F <;> simp [subst, GTermPattern.subst_subst, List.map_map, Function.comp_def]

theorem subst_congr {σ τ : TermMetaId → Sig.GTermPattern} (F : GFactPattern Sig)
    (h : ∀ m ∈ F.metas, σ m = τ m) : F.subst σ = F.subst τ := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t | K t =>
      simp only [subst]
      rw [GTermPattern.subst_congr t fun m hm => h m (by simpa using hm)]
  | ProtoFact s args =>
      simp only [subst]
      congr 1
      exact List.map_congr_left fun q hq => GTermPattern.subst_congr q fun m hm =>
        h m (by simp only [metas_ProtoFact, List.mem_flatMap]; exact ⟨q, hq, hm⟩)

end GFactPattern

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-! ## Patterns with one value under every valuation -/

namespace GTermPattern

open Tamalean.Spec.GTerm (eval evalList metas metasList subst wellFormed wellFormedList
  constructorOnly constructorOnlyList)

variable {TSig : GTermSignature}

/-- A ground term and a valuation's value of a metavariable differ for some valuation. -/
theorem exists_eval_ne_toPattern (m : TermMetaId) (t : GTerm TSig) :
    ∃ θ : TermValuation TSig, (∀ x, ∃ n, θ x = .fresh n) ∧
      (metaVar m).eval θ ≠ t.toPattern.eval θ := by
  by_cases ht : t = .fresh 0
  · exact ⟨fun _ => .fresh 1, fun _ => ⟨1, rfl⟩, by simp [ht]⟩
  · exact ⟨fun _ => .fresh 0, fun _ => ⟨0, rfl⟩, by simpa using fun h => ht h.symm⟩

/-- A valuation that gives every metavariable a fresh name. -/
@[expose] def NamesOnly (θ : TermValuation TSig) : Prop := ∀ m, ∃ n, θ m = .fresh n

/-- **Two patterns with one value under every valuation into fresh names are one pattern.**  A
metavariable has a value of each valuation's choice, so it is no other metavariable, no name and
no application; a name is no other name and no application; and two applications are of one
symbol, with arguments of one value each.  Every valuation the argument takes gives fresh names
only. -/
theorem eq_of_eval_eq_names : ∀ p q : GTermPattern TSig,
    (∀ θ, NamesOnly θ → p.eval θ = q.eval θ) → p = q := by
  intro p
  induction p using inductionOn with
  | metaVar m =>
      intro q h
      cases q with
      | metaVar m' =>
          by_contra hne
          have := h (fun x => if x = m then .fresh 0 else .fresh 1) fun x => by
            by_cases hx : x = m <;> simp [hx]
          have hne' : m' ≠ m := fun e => hne (e ▸ rfl)
          simp [hne'] at this
      | fresh n =>
          obtain ⟨θ, hn, hθ⟩ := exists_eval_ne_toPattern m (.fresh n)
          exact absurd (h θ hn) hθ
      | const c =>
          obtain ⟨θ, hn, hθ⟩ := exists_eval_ne_toPattern m (.const c)
          exact absurd (h θ hn) hθ
      | func g bs =>
          have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
          simp at this
  | fresh n =>
      intro q h
      have h₀ := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
      cases q with
      | metaVar m' =>
          obtain ⟨θ, hn, hθ⟩ := exists_eval_ne_toPattern m' (.fresh n)
          exact absurd (h θ hn).symm hθ
      | fresh n' => simp only [eval_fresh, GTerm.fresh.injEq] at h₀; rw [h₀]
      | const _ | func _ _ => simp at h₀
  | const c =>
      intro q h
      have h₀ := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
      cases q with
      | metaVar m' =>
          obtain ⟨θ, hn, hθ⟩ := exists_eval_ne_toPattern m' (.const c)
          exact absurd (h θ hn).symm hθ
      | const c' => simp only [eval_const, GTerm.const.injEq] at h₀; rw [h₀]
      | fresh _ | func _ _ => simp at h₀
  | func f args ih =>
      intro q h
      cases q with
      | metaVar m' =>
          have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
          simp at this
      | fresh _ | const _ =>
          have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
          simp at this
      | func g bs =>
          have hfg : f = g := by
            have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
            simp only [eval_func, GTerm.func.injEq] at this
            exact this.1
          subst hfg
          have hmap : ∀ θ : TermValuation TSig, NamesOnly θ →
              args.map (eval · θ) = bs.map (eval · θ) :=
            fun θ hθ => by
              have := h θ hθ
              simp only [eval_func, GTerm.func.injEq, true_and] at this
              exact this
          congr 1
          -- the arguments, pairwise, by the hypothesis of induction
          have key : ∀ xs ys : List (GTermPattern TSig), (∀ x ∈ xs, x ∈ args) →
              (∀ θ : TermValuation TSig, NamesOnly θ → xs.map (eval · θ) = ys.map (eval · θ)) →
                xs = ys := by
            intro xs
            induction xs with
            | nil =>
                intro ys _ hm
                cases ys with
                | nil => rfl
                | cons b bs => have := hm (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩; simp at this
            | cons a as iha =>
                intro ys hsub hm
                cases ys with
                | nil => have := hm (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩; simp at this
                | cons b bs =>
                    have hab : ∀ θ : TermValuation TSig, NamesOnly θ → a.eval θ = b.eval θ :=
                      fun θ hθ => by
                      have := hm θ hθ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.1
                    have hrest : ∀ θ : TermValuation TSig, NamesOnly θ →
                        as.map (eval · θ) = bs.map (eval · θ) := fun θ hθ => by
                      have := hm θ hθ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.2
                    rw [ih a (hsub a List.mem_cons_self) b hab,
                      iha bs (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hrest]
          exact key args bs (fun _ hx => hx) hmap

/-- **Two patterns with one value under every valuation are one pattern**
(`eq_of_eval_eq_names`). -/
theorem eq_of_eval_eq (p q : GTermPattern TSig) (h : ∀ θ : TermValuation TSig, p.eval θ = q.eval θ) :
    p = q :=
  eq_of_eval_eq_names p q fun θ _ => h θ

/-- **Two lists of patterns with one value under every valuation into fresh names are one list**
(`eq_of_eval_eq_names`). -/
theorem eq_of_map_eval_eq_names : ∀ (args bs : List (GTermPattern TSig)),
    (∀ θ, NamesOnly θ → args.map (eval · θ) = bs.map (eval · θ)) → args = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩; simp at this
  | _ :: _, [], h => by have := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩; simp at this
  | a :: as, b :: bs, h => by
      have hab : ∀ θ : TermValuation TSig, NamesOnly θ → a.eval θ = b.eval θ := fun θ hθ => by
        have := h θ hθ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.1
      have hrest : ∀ θ : TermValuation TSig, NamesOnly θ →
          as.map (eval · θ) = bs.map (eval · θ) := fun θ hθ => by
        have := h θ hθ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.2
      rw [eq_of_eval_eq_names a b hab, eq_of_map_eval_eq_names as bs hrest]

end GTermPattern

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace GTerm
export Tamalean.Spec.GTermPattern (NamesOnly)
end GTerm

namespace GFactPattern

open Tamalean.Spec.GFact (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Two facts with one value under every valuation into fresh names are one fact**
(`GTermPattern.eq_of_eval_eq_names`). -/
theorem eq_of_eval_eq_names (F G : GFactPattern Sig)
    (h : ∀ θ, GTermPattern.NamesOnly θ → F.eval θ = G.eval θ) : F = G := by
  have hθ₀ := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
  cases F <;> cases G <;> simp only [eval, reduceCtorEq] at hθ₀
  case ProtoFact.ProtoFact s args s' bs =>
    simp only [GFact.ProtoFact.injEq] at hθ₀
    obtain ⟨rfl, -⟩ := hθ₀
    refine congrArg _ (GTermPattern.eq_of_map_eval_eq_names args bs fun θ hθ => ?_)
    have := h θ hθ
    simp only [eval, GFact.ProtoFact.injEq, true_and] at this
    exact this
  all_goals
    rename_i t u
    exact congrArg _ (GTermPattern.eq_of_eval_eq_names t u fun θ hθ => by
      have := h θ hθ
      simp only [eval] at this
      injection this)

/-- **Two facts with one value under every valuation are one fact** (`eq_of_eval_eq_names`). -/
theorem eq_of_eval_eq (F G : GFactPattern Sig) (h : ∀ θ : Sig.TermValuation, F.eval θ = G.eval θ) :
    F = G :=
  eq_of_eval_eq_names F G fun θ _ => h θ

end GFactPattern

namespace GActionPattern

open Tamalean.Spec.GAction (eval subst metas wellFormed constructorOnly)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Two actions with one value under every valuation into fresh names are one action**
(`GTermPattern.eq_of_eval_eq_names`). -/
theorem eq_of_eval_eq_names (A B : GActionPattern Sig)
    (h : ∀ θ, GTermPattern.NamesOnly θ → A.eval θ = B.eval θ) : A = B := by
  have hθ₀ := h (fun _ => .fresh 0) fun _ => ⟨0, rfl⟩
  cases A <;> cases B <;> simp only [eval, reduceCtorEq] at hθ₀
  case ProtoAction.ProtoAction s args s' bs =>
    simp only [GAction.ProtoAction.injEq] at hθ₀
    obtain ⟨rfl, -⟩ := hθ₀
    refine congrArg _ (GTermPattern.eq_of_map_eval_eq_names args bs fun θ hθ => ?_)
    have := h θ hθ
    simp only [eval, GAction.ProtoAction.injEq, true_and] at this
    exact this
  all_goals
    rename_i t u
    exact congrArg _ (GTermPattern.eq_of_eval_eq_names t u fun θ hθ => by
      have := h θ hθ
      simp only [eval] at this
      injection this)

end GActionPattern

end Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- **A positive atom of the expansion that is no ordering is one of the context**: what an edge or
a chain adds is an ordering. -/
theorem mem_of_mem_expand_atom {ctx : Ctx Sig} {a : FormulaAtom Sig} (ha : ∀ i j, a ≠ .tLt i j)
    (h : Constraint.formula (.atom true a) ∈ ctx.expand) :
    Constraint.formula (.atom true a) ∈ ctx := by
  rcases Ctx.mem_expand h with h | ⟨s, k, t, l, -, he⟩
  · exact h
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

/-! ## Normal forms under a substitution -/

/-- **A substitution whose values have the valuation's normal forms keeps every normal form**:
normalized evaluation reads a valuation through the normal forms of its values
(`Checker.normTerm_eval_congr`). -/
theorem _root_.Tamalean.Spec.GTermPattern.evalT_subst_of {T : GTheory Sig}
    {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m))
    (P : Sig.GTermPattern) : (P.subst ρ).evalT T θ = P.evalT T θ := by
  simp only [GTermPattern.evalT, GTermPattern.eval_subst]
  exact Checker.normTerm_eval_congr T P fun m _ => hρ m

theorem _root_.Tamalean.Spec.GFactPattern.evalT_subst_of {T : GTheory Sig}
    {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m))
    (F : GFactPattern Sig) : (F.subst ρ).evalT T θ = F.evalT T θ := by
  unfold GFactPattern.evalT
  rw [GFactPattern.eval_subst]
  exact Checker.GFactPattern.evalT_congr_normal T F fun m _ => hρ m

theorem _root_.Tamalean.Spec.GActionPattern.evalT_subst_of {T : GTheory Sig}
    {θ : Sig.TermValuation} {ρ : TermMetaId → Sig.GTermPattern}
    (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m)) (A : GActionPattern Sig) :
    (A.subst ρ).evalT T θ = A.evalT T θ := by
  unfold GActionPattern.evalT
  rw [GActionPattern.eval_subst]
  exact Checker.GActionPattern.evalT_congr_normal T A fun m _ => hρ m

/-- Normalized evaluation of a substituted pattern is the pattern's under the substituted
valuation. -/
theorem _root_.Tamalean.Spec.GTermPattern.evalT_subst {T : GTheory Sig}
    (σ : TermMetaId → Sig.GTermPattern) (θ : Sig.TermValuation) (P : Sig.GTermPattern) :
    (P.subst σ).evalT T θ = P.evalT T fun m => (σ m).eval θ := by
  simp only [GTermPattern.evalT, GTermPattern.eval_subst]

theorem _root_.Tamalean.Spec.GFactPattern.evalT_subst {T : GTheory Sig}
    (σ : TermMetaId → Sig.GTermPattern) (θ : Sig.TermValuation) (F : GFactPattern Sig) :
    (F.subst σ).evalT T θ = F.evalT T fun m => (σ m).eval θ := by
  simp only [GFactPattern.evalT, GFactPattern.eval_subst]

theorem _root_.Tamalean.Spec.GActionPattern.evalT_subst {T : GTheory Sig}
    (σ : TermMetaId → Sig.GTermPattern) (θ : Sig.TermValuation) (A : GActionPattern Sig) :
    (A.subst σ).evalT T θ = A.evalT T fun m => (σ m).eval θ := by
  simp only [GActionPattern.evalT, GActionPattern.eval_subst]

/-! ## The nodes of an instance and of a substitution -/

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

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

/-- **A parameter of a node whose instance is substituted by `ρ` has its normal form under a
valuation whose normal forms `ρ` keeps**: inside the instance its pattern is substituted, beyond it
both stand for the parameter itself. -/
theorem Node.evalT_subst_σ {T : GTheory Sig} {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m))
    (n : Node Sig) (m : TermMetaId) : ((n.subst ρ).σ m).evalT T θ = (n.σ m).evalT T θ := by
  simp only [Node.σ, Node.subst, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases n.inst[m.val]? with
  | none => rfl
  | some p => exact GTermPattern.evalT_subst_of hρ p

/-- A fact of a node whose instance is substituted by `ρ` has, under a valuation whose normal
forms `ρ` keeps, the normal form it has of the node itself. -/
theorem Node.evalT_fact_subst {T : GTheory Sig} {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m))
    (n : Node Sig) (F : GFactPattern Sig) :
    (F.subst (n.subst ρ).σ).evalT T θ = (F.subst n.σ).evalT T θ := by
  rw [GFactPattern.evalT_subst, GFactPattern.evalT_subst]
  exact GFactPattern.evalT_congr_normal T F fun m _ => Node.evalT_subst_σ hρ n m

/-- An action of a node whose instance is substituted by `ρ` has, under a valuation whose normal
forms `ρ` keeps, the normal form it has of the node itself. -/
theorem Node.evalT_action_subst {T : GTheory Sig} {θ : Sig.TermValuation}
    {ρ : TermMetaId → Sig.GTermPattern} (hρ : ∀ m, (ρ m).evalT T θ = T.normTerm (θ m))
    (n : Node Sig) (A : GActionPattern Sig) :
    (A.subst (n.subst ρ).σ).evalT T θ = (A.subst n.σ).evalT T θ := by
  rw [GActionPattern.evalT_subst, GActionPattern.evalT_subst]
  exact GActionPattern.evalT_congr_normal T A fun m _ => Node.evalT_subst_σ hρ n m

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

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Unifiers -/

/-- **`θ` solves the context's equations modulo the theory `T`**: a ground substitution, a value
for every metavariable, that gives the two sides of every positive equation of the context one
normal form (`GTermPattern.evalT`), as a solution of a Tamarin constraint system makes its
equations hold modulo the theory's equations.  Every definition below is stated through this one.

Normal forms of values, and not patterns, are compared because a substitution of a definition,
written in normal form, changes a pattern and keeps its normal form: the free values of a context
of a theory need not survive it (`verify(sign(?m, ?k), ?m, pk(?k))` written `true` in an
observation and not in the action a node's rule builds over its instance). -/
@[expose] def Unifies (T : GTheory Sig) (θ : Sig.TermValuation) (ctx : Ctx Sig) : Prop :=
  ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx → a.evalT T θ = b.evalT T θ

/-- **The solutions of the equations are those of the context with each constraint as the case of
`substituteSlot` writes it**: the map keeps an equation of terms and makes no other constraint
one. -/
theorem unifies_map_slotMap {T : GTheory Sig} {θ : Sig.TermValuation} {C : Ctx Sig}
    {s t : TimeMetaId} : Unifies T θ (C.map (slotMap s t)) ↔ Unifies T θ C := by
  constructor
  · intro h a b hab
    exact h a b (List.mem_map.mpr ⟨_, hab, slotMap_mEq s t true a b⟩)
  · intro h a b hab
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hab
    exact h a b (slotMap_eq_mEq he ▸ hc)

/-- **A solution of the context without the equation of two slots solves the context**: every
equation of terms stays. -/
theorem unifies_of_filter_dropSlot {T : GTheory Sig} {θ : Sig.TermValuation} {C : Ctx Sig}
    {s t : TimeMetaId} (h : Unifies T θ (C.filter fun c => !isSlotEquation s t c)) :
    Unifies T θ C :=
  fun a b hab => h a b (List.mem_filter.mpr ⟨hab, by simp [isSlotEquation]⟩)

/-- **Two facts have one normal form under every solution of the context's equations**
(`Unifies`). -/
@[expose] def FactsUnified (T : GTheory Sig) (ctx : Ctx Sig) (F G : GFactPattern Sig) : Prop :=
  ∀ θ, Unifies T θ ctx → F.evalT T θ = G.evalT T θ

/-- **Two actions have one normal form under every solution of the context's equations**
(`Unifies`). -/
@[expose] def ActsUnified (T : GTheory Sig) (ctx : Ctx Sig) (A B : GActionPattern Sig) : Prop :=
  ∀ θ, Unifies T θ ctx → A.evalT T θ = B.evalT T θ

/-- **The edge from conclusion `k` of `#s` to premise `l` of `#t` joins, in `C`, two facts that
every solution of `C`'s equations makes one**: the conclusion of a node `C` records at `#s` and
the premise of one it records at `#t` (`FactsUnified`). -/
@[expose] def EdgeJoins (T : GTheory Sig) (C : Ctx Sig) (s : TimeMetaId) (k : Nat) (t : TimeMetaId)
    (l : Nat) : Prop :=
  ∃ n n' F G, Constraint.node s n ∈ C ∧ Constraint.node t n' ∈ C ∧
    n.conclusion? k = some F ∧ n'.premise? l = some G ∧ FactsUnified T C F G

/-- **The actions of the node `n` at `#s` are observed in `C`**, each at `#s`, as an action to
which every solution of `C`'s equations gives its normal form (`ActsUnified`). -/
@[expose] def ActionsLogged (T : GTheory Sig) (C : Ctx Sig) (s : TimeMetaId) (n : Node Sig) :
    Prop :=
  ∀ A ∈ n.actions, ∃ B, Constraint.observed B s ∈ C ∧ ActsUnified T C A B

/-- **Every edge joins two facts to which every solution of the equations gives one normal
form**: the conclusion and the premise of nodes at its two slots (`EdgeJoins`).  A conjunct of
the invariant of reached contexts (`Invariant.edgesUnified`). -/
@[expose] def EdgesUnified (T : GTheory Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s k t l, Constraint.edge s k t l ∈ ctx → EdgeJoins T ctx s k t l

/-- **Every node's actions are observed at the node's slot**, each as an action to which every
solution of the equations gives its normal form (`ActionsLogged`).  A conjunct of the invariant of
reached contexts (`Invariant.actionsUnified`). -/
@[expose] def ActionsUnified (T : GTheory Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → ActionsLogged T ctx s n

/-- **The edges and the nodes of the part `X` of `C` keep both conjuncts in `C`**: each edge of `X`
joins in `C` (`EdgeJoins`), and each node of `X` has its actions logged in `C`
(`ActionsLogged`).  A context keeps both when it does so of itself (`unifiedIn_self_iff`). -/
@[expose] def UnifiedIn (T : GTheory Sig) (C X : Ctx Sig) : Prop :=
  (∀ s k t l, Constraint.edge s k t l ∈ X → EdgeJoins T C s k t l) ∧
    ∀ s n, Constraint.node s n ∈ X → ActionsLogged T C s n

theorem unifiedIn_self_iff {T : GTheory Sig} {ctx : Ctx Sig} :
    UnifiedIn T ctx ctx ↔ EdgesUnified T ctx ∧ ActionsUnified T ctx := Iff.rfl

/-! ## Over a carrier that commutes with constructors, normal forms are values -/

/-- A pattern without destructors, under a valuation into fresh names, evaluates to a term without
destructors. -/
theorem _root_.Tamalean.Spec.GTermPattern.constructorOnly_eval_of_names
    {θ : Sig.TermValuation} (hθ : GTermPattern.NamesOnly θ) :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → (p.eval θ).constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _
      obtain ⟨n, hn⟩ := hθ m
      show (θ m).constructorOnly = true
      rw [hn]
      rfl
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at h
      rw [GTermPattern.eval_func, GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, fun a ha => ?_⟩
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
      exact ih a₀ ha₀ (h.2 a₀ ha₀)

/-- **Over a carrier that commutes with every constructor, a pattern without destructors has its
value as its normal form**, under a valuation into fresh names
(`normTerm_eq_of_constructorOnly`). -/
theorem _root_.Tamalean.Spec.GTermPattern.evalT_eq_eval_of_names {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {θ : Sig.TermValuation} (hθ : GTermPattern.NamesOnly θ)
    {p : Sig.GTermPattern} (hp : p.constructorOnly = true) : p.evalT T θ = p.eval θ :=
  normTerm_eq_of_constructorOnly hT _ (GTermPattern.constructorOnly_eval_of_names hθ p hp)

/-- **Over a carrier that commutes with every constructor, two patterns without destructors with
one normal form under every valuation are one pattern**: under every valuation into fresh names
their normal forms are their values (`GTermPattern.evalT_eq_eval_of_names`), and two patterns
with one value under each of those are one (`GTermPattern.eq_of_eval_eq_names`). -/
theorem _root_.Tamalean.Spec.GTermPattern.eq_of_evalT_eq {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {p q : Sig.GTermPattern} (hp : p.constructorOnly = true)
    (hq : q.constructorOnly = true) (h : ∀ θ, p.evalT T θ = q.evalT T θ) : p = q :=
  GTermPattern.eq_of_eval_eq_names p q fun θ hθ => by
    rw [← GTermPattern.evalT_eq_eval_of_names hT hθ hp,
      ← GTermPattern.evalT_eq_eval_of_names hT hθ hq]
    exact h θ

/-- The normal forms of the arguments of a list without destructors are their values. -/
theorem map_evalT_eq_of_names {T : GTheory Sig} (hT : T.NormArgwiseOnConstructors)
    {θ : Sig.TermValuation} (hθ : GTermPattern.NamesOnly θ) {args : List Sig.GTermPattern}
    (h : args.all GTerm.constructorOnly = true) :
    (args.map (GTerm.eval · θ)).map T.normTerm = args.map (GTerm.eval · θ) := by
  rw [List.map_map]
  exact List.map_congr_left fun a ha =>
    GTermPattern.evalT_eq_eval_of_names hT hθ (List.all_eq_true.mp h a ha)

/-- **Over a carrier that commutes with every constructor, two facts without destructors with one
normal form under every valuation are one fact** (`GTermPattern.eq_of_evalT_eq`). -/
theorem _root_.Tamalean.Spec.GFactPattern.eq_of_evalT_eq {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {F G : GFactPattern Sig} (hF : F.constructorOnly = true)
    (hG : G.constructorOnly = true) (h : ∀ θ, F.evalT T θ = G.evalT T θ) : F = G := by
  have e : ∀ {θ : Sig.TermValuation}, GTermPattern.NamesOnly θ → ∀ H : GFactPattern Sig,
      H.constructorOnly = true → H.evalT T θ = H.eval θ := by
    intro θ hθ H hH
    unfold GFactPattern.evalT
    rw [T.normFact_eq]
    cases H with
    | ProtoFact s args =>
        simp only [GFact.eval, GFact.mapTerms, GFact.constructorOnly] at hH ⊢
        rw [map_evalT_eq_of_names hT hθ hH]
    | _ =>
        simp only [GFact.eval, GFact.mapTerms, GFact.constructorOnly] at hH ⊢
        rw [show T.normTerm _ = _ from GTermPattern.evalT_eq_eval_of_names hT hθ hH]
  exact GFactPattern.eq_of_eval_eq_names F G fun θ hθ => by
    rw [← e hθ F hF, ← e hθ G hG]
    exact h θ

/-- **Over a carrier that commutes with every constructor, two actions without destructors with
one normal form under every valuation are one action** (`GTermPattern.eq_of_evalT_eq`). -/
theorem _root_.Tamalean.Spec.GActionPattern.eq_of_evalT_eq {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) {A B : GActionPattern Sig} (hA : A.constructorOnly = true)
    (hB : B.constructorOnly = true) (h : ∀ θ, A.evalT T θ = B.evalT T θ) : A = B := by
  have e : ∀ {θ : Sig.TermValuation}, GTermPattern.NamesOnly θ → ∀ H : GActionPattern Sig,
      H.constructorOnly = true → H.evalT T θ = H.eval θ := by
    intro θ hθ H hH
    unfold GActionPattern.evalT
    rw [T.normAction_eq]
    cases H with
    | ProtoAction s args =>
        simp only [GAction.eval, GAction.mapTerms, GAction.constructorOnly] at hH ⊢
        rw [map_evalT_eq_of_names hT hθ hH]
    | _ =>
        simp only [GAction.eval, GAction.mapTerms, GAction.constructorOnly] at hH ⊢
        rw [show T.normTerm _ = _ from GTermPattern.evalT_eq_eval_of_names hT hθ hH]
  exact GActionPattern.eq_of_eval_eq_names A B fun θ hθ => by
    rw [← e hθ A hA, ← e hθ B hB]
    exact h θ

/-! ## The solutions only become fewer -/

variable {T : GTheory Sig}

/-- A solution of a context's equations solves those of every context whose equations it has. -/
theorem Unifies.mono {θ : Sig.TermValuation} {C D : Ctx Sig} (h : Unifies T θ D)
    (hCD : ∀ c ∈ C, c ∈ D) : Unifies T θ C :=
  fun a b hm => h a b (hCD _ hm)

theorem FactsUnified.mono {C D : Ctx Sig} {F G : GFactPattern Sig} (h : FactsUnified T C F G)
    (hCD : ∀ c ∈ C, c ∈ D) : FactsUnified T D F G :=
  fun θ hθ => h θ (hθ.mono hCD)

theorem ActsUnified.mono {C D : Ctx Sig} {A B : GActionPattern Sig} (h : ActsUnified T C A B)
    (hCD : ∀ c ∈ C, c ∈ D) : ActsUnified T D A B :=
  fun θ hθ => h θ (hθ.mono hCD)

theorem EdgeJoins.mono {C D : Ctx Sig} {s t : TimeMetaId} {k l : Nat}
    (h : EdgeJoins T C s k t l) (hCD : ∀ c ∈ C, c ∈ D) : EdgeJoins T D s k t l := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h
  exact ⟨n, n', F, G, hCD _ hn, hCD _ hn', hF, hG, hu.mono hCD⟩

theorem ActionsLogged.mono {C D : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ActionsLogged T C s n) (hCD : ∀ c ∈ C, c ∈ D) : ActionsLogged T D s n := by
  intro A hA
  obtain ⟨B, hB, hu⟩ := h A hA
  exact ⟨B, hCD _ hB, hu.mono hCD⟩

theorem UnifiedIn.mono {C D X : Ctx Sig} (h : UnifiedIn T C X) (hCD : ∀ c ∈ C, c ∈ D) :
    UnifiedIn T D X :=
  ⟨fun s k t l he => (h.1 s k t l he).mono hCD, fun s n hn => (h.2 s n hn).mono hCD⟩

theorem UnifiedIn.sub {C X Y : Ctx Sig} (h : UnifiedIn T C Y) (hXY : ∀ c ∈ X, c ∈ Y) :
    UnifiedIn T C X :=
  ⟨fun s k t l he => h.1 s k t l (hXY _ he), fun s n hn => h.2 s n (hXY _ hn)⟩

@[simp] theorem unifiedIn_nil {C : Ctx Sig} : UnifiedIn T C [] :=
  ⟨fun _ _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

theorem unifiedIn_append {C X Y : Ctx Sig} :
    UnifiedIn T C (X ++ Y) ↔ UnifiedIn T C X ∧ UnifiedIn T C Y :=
  ⟨fun h => ⟨h.sub fun _ hc => List.mem_append_left _ hc,
      h.sub fun _ hc => List.mem_append_right _ hc⟩,
    fun ⟨hX, hY⟩ => ⟨fun s k t l he => (List.mem_append.mp he).elim (hX.1 s k t l) (hY.1 s k t l),
      fun s n hn => (List.mem_append.mp hn).elim (hX.2 s n) (hY.2 s n)⟩⟩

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

/-- **A solution of an equation solves the parts it splits into**: the carrier normalizes
argument-wise at the symbols the split descends through (`GTheory.argwise_sound`), so two
applications of one such symbol with one normal form have arguments of one normal form each. -/
theorem alignArgwise_unifies (T : GTheory Sig) (θ : Sig.TermValuation) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.evalT T θ = r.evalT T θ →
      ∀ p ∈ alignArgwise T.argwise n l r, p.1.evalT T θ = p.2.evalT T θ := by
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
          · obtain ⟨rfl, haw, -⟩ := hc
            obtain ⟨⟨x, y⟩, hxy, hp⟩ := List.mem_flatMap.mp hp
            refine ih x y ?_ p hp
            simp only [GTermPattern.evalT, GTermPattern.eval_func, T.argwise_sound f haw,
              GTerm.func.injEq, true_and, List.map_map] at h
            exact map_eq_zip_mem h hxy
          · simp at hp
        · simp at hp

/-- A solution of the context's equations solves every part of them (`ctxEqPairs`). -/
theorem ctxEqPairs_unifies (T : GTheory Sig) {θ : Sig.TermValuation} {ctx : Ctx Sig}
    (h : Unifies T θ ctx) : ∀ p ∈ ctxEqPairs T ctx, p.1.evalT T θ = p.2.evalT T θ := by
  intro p hp
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  split at hp
  · rename_i a b
    exact alignArgwise_unifies T θ alignDepth a b (h a b hc) p hp
  · simp at hp

variable {sorted : List TermMetaId}

/-- A definition read off a part that `θ` solves holds under `θ`, modulo the theory. -/
theorem orientWith_unifies {θ : Sig.TermValuation} (defs : List (TermMetaId × Sig.GTermPattern))
    {p : Sig.GTermPattern × Sig.GTermPattern} (hp : p.1.evalT T θ = p.2.evalT T θ)
    {d : TermMetaId × Sig.GTermPattern} (hd : orientWith sorted defs p = some d) :
    T.normTerm (θ d.1) = d.2.evalT T θ := by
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
      (∀ p ∈ ps, p.1.evalT T θ = p.2.evalT T θ) → (∀ d ∈ defs, T.normTerm (θ d.1) = d.2.evalT T θ) →
      ∀ d ∈ ps.foldl (addDef sorted) defs, T.normTerm (θ d.1) = d.2.evalT T θ
  | [], _, _, hdefs => hdefs
  | p :: ps, defs, hps, hdefs => by
      refine foldl_addDef_unifies ps (addDef sorted defs p)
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

/-- **Every definition of the context holds under a solution of its equations**, modulo the
theory. -/
theorem ctxDefs_unifies (T : GTheory Sig) {θ : Sig.TermValuation} {ctx : Ctx Sig}
    (h : Unifies T θ ctx) : ∀ d ∈ ctxDefs T ctx, T.normTerm (θ d.1) = d.2.evalT T θ :=
  ctxDefs_eq_foldl T ctx ▸
    foldl_addDef_unifies _ [] (fun p hp => ctxEqPairs_unifies T h p (List.mem_reverse.mp hp))
      (by simp)

/-- Definitions that hold under `θ` substitute nothing it sees, modulo the theory. -/
theorem defsSubst_unifies {θ : Sig.TermValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (θ d.1) = d.2.evalT T θ) (m : TermMetaId) :
    (defsSubst defs m).evalT T θ = T.normTerm (θ m) := by
  unfold defsSubst
  split
  · rename_i d hfind
    have hid : d.1 = m := by simpa using List.find?_some hfind
    rw [← hid]
    exact (hdefs d (List.mem_of_find?_eq_some hfind)).symm
  · rfl

/-- Substituting definitions that hold under `θ`, any number of times, changes no normal form
under `θ`. -/
theorem resolveN_unifies {θ : Sig.TermValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (θ d.1) = d.2.evalT T θ) :
    ∀ (k : Nat) (p : Sig.GTermPattern), (resolveN defs k p).evalT T θ = p.evalT T θ := by
  intro k
  induction k with
  | zero => intro p; rfl
  | succ k ih =>
      intro p
      simp only [resolveN]
      split
      · rfl
      · rw [ih]
        exact GTermPattern.evalT_subst_of (defsSubst_unifies hdefs) p

/-- **A solution of the context's equations does not see its definitions**: substituting them,
any number of times, changes no normal form under it.  Every definition is an orientation of a
part of an equation (`ctxEqPairs`), which the solution solves (`ctxDefs_unifies`).  No acyclicity
of the definitions and no fixed point of the resolution is needed. -/
theorem eval_resolveN_of_unifies (T : GTheory Sig) {ctx : Ctx Sig} {θ : Sig.TermValuation}
    (h : Unifies T θ ctx) (k : Nat) (p : Sig.GTermPattern) :
    (resolveN (ctxDefs T ctx) k p).evalT T θ = p.evalT T θ :=
  resolveN_unifies (ctxDefs_unifies T h) k p

/-! ## The expansion has the context's equations -/

/-- **The expansion has the context's equations**, so the two have the same solutions. -/
theorem unifies_expand_iff {θ : Sig.TermValuation} {ctx : Ctx Sig} :
    Unifies T θ ctx.expand ↔ Unifies T θ ctx :=
  ⟨fun h a b hm => h a b (mem_expand_of_mem_atom hm),
    fun h a b hm => h a b (mem_of_mem_expand_atom (fun _ _ => nofun) hm)⟩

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
parameter it bound is `τ`'s pattern for it, and each equation it kept is solved by `θ`, modulo
the theory `T`, with `τ` on the rule's side. -/
def UnifiedEquates (T : GTheory Sig) (τ : TermMetaId → Sig.GTermPattern) (θ : Sig.TermValuation)
    (u : Unified Sig) : Prop :=
  (∀ x q, u.1.lookup x = some q → τ x = q) ∧ ∀ e ∈ u.2, (e.1.subst τ).evalT T θ = e.2.evalT T θ

theorem UnifiedEquates.of_extends {T : GTheory Sig} {τ : TermMetaId → Sig.GTermPattern}
    {θ : Sig.TermValuation} {u u' : Unified Sig} (h : UnifiedEquates T τ θ u')
    (he : UnifiedExtends u u') : UnifiedEquates T τ θ u :=
  ⟨fun x q hx => h.1 x q (he.1 x q hx), fun e he' => h.2 e (he.2 e he')⟩

mutual

theorem unifyTerm_equates_of (T : GTheory Sig) (sorted : List TermMetaId)
    {τ : TermMetaId → Sig.GTermPattern} {θ : Sig.TermValuation} :
    ∀ (l r : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted l r u = some u' →
      UnifiedEquates T τ θ u' → (l.subst τ).evalT T θ = r.evalT T θ
  | .metaVar x, q, u, u', h, hq => by
      simp only [unifyTerm] at h
      split at h
      · split at h
        · cases h; exact hq.2 _ List.mem_cons_self
        · cases h
          have := hq.1 x q (by rw [Bindings.lookup_cons]; simp)
          simp [GTermPattern.evalT, this]
      · rename_i old hl
        split at h
        · rename_i he
          cases h
          have := hq.1 x old hl
          simp [GTermPattern.evalT, this, he]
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
        simp only [GTermPattern.evalT, GTermPattern.subst_func, GTermPattern.eval_func]
        refine T.normFunc_congr f _ _ ?_
        simpa [List.map_map, Function.comp_def, GTermPattern.evalT] using
          unifyTermList_equates_of T sorted xs ys u u' h hq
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
      unifyTermList T sorted ls rs u = some u' → UnifiedEquates T τ θ u' →
      ls.map (fun p => (p.subst τ).evalT T θ) = rs.map fun p => p.evalT T θ
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, u, u', h, hq => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨unifyTerm_equates_of T sorted x y u u₁ h₁
          (hq.of_extends (unifyTermList_extends T sorted xs ys u₁ u' h₂)),
        unifyTermList_equates_of T sorted xs ys u₁ u' h₂ hq⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [unifyTermList] at h

end

/-- What a unification found, with its unbound parameters renamed above `off`
(`Bindings.toSubstOffset`), agrees with every solution of the equations it leaves
(`Unified.equations`). -/
theorem unifiedEquates_of_equations {T : GTheory Sig} {u : Unified Sig} {off : Nat}
    {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.evalT T θ = b.evalT T θ) :
    UnifiedEquates T (u.1.toSubstOffset off) θ u := by
  refine ⟨fun x q hx => by simp [Bindings.toSubstOffset, hx], fun e he => ?_⟩
  by_cases hs : e.1.subst (u.1.toSubstOffset off) = e.2
  · rw [hs]
  · refine hθ _ _ ?_
    simp only [Unified.equations, List.mem_filterMap, List.mem_reverse]
    exact ⟨e, he, by simp [hs]⟩

/-- **Each equation a unification keeps is solved** by a solution of the equations it leaves,
its parameters replaced as in the unification's substitution. -/
theorem equates_of_mem_equations {T : GTheory Sig} {u : Unified Sig} {off : Nat}
    {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.evalT T θ = b.evalT T θ)
    {e : Sig.GTermPattern × Sig.GTermPattern} (he : e ∈ u.2) :
    (e.1.subst (u.1.toSubstOffset off)).evalT T θ = e.2.evalT T θ :=
  (unifiedEquates_of_equations hθ).2 e he

/-- **What `unifyTerm` keeps makes its two patterns one**, modulo the theory: the converse of
`unifyTerm_sound`, for the substitution the unification found (its unbound parameters renamed
above `off`) and a solution of the equations it leaves. -/
theorem unifyTerm_equates {T : GTheory Sig} {sorted : List TermMetaId} {p q : Sig.GTermPattern}
    {u : Unified Sig} (h : unifyTerm T sorted p q ([], []) = some u) {off : Nat}
    {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.evalT T θ = b.evalT T θ) :
    (p.subst (u.1.toSubstOffset off)).evalT T θ = q.evalT T θ :=
  unifyTerm_equates_of T sorted p q _ u h (unifiedEquates_of_equations hθ)

/-- **What `unifyFact` keeps makes its two facts one**, modulo the theory
(`unifyTerm_equates`). -/
theorem unifyFact_equates {T : GTheory Sig} {sorted : List TermMetaId} {F P : GFactPattern Sig}
    {u : Unified Sig} (h : unifyFact T sorted F P = some u) {off : Nat} {θ : Sig.TermValuation}
    (hθ : ∀ a b, Constraint.eqTerm a b ∈ u.equations off → a.evalT T θ = b.evalT T θ) :
    (F.subst (u.1.toSubstOffset off)).evalT T θ = P.evalT T θ := by
  have hq := unifiedEquates_of_equations hθ
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F <;> cases P <;> simp only [unifyFact, reduceCtorEq] at h
  case ProtoFact.ProtoFact s as t bs =>
    split at h
    · rename_i hst
      subst hst
      have := unifyTermList_equates_of T sorted as bs _ u h hq
      simp only [GFact.subst, GFact.eval, GFact.mapTerms, List.map_map]
      congr 1
    · cases h
  all_goals
    simp only [GFact.subst, GFact.eval, GFact.mapTerms]
    have := unifyTerm_equates_of T sorted _ _ _ u h hq
    simp only [GTermPattern.evalT] at this
    rw [this]

/-- **The equations between the parts of two patterns make them one**, modulo the theory,
where they are solved: the converse of `unifyPartsN`, which keeps an equation whole wherever it
does not split it.  Normalization is a congruence (`GTheory.normFunc_congr`). -/
theorem unifyPartsN_equates {T : GTheory Sig} {argwise : Sig.FunSym → Nat → Bool}
    {θ : Sig.TermValuation} :
    ∀ (n : Nat) (a b : Sig.GTermPattern),
      (∀ e ∈ unifyPartsN argwise n a b, e.1.evalT T θ = e.2.evalT T θ) → a.evalT T θ = b.evalT T θ
  | 0, a, b, h => by
      simp only [unifyPartsN] at h
      split at h
      · rename_i hab; rw [hab]
      · exact h _ List.mem_cons_self
  | n + 1, a, b, h => by
      by_cases hab : a = b
      · rw [hab]
      have hkeep : (a, b) ∈ unifyPartsN argwise (n + 1) a b → a.evalT T θ = b.evalT T θ :=
        fun hm => h _ hm
      cases a with
      | func f as =>
          cases b with
          | func g bs =>
              by_cases hc : f = g ∧ argwise f as.length = true ∧ as.length = bs.length
              · obtain ⟨rfl, haw, hlen⟩ := hc
                have hparts : unifyPartsN argwise (n + 1) (.func f as) (.func f bs) =
                    (as.zip bs).flatMap fun p => unifyPartsN argwise n p.1 p.2 := by
                  have haw' : argwise f bs.length = true := hlen ▸ haw
                  simp only [unifyPartsN, hab, ↓reduceIte, haw', hlen, and_self]
                rw [hparts] at h
                simp only [GTermPattern.evalT, GTermPattern.eval_func]
                refine T.normFunc_congr f _ _ ?_
                simp only [List.map_map]
                refine List.ext_getElem (by simpa using hlen) fun i hi hi' => ?_
                simp only [List.getElem_map, Function.comp_apply]
                have hi₁ : i < as.length := by simpa using hi
                have hi₂ : i < bs.length := by simpa using hi'
                refine unifyPartsN_equates (argwise := argwise) n _ _ fun e he => h e ?_
                refine List.mem_flatMap.mpr ⟨(as[i], bs[i]), ?_, he⟩
                exact List.mem_iff_getElem.mpr ⟨i, by simp [hi₁, hi₂], by simp⟩
              · exact hkeep (by simp [unifyPartsN, hab, hc])
          | _ => exact hkeep (by simp [unifyPartsN, hab])
      | _ => exact hkeep (by simp [unifyPartsN, hab])

end Tamalean.Metatheory.Refutation.Search
