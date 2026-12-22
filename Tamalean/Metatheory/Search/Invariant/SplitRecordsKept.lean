module

public import Tamalean.Metatheory.Search.Invariant.SplitRecords
import Tamalean.Metatheory.Search.Resolution
import Tamalean.Metatheory.Search.OpeningMoves
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Proof.Checker.DefVariantsSound
import Tamalean.Metatheory.Proof.Constraints.SortedClashSound
import Tamalean.Metatheory.Proof.Checker.SolveForSound
import Tamalean.Metatheory.Proof.Checker.GroupMovesSound

/-!
# The substitution and the replacements keep the recorded splits

What every split by variants a path records leaves in the context (`SplitsHeld`) holds at every
leaf the search reaches where the moves take what `SplitMoves` says
(`SearchReachable.splitsHeld`, `SplitRecords.lean`).  This file proves two of its three fields
from the third, `SplitMoves.fresh` (a case of a move brings in no metavariable of a recorded split
that its context does not have free): the substitution of a definition keeps the recorded splits,
each rewritten as the bookkeeping rewrites it (`splitsHeld_substitute`), and so does a case of a
reduction that replaces constraints of its context (`splitsHeld_replace`).

The statement reads the context's equations through the values they give (`JoinedBy`), so both
proofs carry each equation the statement reads to one of the new context that gives, under every
valuation, the old one's values under the substitution or implies it:

* the substitution writes each equation it changes with `?x` replaced, in normal form where that
  changes it (`Constraint.substituteNormal`), whose values are those of the equation at the values
  the substitution gives (`pairImage`); a pair below argument-wise heads holds where its equation
  does (`alignArgwise_solved`).  It writes a normal-form condition with `?x` replaced only where
  the instance of `t` is a normal form, and leaves it as it is otherwise, in which case it keeps
  the definition of `?x`, which gives `?x` the value of `t` (`substitutionDefinition`).
* a replacement drops equations and sort conditions and puts in front what implies them
  (`ReplaceFits`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Values -/

/-- **The value of a pattern with `σ` substituted is its value at the values `σ` gives.** -/
theorem evalT_subst_eq (T : GTheory Sig) (σ : TermMetaId → Sig.GTermPattern)
    (p : Sig.GTermPattern) (θ : Sig.TermValuation) :
    (p.subst σ).evalT T θ = p.evalT T (fun m => (σ m).eval θ) := by
  unfold GTermPattern.evalT
  rw [GTermPattern.eval_subst]

/-- **Equations whose solutions solve `G` at the values `σ` gives carry what `G` makes hold,
under `σ`.** -/
theorem JoinedBy.subst {T : GTheory Sig} {G G' : List (Sig.GTermPattern × Sig.GTermPattern)}
    {σ : TermMetaId → Sig.GTermPattern}
    (hG : ∀ θ, (∀ g ∈ G', g.1.evalT T θ = g.2.evalT T θ) →
      ∀ g ∈ G, (g.1.subst σ).evalT T θ = (g.2.subst σ).evalT T θ)
    {a b : Sig.GTermPattern} (h : JoinedBy T G a b) : JoinedBy T G' (a.subst σ) (b.subst σ) := by
  intro θ hθ
  rw [evalT_subst_eq, evalT_subst_eq]
  refine h _ fun g hg => ?_
  rw [← evalT_subst_eq, ← evalT_subst_eq]
  exact hG θ hθ g hg

/-- **What equations make hold depends only on the values of the two patterns.** -/
theorem JoinedBy.congr {T : GTheory Sig} {G : List (Sig.GTermPattern × Sig.GTermPattern)}
    {a a' b b' : Sig.GTermPattern} (h : JoinedBy T G a b)
    (ha : ∀ θ, a'.evalT T θ = a.evalT T θ) (hb : ∀ θ, b'.evalT T θ = b.evalT T θ) :
    JoinedBy T G a' b' :=
  fun θ hθ => by rw [ha, hb]; exact h θ hθ

/-- **Equations that imply those of `G` make hold what `G` does.** -/
theorem JoinedBy.of_implies {T : GTheory Sig} {G G' : List (Sig.GTermPattern × Sig.GTermPattern)}
    (hG : ∀ θ, (∀ g ∈ G', g.1.evalT T θ = g.2.evalT T θ) → ∀ g ∈ G, g.1.evalT T θ = g.2.evalT T θ)
    {a b : Sig.GTermPattern} (h : JoinedBy T G a b) : JoinedBy T G' a b :=
  fun θ hθ => h θ (hG θ hθ)

/-! ## Equations below argument-wise heads -/

/-- Two lists a map sends to one list are sent to one value pairwise. -/
theorem map_eq_of_mem_zip {α β : Type} {f : α → β} :
    ∀ {as bs : List α}, as.map f = bs.map f → ∀ p ∈ as.zip bs, f p.1 = f p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | a :: as, b :: bs, h, p, hp => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1
      · exact map_eq_of_mem_zip h.2 p hp

/-- **A pair of an equation below argument-wise heads holds where the equation does**: the
carrier normalizes an application of an argument-wise symbol argument by argument
(`GTheory.argwise_sound`). -/
theorem alignArgwise_solved {T : GTheory Sig} {θ : Sig.TermValuation} :
    ∀ (n : Nat) (A B : Sig.GTermPattern), A.evalT T θ = B.evalT T θ →
      ∀ g ∈ alignArgwise T.argwise n A B, g.1.evalT T θ = g.2.evalT T θ
  | 0, A, B, h, g, hg => by
      simp only [alignArgwise, List.mem_singleton] at hg
      subst hg
      exact h
  | n + 1, A, B, h, g, hg => by
      simp only [alignArgwise, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact h
      · split at hg
        · rename_i f as f' bs
          split_ifs at hg with hc
          · obtain ⟨rfl, harg, -⟩ := hc
            obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp hg
            refine alignArgwise_solved n p.1 p.2 ?_ g hgp
            have h' := h
            simp only [GTermPattern.evalT, GTermPattern.eval_func, T.argwise_sound f harg,
              GTerm.func.injEq, true_and, List.map_map] at h'
            exact map_eq_of_mem_zip (f := fun a => T.normTerm (a.eval θ)) h' p hp
          · simp at hg
        · simp at hg

/-! ## The substitution of a definition -/

section Substitution

variable {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}

/-- `?x` is in no pattern with `t` for it, where `t` does not have it. -/
theorem not_mem_metas_substAt_subst (hxt : x ∉ t.metas) (p : Sig.GTermPattern) :
    x ∉ (p.subst (substAt x t)).metas := by
  intro h
  obtain ⟨m, -, hm⟩ := exists_of_mem_metas_subst _ p h
  unfold substAt at hm
  split at hm
  · exact hxt hm
  · rename_i hne
    simp only [GTerm.metas, List.mem_singleton] at hm
    exact hne hm.symm

/-- A pattern without `?x` is its own substitution. -/
theorem subst_substAt_of_not_mem {p : Sig.GTermPattern} (h : x ∉ p.metas) :
    p.subst (substAt x t) = p :=
  GTermPattern.subst_eq_self_of p fun m hm => by
    have : m ≠ x := fun e => h (e ▸ hm)
    simp [substAt, this]

/-- **The recorded split of a pair that is not the defining equation has the values of the pair
under the substitution** (`splitPairSubst`). -/
theorem splitPairSubst_evalT {l r : Sig.GTermPattern}
    (h : definesAt x t (.atom true (.mEq l r)) = false) (θ : Sig.TermValuation) :
    (splitPairSubst T x t (l, r)).1.evalT T θ = (l.subst (substAt x t)).evalT T θ ∧
      (splitPairSubst T x t (l, r)).2.evalT T θ = (r.subst (substAt x t)).evalT T θ := by
  simp only [splitPairSubst, h, Bool.false_eq_true, ↓reduceIte]
  constructor
  · split
    · rename_i he
      rw [he]
    · exact normTerm_eval_normNodeTerm T _ θ
  · split
    · rename_i he
      rw [he]
    · exact normTerm_eval_normNodeTerm T _ θ

/-- **The equation of an equation of the context under the substitution**, as the checker writes
it, where it is not the defining equation: its sides have the values of the equation's under the
substitution, and neither has `?x`. -/
theorem substituteNormal_eq_image (hxt : x ∉ t.metas) {A B : Sig.GTermPattern}
    (hdef : definesAt x t (.atom true (.mEq A B)) = false) :
    ∃ A' B', Constraint.substituteNormal T x t (.formula (.atom true (.mEq A B))) =
        Constraint.eqTerm A' B' ∧
      (∀ θ, A'.evalT T θ = (A.subst (substAt x t)).evalT T θ) ∧
      (∀ θ, B'.evalT T θ = (B.subst (substAt x t)).evalT T θ) ∧
      x ∉ A'.metas ∧ x ∉ B'.metas := by
  have hs : Constraint.substitute T x t (.formula (.atom true (.mEq A B))) =
      Constraint.eqTerm (A.subst (substAt x t)) (B.subst (substAt x t)) := by
    simp [Constraint.substitute, substFormula, hdef, NNFFormula.captureFree, NNFFormula.subst,
      FormulaAtom.subst, Constraint.eqTerm]
  have hA := not_mem_metas_substAt_subst hxt A
  have hB := not_mem_metas_substAt_subst hxt B
  rcases Constraint.substituteNormal_respells T x t (.formula (.atom true (.mEq A B))) with h | h
  · exact ⟨_, _, h.trans hs, fun _ => rfl, fun _ => rfl, hA, hB⟩
  · rw [hs] at h
    rcases Constraint.toNormal_eqTerm T (A.subst (substAt x t)) (B.subst (substAt x t)) with
      h' | h'
    · exact ⟨_, _, h.trans h', fun _ => rfl, fun _ => rfl, hA, hB⟩
    · exact ⟨_, _, h.trans h', fun θ => normTerm_eval_normNodeTerm T _ θ,
        fun θ => normTerm_eval_normNodeTerm T _ θ,
        fun hm => hA (mem_metas_normNodeTerm T hm), fun hm => hB (mem_metas_normNodeTerm T hm)⟩

/-- A constraint the defining equation is not stays where the definition is dropped. -/
theorem mem_dropDefinition_of_not_subst {C : Ctx Sig} {c : Constraint Sig} (hc : c ∈ C)
    (hs : isSubstEquation x t c = false) : c ∈ dropDefinition x t C := by
  rcases dropDefinition_cases x t C with h | ⟨h, -⟩ <;> rw [h]
  · exact hc
  · exact List.mem_filter.mpr ⟨hc, by simp [hs]⟩

/-- An equation without `?x` is not the defining equation of `?x`. -/
theorem isSubstEquation_eqTerm {A B : Sig.GTermPattern} (hA : x ∉ A.metas) (hB : x ∉ B.metas) :
    isSubstEquation x t (Constraint.eqTerm A B) = false := by
  simp only [isSubstEquation, Bool.or_eq_false_iff, decide_eq_false_iff_not]
  constructor
  · intro h
    simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.mEq.injEq, true_and] at h
    exact hA (by simp [h.1])
  · intro h
    simp only [Constraint.eqTerm, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.mEq.injEq, true_and] at h
    exact hB (by simp [h.2])

end Substitution

/-- **A pair of an equation below argument-wise heads has only metavariables of the equation.** -/
theorem metas_of_alignArgwise_pair {argwise : Sig.FunSym → Bool} {m : TermMetaId} :
    ∀ (n : Nat) (A B : Sig.GTermPattern), ∀ g ∈ alignArgwise argwise n A B,
      m ∈ g.1.metas ∨ m ∈ g.2.metas → m ∈ A.metas ∨ m ∈ B.metas
  | 0, A, B, g, hg, hm => by
      simp only [alignArgwise, List.mem_singleton] at hg
      subst hg
      exact hm
  | n + 1, A, B, g, hg, hm => by
      simp only [alignArgwise, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hm
      · split at hg
        · rename_i f as f' bs
          split_ifs at hg with hc
          · obtain ⟨p, hp, hgp⟩ := List.mem_flatMap.mp hg
            have hp' := List.of_mem_zip hp
            rcases metas_of_alignArgwise_pair n p.1 p.2 g hgp hm with h | h
            · exact .inl (by simp only [GTermPattern.metas_func, List.mem_flatMap]
                             exact ⟨p.1, hp'.1, h⟩)
            · exact .inr (by simp only [GTermPattern.metas_func, List.mem_flatMap]
                             exact ⟨p.2, hp'.2, h⟩)
          · simp at hg
        · simp at hg

/-- **A metavariable of a pair of the context's equations is one of a constraint of the
context.** -/
theorem freeMetas_of_mem_ctxEqPairs {T : GTheory Sig} {C : Ctx Sig}
    {g : Sig.GTermPattern × Sig.GTermPattern}
    (hg : g ∈ ctxEqPairs T C) {m : TermMetaId} (hm : m ∈ g.1.metas ∨ m ∈ g.2.metas) :
    ∃ c ∈ C, m ∈ c.freeMetas := by
  unfold ctxEqPairs at hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.mp hg
  split at hgc
  case h_2 => simp at hgc
  rename_i A B
  refine ⟨_, hc, ?_⟩
  rcases metas_of_alignArgwise_pair _ A B g hgc hm with h | h <;>
    simp [Constraint.freeMetas, NNFFormula.freeTermMetas, FormulaAtom.toTrace,
      TraceFormula.termMetas, h]

/-- A metavariable a constraint has free is one of its metavariables. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.mem_termMetas_of_mem_freeMetas
    {c : Constraint Sig} {m : TermMetaId} (h : m ∈ c.freeMetas) : m ∈ c.termMetas := by
  cases c with
  | formula φ | solved φ => exact mem_termMetas_of_mem_free φ h
  | _ => exact h

section Context

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C X : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern}

/-- **The context the substitution of `t` for `?x` writes** (`Rewritten.substitute`): the
definition in front where the context has it only below symbols, each constraint with `?x`
replaced as the checker writes it, then without the defining equation where nothing else reads
`?x`. -/
abbrev substCtx (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (C X : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) : Ctx Sig :=
  dropDefinition x t (X.map (Constraint.toNormal registry.theory) ++
    C.map (Constraint.substituteNormal registry.theory x t))

/-- **Each pair of the context's equations, under the substitution, holds where a pair of the new
context does**, or holds under every valuation: the equation's image as the checker writes it,
whose values are those of the equation at the values the substitution gives
(`substituteNormal_eq_image`), and a pair below argument-wise heads holds where its equation does
(`alignArgwise_solved`); the defining equation becomes `t = t`. -/
theorem pairImage (hf : SubstituteFits registry C x t X)
    {g : Sig.GTermPattern × Sig.GTermPattern} (hg : g ∈ ctxEqPairs registry.theory C) :
    (∀ θ, (g.1.subst (substAt x t)).evalT registry.theory θ =
      (g.2.subst (substAt x t)).evalT registry.theory θ) ∨
    ∃ g' ∈ ctxEqPairs registry.theory (substCtx registry C X x t), ∀ θ,
      g'.1.evalT registry.theory θ = g'.2.evalT registry.theory θ →
        (g.1.subst (substAt x t)).evalT registry.theory θ =
          (g.2.subst (substAt x t)).evalT registry.theory θ := by
  have hxt := hf.1
  unfold ctxEqPairs at hg
  obtain ⟨c, hc, hgc⟩ := List.mem_flatMap.mp hg
  split at hgc
  case h_2 => simp at hgc
  rename_i A B
  cases hdef : definesAt x t (.atom true (.mEq A B))
  · obtain ⟨A', B', he, hA, hB, hxA, hxB⟩ :=
      substituteNormal_eq_image (T := registry.theory) hxt hdef
    refine .inr ⟨(A', B'), mem_ctxEqPairs_of_mem _ (mem_dropDefinition_of_not_subst
      (List.mem_append_right _ (List.mem_map.mpr ⟨_, hc, he⟩)) (isSubstEquation_eqTerm hxA hxB)),
      fun θ hθ => ?_⟩
    have key : (A.subst (substAt x t)).evalT registry.theory θ =
        (B.subst (substAt x t)).evalT registry.theory θ := by
      rw [← hA, ← hB]
      exact hθ
    rw [evalT_subst_eq, evalT_subst_eq] at key
    rw [evalT_subst_eq, evalT_subst_eq]
    exact alignArgwise_solved _ A B key g hgc
  · refine .inl fun θ => ?_
    have hxx : (GTermPattern.metaVar x : Sig.GTermPattern).subst (substAt x t) = t := by
      simp [substAt]
    rcases (by simpa [definesAt] using hdef :
        (A = .metaVar x ∧ B = t) ∨ (A = t ∧ B = .metaVar x)) with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hA, hB] at hgc
      have hg' : g = (.metaVar x, t) := by simpa [alignDepth, alignArgwise] using hgc
      rw [hg']
      simp only [hxx, subst_substAt_of_not_mem hxt]
    · rw [hA, hB] at hgc
      have hg' : g = (t, .metaVar x) := by
        cases t <;> simpa [alignDepth, alignArgwise] using hgc
      rw [hg']
      simp only [hxx, subst_substAt_of_not_mem hxt]

/-- **A normal-form condition of the context is in the new context with `?x` replaced, or as it
is where the definition stays**: the checker replaces `?x` in it only where the instance of `t` is
a normal form; else it leaves the condition, which then reads `?x`, so the defining equation is
not dropped. -/
theorem irreducibleImage {p : Sig.GTermPattern} (hp : Constraint.irreducible p ∈ C) :
    Constraint.irreducible (p.subst (substAt x t)) ∈ substCtx registry C X x t ∨
      (Constraint.irreducible p ∈ substCtx registry C X x t ∧
        substCtx registry C X x t = X.map (Constraint.toNormal registry.theory) ++
          C.map (Constraint.substituteNormal registry.theory x t)) := by
  have hs : ∀ q, isSubstEquation x t (Constraint.irreducible q : Constraint Sig) = false := by
    intro q
    simp [isSubstEquation, Constraint.eqTerm]
  have hmem : Constraint.substituteNormal registry.theory x t (.irreducible p) ∈
      X.map (Constraint.toNormal registry.theory) ++
        C.map (Constraint.substituteNormal registry.theory x t) :=
    List.mem_append_right _ (List.mem_map_of_mem hp)
  have himg : Constraint.substituteNormal registry.theory x t (.irreducible p) =
        .irreducible (p.subst (substAt x t)) ∨
      Constraint.substituteNormal registry.theory x t (.irreducible p) = .irreducible p := by
    rcases Constraint.substituteNormal_respells registry.theory x t (.irreducible p) with h | h <;>
      rw [h] <;> simp only [Constraint.substitute] <;> split <;>
      simp [Constraint.toNormal_irreducible]
  rcases himg with h | h
  · rw [h] at hmem
    exact .inl (mem_dropDefinition_of_not_subst hmem (hs _))
  · rw [h] at hmem
    by_cases hxp : x ∈ p.metas
    · refine .inr ⟨mem_dropDefinition_of_not_subst hmem (hs _), ?_⟩
      rcases dropDefinition_cases x t (X.map (Constraint.toNormal registry.theory) ++
          C.map (Constraint.substituteNormal registry.theory x t)) with he | ⟨-, hno⟩
      · exact he
      · exact absurd hxp (hno _ hmem (hs _))
    · rw [subst_substAt_of_not_mem hxp]
      exact .inl (mem_dropDefinition_of_not_subst hmem (hs _))

/-- **An equation, as the checker writes it, has the values of its sides.** -/
theorem eqTerm_toNormal_values (T : GTheory Sig) (a b : Sig.GTermPattern) :
    ∃ a' b', (Constraint.eqTerm a b).toNormal T = Constraint.eqTerm a' b' ∧
      (∀ θ, a'.evalT T θ = a.evalT T θ) ∧ ∀ θ, b'.evalT T θ = b.evalT T θ := by
  rcases Constraint.toNormal_eqTerm T a b with h | h
  · exact ⟨a, b, h, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨_, _, h, fun θ => normTerm_eval_normNodeTerm T a θ,
      fun θ => normTerm_eval_normNodeTerm T b θ⟩

/-- **The new context keeps a pair that gives `?x` the value of `t`, or it has no `?x` at all**:
where the substitution does not drop the defining equation, the checker leaves it as it is, or in
normal form; where it drops it, nothing else read `?x`. -/
theorem substitutionDefinition (hf : SubstituteFits registry C x t X) :
    (∃ g ∈ ctxEqPairs registry.theory (substCtx registry C X x t), ∀ θ,
      g.1.evalT registry.theory θ = g.2.evalT registry.theory θ →
        (GTermPattern.metaVar x).evalT registry.theory θ = t.evalT registry.theory θ) ∨
    ∀ c ∈ substCtx registry C X x t, x ∉ c.termMetas := by
  rcases dropDefinition_cases x t (X.map (Constraint.toNormal registry.theory) ++
      C.map (Constraint.substituteNormal registry.theory x t)) with he | ⟨he, hno⟩
  · left
    -- the defining equation, as the checker leaves it
    have hdef : ∀ a b, definesAt x t (.atom true (.mEq a b)) = true →
        Constraint.formula (.atom true (.mEq a b)) ∈ C →
        ∃ a' b', Constraint.eqTerm a' b' ∈ substCtx registry C X x t ∧
          (∀ θ, a'.evalT registry.theory θ = a.evalT registry.theory θ) ∧
          ∀ θ, b'.evalT registry.theory θ = b.evalT registry.theory θ := by
      intro a b hd hab
      have hsub : Constraint.substitute registry.theory x t (.formula (.atom true (.mEq a b))) =
          .formula (.atom true (.mEq a b)) := by
        simp [Constraint.substitute, substFormula, hd]
      have hmem := List.mem_append_right (X.map (Constraint.toNormal registry.theory))
        (List.mem_map_of_mem (f := Constraint.substituteNormal registry.theory x t) hab)
      unfold substCtx
      rw [he]
      rcases Constraint.substituteNormal_respells registry.theory x t
          (.formula (.atom true (.mEq a b))) with h | h <;> rw [h, hsub] at hmem
      · exact ⟨a, b, hmem, fun _ => rfl, fun _ => rfl⟩
      · obtain ⟨a', b', h', ha, hb⟩ := eqTerm_toNormal_values registry.theory a b
        exact ⟨a', b', by rw [← h']; exact hmem, ha, hb⟩
    rcases hf.2 with ⟨hin | hin, -⟩ | ⟨-, rfl⟩
    · obtain ⟨a', b', hm, ha, hb⟩ := hdef _ _ (by simp [definesAt]) hin
      exact ⟨(a', b'), mem_ctxEqPairs_of_mem _ hm, fun θ h => by rw [← ha, ← hb]; exact h⟩
    · obtain ⟨a', b', hm, ha, hb⟩ := hdef _ _ (by simp [definesAt]) hin
      exact ⟨(a', b'), mem_ctxEqPairs_of_mem _ hm, fun θ h => by rw [← ha, ← hb]; exact h.symm⟩
    · obtain ⟨a', b', h', ha, hb⟩ :=
        eqTerm_toNormal_values registry.theory (.metaVar x) t
      refine ⟨(a', b'), mem_ctxEqPairs_of_mem _ ?_, fun θ h => by rw [← ha, ← hb]; exact h⟩
      unfold substCtx
      rw [he, ← h']
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
  · right
    intro c hc
    unfold substCtx at hc
    rw [he] at hc
    obtain ⟨hc, hk⟩ := List.mem_filter.mp hc
    exact hno c hc (by simpa using hk)

end Context

/-! ## A recorded split under the substitution -/

/-- **A witness picked for each member of a list that has one.** -/
theorem exists_witnesses {α : Type} (L : List α) (P A : α → Prop) (Q : α → α → Prop)
    (h : ∀ g ∈ L, P g ∨ ∃ g', A g' ∧ Q g g') :
    ∃ L' : List α, (∀ g' ∈ L', A g') ∧ ∀ g ∈ L, P g ∨ ∃ g' ∈ L', Q g g' := by
  induction L with
  | nil => exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h⟩
  | cons a L ih =>
      obtain ⟨L', hA, hL⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
      rcases h a List.mem_cons_self with ha | ⟨g', hg', hq⟩
      · refine ⟨L', hA, fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | hg
        · exact .inl ha
        · exact hL g hg
      · refine ⟨g' :: L', fun g hg => ?_, fun g hg => ?_⟩
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact hg'
          · exact hA g hg
        · rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr ⟨g', List.mem_cons_self, hq⟩
          · exact (hL g hg).imp id fun ⟨g'', h₁, h₂⟩ => ⟨g'', List.mem_cons_of_mem _ h₁, h₂⟩

/-- **What equations make hold is kept by patterns with the same values where they hold.** -/
theorem JoinedBy.congr' {T : GTheory Sig} {G : List (Sig.GTermPattern × Sig.GTermPattern)}
    {a a' b b' : Sig.GTermPattern} (h : JoinedBy T G a b)
    (ha : ∀ θ, (∀ g ∈ G, g.1.evalT T θ = g.2.evalT T θ) → a'.evalT T θ = a.evalT T θ)
    (hb : ∀ θ, (∀ g ∈ G, g.1.evalT T θ = g.2.evalT T θ) → b'.evalT T θ = b.evalT T θ) :
    JoinedBy T G a' b' :=
  fun θ hθ => by rw [ha θ hθ, hb θ hθ]; exact h θ hθ

section Record

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {C X : Ctx Sig} {x : TermMetaId} {t : Sig.GTermPattern}

/-- **The substitution reads `?x` and the metavariables of `t` off a constraint of the
context.** -/
theorem SubstituteFits.read (hf : SubstituteFits registry C x t X) {m : TermMetaId}
    (hm : m = x ∨ m ∈ t.metas) : ∃ c ∈ C, m ∈ c.freeMetas := by
  have hx : m ∈ (GTermPattern.metaVar x : Sig.GTermPattern).metas ∨ m ∈ t.metas := by
    rcases hm with rfl | hm
    · exact .inl (by simp)
    · exact .inr hm
  rcases hf.2 with ⟨hin | hin, -⟩ | ⟨hin | hin, -⟩
  · exact freeMetas_of_mem_ctxEqPairs (mem_ctxEqPairs_of_mem registry.theory hin) hx
  · exact freeMetas_of_mem_ctxEqPairs (mem_ctxEqPairs_of_mem registry.theory hin) hx.symm
  · exact freeMetas_of_mem_ctxEqPairs hin hx
  · exact freeMetas_of_mem_ctxEqPairs hin hx.symm

/-- A metavariable of neither a pattern nor `t` is not one of the pattern with `t` for `?x`. -/
theorem not_mem_metas_subst_substAt_of {m : TermMetaId} {p : Sig.GTermPattern}
    (hp : m ∉ p.metas) (ht : m ∉ t.metas) : m ∉ (p.subst (substAt x t)).metas := by
  intro h
  obtain ⟨k, hk, hmk⟩ := exists_of_mem_metas_subst _ p h
  unfold substAt at hmk
  split at hmk
  · exact ht hmk
  · simp only [GTerm.metas, List.mem_singleton] at hmk
    exact hp (hmk ▸ hk)

/-- **The recorded pair under the substitution has only metavariables of the pair under it.** -/
theorem mem_metas_splitPairSubst {T : GTheory Sig} {l r : Sig.GTermPattern}
    (h : definesAt x t (.atom true (.mEq l r)) = false) {m : TermMetaId} :
    (m ∈ (splitPairSubst T x t (l, r)).1.metas → m ∈ (l.subst (substAt x t)).metas) ∧
      (m ∈ (splitPairSubst T x t (l, r)).2.metas → m ∈ (r.subst (substAt x t)).metas) := by
  simp only [splitPairSubst, h, Bool.false_eq_true, ↓reduceIte]
  constructor
  · split
    · rename_i he
      rw [he]
      exact id
    · exact mem_metas_normNodeTerm T
  · split
    · rename_i he
      rw [he]
      exact id
    · exact mem_metas_normNodeTerm T

/-- The defining equation is recorded as it is. -/
theorem splitPairSubst_of_defines {T : GTheory Sig} {l r : Sig.GTermPattern}
    (h : definesAt x t (.atom true (.mEq l r)) = true) : splitPairSubst T x t (l, r) = (l, r) := by
  simp [splitPairSubst, h]

/-- A metavariable other than `?x` stays as it is in a recorded pair. -/
theorem splitPairSubst_metaVar {T : GTheory Sig} {l r : Sig.GTermPattern} {m : TermMetaId}
    (hmx : m ≠ x) :
    (l = .metaVar m → (splitPairSubst T x t (l, r)).1 = .metaVar m) ∧
      (r = .metaVar m → (splitPairSubst T x t (l, r)).2 = .metaVar m) := by
  have hs : (GTermPattern.metaVar m : Sig.GTermPattern).subst (substAt x t) = .metaVar m := by
    simp [substAt, hmx]
  unfold splitPairSubst
  constructor <;> rintro rfl <;> split <;> simp [hs]

/-- **A recorded pair that is a definition the context dropped stays one under the substitution**,
where the new context has no metavariable of the pair that the context does not have free: the
substitution reads `?x` and the metavariables of `t` off the context, so it leaves the pair's
metavariable alone, and the recorded pair has the values of the pair under the substitution. -/
theorem droppedDef_substitute (hf : SubstituteFits registry C x t X) {l r : Sig.GTermPattern}
    (hd : DroppedDef C l r)
    (hm : ∀ m, m ∈ l.metas ∨ m ∈ r.metas → (∀ c ∈ C, m ∉ c.freeMetas) →
      ∀ c ∈ substCtx registry C X x t, m ∉ c.freeMetas) :
    definesAt x t (.atom true (.mEq l r)) = false ∧
      DroppedDef (substCtx registry C X x t) (splitPairSubst registry.theory x t (l, r)).1
        (splitPairSubst registry.theory x t (l, r)).2 := by
  obtain ⟨m, hmside, hun⟩ := hd
  have hmx : m ≠ x := fun e => by
    obtain ⟨c, hc', hmc⟩ := hf.read (.inl e)
    exact hun c hc' hmc
  have hmt : m ∉ t.metas := fun h => by
    obtain ⟨c, hc', hmc⟩ := hf.read (.inr h)
    exact hun c hc' hmc
  have hnd : definesAt x t (.atom true (.mEq l r)) = false := by
    cases hdf : definesAt x t (.atom true (.mEq l r))
    · rfl
    · exfalso
      rcases (by simpa [definesAt] using hdf :
          (l = .metaVar x ∧ r = t) ∨ (l = t ∧ r = .metaVar x)) with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
        rcases hmside with ⟨hlm, -⟩ | ⟨hrm, -⟩
      · exact hmx (by rw [hlm] at hl; simpa using hl)
      · exact hmt (by rw [← hr, hrm]; simp)
      · exact hmt (by rw [← hl, hlm]; simp)
      · exact hmx (by rw [hrm] at hr; simpa using hr)
  refine ⟨hnd, m, ?_, hm m ?_ hun⟩
  · rcases hmside with ⟨hlm, hmr⟩ | ⟨hrm, hml⟩
    · exact .inl ⟨(splitPairSubst_metaVar hmx).1 hlm, fun h =>
        not_mem_metas_subst_substAt_of hmr hmt ((mem_metas_splitPairSubst hnd).2 h)⟩
    · exact .inr ⟨(splitPairSubst_metaVar hmx).2 hrm, fun h =>
        not_mem_metas_subst_substAt_of hml hmt ((mem_metas_splitPairSubst hnd).1 h)⟩
  · rcases hmside with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp

/-- **Where `?x` has the value of `t`, a pattern with `t` for `?x` has the pattern's value.** -/
theorem evalT_subst_substAt {T : GTheory Sig} {θ : Sig.TermValuation}
    (h : (GTermPattern.metaVar x : Sig.GTermPattern).evalT T θ = t.evalT T θ)
    (p : Sig.GTermPattern) : (p.subst (substAt x t)).evalT T θ = p.evalT T θ :=
  evalT_subst_of_solved (fun k => by
    by_cases hk : k = x
    · subst hk
      simp only [substAt, ↓reduceIte]
      exact h.symm
    · simp [substAt, hk]) p

/-- **The pairs that give `?x` the value of `t` in the new context**: a pair of the new context,
or the recorded pair where it is the defining equation the new context dropped; or, where neither,
the new context has no `?x` and the record is not the defining equation. -/
theorem substitutionDefinition' (hf : SubstituteFits registry C x t X) (l r : Sig.GTermPattern) :
    ∃ extra : List (Sig.GTermPattern × Sig.GTermPattern),
      (∀ g ∈ extra, g ∈ ctxEqPairs registry.theory (substCtx registry C X x t) ∨
        (g = splitPairSubst registry.theory x t (l, r) ∧
          DroppedDef (substCtx registry C X x t) (splitPairSubst registry.theory x t (l, r)).1
            (splitPairSubst registry.theory x t (l, r)).2)) ∧
      ((∀ θ, (∀ g ∈ extra, g.1.evalT registry.theory θ = g.2.evalT registry.theory θ) →
        (GTermPattern.metaVar x).evalT registry.theory θ = t.evalT registry.theory θ) ∨
       ((∀ c ∈ substCtx registry C X x t, x ∉ c.freeMetas) ∧
        definesAt x t (.atom true (.mEq l r)) = false)) := by
  rcases substitutionDefinition hf with ⟨gx, hgx, hsx⟩ | hno₀
  · exact ⟨[gx], fun g hg => .inl (List.mem_singleton.mp hg ▸ hgx),
      .inl fun θ h => hsx θ (h gx List.mem_cons_self)⟩
  · have hno : ∀ c ∈ substCtx registry C X x t, x ∉ c.freeMetas :=
      fun c hc h => hno₀ c hc (Constraint.mem_termMetas_of_mem_freeMetas h)
    cases hd : definesAt x t (.atom true (.mEq l r))
    · exact ⟨[], fun _ h => by simp at h, .inr ⟨hno, rfl⟩⟩
    · have hlr := splitPairSubst_of_defines (T := registry.theory) hd
      rcases (by simpa [definesAt] using hd :
          (l = .metaVar x ∧ r = t) ∨ (l = t ∧ r = .metaVar x)) with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · refine ⟨[(l, r)], fun g hg => .inr ⟨by rw [List.mem_singleton.mp hg, hlr], ?_⟩,
          .inl fun θ h => ?_⟩
        · rw [hlr]
          exact ⟨x, .inl ⟨hl, by rw [hr]; exact hf.1⟩, hno⟩
        · have := h (l, r) List.mem_cons_self
          rw [hl, hr] at this
          exact this
      · refine ⟨[(l, r)], fun g hg => .inr ⟨by rw [List.mem_singleton.mp hg, hlr], ?_⟩,
          .inl fun θ h => ?_⟩
        · rw [hlr]
          exact ⟨x, .inr ⟨hr, by rw [hl]; exact hf.1⟩, hno⟩
        · have := h (l, r) List.mem_cons_self
          rw [hl, hr] at this
          exact this.symm

/-- **The recorded split under the substitution holds in the context it writes**, where the
context it writes has no metavariable of the pair that the context does not have free: each equation
the statement reads is carried to one of the new context, or to the recorded pair where it is a
definition the new context dropped, whose solutions solve it under the substitution (`pairImage`,
`droppedDef_substitute`), and the statement is carried by the substitution (`JoinedBy.subst`).
Where the record keeps the defining equation, or a normal-form condition keeps `?x`, the new
context gives `?x` the value of `t`, or the record does where the new context drops the definition
(`substitutionDefinition'`). -/
theorem splitHeld_substitute (hf : SubstituteFits registry C x t X) {l r : Sig.GTermPattern}
    (hs : SplitHeld registry.theory C l r)
    (hm : ∀ m, m ∈ l.metas ∨ m ∈ r.metas → (∀ c ∈ C, m ∉ c.freeMetas) →
      ∀ c ∈ substCtx registry C X x t, m ∉ c.freeMetas) :
    SplitHeld registry.theory (substCtx registry C X x t)
      (splitPairSubst registry.theory x t (l, r)).1
      (splitPairSubst registry.theory x t (l, r)).2 := by
  obtain ⟨defs, eqs, f, args, v, θv, hc⟩ := hs
  have hxt := hf.1
  have ht : t.subst (substAt x t) = t := subst_substAt_of_not_mem hxt
  -- the equations the statement reads, each carried to the new context
  have himg : ∀ g ∈ defs ++ eqs, (∀ θ, (g.1.subst (substAt x t)).evalT registry.theory θ =
        (g.2.subst (substAt x t)).evalT registry.theory θ) ∨
      ∃ g', (g' ∈ ctxEqPairs registry.theory (substCtx registry C X x t) ∨
          (g' = splitPairSubst registry.theory x t (l, r) ∧
            DroppedDef (substCtx registry C X x t) (splitPairSubst registry.theory x t (l, r)).1
              (splitPairSubst registry.theory x t (l, r)).2)) ∧
        ∀ θ, g'.1.evalT registry.theory θ = g'.2.evalT registry.theory θ →
          (g.1.subst (substAt x t)).evalT registry.theory θ =
            (g.2.subst (substAt x t)).evalT registry.theory θ := by
    intro g hg
    rcases hc.present g hg with hp | ⟨rfl, hd⟩
    · rcases pairImage hf hp with h | ⟨g', hg', h⟩
      · exact .inl h
      · exact .inr ⟨g', .inl hg', h⟩
    · obtain ⟨hnd, hd'⟩ := droppedDef_substitute hf hd hm
      refine .inr ⟨_, .inr ⟨rfl, hd'⟩, fun θ h => ?_⟩
      obtain ⟨h₁, h₂⟩ := splitPairSubst_evalT (T := registry.theory) hnd θ
      rw [← h₁, ← h₂]
      exact h
  obtain ⟨defs₀, hA₀, hd₀⟩ := exists_witnesses defs _ _ _
    fun g hg => himg g (List.mem_append_left _ hg)
  obtain ⟨eqs₀, hA₁, he₀⟩ := exists_witnesses eqs _ _ _
    fun g hg => himg g (List.mem_append_right _ hg)
  obtain ⟨extra, hAx, hxdef⟩ := substitutionDefinition' hf l r
  -- solutions of the new equations solve the old ones under the substitution
  have hImg : ∀ θ, (∀ g ∈ (extra ++ defs₀) ++ eqs₀,
        g.1.evalT registry.theory θ = g.2.evalT registry.theory θ) →
      ∀ g ∈ defs ++ eqs, (g.1.subst (substAt x t)).evalT registry.theory θ =
        (g.2.subst (substAt x t)).evalT registry.theory θ := by
    intro θ hθ g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases hd₀ g hg with h | ⟨g', hg', hq⟩
      · exact h θ
      · exact hq θ (hθ g' (by simp [hg']))
    · rcases he₀ g hg with h | ⟨g', hg', hq⟩
      · exact h θ
      · exact hq θ (hθ g' (by simp [hg']))
  have hx : (∀ θ, (∀ g ∈ (extra ++ defs₀) ++ eqs₀,
        g.1.evalT registry.theory θ = g.2.evalT registry.theory θ) →
        (GTermPattern.metaVar x).evalT registry.theory θ = t.evalT registry.theory θ) ∨
      ((∀ c ∈ substCtx registry C X x t, x ∉ c.freeMetas) ∧
        definesAt x t (.atom true (.mEq l r)) = false) :=
    hxdef.imp_left fun h θ hθ => h θ fun g hg => hθ g (by simp [hg])
  -- the recorded pair has the values of the pair under the substitution, where the new
  -- equations hold
  have hvals : ∀ θ, (∀ g ∈ (extra ++ defs₀) ++ eqs₀,
        g.1.evalT registry.theory θ = g.2.evalT registry.theory θ) →
      (splitPairSubst registry.theory x t (l, r)).1.evalT registry.theory θ =
          (l.subst (substAt x t)).evalT registry.theory θ ∧
        (splitPairSubst registry.theory x t (l, r)).2.evalT registry.theory θ =
          (r.subst (substAt x t)).evalT registry.theory θ := by
    intro θ hθ
    cases hd : definesAt x t (.atom true (.mEq l r))
    · exact splitPairSubst_evalT hd θ
    · rw [splitPairSubst_of_defines hd]
      rcases hx with h | ⟨-, hnd⟩
      · exact ⟨(evalT_subst_substAt (h θ hθ) l).symm, (evalT_subst_substAt (h θ hθ) r).symm⟩
      · rw [hd] at hnd
        cases hnd
  refine ⟨extra ++ defs₀, eqs₀, f, args.map (·.subst (substAt x t)), v,
    fun m => (θv m).subst (substAt x t), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact hAx g hg
      · exact hA₀ g hg
    · exact hA₁ g hg
  · obtain ⟨V, hV, hv⟩ := hc.table
    exact ⟨V, by rw [List.length_map]; exact hV, hv⟩
  · refine (JoinedBy.subst hImg hc.side).congr' (fun θ hθ => (hvals θ hθ).1) fun θ _ => ?_
    rw [GTermPattern.subst_func]
  · intro ap hap
    rw [List.zip_map_left] at hap
    obtain ⟨ap₀, h₀, rfl⟩ := List.mem_map.mp hap
    rcases hc.arguments ap₀ h₀ with he | hj
    · refine .inl ?_
      simp only [Prod.map, id]
      rw [he, GTermPattern.subst_subst]
    · refine .inr ?_
      have := JoinedBy.subst hImg hj
      rw [GTermPattern.subst_subst] at this
      exact this
  · intro e he
    have := JoinedBy.subst hImg (hc.sideEqs e he)
    rw [GTermPattern.subst_subst, GTermPattern.subst_subst] at this
    exact this
  · intro q hq
    obtain ⟨p, hp, hj⟩ := hc.normal q hq
    have hj' := JoinedBy.subst hImg hj
    rw [GTermPattern.subst_subst] at hj'
    rcases irreducibleImage (registry := registry) (X := X) hp with hpi | ⟨hpi, -⟩
    · exact ⟨_, hpi, hj'⟩
    · refine ⟨p, hpi, hj'.congr' (fun θ hθ => ?_) fun _ _ => rfl⟩
      rcases hx with h | ⟨hno, -⟩
      · exact (evalT_subst_substAt (h θ hθ) p).symm
      · have hxp : x ∉ p.metas := hno _ hpi
        rw [subst_substAt_of_not_mem hxp]
  · rcases hc.result with he | hj
    · refine .inl ?_
      rw [← GTermPattern.subst_subst, he, GTermPattern.subst_func]
    · exact .inr ((JoinedBy.subst hImg hj).congr' (fun _ _ => by rw [GTermPattern.subst_subst])
        fun θ hθ => (hvals θ hθ).2)

/-- **The substitution of a definition keeps every recorded split, each rewritten**, where the
context it writes has no metavariable of a recorded split that the context does not have free. -/
theorem splitsHeld_substitute (hf : SubstituteFits registry C x t X)
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld registry.theory C ps)
    (hk : RecordMetasKept ps C (substCtx registry C X x t)) :
    SplitsHeld registry.theory (substCtx registry C X x t)
      (ps.map (splitPairSubst registry.theory x t)) := by
  intro lr' hlr'
  obtain ⟨lr, hlr, rfl⟩ := List.mem_map.mp hlr'
  exact splitHeld_substitute hf (h lr hlr) (hk lr hlr)

end Record

/-- **The case of the substitution move is the context the substitution writes**
(`checkSubstituteReduction_cases`). -/
theorem substitute_case {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {l : OpenLeaf Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat} {cs : List (Supply × Ctx Sig)}
    {c : Supply × Ctx Sig} (hmove : SearchMove registry D l (.substitute x t pos, cs))
    (hc : c ∈ cs) :
    ∃ X, SubstituteFits registry l.ctx x t X ∧ c.2 = substCtx registry l.ctx X x t := by
  have hp : prunedCasesR registry D l.next l.ctx (.substitute x t pos) = some cs :=
    hmove.elim (fun h => mem_acceptedMoves_pruned h) (fun h => h.pruned)
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hc' := (List.mem_filter.mp hc).1
  rcases checkReductionFromG_cases hcs with ⟨_, _, he, -⟩ | ⟨_, _, he, -⟩ | h
  · cases he
  · cases he
  simp only [checkReductionFromR] at h
  have h' : checkSubstituteReduction registry l.next l.ctx x t pos = some cs' := h
  have hx : x ∉ t.metas := by
    intro hm
    unfold checkSubstituteReduction at h'
    simp only [List.contains_iff_mem.mpr hm, ↓reduceIte] at h'
    cases h'
  rcases checkSubstituteReduction_cases h' with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
  · rw [List.mem_singleton.mp hc']
    exact ⟨[], ⟨hx, .inl ⟨hin, rfl⟩⟩, by simp [substCtx]⟩
  · rw [List.mem_singleton.mp hc']
    exact ⟨_, ⟨hx, .inr ⟨hin, rfl⟩⟩, rfl⟩

/-- **The substitution move keeps every recorded split, each rewritten**, where a case of a move
brings in no metavariable of a recorded split that its context does not have free
(`SplitMoves.fresh`). -/
theorem SplitMoves.substitute_of_fresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig}
    (hfresh : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig}, SearchReachable registry D ctx₀ l →
      SearchMove registry D l (r, cs) → c ∈ cs → RecordMetasKept l.memo.variantSplit l.ctx c.2)
    {l : OpenLeaf Sig} {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat}
    {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hl : SearchReachable registry D ctx₀ l)
    (ih : SplitsHeld registry.theory l.ctx l.memo.variantSplit)
    (hmove : SearchMove registry D l (.substitute x t pos, cs)) (hc : c ∈ cs) :
    SplitsHeld registry.theory c.2
      (l.memo.variantSplit.map (splitPairSubst registry.theory x t)) := by
  obtain ⟨X, hf, he⟩ := substitute_case hmove hc
  have hk := hfresh hl hmove hc
  rw [he] at hk ⊢
  exact splitsHeld_substitute hf ih hk

/-! ## The replacements -/

/-- **A context that keeps the normal-form conditions, and each equation of the context or a
consequence of the equations `E` of its own, keeps every recorded split**, where it has no
metavariable of a recorded split that the context does not have free: each equation the statement
reads is kept, or `E` implies it (`alignArgwise_solved` for a pair below argument-wise heads), so
the new equations, `E` and those kept, imply the old (`JoinedBy.of_implies`). -/
theorem splitsHeld_of_implied {T : GTheory Sig} {ctx C' : Ctx Sig}
    {ps : List (Sig.GTermPattern × Sig.GTermPattern)} (h : SplitsHeld T ctx ps)
    (hk : RecordMetasKept ps ctx C')
    (hirr : ∀ p, Constraint.irreducible p ∈ ctx → Constraint.irreducible p ∈ C')
    (E : List (Sig.GTermPattern × Sig.GTermPattern)) (hE : ∀ e ∈ E, e ∈ ctxEqPairs T C')
    (heq : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      Constraint.formula (.atom true (.mEq a b)) ∈ C' ∨
        ∀ θ, (∀ e ∈ E, e.1.evalT T θ = e.2.evalT T θ) → a.evalT T θ = b.evalT T θ) :
    SplitsHeld T C' ps := by
  intro lr hlr
  obtain ⟨defs, eqs, f, args, v, θv, hc⟩ := h lr hlr
  have hpair : ∀ g ∈ ctxEqPairs T ctx, g ∈ ctxEqPairs T C' ∨
      ∀ θ, (∀ e ∈ E, e.1.evalT T θ = e.2.evalT T θ) → g.1.evalT T θ = g.2.evalT T θ := by
    intro g hg
    unfold ctxEqPairs at hg
    obtain ⟨c, hc', hgc⟩ := List.mem_flatMap.mp hg
    split at hgc
    case h_2 => simp at hgc
    rename_i A B
    rcases heq A B hc' with h | h
    · exact .inl (List.mem_flatMap.mpr ⟨_, h, hgc⟩)
    · exact .inr fun θ hθ => alignArgwise_solved _ A B (h θ hθ) g hgc
  have himg : ∀ g ∈ defs ++ eqs,
      (∀ θ, (∀ e ∈ E, e.1.evalT T θ = e.2.evalT T θ) → g.1.evalT T θ = g.2.evalT T θ) ∨
      ∃ g', (g' ∈ ctxEqPairs T C' ∨ (g' = (lr.1, lr.2) ∧ DroppedDef C' lr.1 lr.2)) ∧ g' = g := by
    intro g hg
    rcases hc.present g hg with hp | ⟨rfl, m, hmside, hun⟩
    · rcases hpair g hp with h | h
      · exact .inr ⟨g, .inl h, rfl⟩
      · exact .inl h
    · refine .inr ⟨_, .inr ⟨rfl, m, hmside, hk lr hlr m ?_ hun⟩, rfl⟩
      rcases hmside with ⟨hm, -⟩ | ⟨hm, -⟩ <;> simp [hm]
  obtain ⟨defs₀, hA₀, hd₀⟩ := exists_witnesses defs _ _ _
    fun g hg => himg g (List.mem_append_left _ hg)
  obtain ⟨eqs₀, hA₁, he₀⟩ := exists_witnesses eqs _ _ _
    fun g hg => himg g (List.mem_append_right _ hg)
  have hsol : ∀ θ, (∀ g ∈ (E ++ defs₀) ++ eqs₀, g.1.evalT T θ = g.2.evalT T θ) →
      ∀ g ∈ defs ++ eqs, g.1.evalT T θ = g.2.evalT T θ := by
    intro θ hθ g hg
    have hE' : ∀ e ∈ E, e.1.evalT T θ = e.2.evalT T θ := fun e he => hθ e (by simp [he])
    rcases List.mem_append.mp hg with hg | hg
    · rcases hd₀ g hg with h | ⟨g', hg', rfl⟩
      · exact h θ hE'
      · exact hθ g' (by simp [hg'])
    · rcases he₀ g hg with h | ⟨g', hg', rfl⟩
      · exact h θ hE'
      · exact hθ g' (by simp [hg'])
  refine ⟨E ++ defs₀, eqs₀, f, args, v, θv, ⟨fun g hg => ?_, hc.table,
    hc.side.of_implies hsol, fun ap hap => (hc.arguments ap hap).imp id (·.of_implies hsol),
    fun e he => (hc.sideEqs e he).of_implies hsol, fun q hq => ?_,
    hc.result.imp id (·.of_implies hsol)⟩⟩
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact .inl (hE g hg)
      · exact hA₀ g hg
    · exact hA₁ g hg
  · obtain ⟨p, hp, hj⟩ := hc.normal q hq
    exact ⟨p, hirr p hp, hj.of_implies hsol⟩

/-- An equation, or a normal-form condition, is no equation of `l` with `r` unless it is one. -/
theorem isEquationOf_irreducible (l r p : Sig.GTermPattern) :
    isEquationOf l r (Constraint.irreducible p) = false := by
  simp [isEquationOf, Constraint.eqTerm]

section Replacements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {next : Supply} {ctx : Ctx Sig}
  {cases : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
  {ps : List (Sig.GTermPattern × Sig.GTermPattern)}

/-- **The solution of a group equation keeps every recorded split**: the definition it solves for
implies the equation it drops, by the group's law (`SymbolGroup.Law`). -/
theorem splitsHeld_solveFor {l r : Sig.GTermPattern} {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkSolveForReduction registry next ctx l r x t = some cases) (hc : c ∈ cases)
    (hs : SplitsHeld registry.theory ctx ps) (hk : RecordMetasKept ps ctx c.2) :
    SplitsHeld registry.theory c.2 ps := by
  obtain ⟨rfl, -, G, hG, hcmp⟩ := checkSolveForReduction_cases h
  rw [List.mem_singleton.mp hc] at hk ⊢
  have hlaw := (registry.theory.groups_sound G hG).1
  have hcg : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  have hback : ∀ θ : Sig.TermValuation,
      registry.theory.normTerm ((GTermPattern.metaVar x : Sig.GTermPattern).eval θ) =
        registry.theory.normTerm (t.eval θ) →
      registry.theory.normTerm (l.eval θ) = registry.theory.normTerm (r.eval θ) := fun θ hxt =>
    hlaw.eq_of_div_eq_unit hcg ((hcmp θ).symm.trans (hlaw.div_eq_unit hcg hxt))
  obtain ⟨a', b', ha, hav, hbv⟩ := eqTerm_toNormal_values registry.theory (.metaVar x) t
  refine splitsHeld_of_implied hs hk (fun p hp => ?_) [(a', b')] (fun e he => ?_)
    fun a b hab => ?_
  · exact List.mem_append_right _
      (List.mem_filter.mpr ⟨hp, by simp [isEquationOf_irreducible]⟩)
  · rw [List.mem_singleton.mp he]
    refine mem_ctxEqPairs_of_mem _ (List.mem_append_left _ ?_)
    rw [List.map_singleton, ha]
    exact List.mem_singleton_self _
  · cases hke : isEquationOf l r (.formula (.atom true (.mEq a b)))
    · exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨hab, by simp [hke]⟩))
    · refine .inr fun θ hθ => ?_
      have hxt := hθ (a', b') List.mem_cons_self
      rw [hav, hbv] at hxt
      exact eq_of_isEquationOf hke (hback θ hxt)

/-- **The root of a group equation keeps every recorded split**: the root implies the equation it
drops, by the group's law (`SymbolGroup.Law.pow_unit`). -/
theorem splitsHeld_root {l r a b : Sig.GTermPattern} {g : Nat}
    (h : checkRootReduction registry next ctx l r a b g = some cases) (hc : c ∈ cases)
    (hs : SplitsHeld registry.theory ctx ps) (hk : RecordMetasKept ps ctx c.2) :
    SplitsHeld registry.theory c.2 ps := by
  obtain ⟨rfl, -, n, rfl, G, hG, -, hcmp⟩ := checkRootReduction_cases h
  rw [List.mem_singleton.mp hc] at hk ⊢
  have hlaw := (registry.theory.groups_sound G hG).1
  have hcg : SymbolGroup.Congruence registry.theory.normTerm := registry.theory.normFunc_congr
  have hback : ∀ θ : Sig.TermValuation,
      registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ) →
      registry.theory.normTerm (l.eval θ) = registry.theory.normTerm (r.eval θ) := fun θ hab =>
    hlaw.eq_of_div_eq_unit hcg
      ((hcmp θ).trans (hlaw.pow_unit hcg (hlaw.div_eq_unit hcg hab) (n + 1)))
  obtain ⟨a', b', ha, hav, hbv⟩ := eqTerm_toNormal_values registry.theory a b
  refine splitsHeld_of_implied hs hk (fun p hp => ?_) [(a', b')] (fun e he => ?_)
    fun u v huv => ?_
  · exact List.mem_append_right _
      (List.mem_filter.mpr ⟨hp, by simp [isEquationOf_irreducible]⟩)
  · rw [List.mem_singleton.mp he]
    refine mem_ctxEqPairs_of_mem _ (List.mem_append_left _ ?_)
    rw [List.map_singleton, ha]
    exact List.mem_singleton_self _
  · cases hke : isEquationOf l r (.formula (.atom true (.mEq u v)))
    · exact .inl (List.mem_append_right _ (List.mem_filter.mpr ⟨huv, by simp [hke]⟩))
    · refine .inr fun θ hθ => ?_
      have hab := hθ (a', b') List.mem_cons_self
      rw [hav, hbv] at hab
      exact eq_of_isEquationOf hke (hback θ hab)

/-- **The evaluation of a definition by variants keeps every recorded split**: the case's
equations of the arguments and side equations give the application the definition resolves to
the value of the variant's result (`variant_result_of_eqs`), which the case equates with the
metavariable, and the definitions of the context the case keeps resolve the definition's term to
the application (`evalT_resolveN`), so the case's equations and those definitions imply the
equation it drops. -/
theorem splitsHeld_defVariants (hT : TableLaws registry) {x : TermMetaId} {t : Sig.GTermPattern}
    (h : checkDefVariantsReduction registry next ctx x t = some cases) (hc : c ∈ cases)
    (hs : SplitsHeld registry.theory ctx ps) (hk : RecordMetasKept ps ctx c.2) :
    SplitsHeld registry.theory c.2 ps := by
  unfold checkDefVariantsReduction at h
  dsimp only at h
  split_ifs at h with hmem
  split at h
  case h_2 => simp at h
  rename_i f args hl
  split at h
  case h_2 => simp at h
  rename_i V hV
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvV := (List.mem_filter.mp hv).1
  generalize max next.term (metaCeil (args.flatMap (·.metas) ++
    (GTermPattern.metaVar x : Sig.GTermPattern).metas)) = k at hk ⊢
  generalize hrest : ctx.filter (fun c => !isEquationOf t (.metaVar x) c) = rest at hk hl ⊢
  generalize hX : defVariantAdded registry.theory k args x v = X
  have hc2 : (defVariantBranch registry.theory k args x v next rest).2 =
      (next.case registry.theory X rest).2 := by rw [← hX]; rfl
  rw [hc2] at hk ⊢
  have hadd : ∀ g ∈ addedPairs registry.theory X,
      g ∈ addedPairs registry.theory X ++ defPairs registry.theory rest :=
    fun _ hg => List.mem_append_left _ hg
  refine splitsHeld_of_implied hs hk (fun p hp => ?_)
    (addedPairs registry.theory X ++ defPairs registry.theory rest) (fun e he => ?_)
    fun a b hab => ?_
  · refine List.mem_append_right _ ?_
    rw [← hrest]
    exact List.mem_filter.mpr ⟨hp, by simp [isEquationOf_irreducible]⟩
  · rcases List.mem_append.mp he with he | he
    · exact addedPairs_present e he
    · exact ctxEqPairs_mono (fun a b hab => List.mem_append_right _ hab) e
        (defPairs_present e he)
  · cases hke : isEquationOf t (.metaVar x) (.formula (.atom true (.mEq a b)))
    · refine .inl (List.mem_append_right _ ?_)
      rw [← hrest]
      exact List.mem_filter.mpr ⟨hab, by simp [hke]⟩
    · refine .inr fun θ hθ => eq_of_isEquationOf hke ?_
      -- the definitions of the rest resolve `t` to the application
      have hres := evalT_resolveN (T := registry.theory) (θ := θ)
        (defPairs_solved fun g hg => hθ g (List.mem_append_right _ hg))
        ((ctxDefs registry.theory rest).length + 1) t
      rw [hl] at hres
      -- the case's equations give the application the value of the variant's result
      have hXeq : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ X →
          registry.theory.normTerm (a.eval θ) = registry.theory.normTerm (b.eval θ) :=
        fun a b hab => (eqOf_addedPairs hadd hab).joinedBy θ hθ
      have hvar := variant_result_of_eqs hT (variantsOf_mem hV) hvV (k := k) (θ := θ) (C := X)
        (fun d hd => by rw [← hX]; exact List.mem_append_left _ (List.mem_append_left _ hd))
        hXeq
      have hmemX : Constraint.formula (.atom true (.mEq
          ((v.result.subst (variantSubst registry.theory k v.args args)))
          (GTermPattern.metaVar x))) ∈ X := by
        rw [← hX]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      have hlast := hXeq _ _ hmemX
      exact hres.symm.trans (hvar.trans hlast)

/-- **A case that replaces only the sort condition `cond` keeps every recorded split**: it keeps
every equation and every normal-form condition. -/
theorem splitsHeld_dropSort {T : GTheory Sig} {cond : GTermCondition Sig.toGTermSignature}
    {Y : Ctx Sig} (hs : SplitsHeld T ctx ps)
    (hk : RecordMetasKept ps ctx
      (Y ++ ctx.filter fun d => !(d == Constraint.termCondition cond))) :
    SplitsHeld T (Y ++ ctx.filter fun d => !(d == Constraint.termCondition cond)) ps :=
  hs.mono (fun a b hab => List.mem_append_right _ (List.mem_filter.mpr ⟨hab, by simp⟩))
    (fun p hp => List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simp⟩)) hk

/-- **The evaluation of a sort condition by variants keeps every recorded split**: it replaces the
condition only. -/
theorem splitsHeld_sortVariants {cond : GTermCondition Sig.toGTermSignature}
    (h : checkSortVariantsReduction registry next ctx cond = some cases) (hc : c ∈ cases)
    (hs : SplitsHeld registry.theory ctx ps) (hk : RecordMetasKept ps ctx c.2) :
    SplitsHeld registry.theory c.2 ps := by
  unfold checkSortVariantsReduction at h
  dsimp only at h
  split_ifs at h with hmem
  split at h
  case h_2 => simp at h
  split at h
  case h_2 => simp at h
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hc
  exact splitsHeld_dropSort hs hk

/-- **The naming of a group term keeps every recorded split**: it replaces a sort condition
only. -/
theorem splitsHeld_nameTerm {cond : GTermCondition Sig.toGTermSignature}
    (h : checkNameTermReduction registry next ctx cond = some cases) (hc : c ∈ cases)
    (hs : SplitsHeld registry.theory ctx ps) (hk : RecordMetasKept ps ctx c.2) :
    SplitsHeld registry.theory c.2 ps := by
  simp only [checkNameTermReduction] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  rw [List.mem_singleton.mp hc] at hk ⊢
  exact splitsHeld_dropSort hs hk

end Replacements

/-! ## The moves -/

/-- **A case of a reduction that replaces constraints of its context keeps every recorded split**,
where a case of a move brings in no metavariable of a recorded split that its context does not
have free (`SplitMoves.fresh`): the five replacements (`Reduction.isReplacement`). -/
theorem SplitMoves.replace_of_fresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    (hfresh : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig}, SearchReachable registry D ctx₀ l →
      SearchMove registry D l (r, cs) → c ∈ cs → RecordMetasKept l.memo.variantSplit l.ctx c.2)
    {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)} {c : Supply × Ctx Sig}
    (hl : SearchReachable registry D ctx₀ l)
    (ih : SplitsHeld registry.theory l.ctx l.memo.variantSplit)
    (hmove : SearchMove registry D l (r, cs)) (hc : c ∈ cs) (hrep : r.isReplacement = true) :
    SplitsHeld registry.theory c.2 l.memo.variantSplit := by
  have hk := hfresh hl hmove hc
  have hp : prunedCasesR registry D l.next l.ctx r = some cs :=
    hmove.elim (fun h => mem_acceptedMoves_pruned h) (fun h => h.pruned)
  obtain ⟨cs', hcs, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hc' := (List.mem_filter.mp hc).1
  rcases checkReductionFromG_cases hcs with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ | h
  · cases hrep
  · cases hrep
  cases r
  case solveFor l₀ r₀ x t =>
    simp only [checkReductionFromR] at h
    exact splitsHeld_solveFor (cases := cs') h hc' ih hk
  case defVariants x t =>
    simp only [checkReductionFromR] at h
    exact splitsHeld_defVariants ht (cases := cs') h hc' ih hk
  case sortVariants cond =>
    simp only [checkReductionFromR] at h
    exact splitsHeld_sortVariants (cases := cs') h hc' ih hk
  case nameTerm cond =>
    simp only [checkReductionFromR] at h
    exact splitsHeld_nameTerm (cases := cs') h hc' ih hk
  case root l₀ r₀ a b g =>
    simp only [checkReductionFromR] at h
    exact splitsHeld_root (cases := cs') h hc' ih hk
  all_goals cases hrep

/-- **The moves keep the recorded splits where they bring in no metavariable of one that their
context does not have free**: the substitution (`SplitMoves.substitute_of_fresh`) and the
replacements (`SplitMoves.replace_of_fresh`) are proved from `SplitMoves.fresh`. -/
theorem SplitMoves.of_fresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    (hfresh : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig}, SearchReachable registry D ctx₀ l →
      SearchMove registry D l (r, cs) → c ∈ cs → RecordMetasKept l.memo.variantSplit l.ctx c.2) :
    SplitMoves registry D ctx₀ :=
  ⟨hfresh, fun hl ih hmove hc => SplitMoves.substitute_of_fresh hfresh hl ih hmove hc,
    fun hl ih hmove hc hrep => SplitMoves.replace_of_fresh ht hfresh hl ih hmove hc hrep⟩

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every recorded split holds at every leaf the search reaches, where no move brings in a
metavariable of a recorded split that its context does not have free** (`SplitMoves.fresh`): the
substitution and the replacements keep them (`SplitMoves.of_fresh`), and every other move by the
proofs of `SearchReachable.splitsHeld`. -/
theorem SearchReachable.splitsHeld_of_fresh {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hs : SearchNamesUnprimed registry D ctx₀)
    (hfresh : ∀ {l : OpenLeaf Sig} {r : Reduction Sig} {cs : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig}, SearchReachable registry D ctx₀ l →
      SearchMove registry D l (r, cs) → c ∈ cs → RecordMetasKept l.memo.variantSplit l.ctx c.2)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    SplitsHeld registry.theory l.ctx l.memo.variantSplit :=
  hl.splitsHeld ht hs (SplitMoves.of_fresh ht hfresh)

end Tamalean.Engine.Refutation.Search
