module

import Tamalean.Metatheory.Search.Invariant.Decompositions
import Tamalean.Metatheory.Proof.Matching.MatchDom
import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
import Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound
public import Tamalean.Metatheory.Proof.Constraints.ExpandSound
public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.Proof.Checker.InstantiateSound
import Tamalean.Metatheory.Proof.Checker.KdChainsSound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Sources.SourceCasesSound
import Tamalean.Metatheory.Theory.VariantsSound

/-!
# Every context the checker reaches passes the shape tests of its seed

A shape test reads one leaf, or one application by its symbol and its number of arguments, at a
time (`ShapeTest`).  So whatever keeps one test keeps every test: a substitution keeps it where
the values it puts in pass; a part of a pattern that passes passes; matching, unification and the
definitions of a context bind and define parts of the patterns they read; a rule's instance
passes where the rule and the values pass.  This module proves each of these once, for a test
`P` the proofs never look into, and from them that every piece a case is built of keeps the
invariant "every constraint passes `P`" (`shapeInv`, `shape_keeps`), as the substitution, which
rewrites the whole context, does (`shape_rewrites`), on a registry whose rules pass `P` and with
graph sources whose cases do, where the data the reductions supply pass `P` wherever they pass the
scope's tests (`Reached`'s condition on a step).

The central list runs it at the conjunction of the three tests in use (`ShapeTest.scope`,
`Invariant.shape`): no destructor, every symbol at its arity, no public name with a prime.  The
scope's checks of a seed and of a registry (`Ctx.constructorOnlyB`, `Ctx.wellFormedB`,
`Ctx.unprimedNamesB`, and the registry's) give it its hypotheses (`passes_scope_of_checks`,
`rulesPass_scope`), and the core definitions that the semantics reads come back out of it
(`Constraint.constructorOnly_of_scope`, `Constraint.wellFormed_of_scope`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-! ## Patterns -/

/-- **Every pattern the substitution gives passes the test.** -/
@[expose] def SubstPasses (P : ShapeTest Sig) (θ : TermMetaId → Sig.GTermPattern) : Prop :=
  ∀ m, (θ m).passes P = true

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-- **Substitution keeps the test** where the values it puts in pass: an application keeps its
symbol and its number of arguments. -/
theorem GTermPattern.passes_subst {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstPasses P θ) :
    ∀ p : Sig.GTermPattern, p.passes P = true → (p.subst θ).passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; exact hθ m
  | fresh _ | const _ => intro h; exact h
  | func f args ih =>
      intro h
      simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true] at h
      simp only [GTermPattern.subst_func, GTermPattern.passes_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h.2 q hq)

/-- **An instance that passes the test is of a pattern that passes it**, at values that pass it
at the pattern's metavariables. -/
theorem GTermPattern.passes_of_subst {θ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, (p.subst θ).passes P = true →
      p.passes P = true ∧ ∀ m ∈ p.metas, (θ m).passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro h
      exact ⟨rfl, fun m' hm' => by
        simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm'
        subst hm'; exact h⟩
  | fresh _ | const _ => intro h; exact ⟨h, fun _ hm => by simp at hm⟩
  | func f args ih =>
      intro h
      simp only [GTermPattern.subst_func, GTermPattern.passes_func, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at h
      refine ⟨?_, fun m hm => ?_⟩
      · simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true]
        exact ⟨h.1, fun q hq => (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).1⟩
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (ih q hq (h.2 _ ⟨q, hq, rfl⟩)).2 m hmq

/-- **Rewriting `src` into `dst` keeps the test** in a pattern that passes it, where `dst` passes
it if `src` does: an occurrence of `src` in such a pattern passes it. -/
theorem GTermPattern.passes_replaceP {src dst : Sig.GTermPattern}
    (h : src.passes P = true → dst.passes P = true) :
    ∀ p : Sig.GTermPattern, p.passes P = true → (p.replaceP src dst).passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m | fresh m | const m =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; exact h (he ▸ hp)
      · exact hp
  | func f args ih =>
      intro hp
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i he; exact h (he ▸ hp)
      · simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true,
          List.mem_map, List.length_map] at hp ⊢
        refine ⟨hp.1, ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact ih q hq (hp.2 q hq)

/-- **A pattern that fails the test occurs in no pattern that passes it**: rewriting it there
changes nothing. -/
theorem GTermPattern.replaceP_of_passes {src dst : Sig.GTermPattern}
    (hsrc : src.passes P = false) :
    ∀ p : Sig.GTermPattern, p.passes P = true → p.replaceP src dst = p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m | fresh m | const m =>
      intro hp
      simp only [GTermPattern.replaceP]
      split
      · rename_i he; rw [← he, hp] at hsrc; cases hsrc
      · rfl
  | func f args ih =>
      intro hp
      simp only [GTermPattern.replaceP, GTermPattern.replacePList_eq]
      split
      · rename_i he; rw [← he, hp] at hsrc; cases hsrc
      · simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true] at hp
        rw [List.map_congr_left fun q hq => ih q hq (hp.2 q hq), List.map_id']

theorem GFactPattern.passes_subst {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstPasses P θ)
    (F : GFactPattern Sig) (hF : F.passes P = true) : (F.subst θ).passes P = true := by
  cases F with
  | ProtoFact s args =>
      simp only [GFact.subst, GFactPattern.passes_ProtoFact, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at hF ⊢
      refine ⟨hF.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact GTermPattern.passes_subst hθ q (hF.2 q hq)
  | _ => exact GTermPattern.passes_subst hθ _ hF

theorem GActionPattern.passes_subst {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstPasses P θ)
    (A : GActionPattern Sig) (hA : A.passes P = true) : (A.subst θ).passes P = true := by
  cases A with
  | ProtoAction a args =>
      simp only [GAction.subst, GActionPattern.passes_ProtoAction, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at hA ⊢
      refine ⟨hA.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact GTermPattern.passes_subst hθ q (hA.2 q hq)
  | _ => exact GTermPattern.passes_subst hθ _ hA

theorem GTermCondition.passes_subst {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstPasses P θ)
    (c : GTermCondition Sig.toGTermSignature) (hc : c.passes P = true) :
    (c.subst θ).passes P = true := by
  cases c <;> exact GTermPattern.passes_subst hθ _ hc

theorem GActionPattern.passes_replaceP {src dst : Sig.GTermPattern}
    (h : src.passes P = true → dst.passes P = true) (A : GActionPattern Sig)
    (hA : A.passes P = true) : (A.replaceP src dst).passes P = true := by
  cases A with
  | ProtoAction a args =>
      simp only [GActionPattern.replaceP, GActionPattern.passes_ProtoAction, Bool.and_eq_true,
        List.all_eq_true, List.mem_map, List.length_map] at hA ⊢
      refine ⟨hA.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact GTermPattern.passes_replaceP h q (hA.2 q hq)
  | _ => exact GTermPattern.passes_replaceP h _ hA

theorem GActionPattern.replaceP_of_passes {src dst : Sig.GTermPattern}
    (hsrc : src.passes P = false) (A : GActionPattern Sig) (hA : A.passes P = true) :
    A.replaceP src dst = A := by
  cases A with
  | ProtoAction a args =>
      simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true, List.all_eq_true] at hA
      simp only [GActionPattern.replaceP, GAction.ProtoAction.injEq, true_and]
      rw [List.map_congr_left fun q hq => GTermPattern.replaceP_of_passes hsrc q (hA.2 q hq),
        List.map_id']
  | _ =>
      simp only [GActionPattern.replaceP, GTermPattern.replaceP_of_passes hsrc _ hA]

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-! ## Formulas -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem FormulaAtom.passes_subst {σ : TermMetaId → Sig.GTermPattern} (hσ : SubstPasses P σ)
    (ρ : TimeMetaId → TimeMetaId) (a : FormulaAtom Sig) (ha : a.toTrace.passes P = true) :
    (a.subst σ ρ).toTrace.passes P = true := by
  cases a with
  | action A i => exact GActionPattern.passes_subst hσ A ha
  | tLt i j | tEq i j => rfl
  | mEq a b =>
      simp only [FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true,
        FormulaAtom.subst] at ha ⊢
      exact ⟨GTermPattern.passes_subst hσ a ha.1, GTermPattern.passes_subst hσ b ha.2⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem SubstPasses.shadowT {σ : TermMetaId → Sig.GTermPattern} (hσ : SubstPasses P σ)
    (x : TermMetaId) : SubstPasses P (shadowT σ x) := by
  intro y
  unfold Engine.shadowT
  split
  · rfl
  · exact hσ y

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem NNFFormula.passes_subst :
    ∀ (φ : NNFFormula Sig) {σ : TermMetaId → Sig.GTermPattern} (ρ : TimeMetaId → TimeMetaId),
      SubstPasses P σ → φ.passes P = true → (φ.subst σ ρ).passes P = true
  | .tt, _, _, _, _ => rfl
  | .ff, _, _, _, _ => rfl
  | .atom _ a, _, ρ, hσ, h => FormulaAtom.passes_subst hσ ρ a h
  | .and l r, _, ρ, hσ, h | .or l r, _, ρ, hσ, h => by
      simp only [NNFFormula.passes, Bool.and_eq_true, NNFFormula.subst] at h ⊢
      exact ⟨NNFFormula.passes_subst l ρ hσ h.1, NNFFormula.passes_subst r ρ hσ h.2⟩
  | .allM _ x b, _, ρ, hσ, h | .exM _ x b, _, ρ, hσ, h =>
      NNFFormula.passes_subst b ρ (hσ.shadowT x) h
  | .allT i b, _, _, hσ, h | .exT i b, _, _, hσ, h => NNFFormula.passes_subst b _ hσ h

/-! ## Bindings and matching -/

/-- **Every pattern the bindings bind passes the test.** -/
@[expose] def Bindings.Passes (P : ShapeTest Sig) (σ : Bindings Sig) : Prop := ∀ b ∈ σ, b.2.passes P = true

theorem Bindings.Passes.lookup {σ : Bindings Sig} (h : σ.Passes P) {m : TermMetaId}
    {v : Sig.GTermPattern} (hv : σ.lookup m = some v) : v.passes P = true := by
  unfold Bindings.lookup at hv
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hv
  exact h e (List.mem_of_find?_eq_some he)

theorem Bindings.Passes.toSubst {σ : Bindings Sig} (h : σ.Passes P) : SubstPasses P σ.toSubst := by
  intro m
  unfold Bindings.toSubst
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.Passes.toSubstOffset {σ : Bindings Sig} (h : σ.Passes P) (off : Nat) :
    SubstPasses P (σ.toSubstOffset off) := by
  intro m
  unfold Bindings.toSubstOffset
  cases hv : σ.lookup m with
  | none => rfl
  | some v => exact h.lookup hv

theorem Bindings.Passes.bind {σ σ' : Bindings Sig} {p : TermMetaId} {q : Sig.GTermPattern}
    (hσ : σ.Passes P) (hq : q.passes P = true) (h : σ.bind p q = some σ') : σ'.Passes P := by
  unfold Bindings.bind at h
  split at h
  · split at h
    · cases h; exact hσ
    · cases h
  · cases h; exact List.forall_mem_cons.mpr ⟨hq, hσ⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

mutual

/-- **A match against a pattern that passes the test binds patterns that pass it**, beyond those
the bindings it extends bind: it binds a metavariable to a part of the pattern it matches. -/
theorem matchTermPat_passes : ∀ {s q : Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPat s q σ = some σ' → q.passes P = true → σ.Passes P → σ'.Passes P
  | .metaVar p, q, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      exact hσ.bind hq h
  | .fresh _, .fresh _, σ, σ', h, _, hσ | .const _, .const _, σ, σ', h, _, hσ => by
      simp only [matchTermPat] at h
      split at h
      · cases h; exact hσ
      · cases h
  | .func f xs, .func g ys, σ, σ', h, hq, hσ => by
      simp only [matchTermPat] at h
      split at h
      · exact matchTermPatList_passes h (GTermPattern.args_passes hq) hσ
      · cases h
  | .fresh _, .metaVar _, _, _, h, _, _ | .fresh _, .const _, _, _, h, _, _
  | .fresh _, .func _ _, _, _, h, _, _ | .const _, .metaVar _, _, _, h, _, _
  | .const _, .fresh _, _, _, h, _, _ | .const _, .func _ _, _, _, h, _, _
  | .func _ _, .metaVar _, _, _, h, _, _ | .func _ _, .fresh _, _, _, h, _, _
  | .func _ _, .const _, _, _, h, _, _ => by
      simp [matchTermPat] at h

/-- `matchTermPat_passes`, argument by argument. -/
theorem matchTermPatList_passes : ∀ {xs ys : List Sig.GTermPattern} {σ σ' : Bindings Sig},
    matchTermPatList xs ys σ = some σ' → (∀ y ∈ ys, y.passes P = true) → σ.Passes P →
      σ'.Passes P
  | [], [], σ, σ', h, _, hσ => by
      simp only [matchTermPatList, Option.some.injEq] at h; exact h ▸ hσ
  | x :: xs, y :: ys, σ, σ', h, hy, hσ => by
      simp only [matchTermPatList] at h
      obtain ⟨σ₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact matchTermPatList_passes h₂ (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (matchTermPat_passes h₁ (hy y List.mem_cons_self) hσ)
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp [matchTermPatList] at h

end

theorem matchActionPat_passes {A₀ A : GActionPattern Sig} {σ σ' : Bindings Sig}
    (h : matchActionPat A₀ A σ = some σ') (hA : A.passes P = true) (hσ : σ.Passes P) :
    σ'.Passes P := by
  cases A₀ <;> cases A <;> simp only [matchActionPat] at h <;>
    first
      | exact matchTermPat_passes h hA hσ
      | (split at h
         · simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true,
             List.all_eq_true] at hA
           exact matchTermPatList_passes h hA.2 hσ
         · cases h)
      | cases h

end Tamalean.Metatheory

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-! ## Rules and nodes -/

theorem GProtocolRule.passes_iff {rule : GProtocolRule Sig} :
    rule.passes P = true ↔
      (∀ F ∈ rule.premises, F.passes P = true) ∧ (∀ A ∈ rule.actions, A.passes P = true) ∧
        (∀ F ∈ rule.conclusions, F.passes P = true) ∧
        ∀ c ∈ rule.sideConditions, c.passes P = true := by
  simp only [Tamalean.Spec.GProtocolRule.passes, Bool.and_eq_true, List.all_eq_true,
    and_assoc]

theorem fr_passes : (TextbookAttacker.fr Sig).rule.passes P = true := rfl
theorem isend_passes : (AttackerRules.isend Sig).rule.passes P = true := rfl
theorem irecv_passes : (AttackerRules.irecv Sig).rule.passes P = true := rfl
theorem coerce_passes : (AttackerRules.coerce Sig).rule.passes P = true := rfl

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem Node.passes_iff {n : Node Sig} :
    n.passes P = true ↔ n.rule.rule.passes P = true ∧ ∀ p ∈ n.inst, p.passes P = true := by
  simp only [Node.passes, Bool.and_eq_true, List.all_eq_true]

theorem Node.σ_passes {n : Node Sig} (h : n.passes P = true) : SubstPasses P n.σ := by
  intro m
  unfold Node.σ
  rw [List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact (Node.passes_iff.mp h).2 p (List.mem_of_getElem? hm)

theorem Node.premise_passes {n : Node Sig} (h : n.passes P = true) {F : GFactPattern Sig}
    (hF : F ∈ n.premises) : F.passes P = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.passes_subst (Node.σ_passes h) F₀
    ((GProtocolRule.passes_iff.mp (Node.passes_iff.mp h).1).1 F₀ hF₀)

theorem Node.action_passes {n : Node Sig} (h : n.passes P = true) {A : GActionPattern Sig}
    (hA : A ∈ n.actions) : A.passes P = true := by
  obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
  exact GActionPattern.passes_subst (Node.σ_passes h) A₀
    ((GProtocolRule.passes_iff.mp (Node.passes_iff.mp h).1).2.1 A₀ hA₀)

theorem Node.conclusion_passes {n : Node Sig} (h : n.passes P = true) {F : GFactPattern Sig}
    (hF : F ∈ n.conclusions) : F.passes P = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := List.mem_map.mp hF
  exact GFactPattern.passes_subst (Node.σ_passes h) F₀
    ((GProtocolRule.passes_iff.mp (Node.passes_iff.mp h).1).2.2.1 F₀ hF₀)

theorem Node.side_passes {n : Node Sig} (h : n.passes P = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : c ∈ n.sides) : c.passes P = true := by
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  exact GTermCondition.passes_subst (Node.σ_passes h) c₀
    ((GProtocolRule.passes_iff.mp (Node.passes_iff.mp h).1).2.2.2 c₀ hc₀)

theorem Node.premise?_passes {n : Node Sig} (h : n.passes P = true) {l : Nat}
    {F : GFactPattern Sig} (hF : n.premise? l = some F) : F.passes P = true := by
  unfold Node.premise? at hF
  obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  exact Node.premise_passes h (List.mem_map_of_mem (List.mem_of_getElem? hF₀))

theorem Node.conclusion?_passes {n : Node Sig} (h : n.passes P = true) {k : Nat}
    {F : GFactPattern Sig} (hF : n.conclusion? k = some F) : F.passes P = true := by
  unfold Node.conclusion? at hF
  obtain ⟨F₀, hF₀, rfl⟩ := Option.map_eq_some_iff.mp hF
  exact Node.conclusion_passes h (List.mem_map_of_mem (List.mem_of_getElem? hF₀))

/-- **An instance of a rule that passes the test passes it** where the values do. -/
theorem Node.passes_ofSubst {lr : GLawfulProtocolRule Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hlr : lr.rule.passes P = true) (hθ : SubstPasses P θ) :
    (Node.ofSubst lr θ).passes P = true := by
  refine Node.passes_iff.mpr ⟨hlr, fun p hp => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
  exact hθ _

theorem Node.passes_subst {n : Node Sig} {θ : TermMetaId → Sig.GTermPattern}
    (hn : n.passes P = true) (hθ : SubstPasses P θ) : (n.subst θ).passes P = true := by
  refine Node.passes_iff.mpr ⟨(Node.passes_iff.mp hn).1, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact GTermPattern.passes_subst hθ q ((Node.passes_iff.mp hn).2 q hq)

/-! ## Constraints and contexts -/

theorem Constraint.passes_eqTerm {a b : Sig.GTermPattern} :
    (Constraint.eqTerm a b).passes P = (a.passes P && b.passes P) := rfl

@[simp] theorem Constraint.passes_ltIdx (s t : TimeMetaId) :
    (Constraint.ltIdx s t : Constraint Sig).passes P = true := rfl

@[simp] theorem Constraint.passes_eqIdx (s t : TimeMetaId) :
    (Constraint.eqIdx s t : Constraint Sig).passes P = true := by
  unfold Constraint.eqIdx
  split <;> rfl

@[simp] theorem Constraint.passes_observed (A : GActionPattern Sig) (s : TimeMetaId) :
    (Constraint.observed A s).passes P = A.passes P := rfl

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

@[simp] theorem passes_nil : Passes P ([] : Ctx Sig) := nofun

@[simp] theorem passes_cons {c : Constraint Sig} {X : Ctx Sig} :
    Passes P (c :: X) ↔ c.passes P = true ∧ Passes P X :=
  List.forall_mem_cons

@[simp] theorem passes_append {X Y : Ctx Sig} : Passes P (X ++ Y) ↔ Passes P X ∧ Passes P Y :=
  List.forall_mem_append

theorem passes_map {α : Type} {f : α → Constraint Sig} {L : List α}
    (h : ∀ a ∈ L, (f a).passes P = true) : Passes P (L.map f) :=
  List.forall_mem_map.mpr h

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem Passes.filter {X : Ctx Sig} (p : Constraint Sig → Bool) (h : Passes P X) :
    Passes P (X.filter p) :=
  fun c hc => h c (List.mem_of_mem_filter hc)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

theorem passes_filterMap {α : Type} {f : α → Option (Constraint Sig)} {L : List α}
    (h : ∀ a ∈ L, ∀ c, f a = some c → c.passes P = true) : Passes P (L.filterMap f) := by
  intro c hc
  obtain ⟨a, ha, hac⟩ := List.mem_filterMap.mp hc
  exact h a ha c hac

theorem passes_flatMap {α : Type} {f : α → Ctx Sig} {L : List α}
    (h : ∀ a ∈ L, Passes P (f a)) : Passes P (L.flatMap f) := by
  intro c hc
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  exact h a ha c hc

theorem passes_eqTerms {eqs : List (Sig.GTermPattern × Sig.GTermPattern)}
    (h : ∀ e ∈ eqs, e.1.passes P = true ∧ e.2.passes P = true) :
    Passes P (eqs.map fun e => Constraint.eqTerm e.1 e.2) :=
  passes_map fun e he => by
    simp only [Constraint.passes_eqTerm, Bool.and_eq_true]
    exact h e he

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-- **The expansion of a context that passes the test passes it**: it drops the nodes and adds
orderings. -/
theorem Passes.expand {ctx : Ctx Sig} (h : Passes P ctx) : Passes P ctx.expand := by
  intro c hc
  rcases Ctx.mem_expand hc with hc | ⟨s, k, t, l, -, rfl⟩
  · exact h c hc
  · rfl

theorem Constraint.passes_substitute (T : GTheory Sig) {x : TermMetaId} {t : Sig.GTermPattern}
    (ht : t.passes P = true) :
    ∀ c : Constraint Sig, c.passes P = true → (c.substitute T x t).passes P = true := by
  have hθ : SubstPasses P (substAt x t) := fun m => by
    unfold substAt; split
    · exact ht
    · rfl
  intro c hc
  cases c with
  | formula φ | solved φ =>
      simp only [Constraint.substitute, Constraint.passes, substFormula]
      split
      · exact hc
      · split
        · exact NNFFormula.passes_subst φ id hθ hc
        · exact hc
  | termCondition c => exact GTermCondition.passes_subst hθ c hc
  | node s n => exact Node.passes_subst hc hθ
  | edge => exact hc
  | chain => exact hc
  | last => exact hc
  | irreducible p | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact GTermPattern.passes_subst hθ p hc
      · exact hc

theorem Constraint.passes_rename {σ : TermMetaId → Sig.GTermPattern} (hσ : SubstPasses P σ)
    (ρ : TimeMetaId → TimeMetaId) :
    ∀ c : Constraint Sig, c.passes P = true → (c.rename σ ρ).passes P = true := by
  intro c hc
  cases c with
  | formula φ | solved φ => exact NNFFormula.passes_subst φ ρ hσ hc
  | termCondition c => exact GTermCondition.passes_subst hσ c hc
  | node s n =>
      exact Node.passes_ofSubst (Node.passes_iff.mp hc).1 fun m =>
        GTermPattern.passes_subst hσ _ (Node.σ_passes hc m)
  | edge => exact hc
  | chain => exact hc
  | last => exact hc
  | irreducible p | irreducibleAC p => exact GTermPattern.passes_subst hσ p hc

theorem Passes.observed {X : Ctx Sig} (h : Passes P X) {A : GActionPattern Sig} {s : TimeMetaId}
    (hm : Constraint.observed A s ∈ X) : A.passes P = true :=
  h _ hm

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {P : ShapeTest Sig}

/-! ## The definitions of a context -/

/-- **Every definition defines its metavariable as a pattern that passes the test.** -/
@[expose] def DefsPasses (P : ShapeTest Sig) (defs : List (TermMetaId × Sig.GTermPattern)) : Prop :=
  ∀ d ∈ defs, d.2.passes P = true

theorem alignArgwise_passes (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.passes P = true → r.passes P = true →
      ∀ e ∈ alignArgwise argwise n l r, e.1.passes P = true ∧ e.2.passes P = true
  | 0, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_singleton] at he
      subst he; exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [alignArgwise, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hl, hr⟩
      · cases l with
        | func f as =>
            cases r with
            | func g bs =>
                simp only at he
                split at he
                · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
                  exact alignArgwise_passes argwise n p.1 p.2
                    (GTermPattern.args_passes hl _ (List.of_mem_zip hp).1)
                    (GTermPattern.args_passes hr _ (List.of_mem_zip hp).2) e he
                · cases he
            | metaVar _ | fresh _ | const _ => cases he
        | metaVar _ | fresh _ | const _ => cases he

theorem ctxEqPairs_passes (T : GTheory Sig) {ctx : Ctx Sig} (h : Passes P ctx) :
    ∀ e ∈ ctxEqPairs T ctx, e.1.passes P = true ∧ e.2.passes P = true := by
  intro e he
  obtain ⟨c, hc, he⟩ := List.mem_flatMap.mp he
  have hco := h c hc
  split at he
  · rename_i a b
    simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
      Bool.and_eq_true] at hco
    exact alignArgwise_passes T.argwise _ a b hco.1 hco.2 e he
  · cases he

theorem DefsPasses.defsSubst {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsPasses P defs) : SubstPasses P (defsSubst defs) := by
  intro m
  unfold Checker.defsSubst
  split
  · rename_i d hd
    exact h d (List.mem_of_find?_eq_some hd)
  · rfl

theorem DefsPasses.resolveN {defs : List (TermMetaId × Sig.GTermPattern)}
    (h : DefsPasses P defs) :
    ∀ (n : Nat) (p : Sig.GTermPattern), p.passes P = true → (resolveN defs n p).passes P = true
  | 0, p, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN]
      split
      · exact hp
      · exact h.resolveN n _ (GTermPattern.passes_subst h.defsSubst p hp)

/-- **A pattern whose resolution passes the test passes it**: resolving only replaces
metavariables. -/
theorem passes_of_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) :
    ∀ (n : Nat) (p : Sig.GTermPattern), (resolveN defs n p).passes P = true → p.passes P = true
  | 0, _, hp => hp
  | n + 1, p, hp => by
      simp only [Checker.resolveN] at hp
      split at hp
      · exact hp
      · exact (GTermPattern.passes_of_subst p (passes_of_resolveN defs n _ hp)).1

variable {sorted : List TermMetaId}

theorem orientWith_passes {defs : List (TermMetaId × Sig.GTermPattern)}
    {e : Sig.GTermPattern × Sig.GTermPattern} {d : TermMetaId × Sig.GTermPattern}
    (hd : orientWith sorted defs e = some d) (he : e.1.passes P = true ∧ e.2.passes P = true) :
    d.2.passes P = true := by
  obtain ⟨l, r⟩ := e
  cases l <;> cases r <;>
    simp only [orientWith] at hd
  all_goals first
    | (split_ifs at hd <;> (cases hd; rfl))
    | (cases hd; exact he.2)
    | (cases hd; exact he.1)
    | cases hd

theorem addDef_passes {defs : List (TermMetaId × Sig.GTermPattern)} (h : DefsPasses P defs)
    {e : Sig.GTermPattern × Sig.GTermPattern} (he : e.1.passes P = true ∧ e.2.passes P = true) :
    DefsPasses P (addDef sorted defs e) := by
  unfold addDef
  split
  · exact h
  · rename_i d hd
    split
    · exact h
    · exact List.forall_mem_cons.mpr ⟨orientWith_passes hd he, h⟩

/-- **The definitions of a context that passes the test define patterns that pass it.** -/
theorem ctxDefs_passes (T : GTheory Sig) {ctx : Ctx Sig} (h : Passes P ctx) :
    DefsPasses P (ctxDefs T ctx) := by
  rw [ctxDefs_eq_foldl]
  have hp := ctxEqPairs_passes T h
  generalize ctxEqPairs T ctx = ps at hp
  have : ∀ e ∈ ps.reverse, e.1.passes P = true ∧ e.2.passes P = true :=
    fun e he => hp e (List.mem_reverse.mp he)
  generalize ps.reverse = qs at this
  suffices ∀ (acc : List (TermMetaId × Sig.GTermPattern)), DefsPasses P acc →
      DefsPasses P (qs.foldl (addDef (sortedMetas ctx)) acc) from this [] nofun
  induction qs with
  | nil => exact fun _ h => h
  | cons e es ih =>
      intro acc hacc
      exact ih (fun e' he' => this e' (List.mem_cons_of_mem _ he'))
        _ (addDef_passes hacc (this e List.mem_cons_self))

/-- The resolution of a pattern that passes the test, in a context that passes it, passes it. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.resolveN (T : GTheory Sig) {ctx : Ctx Sig}
    (h : Passes P ctx) (n : Nat) {p : Sig.GTermPattern} (hp : p.passes P = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).passes P = true :=
  (ctxDefs_passes T h).resolveN n p hp

theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.afterDefs (T : GTheory Sig) {ctx : Ctx Sig} (h : Passes P ctx)
    {p : Sig.GTermPattern} (hp : p.passes P = true) : (afterDefs T ctx p).passes P = true :=
  h.resolveN T _ hp

/-! ## Unification -/

/-- **What a unification has found passes the test**: the patterns it binds, and both sides of
each equation it kept. -/
def UnifiedPasses (P : ShapeTest Sig) (u : Unified Sig) : Prop :=
  u.1.Passes P ∧ ∀ e ∈ u.2, e.1.passes P = true ∧ e.2.passes P = true

theorem UnifiedPasses.nil : UnifiedPasses P ([], []) := ⟨nofun, nofun⟩

theorem UnifiedPasses.keep {u : Unified Sig} (hu : UnifiedPasses P u) {l r : Sig.GTermPattern}
    (hl : l.passes P = true) (hr : r.passes P = true) : UnifiedPasses P (u.1, (l, r) :: u.2) :=
  ⟨hu.1, List.forall_mem_cons.mpr ⟨⟨hl, hr⟩, hu.2⟩⟩

mutual

/-- **Unifying two patterns that pass the test finds patterns that pass it**: it binds a
parameter to a part of the goal, and keeps an equation of a part of the rule's pattern with a
part of the goal. -/
theorem unifyTerm_passes (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (p q : Sig.GTermPattern) (u u' : Unified Sig), unifyTerm T sorted p q u = some u' →
      p.passes P = true → q.passes P = true → UnifiedPasses P u → UnifiedPasses P u'
  | .metaVar x, q, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · split at h
        · cases h; exact hu.keep hp hq
        · cases h; exact ⟨List.forall_mem_cons.mpr ⟨hq, hu.1⟩, hu.2⟩
      · split at h
        · cases h; exact hu
        · split at h
          · cases h
          · cases h; exact hu.keep hp hq
  | .fresh _, .fresh _, u, u', h, hp, hq, hu | .const _, .const _, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · cases h; exact hu
      · cases h; exact hu.keep hp hq
  | .fresh _, .metaVar _, u, u', h, hp, hq, hu | .fresh _, .const _, u, u', h, hp, hq, hu
  | .fresh _, .func _ _, u, u', h, hp, hq, hu | .const _, .metaVar _, u, u', h, hp, hq, hu
  | .const _, .fresh _, u, u', h, hp, hq, hu | .const _, .func _ _, u, u', h, hp, hq, hu
  | .func _ _, .metaVar _, u, u', h, hp, hq, hu | .func _ _, .fresh _, u, u', h, hp, hq, hu
  | .func _ _, .const _, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h; cases h; exact hu.keep hp hq
  | .func f xs, .func g ys, u, u', h, hp, hq, hu => by
      simp only [unifyTerm] at h
      split at h
      · exact unifyTermList_passes T sorted xs ys u u' h (GTermPattern.args_passes hp)
          (GTermPattern.args_passes hq) hu
      · cases h; exact hu.keep hp hq

/-- `unifyTerm_passes`, argument by argument. -/
theorem unifyTermList_passes (T : GTheory Sig) (sorted : List TermMetaId) :
    ∀ (xs ys : List Sig.GTermPattern) (u u' : Unified Sig),
      unifyTermList T sorted xs ys u = some u' →
      (∀ x ∈ xs, x.passes P = true) → (∀ y ∈ ys, y.passes P = true) →
      UnifiedPasses P u → UnifiedPasses P u'
  | [], [], u, u', h, _, _, hu => by
      simp only [unifyTermList, Option.some.injEq] at h; exact h ▸ hu
  | x :: xs, y :: ys, u, u', h, hx, hy, hu => by
      simp only [unifyTermList] at h
      obtain ⟨u₁, h₁, h₂⟩ := Option.bind_eq_some_iff.mp h
      exact unifyTermList_passes T sorted xs ys u₁ u' h₂
        (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz))
        (unifyTerm_passes T sorted x y u u₁ h₁ (hx x List.mem_cons_self)
          (hy y List.mem_cons_self) hu)
  | [], _ :: _, _, _, h, _, _, _ => by simp [unifyTermList] at h
  | _ :: _, [], _, _, h, _, _, _ => by simp [unifyTermList] at h

end

theorem unifyFact_passes (T : GTheory Sig) (sorted : List TermMetaId) {F G : GFactPattern Sig}
    {u : Unified Sig} (h : unifyFact T sorted F G = some u) (hF : F.passes P = true)
    (hG : G.passes P = true) : UnifiedPasses P u := by
  cases F <;> cases G <;> simp only [unifyFact] at h <;>
    first
      | exact unifyTerm_passes T sorted _ _ _ _ h hF hG .nil
      | (split at h
         · simp only [GFactPattern.passes_ProtoFact, Bool.and_eq_true, List.all_eq_true] at hF hG
           exact unifyTermList_passes T sorted _ _ _ _ h hF.2 hG.2 .nil
         · cases h)
      | cases h

theorem unifyAction_passes (T : GTheory Sig) (sorted : List TermMetaId)
    {A B : GActionPattern Sig} {u : Unified Sig} (h : unifyAction T sorted A B = some u)
    (hA : A.passes P = true) (hB : B.passes P = true) : UnifiedPasses P u := by
  cases A <;> cases B <;> simp only [unifyAction] at h <;>
    first
      | exact unifyTerm_passes T sorted _ _ _ _ h hA hB .nil
      | (split at h
         · simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true,
             List.all_eq_true] at hA hB
           exact unifyTermList_passes T sorted _ _ _ _ h hA.2 hB.2 .nil
         · cases h)
      | cases h

theorem Unified.equations_passes {u : Unified Sig} (hu : UnifiedPasses P u) (off : Nat) :
    Passes P (u.equations off) := by
  refine passes_filterMap fun e he c hc => ?_
  have he' := hu.2 e (List.mem_reverse.mp he)
  dsimp only at hc
  split at hc
  · cases hc
  · cases hc
    simp only [Constraint.passes_eqTerm, Bool.and_eq_true]
    exact ⟨GTermPattern.passes_subst (hu.1.toSubstOffset off) _ he'.1, he'.2⟩

/-! ## The steps a reduction adds -/

theorem matchedRuleBody_passes {lr : GLawfulProtocolRule Sig} {σ : Bindings Sig}
    (hlr : lr.rule.passes P = true) (hσ : σ.Passes P) (off : Nat) (p : TimeMetaId) :
    Passes P (matchedRuleBody lr σ off p) := by
  have hθ := hσ.toSubstOffset off
  have hr := GProtocolRule.passes_iff.mp hlr
  refine passes_cons.mpr ⟨Node.passes_ofSubst hlr hθ,
    passes_append.mpr ⟨passes_map fun c hc => ?_, passes_map fun A hA => ?_⟩⟩
  · exact GTermCondition.passes_subst hθ c (hr.2.2.2 c hc)
  · exact GActionPattern.passes_subst hθ A (hr.2.1 A hA)

theorem unifiedRuleBody_passes {lr : GLawfulProtocolRule Sig} {u : Unified Sig}
    (hlr : lr.rule.passes P = true) (hu : UnifiedPasses P u) (off : Nat) (p : TimeMetaId) :
    Passes P (unifiedRuleBody lr u off p) :=
  passes_append.mpr ⟨matchedRuleBody_passes hlr hu.1 off p, Unified.equations_passes hu off⟩

theorem nodeBody_passes {n : Node Sig} (hn : n.passes P = true) (p : TimeMetaId) :
    Passes P (nodeBody n p) :=
  passes_cons.mpr ⟨hn, passes_append.mpr
    ⟨passes_map fun _ hc => Node.side_passes hn hc, passes_map fun _ hA => Node.action_passes hn hA⟩⟩

theorem exploitPremises_passes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {n : Node Sig} (hn : n.passes P = true) (s : TimeMetaId) (base : Nat) :
    Passes P (exploitPremises registry n s base) := by
  refine passes_flatMap fun ⟨F, l⟩ hF => ?_
  have hFc := Node.premise_passes hn (List.fst_mem_of_mem_zipIdx hF)
  have hone : ∀ (R : GLawfulProtocolRule Sig) (t : Sig.GTermPattern),
      R.rule.passes P = true → t.passes P = true → (Node.mk R [t]).passes P = true :=
    fun R t hR ht => Node.passes_iff.mpr ⟨hR, by simp [ht]⟩
  cases F with
  | KU t =>
      simp only [exploitAt]
      split
      · exact passes_cons.mpr ⟨hFc, passes_cons.mpr ⟨rfl, passes_nil⟩⟩
      · exact passes_nil
  | In t =>
      simp only [exploitAt]
      split
      · refine passes_append.mpr ⟨nodeBody_passes (hone _ t isend_passes hFc) _, ?_⟩
        simp only [passes_cons, passes_nil, and_true]
        exact ⟨rfl, hFc, rfl⟩
      · exact passes_nil
  | Fr t =>
      simp only [exploitAt]
      split
      · exact passes_append.mpr ⟨nodeBody_passes (hone _ t fr_passes hFc) _,
          by simp only [passes_cons, passes_nil, and_true]; rfl⟩
      · exact passes_nil
  | _ => simp [exploitAt]

theorem withExploit_passes (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {body : Ctx Sig} (h : Passes P body) (base : Nat) :
    Passes P (withExploit registry body base) := by
  unfold withExploit
  split
  · rename_i s n rest
    exact passes_append.mpr ⟨h, exploitPremises_passes registry (passes_cons.mp h).1 s base⟩
  · exact h

theorem stepRecord_passes {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    (hlr : lr.rule.passes P = true) (hσ : SubstPasses P σ) (d : TimeMetaId) :
    Passes P (stepRecord lr σ d) := by
  exact passes_cons.mpr ⟨Node.passes_ofSubst hlr hσ, fun _ h => nomatch h⟩

/-! ## What a reduction reads off the context -/

theorem actionArgEquations_passes {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    (hA : A.passes P = true) (hB : B.passes P = true) :
    ∀ e ∈ eqs, e.1.passes P = true ∧ e.2.passes P = true := by
  cases A <;> cases B <;> simp only [actionArgEquations] at h <;>
    first
      | (cases h; intro e he
         simp only [List.mem_singleton] at he
         subst he; exact ⟨hA, hB⟩)
      | (split at h
         · cases h; intro e he
           simp only [GActionPattern.passes_ProtoAction, Bool.and_eq_true,
             List.all_eq_true] at hA hB
           exact ⟨hA.2 _ (List.of_mem_zip he).1, hB.2 _ (List.of_mem_zip he).2⟩
         · cases h)
      | cases h

theorem conjSignedAtoms_passes :
    ∀ {φ : NNFFormula Sig} {atoms : List (Bool × FormulaAtom Sig)},
      conjSignedAtoms φ = some atoms → φ.passes P = true →
        ∀ sa ∈ atoms, sa.2.toTrace.passes P = true
  | .atom b a, atoms, h, hφ, sa, hsa => by
      simp only [conjSignedAtoms, Option.some.injEq] at h
      subst h
      simp only [List.mem_singleton] at hsa
      subst hsa; exact hφ
  | .and l r, atoms, h, hφ, sa, hsa => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at hφ
      simp only [conjSignedAtoms] at h
      split at h
      · rename_i ls rs hl hr
        cases h
        rcases List.mem_append.mp hsa with hsa | hsa
        · exact conjSignedAtoms_passes hl hφ.1 sa hsa
        · exact conjSignedAtoms_passes hr hφ.2 sa hsa
      · cases h
  | .tt, _, h, _, _, _ | .ff, _, h, _, _, _ | .or _ _, _, h, _, _, _ | .allM _ _ _, _, h, _, _, _
  | .exM _ _ _, _, h, _, _, _ | .allT _ _, _, h, _, _, _ | .exT _ _, _, h, _, _, _ => by
      simp [conjSignedAtoms] at h

theorem FormulaAtom.renameSlot_passes (src dst : TimeMetaId) (a : FormulaAtom Sig) :
    (a.renameSlot src dst).toTrace.passes P = a.toTrace.passes P := by
  cases a <;> rfl

theorem unifyPartsN_passes (argwise : Sig.FunSym → Nat → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.passes P = true → r.passes P = true →
      ∀ e ∈ unifyPartsN argwise n l r, e.1.passes P = true ∧ e.2.passes P = true
  | 0, l, r, hl, hr, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · simp only [List.mem_singleton] at he
        subst he; exact ⟨hl, hr⟩
  | n + 1, l, r, hl, hr, e, he => by
      simp only [unifyPartsN] at he
      split at he
      · cases he
      · split at he
        · rename_i f as g bs
          split at he
          · obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
            exact unifyPartsN_passes argwise n p.1 p.2
              (GTermPattern.args_passes hl _ (List.of_mem_zip hp).1)
              (GTermPattern.args_passes hr _ (List.of_mem_zip hp).2) e he
          · simp only [List.mem_singleton] at he
            subst he; exact ⟨hl, hr⟩
        · simp only [List.mem_singleton] at he
          subst he; exact ⟨hl, hr⟩

theorem unifyParts_passes (T : GTheory Sig) {l r : Sig.GTermPattern}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : unifyParts T l r = some eqs)
    (hl : l.passes P = true) (hr : r.passes P = true) :
    ∀ e ∈ eqs, e.1.passes P = true ∧ e.2.passes P = true := by
  unfold unifyParts at h
  split at h
  · cases h
  · cases h
    exact unifyPartsN_passes T.splitsArgs _ l r hl hr

/-- A pattern the context logs `KU` of at `#j`, after its definitions, passes the test. -/
theorem logsKUAfter_passes (T : GTheory Sig) {X : Ctx Sig} (hX : Passes P X)
    {t : Sig.GTermPattern} {j : TimeMetaId}
    (h : logsKUAfter (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1)) X
      (resolveN (ctxDefs T X) ((ctxDefs T X).length + 1) t) j = true) :
    t.passes P = true := by
  obtain ⟨c, hc, hct⟩ := List.any_eq_true.mp h
  have hco := hX c hc
  split at hct
  · rename_i a s
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hct
    exact passes_of_resolveN _ _ t (hct.2 ▸ hX.resolveN T _ hco)
  · cases hct

/-- **A term the context logs `KU` of passes the test**, as it is or after the definitions. -/
theorem KULoggedAt.passes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {w : Sig.GTermPattern}
    {j : TimeMetaId} (h : KULoggedAt registry ctx w j) (hctx : Passes P ctx) :
    w.passes P = true := by
  rcases h with h | h
  · exact hctx.expand _ h
  · exact logsKUAfter_passes registry.theory hctx.expand h

theorem unionPatternParts_passes (u : Sig.FunSym) :
    ∀ (p : Sig.GTermPattern), p.passes P = true → ∀ q ∈ unionPatternParts u p, q.passes P = true
  | .func f [a, b], hp, q, hq => by
      have ha := GTermPattern.args_passes hp a (by simp)
      have hb := GTermPattern.args_passes hp b (by simp)
      simp only [unionPatternParts] at hq
      split at hq
      · rcases List.mem_append.mp hq with hq | hq
        · exact unionPatternParts_passes u a ha q hq
        · exact unionPatternParts_passes u b hb q hq
      · simp only [List.mem_singleton] at hq; subst hq; exact hp
  | .metaVar _, hp, q, hq | .fresh _, hp, q, hq | .const _, hp, q, hq | .func _ [], hp, q, hq
  | .func _ [_], hp, q, hq | .func _ (_ :: _ :: _ :: _), hp, q, hq => by
      simp only [unionPatternParts, List.mem_singleton] at hq; subst hq; exact hp

/-- **The ways one element comes out of a start that passes the test pass it**, where the union
deconstruction's premise does: they bind `x₀` to a part of the start, and keep equations of
applications of the union to metavariables with the start or a part of it. -/
theorem takeOutUnifiers_passes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {un : Sig.FunSym} {ctx : Ctx Sig}
    {bound : Nat} {w : Sig.GTermPattern} {f : Unified Sig}
    (hcar : (GTermPattern.func un [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).passes P = true)
    (hw : w.passes P = true) (h : f ∈ takeOutUnifiers registry un ctx bound w) :
    UnifiedPasses P f := by
  have hrest : (GTermPattern.func un [.metaVar ⟨0⟩, .metaVar ⟨2⟩]).passes P = true := hcar
  have happ : P.app un 2 = true := by
    simpa [GTermPattern.passes] using hcar
  -- the union of patterns that pass, two at least, passes
  have hunion : ∀ ps : List Sig.GTermPattern, ps ≠ [] → (∀ q ∈ ps, q.passes P = true) →
      (unionOfParts un ps).passes P = true := by
    intro ps
    induction ps with
    | nil => exact fun h => absurd rfl h
    | cons q qs ih =>
        intro _ hq
        cases qs with
        | nil => exact hq q (by simp)
        | cons q' qs' =>
            have h1 := hq q (by simp)
            have h2 := ih (by simp) fun x hx => hq x (by simp [hx])
            show (GTermPattern.func un [q, unionOfParts un (q' :: qs')]).passes P = true
            simp [GTermPattern.passes, happ, h1, h2]
  have hparts := unionPatternParts_passes un w hw
  have herase : ∀ p, ∀ q ∈ (unionPatternParts un w).erase p, q.passes P = true :=
    fun p q hq => hparts q (List.mem_of_mem_erase hq)
  obtain ⟨p, hp, ⟨h2, rfl⟩ | rfl | rfl⟩ := mem_takeOutUnifiers h
  · refine ⟨fun b hb => ?_, fun e he => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hparts p hp
      · refine hunion _ ?_ (herase p)
        intro hnil
        have := List.length_erase_of_mem hp
        rw [hnil] at this
        simp at this
        omega
    · rw [List.mem_singleton.mp he]
      exact ⟨hcar, hw⟩
  · refine ⟨fun b hb => ?_, fun e he => ?_⟩
    · rw [List.mem_singleton.mp hb]
      exact hunion _ (by simp) fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact herase p q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨hrest, hparts p hp⟩
      · exact ⟨hcar, hw⟩
  · refine ⟨nofun, fun e he => ?_⟩
    rw [List.mem_singleton.mp he]
    exact ⟨hcar, hw⟩

/-! ## Instances of a formula -/

theorem passes_peelAllAux (φ : NNFFormula Sig) :
    ∀ (xs : List TermMetaId) (is : List TimeMetaId), φ.passes P = true →
      (φ.peelAllAux xs is).2.2.passes P = true := by
  induction φ with
  | allM s x b ih =>
      intro xs is h
      cases s with
      | msg => exact ih _ _ h
      | fresh | pub => exact h
  | allT i b ih => intro xs is h; exact ih _ _ h
  | _ => intro xs is h; exact h

theorem passes_of_mem_disjuncts :
    ∀ (φ : NNFFormula Sig), φ.passes P = true → ∀ d ∈ φ.disjuncts, d.passes P = true
  | .or a b, h, d, hd => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact passes_of_mem_disjuncts a h.1 d hd
      · exact passes_of_mem_disjuncts b h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

theorem passes_canonTEqAll : ∀ (φ : NNFFormula Sig), (canonTEqAll φ).passes P = φ.passes P
  | .atom b a => by
      cases a <;> simp only [canonTEqAll, canonTEq]
      split <;> rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.passes, passes_canonTEqAll a, passes_canonTEqAll b]
  | .allM s x b | .exM s x b | .allT x b | .exT x b => by
      simp only [canonTEqAll, NNFFormula.passes, passes_canonTEqAll b]
  | .tt | .ff => rfl

theorem passes_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.passes P = true) → (orList ds).passes P = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.passes, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        passes_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem passes_mapVars (f : TermMetaId → TermMetaId) (g : TimeMetaId → TimeMetaId) :
    ∀ φ : NNFFormula Sig, φ.passes P = true → (φ.mapVars f g).passes P = true
  | .tt, _ | .ff, _ => rfl
  | .atom _ a, h => by
      simp only [NNFFormula.mapVars, NNFFormula.passes, FormulaAtom.mapVars_eq_subst]
      exact FormulaAtom.passes_subst (fun _ => rfl) g a h
  | .and l r, h | .or l r, h => by
      simp only [NNFFormula.passes, NNFFormula.mapVars, Bool.and_eq_true] at h ⊢
      exact ⟨passes_mapVars f g l h.1, passes_mapVars f g r h.2⟩
  | .allM _ _ b, h | .exM _ _ b, h | .allT _ b, h | .exT _ b, h => passes_mapVars f g b h

/-- **Substitution with the binders renamed apart keeps the test** where the substitution's
values pass it. -/
theorem NNFFormula.passes_substApart {σ : TermMetaId → Sig.GTermPattern}
    (ρ : TimeMetaId → TimeMetaId) (hσ : SubstPasses P σ) (φ : NNFFormula Sig)
    (h : φ.passes P = true) : (φ.substApart σ ρ).passes P = true := by
  obtain ⟨f, g, τ, ρ', -, -, he, -, -, -, hτ, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he]
  refine NNFFormula.passes_subst _ ρ' (fun z => ?_) (passes_mapVars f g φ h)
  rcases hτ z with e | ⟨y, e⟩ <;> rw [e]
  · rfl
  · exact hσ y

/-- **An instance of a formula that passes the test, at bindings that pass it, passes it**: the
residual is a disjunction of instances of the formula's disjuncts. -/
theorem instantiateE_passes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ) (hφ : φ.passes P = true)
    (hσ : σb.Passes P) : ψ.passes P = true := by
  have hθ : SubstPasses P (instSubst φ.peelAll.1 σb) := fun y => by
    unfold instSubst
    split
    · exact hσ.toSubst y
    · rfl
  unfold instantiateE at h
  cases h
  refine passes_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp, passes_canonTEqAll]
  exact NNFFormula.passes_substApart _ hθ d₀ (passes_of_mem_disjuncts _
    (passes_peelAllAux φ [] [] hφ) d₀ (List.mem_filter.mp hd₀).1)

theorem mem_instancePairs {α : Type} {same : Bool} {xs ys : List α} {p : α × α}
    (h : p ∈ instancePairs same xs ys) : p.1 ∈ xs ∧ (p.2 ∈ xs ∨ p.2 ∈ ys) := by
  unfold instancePairs at h
  cases same with
  | true =>
      have := unorderedPairs_mem (by simpa using h)
      exact ⟨this.1, .inl this.2⟩
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at h
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      exact ⟨hx, .inr hy⟩

theorem mem_nodePairs_nodes {ctx : Ctx Sig} {s t : TimeMetaId} {p : Node Sig × Node Sig}
    (hp : p ∈ nodePairs ctx s t) :
    (∃ x, Constraint.node x p.1 ∈ ctx) ∧ ∃ x, Constraint.node x p.2 ∈ ctx := by
  obtain ⟨h1, h2⟩ := mem_instancePairs hp
  exact ⟨⟨_, mem_nodesAt h1⟩, h2.elim (fun h => ⟨_, mem_nodesAt h⟩) fun h => ⟨_, mem_nodesAt h⟩⟩

/-! ## The invariant -/

/-- **Every constraint passes the test**, a goodness that does not read the context.  It
constrains every category of a constraint with a pattern: all but time atoms, edges and
chains. -/
@[expose] def shapeInv (P : ShapeTest Sig) : LocalInv Sig where
  Good _ c := c.passes P = true
  mono h _ := h
  cats k := !(k == .time || k == .edge || k == .chain)
  off {_ c} h := by
    cases c with
    | formula φ =>
        rcases cat_formula φ with hc | hc | hc | hc <;> rw [hc] at h <;> cases h
        cases φ with
        | atom b a => cases a <;> first | rfl | simp [Constraint.cat] at hc
        | _ => simp [Constraint.cat] at hc
    | edge | chain => rfl
    | _ => cases h

/-- **Every rule of the registry passes the test.** -/
@[expose] def RulesPass (P : ShapeTest Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Prop :=
  ∀ lr ∈ registry.rules, lr.rule.passes P = true

/-- **The data a reduction supplies pass the test where they pass the tests of the scope**, as
`Reached` asks of every step.  So at the scope's tests. -/
@[expose] def DataPass (P : ShapeTest Sig) : Prop :=
  ∀ r : Reduction Sig, r.dataPasses ShapeTest.scope = true → r.dataPasses P = true

theorem DataPass.scope : DataPass (ShapeTest.scope : ShapeTest Sig) := fun _ h => h

/-- **A term that passes the scope's tests passes the test**, where the data do: as the term an
equation of a group is solved for. -/
theorem DataPass.term (hdata : DataPass P) {t : Sig.GTermPattern}
    (h : t.passes ShapeTest.scope = true) : t.passes P = true :=
  hdata (.solveFor t t ⟨0⟩ t) h

/-- **An application of a symbol that is no destructor, at its arity, passes the test's test on
applications**, where the data do: as the term an equation is solved for. -/
theorem DataPass.app (hdata : DataPass P) {f : Sig.FunSym} {n : Nat}
    (hd : Sig.isDestructor f = false) (hn : n = Sig.funArity f) : P.app f n = true := by
  have := hdata.term (t := .func f (List.replicate n (.metaVar ⟨0⟩))) (by
    simp [GTermPattern.passes_func, hd, hn])
  simp only [GTermPattern.passes_func, List.length_replicate, Bool.and_eq_true] at this
  exact this.1

/-- **Every name of a pattern that passes the test passes its test on leaves.** -/
theorem leaf_of_mem_leaves : ∀ {t : Sig.GTermPattern}, t.passes P = true →
    ∀ {x : Sig.GTerm}, x ∈ t.leaves → P.leaf x = true := by
  intro t
  induction t using GTermPattern.inductionOn with
  | metaVar _ => intro _ _ hx; simp [GTermPattern.leaves] at hx
  | fresh n =>
      intro ht _ hx
      simp only [GTermPattern.leaves, List.mem_singleton] at hx
      subst hx
      simpa using ht
  | const c =>
      intro ht _ hx
      simp only [GTermPattern.leaves, List.mem_singleton] at hx
      subst hx
      simpa using ht
  | func f args ih =>
      intro ht x hx
      rw [GTermPattern.leaves_func] at hx
      obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
      exact ih a ha (GTermPattern.args_passes ht a ha) hxa

/-- **A pattern without destructors, at its symbols' arities, whose names are a pattern's, passes
the test where that pattern does**, and where the data do. -/
theorem passes_of_parts (hdata : DataPass P) {t : Sig.GTermPattern} (ht : t.passes P = true) :
    ∀ q : Sig.GTermPattern,
      q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) = true →
      (∀ x ∈ q.leaves, x ∈ t.leaves) → q.passes P = true := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar _ => intro _ _; rfl
  | fresh n =>
      intro _ hl
      simpa using leaf_of_mem_leaves ht (hl _ (by simp [GTermPattern.leaves]))
  | const c =>
      intro _ hl
      simpa using leaf_of_mem_leaves ht (hl _ (by simp [GTermPattern.leaves]))
  | func f args ih =>
      intro hq hl
      simp only [GTermPattern.passes_func, ShapeTest.inf_app, ShapeTest.noDestructor_app,
        ShapeTest.wellFormed_app, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
        List.all_eq_true] at hq
      rw [GTermPattern.leaves_func] at hl
      simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨hdata.app hq.1.1 hq.1.2, fun a ha => ih a ha (hq.2 a ha)
        fun x hx => hl x (List.mem_flatMap.mpr ⟨a, ha, hx⟩)⟩

/-- **A term of a node's fact as the engine reads it passes the test where the term does**: its
normal form is read only where that applies no destructor, has every symbol at its arity and
names nothing the term does not name (`normNodeTerm`). -/
theorem DataPass.normNodeTerm (hdata : DataPass P) (T : GTheory Sig) {t : Sig.GTermPattern}
    (h : t.passes P = true) : (normNodeTerm T t).passes P = true := by
  unfold Checker.normNodeTerm
  split
  · exact h
  · induction t using GTermPattern.inductionOn with
    | func f args ih =>
        cases ha : normAccepts (Search.normPat T (.func f args)) (.func f args)
        · rw [normBelow_of_not_accepts ha, belowArgs]
          simp only [GTermPattern.passes_func, List.length_map, Bool.and_eq_true,
            List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
            forall_apply_eq_imp_iff₂] at h ⊢
          exact ⟨h.1, fun q hq => ih q hq (h.2 q hq)⟩
        · rw [normBelow_of_accepts ha]
          simp only [normAccepts, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ha
          exact passes_of_parts hdata h _ ha.1.1 ha.2
    | metaVar _ | fresh _ | const _ =>
        rw [normBelow_eq]
        split
        · rename_i ha
          simp only [normAccepts, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ha
          exact passes_of_parts hdata h _ ha.1.1 ha.2
        · exact h

/-- A fact read as the engine reads a node's passes the test where the fact does. -/
theorem DataPass.factNormNode (hdata : DataPass P) (T : GTheory Sig) {F : GFactPattern Sig}
    (h : F.passes P = true) : (F.normNode T).passes P = true := by
  cases F with
  | ProtoFact s args =>
      simp only [GFactPattern.normNode, GFactPattern.passes_ProtoFact, List.length_map,
        Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at h ⊢
      exact ⟨h.1, fun a ha => hdata.normNodeTerm T (h.2 a ha)⟩
  | _ => exact hdata.normNodeTerm T h

/-- An action read as the engine reads a node's passes the test where the action does. -/
theorem DataPass.actionNormNode (hdata : DataPass P) (T : GTheory Sig) {A : GActionPattern Sig}
    (h : A.passes P = true) : (A.normNode T).passes P = true := by
  cases A with
  | ProtoAction a args =>
      simp only [GActionPattern.normNode, GActionPattern.passes_ProtoAction, List.length_map,
        Bool.and_eq_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂] at h ⊢
      exact ⟨h.1, fun a ha => hdata.normNodeTerm T (h.2 a ha)⟩
  | _ => exact hdata.normNodeTerm T h

/-- A node's premise in normal form passes the test where the node does. -/
theorem Node.premiseN?_passes (hdata : DataPass P) {T : GTheory Sig} {n : Node Sig}
    (h : n.passes P = true) {l : Nat} {F : GFactPattern Sig} (hF : n.premiseN? T l = some F) :
    F.passes P = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := Node.premiseN?_eq hF
  exact hdata.factNormNode T (Node.premise?_passes h hF₀)

/-- A node's conclusion in normal form passes the test where the node does. -/
theorem Node.conclusionN?_passes (hdata : DataPass P) {T : GTheory Sig} {n : Node Sig}
    (h : n.passes P = true) {k : Nat} {F : GFactPattern Sig} (hF : n.conclusionN? T k = some F) :
    F.passes P = true := by
  obtain ⟨F₀, hF₀, rfl⟩ := Node.conclusionN?_eq hF
  exact hdata.factNormNode T (Node.conclusion?_passes h hF₀)

/-- An action of a node in normal form passes the test where the node does. -/
theorem Node.actionN_passes (hdata : DataPass P) {T : GTheory Sig} {n : Node Sig}
    (h : n.passes P = true) {A : GActionPattern Sig} (hA : A ∈ n.actionsN T) :
    A.passes P = true := by
  obtain ⟨A₀, hA₀, rfl⟩ := Node.mem_actionsN hA
  exact hdata.actionNormNode T (Node.action_passes h hA₀)

section Pieces

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [RegistryEvidence registry]
  {sources : List (GraphSource Sig)} {next : Supply} {ctx C : Ctx Sig}

/-- Both sides of the context's equation `l = r`, in either orientation, pass the test. -/
theorem eqTerm_passes (hctx : Passes P ctx) {l r : Sig.GTermPattern}
    (h : Constraint.eqTerm l r ∈ ctx ∨ Constraint.eqTerm r l ∈ ctx) :
    l.passes P = true ∧ r.passes P = true := by
  rcases h with h | h
  · have := hctx _ h
    simp only [Constraint.passes_eqTerm, Bool.and_eq_true] at this
    exact this
  · have := hctx _ h
    simp only [Constraint.passes_eqTerm, Bool.and_eq_true] at this
    exact ⟨this.2, this.1⟩

/-- The first node at `#s` of a context that passes the test passes it. -/
theorem head_nodesAt_passes (hctx : Passes P ctx) {s : TimeMetaId} {n : Node Sig}
    (h : (nodesAt ctx s).head? = some n) : n.passes P = true :=
  hctx _ (mem_nodesAt (List.mem_of_mem_head? h))

/-- **The values a variant's case gives its metavariables pass a test where the arguments
do.** -/
theorem variantSubst_passes {T : GTheory Sig} {k : Nat} {cargs args : List Sig.GTermPattern}
    (h : ∀ a ∈ args, a.passes P = true) : SubstPasses P (variantSubst T k cargs args) := fun m => by
  unfold variantSubst
  split
  · rename_i pa hpa
    exact h pa.2 (List.of_mem_zip (List.mem_of_find?_eq_some hpa)).2
  · rfl

omit [RegistryEvidence registry] in
/-- **The sides of a split by variants and the arguments of the application it splits pass a test
where the context and the split's data do.** -/
theorem VariantSplit.passes (hctx : Passes P ctx) (hdata : DataPass P) {l r : Sig.GTermPattern}
    {f : Sig.FunSym} {args : List Sig.GTermPattern} {V : SymbolVariants Sig.toGTermSignature}
    (h : VariantSplit registry ctx l r f args V) :
    l.passes P = true ∧ r.passes P = true ∧ ∀ a ∈ args, a.passes P = true := by
  obtain ⟨-, hd, hl, -⟩ := h
  have hlr := hdata _ hd
  simp only [Reduction.dataPasses, Bool.and_eq_true] at hlr
  have hres := hctx.afterDefs registry.theory hlr.1
  unfold afterDefs at hres
  rw [hl] at hres
  exact ⟨hlr.1, hlr.2, GTermPattern.args_passes hres⟩

omit [RegistryEvidence registry] in
/-- **The condition the checker marks a construction node's conclusion with passes a test where
the context does**: the node's rule is the construction rule of its symbol, whose conclusion
passes, at its instance. -/
theorem constructionNormalAt?_passes (hctx : Passes P ctx) {syms symsAC : List Sig.FunSym}
    {s : TimeMetaId} {c : Constraint Sig}
    (h : constructionNormalAt? registry syms symsAC ctx s = some c) : c.passes P = true := by
  unfold constructionNormalAt? at h
  obtain ⟨d, hd, hdc⟩ := List.exists_of_findSome?_eq_some h
  cases d with
  | node t n =>
      simp only at hdc
      split at hdc
      · split at hdc
        · rename_i g hg
          split at hdc
          · cases hdc
            have hn := hctx _ hd
            simp only [Constraint.passes, Node.passes, Bool.and_eq_true] at hn
            -- the node's rule is the construction rule of `g`
            have hr : n.rule.rule = AttackerRules.kuApplyRule Sig g := by
              unfold constructionSymbol? at hg
              split at hg
              · rename_i g' as hc
                split at hg
                · rename_i hcond
                  cases hg
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                  exact hcond.2
                · cases hg
              · cases hg
            have hrule := hn.1
            rw [hr] at hrule
            simp only [GProtocolRule.passes, AttackerRules.kuApplyRule, Bool.and_eq_true,
              List.all_eq_true, List.mem_singleton, forall_eq] at hrule
            have happ := hrule.1.2
            simp only [GFactPattern.passes_KU, GTermPattern.passes_func, Bool.and_eq_true,
              List.length_map, List.length_range] at happ
            have hσ := Node.σ_passes (P := P) (n := n) (by
              simp only [Node.passes, Bool.and_eq_true]; exact hn)
            have hargs : GTermPattern.passes P (.func g (constructionArgPats n g)) = true := by
              simp only [GTermPattern.passes_func, Bool.and_eq_true, List.all_eq_true,
                constructionArgPats, List.length_map, List.length_range, List.mem_map]
              refine ⟨happ.1, ?_⟩
              rintro _ ⟨k, -, rfl⟩
              exact hσ _
            unfold constructionCondition
            split <;> exact hargs
          · cases hdc
        · cases hdc
      · cases hdc
  | _ => simp at hdc

omit [RegistryEvidence registry] in
/-- **A normal-form condition the checker adds passes a test where the context, the data and the
tables do**: a normal-form pattern of a variant's case, at values of the context's. -/
theorem NormalFrom.passes (hctx : Passes P ctx) (hdata : DataPass P)
    (htab : TablesPass P registry) {c : Constraint Sig} (h : NormalFrom registry ctx c) :
    c.passes P = true := by
  cases h with
  | variant hsplit hc hp =>
      obtain ⟨-, -, hargs⟩ := hsplit.passes hctx hdata
      exact GTermPattern.passes_subst (variantSubst_passes hargs) _
        (htab _ (List.mem_of_find?_eq_some hsplit.2.2.2) _ hc _
          (Variant.mem_patterns_of_normal hp))

/-- **An atom of a pattern in a group passes every test the pattern passes**: it is a subterm of
the pattern (`SymbolGroup.atomsP`). -/
theorem atomsP_passes (G : SymbolGroup Sig.toGTermSignature) :
    ∀ p : Sig.GTermPattern, p.passes P = true → ∀ q ∈ G.atomsP p, q.passes P = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro hp q hq
      match args, ih, hp, hq with
      | [a, b], ih, hp, hq =>
          by_cases hf : f = G.op
          · subst hf
            simp only [SymbolGroup.atomsP, ↓reduceIte, List.mem_append] at hq
            rcases hq with hq | hq
            · exact ih a (by simp) (GTermPattern.args_passes hp a (by simp)) q hq
            · exact ih b (by simp) (GTermPattern.args_passes hp b (by simp)) q hq
          · simp only [SymbolGroup.atomsP, hf, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | [a], ih, hp, hq =>
          by_cases hi : G.inv = some f
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte] at hq
            exact ih a (by simp) (GTermPattern.args_passes hp a (by simp)) q hq
          · simp only [SymbolGroup.atomsP, hi, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | [], _, hp, hq =>
          by_cases hu : f = G.unit
          · subst hu
            simp [SymbolGroup.atomsP] at hq
          · simp only [SymbolGroup.atomsP, hu, ↓reduceIte, List.mem_singleton] at hq
            rw [hq]
            exact hp
      | _ :: _ :: _ :: _, _, hp, hq =>
          simp only [SymbolGroup.atomsP, List.mem_singleton] at hq
          rw [hq]
          exact hp
  | metaVar _ | fresh _ | const _ =>
      intro hp q hq
      simp only [SymbolGroup.atomsP, List.mem_singleton] at hq
      rw [hq]
      exact hp

/-- An argument of a fact pattern that passes the test passes it. -/
theorem GFactPattern.argAt_passes {F : GFactPattern Sig} (h : F.passes P = true) {p : Nat}
    {s : Sig.GTermPattern} (hs : F.argAt p = some s) : s.passes P = true := by
  cases F with
  | ProtoFact f args =>
      simp only [GFactPattern.passes, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2 _ (List.mem_of_getElem? hs)
  | _ => simp [GFact.argAt] at hs

/-- The parts of a pattern at a union pass the test where the pattern does. -/
theorem unionParts_passes {u : Sig.FunSym} : ∀ {p : Sig.GTermPattern}, p.passes P = true →
    ∀ q ∈ unionParts u p, q.passes P = true
  | .func f [a, b], h => by
      by_cases hf : f = u
      · simp only [unionParts, hf, ↓reduceIte, List.mem_append]
        rintro q (hq | hq)
        · exact unionParts_passes (GTermPattern.args_passes h a (by simp)) q hq
        · exact unionParts_passes (GTermPattern.args_passes h b (by simp)) q hq
      · simp only [unionParts, hf, ↓reduceIte, List.mem_singleton]
        rintro q rfl; exact h
  | .metaVar _, h | .fresh _, h | .const _, h | .func _ [], h | .func _ [_], h
  | .func _ (_ :: _ :: _ :: _), h => by
      simp only [unionParts, List.mem_singleton]
      rintro q rfl; exact h

/-- A union of patterns that pass the test passes it, where the union's applications do. -/
theorem unionOf_passes {u : Sig.FunSym} (happ : P.app u 2 = true) :
    ∀ {s : List Sig.GTermPattern}, s ≠ [] → (∀ q ∈ s, q.passes P = true) →
      (unionOf u s).passes P = true
  | [], h, _ => absurd rfl h
  | [p], _, h => h p List.mem_cons_self
  | p :: q :: ps, _, h => by
      rw [show unionOf u (p :: q :: ps) = .func u [p, unionOf u (q :: ps)] from rfl]
      have hq := unionOf_passes happ (s := q :: ps) (by simp)
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp [GTermPattern.passes_func, happ, h p List.mem_cons_self, hq]

omit [RegistryEvidence registry] in
/-- A name of a pattern that passes the test passes it. -/
theorem GTermPattern.passes_of_mem_patNames {p x : Sig.GTermPattern} (hp : p.passes P = true)
    (hx : x ∈ patNames p) : x.passes P = true := by
  induction p using GTermPattern.inductionOn with
  | metaVar m => simp [patNames] at hx
  | fresh n => simp only [patNames, List.mem_singleton] at hx; subst hx; exact hp
  | const c => simp only [patNames, List.mem_singleton] at hx; subst hx; exact hp
  | func f args ih =>
      rw [patNames_func, List.mem_flatMap] at hx
      obtain ⟨a, ha, hx⟩ := hx
      simp only [GTermPattern.passes, Bool.and_eq_true, GTermPattern.passesList_eq,
        List.all_eq_true] at hp
      exact ih a ha (hp.2 a ha) hx

/-- **Equations whose pairs come from the context pass the test**: arguments of the two sides of
an equation, of two actions, of two normal-form conditions, parameters of two nodes, parts of the
two ends of a chain, after the definitions too, the equations of a variant's case, where the
split's data and the tables pass it, two atoms of an equation in a group, or their
arguments, and the definition a change of variables in a group adds, where its data pass it. -/
theorem EqsFrom.passes (hdata : DataPass P) (hctx : Passes P ctx) (htab : TablesPass P registry)
    {b : Bool} {E : List (Sig.GTermPattern × Sig.GTermPattern)} (h : EqsFrom registry ctx b E) :
    ∀ e ∈ E, e.1.passes P = true ∧ e.2.passes P = true := by
  cases h with
  | args hm hlr =>
      intro e he
      have hb := eqTerm_passes hctx hm
      rcases hlr with ⟨rfl, rfl⟩ | ⟨hl, hr⟩
      · exact ⟨GTermPattern.args_passes hb.1 _ (List.of_mem_zip he).1,
          GTermPattern.args_passes hb.2 _ (List.of_mem_zip he).2⟩
      · have hl' := hctx.afterDefs registry.theory hb.1
        have hr' := hctx.afterDefs registry.theory hb.2
        rw [hl] at hl'; rw [hr] at hr'
        exact ⟨GTermPattern.args_passes hl' _ (List.of_mem_zip he).1,
          GTermPattern.args_passes hr' _ (List.of_mem_zip he).2⟩
  | resolved hm =>
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      have hb := eqTerm_passes hctx hm
      exact ⟨hctx.afterDefs registry.theory hb.1, hctx.afterDefs registry.theory hb.2⟩
  | names hE =>
      intro e he
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hE e he
      rw [hx, hy]
      exact ⟨rfl, rfl⟩
  | @atoms _ l r _ hp hE =>
      have hb := ctxEqPairs_passes registry.theory hctx _ hp
      have hl := hctx.afterDefs registry.theory hb.1
      have hr := hctx.afterDefs registry.theory hb.2
      have hx : ∀ x : Sig.GTermPattern, ((∃ y, x = .metaVar y) ∨
          x ∈ patNames (afterDefs registry.theory ctx l) ++
            patNames (afterDefs registry.theory ctx r)) → x.passes P = true := by
        rintro x (⟨y, rfl⟩ | hx)
        · rfl
        · rcases List.mem_append.mp hx with hx | hx
          · exact GTermPattern.passes_of_mem_patNames hl hx
          · exact GTermPattern.passes_of_mem_patNames hr hx
      intro e he
      exact ⟨hx _ (hE e he _ (by simp)), hx _ (hE e he _ (by simp))⟩
  | premiseArgs hn hP hm hQ hs ht =>
      intro e he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨GFactPattern.argAt_passes (Node.premise?_passes (hctx _ (mem_nodesAt hn)) hP) hs,
        GFactPattern.argAt_passes (Node.premise?_passes (hctx _ (mem_nodesAt hm)) hQ) ht⟩
  | params =>
      intro e he
      obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp he)
      obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ := mem_nodePairs_nodes hp
      unfold Node.paramEquations at he
      obtain ⟨x, -, hx⟩ := List.mem_filterMap.mp he
      split at hx
      · cases hx
      · cases hx
        exact ⟨Node.σ_passes (hctx _ h₁) x, Node.σ_passes (hctx _ h₂) x⟩
  | actions hn ha hA hE =>
      intro e he
      exact actionArgEquations_passes hE
        (Node.actionN_passes hdata (head_nodesAt_passes hctx hn) ha)
        (hctx.expand _ hA) e (List.mem_of_mem_filter he)
  | ends _ ha hw hE =>
      obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨m, hm, hl⟩ := Option.bind_eq_some_iff.mp hw
      exact unifyParts_passes _ hE
        (hctx.afterDefs _ (Node.conclusionN?_passes hdata (head_nodesAt_passes hctx hn) hk))
        (hctx.afterDefs _ (Node.premiseN?_passes hdata (head_nodesAt_passes hctx hm) hl))
  | irreducible hp hq =>
      intro e he
      exact ⟨GTermPattern.args_passes (hctx _ hp) _ (List.of_mem_zip he).1,
        GTermPattern.args_passes (hctx _ hq) _ (List.of_mem_zip he).2⟩
  | variant hsplit hc =>
      obtain ⟨-, -, hargs⟩ := hsplit.passes hctx hdata
      have hpats := htab _ (List.mem_of_find?_eq_some hsplit.2.2.2) _ hc
      intro e he
      simp only [variantEqs, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · rw [List.zip_map_right] at he
        obtain ⟨⟨a, p⟩, hap, rfl⟩ := List.mem_map.mp (List.mem_filter.mp he).1
        exact ⟨hargs a (List.of_mem_zip hap).1, GTermPattern.passes_subst (variantSubst_passes hargs)
          p (hpats p (Variant.mem_patterns_of_args (List.of_mem_zip hap).2))⟩
      · exact ⟨GTermPattern.passes_subst (variantSubst_passes hargs) _
          (hpats _ (Variant.mem_patterns_of_eqs he').1),
          GTermPattern.passes_subst (variantSubst_passes hargs) _
            (hpats _ (Variant.mem_patterns_of_eqs he').2)⟩
  | variantResult hsplit hc =>
      obtain ⟨-, hr, hargs⟩ := hsplit.passes hctx hdata
      intro e he
      rw [List.mem_singleton.mp he]
      exact ⟨GTermPattern.passes_subst (variantSubst_passes hargs) _
        (htab _ (List.mem_of_find?_eq_some hsplit.2.2.2) _ hc _ (Variant.result_mem_patterns _)),
        hr⟩
  | @groupAtoms l r _ _ _ _ hm hat hE =>
      have hb := eqTerm_passes hctx hm
      obtain ⟨G, -, hG⟩ := List.any_eq_true.mp hat
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_append] at hG
      have hatom : ∀ w, w ∈ G.atomsP (afterDefs registry.theory ctx l) ∨
          w ∈ G.atomsP (afterDefs registry.theory ctx r) → w.passes P = true := by
        rintro w (hw | hw)
        · exact atomsP_passes G _ (hctx.afterDefs registry.theory hb.1) w hw
        · exact atomsP_passes G _ (hctx.afterDefs registry.theory hb.2) w hw
      have hu := hatom _ hG.1
      have hv := hatom _ hG.2
      rcases hE with rfl | ⟨f, as, bs, rfl, rfl, rfl⟩
      · intro e he
        rw [List.mem_singleton.mp he]
        exact ⟨hu, hv⟩
      · intro e he
        exact ⟨GTermPattern.args_passes hu _ (List.of_mem_zip he).1,
          GTermPattern.args_passes hv _ (List.of_mem_zip he).2⟩
  | changeVar hd =>
      intro e he
      rw [List.mem_singleton.mp he]
      have h := hdata _ hd
      simp only [Reduction.dataPasses, Bool.and_eq_true] at h
      simp [GTermPattern.passes_func, h.1, h.2]
  | union hp hEs hE =>
      obtain ⟨⟨u, l₀, r₀⟩, hside, rfl⟩ := Option.map_eq_some_iff.mp hEs
      obtain ⟨-, -, hd, hn, hlr⟩ := unionSide?_spec hside
      have hb := ctxEqPairs_passes registry.theory hctx _ hp
      have hl := hctx.afterDefs registry.theory hb.1
      have hr := hctx.afterDefs registry.theory hb.2
      have h₀ : l₀.passes P = true ∧ r₀.passes P = true := by
        rcases hlr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hl, hr⟩
        · exact ⟨hr, hl⟩
      have happ := DataPass.app hdata hd hn.symm
      obtain ⟨d, hd', rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hE)
      have hd'' := (List.mem_filter.mp hd').1
      intro e he
      obtain ⟨pd, hpd, rfl⟩ := List.mem_map.mp he
      exact ⟨unionParts_passes h₀.1 _ (List.of_mem_zip hpd).1,
        unionOf_passes happ (ne_nil_of_mem_distributions hd'' _ (List.of_mem_zip hpd).2)
          fun q hq => unionParts_passes h₀.2 _
            (mem_of_mem_distributions hd'' _ (List.of_mem_zip hpd).2 q hq)⟩

omit [RegistryEvidence registry] in
/-- **The unification a step of a rule that passes the test makes with its goal finds patterns
that pass it.** -/
theorem StepGoal.passes (hdata : DataPass P) (hctx : Passes P ctx) {lr : GLawfulProtocolRule Sig}
    {u : Unified Sig}
    {off : Nat} {p : TimeMetaId} {base : Nat} (hlr : lr.rule.passes P = true)
    (h : StepGoal registry next ctx lr u off p base) : UnifiedPasses P u := by
  cases h with
  | premise hn hP hfp hu =>
      exact unifyFact_passes _ _ hu
        ((GProtocolRule.passes_iff.mp hlr).2.2.1 _ (List.mem_of_getElem? hfp))
        (Node.premiseN?_passes hdata (head_nodesAt_passes hctx hn) hP)
  | action hA _ hap hu =>
      exact unifyAction_passes _ _ hu ((GProtocolRule.passes_iff.mp hlr).2.1 _ hap)
        (hctx.expand _ hA)

/-- **A match of a source's goal at an action of the context binds patterns that pass the
test**: the goal's action, renamed by the match, is the context's (`GraphSource.goalAt`). -/
theorem useAt_passes (hctx : Passes P ctx) {g : GraphSource Sig} {u : EntryUse Sig}
    {cs : List (Ctx Sig)} (happ : g.appliesAt registry next ctx u cs = true)
    {A : GActionPattern Sig} {s : TimeMetaId} (hu : g.useAtAction? A s = some u) :
    SubstPasses P u.termOf := by
  unfold GraphSource.useAtAction? at hu
  cases hga : g.goalAction? with
  | none => rw [hga] at hu; cases hu
  | some As =>
    obtain ⟨A₀, s₀⟩ := As
    rw [hga] at hu
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.mp hu
    have hsound := GActionPattern.matchActionPat_sound hσ
    have hA : A.passes P = true := by
      unfold GraphSource.goalAction? at hga
      split at hga
      · rename_i A₁ s₁ rest hgoal
        simp only [Option.some.injEq, Prod.mk.injEq] at hga
        obtain ⟨rfl, rfl⟩ := hga
        simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
        have hall := List.all_eq_true.mp happ.1.1
        rw [hgoal] at hall
        have hg := hall _ List.mem_cons_self
        simp only [Constraint.foundAfterDefs, Bool.or_false, Bool.and_eq_true] at hg
        have hm := hg.2
        simp only [Constraint.rename, NNFFormula.subst, FormulaAtom.subst,
          Constraint.foundInCtx, Constraint.isNode, Bool.false_eq_true, ↓reduceIte,
          Constraint.foundIn, List.contains_iff_mem, EntryUse.termOf] at hm
        rw [hsound] at hm
        exact hctx.expand _ hm
      · cases hga
    exact (matchActionPat_passes hσ hA nofun).toSubst

/-- **Every piece keeps the test**, once for every test: it is built of parts of the context, of
instances of the registry's rules and of the attacker's, of new metavariables, of the data the
step supplies, and of the cases of graph sources, renamed. -/
theorem Piece.passes_denote (hrules : RulesPass P registry) (hdata : DataPass P)
    (htab : TablesPass P registry)
    (ht : (shapeInv P).OnSources sources) {p : Piece Sig} (hf : p.Fits registry sources next ctx C)
    (hctx : Passes P ctx) : Passes P (p.denote registry) := by
  cases p with
  | part φ ψ =>
      obtain ⟨hφ, hp⟩ := hf
      have h := hctx _ hφ
      refine passes_cons.mpr ⟨?_, passes_nil⟩
      cases hp <;> simp only [Constraint.passes, NNFFormula.passes, Bool.and_eq_true] at h ⊢ <;>
        first | exact h.1 | exact h.2
  | openSlot bound body p =>
      exact passes_cons.mpr ⟨NNFFormula.passes_subst body _ (fun _ => rfl) (hctx _ hf.1),
        passes_nil⟩
  | solved φ => exact passes_cons.mpr ⟨hctx (.formula φ) hf.1, passes_nil⟩
  | openAtom bound body p b a =>
      obtain ⟨hφ, -, ha⟩ := hf
      refine passes_cons.mpr ⟨?_, passes_nil⟩
      show (a.renameSlot bound p).toTrace.passes P = true
      rw [FormulaAtom.renameSlot_passes]
      cases hc : conjSignedAtoms body with
      | none => rw [hc] at ha; cases ha
      | some atoms =>
          rw [hc] at ha
          exact conjSignedAtoms_passes hc (hctx _ hφ) (b, a) ha
  | openMsg s x body k =>
      have hθ : SubstPasses P (openMsgSubst (Sig := Sig) x k) := fun m => by
        unfold openMsgSubst; split <;> rfl
      refine passes_cons.mpr ⟨NNFFormula.passes_subst body id hθ (hctx _ hf.1), ?_⟩
      unfold sortConditions
      split <;> simp only [passes_cons, passes_nil, and_true] <;> rfl
  | inst φ σ ρ ψ =>
      obtain ⟨hφ, hψ, hr⟩ := hf
      have hσ := hdata _ hr
      simp only [Reduction.dataPasses, List.all_eq_true] at hσ
      exact passes_cons.mpr ⟨instantiateE_passes hψ (hctx _ hφ) hσ, passes_nil⟩
  | eqs b E =>
      refine passes_map fun e he => ?_
      have := hf.passes hdata hctx htab e he
      simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
        Bool.and_eq_true]
      exact this
  | before i j => exact passes_cons.mpr ⟨rfl, passes_nil⟩
  | same i j => exact passes_cons.mpr ⟨Constraint.passes_eqIdx i j, passes_nil⟩
  | rewritten A src dst p =>
      obtain ⟨hA, hm⟩ := hf
      exact passes_cons.mpr ⟨GActionPattern.passes_replaceP (fun _ => (eqTerm_passes hctx hm).2)
        A (hctx.expand _ hA), passes_nil⟩
  | logged t p j =>
      obtain ⟨-, w, hw, ht⟩ := hf
      have hwp := hw.passes hctx
      have htp : t.passes P = true := by
        rcases ht with ⟨f, as, rfl, ht⟩ | ⟨u, ht⟩ | ⟨G, ht⟩
        · exact GTermPattern.args_passes hwp t ht
        · exact unionPatternParts_passes u w hwp t ht
        · exact atomsP_passes G w hwp t ht
      exact passes_cons.mpr ⟨htp, passes_cons.mpr ⟨rfl, passes_nil⟩⟩
  | step lr u off p base =>
      obtain ⟨hlr, hg, -⟩ := hf
      have hlp := hrules lr hlr
      exact withExploit_passes registry (unifiedRuleBody_passes hlp (hg.passes hdata hctx hlp) off p) base
  | recorded lr u off d base =>
      obtain ⟨-, -, -, h, -⟩ := hf
      have hu : lr.rule.passes P = true ∧ UnifiedPasses P u := by
        rcases h with ⟨rfl, rfl⟩ | ⟨hlr, -, s, k, t, l, a, kd, carrier, -, ha, hkd, hu⟩
        · exact ⟨irecv_passes, .nil⟩
        · have hlp := hrules lr hlr
          obtain ⟨n, hn, hk⟩ := Option.bind_eq_some_iff.mp ha
          have hcp : carrier.passes P = true :=
            (GProtocolRule.passes_iff.mp hlp).1 _ (List.mem_of_getElem? hkd)
          have hwp := hctx.afterDefs registry.theory
            (Node.conclusionN?_passes hdata (head_nodesAt_passes hctx hn) hk)
          refine ⟨hlp, ?_⟩
          rcases hu with hu | ⟨un, rfl, hm⟩
          · exact unifyTerm_passes _ _ _ _ _ _ hu hcp hwp .nil
          · exact takeOutUnifiers_passes hcp hwp hm
      exact passes_append.mpr ⟨withExploit_passes registry
        (stepRecord_passes hu.1 (hu.2.1.toSubstOffset off) d) base,
        Unified.equations_passes hu.2 off⟩
  | coerce t j =>
      exact passes_cons.mpr ⟨Node.passes_ofSubst coerce_passes fun _ => hf.passes hctx,
        passes_nil⟩
  | edge s k t l => exact passes_cons.mpr ⟨rfl, passes_nil⟩
  | chain d t l => exact passes_cons.mpr ⟨rfl, passes_nil⟩
  | imported g n u leaf =>
      obtain ⟨rfl, hg, cs, hcs, hleaf, happ, A, s, hu⟩ := hf
      have hθ := useAt_passes hctx happ hu
      refine passes_map fun d hd => ?_
      unfold GraphSource.renameAt
      refine Constraint.passes_rename (fun m => ?_) _ d
        ((ht g hg).2 _ _ cs hcs leaf hleaf d
          (List.mem_append_left _ (GraphSource.mem_of_mem_kept hd)))
      unfold useSubst
      split
      · exact hθ m
      · rfl
  | normal c => exact passes_cons.mpr ⟨hf.passes hctx hdata htab, passes_nil⟩

end Pieces

/-- **Every piece keeps the invariant**, on a registry whose rules pass the test, with graph
sources whose cases do, where the data the steps supply do. -/
theorem shape_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hrules : RulesPass P registry) (hdata : DataPass P)
    (htab : TablesPass P registry) (ht : (shapeInv P).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (shapeInv P) :=
  fun _ _ _ _ hf hctx _ _ => Piece.passes_denote hrules hdata htab ht hf hctx

/-- **The rewrite of the whole context keeps the invariant**: a definition of the context passes
the test. -/
theorem shape_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (shapeInv P).Rewrites registry where
  substitute {ctx x t X} hf h := by
    have ht : t.passes P = true := by
      rcases hf.2 with ⟨hm, -⟩ | ⟨hm, -⟩
      · exact (eqTerm_passes h hm).2
      · rcases hm with hm | hm
        · exact (ctxEqPairs_passes registry.theory h _ hm).2
        · exact (ctxEqPairs_passes registry.theory h _ hm).1
    refine passes_append.mpr ⟨?_, passes_map fun c hc =>
      Constraint.passes_substitute _ ht c (h c hc)⟩
    rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact passes_nil
    · exact passes_cons.mpr ⟨by
        simp only [Constraint.passes_eqTerm, Bool.and_eq_true]; exact ⟨rfl, ht⟩, passes_nil⟩
  renameSlot {ctx s t} _ h := passes_map fun c hc => by
    have h₀ : c.passes P = true := h c hc
    cases c with
    | formula φ =>
        rcases slotMap_formula_cases s t φ with h' | ⟨-, h'⟩ <;> rw [h']
        · exact h₀
        · exact NNFFormula.passes_subst φ (slotTo s t) (fun _ => rfl) h₀
    | node u n => rw [slotMap_node]; exact h₀
    | edge u k v l => rw [slotMap_edge]; exact h₀
    | chain u k v l => rw [slotMap_chain]; exact h₀
    | termCondition d => rw [slotMap_termCondition]; exact h₀
    | irreducible p => rw [slotMap_irreducible]; exact h₀
    | irreducibleAC p => rw [slotMap_irreducibleAC]; exact h₀
    | last u => rw [slotMap_last]; rfl
    | solved φ =>
        rw [slotMap_solved]
        unfold renameSlotFormula
        split
        · exact NNFFormula.passes_subst φ (slotTo s t) (fun _ => rfl) h₀
        · exact h₀
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-! ## The tests of the scope

The scope's checks of a seed and of a registry are the core tests (`Ctx.constructorOnlyB`,
`Ctx.wellFormedB`, `Ctx.unprimedNamesB`, and the registry's): they give the theorem its
hypotheses at the scope's tests.  Its conclusion gives back the core tests of no destructor and of
arities, which the semantics reads. -/

section Scope

theorem _root_.Tamalean.Spec.GTermPattern.passes_scope (p : Sig.GTermPattern) :
    p.passes ShapeTest.scope =
      (p.constructorOnly && (p.wellFormed && p.passes (.concrete GTerm.unprimed))) := by
  simp only [ShapeTest.scope, GTermPattern.passes_inf, GTermPattern.passes_noDestructor,
    GTermPattern.passes_wellFormed]

theorem _root_.Tamalean.Spec.GTermPattern.constructorOnly_of_scope {p : Sig.GTermPattern}
    (h : p.passes ShapeTest.scope = true) : p.constructorOnly = true := by
  rw [GTermPattern.passes_scope, Bool.and_eq_true] at h
  exact h.1

theorem _root_.Tamalean.Spec.GTermPattern.wellFormed_of_scope {p : Sig.GTermPattern}
    (h : p.passes ShapeTest.scope = true) : p.wellFormed = true := by
  rw [GTermPattern.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.2.1

theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.passes_scope (c : Constraint Sig) :
    c.passes ShapeTest.scope = (c.constructorOnly &&
      (c.wellFormed && c.passes (.concrete GTerm.unprimed))) := by
  simp only [ShapeTest.scope, Constraint.passes_inf, Constraint.passes_noDestructor,
    Constraint.passes_wellFormed]

theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.constructorOnly_of_scope
    {c : Constraint Sig} (h : c.passes ShapeTest.scope = true) : c.constructorOnly = true := by
  rw [Constraint.passes_scope, Bool.and_eq_true] at h
  exact h.1

theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.wellFormed_of_scope
    {c : Constraint Sig} (h : c.passes ShapeTest.scope = true) : c.wellFormed = true := by
  rw [Constraint.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at h
  exact h.2.1

/-- **Every application of a context that passes the scope's tests is at its arity.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.wellFormed {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : ∀ c ∈ X, c.wellFormed = true :=
  fun c hc => Constraint.wellFormed_of_scope (h c hc)

/-- **A context that passes the scope's tests passes the test of destructors.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.noDestructor {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : Passes .noDestructor X := fun c hc =>
  (Constraint.passes_noDestructor c).trans (Constraint.constructorOnly_of_scope (h c hc))

/-- **The resolution of a pattern without destructors, in a context that passes the scope's
tests, applies none**: the context's definitions apply none. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.resolveN_constructorOnly (T : GTheory Sig)
    {ctx : Ctx Sig} (h : Passes ShapeTest.scope ctx) (n : Nat) {p : Sig.GTermPattern}
    (hp : p.constructorOnly = true) :
    (Checker.resolveN (ctxDefs T ctx) n p).constructorOnly = true := by
  have := h.noDestructor.resolveN T n (p := p) ((GTermPattern.passes_noDestructor p).trans hp)
  rwa [GTermPattern.passes_noDestructor] at this

/-- **An application that passes the scope's tests is at its symbol's arity.** -/
theorem _root_.Tamalean.Spec.GTermPattern.length_of_scope {f : Sig.FunSym}
    {xs : List Sig.GTermPattern} (h : (GTermPattern.func f xs).passes ShapeTest.scope = true) :
    xs.length = Sig.funArity f := by
  have := GTermPattern.wellFormed_of_scope h
  simp only [GTermPattern.wellFormed_func, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

/-- **A context that passes the scope's tests passes the test of arities.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.wellFormedTest {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : Passes .wellFormed X := fun c hc =>
  (Constraint.passes_wellFormed c).trans (Constraint.wellFormed_of_scope (h c hc))

/-- **The resolution of a well-formed pattern, in a context that passes the scope's tests, is
well formed**: the context's definitions are. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.resolveN_wellFormed (T : GTheory Sig)
    {ctx : Ctx Sig} (h : Passes ShapeTest.scope ctx) (n : Nat) {p : Sig.GTermPattern}
    (hp : p.wellFormed = true) : (Checker.resolveN (ctxDefs T ctx) n p).wellFormed = true := by
  have := h.wellFormedTest.resolveN T n (p := p) ((GTermPattern.passes_wellFormed p).trans hp)
  rwa [GTermPattern.passes_wellFormed] at this

/-- **No public name of a context that passes the scope's tests has a prime**, as the test of
the leaves `GTerm.unprimed` reads them. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.unprimed {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : Passes (.concrete GTerm.unprimed) X := fun c hc => by
  have := h c hc
  rw [Constraint.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at this
  exact this.2.2

variable {test : Sig.GTerm → Bool}

/-- **A formula passes a test of its leaves exactly where its term patterns do**
(`SolvedForm.formulaArgs`), the patterns the scope's check of names reads. -/
theorem NNFFormula.passes_concrete :
    ∀ φ : NNFFormula Sig, φ.passes (.concrete test) =
      (SolvedForm.formulaArgs φ).all (GTermPattern.passes (.concrete test))
  | .tt | .ff => rfl
  | .atom _ (.action A _) => by
      cases A <;> simp [NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
        SolvedForm.formulaArgs, SolvedForm.actionArgs]
  | .atom _ (.mEq a b) => by
      simp [NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes, SolvedForm.formulaArgs]
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.passes, SolvedForm.formulaArgs, List.all_append,
        NNFFormula.passes_concrete a, NNFFormula.passes_concrete b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [NNFFormula.passes, SolvedForm.formulaArgs, NNFFormula.passes_concrete b]

theorem factArgs_passes_concrete {F : GFactPattern Sig} :
    (SolvedForm.factArgs F).all (GTermPattern.passes (.concrete test)) =
      F.passes (.concrete test) := by
  cases F <;> simp [SolvedForm.factArgs]

theorem actionArgs_passes_concrete {A : GActionPattern Sig} :
    (SolvedForm.actionArgs A).all (GTermPattern.passes (.concrete test)) =
      A.passes (.concrete test) := by
  cases A <;> simp [SolvedForm.actionArgs]

/-- **The patterns of a constraint the scope's check of names reads pass a test of the leaves**
where the constraint does (`SolvedForm.constraintArgs`). -/
theorem constraintArgs_passes_concrete {c : Constraint Sig}
    (h : c.passes (.concrete test) = true) :
    ∀ p ∈ SolvedForm.constraintArgs c, p.passes (.concrete test) = true := by
  intro p hp
  cases c with
  | formula φ | solved φ =>
      have h' := (NNFFormula.passes_concrete φ).symm.trans h
      exact List.all_eq_true.mp h' p hp
  | termCondition cond =>
      cases cond <;>
        (simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp; subst hp; exact h)
  | node _ n =>
      simp only [SolvedForm.constraintArgs, List.mem_map] at hp
      obtain ⟨m, -, rfl⟩ := hp
      exact Node.σ_passes h m
  | irreducible q | irreducibleAC q =>
      simp only [SolvedForm.constraintArgs, List.mem_singleton] at hp
      subst hp; exact h
  | edge _ _ _ _ | chain _ _ _ _ | last _ => simp [SolvedForm.constraintArgs] at hp

/-- **No public name of a context that passes the scope's tests has a prime**: it passes the
scope's check of names (`Ctx.unprimedNamesB`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.unprimedNamesB {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : X.unprimedNamesB = true := by
  unfold Ctx.unprimedNamesB
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp hp
  have hcs := h c hc
  rw [Constraint.passes_scope, Bool.and_eq_true, Bool.and_eq_true] at hcs
  exact constraintArgs_passes_concrete hcs.2.2 p hp

/-- **A context without nodes, edges and chains that passes the scope's checks passes its
tests**, as the scope asks of a seed and of a source table's goal (`Ctx.withoutGraphB`,
`Ctx.constructorOnlyB`, `Ctx.wellFormedB`, `Ctx.unprimedNamesB`). -/
theorem passes_scope_of_checks {X : Ctx Sig} (hf : X.withoutGraphB = true)
    (hc : X.constructorOnlyB = true) (hw : X.wellFormedB = true)
    (hn : X.unprimedNamesB = true) : Passes ShapeTest.scope X := by
  intro c hcX
  rw [Constraint.passes_scope, List.all_eq_true.mp hc c hcX, List.all_eq_true.mp hw c hcX,
    Bool.true_and, Bool.true_and]
  have hcf := List.all_eq_true.mp hf c hcX
  unfold Ctx.unprimedNamesB at hn
  have hp := fun p hp => List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨c, hcX, hp⟩)
  cases c with
  | formula φ | solved φ =>
      show φ.passes _ = true
      rw [NNFFormula.passes_concrete]
      exact List.all_eq_true.mpr hp
  | termCondition d =>
      cases d <;> simpa [Constraint.passes, GTermCondition.passes, SolvedForm.constraintArgs]
        using hp
  | last _ => rfl
  | irreducible p | irreducibleAC p =>
      simpa [Constraint.passes, SolvedForm.constraintArgs] using hp
  | _ => simp [Constraint.withoutGraph] at hcf

/-- **Every rule of a registry of the scope passes its tests**: its facts, actions and side
conditions apply no destructor (`GRuleRegistry.constructorOnlyB`,
`GRuleRegistry.sidesConstructorOnlyB`); it is at its arities by its validity; no public name of
its facts and actions has a prime (`GRuleRegistry.unprimedNamesB`), and its side conditions are
sort conditions on variables (`GRuleRegistry.sidesOnVariablesB`). -/
theorem rulesPass_scope {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hc : registry.constructorOnlyB = true ∧ registry.sidesConstructorOnlyB = true)
    (hn : registry.unprimedNamesB = true) (hs : registry.sidesOnVariablesB = true) :
    RulesPass ShapeTest.scope registry := by
  intro lr hlr
  simp only [ShapeTest.scope, GProtocolRule.passes_inf, GProtocolRule.passes_noDestructor,
    GLawfulProtocolRule.passes_wellFormed, Bool.true_and, Bool.and_eq_true]
  refine ⟨⟨List.all_eq_true.mp hc.1 lr hlr, List.all_eq_true.mp hc.2 lr hlr⟩, ?_⟩
  unfold GRuleRegistry.unprimedNamesB at hn
  have hargs : ∀ p ∈ SolvedForm.ruleArgs lr, p.passes (.concrete GTerm.unprimed) = true :=
    fun p hp => List.all_eq_true.mp hn p (List.mem_flatMap.mpr ⟨lr, hlr, hp⟩)
  simp only [SolvedForm.ruleArgs, List.mem_append, List.mem_flatMap] at hargs
  refine GProtocolRule.passes_iff.mpr ⟨fun F hF => ?_, fun A hA => ?_, fun F hF => ?_,
    fun c hc' => ?_⟩
  · rw [← factArgs_passes_concrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inl ⟨F, hF, hp⟩))
  · rw [← actionArgs_passes_concrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inl (.inr ⟨A, hA, hp⟩))
  · rw [← factArgs_passes_concrete]
    exact List.all_eq_true.mpr fun p hp => hargs p (.inr ⟨F, hF, hp⟩)
  · have : c.onVariable = true := by
      simp only [GRuleRegistry.sidesOnVariablesB, List.all_eq_true] at hs
      exact hs lr hlr c hc'
    cases c with
    | isFresh t | isConst t =>
        cases t with
        | metaVar _ => rfl
        | fresh _ | const _ | func _ _ => simp [GTermCondition.onVariable] at this

end Scope

/-- **Every replacement keeps the invariant**: what it puts in front passes the tests where the
context does (`ReplaceFits.shape`). -/
theorem shape_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (shapeInv ShapeTest.scope).Replaces registry := ⟨fun hf h c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · exact hf.shape h c hc
  · exact h c (List.mem_filter.mp hc).1⟩

/-- **The marking of a construction node keeps the invariant**: its condition passes the tests
where the context does (`constructionNormalAt?_passes`). -/
theorem shape_marks (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (shapeInv ShapeTest.scope).Marks registry :=
  ⟨fun _ hd hI => constructionNormalAt?_passes (registry := registry) (fun c hc => hI c hc) hd⟩

end Tamalean.Metatheory.Refutation.Search
