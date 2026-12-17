module

public import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Metatheory.Normalized.Origination
public import Tamalean.Metatheory.Theory.DestructorLayerSound
import Tamalean.Metatheory.Theory.ACComposable
public import Tamalean.Metatheory.Normalized.Semantics

/-!
# Destructor-freeness: the proofs

The laws of destructor-free terms and traces that the destructor carriers discharge (the
`constructorOnly` subterm lemma, the replacement law, and its derivation from argument-wise
normalization at constructors).  The
regression example of a carrier that lacks them is `CollapseCounterexample.lean`.  The code they
are about is in `DestructorFree.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

-- ============================================================================
-- §0  Destructor-freeness of ground terms
-- ============================================================================

@[simp] theorem GTerm.constructorOnlyList_eq (ts : List (GTerm TSig)) :
    GTerm.constructorOnlyList ts = ts.all GTerm.constructorOnly := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.constructorOnlyList]

@[simp] theorem GTerm.constructorOnly_fresh (n : Nat) :
    (GTerm.fresh (TSig := TSig) (V := Empty) n).constructorOnly = true := rfl

@[simp] theorem GTerm.constructorOnly_const (s : String) :
    (GTerm.const (TSig := TSig) (V := Empty) s).constructorOnly = true := rfl

@[simp] theorem GTerm.constructorOnly_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).constructorOnly
      = (!TSig.isDestructor f && args.all GTerm.constructorOnly) := by
  rw [show (GTerm.func f args).constructorOnly
        = (!TSig.isDestructor f && GTerm.constructorOnlyList args) from rfl,
      GTerm.constructorOnlyList_eq]

/-- **Destructor-freeness.**  A ground term is *destructor-free* when no destructor symbol
occurs anywhere in it. -/
@[expose] def GTerm.DestructorFree (t : GTerm TSig) : Prop := t.constructorOnly = true

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

instance (t : GTerm TSig) : Decidable t.DestructorFree :=
  inferInstanceAs (Decidable (t.constructorOnly = true))

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

@[simp] theorem GTerm.destructorFree_fresh (n : Nat) :
    (GTerm.fresh (TSig := TSig) (V := Empty) n).DestructorFree := rfl

@[simp] theorem GTerm.destructorFree_const (s : String) :
    (GTerm.const (TSig := TSig) (V := Empty) s).DestructorFree := rfl

theorem GTerm.DestructorFree.of_isFresh {t : GTerm TSig} (h : t.IsFresh) : t.DestructorFree := by
  cases t with
  | metaVar e => exact e.elim
  | fresh n => rfl
  | const s => exact absurd h (by simp [GTerm.IsFresh])
  | func f args => exact absurd h (by simp [GTerm.IsFresh])

theorem GTerm.DestructorFree.of_isConst {t : GTerm TSig} (h : t.IsConst) : t.DestructorFree := by
  cases t with
  | metaVar e => exact e.elim
  | fresh n => exact absurd h (by simp [GTerm.IsConst])
  | const s => rfl
  | func f args => exact absurd h (by simp [GTerm.IsConst])

/-- **The `constructorOnly` subterm lemma** (the `DestructorConservative.destrFree_of_subterm`
of this predicate): destructor-freeness is inherited by subterms. -/
theorem GTerm.DestructorFree.of_subterm {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (ht : t.DestructorFree) : u.DestructorFree := by
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      refine ih ?_
      rw [GTerm.DestructorFree, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true] at ht
      exact ht.2 a ha

@[simp] theorem GFact.terms_mapTerms (nrm : Sig.GTerm → Sig.GTerm) (f : GFact Sig) :
    (f.mapTerms nrm).terms = f.terms.map nrm := by cases f <;> rfl

@[simp] theorem GAction.terms_mapTerms (nrm : Sig.GTerm → Sig.GTerm) (a : GAction Sig) :
    (a.mapTerms nrm).terms = a.terms.map nrm := by cases a <;> rfl

@[simp] theorem GFactPattern.terms_eval (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    (F.eval tv).terms = F.termArgs.map (·.eval tv) := by cases F <;> rfl

@[simp] theorem GActionPattern.terms_eval (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    (A.eval tv).terms = A.termArgs.map (·.eval tv) := by cases A <;> rfl

theorem GFactPattern.metas_eq_termArgs (F : GFactPattern Sig) :
    F.metas = F.termArgs.flatMap GTerm.metas := by
  cases F <;> simp [GFactPattern.termArgs]

theorem GActionPattern.metas_eq_termArgs (A : GActionPattern Sig) :
    A.metas = A.termArgs.flatMap GTerm.metas := by
  cases A <;> simp [GActionPattern.termArgs]

theorem GFactPattern.constructorOnly_eq_termArgs (F : GFactPattern Sig) :
    F.constructorOnly = F.termArgs.all GTerm.constructorOnly := by
  cases F <;> simp [GFactPattern.termArgs]

theorem GActionPattern.constructorOnly_eq_termArgs (A : GActionPattern Sig) :
    A.constructorOnly = A.termArgs.all GTerm.constructorOnly := by
  cases A <;> simp [GActionPattern.termArgs]

-- ============================================================================
-- §2  Destructor-freeness travels between a pattern instance and its valuation
-- ============================================================================

theorem GTermPattern.destructorFree_eval {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, p.constructorOnly = true →
      (∀ m ∈ p.metas, (tv m).DestructorFree) → (p.eval tv).DestructorFree := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _ h; exact h m (by simp)
  | fresh _ | const _ => intro hc _; exact hc
  | func f args ih =>
      intro hc hm
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hc
      simp only [GTermPattern.eval_func, GTerm.DestructorFree, GTerm.constructorOnly_func,
        Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨hc.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (hc.2 q hq) fun m hmq =>
        hm m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hmq⟩)

/-- A metavariable's value is a subterm of any instance of a pattern that mentions it.
(The same statement as `Tamalean.Metatheory.eval_subterm_of_mem_metas` in `DestructorMatch.lean`,
reproved here so this file stands alone.) -/
theorem GTermPattern.eval_subterm_of_mem_meta (tv : TermValuation TSig) :
    ∀ {p : GTermPattern TSig} {m : TermMetaId}, m ∈ p.metas → (tv m).IsSubterm (p.eval tv)
  | .metaVar y, m, hm => by
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm; exact .refl _
  | .fresh _, m, hm | .const _, m, hm => by simp at hm
  | .func f ps, m, hm => by
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨p, hp, hm⟩ := hm
      simp only [GTermPattern.eval_func]
      exact .func (List.mem_map_of_mem hp) (eval_subterm_of_mem_meta tv hm)

-- ============================================================================
-- §3  Destructor-freeness of facts, actions, states
-- ============================================================================

@[expose] def GFact.DestructorFree (f : GFact Sig) : Prop := ∀ t ∈ f.terms, t.DestructorFree

@[expose] def GAction.DestructorFree (a : GAction Sig) : Prop := ∀ t ∈ a.terms, t.DestructorFree

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

@[expose] def GState.DestructorFree (s : GState Sig) : Prop := ∀ f ∈ s, f.DestructorFree

@[simp] theorem initialState_destructorFree : (initialState : GState Sig).DestructorFree := by
  intro f hf; simp at hf

-- ============================================================================
-- §4  What the equational theory has to respect
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- Normalization never *creates* a destructor occurrence. -/
@[expose] def GTheory.PreservesDestructorFree (T : GTheory Sig) : Prop :=
  ∀ t : Sig.GTerm, t.DestructorFree → (T.normTerm t).DestructorFree

/-- **The replacement law.**  Normalization may erase a destructor — that is what a
destructor equation is *for* — but it must not erase one that a metavariable of a
**constructor-built** pattern still carries in its own normal form.

Two readings of why this is the honest weakening:

* it only ever looks at instances of `constructorOnly` patterns, which is all a valid
  rule can have as a premise, and
* it only asks for destructor-freeness of `normTerm (ρ m)`, not of `ρ m`: the valuation
  itself may well be a stuck term whose normal form is clean. -/
@[expose] def GTheory.ReflectsDestructorFreeAtMetas (T : GTheory Sig) : Prop :=
  ∀ p : Sig.GTermPattern, p.constructorOnly = true → ∀ ρ : Sig.TermValuation,
    (T.normTerm (p.eval ρ)).DestructorFree →
      ∀ m ∈ p.metas, (T.normTerm (ρ m)).DestructorFree

/-- **The law a destructor carrier discharges.**  Normalization is argument-wise at every
symbol that is not declared a destructor.  A destructor equation has a destructor head, so
folding one in does not disturb this; an AC or unit builtin at a constructor symbol does,
which is exactly the case the invariant genuinely fails in (see §9). -/
@[expose] def GTheory.NormArgwiseOnConstructors (T : GTheory Sig) : Prop :=
  ∀ f : Sig.FunSym, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
    T.normTerm (.func f args) = .func f (args.map T.normTerm)

theorem GTheory.reflectsAtMetas_of_argwise (T : GTheory Sig)
    (hargw : T.NormArgwiseOnConstructors) : T.ReflectsDestructorFreeAtMetas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' =>
      intro _ ρ hdf m hm
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm; exact hdf
  | fresh _ | const _ => intro _ _ _ m hm; simp at hm
  | func f args ih =>
      intro hco ρ hdf m hm
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
        Bool.not_true, List.all_eq_true] at hco
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      refine ih q hq (hco.2 q hq) ρ ?_ m hmq
      rw [GTermPattern.eval_func, hargw f hco.1, GTerm.DestructorFree,
        GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hdf
      exact hdf.2 _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)

theorem GTheory.free_preservesDestructorFree : (GTheory.free Sig).PreservesDestructorFree :=
  fun _ h => h

/-- **Normalization is structural at constructors.**  It fixes the two kinds of atom and
descends argument-wise through every symbol that is not declared a destructor.

This single law implies *both* remaining theory-side hypotheses of the invariant, and a
carrier built from a certified `RTheory` already proves it — it is that theory's own
`GTermPattern.GatedShape` (§11). -/
structure GTheory.ConstructorStructural (T : GTheory Sig) : Prop where
  fresh : ∀ n, T.normTerm (.fresh n) = .fresh n
  const : ∀ s, T.normTerm (.const s) = .const s
  argwise : T.NormArgwiseOnConstructors

/-- Structural normalization never *creates* a destructor occurrence. -/
theorem GTheory.ConstructorStructural.preservesDestructorFree {T : GTheory Sig}
    (h : T.ConstructorStructural) : T.PreservesDestructorFree := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; rw [GTerm.DestructorFree, h.fresh]; rfl
  | const s => intro _; rw [GTerm.DestructorFree, h.const]; rfl
  | func f args ih =>
      intro ht
      rw [GTerm.DestructorFree, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true] at ht
      obtain ⟨hf, hargs⟩ := ht
      have hf' : Sig.isDestructor f = false := by simpa using hf
      rw [h.argwise f hf', GTerm.DestructorFree, GTerm.constructorOnly_func, Bool.and_eq_true,
        List.all_eq_true]
      refine ⟨hf, fun b hb => ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact ih a ha (hargs a ha)

/-- …and never hides one behind a constructor context. -/
theorem GTheory.ConstructorStructural.reflectsAtMetas {T : GTheory Sig}
    (h : T.ConstructorStructural) : T.ReflectsDestructorFreeAtMetas :=
  GTheory.reflectsAtMetas_of_argwise _ h.argwise

theorem GTheory.free_normArgwise : (GTheory.free Sig).NormArgwiseOnConstructors := by
  intro f _ args
  have h : (GTheory.free Sig).normTerm = id := rfl
  rw [h, List.map_id]
  rfl

theorem GTheory.free_constructorStructural : (GTheory.free Sig).ConstructorStructural where
  fresh := fun _ => rfl
  const := fun _ => rfl
  argwise := GTheory.free_normArgwise

theorem GTheory.free_reflectsAtMetas : (GTheory.free Sig).ReflectsDestructorFreeAtMetas :=
  GTheory.reflectsAtMetas_of_argwise _ GTheory.free_normArgwise

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

-- ============================================================================
-- §5  The WLOG lemma: normalizing the valuation first changes nothing
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **Normalizing the valuation first does not change the normalized instance.**
This is where `normTerm_idempotent` and `normFunc_congr` are consumed, and it is what
lets the whole argument run on `fun id => T.normTerm (ρ id)` instead of on `ρ`. -/
theorem GTermPattern.evalT_normalize_valuation (T : GTheory Sig) (p : Sig.GTermPattern)
    (ρ : Sig.TermValuation) :
    T.normTerm (p.eval ρ) = T.normTerm (p.eval (fun id => T.normTerm (ρ id))) := by
  induction p using GTermPattern.inductionOn with
  | metaVar m => exact (T.normTerm_idempotent (ρ m)).symm
  | fresh _ | const _ => rfl
  | func f args ih =>
      simp only [GTermPattern.eval_func]
      refine T.normFunc_congr f _ _ ?_
      simp only [List.map_map]
      exact List.map_congr_left fun q hq => ih q hq

/-- The same for a whole fact pattern. -/
theorem GFactPattern.evalT_normalize_valuation (T : GTheory Sig) (F : GFactPattern Sig)
    (ρ : Sig.TermValuation) :
    F.evalT T ρ = F.evalT T (fun id => T.normTerm (ρ id)) := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p | K p =>
      simp only [GFact.eval, GFact.mapTerms]
      exact congrArg _ (GTermPattern.evalT_normalize_valuation T p ρ)
  | ProtoFact s args =>
      simp only [GFact.eval, GFact.mapTerms, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ =>
        GTermPattern.evalT_normalize_valuation T p ρ)

/-- …and for a whole action pattern. -/
theorem GActionPattern.evalT_normalize_valuation (T : GTheory Sig) (A : GActionPattern Sig)
    (ρ : Sig.TermValuation) :
    A.evalT T ρ = A.evalT T (fun id => T.normTerm (ρ id)) := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GAction.eval, GAction.mapTerms]
      exact congrArg _ (GTermPattern.evalT_normalize_valuation T p ρ)
  | ProtoAction a args =>
      simp only [GAction.eval, GAction.mapTerms, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ =>
        GTermPattern.evalT_normalize_valuation T p ρ)

-- ============================================================================
-- §6  Variable origination
-- ============================================================================

namespace GProtocolRule

theorem mem_pinnedMetas {rule : GProtocolRule Sig} {m : TermMetaId}
    (h : m ∈ rule.pinnedMetas) :
    (GTermCondition.isFresh (.metaVar m) ∈ rule.sideConditions) ∨
      (GTermCondition.isConst (.metaVar m) ∈ rule.sideConditions) := by
  rw [pinnedMetas, List.mem_filterMap] at h
  obtain ⟨c, hc, hsome⟩ := h
  match c with
  | .isFresh (.metaVar m') => simp only [Option.some.injEq] at hsome; subst hsome; exact Or.inl hc
  | .isConst (.metaVar m') => simp only [Option.some.injEq] at hsome; subst hsome; exact Or.inr hc
  | .isFresh (.fresh _) | .isFresh (.const _) | .isFresh (.func _ _)
  | .isConst (.fresh _) | .isConst (.const _) | .isConst (.func _ _) => simp at hsome

theorem grounded_apply {rule : GProtocolRule Sig} (h : rule.grounded = true)
    {m : TermMetaId} (hm : m ∈ rule.outputMetas) :
    m ∈ rule.premiseMetas ∨ m ∈ rule.pinnedMetas := by
  rw [GProtocolRule.grounded, List.all_eq_true] at h
  exact of_decide_eq_true (h m hm)

end GProtocolRule

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **The registry discipline the trace invariants rest on**: every rule is variable-originating
(`GProtocolRule.grounded`), and every rule is constructor-only (`GRuleRegistry.ConstructorOnly`).
Rule validity does not give the second (`GProtocolRule.valid`): the specification has no
destructors, so it is part of this check: a registry whose attacker applies a destructor symbol
is no grounded registry, and its traces need not be destructor-free.  Decidable; `groundedB` is
the check the checker's gates evaluate. -/
@[expose] def GRuleRegistry.Grounded (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Prop :=
  (∀ lawfulRule ∈ registry.rules, lawfulRule.rule.grounded = true) ∧ registry.ConstructorOnly

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

instance (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Decidable registry.Grounded :=
  inferInstanceAs (Decidable ((∀ lr ∈ registry.rules, lr.rule.grounded = true) ∧
    registry.ConstructorOnly))

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- A rule of a grounded registry is variable-originating. -/
theorem GRuleRegistry.Grounded.rule {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (h : registry.Grounded)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) : lr.rule.grounded = true :=
  h.1 lr hlr

/-- A grounded registry is constructor-only. -/
theorem GRuleRegistry.Grounded.constructorOnly {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (h : registry.Grounded) : registry.ConstructorOnly :=
  h.2

/-- A rule of a grounded registry is constructor-only. -/
theorem GRuleRegistry.Grounded.ruleConstructorOnly {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (h : registry.Grounded) {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules) :
    lr.rule.constructorOnly = true :=
  h.2 lr hlr

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

-- ============================================================================
-- §7  One step, with the valuation normalized
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

theorem GFactPattern.terms_evalT (T : GTheory Sig) (F : GFactPattern Sig)
    (tv : Sig.TermValuation) :
    (F.evalT T tv).terms = F.termArgs.map (fun q => T.normTerm (q.eval tv)) := by
  rw [GFactPattern.evalT, T.normFact_eq, GFact.terms_mapTerms, GFactPattern.terms_eval,
    List.map_map]
  rfl

theorem GActionPattern.terms_evalT (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) :
    (A.evalT T tv).terms = A.termArgs.map (fun q => T.normTerm (q.eval tv)) := by
  rw [GActionPattern.evalT, T.normAction_eq, GAction.terms_mapTerms, GActionPattern.terms_eval,
    List.map_map]
  rfl

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- **The step lemma, on the normalized valuation.**  The valuation itself need not be
destructor-free: `ρ m = sdec(senc(a,k),k)` is a perfectly good valuation under a destructor
equation.  What the conclusion needs, by the WLOG lemma, is destructor-freeness of
`normTerm (ρ m)`. -/
theorem GStep.normValuation_destructorFree {ra : GStep Sig}
    (hrefl : ra.theory.ReflectsDestructorFreeAtMetas)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree)
    {m : TermMetaId}
    (hm : m ∈ ra.lawfulRule.rule.premiseMetas ∨ m ∈ ra.lawfulRule.rule.pinnedMetas) :
    (ra.theory.normTerm (ra.valuation m)).DestructorFree := by
  rcases hm with hm | hm
  · rw [GProtocolRule.premiseMetas, List.mem_flatMap] at hm
    obtain ⟨F, hF, hmF⟩ := hm
    have hfact : (F.evalT ra.theory ra.valuation).DestructorFree :=
      hprem _ (GStep.mem_premise.mpr ⟨F, hF, rfl⟩)
    have hFco : F.constructorOnly = true := by
      simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
      exact hco.1.1 F hF
    rw [GFactPattern.metas_eq_termArgs, List.mem_flatMap] at hmF
    obtain ⟨q, hq, hmq⟩ := hmF
    have hqco : q.constructorOnly = true := by
      rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hFco
      exact hFco q hq
    refine hrefl q hqco ra.valuation ?_ m hmq
    refine hfact _ ?_
    rw [GFactPattern.terms_evalT]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · -- a pinned meta: the side condition is checked on the *normalized* value already
    rcases GProtocolRule.mem_pinnedMetas hm with hc | hc
    · exact GTerm.DestructorFree.of_isFresh (hside _ hc)
    · exact GTerm.DestructorFree.of_isConst (hside _ hc)

theorem GStep.conclusion_destructorFree {ra : GStep Sig}
    (hpres : ra.theory.PreservesDestructorFree)
    (hrefl : ra.theory.ReflectsDestructorFreeAtMetas)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree) :
    ∀ f ∈ ra.conclusion, f.DestructorFree := by
  intro f hf
  obtain ⟨C, hC, rfl⟩ := GStep.mem_conclusion.mp hf
  intro t ht
  rw [GFactPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hCco : C.constructorOnly = true := by
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.2 C hC
  rw [GTermPattern.evalT_normalize_valuation]
  refine hpres _ (GTermPattern.destructorFree_eval q ?_ ?_)
  · rw [GFactPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hCco
    exact hCco q hq
  · intro m hmq
    refine GStep.normValuation_destructorFree hrefl hco hside hprem
      (GProtocolRule.grounded_apply hgr ?_)
    rw [GProtocolRule.outputMetas, List.mem_append]
    refine Or.inl (List.mem_flatMap.mpr ⟨C, hC, ?_⟩)
    rw [GFactPattern.metas_eq_termArgs]
    exact List.mem_flatMap.mpr ⟨q, hq, hmq⟩

theorem GStep.label_destructorFree {ra : GStep Sig}
    (hpres : ra.theory.PreservesDestructorFree)
    (hrefl : ra.theory.ReflectsDestructorFreeAtMetas)
    (hco : ra.lawfulRule.rule.constructorOnly = true)
    (hgr : ra.lawfulRule.rule.grounded = true)
    (hside : ra.sideConditionsHold)
    (hprem : ∀ f ∈ ra.premise, f.DestructorFree) :
    ∀ a ∈ ra.label, a.DestructorFree := by
  intro a ha
  obtain ⟨A, hA, rfl⟩ := GStep.mem_label.mp ha
  intro t ht
  rw [GActionPattern.terms_evalT, List.mem_map] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have hAco : A.constructorOnly = true := by
    simp only [GProtocolRule.constructorOnly, Bool.and_eq_true, List.all_eq_true] at hco
    exact hco.1.2 A hA
  rw [GTermPattern.evalT_normalize_valuation]
  refine hpres _ (GTermPattern.destructorFree_eval q ?_ ?_)
  · rw [GActionPattern.constructorOnly_eq_termArgs, List.all_eq_true] at hAco
    exact hAco q hq
  · intro m hmq
    refine GStep.normValuation_destructorFree hrefl hco hside hprem
      (GProtocolRule.grounded_apply hgr ?_)
    rw [GProtocolRule.outputMetas, List.mem_append]
    refine Or.inr (List.mem_flatMap.mpr ⟨A, hA, ?_⟩)
    rw [GActionPattern.metas_eq_termArgs]
    exact List.mem_flatMap.mpr ⟨q, hq, hmq⟩

-- ============================================================================
-- §8  The invariant along a transition and along a run
-- ============================================================================

theorem GTransition.premise_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    {f : GFact Sig} (hf : f ∈ ra.premise) : f ∈ s := by
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    by_cases hp : f.isPersistent = true
    · refine GState.mem_def.mpr (Or.inr (hpers ?_))
      rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨hf, hp⟩
    · refine GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
      rw [filterLinear, Multiset.mem_filter]
      exact ⟨hf, by simpa using hp⟩

theorem GTransition.premise_destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ f ∈ ra.premise, f.DestructorFree :=
  fun f hf => hs f (h.premise_mem hf)

theorem GTransition.conclusion_destructorFree {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ f ∈ ra.conclusion, f.DestructorFree := by
  have hT : ra.theory = registry.theory := h.theory_eq
  have hmem : ra.lawfulRule ∈ registry.rules := by cases h with | mk _ _ hmem _ _ _ => exact hmem
  have hside : ra.sideConditionsHold := by cases h with | mk _ _ _ _ hside _ => exact hside
  exact GStep.conclusion_destructorFree (hT ▸ hpres) (hT ▸ hrefl)
    (hgr.ruleConstructorOnly hmem) (hgr.rule hmem) hside
    (h.premise_destructorFree hs)

theorem GTransition.label_destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ a ∈ ra.label, a.DestructorFree := by
  have hT : ra.theory = registry.theory := h.theory_eq
  have hmem : ra.lawfulRule ∈ registry.rules := by cases h with | mk _ _ hmem _ _ _ => exact hmem
  have hside : ra.sideConditionsHold := by cases h with | mk _ _ _ _ hside _ => exact hside
  exact GStep.label_destructorFree (hT ▸ hpres) (hT ▸ hrefl)
    (hgr.ruleConstructorOnly hmem) (hgr.rule hmem) hside
    (h.premise_destructorFree hs)

/-- **The invariant is preserved by every transition.** -/
theorem GTransition.destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : s'.DestructorFree := by
  have hconcl := h.conclusion_destructorFree hpres hrefl hgr hs
  cases h with
  | mk ra frame hmem htheory hside hpers =>
    intro f hf
    rcases GState.mem_def.mp hf with hlin | hper
    · rcases Multiset.mem_add.mp hlin with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl h1))))
      · exact hconcl f (Multiset.mem_filter.mp h2).1
    · rcases Finset.mem_union.mp hper with h1 | h2
      · exact hs f (GState.mem_def.mpr (Or.inr h1))
      · rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at h2
        exact hconcl f h2.1

/-- **The invariant is preserved by every run**, together with the trace labels. -/
theorem GSteps.destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s₀ s : GState Sig} {dt : GDetailedTrace Sig}
    (h : GSteps registry s₀ dt s) (h₀ : s₀.DestructorFree) :
    s.DestructorFree ∧ ∀ ra ∈ dt, ∀ a ∈ ra.label, a.DestructorFree := by
  induction h with
  | refl => exact ⟨h₀, by simp⟩
  | ext hprefix hlast ih =>
      refine ⟨hlast.destructorFree hpres hrefl hgr ih.1, ?_⟩
      intro ra' hra'
      rcases List.mem_append.mp hra' with h1 | h1
      · exact ih.2 ra' h1
      · rw [List.mem_singleton] at h1
        subst h1
        exact hlast.label_destructorFree hpres hrefl hgr ih.1

-- ============================================================================
-- §9  The headline statements
-- ============================================================================

/-- **Every term reachable in a trace is destructor-free**, from

* `hgr`  — the registry is variable-originating and constructor-only (decidable, true of every
  registry the frontend generates);
* `hpres` — the normalizer never *creates* a destructor occurrence;
* `hrefl` — the normalizer never hides a destructor occurrence **that a metavariable of a
  constructor-built pattern still carries in its own normal form**.

The third hypothesis is the reflection law weakened so that a carrier may fold in
destructor equations; it is implied by argument-wise normalization at
constructor symbols (`GTheory.reflectsAtMetas_of_argwise`), which a structural carrier has
(`GTheory.ConstructorStructural.reflectsAtMetas`). -/
theorem reachable_destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  (hpre.destructorFree hpres hrefl hgr initialState_destructorFree).1

/-- The same for the observable trace labels. -/
theorem trace_destructorFree {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  (hpre.destructorFree hpres hrefl hgr initialState_destructorFree).2

/-- **The form the migration consumes.**  *Two* hypotheses: the registry is
variable-originating and constructor-only, and its normalizer is structural at constructor
symbols — which is
exactly what a carrier built from a certified `RTheory` hands over (§11).  Nothing is
assumed about what the normalizer does at destructor symbols. -/
theorem reachable_destructorFree_of_structural {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hstr : registry.theory.ConstructorStructural) (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  reachable_destructorFree hstr.preservesDestructorFree hstr.reflectsAtMetas hgr hpre

theorem trace_destructorFree_of_structural {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hstr : registry.theory.ConstructorStructural) (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  trace_destructorFree hstr.preservesDestructorFree hstr.reflectsAtMetas hgr hpre

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- Trace-level form. -/
theorem GRuleRegistry.detailedTrace_destructorFree {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {dt : GDetailedTrace Sig} (h : registry.DetailedTraces dt) :
    (∀ ra ∈ dt, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree) ∧
    ∀ {i : Nat} {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ F ∈ s, ∀ t ∈ F.terms, t.DestructorFree := by
  obtain ⟨final, hsteps⟩ := h
  exact ⟨trace_destructorFree hpres hrefl hgr hsteps,
    fun hprefix => reachable_destructorFree hpres hrefl hgr hprefix⟩

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

-- ============================================================================
-- §10  Discharging `Grounded`: the framework's own attacker rules
-- ============================================================================

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

theorem GTermPattern.exists_of_occursInList {sub : GTermPattern TSig} :
    ∀ {ps : List (GTermPattern TSig)}, GTermPattern.occursInList sub ps = true →
      ∃ p ∈ ps, GTermPattern.occursIn sub p = true
  | [], h => by simp [GTermPattern.occursInList] at h
  | p :: ps, h => by
      rw [GTermPattern.occursInList, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ⟨p, by simp, h⟩
      · obtain ⟨q, hq, hq'⟩ := GTermPattern.exists_of_occursInList h
        exact ⟨q, by simp [hq], hq'⟩

theorem GTermPattern.metas_subset_of_occursIn {sub : GTermPattern TSig} :
    ∀ p : GTermPattern TSig, GTermPattern.occursIn sub p = true →
      ∀ m ∈ sub.metas, m ∈ p.metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar i =>
      intro h m hm
      rw [show GTermPattern.occursIn sub (.metaVar i) = decide (sub = .metaVar i) from rfl,
        decide_eq_true_eq] at h
      exact h ▸ hm
  | fresh n =>
      intro h m hm
      rw [show GTermPattern.occursIn sub (.fresh n) = decide (sub = .fresh n) from rfl,
        decide_eq_true_eq] at h
      exact h ▸ hm
  | const c =>
      intro h m hm
      rw [show GTermPattern.occursIn sub (.const c) = decide (sub = .const c) from rfl,
        decide_eq_true_eq] at h
      exact h ▸ hm
  | func f args ih =>
      intro h m hm
      rw [show GTermPattern.occursIn sub (.func f args)
            = (decide (sub = .func f args) || GTermPattern.occursInList sub args) from rfl,
        Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | h
      · exact h ▸ hm
      · obtain ⟨q, hq, hq'⟩ := GTermPattern.exists_of_occursInList h
        rw [GTermPattern.metas_func, List.mem_flatMap]
        exact ⟨q, hq, ih q hq hq' m hm⟩

theorem GTermPattern.metas_eq_nil_of_publicGround {p : GTermPattern TSig}
    (h : GRewriteRule.publicGround p = true) : p.metas = [] := by
  match p with
  | .metaVar _ => simp [GRewriteRule.publicGround] at h
  | .const _ => rfl
  | .fresh _ => simp [GRewriteRule.publicGround] at h
  | .func _ [] => rfl
  | .func _ (_ :: _) => simp [GRewriteRule.publicGround] at h

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

namespace AttackerRules
open Tamalean.Engine.AttackerRules

open Tamalean.Spec.TextbookAttacker (fr)

variable (Sig : GProtocolSignature) [Destructors Sig.toGTermSignature]

theorem fr_grounded : (fr Sig).rule.grounded = true := rfl

theorem coerce_grounded : (coerce Sig).rule.grounded = true := rfl

theorem pub_grounded : (pub Sig).rule.grounded = true := rfl

theorem genFresh_grounded : (genFresh Sig).rule.grounded = true := rfl

theorem isend_grounded : (isend Sig).rule.grounded = true := rfl

theorem irecv_grounded : (irecv Sig).rule.grounded = true := rfl

theorem kuApplyRule_grounded (f : Sig.FunSym) : (kuApplyRule Sig f).grounded = true := by
  rw [GProtocolRule.grounded, List.all_eq_true]
  intro m hm
  refine decide_eq_true (Or.inl ?_)
  -- the step's outputs are its conclusion *and* its `KU` label; both carry exactly the
  -- argument metas, so the two membership disjuncts are one and the same
  simp only [GProtocolRule.outputMetas, kuApplyRule, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, GFactPattern.metas_KU, GActionPattern.metas_KU, GTermPattern.metas_func,
    List.mem_append, or_self] at hm
  simp only [GProtocolRule.premiseMetas, kuApplyRule, List.flatMap_map, List.mem_flatMap,
    GFactPattern.metas_KU] at hm ⊢
  exact hm

theorem kdApplyRule_grounded (rule : GRewriteRule Sig.toGTermSignature)
    (hv : rule.valid = true) : (kdApplyRule Sig rule).grounded = true := by
  simp only [GRewriteRule.valid, Bool.and_eq_true] at hv
  obtain ⟨-, hsub⟩ := hv
  rw [GProtocolRule.grounded, List.all_eq_true]
  intro m hm
  refine decide_eq_true (Or.inl ?_)
  simp only [GProtocolRule.outputMetas, kdApplyRule, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, GFactPattern.metas_KD] at hm
  simp only [GProtocolRule.premiseMetas, kdApplyRule, List.flatMap_map, List.mem_flatMap,
    apply_ite GFact.metas, GFactPattern.metas_KD, GFactPattern.metas_KU, ite_self]
  rw [Bool.or_eq_true, List.any_eq_true] at hsub
  rcases hsub with ⟨a, ha, hocc⟩ | hpg
  · exact ⟨a, ha, GTermPattern.metas_subset_of_occursIn a hocc m hm⟩
  · rw [GTermPattern.metas_eq_nil_of_publicGround hpg] at hm
    simp at hm

/-- A destruction rule below the root: its rhs occurs in its carrier, a premise. -/
theorem kdRule_grounded (rule : GRewriteRule Sig.toGTermSignature) {d : Destruction Sig}
    (hd : d ∈ pathDestructions Sig rule) : (kdRule Sig rule.rhs d).grounded = true := by
  have hocc := (pathDestructions_spec Sig (Q := fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) hd).1
  rw [GProtocolRule.grounded, List.all_eq_true]
  intro m hm
  refine decide_eq_true (Or.inl ?_)
  simp only [GProtocolRule.outputMetas, kdRule, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, GFactPattern.metas_KD] at hm
  simp only [GProtocolRule.premiseMetas, kdRule, List.flatMap_cons, GFactPattern.metas_KD,
    List.mem_append]
  exact .inl (GTermPattern.metas_subset_of_occursIn _ hocc m hm)

theorem kdTheoryRule_grounded (f : Sig.FunSym) (i : Nat) :
    (kdTheoryRule Sig f i).grounded = true := by
  rw [GProtocolRule.grounded, List.all_eq_true]
  intro m hm
  refine decide_eq_true (Or.inl ?_)
  -- the conclusion `KD f(x₁,…,xₙ)` carries exactly the argument metas, and every argument is
  -- a premise (`KD` at position `i`, `KU` elsewhere)
  simp only [GProtocolRule.outputMetas, kdTheoryRule, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, GFactPattern.metas_KD, GTermPattern.metas_func] at hm
  simp only [GProtocolRule.premiseMetas, kdTheoryRule, List.flatMap_map, List.mem_flatMap,
    apply_ite GFact.metas, GFactPattern.metas_KD, GFactPattern.metas_KU,
    ite_self] at hm ⊢
  exact hm

/-- The conclusion `KD x` of a union deconstruction carries the first argument of its premise
`KD f(x, y)`. -/
theorem kdUnionRule_grounded (f : Sig.FunSym) : (kdUnionRule Sig f).grounded = true := by
  rw [GProtocolRule.grounded, List.all_eq_true]
  intro m hm
  refine decide_eq_true (Or.inl ?_)
  simp only [GProtocolRule.outputMetas, kdUnionRule, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, GFactPattern.metas_KD, GTermPattern.metas_metaVar,
    List.mem_singleton] at hm
  subst hm
  simp [GProtocolRule.premiseMetas, kdUnionRule]

/-- Every framework-generated attacker rule is variable-originating. -/
theorem defaultAttackerRules_grounded
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (thys : List Sig.FunSym := [])
    (unions : List Sig.FunSym := []) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys unions, lr.rule.grounded = true := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with (((hlr | hlr) | hlr) | hlr) | hlr
  rotate_left 3
  · obtain ⟨f, -, -, i, -, hr, -⟩ := mem_kdTheoryRules Sig hlr
    rw [hr]
    exact kdTheoryRule_grounded Sig f i
  · obtain ⟨f, -, -, -, hr, -⟩ := mem_kdUnionRules Sig hlr
    rw [hr]
    exact kdUnionRule_grounded Sig f
  · rcases hlr with h | h | h | h | h | h <;> subst h
    · exact fr_grounded Sig
    · exact coerce_grounded Sig
    · exact pub_grounded Sig
    · exact genFresh_grounded Sig
    · exact isend_grounded Sig
    · exact irecv_grounded Sig
  · rw [kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := hlr
    exact kuApplyRule_grounded Sig f
  · obtain ⟨ax, -, hlr⟩ := mem_kdApplyRules Sig hlr
    rcases mem_kdRulesOf Sig hlr with ⟨-, rfl⟩ | ⟨d, hd, hr, -⟩
    · exact kdApplyRule_grounded Sig ax.rule ax.valid
    · rw [hr]
      exact kdRule_grounded Sig ax.rule hd

end AttackerRules

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {TSig : GTermSignature} [Destructors TSig] {Sig : GProtocolSignature}
  [Destructors Sig.toGTermSignature]

/-- A registry built the standard way is grounded as soon as the protocol's own rules are
variable-originating and constructor-only (a `decide` per protocol). -/
theorem GRuleRegistry.grounded_of_default {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys unions : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys unions ++ protoRules)
    (hproto : ∀ lr ∈ protoRules, lr.rule.grounded = true)
    (hprotoCo : ∀ lr ∈ protoRules, lr.rule.constructorOnly = true) : registry.Grounded := by
  refine ⟨fun lr hlr => ?_, GRuleRegistry.constructorOnly_of_default hrules hprotoCo⟩
  rw [hrules, List.mem_append] at hlr
  rcases hlr with h | h
  · exact AttackerRules.defaultAttackerRules_grounded Sig axioms thys unions lr h
  · exact hproto lr h

end Tamalean.Engine
