import TamaleanCore.Origination
import TamaleanCore.Attacker
import TamaleanCore.DerivedSources
import TamaleanCore.DestructorLayer
import TamaleanCore.ACComposable

/-!
# L2 without `ReflectsDestructorFree`

`L2.lean` proves "every term in a reachable state is destructor-free" from three
hypotheses: `registry.Grounded`, `PreservesDestructorFree` and
`ReflectsDestructorFree`.  The third is **false** for a carrier that folds a model's
destructor equations into the normalizer: with `sdec(senc(m,k),k) = m`,
`normTerm (sdec(senc(m,k),k)) = m` is destructor-free although the argument is not.

This file reproves the invariant with `ReflectsDestructorFree` replaced by a strictly
weaker law that the destructor carrier *does* satisfy, namely
`GTheory.ReflectsDestructorFreeAtMetas`: reflection is only demanded **through a
constructor context, and only up to normalization**.
-/

namespace TamaleanCore

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

-- ============================================================================
-- §0  Destructor-freeness of ground terms      (verbatim from L2.lean)
-- ============================================================================

@[simp] theorem GTerm.constructorOnlyList_eq (ts : List (GTerm TSig)) :
    GTerm.constructorOnlyList ts = ts.all GTerm.constructorOnly := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [GTerm.constructorOnlyList, ih]

@[simp] theorem GTerm.constructorOnly_fresh (n : Nat) :
    (GTerm.fresh (TSig := TSig) n).constructorOnly = true := rfl

@[simp] theorem GTerm.constructorOnly_const (s : String) :
    (GTerm.const (TSig := TSig) s).constructorOnly = true := rfl

@[simp] theorem GTerm.constructorOnly_func (f : TSig.FunSym) (args : List (GTerm TSig)) :
    (GTerm.func f args).constructorOnly
      = (!TSig.isDestructor f && args.all GTerm.constructorOnly) := by
  rw [show (GTerm.func f args).constructorOnly
        = (!TSig.isDestructor f && GTerm.constructorOnlyList args) from rfl,
      GTerm.constructorOnlyList_eq]

/-- **The L2 predicate.**  A ground term is *destructor-free* when no destructor symbol
occurs anywhere in it. -/
def GTerm.DestructorFree (t : GTerm TSig) : Prop := t.constructorOnly = true

instance (t : GTerm TSig) : Decidable t.DestructorFree :=
  inferInstanceAs (Decidable (t.constructorOnly = true))

@[simp] theorem GTerm.destructorFree_fresh (n : Nat) :
    (GTerm.fresh (TSig := TSig) n).DestructorFree := rfl

@[simp] theorem GTerm.destructorFree_const (s : String) :
    (GTerm.const (TSig := TSig) s).DestructorFree := rfl

theorem GTerm.DestructorFree.of_isFresh {t : GTerm TSig} (h : t.IsFresh) : t.DestructorFree := by
  cases t with
  | fresh n => rfl
  | const s => exact absurd h (by simp [GTerm.IsFresh])
  | func f args => exact absurd h (by simp [GTerm.IsFresh])

theorem GTerm.DestructorFree.of_isConst {t : GTerm TSig} (h : t.IsConst) : t.DestructorFree := by
  cases t with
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

-- ============================================================================
-- §1  Term arguments of facts / actions and their patterns   (from L2.lean)
-- ============================================================================

def GFact.terms : GFact Sig → List Sig.GTerm
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

def GAction.terms : GAction Sig → List Sig.GTerm
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

def GFactPattern.termArgs : GFactPattern Sig → List Sig.GTermPattern
  | .In t | .Out t | .Fr t | .KD t | .KU t => [t]
  | .ProtoFact _ args => args

def GActionPattern.termArgs : GActionPattern Sig → List Sig.GTermPattern
  | .Fresh t | .K t | .KU t => [t]
  | .ProtoAction _ args => args

@[simp] theorem GFact.terms_mapTerms (nrm : Sig.GTerm → Sig.GTerm) (f : GFact Sig) :
    (f.mapTerms nrm).terms = f.terms.map nrm := by cases f <;> rfl

@[simp] theorem GAction.terms_mapTerms (nrm : Sig.GTerm → Sig.GTerm) (a : GAction Sig) :
    (a.mapTerms nrm).terms = a.terms.map nrm := by cases a <;> rfl

@[simp] theorem GFactPattern.terms_eval (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    (F.eval tv).terms = F.termArgs.map (·.eval tv) := by cases F <;> rfl

@[simp] theorem GActionPattern.terms_eval (A : GActionPattern Sig) (tv : Sig.TermValuation) :
    (A.eval tv).terms = A.termArgs.map (·.eval tv) := by cases A <;> rfl

theorem GFactPattern.metas_eq_termArgs (F : GFactPattern Sig) :
    F.metas = F.termArgs.flatMap GTermPattern.metas := by
  cases F <;> simp [GFactPattern.termArgs]

theorem GActionPattern.metas_eq_termArgs (A : GActionPattern Sig) :
    A.metas = A.termArgs.flatMap GTermPattern.metas := by
  cases A <;> simp [GActionPattern.termArgs]

theorem GFactPattern.constructorOnly_eq_termArgs (F : GFactPattern Sig) :
    F.constructorOnly = F.termArgs.all GTermPattern.constructorOnly := by
  cases F <;> simp [GFactPattern.termArgs]

theorem GActionPattern.constructorOnly_eq_termArgs (A : GActionPattern Sig) :
    A.constructorOnly = A.termArgs.all GTermPattern.constructorOnly := by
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
  | concrete t => intro hc _; exact hc
  | func f args ih =>
      intro hc hm
      simp only [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hc
      simp only [GTermPattern.eval_func, GTerm.DestructorFree, GTerm.constructorOnly_func,
        Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨hc.1, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (hc.2 q hq) fun m hmq =>
        hm m (by simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hmq⟩)

theorem GTermPattern.destructorFree_of_eval {tv : TermValuation TSig} :
    ∀ p : GTermPattern TSig, (p.eval tv).DestructorFree →
      ∀ m ∈ p.metas, (tv m).DestructorFree := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m' => intro h m hm; simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
                  subst hm; exact h
  | concrete t => intro _ m hm; simp at hm
  | func f args ih =>
      intro h m hm
      simp only [GTermPattern.eval_func, GTerm.DestructorFree, GTerm.constructorOnly_func,
        Bool.and_eq_true, List.all_eq_true, List.mem_map] at h
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨q, hq, hmq⟩ := hm
      exact ih q hq (h.2 _ ⟨q, hq, rfl⟩) m hmq

/-- A metavariable's value is a subterm of any instance of a pattern that mentions it.
(The same statement as `TamaleanCore.eval_subterm_of_mem_metas` in `DestructorMatch.lean`,
reproved here so this file stands alone.) -/
theorem GTermPattern.eval_subterm_of_mem_meta (tv : TermValuation TSig) :
    ∀ {p : GTermPattern TSig} {m : TermMetaId}, m ∈ p.metas → (tv m).IsSubterm (p.eval tv)
  | .metaVar y, m, hm => by
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm; exact .refl _
  | .concrete _, m, hm => by simp at hm
  | .func f ps, m, hm => by
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
      obtain ⟨p, hp, hm⟩ := hm
      simp only [GTermPattern.eval_func]
      exact .func (List.mem_map_of_mem hp) (eval_subterm_of_mem_meta tv hm)

-- ============================================================================
-- §3  Destructor-freeness of facts, actions, states        (from L2.lean)
-- ============================================================================

def GFact.DestructorFree (f : GFact Sig) : Prop := ∀ t ∈ f.terms, t.DestructorFree
def GAction.DestructorFree (a : GAction Sig) : Prop := ∀ t ∈ a.terms, t.DestructorFree
def GState.DestructorFree (s : GState Sig) : Prop := ∀ f ∈ s, f.DestructorFree

@[simp] theorem initialState_destructorFree : (initialState : GState Sig).DestructorFree := by
  intro f hf; simp at hf

-- ============================================================================
-- §4  What the equational theory has to respect
-- ============================================================================

/-- Normalization never *creates* a destructor occurrence.  (Unchanged from L2.) -/
def GTheory.PreservesDestructorFree (T : GTheory Sig) : Prop :=
  ∀ t : Sig.GTerm, t.DestructorFree → (T.normTerm t).DestructorFree

/-- Normalization never *hides* a destructor occurrence.  **This is the law L2.lean
assumed and this file discards**: it is false as soon as the carrier folds in a
destructor equation `sdec(senc(m,k),k) = m`. -/
def GTheory.ReflectsDestructorFree (T : GTheory Sig) : Prop :=
  ∀ t : Sig.GTerm, (T.normTerm t).DestructorFree → t.DestructorFree

/-- **The replacement law.**  Normalization may erase a destructor — that is what a
destructor equation is *for* — but it must not erase one that a metavariable of a
**constructor-built** pattern still carries in its own normal form.

Two readings of why this is the honest weakening:

* it only ever looks at instances of `constructorOnly` patterns, which is all a valid
  rule can have as a premise, and
* it only asks for destructor-freeness of `normTerm (ρ m)`, not of `ρ m`: the valuation
  itself may well be a stuck term whose normal form is clean. -/
def GTheory.ReflectsDestructorFreeAtMetas (T : GTheory Sig) : Prop :=
  ∀ p : Sig.GTermPattern, p.constructorOnly = true → ∀ ρ : Sig.TermValuation,
    (T.normTerm (p.eval ρ)).DestructorFree →
      ∀ m ∈ p.metas, (T.normTerm (ρ m)).DestructorFree

/-- **The old law implies the new one** — so every instance L2.lean could discharge is
still covered. -/
theorem GTheory.reflectsAtMetas_of_reflects (T : GTheory Sig)
    (hpres : T.PreservesDestructorFree) (hrefl : T.ReflectsDestructorFree) :
    T.ReflectsDestructorFreeAtMetas :=
  fun p _ _ρ h m hm => hpres _ (GTermPattern.destructorFree_of_eval p (hrefl _ h) m hm)

/-- **The law a destructor carrier discharges.**  Normalization is argument-wise at every
symbol that is not declared a destructor.  A destructor equation has a destructor head, so
folding one in does not disturb this; an AC or unit builtin at a constructor symbol does,
which is exactly the case the invariant genuinely fails in (see §9). -/
def GTheory.NormArgwiseOnConstructors (T : GTheory Sig) : Prop :=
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
  | concrete t => intro _ _ _ m hm; simp at hm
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

-- ============================================================================
-- §5  The WLOG lemma: normalizing the valuation first changes nothing
-- ============================================================================

/-- **Normalizing the valuation first does not change the normalized instance.**
This is where `normTerm_idempotent` and `normFunc_congr` are consumed, and it is what
lets the whole argument run on `fun id => T.normTerm (ρ id)` instead of on `ρ`. -/
theorem GTermPattern.evalT_normalize_valuation (T : GTheory Sig) (p : Sig.GTermPattern)
    (ρ : Sig.TermValuation) :
    T.normTerm (p.eval ρ) = T.normTerm (p.eval (fun id => T.normTerm (ρ id))) := by
  induction p using GTermPattern.inductionOn with
  | metaVar m => exact (T.normTerm_idempotent (ρ m)).symm
  | concrete t => rfl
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
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.eval, GFact.mapTerms]
      exact congrArg _ (GTermPattern.evalT_normalize_valuation T p ρ)
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map]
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
      simp only [GActionPattern.eval, GAction.mapTerms]
      exact congrArg _ (GTermPattern.evalT_normalize_valuation T p ρ)
  | ProtoAction a args =>
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map]
      exact congrArg _ (List.map_congr_left fun p _ =>
        GTermPattern.evalT_normalize_valuation T p ρ)

-- ============================================================================
-- §6  Variable origination                                  (from L2.lean)
-- ============================================================================

namespace GProtocolRule

def premiseMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.premises.flatMap GFactPattern.metas

def pinnedMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.sideConditions.filterMap fun c =>
    match c with
    | .isFresh (.metaVar m) => some m
    | .isConst (.metaVar m) => some m
    | _ => none

def outputMetas (rule : GProtocolRule Sig) : List TermMetaId :=
  rule.conclusions.flatMap GFactPattern.metas ++ rule.actions.flatMap GActionPattern.metas

/-- **Variable origination** (decidable), unchanged from `L2.lean`: every meta occurring in
a conclusion or action also occurs in a premise, or is pinned by a `~`/`$` side condition. -/
def grounded (rule : GProtocolRule Sig) : Bool :=
  rule.outputMetas.all fun m => decide (m ∈ rule.premiseMetas ∨ m ∈ rule.pinnedMetas)

theorem mem_pinnedMetas {rule : GProtocolRule Sig} {m : TermMetaId}
    (h : m ∈ rule.pinnedMetas) :
    (GTermCondition.isFresh (.metaVar m) ∈ rule.sideConditions) ∨
      (GTermCondition.isConst (.metaVar m) ∈ rule.sideConditions) := by
  rw [pinnedMetas, List.mem_filterMap] at h
  obtain ⟨c, hc, hsome⟩ := h
  match c with
  | .isFresh (.metaVar m') => simp only [Option.some.injEq] at hsome; subst hsome; exact Or.inl hc
  | .isConst (.metaVar m') => simp only [Option.some.injEq] at hsome; subst hsome; exact Or.inr hc
  | .isFresh (.concrete _) | .isFresh (.func _ _)
  | .isConst (.concrete _) | .isConst (.func _ _) => simp at hsome

theorem grounded_apply {rule : GProtocolRule Sig} (h : rule.grounded = true)
    {m : TermMetaId} (hm : m ∈ rule.outputMetas) :
    m ∈ rule.premiseMetas ∨ m ∈ rule.pinnedMetas := by
  rw [GProtocolRule.grounded, List.all_eq_true] at h
  exact of_decide_eq_true (h m hm)

end GProtocolRule

def GRuleRegistry.Grounded (registry : GRuleRegistry Sig) : Prop :=
  ∀ lawfulRule ∈ registry.rules, lawfulRule.rule.grounded = true

instance (registry : GRuleRegistry Sig) : Decidable registry.Grounded :=
  inferInstanceAs (Decidable (∀ lr ∈ registry.rules, lr.rule.grounded = true))

-- ============================================================================
-- §7  One step, with the valuation normalized
-- ============================================================================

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

/-- **The step lemma, restated on the normalized valuation.**  L2.lean proved
`(ra.valuation m).DestructorFree`, which is exactly the statement a destructor equation
falsifies (`ρ m = sdec(senc(a,k),k)` is a perfectly good valuation).  What survives — and
what the conclusion actually needs, by the WLOG lemma — is destructor-freeness of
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
-- §8  The invariant along a transition and along a run      (as in L2.lean)
-- ============================================================================

theorem GTransition.premise_mem {registry : GRuleRegistry Sig}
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

theorem GTransition.premise_destructorFree {registry : GRuleRegistry Sig}
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ f ∈ ra.premise, f.DestructorFree :=
  fun f hf => hs f (h.premise_mem hf)

theorem GTransition.conclusion_destructorFree {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ f ∈ ra.conclusion, f.DestructorFree := by
  have hT : ra.theory = registry.theory := h.theory_eq
  have hmem : ra.lawfulRule ∈ registry.rules := by cases h with | mk _ _ hmem _ _ _ => exact hmem
  have hside : ra.sideConditionsHold := by cases h with | mk _ _ _ _ hside _ => exact hside
  exact GStep.conclusion_destructorFree (hT ▸ hpres) (hT ▸ hrefl)
    (GProtocolRule.constructorOnly_of_valid ra.lawfulRule.valid) (hgr _ hmem) hside
    (h.premise_destructorFree hs)

theorem GTransition.label_destructorFree {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {s s' : GState Sig} {ra : GStep Sig} (h : GTransition registry s ra s')
    (hs : s.DestructorFree) : ∀ a ∈ ra.label, a.DestructorFree := by
  have hT : ra.theory = registry.theory := h.theory_eq
  have hmem : ra.lawfulRule ∈ registry.rules := by cases h with | mk _ _ hmem _ _ _ => exact hmem
  have hside : ra.sideConditionsHold := by cases h with | mk _ _ _ _ hside _ => exact hside
  exact GStep.label_destructorFree (hT ▸ hpres) (hT ▸ hrefl)
    (GProtocolRule.constructorOnly_of_valid ra.lawfulRule.valid) (hgr _ hmem) hside
    (h.premise_destructorFree hs)

/-- **The invariant is preserved by every transition.** -/
theorem GTransition.destructorFree {registry : GRuleRegistry Sig}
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
theorem GSteps.destructorFree {registry : GRuleRegistry Sig}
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
-- §9  L2, the headline statements — without `ReflectsDestructorFree`
-- ============================================================================

/-- **L2 — every term reachable in a trace is destructor-free**, from

* `hgr`  — the registry is variable-originating (decidable, true of every shipped rule);
* `hpres` — the normalizer never *creates* a destructor occurrence;
* `hrefl` — the normalizer never hides a destructor occurrence **that a metavariable of a
  constructor-built pattern still carries in its own normal form**.

The third hypothesis is what `L2.lean`'s `ReflectsDestructorFree` becomes once a carrier
is allowed to fold in destructor equations; it is implied by the old law
(`GTheory.reflectsAtMetas_of_reflects`) and, independently, by argument-wise
normalization at constructor symbols (`GTheory.reflectsAtMetas_of_argwise`), which is
what the destructor layer certifies (§11). -/
theorem reachable_destructorFree {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  (hpre.destructorFree hpres hrefl hgr initialState_destructorFree).1

/-- The same for the observable trace labels. -/
theorem trace_destructorFree {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFreeAtMetas)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  (hpre.destructorFree hpres hrefl hgr initialState_destructorFree).2

/-- **The form the migration consumes.**  *Two* hypotheses: the registry is
variable-originating, and its normalizer is structural at constructor symbols — which is
exactly what a carrier built from a certified `RTheory` hands over (§11).  Nothing is
assumed about what the normalizer does at destructor symbols. -/
theorem reachable_destructorFree_of_structural {registry : GRuleRegistry Sig}
    (hstr : registry.theory.ConstructorStructural) (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  reachable_destructorFree hstr.preservesDestructorFree hstr.reflectsAtMetas hgr hpre

theorem trace_destructorFree_of_structural {registry : GRuleRegistry Sig}
    (hstr : registry.theory.ConstructorStructural) (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  trace_destructorFree hstr.preservesDestructorFree hstr.reflectsAtMetas hgr hpre

/-- **Nothing L2.lean proved is lost.**  This is literally `L2.lean`'s
`reachable_destructorFree`, re-derived: its `ReflectsDestructorFree` hypothesis implies
the new one, so every model it covered is still covered. -/
theorem reachable_destructorFree_of_reflects {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFree)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  reachable_destructorFree hpres (GTheory.reflectsAtMetas_of_reflects _ hpres hrefl) hgr hpre

theorem trace_destructorFree_of_reflects {registry : GRuleRegistry Sig}
    (hpres : registry.theory.PreservesDestructorFree)
    (hrefl : registry.theory.ReflectsDestructorFree)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  trace_destructorFree hpres (GTheory.reflectsAtMetas_of_reflects _ hpres hrefl) hgr hpre

/-- Where the statement has no content: a signature that declares no destructor at all
(today's default, and what every shipped model still uses) makes `DestructorFree`
universally true — which is also why `ReflectsDestructorFree` was cheap for those models,
and why the question only becomes real once a model declares its destructors. -/
theorem GTerm.destructorFree_of_no_destructors
    (h : ∀ f : TSig.FunSym, TSig.isDestructor f = false) (t : GTerm TSig) :
    t.DestructorFree := by
  induction t using GTerm.inductionOn with
  | fresh n => rfl
  | const s => rfl
  | func f args ih =>
      rw [GTerm.DestructorFree, GTerm.constructorOnly_func, h f, Bool.not_false,
        Bool.true_and, List.all_eq_true]
      exact fun a ha => ih a ha


/-- Trace-level form. -/
theorem GRuleRegistry.detailedTrace_destructorFree {registry : GRuleRegistry Sig}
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


-- ============================================================================
-- §10  Discharging `Grounded`: the framework's own attacker rules  (from L2.lean)
-- ============================================================================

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
  | concrete t =>
      intro h m hm
      rw [show GTermPattern.occursIn sub (.concrete t) = decide (sub = .concrete t) from rfl,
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
  | .concrete (.const _) => rfl
  | .concrete (.fresh _) => simp [GRewriteRule.publicGround] at h
  | .concrete (.func _ _) => simp [GRewriteRule.publicGround] at h
  | .func _ [] => rfl
  | .func _ (_ :: _) => simp [GRewriteRule.publicGround] at h

namespace AttackerRules

variable (Sig : GProtocolSignature)

theorem fr_grounded : (fr Sig).rule.grounded = true := rfl
theorem coerce_grounded : (coerce Sig).rule.grounded = true := rfl
theorem pub_grounded : (pub Sig).rule.grounded = true := rfl
theorem genFresh_grounded : (genFresh Sig).rule.grounded = true := rfl
theorem isend_grounded : (isend Sig).rule.grounded = true := rfl
theorem irecv_grounded : (irecv Sig).rule.grounded = true := rfl
theorem iequality_grounded : (iequality Sig).rule.grounded = true := rfl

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
    apply_ite GFactPattern.metas, GFactPattern.metas_KD, GFactPattern.metas_KU, ite_self]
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
    apply_ite GFactPattern.metas, GFactPattern.metas_KD, GFactPattern.metas_KU,
    ite_self] at hm ⊢
  exact hm

/-- Every framework-generated attacker rule is variable-originating. -/
theorem defaultAttackerRules_grounded
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (thys : List Sig.FunSym := []) :
    ∀ lr ∈ defaultAttackerRules Sig axioms thys, lr.rule.grounded = true := by
  intro lr hlr
  simp only [defaultAttackerRules, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hlr
  rcases hlr with ((hlr | hlr) | hlr) | hlr
  rotate_left 3
  · obtain ⟨f, -, -, i, -, hr, -⟩ := mem_kdTheoryRules Sig hlr
    rw [hr]
    exact kdTheoryRule_grounded Sig f i
  · rcases hlr with h | h | h | h | h | h | h <;> subst h
    · exact fr_grounded Sig
    · exact coerce_grounded Sig
    · exact pub_grounded Sig
    · exact genFresh_grounded Sig
    · exact isend_grounded Sig
    · exact irecv_grounded Sig
    · exact iequality_grounded Sig
  · rw [kuApplyRules, List.mem_map] at hlr
    obtain ⟨⟨f, hf⟩, -, rfl⟩ := hlr
    exact kuApplyRule_grounded Sig f
  · obtain ⟨ax, -, hlr⟩ := mem_kdApplyRules Sig hlr
    rcases mem_kdRulesOf Sig hlr with ⟨-, rfl⟩ | ⟨d, hd, hr, -⟩
    · exact kdApplyRule_grounded Sig ax.rule ax.valid
    · rw [hr]
      exact kdRule_grounded Sig ax.rule hd

end AttackerRules

/-- A registry built the standard way is variable-originating as soon as the protocol's
own rules are (a `decide` per protocol). -/
theorem GRuleRegistry.grounded_of_default {registry : GRuleRegistry Sig}
    {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {thys : List Sig.FunSym}
    {protoRules : List (GLawfulProtocolRule Sig)}
    (hrules : registry.rules = defaultAttackerRules Sig axioms thys ++ protoRules)
    (hproto : ∀ lr ∈ protoRules, lr.rule.grounded = true) : registry.Grounded := by
  intro lr hlr
  rw [hrules, List.mem_append] at hlr
  rcases hlr with h | h
  · exact AttackerRules.defaultAttackerRules_grounded Sig axioms thys lr h
  · exact hproto lr h

-- ============================================================================
-- §11  The destructor carrier discharges `ConstructorStructural`
-- ============================================================================

/-- **A certified rewrite theory is structural wherever its opacity gate says so.**
`RTheory.gated` *is* `fresh`/`const`/`argwise`; all the model has to check is that the gate
covers every non-destructor symbol. -/
theorem GTheory.ofRTheory_constructorStructural (R : RTheory Sig.toGTermSignature)
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false → R.isOpaque f = true) :
    (GTheory.ofRTheory R).ConstructorStructural where
  fresh := R.gated.fresh
  const := R.gated.const
  argwise := fun f hf args => R.gated.argwise f (hop f hf) args

/-- **The migration target.**  Folding a model's destructor equations into a certified base
theory keeps the law, provided every non-destructor symbol is opaque for the base and
carries no destructor rule — two `decide`-able conditions per model.  Note what is *not*
assumed: nothing whatsoever about what the normalizer does at a destructor head, which is
exactly the freedom `GTheory.ReflectsDestructorFree` denied. -/
theorem GTheory.withDestructors_constructorStructural
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      R.isOpaque f = true ∧ D.ruleFor f = none) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).ConstructorStructural :=
  GTheory.ofRTheory_constructorStructural _ fun f hf => by
    obtain ⟨h1, h2⟩ := hop f hf
    simp [RTheory.withDestructors, destrOpaque, h1, h2]

/-- **A certified rewrite theory is argument-wise at its opacity gate** — `R.gated` verbatim.
This is the carrier-side obligation of the pattern-local anchoring gate
(`DerivedSources.anchoredGateAlong`), discharged once for every `ofRTheory` carrier; a
destructor layer (`RTheory.withDestructors`) is one, at `destrOpaque`.  Nothing is assumed
about symbols the gate rejects — over the full DH carrier `exp`/`mult` genuinely normalize,
and the anchored source for `sign(format(…))` never asks about them. -/
theorem GTheory.ofRTheory_argwiseAt (R : RTheory Sig.toGTermSignature) :
    DerivedSources.ArgwiseAt (GTheory.ofRTheory R) R.isOpaque :=
  ⟨R.gated.fresh, R.gated.const, R.gated.argwise⟩

section

open TamaleanCore.Refutation.Checker TamaleanCore.RawSources

/-- The anchored `KD` refinement stated on a certified rewrite theory's **own data**: with
`registry.theory = GTheory.ofRTheory R` (by `rfl` for a frontend model), the pattern-local
gate at `R.isOpaque` — decided by `decide` — is all a model owes. -/
theorem DerivedSources.anchoredReceived_sound_ofRTheory {registry : GRuleRegistry Sig}
    (hstd : registry.Standard) {R : RTheory Sig.toGTermSignature}
    (hT : registry.theory = GTheory.ofRTheory R) (t : Sig.GTermPattern)
    (hgate : DerivedSources.anchoredGateAlong registry R.isOpaque t = true) :
    ∀ {dt : GDetailedTrace Sig}, registry.DetailedTraces dt → dt.FreshUnique →
      DerivedSources.SelfAnchored registry dt t →
    ∀ {ctx : Ctx Sig} {cases : List (FactSourceCase Sig)},
      (some [{ description := "received (anchored)", ingredientFacts := [.Out t] }] :
        Option (List (FactSourceCase Sig))) = some cases →
    ∀ {querySlot : TimeMetaId}, Constraint.factInState (.KD t) querySlot ∈ ctx →
      CtxRealized registry dt ctx →
      ∃ sourceCase ∈ cases,
        CtxRealized registry dt (sourceCase.materialize querySlot ctx) :=
  DerivedSources.anchoredReceived_sound_along registry hstd
    (hT ▸ GTheory.ofRTheory_argwiseAt R) t hgate

end

/-- **L2 for a model whose theory is "a certified base plus destructor equations".** -/
theorem reachable_destructorFree_of_destructorLayer {registry : GRuleRegistry Sig}
    {R : RTheory Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : R.Composable} {hd : D.DisjointFrom R}
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      R.isOpaque f = true ∧ D.ruleFor f = none)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ F ∈ state, ∀ t ∈ F.terms, t.DestructorFree :=
  reachable_destructorFree_of_structural
    (hT ▸ GTheory.withDestructors_constructorStructural R D hc hd hop) hgr hpre

theorem trace_destructorFree_of_destructorLayer {registry : GRuleRegistry Sig}
    {R : RTheory Sig.toGTermSignature} {D : DestructorRules Sig.toGTermSignature}
    {hc : R.Composable} {hd : D.DisjointFrom R}
    (hT : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (hop : ∀ f : Sig.FunSym, Sig.isDestructor f = false →
      R.isOpaque f = true ∧ D.ruleFor f = none)
    (hgr : registry.Grounded)
    {tr : GDetailedTrace Sig} {state : GState Sig}
    (hpre : GSteps registry initialState tr state) :
    ∀ ra ∈ tr, ∀ a ∈ ra.label, ∀ t ∈ a.terms, t.DestructorFree :=
  trace_destructorFree_of_structural
    (hT ▸ GTheory.withDestructors_constructorStructural R D hc hd hop) hgr hpre


-- ============================================================================
-- §12  Why *some* law about the normalizer is still needed
--
-- `Grounded` + `PreservesDestructorFree` alone do **not** imply the invariant.  The
-- normalizer below preserves destructor-freeness, the registry is variable-originating
-- and every rule is `valid`, yet a two-step run from `initialState` reaches a state
-- holding the stuck term `d(c)`.  It fails `ConstructorStructural` in its `argwise`
-- field only: `h` is a constructor at which normalization is not argument-wise.
--
-- This is the honest reason the migration cannot simply drop the third hypothesis: a
-- theory that *collapses a constructor context* (`x ⊕ x = zero`, `x * inv(x) = one`,
-- `exp(exp(x,y),z) = exp(x,y*z)`) can hide a stuck argument, and then a rule may read a
-- clean premise and re-emit the stuck subterm.
-- ============================================================================

namespace CollapseCounterexample

/-- `h` is a unary **constructor**, `d` a unary destructor. -/
inductive Fun where
  | h
  | d
  deriving DecidableEq

def tsig : GTermSignature where
  FunSym := Fun
  funArity := fun _ => 1
  funName := fun f => match f with | .h => "h" | .d => "d"
  funSymbols := [.h, .d]
  isDestructor := fun f => match f with | .h => false | .d => true

def sig : GProtocolSignature where
  toGTermSignature := tsig
  FactSym := Empty
  ActionSym := Empty
  factArity := fun s => nomatch s
  actionArity := fun a => nomatch a
  persistent := fun s => nomatch s
  factName := fun s => nomatch s
  actionName := fun a => nomatch a
  deqFact := fun a _ => nomatch a
  deqAction := fun a _ => nomatch a

/-! The collapsing normalizer: `h(t) = c` for every `t`, argument-wise elsewhere.
(Read `h` as `fun x => x ⊕ x` and `c` as `zero`.) -/
mutual
def nrm : GTerm tsig → GTerm tsig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func .h _ => .const "c"
  | .func .d args => .func .d (nrmList args)
def nrmList : List (GTerm tsig) → List (GTerm tsig)
  | [] => []
  | t :: ts => nrm t :: nrmList ts
end

theorem nrmList_eq : ∀ ts : List (GTerm tsig), nrmList ts = ts.map nrm
  | [] => rfl
  | t :: ts => by rw [nrmList, nrmList_eq ts, List.map_cons]

theorem nrm_idem : ∀ t : GTerm tsig, nrm (nrm t) = nrm t
  | .fresh _ => rfl
  | .const _ => rfl
  | .func .h _ => rfl
  | .func .d args => by
      rw [nrm, nrm, nrmList_eq, nrmList_eq, List.map_map]
      exact congrArg _ (List.map_congr_left fun a ha => nrm_idem a)
decreasing_by
  have := List.sizeOf_lt_of_mem ha
  have := GTerm.func.sizeOf_spec (TSig := tsig) Fun.d args
  omega

theorem nrm_fresh_occurs : NormFreshOccurs nrm := by
  intro f args n h
  cases f <;> simp [nrm] at h

theorem nrm_congr : ∀ (f : Fun) (as bs : List (GTerm tsig)), as.map nrm = bs.map nrm →
    nrm (.func f as) = nrm (.func f bs) := by
  intro f as bs h
  cases f
  · rfl
  · rw [nrm, nrm, nrmList_eq, nrmList_eq, h]

/-- The carrier.  It is not argument-wise anywhere; `freshSafe` stays `false`. -/
def theory : GTheory sig := GTheory.ofNormalizerWeak nrm nrm_idem nrm_fresh_occurs nrm_congr

/-- **It does satisfy `PreservesDestructorFree`**: the only thing it rewrites is `h(_)`,
and it rewrites it to a public constant. -/
theorem theory_preserves : theory.PreservesDestructorFree := by
  intro t ht
  match t with
  | .fresh _ => exact ht
  | .const _ => exact ht
  | .func .h _ => rfl
  | .func .d args =>
      have hd : (GTerm.func Fun.d args : sig.GTerm).constructorOnly = false := by
        rfl
      exact absurd ht (by rw [GTerm.DestructorFree, hd]; simp)

/-- …but not `ConstructorStructural`: `h` is not a destructor, yet normalization is not
argument-wise there. -/
theorem theory_not_structural : ¬ theory.ConstructorStructural := by
  intro hstr
  have := hstr.argwise .h rfl [.const "a"]
  simp [theory, GTheory.ofNormalizerWeak, nrm] at this

/-- `[In(h(x))] --> [Out(x)]` — a perfectly valid, variable-originating protocol rule. -/
def badRule : GLawfulProtocolRule sig where
  rule :=
    { name := "bad"
      params := [⟨0⟩]
      premises := [.In (.func .h [.metaVar ⟨0⟩])]
      actions := []
      conclusions := [.Out (.metaVar ⟨0⟩)] }

/-- `[] --> [In(c)]`, in attacker role: the intruder sends the public constant. -/
def feedRule : GLawfulProtocolRule sig where
  rule :=
    { name := "feed"
      params := []
      premises := []
      actions := []
      conclusions := [.In (.concrete (.const "c"))] }
  role := .attacker

def badRegistry : GRuleRegistry sig := { rules := [feedRule, badRule], theory := theory }

/-- The stuck term `d(c)`: a normal form, and not destructor-free. -/
def stuck : sig.GTerm := .func .d [.const "c"]

example : nrm stuck = stuck := rfl
example : ¬ stuck.DestructorFree := by decide

def feedStep : GStep sig where
  lawfulRule := feedRule
  valuation := fun _ => .const "c"
  theory := theory

/-- The valuation sends `x` to the stuck term; the premise `In(h(x))` still normalizes to
the clean `In(c)`. -/
def badStep : GStep sig where
  lawfulRule := badRule
  valuation := fun _ => stuck
  theory := theory

def fedState : GState sig := ⟨{GFact.In (.const "c")}, ∅⟩
def badState : GState sig := ⟨{GFact.Out stuck}, ∅⟩

example : badRegistry.Grounded := by decide
example : badStep.premise = {GFact.In (.const "c")} := by decide
example : badStep.conclusion = {GFact.Out stuck} := by decide

/-- **`Grounded` and `PreservesDestructorFree` are not enough.** -/
theorem structural_necessary :
    badRegistry.Grounded ∧ badRegistry.theory.PreservesDestructorFree ∧
      GSteps badRegistry initialState [feedStep, badStep] badState ∧
      ¬ (∀ F ∈ badState, ∀ t ∈ F.terms, t.DestructorFree) := by
  refine ⟨by decide, theory_preserves, ?_, ?_⟩
  · have h1 : GTransition badRegistry initialState feedStep fedState :=
      GTransition.mk' feedStep initialState (by simp [badRegistry, feedStep]) rfl
        (by intro c hc; simp [feedStep, feedRule] at hc)
        (by decide) (by decide) (by decide)
    have h2 : GTransition badRegistry fedState badStep badState :=
      GTransition.mk' badStep initialState (by simp [badRegistry, badStep]) rfl
        (by intro c hc; simp [badStep, badRule] at hc)
        (by decide) (by decide) (by decide)
    simpa using GSteps.ext (GSteps.ext (GSteps.refl initialState) h1) h2
  · intro h
    exact absurd (h (GFact.Out stuck) (GState.mem_def.mpr (Or.inl (by decide))) stuck
        (by simp [GFact.terms]))
      (by decide)

end CollapseCounterexample

end TamaleanCore
