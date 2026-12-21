module

public import Tamalean.Metatheory.Proof.Checker.RedundancyNormal

/-!
# Normal construction per layer

A model over several theories with disjoint symbols has one layer per theory.  An owner function
(`own`) names each symbol's theory, `none` for a symbol of no theory.  Normal construction per
layer (`layeredCriterion`) asks that a construction at a symbol of theory `k` concludes a term
headed by a symbol of `k` (`layerOf own k`), Tamarin's N1 at the root of a construction instance
over the combined theory: `exp(a ⊕ b, one)` normalizes to `a ⊕ b`, which no construction at `exp`
may conclude, though it is on the layer of all the theories' symbols.

* **What it needs of a registry** (`NormalConstruction.Layers`): the registry's shape, with any
  union symbols (a union's deconstruction concludes `KD`, as a theory's does); the kernel's check
  of the registry for all the theories' symbols (`okB`); each theory's own layer-atom law; and
  that a constructor of no theory keeps its root off all the theories' layers.  Nothing relates
  one theory's normalizer to another's.
* **The elimination** (`layeredEliminate`) runs left to right and reads the part of the trace it
  has already rewritten.  A construction at a symbol of theory `k` that concludes a term off `k`'s
  layer is replaced by the route through `k`'s deconstructions and a `coerce`, or dropped
  (`normalBlock` at `k`'s layer).  On the rewritten part, which meets the criterion, a
  construction at another theory's symbol concludes a term of its own theory, off `k`'s layer, and
  one at a symbol of no theory one off every layer: what the route needs (`kdRoute_none_of`), where
  a single theory's law reads the carrier at every other constructor.
* **One theory** (`single`): the criterion is normal construction (`layeredCriterion_single`), and
  a registry that passes normal construction's requirements passes these
  (`NormalConstruction.Requirements.toLayers`).
* **The joint layer**: the criterion implies normal construction for all the theories' symbols
  together (`layeredCriterion.joint`), so its forbidden pattern is `kuOffLayer` there
  (`layeredConstruction`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
  Tamalean.Engine.StandardRegistry

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Owners and layers -/

/-- The symbols of theory `k`. -/
def layerOf (own : Sig.FunSym → Option Nat) (k : Nat) (f : Sig.FunSym) : Bool :=
  own f == some k

/-- The symbols of some theory. -/
def ownedBy (own : Sig.FunSym → Option Nat) (f : Sig.FunSym) : Bool :=
  (own f).isSome

/-- One theory, of the symbols `inT`. -/
def single (inT : Sig.FunSym → Bool) (f : Sig.FunSym) : Option Nat :=
  if inT f then some 0 else none

theorem layerOf_eq {own : Sig.FunSym → Option Nat} {k : Nat} {f : Sig.FunSym} :
    layerOf own k f = true ↔ own f = some k := by
  simp [layerOf]

theorem ownedBy_of_layerOf {own : Sig.FunSym → Option Nat} {k : Nat} {f : Sig.FunSym}
    (h : layerOf own k f = true) : ownedBy own f = true := by
  rw [layerOf_eq] at h
  simp [ownedBy, h]

theorem layerOf_single (inT : Sig.FunSym → Bool) : layerOf (single inT) 0 = inT := by
  funext f
  cases h : inT f <;> simp [layerOf, single, h]

theorem ownedBy_single (inT : Sig.FunSym → Bool) : ownedBy (single inT) = inT := by
  funext f
  cases h : inT f <;> simp [ownedBy, single, h]

/-- Only layer `0` of one theory has symbols. -/
theorem layerOf_single_succ (inT : Sig.FunSym → Bool) (k : Nat) :
    layerOf (single inT) (k + 1) = fun _ => false := by
  funext f
  cases h : inT f <;> simp [layerOf, single, h]

/-- Off the layer of all the theories, off each. -/
theorem onLayer_layerOf_of_ownedBy {own : Sig.FunSym → Option Nat} {k : Nat} {t : Sig.GTerm}
    (h : onLayer (ownedBy own) t = false) : onLayer (layerOf own k) t = false := by
  cases t with
  | func f _ =>
      cases hk : layerOf own k f with
      | false => exact hk
      | true => have := ownedBy_of_layerOf hk; simp only [onLayer] at h ⊢; rw [this] at h; cases h
  | _ => rfl

/-- On a theory's layer, on the layer of all the theories. -/
theorem onLayer_ownedBy_of_layerOf {own : Sig.FunSym → Option Nat} {k : Nat} {t : Sig.GTerm}
    (h : onLayer (layerOf own k) t = true) : onLayer (ownedBy own) t = true := by
  cases t with
  | func f _ => exact ownedBy_of_layerOf h
  | _ => cases h

/-- A term on theory `j`'s layer is off the layer of every other theory. -/
theorem onLayer_layerOf_ne {own : Sig.FunSym → Option Nat} {j k : Nat} (hjk : j ≠ k)
    {t : Sig.GTerm} (h : onLayer (layerOf own j) t = true) : onLayer (layerOf own k) t = false := by
  cases t with
  | func f _ =>
      simp only [onLayer, layerOf_eq] at h ⊢
      cases hk : (own f == some k) with
      | false => simpa [layerOf] using hk
      | true => simp only [beq_iff_eq] at hk; rw [h] at hk; cases hk; exact absurd rfl hjk
  | _ => rfl

/-! ## The criterion -/

/-- **A normal construction per layer**: a construction step at a symbol of theory `k` concludes
a term on `k`'s layer. -/
def LayeredConstruction (own : Sig.FunSym → Option Nat) (st : GStep Sig) : Prop :=
  ∀ g k, own g = some k → st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g →
    ∀ t, GFact.KU t ∈ st.conclusion → onLayer (layerOf own k) t = true

/-- **Normal construction per layer**: every construction step at a theory's symbol concludes a
term on that theory's layer. -/
def layeredCriterion (own : Sig.FunSym → Option Nat) : GDetailedTrace Sig → Prop :=
  StepLocal (LayeredConstruction own)

/-- **With one theory, the criterion is normal construction.** -/
theorem layeredCriterion_single (inT : Sig.FunSym → Bool) :
    layeredCriterion (single inT) = normalConstructionCriterion (Sig := Sig) inT := by
  funext dt
  apply propext
  constructor
  · intro h st hst g hg hr t ht
    have := h st hst g 0 (by simp [single, hg]) hr t ht
    rwa [layerOf_single] at this
  · intro h st hst g k hk hr t ht
    have hg : inT g = true := by
      cases hg : inT g with
      | true => rfl
      | false => simp [single, hg] at hk
    have hk0 : k = 0 := by simpa [single, hg] using hk.symm
    subst hk0
    rw [layerOf_single]
    exact h st hst g hg hr t ht

/-- **Normal construction per layer implies it for all the theories together.** -/
theorem layeredCriterion.joint {own : Sig.FunSym → Option Nat} {dt : GDetailedTrace Sig}
    (h : layeredCriterion own dt) : normalConstructionCriterion (ownedBy own) dt := by
  intro st hst g hg hr t ht
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hg
  exact onLayer_ownedBy_of_layerOf (h st hst g k hk hr t ht)

/-! ## What it needs of a registry -/

/-- **A registry's evidence that it passes the criterion's requirements**: the owner of each
symbol; the registry's shape, the default attacker with any union symbols followed by protocol
rules; the kernel's check of the registry for all the theories' symbols (`okB`); each theory's
layer-atom law; and that the carrier keeps a constructor of no theory off all the theories'
layers. -/
structure NormalConstruction.Layers (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    Type where
  own : Sig.FunSym → Option Nat
  split : ∃ axioms ps thys unions, ProtocolSplit registry axioms ps thys unions
  ok : NormalConstruction.okB registry (ownedBy own) = true
  layer : ∀ k, registry.theory.LayerAtomsLaw (layerOf own k)
  roots : registry.theory.OffLayerRoots (ownedBy own)

namespace NormalConstruction.Layers

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (L : Layers registry)
include L

theorem parts : AttackerRules.coerce Sig ∈ registry.rules ∧
    registry.freshPayloadCheck = true ∧ ∀ g, symbolOkB registry (ownedBy L.own) g = true := by
  have h := L.ok
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, fun g => h.2 g (Sig.funSymbols_complete g)⟩

theorem coerce_mem : AttackerRules.coerce Sig ∈ registry.rules := L.parts.1

theorem payload : registry.freshPayloadCheck = true := L.parts.2.1

/-- A theory's symbol is a constructor. -/
theorem not_destructor {g : Sig.FunSym} (hg : ownedBy L.own g = true) :
    Sig.isDestructor g = false := by
  have h := L.parts.2.2 g
  unfold symbolOkB at h
  split at h
  · simp [hg] at h
  · assumption

/-- The registry has the deconstruction rule of a theory's symbol at each of its positions. -/
theorem kdTheory_mem {g : Sig.FunSym} (hg : ownedBy L.own g = true)
    (hgd : Sig.isDestructor g = false) {i : Nat} (hi : i < Sig.funArity g) :
    AttackerRules.kdTheory Sig g i hgd ∈ registry.rules := by
  have h := L.parts.2.2 g
  unfold symbolOkB at h
  split at h
  · simp [hg] at h
  · simp only [hg, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at h
    exact h.2 i hi

end NormalConstruction.Layers

/-- **Normal construction's requirements are those of one theory.** -/
def NormalConstruction.Requirements.toLayers {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] (hn : NormalConstruction.Requirements registry) :
    NormalConstruction.Layers registry where
  own := single hn.inT
  split := let ⟨axioms, ps, thys, hs⟩ := hn.split; ⟨axioms, ps, thys, [], hs⟩
  ok := by rw [ownedBy_single]; exact hn.ok
  layer k := by
    cases k with
    | zero => rw [layerOf_single]; exact hn.layer
    | succ k => rw [layerOf_single_succ]; intro _ hg; cases hg
  roots := by rw [ownedBy_single]; exact hn.roots

/-! ## The elimination -/

/-- A run of a step and then more steps. -/
theorem GSteps.cons_inv {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {s : GState Sig} {st : GStep Sig} :
    ∀ {rest : GDetailedTrace Sig} {s' : GState Sig}, GSteps registry s (st :: rest) s' →
      ∃ s₁, GTransition registry s st s₁ ∧ GSteps registry s₁ rest s' := by
  intro rest
  induction rest using List.reverseRecOn with
  | nil =>
      intro s' h
      obtain ⟨s₀, h₀, h₁⟩ := GSteps.snoc_inv (tr := []) h
      rw [h₀.nil_inv] at h₁
      exact ⟨s', h₁, .refl _⟩
  | append_singleton rest r ih =>
      intro s' h
      obtain ⟨s₂, h₂, h₃⟩ := GSteps.snoc_inv (tr := st :: rest) h
      obtain ⟨s₁, h₄, h₅⟩ := ih h₂
      exact ⟨s₁, h₄, h₅.append (GSteps.single h₃)⟩

section Eliminate

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] (own : Sig.FunSym → Option Nat)

/-- What the elimination puts in the place of a step, after the rewritten steps `acc`: for a
construction at a symbol of theory `k`, normal construction's block at `k`'s layer. -/
def layeredBlock (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  match theoryConstruction? (ownedBy own) st with
  | some g =>
      match own g with
      | some k => normalBlock registry (layerOf own k) acc st
      | none => [st]
  | none => [st]

/-- The elimination from the rewritten steps `acc` on. -/
def layeredEliminateFrom : GDetailedTrace Sig → GDetailedTrace Sig → GDetailedTrace Sig
  | acc, [] => acc
  | acc, st :: rest => layeredEliminateFrom (acc ++ layeredBlock registry own acc st) rest

/-- **The elimination of normal construction per layer**: left to right, every construction at
a theory's symbol that concludes a term off that theory's layer is replaced by its block, which
reads the steps already rewritten. -/
def layeredEliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  layeredEliminateFrom registry own [] dt

variable {registry own}

/-- The cases of a block: the step itself, or normal construction's block at the layer of the
step's theory. -/
theorem layeredBlock_cases (acc : GDetailedTrace Sig) (st : GStep Sig) :
    layeredBlock registry own acc st = [st] ∨
      ∃ g k, own g = some k ∧ st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∧
        layeredBlock registry own acc st = normalBlock registry (layerOf own k) acc st := by
  unfold layeredBlock
  cases hgc : theoryConstruction? (ownedBy own) st with
  | none => exact .inl rfl
  | some g =>
      obtain ⟨-, hr⟩ := theoryConstruction?_eq_some.mp hgc
      cases hk : own g with
      | none => exact .inl (by simp [hk])
      | some k => exact .inr ⟨g, k, hk, hr, by simp [hk]⟩

/-- A step of normal construction's block at a layer is the step, a theory deconstruction or a
`coerce`. -/
theorem mem_normalBlock {inT : Sig.FunSym → Bool} {acc : GDetailedTrace Sig} {st st' : GStep Sig}
    (h : st' ∈ normalBlock registry inT acc st) :
    st' = st ∨ (∃ g i hg σ, st' = kdTheoryStep registry g i hg σ) ∨
      ∃ v, st' = coerceStep registry v := by
  rcases normalBlock_cases (registry := registry) inT acc st with hb | ⟨g, -, -, hgd, i, -, hcase⟩
  · rw [hb, List.mem_singleton] at h; exact .inl h
  · rcases hcase with ⟨-, hb⟩ | ⟨D, hD, hb⟩
    · rw [hb] at h; cases h
    · rw [hb] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact .inr (.inl (kdRouteRev_steps registry inT _ _ _ _ hD st' h))
      · exact .inr (.inl ⟨g, i, hgd, st.valuation, rfl⟩)
      · exact .inr (.inr ⟨_, rfl⟩)

/-- A block's step other than its own is no construction. -/
theorem layeredBlock_construction {acc : GDetailedTrace Sig} {st st' : GStep Sig}
    (h : st' ∈ layeredBlock registry own acc st) {g : Sig.FunSym}
    (hr : st'.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) : st' = st := by
  rcases layeredBlock_cases (registry := registry) (own := own) acc st with hb | ⟨-, k, -, -, hb⟩
  · rw [hb, List.mem_singleton] at h; exact h
  · rw [hb] at h
    rcases mem_normalBlock h with h | ⟨g', i, hg, σ, rfl⟩ | ⟨v, rfl⟩
    · exact h
    · exact absurd hr kdTheoryStep_not_construction
    · exact absurd hr coerce_not_construction

/-- Steps that log only `KU` actions add nothing to `kuFreeLabels`. -/
theorem kuFreeLabels_nil_of_isKU {dt : GDetailedTrace Sig}
    (h : ∀ st ∈ dt, ∀ a ∈ st.label, a.isKU = true) : dt.kuFreeLabels = [] := by
  induction dt with
  | nil => rfl
  | cons st dt ih =>
      rw [show st :: dt = [st] ++ dt from rfl, GDetailedTrace.kuFreeLabels_append,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil (h st (List.mem_cons_self ..)),
        ih fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), List.nil_append]

/-- At a construction at a symbol of theory `k`, the block is normal construction's at `k`'s
layer. -/
theorem layeredBlock_eq {acc : GDetailedTrace Sig} {st : GStep Sig} {g : Sig.FunSym} {k : Nat}
    (hk : own g = some k) (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    layeredBlock registry own acc st = normalBlock registry (layerOf own k) acc st := by
  unfold layeredBlock
  rw [theoryConstruction?_eq_some.mpr ⟨by simp [ownedBy, hk], hr⟩]
  simp [hk]

/-- A construction in normal construction's block is the block's only step. -/
theorem normalBlock_kept {inT : Sig.FunSym → Bool} {acc : GDetailedTrace Sig} {st : GStep Sig}
    (h : st ∈ normalBlock registry inT acc st) {g : Sig.FunSym}
    (hr : st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g) :
    normalBlock registry inT acc st = [st] := by
  rcases normalBlock_cases (registry := registry) inT acc st with hb | ⟨_, _, _, _, _, _, hcase⟩
  · exact hb
  · rcases hcase with ⟨-, hb⟩ | ⟨D, hD, hb⟩
    · rw [hb] at h; cases h
    · rw [hb] at h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · obtain ⟨_, _, _, _, he⟩ := kdRouteRev_steps registry inT _ _ _ _ hD st h
        rw [he] at hr; exact absurd hr kdTheoryStep_not_construction
      · rw [h] at hr; exact absurd hr kdTheoryStep_not_construction
      · rw [h] at hr; exact absurd hr coerce_not_construction

/-- The block of a step has the step's `kuFreeLabels`. -/
theorem kuFreeLabels_layeredBlock (L : NormalConstruction.Layers registry)
    (acc : GDetailedTrace Sig) (st : GStep Sig) :
    (layeredBlock registry L.own acc st).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  rcases layeredBlock_cases (registry := registry) (own := L.own) acc st with hb | ⟨g, k, hk, -, hb⟩
  · rw [hb]
  · rw [hb]
    -- normal construction's block at layer `k` keeps the labels, whatever its requirements
    rcases normalBlock_cases (registry := registry) (layerOf L.own k) acc st with
      hb' | ⟨g', hgc, -, hgd, i, -, hcase⟩
    · rw [hb']
    · obtain ⟨-, hr⟩ := theoryConstruction?_eq_some.mp hgc
      rw [GDetailedTrace.kuFreeLabels_singleton_eq_nil (construction_label_isKU hr)]
      rcases hcase with ⟨-, hb'⟩ | ⟨D, hD, hb'⟩
      · rw [hb']; rfl
      · rw [hb']
        have hall : ∀ st' ∈ D ++ [kdTheoryStep registry g' i hgd st.valuation,
            coerceStep registry (registry.theory.normTerm
              (.func g' (constructionArgs st.valuation g')))], ∀ a ∈ st'.label, a.isKU = true := by
          intro st' hst' a ha
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hst'
          rcases hst' with hst' | rfl | rfl
          · obtain ⟨g'', i', hg', σ', rfl⟩ := kdRouteRev_steps registry _ _ _ _ _ hD st' hst'
            simp [kdTheoryStep_label] at ha
          · simp [kdTheoryStep_label] at ha
          · exact coerce_label_isKU rfl a ha
        exact kuFreeLabels_nil_of_isKU hall

variable (L : NormalConstruction.Layers registry)
include L

/-- **The block's steps are normal constructions per layer**: its only construction is the
step, kept by normal construction's block at its layer. -/
theorem layeredBlock_criterion {acc : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) :
    layeredCriterion L.own (layeredBlock registry L.own acc st) := by
  intro st' hst' g k hk hr u hu
  obtain rfl := layeredBlock_construction hst' hr
  rw [layeredBlock_eq hk hr] at hst'
  exact normalConstruction_of_kept_of (L.layer k)
    (fun hgT => L.not_destructor (ownedBy_of_layerOf hgT)) hth (normalBlock_kept hst' hr) g
    (layerOf_eq.mpr hk) hr u hu

/-- **The block per layer simulates its step**, after rewritten steps that meet the criterion:
from the state they reach, it runs to a state offering at least what the step leads to. -/
theorem layeredBlock_spec {acc : GDetailedTrace Sig} {st : GStep Sig} {t t' : GState Sig}
    (hacc : GSteps registry initialState acc t) (hcrit : layeredCriterion L.own acc)
    (hst : GTransition registry t st t') :
    ∃ t'', GSteps registry t (layeredBlock registry L.own acc st) t'' ∧ t'.Le t'' := by
  rcases layeredBlock_cases (registry := registry) (own := L.own) acc st with
    hb | ⟨g, k, hk, hr, hb⟩
  · rw [hb]
    exact ⟨t', GSteps.single hst, .refl t'⟩
  · obtain ⟨axioms, ps, thys, unions, hs⟩ := L.split
    -- the steps before conclude terms off `k`'s layer at constructions off it
    have hroots : ∀ st' ∈ acc, ∀ g', Sig.isDestructor g' = false → layerOf L.own k g' = false →
        st'.lawfulRule.rule = AttackerRules.kuApplyRule Sig g' →
        onLayer (layerOf L.own k)
          (registry.theory.normTerm (.func g' (constructionArgs st'.valuation g'))) = false := by
      intro st' hst' g' hgd hgk hr'
      have hconc : GFact.KU (registry.theory.normTerm (.func g' (constructionArgs st'.valuation g')))
          ∈ st'.conclusion := by
        rw [construction_mem_conclusion hr', hacc.step_theory st' hst']
      cases hj : L.own g' with
      | none =>
          exact onLayer_layerOf_of_ownedBy ((L.roots g' hgd (by simp [ownedBy, hj]) _).1)
      | some j =>
          have hjk : j ≠ k := by
            intro hjk; subst hjk
            simp [layerOf, hj] at hgk
          exact onLayer_layerOf_ne hjk (hcrit st' hst' g' j hj hr' _ hconc)
    obtain ⟨t'', hrun, hle⟩ := normalBlock_spec_of hs L.payload L.coerce_mem
      (fun hgT hgd _ hi => L.kdTheory_mem (ownedBy_of_layerOf hgT) hgd hi) (L.layer k) hacc
      hroots hst (.refl t)
    exact ⟨t'', by rw [hb]; exact hrun, hle⟩

/-- **The elimination runs**, from rewritten steps that meet the criterion, to a state offering at
least what the original run reaches, and meets the criterion. -/
theorem layeredEliminateFrom_spec :
    ∀ (rest acc : GDetailedTrace Sig) {s s' t : GState Sig},
      GSteps registry s rest s' → GSteps registry initialState acc t → s.Le t →
      layeredCriterion L.own acc →
      ∃ t', GSteps registry initialState (layeredEliminateFrom registry L.own acc rest) t' ∧
        s'.Le t' ∧ layeredCriterion L.own (layeredEliminateFrom registry L.own acc rest)
  | [], acc, s, s', t, hrest, hacc, hle, hcrit => by
      rw [hrest.nil_inv]
      exact ⟨t, hacc, hle, hcrit⟩
  | st :: rest, acc, s, s', t, hrest, hacc, hle, hcrit => by
      obtain ⟨s₁, hst, hrest'⟩ := GSteps.cons_inv hrest
      obtain ⟨t₁, hst', hle₁⟩ := hst.mono hle
      obtain ⟨t₂, hrun, hle₂⟩ := layeredBlock_spec L hacc hcrit hst'
      have hcrit₂ := layeredBlock_criterion L (acc := acc) hst'.theory_eq
      exact layeredEliminateFrom_spec rest _ hrest' (hacc.append hrun) (hle₁.trans hle₂)
        fun x hx => (List.mem_append.mp hx).elim (hcrit x) (hcrit₂ x)

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_layeredEliminateFrom :
    ∀ (rest acc : GDetailedTrace Sig),
      (layeredEliminateFrom registry L.own acc rest).kuFreeLabels =
        acc.kuFreeLabels ++ rest.kuFreeLabels
  | [], acc => by simp [layeredEliminateFrom, GDetailedTrace.kuFreeLabels]
  | st :: rest, acc => by
      rw [layeredEliminateFrom, kuFreeLabels_layeredEliminateFrom rest,
        GDetailedTrace.kuFreeLabels_append, kuFreeLabels_layeredBlock L,
        show st :: rest = [st] ++ rest from rfl, GDetailedTrace.kuFreeLabels_append,
        List.append_assoc]

/-- **The elimination keeps a trace valid.** -/
theorem layeredEliminate_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (layeredEliminate registry L.own dt) := by
  obtain ⟨s, hs⟩ := hv.1
  obtain ⟨t, ht, -, -⟩ := layeredEliminateFrom_spec L dt [] hs (.refl _) (.refl _)
    (fun _ h => absurd h List.not_mem_nil)
  exact hv.of_kuFreeLabels ⟨t, ht⟩ (by
    rw [layeredEliminate, kuFreeLabels_layeredEliminateFrom L]
    simp [GDetailedTrace.kuFreeLabels])

/-- **Every step of the elimination's result is a normal construction per layer.** -/
theorem layeredEliminate_criterion {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    layeredCriterion L.own (layeredEliminate registry L.own dt) := by
  obtain ⟨s, hs⟩ := htr
  exact (layeredEliminateFrom_spec L dt [] hs (.refl _) (.refl _)
    (fun _ h => absurd h List.not_mem_nil)).choose_spec.2.2

/-- The elimination keeps the trace's `kuFreeLabels`. -/
theorem kuFreeLabels_layeredEliminate (dt : GDetailedTrace Sig) :
    (layeredEliminate registry L.own dt).kuFreeLabels = dt.kuFreeLabels := by
  rw [layeredEliminate, kuFreeLabels_layeredEliminateFrom L]
  simp [GDetailedTrace.kuFreeLabels]

end Eliminate

/-! ## The criterion -/

/-- **Normal construction per layer as a redundancy criterion**, for a registry that passes its
requirements, as the first criterion.  Its forbidden pattern is `kuOffLayer` on the layer of all
the theories' symbols. -/
def layeredConstruction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (L : NormalConstruction.Layers registry) : RedundancyStep registry (fun _ => True) where
  criterion := layeredCriterion L.own
  eliminate := RedundancyStep.Pass.exists
    { eliminate := layeredEliminate registry L.own
      valid _ hv _ := layeredEliminate_valid L hv
      establishes _ hv _ := layeredEliminate_criterion L hv.1
      preserves _ _ _ := trivial
      labels dt _ _ := kuFreeLabels_layeredEliminate L dt }
  patterns := [(kuOffLayerOf L.roots _).weaken fun _ h => ⟨h.1, h.2.joint⟩]

end Tamalean.Metatheory
