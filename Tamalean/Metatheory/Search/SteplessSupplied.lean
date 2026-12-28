module

public import Tamalean.Metatheory.Search.LaidReplay
import Tamalean.Metatheory.Search.GuardsMatch
import Tamalean.Metatheory.Search.ProgressMoves
import Tamalean.Metatheory.Search.EquationMoves
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
import Tamalean.Metatheory.Normalized.ConstraintEvalSound
import Tamalean.Metatheory.Proof.Invariants.KnowledgeInvariantSound
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.SolvedFormSound
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.Invariant.Shape
import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Engine.Search.SolvedCheck
public import Tamalean.Metatheory.Search.VariableCarry
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Search.Invariant.GuardedUniversals

/-!
# The classes of a solved leaf without a node

A class of a leaf's slots without a node observes an action, which the solved check asks to be
one `KU` (the condition on observed actions), or none, and then the construction gives it a
dummy `fr`.  The construction gives a class with an observed `KU` the step that logs it
(`loggingStep`): the attacker's derivation of its term (`kuStep`: `pub` for a public name,
`gen_fresh` for a name of the attacker's own, the construction rule of an application), or a
copy of a node's step.  This file proves what the replay reads of such a step
(`SteplessSupplied`):

* **Two loggings of one `KU` are of one class** (`classRep_eq_of_logged`), where the merges of
  the criteria are done (`mergePairs`): every slot that logs a term after the definitions in
  normal form (`Resolved.loggedN`) is identified with the oldest one that does.
* **Two observed `KU` of one value are of one class** (`classRep_eq_of_ku`), where the
  construction's names are faithful (`OpenNamesFaithful`): they are equal as open terms after the
  definitions on every generic carrier (`res_openEq_of_evalT`), so they have one open normal form,
  which is how the merges read them on every carrier that invents no name and normalizes a term
  without destructors into one at its arities (`normRes_eq_of_eval`).  Two such terms that are
  metavariables or fresh names are one on every carrier (`eq_of_openEq_of_isFreshAtom`).
* So **no node's step logs the `KU` of a class without a node** (`not_logged_by_node`): the
  node's slot would observe it too, by the invariant's `ActionsUnified`, in the same class.  No
  node's step concludes it either (`not_concluded`): the check compares conclusions in normal
  form, and two terms of one normal form have one value.  The step of such a class is the
  attacker's derivation of its term, and no node's step generates the term (`stepless_kuStep`).
* **Its premises are supplied** (`SolvedLaid.steplessSupplied`): a `gen_fresh` takes the `Fr` of
  the `fr` in front (`prefix_fr`), at no other position of the trace (`genFresh_alone`); a
  construction rule is of a head the criteria split (`stepless_func`: the check reads the
  `KU` as settled only there, no step concluding it), at which the carrier is argument-wise
  (`SplitArgwise`), and takes the `KU` of the arguments' values, which the eager split logs before
  the class (`SolvedPre.args_logged`: the oldest logging of the class's term in normal form is
  split) by steps that conclude them.

None of this reads that normalization commutes with every constructor: a split head such as
`exp` is not argument-wise, and the criteria do not split it.  The lemmas the trace's criteria read
on a structural carrier still compare the logged terms as the definitions leave them
(`SolvedPre.res_eq_of_eval`); they reach these through `SolvedPre.mergesN`, `TermFacts.namesKept`,
`TermFacts.constructionLaws` and `TermFacts.splitArgwise`, which read the carrier's facts
(`TermFacts`), and which they take on their own.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## What a carrier argument-wise at every constructor has -/

/-- **A carrier argument-wise at every constructor keeps the names**: it is the identity on terms
without destructors (`normTerm_eq_of_constructorOnly`). -/
theorem _root_.Tamalean.Engine.GTheory.NamesKept.of_normArgwise {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) :
    T.NamesKept where
  fresh f args hco _ h := by
    rw [Search.normTerm_eq_of_constructorOnly hT _ hco] at h
    obtain ⟨a, ha, hsub⟩ := GTerm.IsSubterm.fresh_func h
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact ⟨a, ha, by rwa [Search.normTerm_eq_of_constructorOnly hT a (hco.2 a ha)]⟩
  const f args hco _ h := by
    rw [Search.normTerm_eq_of_constructorOnly hT _ hco] at h
    obtain ⟨a, ha, hsub⟩ := GTerm.IsSubterm.const_func h
    rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
    exact ⟨a, ha, by rwa [Search.normTerm_eq_of_constructorOnly hT a (hco.2 a ha)]⟩

/-- **A carrier argument-wise at every constructor has the construction laws**: it is the
identity on terms without destructors. -/
theorem _root_.Tamalean.Engine.GTheory.ConstructionLaws.of_normArgwise {T : GTheory Sig}
    (hT : T.NormArgwiseOnConstructors) : T.ConstructionLaws where
  constructible t hco hwf := by
    rw [Search.normTerm_eq_of_constructorOnly hT t hco]
    exact ⟨hco, hwf⟩
  freshFree t hco hff := by
    rw [Search.normTerm_eq_of_constructorOnly hT t hco]
    exact hff

/-- **Over a carrier argument-wise at every constructor, the merges read the logged `KU` as the
definitions leave them** (`Resolved.of_loggedN_of_scope`), at a leaf that passes the shape tests. -/
theorem mergePairs_loggedN_iff {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    (hT : registry.theory.NormArgwiseOnConstructors) (hsh : Passes ShapeTest.scope X) :
    mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [] ↔
      mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = [] := by
  rw [Resolved.of_loggedN_of_scope hT hsh.expand]

/-! ## Two loggings of one `KU` are of one class -/

section Merges

/-- The fold `mergePairs` runs over the older loggings of a term keeps an entry. -/
theorem foldl_oldest_isSome {α : Type}
    {g : Option (α × TimeMetaId) → α × TimeMetaId → Option (α × TimeMetaId)}
    (hg₁ : ∀ x, g none x = some (x.1, x.2))
    (hg₂ : ∀ u k x, g (some (u, k)) x =
      if x.2.val < k.val then some (x.1, x.2) else some (u, k)) :
    ∀ (L : List (α × TimeMetaId)) (acc : Option (α × TimeMetaId)),
      (acc = none → L ≠ []) → (L.foldl g acc).isSome = true
  | [], none, h => absurd rfl (h rfl)
  | [], some _, _ => rfl
  | x :: L, acc, _ => by
      rw [List.foldl_cons]
      refine foldl_oldest_isSome hg₁ hg₂ L _ fun h => ?_
      cases acc with
      | none => rw [hg₁] at h; cases h
      | some p =>
          obtain ⟨u, k⟩ := p
          rw [hg₂] at h
          split at h <;> cases h

/-- **The fold `mergePairs` runs over the older loggings of a term finds one with the least
slot**, among them or the one it starts from. -/
theorem foldl_oldest {α : Type}
    {g : Option (α × TimeMetaId) → α × TimeMetaId → Option (α × TimeMetaId)}
    (hg₁ : ∀ x, g none x = some (x.1, x.2))
    (hg₂ : ∀ u k x, g (some (u, k)) x =
      if x.2.val < k.val then some (x.1, x.2) else some (u, k)) :
    ∀ (L : List (α × TimeMetaId)) (acc : Option (α × TimeMetaId)) (t : α) (i : TimeMetaId),
      L.foldl g acc = some (t, i) →
        ((t, i) ∈ L ∨ acc = some (t, i)) ∧ (∀ x ∈ L, i.val ≤ x.2.val) ∧
          ∀ u k, acc = some (u, k) → i.val ≤ k.val
  | [], acc, t, i, h => by
      simp only [List.foldl_nil] at h
      subst h
      exact ⟨.inr rfl, nofun, fun u k h => by cases h; exact le_rfl⟩
  | x :: L, acc, t, i, h => by
      rw [List.foldl_cons] at h
      obtain ⟨hmem, hle, hacc⟩ := foldl_oldest hg₁ hg₂ L _ t i h
      refine ⟨?_, ?_, ?_⟩
      · rcases hmem with hmem | hmem
        · exact .inl (List.mem_cons_of_mem _ hmem)
        · cases acc with
          | none =>
              rw [hg₁] at hmem
              cases hmem
              exact .inl List.mem_cons_self
          | some p =>
              obtain ⟨u, k⟩ := p
              rw [hg₂] at hmem
              split at hmem
              · cases hmem; exact .inl List.mem_cons_self
              · exact .inr hmem
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · cases acc with
          | none => exact hacc y.1 y.2 (hg₁ y)
          | some p =>
              obtain ⟨u, k⟩ := p
              by_cases hlt : y.2.val < k.val
              · exact hacc y.1 y.2 (by rw [hg₂]; simp [hlt])
              · have := hacc u k (by rw [hg₂]; simp [hlt])
                omega
        · exact hle y hy
      · intro u k hk
        subst hk
        by_cases hlt : x.2.val < k.val
        · have := hacc x.1 x.2 (by rw [hg₂]; simp [hlt])
          omega
        · exact hacc u k (by rw [hg₂]; simp [hlt])

/-- Two slots the context identifies (`eqIdx`) are of one class. -/
theorem classRep_eq_of_eqIdx {ctx : Ctx Sig} {a b : TimeMetaId}
    (h : Constraint.eqIdx a b ∈ ctx) :
    classRep (slotClasses ctx) a.val = classRep (slotClasses ctx) b.val := by
  unfold Constraint.eqIdx at h
  split at h
  · exact classRep_eq_of_tEq h
  · exact (classRep_eq_of_tEq h).symm

/-- **Two loggings of one term after the definitions are of one class**, where the merges of
the criteria are done (`mergePairs` is empty): each is identified with the oldest logging of
the term (`eqIdx`). -/
theorem classRep_eq_of_logged {ctx : Ctx Sig}
    {logged : List (Sig.GTermPattern × Sig.GTermPattern × TimeMetaId)}
    (hm : mergePairs ctx logged = []) {r t₁ t₂ : Sig.GTermPattern} {s₁ s₂ : TimeMetaId}
    (h₁ : (r, t₁, s₁) ∈ logged) (h₂ : (r, t₂, s₂) ∈ logged) :
    classRep (slotClasses ctx) s₁.val = classRep (slotClasses ctx) s₂.val := by
  -- the oldest logging of `r`
  let S := (logged.filter fun x => x.1 == r).map (·.2)
  have hS : S ≠ [] := by
    intro h
    have : (t₁, s₁) ∈ S := List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h₁, by simp⟩, rfl⟩
    rw [h] at this
    cases this
  -- the least slot among the loggings of `r`
  obtain ⟨⟨t₀, i₀⟩, hmem₀', hle₀⟩ : ∃ y ∈ S, ∀ x ∈ S, y.2.val ≤ x.2.val := by
    have hsome := foldl_oldest_isSome (g := fun m (x : Sig.GTermPattern × TimeMetaId) =>
      match m with
      | some (u, k) => if x.2.val < k.val then some (x.1, x.2) else some (u, k)
      | none => some (x.1, x.2)) (fun _ => rfl) (fun _ _ _ => rfl) S none (fun _ => hS)
    obtain ⟨⟨t, i⟩, hti⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hmem, hle, -⟩ := foldl_oldest (fun _ => rfl) (fun _ _ _ => rfl) S none t i hti
    exact ⟨(t, i), hmem.resolve_right (by simp), hle⟩
  obtain ⟨x₀, hx₀, hx₀e⟩ := List.mem_map.mp hmem₀'
  obtain ⟨hx₀l, hx₀r⟩ := List.mem_filter.mp hx₀
  -- every logging of `r` is in the oldest one's class
  have key : ∀ t s, (r, t, s) ∈ logged →
      classRep (slotClasses ctx) s.val = classRep (slotClasses ctx) i₀.val := by
    intro t s hs
    have hle : i₀.val ≤ s.val :=
      hle₀ (t, s) (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hs, by simp⟩, rfl⟩)
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · -- an older logging exists: the merge identifies them
      have hx₀o : x₀.2 ∈ (logged.filter fun x => x.1 == r && decide (x.2.2.val < s.val)).map
          (·.2) := List.mem_map.mpr ⟨x₀, List.mem_filter.mpr ⟨hx₀l, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨hx₀r, ?_⟩
            rw [hx₀e]; exact hlt⟩, rfl⟩
      have := List.filterMap_eq_nil_iff.mp hm _ hs
      dsimp only at this
      split at this
      · rename_i t' i' hf
        obtain ⟨hmem', hle', -⟩ := foldl_oldest (by intro _; rfl) (by intro _ _ _; rfl) _ none t' i'
          hf
        have hmem'' := hmem'.resolve_right (by simp)
        obtain ⟨y, hy, hye⟩ := List.mem_map.mp hmem''
        obtain ⟨hyl, hyr⟩ := List.mem_filter.mp hy
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hyr
        have hi' : i' = i₀ := by
          have h1 : i'.val ≤ i₀.val := by
            have := hle' x₀.2 hx₀o
            rw [hx₀e] at this
            exact this
          have h2 : i₀.val ≤ i'.val := by
            have := hle₀ y.2 (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hyl, by
              simp [hyr.1]⟩, rfl⟩)
            rw [hye] at this
            exact this
          cases i'; cases i₀
          simp only at h1 h2
          congr 1
          omega
        subst hi'
        split at this
        · rename_i hc
          exact (classRep_eq_of_eqIdx (List.contains_iff_mem.mp hc)).symm
        · cases this
      · rename_i hnone
        have h' : ∀ o : Option (Sig.GTermPattern × TimeMetaId), o.isSome = true → o = none →
            False := fun o h1 h2 => by subst h2; cases h1
        exact (h' _ (foldl_oldest_isSome (by intro _; rfl) (by intro _ _ _; rfl) _ none
          (fun _ h => by rw [h] at hx₀o; cases hx₀o)) hnone).elim
    · have : s = i₀ := by cases s; cases i₀; simp only at heq; rw [heq]
      rw [this]
  rw [key _ _ h₁, key _ _ h₂]

end Merges

/-! ## Two observed `KU` of one value are one term -/

section Faithful

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **An observed `KU` of the leaf's expansion is a logging the merges read**
(`Resolved.logged`), under what the definitions resolve its term to. -/
theorem mem_logged {c : Sig.GTermPattern} {s : TimeMetaId}
    (h : Constraint.formula (.atom true (.action (.KU c) s)) ∈ readCtx X) :
    ((leafView registry X cert).res c, c, s) ∈ (Resolved.of registry (readCtx X)).logged := by
  unfold Resolved.of
  rw [readCtx_readCtx]
  exact List.mem_filterMap.mpr ⟨(.KU c, s), List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

/-- The term of an observed `KU` of the leaf is within the construction's names, and applies no
destructor. -/
theorem SolvedPre.ku_arg (h : SolvedPre registry X cert) {c : Sig.GTermPattern}
    {s : TimeMetaId} (hX : Constraint.formula (.atom true (.action (.KU c) s)) ∈ X) :
    PatWithin (openBase registry X) (usedNames registry X) c ∧
      c.constructorOnly = true := by
  refine ⟨patWithin_of_constraintArgs registry hX (by
    simp [constraintArgs, formulaArgs, actionArgs]), ?_⟩
  have hp : (GActionPattern.KU c).passes ShapeTest.scope = true := h.shape _ hX
  exact GTermPattern.constructorOnly_of_scope (by simpa using hp)

/-- **Two patterns of the leaf with one value modulo the theory under the construction's
valuation are equal as open terms after the definitions**, where the construction's names are
faithful and the carrier is generic (`TermFacts.generic`): the valuation is the resolution under
the names of the open variables (`eval_valuation_leaf`), and two resolved patterns of one normal
form there are equal as open terms (`openEq_of_evalT_openNames`). -/
theorem SolvedPre.res_openEq_of_evalT (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) {c u : Sig.GTermPattern}
    (hcw : PatWithin (openBase registry X) (usedNames registry X) c)
    (hcc : c.constructorOnly = true)
    (huw : PatWithin (openBase registry X) (usedNames registry X) u)
    (huc : u.constructorOnly = true)
    (hcu : registry.theory.normTerm (c.eval (valuation registry X)) =
      registry.theory.normTerm (u.eval (valuation registry X))) :
    openEq registry.theory ((leafView registry X cert).res c)
      ((leafView registry X cert).res u) = true := by
  have hsh : Passes ShapeTest.scope (readCtx X) := h.shape.expand
  have hw : ∀ d ∈ readCtx X, ∀ p ∈ constraintArgs d,
      PatWithin (openBase registry X) (usedNames registry X) p :=
    fun d hd p hp => patWithin_of_mem_readCtx registry hd hp
  have hdefsW : ∀ d ∈ ctxDefs registry.theory (readCtx X),
      PatWithin (openBase registry X) (usedNames registry X) d.2 :=
    patWithin_ctxDefs registry.theory fun a b hab =>
      ⟨hw _ hab a (by simp [constraintArgs, formulaArgs]),
        hw _ hab b (by simp [constraintArgs, formulaArgs])⟩
  rw [eval_valuation_leaf, eval_valuation_leaf] at hcu
  exact openEq_of_evalT_openNames h.generic hfaith
    (hsh.resolveN_constructorOnly registry.theory _ hcc)
    (hsh.resolveN_constructorOnly registry.theory _ huc)
    (patWithin_resolveN hdefsW _ c hcw) (patWithin_resolveN hdefsW _ u huw) hcu

/-- **Two patterns of the leaf with one value under the construction's valuation are one after
the definitions**, where the construction's names are faithful: they are equal as open terms after
the definitions (`SolvedPre.res_openEq_of_evalT`), and two patterns without destructors equal as
open terms are one where normalization commutes with every constructor
(`GTermPattern.eq_of_evalT_eq`).  Under a theory the first half holds alone, and the merges
compare normal forms (`SolvedPre.normRes_eq_of_eval`); the criteria the built trace meets on a
structural carrier read this one, with the carrier's facts (`TermFacts`). -/
theorem SolvedPre.res_eq_of_eval (h : SolvedPre registry X cert) (hT : TermFacts registry)
    (hfaith : OpenNamesFaithful registry X) {c u : Sig.GTermPattern}
    (hcw : PatWithin (openBase registry X) (usedNames registry X) c)
    (hcc : c.constructorOnly = true)
    (huw : PatWithin (openBase registry X) (usedNames registry X) u)
    (huc : u.constructorOnly = true)
    (hcu : registry.theory.normTerm (c.eval (valuation registry X)) =
      registry.theory.normTerm (u.eval (valuation registry X))) :
    (leafView registry X cert).res c = (leafView registry X cert).res u := by
  have hsh : Passes ShapeTest.scope (readCtx X) := h.shape.expand
  have hopen := h.res_openEq_of_evalT hfaith hcw hcc huw huc hcu
  exact GTermPattern.eq_of_evalT_eq hT.constructorsNormal
    (hsh.resolveN_constructorOnly registry.theory _ hcc)
    (hsh.resolveN_constructorOnly registry.theory _ huc) fun θ => openEq_sound _ hopen θ

/-- **A metavariable or a fresh name.** -/
@[expose] def isFreshAtom : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ => true
  | _ => false

/-- **Two metavariables or fresh names equal as open terms are one**, on every carrier: their
encodings are fresh names, which normalization fixes (`GTheory.atomsFixed`), a metavariable's above
every fresh name the two patterns mention. -/
theorem eq_of_openEq_of_isFreshAtom (T : GTheory Sig) {p q : Sig.GTermPattern}
    (hp : isFreshAtom p = true) (hq : isFreshAtom q = true) (h : openEq T p q = true) :
    p = q := by
  have hfr := T.atomsFixed.1
  unfold openEq at h
  rw [decide_eq_true_eq] at h
  cases p with
  | metaVar a =>
      cases q with
      | metaVar b =>
          simp only [GTermPattern.encodeMetas, hfr, GTerm.fresh.injEq, GTerm.freshCeil,
            Nat.add_left_cancel_iff] at h
          rw [show a = b from by cases a; cases b; simp_all]
      | fresh n =>
          simp only [GTermPattern.encodeMetas, hfr, GTerm.fresh.injEq,
            GTerm.freshCeil] at h
          omega
      | _ => simp [isFreshAtom] at hq
  | fresh n =>
      cases q with
      | metaVar b =>
          simp only [GTermPattern.encodeMetas, hfr, GTerm.fresh.injEq,
            GTerm.freshCeil] at h
          omega
      | fresh m =>
          simp only [GTermPattern.encodeMetas, hfr, GTerm.fresh.injEq] at h
          rw [h]
      | _ => simp [isFreshAtom] at hq
  | _ => simp [isFreshAtom] at hp

/-- **A pattern the leaf sorts fresh resolves to a metavariable or a fresh name**, where the check
finds its sort met (the condition on equations and sorts). -/
theorem SolvedPre.isFreshAtom_of_isFresh (h : SolvedPre registry X cert) {p : Sig.GTermPattern}
    (hp : Constraint.termCondition (.isFresh p) ∈ X) :
    isFreshAtom ((leafView registry X cert).res p) = true := by
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hp rfl)
  have hsort : sortMet (leafView registry X cert) (.isFresh p) = true := by
    cases hm : sortMet (leafView registry X cert) (.isFresh p)
    · simp [hm] at this
    · rfl
  simp only [sortMet] at hsort
  split at hsort <;> simp_all [isFreshAtom]

/-- **The merges read an observed `KU` of the leaf** after the definitions, in normal form
(`Resolved.loggedN`). -/
theorem mem_loggedN_leaf {c : Sig.GTermPattern} {s : TimeMetaId}
    (h : Constraint.formula (.atom true (.action (.KU c) s)) ∈ readCtx X) :
    (normNodeTerm registry.theory ((leafView registry X cert).res c), c, s) ∈
      (Resolved.of registry (readCtx X)).loggedN := by
  refine List.mem_map.mpr ⟨_, mem_logged (registry := registry) (cert := cert) h, ?_⟩
  unfold Resolved.of
  rw [readCtx_readCtx]

/-- The names a carrier whose facts say that normalization commutes with every constructor keeps
(`TermFacts.constructorsNormal`). -/
theorem TermFacts.namesKept (hT : TermFacts registry) :
    registry.theory.NamesKept :=
  .of_normArgwise hT.constructorsNormal

/-- The construction laws of a carrier whose facts say that normalization commutes with every
constructor (`TermFacts.constructorsNormal`). -/
theorem TermFacts.constructionLaws (hT : TermFacts registry) :
    registry.theory.ConstructionLaws :=
  .of_normArgwise hT.constructorsNormal

/-- The merges in normal form are done where they are done as the definitions leave the terms,
over a carrier whose facts say that normalization commutes with every constructor. -/
theorem SolvedPre.mergesN (h : SolvedPre registry X cert) (hT : TermFacts registry)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).logged = []) :
    mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [] :=
  (mergePairs_loggedN_iff hT.constructorsNormal h.shape).mpr hm

/-- **Two observed `KU` of the leaf of one value under the construction's valuation are one after
the definitions in normal form**, on every generic carrier that invents no name and normalizes a
term without destructors into one at its arities, where the construction's names are faithful:
they are equal as open terms after the definitions (`SolvedPre.res_openEq_of_evalT`), so they have
one open normal form (`normPat_eq_of_openEq`), which is how the engine reads them
(`normNodeTerm_eq_normPat`). -/
theorem SolvedPre.normRes_eq_of_eval (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) {c u : Sig.GTermPattern} {s₁ s₀ : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action (.KU c) s₁)) ∈ X)
    (hu : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hval : registry.theory.normTerm (c.eval (valuation registry X)) =
      registry.theory.normTerm (u.eval (valuation registry X))) :
    normNodeTerm registry.theory ((leafView registry X cert).res c) =
      normNodeTerm registry.theory ((leafView registry X cert).res u) := by
  obtain ⟨hcw, hcc⟩ := h.ku_arg hc
  obtain ⟨huw, huc⟩ := h.ku_arg hu
  have hopen := h.res_openEq_of_evalT hfaith hcw hcc huw huc hval
  have hco : ∀ {p : Sig.GTermPattern} {s : TimeMetaId},
      Constraint.formula (.atom true (.action (.KU p) s)) ∈ X →
      normNodeTerm registry.theory ((leafView registry X cert).res p) =
        normPat registry.theory ((leafView registry X cert).res p) := fun hp => by
    have hps : (GActionPattern.KU _).passes ShapeTest.scope = true := h.shape _ hp
    exact normNodeTerm_eq_normPat hK hL
      (h.shape.expand.resolveN_constructorOnly registry.theory _
        (GTermPattern.constructorOnly_of_scope (by simpa using hps)))
      (h.shape.expand.resolveN_wellFormed registry.theory _
        (GTermPattern.wellFormed_of_scope (by simpa using hps)))
  rw [hco hc, hco hu]
  exact normPat_eq_of_openEq hopen

/-- **Two observed `KU` of the leaf of one value are of one class**, where the merges are done and
the construction's names are faithful, on every generic carrier that invents no name and
normalizes a term without destructors into one at its arities: they are of one term after the
definitions in normal form (`SolvedPre.normRes_eq_of_eval`), which the merges compare and
identify (`classRep_eq_of_logged`). -/
theorem SolvedPre.classRep_eq_of_ku (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    {c u : Sig.GTermPattern} {s₁ s₀ : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action (.KU c) s₁)) ∈ X)
    (hu : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hval : registry.theory.normTerm (c.eval (valuation registry X)) =
      registry.theory.normTerm (u.eval (valuation registry X))) :
    classRep (slotClasses (readCtx X)) s₁.val = classRep (slotClasses (readCtx X)) s₀.val := by
  have hres := h.normRes_eq_of_eval hfaith hK hL hc hu hval
  have h₁ := mem_loggedN_leaf (registry := registry) (cert := cert) (Ctx.mem_expand_of_mem hc rfl)
  have h₂ := mem_loggedN_leaf (registry := registry) (cert := cert) (Ctx.mem_expand_of_mem hu rfl)
  rw [hres] at h₁
  exact classRep_eq_of_logged hm h₁ h₂

end Faithful

/-! ## The step of a class without a node -/

section Stepless

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig} {cert : Certificate Sig}

/-- **The first action a class without a node observes is a `KU`**, the leaf's, where the check's
condition on observed actions holds: any other action at a slot without a step is a goal. -/
theorem SolvedPre.stepless_action (h : SolvedPre registry X cert) {r : Nat}
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none) {A : GActionPattern Sig}
    (hA : classAction? (readCtx X) (leafView registry X cert).cls r = some A) :
    ∃ u s₀, A = .KU u ∧ Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X ∧
      classRep (slotClasses (readCtx X)) s₀.val = r := by
  obtain ⟨c, hc, hcA⟩ := List.exists_of_findSome?_eq_some hA
  cases c with
  | formula φ =>
      cases φ with
      | atom b a =>
          cases b <;> cases a <;> simp only [reduceCtorEq] at hcA
          rename_i A' s₀
          split at hcA
          · rename_i hrep
            cases hcA
            have hrep' : classRep (slotClasses (readCtx X)) s₀.val = r := by
              simpa [View.of] using hrep
            -- a slot of a class without a step
            have hsa : (leafView registry X cert).stepAt s₀ = none := by
              unfold View.stepAt
              rw [Option.map_eq_none_iff]
              have : (leafView registry X cert).rep s₀ = r := hrep'
              rw [this]
              exact hnone
            have hact := h.noActionFailure
            rw [actionFailure_eq, Option.map_eq_none_iff] at hact
            have := List.findSome?_eq_none_iff.mp hact _ hc
            simp only [hsa] at this
            cases A with
            | KU u =>
                refine ⟨u, s₀, rfl, ?_, hrep'⟩
                rcases formula_of_mem_readCtx hc with hX | ⟨i, j, hij⟩
                · exact hX
                · cases hij
            | _ => simp at this
          · cases hcA
      | _ => simp at hcA
  | _ => simp at hcA

/-- **No node's step logs the `KU` that a class without a node observes**, where the merges are
done and the construction's names are faithful: the node's slot observes the action
(`ActionsUnified`), of the same value, so in the same class (`SolvedPre.classRep_eq_of_ku`),
which has no node. -/
theorem SolvedPre.not_logged_by_node (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = []) {r : Nat}
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none)
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hr : classRep (slotClasses (readCtx X)) s₀.val = r)
    {s₁ : TimeMetaId} {m : Checker.Node Sig} (hn : Constraint.node s₁ m ∈ X)
    {q : Sig.GTermPattern} (hq : GActionPattern.KU q ∈ m.rule.rule.actions)
    (hval : ((GActionPattern.KU q).subst m.σ).evalT registry.theory
        (valuation registry X) =
      (GActionPattern.KU u).evalT registry.theory (valuation registry X)) : False := by
  obtain ⟨C, hC, hAC⟩ := hau s₁ m hn _ (List.mem_map.mpr ⟨_, hq, rfl⟩)
  have hev := hAC _ h.unifies
  cases C with
  | KU c =>
      simp only [GAction.subst, GActionPattern.evalT, GAction.eval,
        registry.theory.normAction_eq, GAction.mapTerms, GAction.KU.injEq] at hev
      simp only [GAction.subst, GActionPattern.evalT, GAction.eval,
        registry.theory.normAction_eq, GAction.mapTerms, GAction.KU.injEq] at hval
      rw [hev] at hval
      have hcls := h.classRep_eq_of_ku hfaith hK hL hm hC hs₀ hval
      -- the node is a step of the class
      have hst := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
        (mem_withNodes_of_node (cert := cert) hn)
      rw [hcls, hr] at hst
      exact absurd (List.find?_eq_none.mp hnone _ hst) (by simp)
  | _ =>
      simp [GAction.subst, GActionPattern.evalT, GAction.eval,
        registry.theory.normAction_eq, GAction.mapTerms] at hev

/-- **The step of a class without a node is the attacker's derivation of the `KU` it observes**
(`kuStep`), of a term no node's step generates, where the merges are done and the construction's
names are faithful: `loggingStep` finds no copy of a node's step that logs it
(`SolvedPre.not_logged_by_node`), and the step is of a rule of the registry. -/
theorem SolvedLaid.stepless_kuStep (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = []) {r : Nat}
    (hr : r ∈ laidOrder X)
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none) {A : GActionPattern Sig}
    (hA : classAction? (readCtx X) (leafView registry X cert).cls r = some A) :
    ∃ u s₀ t, A = .KU u ∧ Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X ∧
      classRep (slotClasses (readCtx X)) s₀.val = r ∧
      (GActionPattern.KU u).evalT registry.theory (valuation registry X) = .KU t ∧
      (nodeNames registry X cert).contains t = false ∧
      SolvedForm.classStep registry X cert r = SolvedForm.kuStep registry t := by
  obtain ⟨u, s₀, rfl, hs₀, hrep⟩ := h.stepless_action hnone hA
  have hcs := classStep_action hnone hA
  have hrule : (registry.rules[(SolvedForm.classStep registry X cert r).rule]?).isSome = true :=
    h.rules _ (List.mem_of_getElem? (laidTrace_getElem? hr))
  rw [hcs] at hrule ⊢
  rcases loggingStep_cases registry (nodeSteps registry X cert) (nodeNames registry X cert)
      ((GActionPattern.KU u).evalT registry.theory (valuation registry X)) with
    hn | ⟨t, ht, htk, hk⟩ | hc
  · rw [hn] at hrule
    simp [noStep] at hrule
  · exact ⟨u, s₀, t, rfl, hs₀, hrep, ht, htk, hk⟩
  · -- a copy of a node's step logs it: impossible
    exfalso
    have hlog := logsB_loggingStep hrule
    obtain ⟨e, he, heq⟩ := List.mem_map.mp hc
    rw [← heq] at hlog hrule
    unfold logsB at hlog
    obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.mp hrule
    rw [hR'] at hlog
    have hRR : R' = e.2.1 := by simpa [SolvedForm.nodeStep] using ruleIndex_spec hR'
    subst hRR
    simp only [stepView, List.contains_iff_mem, List.mem_map] at hlog
    obtain ⟨B, hB, hBv⟩ := hlog
    obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps he
    obtain ⟨m, hmX, hm'⟩ := h.node_of_mem ha
    have hRm : e.2.1 = m.rule := hRa.trans (congrArg SolvedForm.Node.rule hm')
    -- the node's action, under the leaf's valuation
    have hag : ∀ x ∈ m.rule.rule.params, registry.theory.normTerm
        ((SolvedForm.nodeStep registry (valuation registry X) e.2.1 e.2.2.2).valuation x) =
          registry.theory.normTerm ((m.σ x).eval (valuation registry X)) := by
      intro x hx
      rw [nodeStep_valuation hm' hx, hm', inst_of_paramPatterns hx]
    have hB' : B ∈ m.rule.rule.actions := hRm ▸ hB
    have hnode := node_action registry.theory hag B
      (Checker.Node.mem_params_of_action (n := m) hB')
    cases B with
    | KU q =>
        exact h.not_logged_by_node hfaith hK hL hau hm hnone hs₀ hrep hmX hB' (hnode.trans hBv)
    | _ =>
        simp [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
          GAction.mapTerms] at hBv

/-- **The `fr` in front of a class's `gen_fresh`**: the name a class without a node derives with
`gen_fresh` is one of the attacker's own the construction generates in front (`ownNamesOf`),
whose `fr` step concludes its `Fr` before every class. -/
theorem SolvedLaid.prefix_fr (h : SolvedLaid registry X cert) {r : Nat} (hr : r ∈ laidOrder X)
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none) {n : Nat}
    (hk : SolvedForm.classStep registry X cert r = SolvedForm.kuStep registry (.fresh n)) :
    ∃ p, p < (prefixSteps registry X cert).length ∧
      (traceOfD registry (laidTrace registry X cert)).conclusion? p 0 =
        some (.Fr (.fresh n)) := by
  -- the name is one the construction generates in front
  have hn : n ∈ ownNamesOf registry (layoutData registry X cert) := by
    unfold ownNamesOf
    rw [mem_sortLE, List.mem_eraseDups]
    refine List.mem_filterMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp [layoutData, hnone]⟩, ?_⟩
    have : classStepOf registry (layoutData registry X cert) r = SolvedForm.kuStep registry (.fresh n) := hk
    simp [this, SolvedForm.kuStep]
  let p := (ownNamesOf registry (layoutData registry X cert)).idxOf n
  have hp : p < (prefixSteps registry X cert).length := by
    simpa [prefixSteps, prefixOf] using List.idxOf_lt_length_of_mem hn
  have hpre : (prefixSteps registry X cert)[p]? =
      some ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩ := by
    simp [prefixSteps, prefixOf, p, List.getElem?_map,
      List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hn), List.getElem_idxOf]
  have htr : (laidTrace registry X cert)[p]? =
      some ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig), [.fresh n]⟩ := by
    rw [laidTrace_eq, List.getElem?_append_left hp, hpre]
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (h.rules _ (List.mem_of_getElem? htr))
  have hRfr : R = TextbookAttacker.fr Sig := by simpa using ruleIndex_spec hR
  subst hRfr
  have hst : stepRuleAt? registry (laidTrace registry X cert) p =
      some (TextbookAttacker.fr Sig, ⟨ruleIndex registry (decide <| · = TextbookAttacker.fr Sig),
        [.fresh n]⟩) := by
    simp [stepRuleAt?, htr, hR]
  refine ⟨p, hp, ?_⟩
  rw [h.conclusion?_eq hst]
  obtain ⟨hfr, -⟩ := registry.theory.atomsFixed
  simp [conclusionsOf, TextbookAttacker.fr, GFactPattern.evalT, GFact.eval,
    registry.theory.normFact_eq, GFact.mapTerms, StepD.valuation, hfr]

/-- **The premises of the attacker's derivation of a term**, at the position of a class whose
step it is: none for a public name, the `Fr` of a fresh name, the `KU` of the arguments of an
application. -/
theorem SolvedLaid.kuStep_premise? (h : SolvedLaid registry X cert) {r : Nat}
    (hr : r ∈ laidOrder X) {t : Sig.GTerm} (hk : SolvedForm.classStep registry X cert r = SolvedForm.kuStep registry t)
    {l : Nat} {f : GFact Sig}
    (hf : (traceOfD registry (laidTrace registry X cert)).premise?
      (laidPos registry X cert r) l = some f) :
    (∃ n, t = .fresh n ∧ l = 0 ∧ f = .Fr (.fresh n)) ∨
      ∃ g args, t = .func g args ∧ l < Sig.funArity g ∧
        f = .KU (registry.theory.normTerm (args.getD l (.const ""))) := by
  obtain ⟨R, hR, hst⟩ := h.stepAt (cert := cert) hr
  rw [hk] at hR hst
  rw [h.premise?_eq hst] at hf
  obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
  cases t with
  | metaVar e => exact e.elim
  | const c =>
      have := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at this
      subst this
      simp [premisesOf, AttackerRules.pub] at hf
  | fresh n =>
      have := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at this
      subst this
      simp only [premisesOf, AttackerRules.genFresh, List.map_cons, List.map_nil] at hf
      cases l with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
          subst hf
          refine .inl ⟨n, rfl, rfl, ?_⟩
          simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
            GFact.mapTerms, SolvedForm.kuStep, StepD.valuation, hfr]
      | succ l => simp at hf
  | func g args =>
      have := ruleIndex_spec hR
      simp only [decide_eq_true_eq] at this
      right
      refine ⟨g, args, rfl, ?_⟩
      simp only [premisesOf, this, AttackerRules.kuApplyRule, List.map_map,
        List.getElem?_map] at hf
      by_cases hl : l < Sig.funArity g
      · rw [List.getElem?_range hl, Option.map_some, Option.some.injEq] at hf
        subst hf
        refine ⟨hl, ?_⟩
        simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
          GFact.mapTerms, SolvedForm.kuStep, StepD.valuation]
      · rw [List.getElem?_eq_none (by simpa using hl)] at hf
        cases hf

/-- The value of an observed `KU` under the construction's valuation, as a fact's term. -/
theorem ku_evalT_term {T : GTheory Sig} {u : Sig.GTermPattern} {tv : Sig.TermValuation}
    {x : Sig.GTerm} (h : (GActionPattern.KU u).evalT T tv = .KU x) :
    T.normTerm (u.eval tv) = x := by
  simpa [GActionPattern.evalT, GAction.eval, T.normAction_eq, GAction.mapTerms] using h

/-- **A class's `gen_fresh` takes its `Fr` at no other position of the trace**: another class
without a node that takes it derives the same name, so it observes a `KU` of the same value, in
the same class (`SolvedPre.classRep_eq_of_ku`); and
a node's step that takes it has an edge from a node's `fr` (the check's condition on supplies,
and only `fr` concludes `Fr`), whose step generates the name, which no class's derivation
takes (`SolvedLaid.stepless_kuStep`). -/
theorem SolvedLaid.genFresh_alone (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hu : EdgesUnified registry.theory X) (hsup : unsuppliedOccurrences X = [])
    (hfrfr : registry.frOnlyFromFr) {r : Nat}
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hrep : classRep (slotClasses (readCtx X)) s₀.val = r) {n : Nat}
    (hv : (GActionPattern.KU u).evalT registry.theory (valuation registry X) =
      .KU (.fresh n))
    (htaken : (nodeNames registry X cert).contains (.fresh n) = false) {j' l' : Nat}
    (hf' : (traceOfD registry (laidTrace registry X cert)).premise? j' l' =
      some (.Fr (.fresh n))) :
    j' = laidPos registry X cert r ∧ l' = 0 := by
  obtain ⟨hfr, -⟩ := registry.theory.atomsFixed
  obtain ⟨r', hr', rfl, ⟨e', he'⟩ | ⟨hnone', A', hA'⟩⟩ := h.class_of_premise? hf'
  · -- a node's step: its `Fr` has an edge from a node's `fr`, which generates the name
    exfalso
    obtain ⟨s₁, m, hm₁, hiv⟩ := h.node_of_find? he'
    rw [← hiv] at hf'
    obtain ⟨P, hP⟩ : ∃ P, m.rule.rule.premises[l']? = some P := by
      cases hP : m.rule.rule.premises[l']? with
      | none =>
          obtain ⟨st, hst, -⟩ := h.stepOfNode hm₁
          rw [h.premise?_eq hst, premisesOf, List.getElem?_map, hP] at hf'
          cases hf'
      | some P => exact ⟨P, rfl⟩
    have hf'' := hf'
    rw [h.node_premise? hm₁ hP] at hf''
    have hb : byEdge (P.subst m.σ) = true := by
      cases P <;> simp_all [GFact.subst, GFactPattern.evalT, GFact.eval,
        registry.theory.normFact_eq, GFact.mapTerms, byEdge]
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp
      (SolvedLaid.edge_entry (registry := registry) (cert := cert) hsup hm₁ hP hb)
    have hk : e.1 = ((laidRealization registry X cert).iv s₁, l') := by
      simpa using List.find?_some he
    obtain ⟨a, k, t, l'', hedge, rfl⟩ := mem_laidEdges (List.mem_of_find?_eq_some he)
    simp only [Prod.mk.injEq] at hk
    obtain ⟨ht, rfl⟩ := hk
    rw [← ht] at hf'
    have hc := h.edge_conclusion hu hedge hf'
    obtain ⟨n', -, -, -, hn', -⟩ := hu a k t l'' hedge
    obtain ⟨st, hst, -⟩ := h.stepOfNode hn'
    have hc' := hc
    rw [h.conclusion?_eq hst, conclusionsOf, List.getElem?_map] at hc'
    obtain ⟨C, hC, hCv⟩ := Option.map_eq_some_iff.mp hc'
    have hRreg : n'.rule ∈ registry.rules := by
      unfold stepRuleAt? at hst
      obtain ⟨st', -, hR⟩ := Option.bind_eq_some_iff.mp hst
      obtain ⟨R', hR', h'⟩ := Option.map_eq_some_iff.mp hR
      cases h'
      exact List.mem_of_getElem? hR'
    cases C with
    | Fr c =>
        have hfrR := hfrfr _ hRreg c (List.mem_of_getElem? hC)
        -- the step at the source is a node's step, of `fr`
        have ha : a ∈ X.flatMap Constraint.freeSlots :=
          List.mem_flatMap.mpr ⟨_, hedge, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
        have hra := rep_mem_laidOrder ha
        rw [laidRealization_iv ha, stepRuleAt?_laidPos hra] at hst
        obtain ⟨R₀, hR₀, hst₀⟩ := Option.map_eq_some_iff.mp hst
        simp only [Prod.mk.injEq] at hst₀
        obtain ⟨rfl, hsteq⟩ := hst₀
        -- the class has a node: its step is a node's
        obtain ⟨e₀, he₀⟩ : ∃ e₀, (leafView registry X cert).steps.find?
            (·.1 == classRep (slotClasses (readCtx X)) a.val) = some e₀ := by
          have hmem := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
            (mem_withNodes_of_node (cert := cert) hn')
          cases hf0 : (leafView registry X cert).steps.find?
              (·.1 == classRep (slotClasses (readCtx X)) a.val) with
          | none => exact absurd (List.find?_eq_none.mp hf0 _ hmem) (by simp)
          | some e₀ => exact ⟨e₀, rfl⟩
        have hcs := classStep_node he₀
        have hcopy : st ∈ nodeSteps registry X cert := by
          rw [← hsteq, hcs]
          exact List.mem_map.mpr ⟨e₀, List.mem_of_find?_eq_some he₀, rfl⟩
        -- it generates the name
        have hname : (GTerm.fresh n) ∈ nodeNames registry X cert := by
          refine List.mem_flatMap.mpr ⟨st, hcopy, ?_⟩
          rw [← hsteq, hR₀, hsteq]
          rw [hfrR] at hC ⊢
          simp only [stepView, TextbookAttacker.fr, List.map_cons, List.map_nil,
            List.filterMap_cons, List.filterMap_nil]
          cases k with
          | zero =>
              have hcx : c = GTermPattern.x := by simpa [TextbookAttacker.fr] using hC.symm
              subst hcx
              simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
                GFact.mapTerms, GFact.Fr.injEq] at hCv
              simp only [GActionPattern.evalT, GAction.eval,
                registry.theory.normAction_eq, GAction.mapTerms, List.mem_singleton]
              exact hCv.symm
          | succ k => simp [TextbookAttacker.fr] at hC
        rw [List.contains_iff_mem.mpr hname] at htaken
        cases htaken
    | _ =>
        simp [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
          GFact.mapTerms] at hCv
  · -- another class without a node: one class
    obtain ⟨u', s₀', t', rfl, hs₀', hrep', hv', -, hk'⟩ :=
      h.stepless_kuStep hfaith hK hL hau hm hr' hnone' hA'
    rcases h.kuStep_premise? hr' hk' hf' with ⟨n', rfl, rfl, hfn⟩ | ⟨g, args, -, -, hfg⟩
    · simp only [GFact.Fr.injEq, GTerm.fresh.injEq] at hfn
      subst hfn
      have h1 := ku_evalT_term hv
      have h2 := ku_evalT_term hv'
      have := h.classRep_eq_of_ku hfaith hK hL hm hs₀ hs₀' (h1.trans h2.symm)
      rw [hrep, hrep'] at this
      exact ⟨by rw [this], rfl⟩
    · cases hfg

/-- **No step of a solved leaf concludes the `KU` that a class without a node observes**, where
the merges are done and every rule that concludes a `KU` logs it (`GRuleRegistry.kuLogged`): the
check compares the conclusions in normal form, and a conclusion of the class's term in normal form
has its value (`normTerm_eval_normNodeTerm`), so the node's step would log it too
(`SolvedPre.not_logged_by_node`). -/
theorem SolvedPre.not_concluded (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (hnodes : NodesOfRegistry registry X) {r : Nat}
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none)
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hr : classRep (slotClasses (readCtx X)) s₀.val = r) :
    (leafView registry X cert).concluded (.KU ((leafView registry X cert).res u)) = false := by
  refine Bool.eq_false_iff.mpr fun hc => ?_
  erw [View.of_concluded] at hc
  obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp hc
  obtain ⟨rr, hxs⟩ := View.mem_steps_of_mem_distinctSteps hx
  obtain ⟨ha, hRa, -, -⟩ := View.mem_nodes_of_mem_steps hxs
  obtain ⟨m, hmX, hm'⟩ := h.node_of_mem ha
  simp only at ha hRa hm'
  have hRm : x.2.1 = m.rule := hRa.trans (congrArg SolvedForm.Node.rule hm')
  simp only [View.conclusions, List.contains_iff_mem, List.mem_map] at hxc
  obtain ⟨C, hC, hCe⟩ := hxc
  rw [hRm] at hC
  cases C with
  | KU q =>
      have hq := hkl _ (hnodes _ _ hmX) q hC
      refine h.not_logged_by_node hfaith hK hL hau hm hnone hs₀ hr hmX hq ?_
      -- the logged action's value is the class's `KU`'s: the two are one in normal form
      have hsub : q.subst x.2.2.inst = q.subst m.σ := by
        refine GTermPattern.subst_congr q fun y hy => ?_
        rw [hm']
        exact inst_of_paramPatterns (Checker.Node.mem_params_of_conclusion (n := m) hC y
          (by simpa [GFact.metas] using hy))
      simp only [GFact.subst] at hCe
      rw [hsub] at hCe
      simp only [View.normFact, View.resFact, resolveFact, GFact.subst,
        GFactPattern.normNode, GFact.KU.injEq] at hCe
      have hval : ∀ p, registry.theory.normTerm (p.eval (valuation registry X)) =
          registry.theory.normTerm ((normNodeTerm registry.theory
            ((leafView registry X cert).res p)).eval (openNames registry X)) := fun p => by
        rw [normTerm_eval_normNodeTerm, eval_valuation_leaf]
        rfl
      simp only [GAction.subst, GActionPattern.evalT, GAction.eval,
        registry.theory.normAction_eq, GAction.mapTerms, GAction.KU.injEq]
      rw [hval, hval u]
      congr 2
      rw [View.res, resolveN_eq_subst]
      exact hCe
  | _ => simp [View.normFact, View.resFact, resolveFact, GFact.subst,
      GFactPattern.normNode] at hCe

/-- An `orElse` that is `none` has a first option that is `none`. -/
theorem orElse_eq_none_left {α : Type} {o : Option α} {f : Unit → Option α}
    (h : o.orElse f = none) : o = none := by
  cases o <;> simp_all [Option.orElse]

/-- The heads the criteria split are argument-wise over a carrier whose facts say every
constructor is (`TermFacts.argwise`). -/
theorem TermFacts.splitArgwise (hT : TermFacts registry)
    {D : CriteriaData Sig} : SplitArgwise registry D :=
  .of_argwise hT.argwise

/-- **The `KU` of an application that a class without a node observes is, after the definitions,
an application of a head the criteria split, to patterns whose normal forms are the arguments**,
where the check's condition on attacker facts holds, on every carrier argument-wise at the heads
the criteria split (`SplitArgwise`): no step concludes the `KU` (`SolvedPre.not_concluded`), so
the check reads it as settled as a name or a variable, whose value is a name, or as an
application of a head the criteria split (`kuStanding`). -/
theorem SolvedPre.stepless_func (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (hnodes : NodesOfRegistry registry X) {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none) (hsplitA : SplitArgwise registry D) {r : Nat}
    (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none)
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hr : classRep (slotClasses (readCtx X)) s₀.val = r) {g : Sig.FunSym}
    {args : List Sig.GTerm}
    (hv : (GActionPattern.KU u).evalT registry.theory (valuation registry X) =
      .KU (.func g args)) :
    ∃ us, (leafView registry X cert).res u = .func g us ∧
      (D.transparent.contains (g, us.length) || D.unions.contains g) = true ∧
      args = us.map fun a => registry.theory.normTerm (a.eval (openNames registry X)) := by
  obtain ⟨hfr, hco⟩ := registry.theory.atomsFixed
  have hsa : (leafView registry X cert).stepAt s₀ = none := by
    unfold View.stepAt
    rw [Option.map_eq_none_iff]
    have : (leafView registry X cert).rep s₀ = r := hr
    rw [this]
    exact hnone
  have hnc := h.not_concluded hfaith hK hL hau hm hkl hnodes hnone hs₀ hr
  rw [explainedFailure_eq, Option.map_eq_none_iff] at hexpl
  have h1 := orElse_eq_none_left hexpl
  have h2 := List.findSome?_eq_none_iff.mp h1 _ hs₀
  simp only [hsa, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h2
  -- the check reads the `KU` as settled
  have hset : kuStanding registry (fun f n => D.transparent.contains (f, n) || D.unions.contains f)
      (leafView registry X cert) (readCtx X) (cert.withNodes X) ensureFuel
      ((leafView registry X cert).res u) = .settled := by
    revert h2
    cases kuStanding registry (fun f n => D.transparent.contains (f, n) || D.unions.contains f)
      (leafView registry X cert) (readCtx X) (cert.withNodes X) ensureFuel
      ((leafView registry X cert).res u) <;> simp
  -- its value, under the construction's names
  obtain ⟨-, huc⟩ := h.ku_arg hs₀
  have hres := h.shape.expand.resolveN_constructorOnly registry.theory
    ((ctxDefs registry.theory (readCtx X)).length + 1) huc
  have hv' := ku_evalT_term hv
  rw [eval_valuation_leaf] at hv'
  change registry.theory.normTerm (((leafView registry X cert).res u).eval _) = _ at hv'
  change ((leafView registry X cert).res u).constructorOnly = true at hres
  generalize (leafView registry X cert).res u = q at hv' hres hset hnc ⊢
  cases q with
  | metaVar m =>
      exfalso
      simp only [GTermPattern.eval_metaVar] at hv'
      unfold openNames at hv'
      split at hv' <;> simp [hfr, hco] at hv'
  | fresh n => simp [hfr] at hv'
  | const c => simp [hco] at hv'
  | func f us =>
      rw [show ensureFuel = 63 + 1 from rfl, kuStanding] at hset
      simp only [recordedStanding, hnc, Bool.false_eq_true, ↓reduceIte] at hset
      split at hset
      · rename_i hcond
        simp only [Bool.and_eq_true] at hcond
        rw [GTermPattern.constructorOnly_func, Bool.and_eq_true] at hres
        have hf : Sig.isDestructor f = false := by simpa using hres.1
        rw [GTermPattern.eval_func,
          registry.theory.argwise_sound f (hsplitA f _ hcond.1.1 hf)] at hv'
        simp only [GTerm.func.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        exact ⟨us, rfl, hcond.1.1, by simp [List.map_map, Function.comp_def]⟩
      · cases hset

/-- **The resolution the merges and splits read is the check's**: the definitions of the leaf's
expansion. -/
theorem resolved_res (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (X : Ctx Sig) (cert : Certificate Sig) :
    (Resolved.of registry (readCtx X)).res = (leafView registry X cert).res := by
  unfold Resolved.of
  rw [readCtx_readCtx]
  rfl

/-- **A logging the merges read is an observed `KU` of the leaf**, under what the definitions
resolve its term to. -/
theorem of_mem_logged {r t : Sig.GTermPattern} {s : TimeMetaId}
    (h : (r, t, s) ∈ (Resolved.of registry (readCtx X)).logged) :
    Constraint.formula (.atom true (.action (.KU t) s)) ∈ X ∧
      r = (leafView registry X cert).res t := by
  have hres := resolved_res registry X cert
  unfold Resolved.of at h hres
  rw [readCtx_readCtx] at h hres
  obtain ⟨⟨A, s'⟩, hA, hAe⟩ := List.mem_filterMap.mp h
  cases A with
  | KU t' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hAe
      obtain ⟨rfl, rfl, rfl⟩ := hAe
      obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp hA
      cases c with
      | formula φ =>
          cases φ with
          | atom b a =>
              cases b <;> cases a <;> simp only [reduceCtorEq, Option.some.injEq,
                Prod.mk.injEq] at hce
              obtain ⟨rfl, rfl⟩ := hce
              refine ⟨?_, by rw [← hres]⟩
              rcases formula_of_mem_readCtx hc with hX | ⟨i, j, hij⟩
              · exact hX
              · cases hij
          | _ => cases hce
      | _ => cases hce
  | _ => cases hAe

/-- A term the merge's older loggings list is logged at an older slot. -/
theorem older_logging {ctx : Ctx Sig} {j : TimeMetaId} {t' : Sig.GTermPattern}
    {F : GActionPattern Sig × TimeMetaId → Option Sig.GTermPattern}
    (h : t' ∈ (observedList ctx).filterMap F)
    (hF : ∀ A i t, F (A, i) = some t → A = .KU t ∧ i.val < j.val) :
    ∃ i, Constraint.formula (.atom true (.action (.KU t') i)) ∈ ctx ∧ i.val < j.val := by
  obtain ⟨⟨A, i⟩, hA, hAe⟩ := List.mem_filterMap.mp h
  obtain ⟨rfl, hlt⟩ := hF A i t' hAe
  obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp hA
  cases c with
  | formula φ =>
      cases φ with
      | atom b a =>
          cases b <;> cases a <;> simp only [reduceCtorEq, Option.some.injEq,
            Prod.mk.injEq] at hce
          obtain ⟨rfl, rfl⟩ := hce
          exact ⟨_, hc, hlt⟩
      | _ => cases hce
  | _ => cases hce

/-- **The arguments of a class's `KU` of a transparent application are logged before it**, by
`KU` of their values, where the eager splits and the merges are done: the oldest logging of the
`KU` in normal form after the definitions is in the class (`classRep_eq_of_logged`), so it is
read as settled too, an application of the same head (`SolvedPre.stepless_func`), to arguments of
the same values, the head being argument-wise (`SplitArgwise`); it is merged into no older one, so
it is split: the `KU` of each of its arguments is logged at a slot ordered before it
(`splitDone`). -/
theorem SolvedPre.args_logged (h : SolvedPre registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hkl : registry.kuLogged) (hnodes : NodesOfRegistry registry X) {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none) (hsplitA : SplitArgwise registry D)
    (hsplit : eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = [])
    {r : Nat} (hnone : (leafView registry X cert).steps.find? (·.1 == r) = none)
    {u : Sig.GTermPattern} {s₀ : TimeMetaId}
    (hs₀ : Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X)
    (hr : classRep (slotClasses (readCtx X)) s₀.val = r) {g : Sig.FunSym}
    {us : List Sig.GTermPattern} (hres : (leafView registry X cert).res u = .func g us)
    (htr : D.transparent.contains (g, us.length) = true) {l : Nat} (hl : l < us.length) :
    ∃ t' p j, Constraint.formula (.atom true (.action (.KU t') p)) ∈ X ∧
      registry.theory.normTerm
          (((leafView registry X cert).res t').eval (openNames registry X)) =
        registry.theory.normTerm (us[l].eval (openNames registry X)) ∧
      Constraint.ltIdx p j ∈ readCtx X ∧
      classRep (slotClasses (readCtx X)) j.val = classRep (slotClasses (readCtx X)) s₀.val := by
  have hRres := resolved_res registry X cert
  have hnorm : (Resolved.of registry (readCtx X)).norm = normNodeTerm registry.theory := by
    unfold Resolved.of; rfl
  set ρ := normNodeTerm registry.theory ((leafView registry X cert).res u) with hρ
  set loggedN := (Resolved.of registry (readCtx X)).loggedN with hloggedN
  set logged := (Resolved.of registry (readCtx X)).logged with hlogged
  have hu₀ : (ρ, u, s₀) ∈ loggedN :=
    mem_loggedN_leaf (registry := registry) (cert := cert) (Ctx.mem_expand_of_mem hs₀ rfl)
  -- the oldest logging of the term in normal form
  let S := (loggedN.filter fun x => x.1 == ρ).map (·.2)
  have hS : (u, s₀) ∈ S := List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hu₀, by simp⟩, rfl⟩
  obtain ⟨y₀, hmem₀, hle₀⟩ : ∃ y ∈ S, ∀ x ∈ S, y.2.val ≤ x.2.val := by
    have hsome := foldl_oldest_isSome (g := fun m (x : Sig.GTermPattern × TimeMetaId) =>
      match m with
      | some (u, k) => if x.2.val < k.val then some (x.1, x.2) else some (u, k)
      | none => some (x.1, x.2)) (fun _ => rfl) (fun _ _ _ => rfl) S none
      (fun _ h => by rw [h] at hS; cases hS)
    obtain ⟨⟨t, i⟩, hti⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hmem, hle, -⟩ := foldl_oldest (fun _ => rfl) (fun _ _ _ => rfl) S none t i hti
    exact ⟨(t, i), hmem.resolve_right (by simp), hle⟩
  obtain ⟨x₀, hx₀, hx₀e⟩ := List.mem_map.mp hmem₀
  obtain ⟨hx₀l, hx₀r⟩ := List.mem_filter.mp hx₀
  obtain ⟨r₀, t₀, j₀⟩ := x₀
  subst hx₀e
  simp only [beq_iff_eq] at hx₀r
  subst hx₀r
  -- its class is the class's
  have hcls := classRep_eq_of_logged hm hx₀l hu₀
  -- it is an observed `KU` of the leaf, of the same normal form
  obtain ⟨⟨r₀', t₀', j₀'⟩, hl₀, he₀⟩ := List.mem_map.mp hx₀l
  simp only [Prod.mk.injEq] at he₀
  obtain ⟨hρ₀, h₁, h₂⟩ := he₀
  rw [h₁, h₂] at hl₀
  obtain ⟨ho₀, hr₀⟩ := of_mem_logged (registry := registry) (cert := cert) hl₀
  subst hr₀
  rw [hnorm] at hρ₀
  -- the values of the two `KU`
  have hco : ((leafView registry X cert).res u).constructorOnly = true :=
    h.shape.expand.resolveN_constructorOnly registry.theory _
      (GTermPattern.constructorOnly_of_scope (h.shape _ hs₀))
  rw [hres, GTermPattern.constructorOnly_func, Bool.and_eq_true] at hco
  have hgd : Sig.isDestructor g = false := by simpa using hco.1
  have hag : registry.theory.argwise g = true := hsplitA g us.length (by rw [htr, Bool.true_or]) hgd
  have hval : ∀ p, registry.theory.normTerm (p.eval (valuation registry X)) =
      registry.theory.normTerm ((normNodeTerm registry.theory
        ((leafView registry X cert).res p)).eval (openNames registry X)) := fun p => by
    rw [normTerm_eval_normNodeTerm, eval_valuation_leaf]
    rfl
  have hv₀ : (GActionPattern.KU t₀).evalT registry.theory (valuation registry X) =
      .KU (.func g (us.map fun a => registry.theory.normTerm (a.eval (openNames registry X)))) := by
    simp only [GActionPattern.evalT, GAction.eval, registry.theory.normAction_eq,
      GAction.mapTerms, GAction.KU.injEq]
    rw [hval, hρ₀, hρ, ← hval u, eval_valuation_leaf]
    change registry.theory.normTerm (((leafView registry X cert).res u).eval _) = _
    rw [hres, GTermPattern.eval_func, registry.theory.argwise_sound g hag]
    simp [List.map_map, Function.comp_def]
  obtain ⟨us₀, hres₀, -, hargs⟩ := h.stepless_func hfaith hK hL hau hm hkl hnodes hexpl hsplitA
    hnone ho₀ (hcls.trans hr) hv₀
  have hlen : us₀.length = us.length := by
    have := congrArg List.length hargs
    simp only [List.length_map] at this
    omega
  -- the eager split of it is done
  have hcond : (D.transparent.isEmpty && D.unions.isEmpty) = false := by
    have : D.transparent ≠ [] := fun h' => by rw [h'] at htr; cases htr
    simp [List.isEmpty_iff, this]
  unfold eagerSplitMoves at hsplit
  dsimp only at hsplit
  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hsplit
  have hentry := List.filterMap_eq_nil_iff.mp hsplit _ hl₀
  dsimp only at hentry
  have htapp : transparentApp registry D ((leafView registry X cert).res t₀) = true := by
    rw [hres₀]
    simp only [transparentApp, Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
    refine ⟨⟨(g, us₀.length), ?_, rfl, rfl⟩, hag⟩
    rw [hlen]
    exact List.contains_iff_mem.mp htr
  simp only [htapp, ↓reduceIte] at hentry
  -- it is merged into no older logging
  have hnot : kuMergedAway registry D (readCtx (readCtx X)) t₀ j₀ = false := by
    refine Bool.eq_false_iff.mpr fun hma => ?_
    unfold kuMergedAway at hma
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
      List.contains_iff_mem, List.any_eq_true, beq_iff_eq] at hma
    obtain ⟨-, hne, hold⟩ := hma
    -- an older logging of the term in normal form
    have key : ∀ t' i, Constraint.formula (.atom true (.action (.KU t') i)) ∈ readCtx X →
        i.val < j₀.val →
        normNodeTerm registry.theory ((leafView registry X cert).res t') = ρ → False := by
      intro t' i hc hlt hrt
      have hl' := mem_loggedN_leaf (registry := registry) (cert := cert) hc
      rw [hrt] at hl'
      have := hle₀ (t', i) (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hl', by simp⟩, rfl⟩)
      simp only at this
      omega
    have hrn : ∀ t'', resolveNorm registry.theory (ctxDefs registry.theory (readCtx X)) t'' =
        normNodeTerm registry.theory ((leafView registry X cert).res t'') := fun t'' => by
      rw [← Resolved.of_norm_res, hnorm, hRres]
    rcases hold with hold | ⟨t', ht', hrt⟩
    · obtain ⟨i, hc, hlt⟩ := older_logging hold (by
        intro A i t hAt
        cases A with
        | KU t'' =>
            simp only at hAt
            split at hAt
            · rename_i hcnd
              simp only [Option.some.injEq] at hAt
              subst hAt
              simp only [decide_eq_true_eq] at hcnd
              exact ⟨rfl, hcnd.1⟩
            · cases hAt
        | _ => simp at hAt)
      rw [readCtx_readCtx, readCtx_readCtx] at hc
      exact key t₀ i hc hlt hρ₀
    · obtain ⟨i, hc, hlt⟩ := older_logging ht' (by
        intro A i t hAt
        cases A with
        | KU t'' =>
            simp only at hAt
            split at hAt
            · rename_i hcnd
              simp only [Option.some.injEq] at hAt
              subst hAt
              simp only [decide_eq_true_eq] at hcnd
              exact ⟨rfl, hcnd.1⟩
            · cases hAt
        | _ => simp at hAt)
      rw [readCtx_readCtx, readCtx_readCtx] at hc
      refine key t' i hc hlt ?_
      rw [← hρ₀, ← hrn, ← hrn]
      simpa [readCtx_readCtx] using hrt
  have hdone := ite_eq_right_iff.mp hentry
  simp only [hnot, Bool.not_false, Bool.and_true, Bool.not_eq_true', reduceCtorEq,
    imp_false, Bool.not_eq_false] at hdone
  -- the split's pattern, and the argument at `l`
  have hidem₀ : us₀.map (leafView registry X cert).res = us₀ := by
    have hidem := resolveN_ctxDefs_resolveN registry.theory (readCtx X) t₀
    change (leafView registry X cert).res ((leafView registry X cert).res t₀) =
      (leafView registry X cert).res t₀ at hidem
    rw [hres₀, View.res, resolveN_func_map] at hidem
    simp only [GTerm.func.injEq, true_and] at hidem
    exact hidem
  obtain ⟨a, hargs', hra⟩ : ∃ as : List Sig.GTermPattern,
      splitDone (Resolved.of registry (readCtx X)).res (readCtx (readCtx X)) logged
        (.func g as) j₀ = true ∧ as.map (leafView registry X cert).res = us₀ := by
    cases t₀ with
    | func g' as₀ =>
        have hres₀' := hres₀
        rw [View.res, resolveN_func_map] at hres₀'
        simp only [GTerm.func.injEq] at hres₀'
        obtain ⟨rfl, hmap⟩ := hres₀'
        exact ⟨as₀, hdone, hmap⟩
    | _ =>
        rw [hres₀] at hdone
        exact ⟨us₀, hdone, hidem₀⟩
  have hlen' : l < a.length := by rw [← hlen, ← hra] at hl; simpa using hl
  unfold splitDone at hargs'
  have hall := List.all_eq_true.mp hargs' _ (List.getElem_mem hlen')
  unfold kuLoggedBefore at hall
  obtain ⟨⟨r', t', p⟩, hp, hpc⟩ := List.any_eq_true.mp hall
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, readCtx_readCtx] at hpc
  obtain ⟨hr', hlt⟩ := hpc
  obtain ⟨hX, hr't⟩ := of_mem_logged (registry := registry) (cert := cert) hp
  refine ⟨t', p, j₀, hX, ?_, hlt, hcls⟩
  have hul : us₀[l]'(by rw [hlen]; exact hl) = (leafView registry X cert).res a[l] := by
    subst hra
    simp
  rw [← hr't, hr', hRres, ← hul]
  have := congrArg (fun L => L[l]?) hargs
  simp only [List.getElem?_map, List.getElem?_eq_getElem hl,
    List.getElem?_eq_getElem (show l < us₀.length by rw [hlen]; exact hl), Option.map_some,
    Option.some.injEq] at this
  exact this.symm

/-- **What the replay reads of the classes without a node holds** (`SteplessSupplied`), at a leaf
that passes the check's conditions on supplies, observed actions, attacker facts, pairing and
merges, whose names are faithful, with the invariant's actions and edges, on a registry whose
rules that conclude or log a `KU` log or conclude it, where only `fr` concludes `Fr`: the step of
such a class is the attacker's derivation of its `KU` (`SolvedLaid.stepless_kuStep`); a `gen_fresh`
takes the `Fr` of the name in front (`SolvedLaid.prefix_fr`), at no other position
(`SolvedLaid.genFresh_alone`); a construction rule takes the `KU` of the arguments, which the
criteria's split logs before the class (`args_logged`) by steps that conclude them
(`SolvedLaid.ku_concluded`). -/
theorem SolvedLaid.steplessSupplied (h : SolvedLaid registry X cert)
    (hfaith : OpenNamesFaithful registry X) (hK : registry.theory.NamesKept)
    (hL : registry.theory.ConstructionLaws) (hau : ActionsUnified registry.theory X)
    (hu : EdgesUnified registry.theory X)
    (hm : mergePairs (readCtx X) (Resolved.of registry (readCtx X)).loggedN = [])
    (hsup : unsuppliedOccurrences X = []) (hfrfr : registry.frOnlyFromFr)
    (hkl : registry.kuLogged) (hkc : registry.kuConcluded) (hnodes : NodesOfRegistry registry X)
    {D : CriteriaData Sig}
    (hexpl : explainedFailure registry D (leafView registry X cert) X
      (cert.withNodes X) = none)
    (hunions : D.unions = []) (hsplitA : SplitArgwise registry D)
    (hsplit : eagerSplitMoves registry D (readCtx X) (Resolved.of registry (readCtx X)) = []) :
    SteplessSupplied registry X cert := by
  -- the step of a class without a node with a premise is the derivation of its `KU`
  have hstep : ∀ r ∈ laidOrder X, (leafView registry X cert).steps.find? (·.1 == r) = none →
      ∀ l f, (traceOfD registry (laidTrace registry X cert)).premise?
        (laidPos registry X cert r) l = some f →
      ∃ u s₀ t, Constraint.formula (.atom true (.action (.KU u) s₀)) ∈ X ∧
        classRep (slotClasses (readCtx X)) s₀.val = r ∧
        (GActionPattern.KU u).evalT registry.theory (valuation registry X) = .KU t ∧
        (nodeNames registry X cert).contains t = false ∧
        SolvedForm.classStep registry X cert r = SolvedForm.kuStep registry t := by
    intro r hr hnone l f hf
    cases hA : classAction? (readCtx X) (leafView registry X cert).cls r with
    | none =>
        exfalso
        obtain ⟨R, hR, hst⟩ := h.stepAt (cert := cert) hr
        rw [classStep_dummy hnone hA] at hR hst
        rw [h.premise?_eq hst] at hf
        have := ruleIndex_spec hR
        simp only [decide_eq_true_eq] at this
        subst this
        rw [premisesOf_fr] at hf
        cases hf
    | some A =>
        obtain ⟨u, s₀, t, -, hs₀, hrep, hv, ht, hk⟩ :=
          h.stepless_kuStep hfaith hK hL hau hm hr hnone hA
        exact ⟨u, s₀, t, hs₀, hrep, hv, ht, hk⟩
  refine ⟨fun r hr hnone l f hf => ?_, fun r hr hnone l f hf hlin j' l' hf' => ?_⟩
  · obtain ⟨u, s₀, t, hs₀, hrep, hv, -, hk⟩ := hstep r hr hnone l f hf
    rcases h.kuStep_premise? hr hk hf with ⟨n, rfl, rfl, rfl⟩ | ⟨g, args, rfl, hl, rfl⟩
    · -- the `Fr` of a name in front
      obtain ⟨p, hp, hc⟩ := h.prefix_fr hr hnone hk
      exact ⟨p, 0, by unfold laidPos; omega, hc⟩
    · -- the `KU` of an argument, logged before the class
      obtain ⟨us, hres, htr, rfl⟩ :=
        h.stepless_func hfaith hK hL hau hm hkl hnodes hexpl hsplitA hnone hs₀ hrep hv
      simp only [hunions, List.contains_nil, Bool.or_false] at htr
      -- the application is at its arity
      have hp : (GActionPattern.KU u).passes ShapeTest.scope = true := h.shape _ hs₀
      have huw : u.wellFormed = true := GTermPattern.wellFormed_of_scope (by simpa using hp)
      have hwf := h.shape.expand.resolveN_wellFormed registry.theory
        ((ctxDefs registry.theory (readCtx X)).length + 1) huw
      change ((leafView registry X cert).res u).wellFormed = true at hwf
      rw [hres] at hwf
      simp only [GTerm.wellFormed, Bool.and_eq_true, beq_iff_eq] at hwf
      have hlen : l < us.length := by rw [hwf.1]; exact hl
      obtain ⟨t', p, j, hX, hrt, hlt, hcls⟩ := h.args_logged hfaith hK hL hau hm hkl hnodes hexpl
        hsplitA hsplit hnone hs₀ hrep hres htr hlen
      obtain ⟨k, hc⟩ := h.ku_concluded hkc hX
      refine ⟨(laidRealization registry X cert).iv p, k, ?_, ?_⟩
      · have hj : j ∈ X.flatMap Constraint.freeSlots :=
          freeSlot_mem_of_mem_readCtx hlt (by simp [Constraint.ltIdx, Constraint.freeSlots,
            NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas])
        have := h.lt_of_ltIdx hlt
        rw [laidRealization_iv hj, hcls, hrep] at this
        exact this
      · rw [hc]
        simp only [GFactPattern.evalT, GFact.eval, registry.theory.normFact_eq,
          GFact.mapTerms, GFact.KU.injEq, Option.some.injEq]
        rw [eval_valuation_leaf]
        change registry.theory.normTerm (((leafView registry X cert).res t').eval _) = _
        rw [hrt]
        simp [List.getD_eq_getElem?_getD, hlen, registry.theory.normTerm_idempotent]
  · obtain ⟨u, s₀, t, hs₀, hrep, hv, ht, hk⟩ := hstep r hr hnone l f hf
    rcases h.kuStep_premise? hr hk hf with ⟨n, rfl, rfl, rfl⟩ | ⟨g, args, rfl, hl, rfl⟩
    · exact h.genFresh_alone hfaith hK hL hau hm hu hsup hfrfr hs₀ hrep hv ht hf'
    · simp at hlin

end Stepless

end Tamalean.Metatheory.Refutation.SolvedForm
