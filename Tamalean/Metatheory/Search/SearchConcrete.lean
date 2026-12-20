module

import Tamalean.Metatheory.Search.SearchInstances
public import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.MatchModuloShapes
import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.FormulaMoves
import Tamalean.Metatheory.Search.Invariant.GuardSim
import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.OccursStops

/-!
# The search's moves supply no name with a prime where the context has none

The contexts the checker reaches (`Reached`) follow only the reductions whose data pass the shape
tests of the scope (`Reduction.dataPasses`, `ShapeTest.scope`), among them that no public name
has a prime: a test of the leaves (`ShapeTest.concrete GTerm.unprimed`).  The search's filter asks
the other two of the bindings of an instance, the term an equation of a group is solved for and
the sides of a split by variants (`acceptedMoves`), not this one.  This module shows that every
move the search takes passes it at a context that passes the scope's tests, over a carrier with
the shape law (`GTheory.ShapeLaw`, `dac_of_mem_acceptedMoves`), so that the leaves the search
reaches are contexts the checker reaches (`SearchReachable.reached`, which takes this as
`SearchNamesUnprimed`, proved in `Completeness.lean` from the scope).

The search builds its data from the context, and from normal forms of its patterns, which the
shape law says have no such name where the patterns have none:

* the saturation binds a guard's variables to parts of the context's observations and facts,
  after its definitions too, and, over a carrier matched modulo the theory, to parts of their
  normal forms (`dac_of_saturationMove?`, with `MatchModuloShapes.lean`);
* the solution of an equation in a group is the normal form of a quotient of the equation's
  sides (`dac_of_mem_groupEquationMoves`);
* a split by variants splits the sides of an equation of the context, an application inside
  one or inside the term of a sort condition, or the term of a `KU` it observes or a node reads
  (`dac_of_mem_variantEquationMoves`, `passes_of_mem_occursTargetsOf`,
  `passes_of_mem_groupTargets`, `dac_of_kuSplit?`).

Every other generator supplies no data of its own, as `AttackerMoves.lean` and
`FormulaMoves.lean` show of destructors, tier by tier.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {test : Sig.GTerm → Bool}

namespace SearchNames

open Tamalean.Metatheory.Refutation.Search.FormulaMoves
  Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.SearchInstances

/-! ## The saturation's bindings -/

/-- A formula of the list the saturation reads is a formula of the context. -/
theorem formula_mem_of_mem_formulaList {ctx : Ctx Sig} {φ : NNFFormula Sig}
    (h : φ ∈ formulaList ctx) : Constraint.formula φ ∈ ctx := by
  obtain ⟨c, hc, hcφ⟩ := List.mem_filterMap.mp h
  split at hcφ
  · cases hcφ; exact hc
  · cases hcφ

/-- **What a guard can match passes the test**, where the context and its definitions do: an
observation of the context, or the same after the definitions. -/
theorem reuseObs_passes {P : ShapeTest Sig} {rc : Ctx Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hrc : Passes P (readCtx rc)) (hdefs : DefsPasses P defs)
    {o : GActionPattern Sig × TimeMetaId × Bool} (h : o ∈ reuseObs rc defs n) :
    o.1.passes P = true := by
  unfold reuseObs at h
  dsimp only at h
  obtain ⟨⟨A, s⟩, hAs, ho⟩ := List.mem_flatMap.mp h
  have hA : A.passes P = true := by
    obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hAs
    split at hcs
    · cases hcs; exact hrc _ hc
    · cases hcs
  dsimp only at ho
  split at ho
  · rw [List.mem_singleton.mp ho]; exact hA
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · exact hA
    · exact resolveAct_passes hdefs n hA

/-- **The matching of action guards binds patterns that pass the test**, from bindings that do,
for guards that do, against observations that do: syntactically, or, by `modE`, against their
normal forms, which pass the test too, where `modE` keeps the test. -/
theorem findGuardMatch_passes {P : ShapeTest Sig} {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α}
    {a : α}
    (hobs : ∀ o ∈ obs, o.1.passes P = true ∧ ∀ An ∈ o.2.2, An.get.passes P = true)
    (hmodE : ∀ G An σ, G.passes P = true → An.passes P = true → σ.Passes P →
      ∀ σ' ∈ modE G An σ, σ'.Passes P) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ G ∈ gs, G.1.passes P = true) →
      σ.Passes P → findGuardMatch obs modE same p gs σ ρ = some a →
      ∃ σ' ρ', p σ' ρ' = some a ∧ σ'.Passes P
  | [], σ, ρ, _, hσ, h => ⟨σ, ρ, by simpa [findGuardMatch] using h, hσ⟩
  | (G, i) :: gs, σ, ρ, hgs, hσ, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hA, hAn⟩ := hobs _ hmem
      have hG : G.passes P = true := hgs _ List.mem_cons_self
      have hgs' : ∀ G ∈ gs, G.1.passes P = true := fun G hG => hgs G (List.mem_cons_of_mem _ hG)
      dsimp only at hA hAn h
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ₁, hσ₁, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_passes hobs hmodE gs _ _ hgs'
            (matchActionPat_passes hσ₁ hA hσ) hσ'
        · obtain ⟨An', rfl, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ₁, hσ₁, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_passes hobs hmodE gs _ _ hgs'
            (hmodE G An'.get σ hG (hAn An' rfl) hσ σ₁ (List.mem_filter.mp hσ₁).1) h

/-- **The matcher at an equation guard binds patterns that pass the two tests the shape law
keeps**, from bindings that do, for a guard and definitions that do, over a carrier with the shape
law: it matches a side against the other's value, as it stands or after the definitions, and,
under a carrier matched modulo the theory, the normal forms of the two at one offset modulo AC
(`normPat_kept`, `matchModAC_kept`). -/
theorem matchEqGuard_kept {T : GTheory Sig} (hlaw : T.ShapeLaw) {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsPasses ShapeTest.kept defs) {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {e : FormulaAtom Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : e.toTrace.passes ShapeTest.kept = true) (hσ : σ.Passes ShapeTest.kept)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, b.1.Passes ShapeTest.kept := by
  cases e with
  | mEq s t =>
      simp only [FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at he
      have hq : ∀ x, x = s ∨ x = t → (x.subst σ.toSubst).passes ShapeTest.kept = true ∧
          (resolveN defs n (x.subst σ.toSubst)).passes ShapeTest.kept = true := by
        rintro x hx
        have hx' : x.passes ShapeTest.kept = true := by
          rcases hx with rfl | rfl
          exacts [he.1, he.2]
        exact ⟨GTermPattern.passes_subst hσ.toSubst _ hx',
          hdefs.resolveN n _ (GTermPattern.passes_subst hσ.toSubst _ hx')⟩
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hσ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.mp hb
          split at hσ₁
          all_goals
            rcases List.mem_append.mp hσ₁ with hσ₁ | hσ₁
            · simp only [List.mem_eraseDups, List.mem_append, Option.mem_toList] at hσ₁
              rcases hσ₁ with hσ₁ | hσ₁
              · exact matchTermPat_passes hσ₁ (hq _ (by simp)).1 hσ
              · exact matchTermPat_passes hσ₁ (hq _ (by simp)).2 hσ
            · split at hσ₁
              · cases hσ₁
              · exact matchModAC_kept _ _ _ σ (normPat_kept hlaw (hq _ (by simp)).2)
                  (normPat_kept hlaw (hq _ (by simp)).2) hσ σ₁ (List.mem_filter.mp hσ₁).1
  | tEq i j =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hσ
      · split at h
        · cases h
          simpa using hσ
        · split at h
          · cases h
            simpa using hσ
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hσ

/-- **The matching of equation guards binds patterns that pass the two tests**, from bindings
that do, for equations and definitions that do (`matchEqGuard_kept`, at every guard the passes
read, `matchEqGuards_inv`). -/
theorem matchEqGuards_kept {T : GTheory Sig} (hlaw : T.ShapeLaw) {acs : Thunk (List Sig.FunSym)}
    {modE : Bool} {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : DefsPasses ShapeTest.kept defs) {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      σ.Passes ShapeTest.kept → (∀ a ∈ es, a.toTrace.passes ShapeTest.kept = true) →
      ∀ σ' ρ', (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ →
        σ'.Passes ShapeTest.kept :=
  fun es σ ρ hσ hes σ' ρ' h =>
    matchEqGuards_inv (E := fun a => a.toTrace.passes ShapeTest.kept = true)
      (I := fun σ _ => σ.Passes ShapeTest.kept)
      (fun _ _ _ _ he hσ hm => matchEqGuard_kept hlaw hdefs he hσ hm) es σ ρ hes hσ
      (σ', ρ') h

/-- **The guards of a guarded universal pass the test** where the formula does: they are negated
actions and equations among the disjuncts of its body. -/
theorem guardedOf_passes {P : ShapeTest Sig} {φ : NNFFormula Sig} {g : Guarded Sig}
    (h : guardedOf φ = some g) (hφ : φ.passes P = true) :
    (∀ G ∈ g.guards, G.1.passes P = true) ∧ ∀ a ∈ g.eqs, a.toTrace.passes P = true := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : body.passes P = true := by
    have : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [this]
    exact passes_peelAllAux φ [] [] hφ
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  refine ⟨fun G hG => ?_, fun a ha => ?_⟩
  · obtain ⟨d, hd, hdG⟩ := List.mem_filterMap.mp hG
    have := passes_of_mem_disjuncts body hbody d hd
    split at hdG
    · split at hdG
      · cases hdG; exact this
      · cases hdG
    · cases hdG
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
      have := passes_of_mem_disjuncts body hbody d (mem_disjuncts_of_split (.inl hd))
      rwa [negEqAtom?_some hda] at this
    · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
      have := passes_of_mem_disjuncts body hbody d (mem_disjuncts_of_split (.inr hd))
      rwa [negEqAtom?_some hda] at this

/-- **The universal as the saturation matches it passes the tests its guards pass**: its binders
are only renamed (`Guarded.toMatch`). -/
theorem toMatch_passes {P : ShapeTest Sig} {g : Guarded Sig}
    (hg : (∀ G ∈ g.guards, G.1.passes P = true) ∧ ∀ a ∈ g.eqs, a.toTrace.passes P = true)
    (modE : Bool) (k : Nat) :
    (∀ G ∈ (g.toMatch modE k).guards, G.1.passes P = true) ∧
      ∀ a ∈ (g.toMatch modE k).eqs, a.toTrace.passes P = true := by
  unfold Guarded.toMatch
  split
  · refine ⟨fun G hG => ?_, fun a ha => ?_⟩
    · obtain ⟨⟨G, i⟩, hq, rfl⟩ := List.mem_map.mp hG
      exact GActionPattern.passes_subst (fun _ => rfl) G (hg.1 _ hq)
    · simp only [Guarded.apart, List.mem_map] at ha
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      have h := hg.2 a₀ ha₀
      cases a₀ with
      | action G i =>
          exact GActionPattern.passes_subst (fun _ => rfl) G h
      | mEq s t =>
          simp only [FormulaAtom.toTrace, TraceFormula.passes, Bool.and_eq_true] at h
          simp only [FormulaAtom.subst, FormulaAtom.toTrace, TraceFormula.passes,
            Bool.and_eq_true]
          exact ⟨GTermPattern.passes_subst (fun _ => rfl) s h.1,
            GTermPattern.passes_subst (fun _ => rfl) t h.2⟩
      | tLt _ _ | tEq _ _ => rfl
  · exact hg

/-! ## The rewriting -/

/-! ## The other generators -/

/-- A move of a `filterMap` whose function yields only moves that supply no data. -/
theorem dac_of_mem_filterMap {α : Type} {f : α → Option (Reduction Sig)} {l : List α}
    {r : Reduction Sig} (hf : ∀ a r, f a = some r → r.dataPasses (.concrete test) = true)
    (h : r ∈ l.filterMap f) : r.dataPasses (.concrete test) = true := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

/-- The substitution supplies no data of its own. -/
theorem dac_of_substitutionMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : m.1.dataPasses (.concrete test) = true := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  unfold substitutionFor? at hx
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · cases hx; rfl
  · cases hx

/-- A context that passes the scope's tests passes the two tests the shape law keeps. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Passes.kept {X : Ctx Sig}
    (h : Passes ShapeTest.scope X) : Passes ShapeTest.kept X := fun c hc => by
  have := h c hc
  simp only [ShapeTest.scope, Constraint.passes_inf, Bool.and_eq_true] at this
  simp only [ShapeTest.kept, Constraint.passes_inf, Bool.and_eq_true]
  exact ⟨this.1, this.2.2⟩

/-- A pattern that passes the two tests the shape law keeps passes the test of names. -/
theorem unprimed_of_kept {p : Sig.GTermPattern} (h : p.passes ShapeTest.kept = true) :
    p.passes (.concrete GTerm.unprimed) = true := by
  rw [GTermPattern.passes_kept, Bool.and_eq_true] at h
  exact h.2

/-- The collisions supply no data of their own. -/
theorem dac_of_mem_collisionMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {b tam : Bool} {r : Reduction Sig}
    (h : r ∈ collisionMoves registry ctx next b tam) :
    r.dataPasses (.concrete test) = true := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rw [List.mem_singleton.mp h]; rfl
    · split at h
      · rw [List.mem_singleton.mp h]; rfl
      · cases h
  · obtain ⟨_, _, _, _, rfl⟩ := chainUniqueMoves_shape h
    rfl
  · obtain ⟨_, _, _, rfl⟩ := consumerCollideMoves_shape h
    rfl
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals cases h
        rfl) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl
  · obtain ⟨_, _, rfl⟩ := mem_lastEqualityMoves h; rfl

/-- The merges, the orderings and the eager splits supply no data of their own. -/
theorem dac_of_mem_eagerMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    r.dataPasses (.concrete test) = true := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl)
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact dac_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals cases h
        all_goals rfl) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        all_goals rfl) h
  · unfold eagerGroupSplitMoves at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals cases h
        rfl) h

/-- The moves on the goal's equations supply no data of their own. -/
theorem dac_of_mem_equationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : r.dataPasses (.concrete test) = true := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · unfold argwiseEquationMoves at h
    exact dac_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact dac_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact dac_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals cases h
      rfl) h

/-- **The instance the saturation proposes binds patterns without a public name with a prime**,
over a carrier with the shape law, on a context that passes the scope's tests: the guards are
matched against observations of the context, after its definitions too (`reuseObs_passes`), and,
over a carrier matched modulo the theory, against their normal forms (`matchActModE_kept`), from
bindings of the guards' free variables to their values under the definitions
(`findGuardMatch_passes`); the equation guards are matched against the value of their other side,
or modulo the theory against its normal form (`matchEqGuards_kept`).  Each keeps the two tests the
shape law keeps (`ShapeTest.kept`). -/
theorem dac_of_saturationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    r.dataPasses (.concrete GTerm.unprimed) = true := by
  have hrc : Passes ShapeTest.kept (readCtx ctx) := hd.expand.kept
  have hdefs := ctxDefs_passes registry.theory hrc
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  have hg : guardedOf φ = some g := by
    obtain ⟨φ', -, hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hg'
  have hφ : φ.passes ShapeTest.kept = true := by
    obtain ⟨φ', hφ', hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', -, heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hrc _ (formula_mem_of_mem_formulaList hφ')
  obtain ⟨hguards, heqs⟩ := toMatch_passes (guardedOf_passes hg hφ)
    (!registry.theory.constructorStructural) (apartBase next φ)
  dsimp only at h
  obtain ⟨σ', ρ', hp, hσ'⟩ := findGuardMatch_passes (P := ShapeTest.kept) (fun o ho => by
      obtain ⟨⟨A₀, s, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      have hA₀ : A₀.passes ShapeTest.kept = true :=
        reuseObs_passes (rc := readCtx ctx) (o := (A₀, s, e)) hrc.expand hdefs
          (List.mem_filter.mp ho').1
      refine ⟨hA₀, fun An hAn => ?_⟩
      dsimp only at hAn
      split at hAn
      · rw [Option.mem_def, Option.some.injEq] at hAn
        subst hAn
        exact normActPat_kept hlaw (resolveAct_passes hdefs _ hA₀)
      · cases hAn)
    (fun _ _ _ hG hAn hσ σ' hσ' => matchActModE_kept hlaw hdefs hG hAn hσ σ' hσ')
    _ _ _ hguards (fun b hb => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hb
      exact hdefs.resolveN _ _ rfl) h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  have hσ'' : σ''.Passes ShapeTest.kept :=
    matchEqGuards_kept hlaw hdefs _ σ' ρ' hσ' heqs σ'' ρ'' (by simpa using hm)
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
  obtain ⟨-, -, -, hr⟩ := hr
  cases hr
  simp only [Reduction.dataPasses, List.all_eq_true]
  intro b hb
  obtain ⟨b', hb', hbe⟩ := mem_bindingsBack hb
  rw [hbe]
  exact unprimed_of_kept (hσ'' b' hb')

/-- The saturation step supplies data without a public name with a prime, over a carrier with the
shape law, on a context that passes the scope's tests: an instance does, and a simplification in
place supplies none. -/
theorem dac_of_saturationStep? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : saturationStep? registry ctx memo next chainBound = some r) :
    r.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact dac_of_saturationMove? hlaw hd h1
  | none =>
      rw [h1] at h
      obtain ⟨_, _, rfl, -⟩ := simplifyInPlace?_spec h
      rfl

/-- An equation of the list the group moves read is one of the context. -/
theorem eq_mem_of_mem_eqTermList {ctx : Ctx Sig} {a b : Sig.GTermPattern}
    (h : (a, b) ∈ eqTermList ctx) : Constraint.formula (.atom true (.mEq a b)) ∈ ctx := by
  obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp h
  split at he
  · cases he; exact hc
  · cases he

/-- **A solution of an equation in a group has no public name with a prime**, over a carrier with
the shape law, on a context that passes the scope's tests: it is the normal form
(`normPat_kept`) of a quotient of the equation's sides by the group's operations, which are no
destructors (`GTheory.ShapeLaw.groups`). -/
theorem dac_of_mem_groupEquationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Reduction Sig} (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : r ∈ groupEquationMoves registry ctx) :
    r.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold groupEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨G, hG, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
  have he := hd.kept _ (eq_mem_of_mem_eqTermList (List.mem_filter.mp hlr).1)
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
    Bool.and_eq_true] at he
  obtain ⟨hop, hinv⟩ := hlaw.groups G hG
  have hdiv : ∀ x a b : Sig.GTermPattern, x.passes ShapeTest.kept = true →
      a.passes ShapeTest.kept = true → b.passes ShapeTest.kept = true →
      (G.divP (.func G.op [x, a]) b).passes ShapeTest.kept = true := by
    intro x a b hx ha hb
    unfold SymbolGroup.divP
    cases hi : G.inv with
    | none => simp [GTermPattern.passes_func, hop, hx, ha, hb]
    | some i =>
        simp only [hi, Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hinv
        simp [GTermPattern.passes_func, hop, hinv, hx, ha, hb]
  split at h
  · unfold groupSolutions at h
    obtain ⟨x, -, h⟩ := List.mem_filterMap.mp h
    dsimp only at h
    split at h
    · cases h
      exact unprimed_of_kept (normPat_kept hlaw (hdiv _ _ _ rfl he.2 he.1))
    · split at h
      · cases h
        exact unprimed_of_kept (normPat_kept hlaw (hdiv _ _ _ rfl he.1 he.2))
      · cases h
  · cases h

/-- A solution of an equation in a group the search takes has no public name with a prime, over a
carrier with the shape law (`dac_of_mem_groupEquationMoves`). -/
theorem dac_of_groupSolveMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : groupSolveMove? registry ctx next = some m) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold groupSolveMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hr' := dac_of_mem_groupEquationMoves hlaw hd hr
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · cases h; exact hr'
    · cases h
  · cases h

/-! ## The data of the linear moves in a group -/

section LinearShapes

variable {P : ShapeTest Sig} {G : SymbolGroup Sig.toGTermSignature}

/-- A power of a pattern that passes a test passes it, where the group's operation does. -/
theorem groupPow1_passes (hop : P.app G.op 2 = true) {p : Sig.GTermPattern}
    (hp : p.passes P = true) : ∀ n, (groupPow1 G p n).passes P = true
  | 0 => hp
  | n + 1 => by
      simp [groupPow1, GTermPattern.passes_func, hop, hp, groupPow1_passes hop hp n]

/-- A power of a pattern that passes a test passes it, where the group's operation and inverse
do. -/
theorem groupZPow_passes (hop : P.app G.op 2 = true)
    (hinv : ∀ i, G.inv = some i → P.app i 1 = true) {p : Sig.GTermPattern}
    (hp : p.passes P = true) (n : Int) : (groupZPow G p n).passes P = true := by
  unfold groupZPow
  split
  · refine groupPow1_passes hop ?_ _
    split
    · rename_i i hi
      simp [GTermPattern.passes_func, hinv i hi, hp]
    · exact hp
  · exact groupPow1_passes hop hp _

/-- A product of powers of patterns that pass a test passes it. -/
theorem groupProd_passes (hop : P.app G.op 2 = true)
    (hinv : ∀ i, G.inv = some i → P.app i 1 = true) :
    ∀ (a : Sig.GTermPattern × Int) (rest : List (Sig.GTermPattern × Int)), a.1.passes P = true →
      (∀ e ∈ rest, e.1.passes P = true) → (groupProd G a rest).passes P = true
  | a, [], ha, _ => groupZPow_passes hop hinv ha _
  | a, b :: rest, ha, hr => by
      have h1 := groupZPow_passes hop hinv ha a.2
      have h2 := groupProd_passes hop hinv b rest (hr b List.mem_cons_self) fun e he =>
        hr e (List.mem_cons_of_mem _ he)
      simp [groupProd, GTermPattern.passes_func, hop, h1, h2]

/-- An atom read off with its coefficient is an atom of the pattern. -/
theorem mem_atomsP_of_mem_groupCoefs {p : Sig.GTermPattern} {e : Sig.GTermPattern × Int}
    (h : e ∈ groupCoefs G p) : e.1 ∈ G.atomsP p := by
  unfold groupCoefs at h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  exact List.mem_eraseDups.mp ha

/-- **The data of a linear move pass a test**, where the group's operation and inverse pass it,
the normal form of the equation's quotient does, and the normal form of the unit the root writes
does: a change of variables supplies the operation and a power of a metavariable, a root a
metavariable and a product of powers of the atoms of that normal form. -/
theorem linearMove_dataPasses {T : GTheory Sig} (hop : P.app G.op 2 = true)
    (hinv : ∀ i, G.inv = some i → P.app i 1 = true) {l r : Sig.GTermPattern}
    (hn : (normPat T (G.divP l r)).passes P = true)
    (hunit : ∀ x : TermMetaId,
      (normPat T (G.divP (.metaVar x) (.metaVar x))).passes P = true)
    {sorted defined : TermMetaId → Bool} {m : Reduction Sig}
    (h : linearMove T sorted defined G l r = some m) : m.dataPasses P = true := by
  have hatom : ∀ e ∈ groupCoefs G (normPat T (G.divP l r)), e.1.passes P = true := fun e he =>
    atomsP_passes G _ hn _ (mem_atomsP_of_mem_groupCoefs he)
  unfold linearMove at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    simp [Reduction.dataPasses, hop,
      groupZPow_passes hop hinv (GTermPattern.passes_metaVar (P := P) _)]
  · rename_i x g _
    have hb : (linearRootTerm T G x g
        (linearOthers sorted (groupCoefs G (normPat T (G.divP l r))))).passes P = true := by
      have ho : ∀ e ∈ linearOthers sorted (groupCoefs G (normPat T (G.divP l r))),
          e.1.passes P = true := fun e he => hatom e (List.mem_filter.mp he).1
      generalize linearOthers sorted (groupCoefs G (normPat T (G.divP l r))) = os at ho
      match os, ho with
      | [], _ => exact hunit x
      | o :: os, ho =>
          exact groupProd_passes hop hinv _ _ (ho o List.mem_cons_self) fun e he => by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            exact ho e' (List.mem_cons_of_mem _ he')
    split at h
    · cases h
    split at h <;> cases h <;> simp [Reduction.dataPasses, hb]
  · cases h

/-- A linear move is one of an equation of the context, in a group of the carrier. -/
theorem mem_linearMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {m : Reduction Sig}
    (h : m ∈ linearMoves registry ctx) :
    ∃ G ∈ registry.theory.groups, ∃ l r, (l, r) ∈ eqTermList ctx ∧
      ∃ sorted defined, linearMove registry.theory sorted defined G l r = some m := by
  unfold linearMoves at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨G, hG, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r⟩, hlr, h⟩ := List.mem_filterMap.mp h
  split at h
  · exact ⟨G, (List.mem_filter.mp hG).1, l, r, (List.mem_filter.mp hlr).1, _, _, h⟩
  · cases h

end LinearShapes

/-- **The linear moves and the naming supply data without a public name with a prime**, over a
carrier with the shape law, on a context that passes the scope's tests: the naming supplies no
data of its own, and a linear move powers of atoms of a normal form of a quotient of the sides
of an equation of the context (`linearMove_dataPasses`, `normPat_kept`). -/
theorem dac_of_nameTermMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : nameTermMove? registry ctx next = some m) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold nameTermMove? at h
  obtain ⟨r, hr, h⟩ := List.exists_of_findSome?_eq_some h
  have hm : m.1 = r := by
    cases r <;> simp only at h <;> try cases h
    all_goals
      split at h
      · split at h
        · cases h
        · cases h; rfl
      · cases h
  rw [hm]
  rcases List.mem_append.mp (List.mem_filter.mp hr).1 with hr | hr
  · obtain ⟨G, hG, l, r', hlr, sorted, defined, hm⟩ := mem_linearMoves hr
    have he := hd.kept _ (eq_mem_of_mem_eqTermList hlr)
    simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
      Bool.and_eq_true] at he
    obtain ⟨hop, hinv⟩ := hlaw.groups G hG
    have hdiv : ∀ a b : Sig.GTermPattern, a.passes ShapeTest.kept = true →
        b.passes ShapeTest.kept = true → (G.divP a b).passes ShapeTest.kept = true := by
      intro a b ha hb
      unfold SymbolGroup.divP
      cases hi : G.inv with
      | none => simp [GTermPattern.passes_func, hop, ha, hb]
      | some i =>
          simp only [hi, Option.all_some, Bool.not_eq_eq_eq_not, Bool.not_true] at hinv
          simp [GTermPattern.passes_func, hop, hinv, ha, hb]
    exact linearMove_dataPasses rfl (fun _ _ => rfl)
      (unprimed_of_kept (normPat_kept hlaw (hdiv _ _ he.1 he.2)))
      (fun x => unprimed_of_kept (normPat_kept hlaw (hdiv _ _ rfl rfl))) hm
  · unfold nameTermMoves at hr
    dsimp only at hr
    split at hr
    · cases hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
      rfl

theorem dac_of_evaluationMove? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : evaluationMove? registry ctx next = some m) : m.1.dataPasses (.concrete test) = true := by
  unfold evaluationMove? at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, r.dataPasses (.concrete test) = true) →
      ∀ (best : Option (Reduction Sig × List (Supply × Ctx Sig))),
      (∀ b, best = some b → b.1.dataPasses (.concrete test) = true) →
      ∀ b, rs.foldl (fun best r =>
        match prunedCases registry next ctx r with
        | some cases =>
            match best with
            | some (_, least) => if cases.length < least.length then some (r, cases) else best
            | none => some (r, cases)
        | none => best) best = some b → b.1.dataPasses (.concrete test) = true := by
    intro rs
    induction rs with
    | nil => exact fun _ best hb => hb
    | cons r rs ih =>
        intro hrs best hb
        refine ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) _ fun b hb' => ?_
        have hr := hrs r List.mem_cons_self
        dsimp only at hb'
        split at hb'
        · split at hb'
          · split at hb'
            · cases hb'; exact hr
            · exact hb b hb'
          · cases hb'; exact hr
        · exact hb b hb'
  refine key _ (fun r hr => ?_) none (fun _ h => by cases h) m h
  unfold evaluationMoves at hr
  dsimp only at hr
  split at hr
  · cases hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact dac_of_mem_filterMap (fun _ _ h => by
        simp only [Option.ite_none_right_eq_some] at h
        obtain ⟨-, h⟩ := h
        cases h
        rfl) hr
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr; rfl

/-- **An atom below a group's symbols of terms that pass a shape test passes it**
(`groupTargets`): it is an atom of one of them (`atomsP_passes`). -/
theorem passes_of_mem_groupTargets {T : GTheory Sig} {P : ShapeTest Sig}
    {ps : List Sig.GTermPattern} {t : Sig.GTermPattern} (ht : t ∈ groupTargets T ps)
    (hps : ∀ p ∈ ps, p.passes P = true) : t.passes P = true := by
  obtain ⟨G, -, ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp (List.mem_filter.mp ht).1
  exact atomsP_passes G p (hps p (List.mem_filter.mp hp).1) t ht

/-- **The term of a sort condition of a context that passes a shape test passes it.** -/
theorem condPattern_passes {P : ShapeTest Sig} {ctx : Ctx Sig}
    {c : GTermCondition Sig.toGTermSignature} (hn : Passes P ctx) (hc : c ∈ sortConds ctx) :
    (condPattern c).passes P = true := by
  obtain ⟨d, hd, hdc⟩ := List.mem_filterMap.mp hc
  have hp := hn _ hd
  cases c <;> cases d <;> simp_all [Constraint.passes, GTermCondition.passes, condPattern]

/-- **A split of an equation by variants has sides without a public name with a prime**, where
the context has none: they are the sides of an equation of the context, split along argument-wise
heads (`ctxEqPairs_passes`). -/
theorem dac_of_mem_variantEquationMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {memo : Memo Sig} {r : Reduction Sig} (hn : Passes (.concrete test) ctx)
    (h : r ∈ variantEquationMoves registry ctx memo) :
    r.dataPasses (.concrete test) = true := by
  have hpairs := ctxEqPairs_passes registry.theory hn
  unfold variantEquationMoves at h
  dsimp only at h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨_, -, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals cases h
      rfl
    · obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
      obtain ⟨hl, hr⟩ := hpairs _ (List.mem_eraseDups.mp (List.mem_filter.mp hlr).1)
      rcases List.mem_append.mp h with h | h <;>
        (obtain ⟨-, h⟩ := List.mem_ite_nil_right.mp h
         rw [List.mem_singleton.mp h]; simp [Reduction.dataPasses, hl, hr])
  · -- the splits where a closer stops inside a constraint: applications of its terms after the
    -- definitions
    obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp h
    have htp : t.passes (.concrete test) = true := by
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨⟨l, r'⟩, hlr, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨hl, hr⟩ := hpairs _ (List.mem_eraseDups.mp (List.mem_filter.mp hlr).1)
        have hl' := hn.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hl
        have hr' := hn.resolveN registry.theory ((ctxDefs registry.theory ctx).length + 1) hr
        rcases List.mem_append.mp ht with ht | ht
        · exact passes_of_mem_occursTargetsOf ht hl' hr'
        · exact passes_of_mem_groupTargets ht (by simp [hl', hr'])
      · obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp ht
        exact passes_of_mem_groupTargets ht (by
          simpa using hn.resolveN registry.theory _ (condPattern_passes hn hc))
    repeat' split at h
    all_goals cases h
    simp [Reduction.dataPasses, htp]

theorem dac_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) :
    r.dataPasses (.concrete test) = true := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dac_of_mem_splitEqMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : r.dataPasses (.concrete test) = true := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; rfl

theorem dac_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : r.dataPasses (.concrete test) = true := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; rfl
  · cases h

theorem dac_of_mem_chainMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) :
    r.dataPasses (.concrete test) = true := by
  unfold chainMoves at h
  exact dac_of_mem_filterMap (fun _ _ h => by dco_cases h) h

theorem dac_of_mem_formulaMoves {T : GTheory Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ formulaMoves T ctx memo) :
    r.dataPasses (.concrete test) = true := by
  rw [formulaMoves_eq] at h
  refine dac_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  dco_cases ho

theorem dac_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : r.dataPasses (.concrete test) = true := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled ctx A s (.solveAction s A) kdF tab =
      some r → r.dataPasses (.concrete test) = true := by
    intro A s r h
    unfold originMove? at h
    dco_cases h
  rcases List.mem_append.mp h with h | h
  · exact dac_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact dac_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem dac_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : r.dataPasses (.concrete test) = true := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem dac_of_mem_producerMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    r.dataPasses (.concrete test) = true := by
  rw [producerMoves_eq] at h
  dsimp only at h
  exact dac_of_mem_filterMap (fun _ _ h => dac_premiseMove h) h

theorem dac_of_mem_chaseMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : r.dataPasses (.concrete test) = true := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves registry.theory ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → x.dataPasses (.concrete test) = true :=
    fun _ hx => dac_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins →
      x.dataPasses (.concrete test) = true :=
    fun _ hx => dac_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → x.dataPasses (.concrete test) = true := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact dac_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact dac_of_mem_falsumMoves h
  · exact dac_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem dac_of_mem_completionMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    r.dataPasses (.concrete test) = true := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by dco_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact dac_of_mem_filterMap (fun _ _ h => by
        split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h) h
  · obtain ⟨_, _, _, _, rfl⟩ := mem_groupAtomMoves h
    rfl

/-- **The split of a `KU` by variants before its chase has sides that pass the test** where its
term does: both sides are the term. -/
theorem dac_of_kuSplit? {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (ht : t.passes (.concrete test) = true) (h : kuSplit? registry D ctx memo t = some r) :
    r.dataPasses (.concrete test) = true := by
  unfold kuSplit? at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
    · cases h
      simp [Reduction.dataPasses, ht]
  · cases h

/-- The premises the search chases pass the test where the context does: they are premises of
the context's nodes. -/
theorem passes_of_mem_openPremises {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {P : ShapeTest Sig} (hn : Passes P ctx) {F : GFactPattern Sig} {s : TimeMetaId}
    (h : (F, s) ∈ openPremises registry ctx) : F.passes P = true := by
  have hocc : ∀ x ∈ stateFactList ctx, x.1.passes P = true := by
    intro x hx
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    split at hx
    · obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hx
      exact Node.premise_passes (hn _ hc) hF
    · cases hx
  have hfacts : ∀ x ∈ dedupFirst (if (solvedOccurrences ctx).isEmpty then stateFactList ctx
      else (stateFactList ctx).filter (!(solvedOccurrences ctx).contains ·)),
      x.1.passes P = true := fun x hx => by
    have := FormulaMoves.mem_of_mem_dedupFirstAux hx
    split at this
    · exact hocc x this
    · exact hocc x (List.mem_filter.mp this).1
  unfold openPremises at h
  dsimp only at h
  split at h
  · exact hfacts _ h
  · exact hfacts _ (List.mem_filter.mp h).1

/-- The `KU` goals of the context's loggings pass the test where the context does. -/
theorem passes_of_mem_loggedKUGoals {ctx : Ctx Sig} {P : ShapeTest Sig}
    (hn : Passes P (readCtx ctx)) {t : Sig.GTermPattern} {s : TimeMetaId}
    (h : (t, s) ∈ loggedKUGoals ctx (readCtx ctx)) : t.passes P = true := by
  obtain ⟨c, hc, h⟩ := List.mem_filterMap.mp h
  split at h
  · split at h
    · cases h
    · cases h
      exact hn _ hc
  · cases h

theorem dac_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (hn : Passes (.concrete test) ctx)
    (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    r.dataPasses (.concrete test) = true := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (fun _ _ => rfl)
      (fun _ _ _ hts hk => dac_of_kuSplit? (passes_of_mem_loggedKUGoals hn.expand hts) hk) h
  obtain ⟨⟨F, s⟩, hFs, h⟩ := List.mem_filterMap.mp h
  have hF := passes_of_mem_openPremises hn hFs
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      r.dataPasses (.concrete test) = true := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    · cases h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact dac_of_kuSplit? hF hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

theorem dac_of_mem_supplyMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ supplyMoves ctx) : r.dataPasses (.concrete test) = true := by
  obtain ⟨s, l, rfl⟩ := mem_supplyMoves h
  rfl

/-- **Every move of the later tiers supplies data without a public name with a prime**
(`laterTierMoves`), on a context that passes the scope's tests. -/
theorem dac_of_mem_laterTierMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (hd : Passes ShapeTest.scope ctx) (h : r ∈ laterTierMoves registry D ctx memo next) :
    r.dataPasses (.concrete GTerm.unprimed) = true :=
  of_mem_laterTierMoves (fun _ hr => dac_of_mem_variantEquationMoves hd.unprimed hr)
    (fun _ hr => dac_of_mem_completionMoves hr)
    (fun _ _ _ hr => dac_of_mem_rawAttackerMoves hd.unprimed hr)
    (fun _ _ _ hr => dac_of_mem_producerMoves hr) (fun _ hr => dac_of_mem_chainMoves hr)
    (fun _ hr => dac_of_mem_supplyMoves hr)
    (fun _ hr => by obtain ⟨_, _, rfl⟩ := mem_actionMoves hr; rfl)
    (fun _ hr => by rcases mem_explainMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
    (fun _ hr => by obtain ⟨_, _, _, -, rfl⟩ := mem_provenanceMoves hr; rfl) h

/-- **Every move `rankedMoves` offers supplies data without a public name with a prime**, on a
context that passes the scope's tests, over a carrier with the shape law: the instances the
saturation proposes bind parts of the context or of normal forms of its patterns
(`dac_of_saturationStep?`), the solution of an equation in a group is a normal form of its
patterns (`dac_of_groupSolveMove?`), a split by variants
splits its terms, and the other generators supply no data of their own. -/
theorem dac_of_mem_rankedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : m ∈ rankedMoves registry D ctx memo next) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact of_simplificationMove? (Q := fun m => m.1.dataPasses (.concrete GTerm.unprimed) = true)
      (fun _ hm => dac_of_substitutionMove? hm) (fun _ hm => dac_of_groupSolveMove? hlaw hd hm)
      (fun _ hm => hm.dataPasses _) (fun _ _ hr _ => dac_of_mem_collisionMoves hr)
      (fun _ hm => by obtain ⟨_, _, h1, -⟩ := substituteSlotMove?_spec hm; rw [h1]; rfl)
      (fun _ _ hr hm => by rw [searchAccept_fst hm]; exact dac_of_mem_eagerMoves hr)
      (fun _ _ hr _ => dac_of_mem_equationMoves hr)
      (fun _ _ hr hm => by
        rw [searchAccept_fst hm]; exact dac_of_mem_formulaMoves (List.mem_filter.mp hr).1)
      (fun _ _ hr _ => dac_of_saturationStep? hlaw hd hr) hm'
  · refine of_mem_acrossTierMoves
      (Q := fun m => m.1.dataPasses (.concrete GTerm.unprimed) = true) ?_
      (fun _ hm => dac_of_nameTermMove? hlaw hd hm) (fun _ hm => dac_of_evaluationMove? hm)
      (fun _ _ hr _ => dac_of_saturationStep? hlaw hd hr) h
    intro r m hm hr
    rw [searchAccept_fst hm]
    rcases hr with hr | hr | hr | hr
    · exact dac_of_mem_splitAtomsMoves hr
    · exact dac_of_mem_splitEqMoves hr
    · exact dac_of_mem_chaseMoves hr
    · exact dac_of_mem_laterTierMoves hd hr

/-- **Every move the search takes supplies data without a public name with a prime**, on a context
that passes the scope's tests, over a carrier with the shape law: `acceptedMoves` keeps moves of
`rankedMoves` (`dac_of_mem_rankedMoves`). -/
theorem dac_of_mem_acceptedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true :=
  dac_of_mem_rankedMoves hlaw hd (List.mem_filter.mp h).1

end SearchNames

/-- **What the search's leaves read of the carrier**: its shape law, so that the search's moves
at a context that passes the scope's tests supply data without a public name with a prime
(`SearchFacts.dataPass`), and the leaves the search reaches are contexts the checker reaches
(`SearchNamesUnprimed.of_scope`, `SearchReachable.reached`).  Over a structural carrier without a
group it holds (`SearchFacts.of_structural`). -/
structure SearchFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- **The carrier's shape law** (`GTheory.ShapeLaw`): normalizing a term without a destructor
  and a public name with a prime gives one, and the operations of its groups are no destructors.
  So the data the search computes with the normalizer, the solution of an equation in a group and
  the instances matched modulo the theory, have no public name with a
  prime where the context has none (`SearchFacts.dataPass`).  Read by
  `SearchNamesUnprimed.of_scope`. -/
  shapes : registry.theory.ShapeLaw

/-- **The search's moves supply data without a public name with a prime** at a context that
passes the scope's tests, over a carrier with the shape law
(`SearchNames.dac_of_mem_acceptedMoves`):
the saturation binds parts of the context or of normal forms of its patterns, the solution of an
equation in a group is a normal form of such patterns, and a split by variants
splits terms of the context. -/
theorem SearchFacts.dataPass {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (F : SearchFacts registry)
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {m : Reduction Sig × List (Supply × Ctx Sig)} (hd : Passes ShapeTest.scope ctx)
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true :=
  SearchNames.dac_of_mem_acceptedMoves F.shapes hd h

/-- **Over a structural carrier without a group, the search reads what it needs of the carrier**:
the carrier has the shape law (`GTheory.ShapeLaw.of_structural`). -/
theorem SearchFacts.of_structural {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hT : registry.theory.constructorStructural = true) (hg : registry.theory.groups = []) :
    SearchFacts registry where
  shapes := .of_structural hT hg

end Tamalean.Metatheory.Refutation.Search
