module

import Tamalean.Metatheory.Search.SearchInstances
public import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.MatchModuloShapes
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
* the solution of an equation in a group, and a linear move, take normal forms of a quotient of
  the equation's sides (`dac_of_mem_groupEquationMoves`, `dac_of_mem_linearMoves`), and a
  cancellation parts of their normal forms (`dac_of_mem_ringCancelMoves`);
* a split by variants splits the sides of an equation of the context, an application inside
  one or inside the term of a sort condition, or the term of a `KU` it observes or a node reads
  (`dac_of_mem_variantEquationMoves`, `passes_of_mem_occursTargetsOf`,
  `passes_of_mem_groupTargets`, `passes_of_mem_openPremises`, `passes_of_mem_loggedKUGoals`).

Every other move supplies no data of its own; the walk over the generators
(`dataPasses_of_mem_rankedMoves`, `MoveWalk.lean`) puts the cases together.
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

omit [Destructors Sig.toGTermSignature] in
/-- **A quotient by a factor passes a test of leaves** where the term does: its leaves are the
term's, and the product's unit has none. -/
theorem passes_ringQuotient {P : ShapeTest Sig} (hP : ∀ f n, P.app f n = true)
    {R : SymbolRing Sig.toGTermSignature} {c : Sig.GTermPattern} :
    ∀ {p q : Sig.GTermPattern}, ringQuotient R c p = some q → p.passes P = true →
      q.passes P = true := by
  intro p q h hp
  fun_induction ringQuotient R c p generalizing q
  all_goals try simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals try subst h
  all_goals try simp only [GTermPattern.passes_func, hP, Bool.true_and, List.all_cons,
      List.all_nil, Bool.and_true, Bool.and_eq_true, List.length_cons, List.length_nil] at hp ⊢
  all_goals try exact hp.1
  all_goals try exact hp.2
  all_goals try exact hp
  · rename_i f x y _ _ _ _ ihx ihy
    cases hx : ringQuotient R c x with
    | some x' =>
        simp only [hx, Option.map_some] at h
        cases h
        simp [GTermPattern.passes_func, hP, ihx hx hp.1, hp.2]
    | none =>
        simp only [hx, Option.map_none] at h
        obtain ⟨y', hy, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [GTermPattern.passes_func, hP, ihy hy hp.2, hp.1]
  · rename_i f x y _ _ _ ihx ihy
    obtain ⟨x', hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y', hy, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [GTermPattern.passes_func, hP, ihx hx hp.1, ihy hy hp.2]
  · rename_i f x _ _ ihx
    obtain ⟨x', hx, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [GTermPattern.passes_func, hP, ihx hx hp]

/-- **A cancellation has no public name with a prime**, over a carrier with the shape law, on a
context that passes the scope's tests: its quotients are parts of normal forms of the equation's
sides (`normPat_kept`), with the product's unit. -/
theorem dac_of_mem_ringCancelMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {r : Reduction Sig} (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (h : r ∈ ringCancelMoves registry ctx) :
    r.dataPasses (.concrete GTerm.unprimed) = true := by
  unfold ringCancelMoves at h
  obtain ⟨R, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨l, r'⟩, hlr, h⟩ := List.mem_flatMap.mp h
  have he := hd.kept _ (eq_mem_of_mem_eqTermList (List.mem_filter.mp hlr).1)
  simp only [Constraint.passes, NNFFormula.passes, FormulaAtom.toTrace, TraceFormula.passes,
    Bool.and_eq_true] at he
  have hn : ∀ p : Sig.GTermPattern, p.passes ShapeTest.kept = true →
      (normPat registry.theory p).passes (.concrete GTerm.unprimed) = true := fun p hp =>
    unprimed_of_kept (normPat_kept hlaw hp)
  obtain ⟨c, -, h⟩ := List.mem_filterMap.mp h
  split at h
  · rename_i a b ha hb
    cases h
    simp only [Reduction.dataPasses, Bool.and_eq_true]
    exact ⟨passes_ringQuotient (fun _ _ => rfl) ha (hn _ he.1),
      passes_ringQuotient (fun _ _ => rfl) hb (hn _ he.2)⟩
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

/-- **A linear move supplies data without a public name with a prime**, over a carrier with the
shape law, on a context that passes the scope's tests: powers of atoms of a normal form of a
quotient of the sides of an equation of the context (`linearMove_dataPasses`, `normPat_kept`). -/
theorem dac_of_mem_linearMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {r : Reduction Sig} (hlaw : registry.theory.ShapeLaw)
    (hd : Passes ShapeTest.scope ctx) (hr : r ∈ linearMoves registry ctx) :
    r.dataPasses (.concrete GTerm.unprimed) = true := by
  obtain ⟨G, hG, l, r', hlr, sorted, defined, hm⟩ := mem_linearMoves hr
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

/-- **Every move the search takes supplies data without a public name with a prime**, on a context
that passes the scope's tests, over a carrier with the shape law (`dataPasses_of_mem_rankedMoves`):
the instances the saturation proposes bind parts of the context or of normal forms of its
patterns (`dac_of_saturationMove?`), the solution of an equation in a group and a linear move are
normal forms of its patterns (`dac_of_mem_groupEquationMoves`, `dac_of_mem_linearMoves`), a
cancellation in a ring supplies parts of them (`dac_of_mem_ringCancelMoves`), and a split by
variants splits its terms (`dac_of_mem_variantEquationMoves`, `passes_of_mem_openPremises`,
`passes_of_mem_loggedKUGoals`). -/
theorem dac_of_mem_acceptedMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (hlaw : registry.theory.ShapeLaw) (hd : Passes ShapeTest.scope ctx)
    (h : m ∈ acceptedMoves registry D ctx memo next) :
    m.1.dataPasses (.concrete GTerm.unprimed) = true := by
  refine dataPasses_of_mem_rankedMoves (fun _ hr _ => dac_of_mem_variantEquationMoves hd.unprimed hr)
    (fun t _ ht hk _ => ?_) (fun _ _ _ hr _ => dac_of_saturationMove? hlaw hd hr)
    (fun _ hr _ => (List.mem_append.mp hr).elim (dac_of_mem_groupEquationMoves hlaw hd)
      (dac_of_mem_ringCancelMoves hlaw hd))
    (fun _ hr _ => dac_of_mem_linearMoves hlaw hd hr) (List.mem_filter.mp h).1
  have : t.passes (.concrete GTerm.unprimed) = true := ht.elim
    (fun ⟨_, h⟩ => passes_of_mem_openPremises hd.unprimed h)
    (fun ⟨_, h⟩ => passes_of_mem_loggedKUGoals hd.unprimed.expand h)
  simp [(kuSplit?_eq hk).1, Reduction.dataPasses, this]

end SearchNames

/-- **What the search's leaves read of the carrier**: its shape law, so that the search's moves
at a context that passes the scope's tests supply data without a public name with a prime
(`SearchFacts.dataPass`), and the leaves the search reaches are contexts the checker reaches
(`SearchNamesUnprimed.of_scope`, `SearchReachable.reached`).  Over a structural carrier without a
group it holds (`SearchFacts.of_structural`). -/
structure SearchFacts (registry : GRuleRegistry Sig) [RegistryCarrier registry] : Prop where
  /-- **The carrier's shape law** (`GTheory.ShapeLaw`): normalizing a term without a destructor
  and a public name with a prime gives one, and the operations of its groups are no destructors.
  So the data the search computes with the normalizer, the solution of an equation in a group, the
  quotients of a cancellation in a ring and the instances matched modulo the theory, have no public
  name with a prime where the context has none (`SearchFacts.dataPass`).  Read by
  `SearchNamesUnprimed.of_scope`. -/
  shapes : registry.theory.ShapeLaw

/-- **The search's moves supply data without a public name with a prime** at a context that
passes the scope's tests, over a carrier with the shape law
(`SearchNames.dac_of_mem_acceptedMoves`):
the saturation binds parts of the context or of normal forms of its patterns, the solution of an
equation in a group is a normal form of such patterns, a cancellation in a ring supplies parts of
them, and a split by variants splits terms of the context. -/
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
