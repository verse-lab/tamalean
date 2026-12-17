module

public import Tamalean.Metatheory.Search.FormulasHold
import Tamalean.Metatheory.Search.SearchInstances
public import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Search.FormulaMoves
import Tamalean.Metatheory.Search.GoalReader
import Tamalean.Metatheory.Search.ReachedSound
public import Tamalean.Metatheory.Search.MatchModuloComplete
public import Tamalean.Metatheory.Search.MatchedForm

/-!
# The universals of a solved leaf on the built trace

The solved check finds no guarded universal of the leaf with a new instance at a match of its
guards (`Search.saturationMove?`, from an empty path, on the leaf, whose seeded lemmas it does not
instantiate, `exempt`).  This file proves that a guarded universal of a solved leaf then holds on
the built trace under the realization, at every value of its binders at which the saturation
reads a match (`MatchRead`).

* **The saturation reads the match.**  A run of the guards' matcher through the leaf's
  observations, each guard matched syntactically, as the observation stands or after the
  definitions, or, over a carrier that is not structural, where that fails, modulo the theory
  against the resolved observation's normal form (`SatRun`), extended to the equation guards
  (`matchEqGuards`, modulo the theory where the saturation matches modulo it), is one the
  saturation tries (`SatRun.modRun`).  It proposes nothing there (`usefulInstance_eq_false`): the
  instance it would take, with its residual as the checker writes it (`Constraint.toNormal`,
  `formula_toNormal_orList`), is not useful.
* **The instance says nothing new.**  Where the checker accepts the instance and refutes each of
  its guards, the instance is not useful only where the leaf has its residual, or one of the
  residual's disjuncts holds in the leaf (`validIn`), or a formula of the leaf covers it: each of
  the formula's disjuncts is one of the instance's body's (`coveredIn`), as the residual an earlier
  context left is.  The residual is a smaller formula of the leaf, which holds by induction, or a
  seeded lemma, which holds; a disjunct the leaf makes true holds on the built trace
  (`validIn_evalT`); a formula that covers the instance holds at one of its disjuncts, each less
  nested than the universal (`exists_of_disjuncts_mem`).  Either way a disjunct of the universal's body
  holds at the instance, and so at the binders' values, which the match gives
  (`NNFFormula.evalT_subst`).
* **The guards.**  At values at which a guard of the universal is false, its negation, a disjunct
  of the body, holds; at the others the guards hold, and the saturation reads a match there.

The saturation reads a match at every value of a universal's binders at which its guards hold on
the built trace (`MatchRead`) where the leaf observes each action guard's action at a slot of the
guard's time point (`matchRead_of_guardsObserved` in `GuardsMatch.lean` over a structural carrier,
`matchRead_of_guardsObservedN` in `GuardsMatchModulo.lean` over any other), which the trace read
off a solved leaf gives (`SolvedBuilt.guardsObservedAt`, `GuardsObserved.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.SolvedForm
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.SolvedForm

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
  Tamalean.Metatheory.Witness Tamalean.Engine.Witness

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The expansion of an expansion -/

/-- No constraint of an expansion is a node. -/
theorem isNode_of_mem_readCtx {ctx : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx ctx) :
    c.isNode = false := by
  simp only [readCtx, Ctx.expand] at hc
  split at hc
  · obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hc
    cases d with
    | node s n => simp [Constraint.expandOne] at hd
    | edge s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | chain s k t l =>
        simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl <;> rfl
    | formula _ | termCondition _
    | irreducible _ | irreducibleAC _ | last _ | solved _ =>
        rw [List.mem_singleton.mp hd]; rfl
  · rename_i hn
    cases hcn : c.isNode
    · rfl
    · exact absurd (List.any_eq_true.mpr ⟨c, hc, hcn⟩) hn

/-- The expansion of an expansion is itself: it has no node. -/
theorem readCtx_readCtx (ctx : Ctx Sig) : readCtx (readCtx ctx) = readCtx ctx :=
  Ctx.expand_eq_self fun _ hc => isNode_of_mem_readCtx hc

/-! ## A run of the guards' matcher -/

/-- **A run of the guards' matcher through observations the predicate `S` lists**
(`findGuardMatch`): each guard `G @ #i` in turn, matched syntactically against an observation
`A @ #s` of the same head, at a slot that agrees with what `#i` is bound to, from the bindings
`σ`/`ρ` to the bindings `σf`/`ρf`.  Every observation it reads is one of the context's, so the run
collects no observation still to be added. -/
inductive RealRun (S : GActionPattern Sig → TimeMetaId → Prop) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop
  | nil {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} : RealRun S [] σ ρ σ ρ
  | cons {G : GActionPattern Sig} {i : TimeMetaId} {gs : List (GActionPattern Sig × TimeMetaId)}
      {σ σ' σf : Bindings Sig} {ρ ρf : List (TimeMetaId × TimeMetaId)} {A : GActionPattern Sig}
      {s : TimeMetaId} :
      S A s → G.sameHead A = true → (ρ.all fun b => b.1 != i || b.2 == s) = true →
      matchActionPat G A σ = some σ' →
      RealRun S gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) σf ρf →
      RealRun S ((G, i) :: gs) σ ρ σf ρf

/-- **A matcher that finds nothing finds nothing at the end of any run**: where `findGuardMatch`
returns `none`, its continuation returns `none` at the bindings every run through observations of
the list ends with. -/
theorem findGuardMatch_eq_none_of_run {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α}
    {S : GActionPattern Sig → TimeMetaId → Prop}
    (hS : ∀ A s, S A s → ∃ An, (A, s, An) ∈ obs)
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : RealRun S gs σ ρ σf ρf)
    (h : findGuardMatch obs modE same p gs σ ρ = none) : p σf ρf = none := by
  induction hr with
  | nil => simpa [findGuardMatch] using h
  | @cons G i gs σ σ' σf ρ ρf A s hA hhead hρ hm _ ih =>
      apply ih
      obtain ⟨An, hmem⟩ := hS A s hA
      unfold findGuardMatch at h
      have h1 := List.findSome?_eq_none_iff.mp h _ hmem
      simp only [hhead, hρ, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        hm, Option.bind_some] at h1
      split at h1
      · cases h1
      · assumption

/-- A run through the observations of one predicate is a run through those of a larger one. -/
theorem RealRun.mono {S S' : GActionPattern Sig → TimeMetaId → Prop}
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : RealRun S gs σ ρ σf ρf)
    (hS : ∀ G ∈ gs.map Prod.fst, ∀ A s, S A s → G.sameHead A = true → S' A s) :
    RealRun S' gs σ ρ σf ρf := by
  induction hr with
  | nil => exact .nil
  | cons hA hhead hρ hm _ ih =>
      refine .cons (hS _ List.mem_cons_self _ _ hA hhead) hhead hρ hm
        (ih fun G hG => hS G (List.mem_cons_of_mem _ hG))

/-- **A run through the context's observations, each matched syntactically, is a run of the
matcher** (`ModRun`), whatever it matches modulo the theory: the matcher tries the syntactic match
first. -/
theorem RealRun.modRun {S : GActionPattern Sig → TimeMetaId → Prop}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    (hS : ∀ A s, S A s → ∃ An, (A, s, An) ∈ obs)
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : RealRun S gs σ ρ σf ρf) :
    ModRun obs modE same gs σ ρ σf ρf := by
  induction hr with
  | nil => exact .nil
  | cons hA hhead hρ hm _ ih =>
      obtain ⟨An, hmem⟩ := hS _ _ hA
      exact .syn hmem hhead hρ hm ih

/-! ## What the saturation reads -/

/-- **The observations the saturation matches a guard against, of those the context has**: each
action the context `ctx` observes, as its expansion has it, and what the definitions `defs`
resolve it to (`reuseObs`, its part of the context's own observations). -/
def ObsReal (ctx : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (A : GActionPattern Sig) (s : TimeMetaId) : Prop :=
  (A, s) ∈ observedList (readCtx ctx) ∨
    ∃ A', (A', s) ∈ observedList (readCtx ctx) ∧ A = resolveAct defs n A'

/-- An observation of the context is one the saturation reads, as it stands and after the
definitions. -/
theorem mem_reuseObs_of_obsReal {ctx : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {A : GActionPattern Sig} {s : TimeMetaId} (h : ObsReal ctx defs n A s) :
    ∃ e, (A, s, e) ∈ reuseObs ctx defs n := by
  unfold reuseObs
  simp only [List.mem_flatMap]
  rcases h with h | ⟨A', h, rfl⟩
  · by_cases hA : resolveAct defs n A = A
    · exact ⟨true, ⟨(A, s), h, by simp [hA]⟩⟩
    · exact ⟨false, ⟨(A, s), h, by simp [hA]⟩⟩
  · by_cases hA : resolveAct defs n A' = A'
    · exact ⟨true, ⟨(A', s), h, by simp [hA]⟩⟩
    · exact ⟨true, ⟨(A', s), h, by simp [hA]⟩⟩

/-- **The free variables of a guarded universal's guards**, bound to what the definitions resolve
them to, as the saturation starts its match (`saturationMove?`). -/
def guardFree (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) (g : Guarded Sig) :
    Bindings Sig :=
  (((g.guards.flatMap (fun (G, _) => G.metas) ++ g.eqs.flatMap (·.toTrace.termMetas)).filter
    fun y => !g.xs.contains y).eraseDups).map fun y => (y, resolveN defs n (.metaVar y))

/-- What the definitions resolve an action to has the action's head. -/
theorem sameHead_resolveAct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (G A : GActionPattern Sig) : G.sameHead (resolveAct defs n A) = G.sameHead A := by
  cases G <;> cases A <;> rfl

/-- **The resolved observation is one the saturation matches modulo the theory**: of each action
the context observes, `reuseObs` lists what the definitions resolve it to with the flag that marks
the entries matched modulo the theory. -/
theorem mem_reuseObs_resolved {ctx : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {A : GActionPattern Sig} {s : TimeMetaId} (h : (A, s) ∈ observedList (readCtx ctx)) :
    (resolveAct defs n A, s, true) ∈ reuseObs ctx defs n := by
  unfold reuseObs
  simp only [List.mem_flatMap]
  refine ⟨(A, s), h, ?_⟩
  by_cases hA : resolveAct defs n A = A
  · simp [hA]
  · simp [hA]

/-- **A run of the guards' matcher as the saturation reads a solved leaf**: each guard `G @ #i` in
turn, against an observation `A @ #s` of the same head at a slot that agrees with what `#i` is
bound to, from the bindings `σ`/`ρ` to `σf`/`ρf`, matched syntactically, as the observation stands
or after the definitions (`ObsReal`), or, over a carrier that is not structural, where the
syntactic match of the resolved observation fails, modulo the theory against the normal form of
the resolved observation (`matchActModE`), as `findGuardMatch` tries them. -/
inductive SatRun (T : GTheory Sig) (own : Ctx Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (xs : List TermMetaId) (capped : Bool) :
    List (GActionPattern Sig × TimeMetaId) → Bindings Sig → List (TimeMetaId × TimeMetaId) →
      Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop
  | nil {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)} :
      SatRun T own defs n xs capped [] σ ρ σ ρ
  | syn {G : GActionPattern Sig} {i : TimeMetaId} {gs : List (GActionPattern Sig × TimeMetaId)}
      {σ σ' σf : Bindings Sig} {ρ ρf : List (TimeMetaId × TimeMetaId)} {A : GActionPattern Sig}
      {s : TimeMetaId} :
      ObsReal own defs n A s → G.sameHead A = true → (ρ.all fun b => b.1 != i || b.2 == s) = true →
      matchActionPat G A σ = some σ' →
      SatRun T own defs n xs capped gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) σf ρf →
      SatRun T own defs n xs capped ((G, i) :: gs) σ ρ σf ρf
  | mod {G : GActionPattern Sig} {i : TimeMetaId} {gs : List (GActionPattern Sig × TimeMetaId)}
      {σ σ' σf : Bindings Sig} {ρ ρf : List (TimeMetaId × TimeMetaId)} {A : GActionPattern Sig}
      {s : TimeMetaId} :
      (A, s) ∈ observedList own → T.constructorStructural = false → G.sameHead A = true →
      (ρ.all fun b => b.1 != i || b.2 == s) = true →
      matchActionPat G (resolveAct defs n A) σ = none →
      σ' ∈ matchActModE T (acSymbols T) defs n xs G
        (normActPat T (resolveAct defs n (resolveAct defs n A))) σ capped →
      SatRun T own defs n xs capped gs σ' (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) σf ρf →
      SatRun T own defs n xs capped ((G, i) :: gs) σ ρ σf ρf

/-- A run of syntactic matches is a run the saturation reads. -/
theorem RealRun.satRun {T : GTheory Sig} {own : Ctx Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId} {capped : Bool}
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : RealRun (ObsReal own defs n) gs σ ρ σf ρf) :
    SatRun T own defs n xs capped gs σ ρ σf ρf := by
  induction hr with
  | nil => exact .nil
  | cons hA hhead hρ hm _ ih => exact .syn hA hhead hρ hm ih

/-- **A run the saturation reads is a run of its matcher** (`ModRun`) through observations `obs`
that list, for each guard's head, every observation as it stands and after the definitions, and,
over a carrier that is not structural, the resolved observation with its normal form. -/
theorem SatRun.modRun {T : GTheory Sig} {own : Ctx Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId} {capped : Bool}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {same : Bindings Sig → Bindings Sig → Bool}
    {gs : List (GActionPattern Sig × TimeMetaId)} {σ σf : Bindings Sig}
    {ρ ρf : List (TimeMetaId × TimeMetaId)} (hr : SatRun T own defs n xs capped gs σ ρ σf ρf)
    (hsyn : ∀ G ∈ gs.map Prod.fst, ∀ A s, ObsReal own defs n A s → G.sameHead A = true →
      ∃ An, (A, s, An) ∈ obs)
    (hmod : ∀ G ∈ gs.map Prod.fst, ∀ A s, (A, s) ∈ observedList own →
      T.constructorStructural = false → G.sameHead A = true →
      ∃ An : Thunk (GActionPattern Sig), (resolveAct defs n A, s, some An) ∈ obs ∧
        An.get = normActPat T (resolveAct defs n (resolveAct defs n A))) :
    ModRun obs (fun G An σ => matchActModE T (acSymbols T) defs n xs G An σ capped) same
      gs σ ρ σf ρf := by
  induction hr with
  | nil => exact .nil
  | syn hA hhead hρ hm _ ih =>
      obtain ⟨An, hmem⟩ := hsyn _ List.mem_cons_self _ _ hA hhead
      exact .syn hmem hhead hρ hm
        (ih (fun G hG => hsyn G (List.mem_cons_of_mem _ hG))
          (fun G hG => hmod G (List.mem_cons_of_mem _ hG)))
  | @mod G i gs σ σ' σf ρ ρf A s hA hs hhead hρ hnone hm _ ih =>
      obtain ⟨An, hmem, hAn⟩ := hmod _ List.mem_cons_self _ _ hA hs hhead
      refine .mod hmem (by rw [sameHead_resolveAct]; exact hhead) hρ (by rw [hAn]; exact hm)
        (by rw [hnone]; rfl)
        (ih (fun G hG => hsyn G (List.mem_cons_of_mem _ hG))
          (fun G hG => hmod G (List.mem_cons_of_mem _ hG)))

/-- **The saturation that proposes nothing finds no instance useful at a match it reads**: at
the end of a run of the guards' matcher as the saturation reads it (`SatRun`), on the universal
as the saturation matches it (`ga`, `Guarded.toMatch`), from the guards' free variables bound to
their values (`guardFree`), and of the extension of its bindings to the equation guards
(`matchEqGuards`, modulo the theory where the carrier is not structural, as the saturation reads
them), the instance at the bindings renamed back (`bindingsBack`), without a destructor and well
formed, as the saturation tests them, is not useful (`usefulInstance`), from an empty path, for a
universal the saturation does not exempt.  Each step of the run is one `findGuardMatch` tries: a
syntactic match, which it tries first, or, where the syntactic match of the resolved observation
fails, a match modulo the theory against its normal form (`SatRun.modRun`). -/
theorem usefulInstance_eq_false {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply}
    {capped : Bool} {exempt : List (NNFFormula Sig)}
    (h : saturationMove? registry ctx {} false next capped exempt = none)
    {φ : NNFFormula Sig} {g ga : Guarded Sig} (hφ : φ ∈ formulaList (readCtx ctx))
    (hex : exempt.contains φ = false)
    (hg : guardedOf φ = some g)
    (hga : ga = g.toMatch (!registry.theory.constructorStructural) (apartBase next φ))
    {σ₁ σ : Bindings Sig} {ρ₁ ρ : List (TimeMetaId × TimeMetaId)}
    (hrun : SatRun registry.theory (readCtx ctx) (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) ga.xs capped ga.guards
      (guardFree (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) ga) [] σ₁ ρ₁)
    (hm : (σ, ρ) ∈ matchEqGuards registry.theory (Thunk.mk fun _ => acSymbols registry.theory)
      (!registry.theory.constructorStructural) (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) ga.xs ga.is capped ga.eqs σ₁ ρ₁)
    (hco : (bindingsBack (!registry.theory.constructorStructural) (apartBase next φ) ga.xs σ).all
      (fun b => b.2.constructorOnly && b.2.wellFormed) = true) :
    usefulInstance registry next ctx φ g
      (bindingsBack (!registry.theory.constructorStructural) (apartBase next φ) ga.xs σ) ρ =
        false := by
  subst hga
  have hcl : (φ, g) ∈ (formulaList (readCtx ctx)).filterMap fun φ =>
      (guardedOf φ).map (φ, ·) := List.mem_filterMap.mpr ⟨φ, hφ, by rw [hg]; rfl⟩
  -- every guard's head is one the saturation looks for
  have hcand : ∀ G ∈ (g.toMatch (!registry.theory.constructorStructural)
      (apartBase next φ)).guards.map Prod.fst, ∀ A : GActionPattern Sig, G.sameHead A = true →
      (((formulaList (readCtx ctx)).filterMap fun φ => (guardedOf φ).map (φ, ·)).flatMap
        fun (_, g) => g.guards.map (·.1)).any (·.sameHead A) = true := by
    intro G hG A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hG
    obtain ⟨q, hq, -, hqh⟩ := Guarded.mem_toMatch_guards hp
    exact List.any_eq_true.mpr ⟨q.1, List.mem_flatMap.mpr ⟨(φ, g), hcl,
      List.mem_map_of_mem hq⟩, by rw [← hqh]; exact hA⟩
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · -- the saturation looks: the universal has no guard, or a guard reads an observation
    rename_i hany
    exfalso
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at hany
    obtain ⟨hnone, hobs⟩ := hany
    generalize hgs : (g.toMatch (!registry.theory.constructorStructural)
      (apartBase next φ)).guards = gs at hrun
    cases hrun with
    | nil =>
        have he : g.guards.isEmpty = true := by
          rw [← Guarded.toMatch_guards_isEmpty (!registry.theory.constructorStructural)
            (apartBase next φ), hgs]; rfl
        rw [List.any_eq_true.mpr ⟨(φ, g), hcl, he⟩] at hnone
        cases hnone
    | @syn G i gs _ σ' _ _ _ A s hA hhead _ _ _ =>
        rcases hA with hA | ⟨A', hA, rfl⟩ <;> rw [readCtx_readCtx] at hA
        · rw [List.any_eq_true.mpr ⟨(A, s), hA,
            hcand G (by rw [hgs]; simp) A hhead⟩] at hobs
          cases hobs
        · rw [sameHead_resolveAct] at hhead
          rw [List.any_eq_true.mpr ⟨(A', s), hA,
            hcand G (by rw [hgs]; simp) A' hhead⟩] at hobs
          cases hobs
    | @mod G i gs _ σ' _ _ _ A s hA _ hhead _ _ _ _ =>
        rw [List.any_eq_true.mpr ⟨(A, s), hA,
          hcand G (by rw [hgs]; simp) A hhead⟩] at hobs
        cases hobs
  · -- the universal is one the saturation instantiates: `exempt` does not name it
    have h1 := List.findSome?_eq_none_iff.mp h _
      (List.mem_filter.mpr ⟨hcl, by simp only [hex, Bool.not_false]⟩)
    dsimp only at h1
    have h2 := findGuardMatch_eq_none_of_modRun (hrun.modRun
      (fun G hG A s hA hh => by
        obtain ⟨e, he⟩ := mem_reuseObs_of_obsReal hA
        exact ⟨_, List.mem_map.mpr ⟨(A, s, e), List.mem_filter.mpr ⟨he, hcand G hG A hh⟩,
          rfl⟩⟩)
      (fun G hG A s hA hs hh => by
        have he : (resolveAct (ctxDefs registry.theory (readCtx ctx))
            ((ctxDefs registry.theory (readCtx ctx)).length + 1) A, s, true) ∈
            reuseObs (readCtx ctx) (ctxDefs registry.theory (readCtx ctx))
              ((ctxDefs registry.theory (readCtx ctx)).length + 1) :=
          mem_reuseObs_resolved (by rw [readCtx_readCtx]; exact hA)
        refine ⟨Thunk.mk fun _ => normActPat registry.theory
            (resolveAct (ctxDefs registry.theory (readCtx ctx))
              ((ctxDefs registry.theory (readCtx ctx)).length + 1)
              (resolveAct (ctxDefs registry.theory (readCtx ctx))
                ((ctxDefs registry.theory (readCtx ctx)).length + 1) A)),
          List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨he, hcand G hG _ (by
            rw [sameHead_resolveAct]; exact hh)⟩, by simp [hs]⟩, rfl⟩)) h1
    have h3 := List.findSome?_eq_none_iff.mp h2 _ hm
    dsimp only at h3
    simp only [Bool.false_eq_true, ↓reduceIte, hco, Bool.not_true] at h3
    revert h3
    cases usefulInstance registry next ctx φ g (bindingsBack (!registry.theory.constructorStructural)
      (apartBase next φ) (g.toMatch (!registry.theory.constructorStructural)
        (apartBase next φ)).xs σ) ρ
    · intro; rfl
    · simp

/-! ## The saturation the check reads -/

theorem orElse_eq_none {α : Type} {a : Option α} {f : Unit → Option α} :
    a.orElse f = none ↔ a = none ∧ f () = none := by
  cases a <;> simp [Option.orElse]

/-- **The check's saturation of a solved leaf proposes nothing**: the condition on formulas holds,
so the saturation of the leaf, from an empty path, the seeded lemmas `lemmas` not instantiated
(`exempt`, `formulaGoals`), has no move. -/
theorem saturationMove?_of_formulaFailure {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {lemmas : List (NNFFormula Sig)} {ctx : Ctx Sig} {next : Supply}
    (h : formulaFailure registry lemmas ctx next = none) :
    saturationMove? registry ctx {} false next true lemmas = none := by
  rw [formulaFailure_eq] at h
  dsimp only at h
  rw [Option.map_eq_none_iff, orElse_eq_none, orElse_eq_none, Option.map_eq_none_iff] at h
  exact h.2.2

/-! ## The guards of a guarded universal -/

/-- **The guards of a guarded universal are disjuncts of its body**: its binders are the ones it
peels, each action guard `G @ #i` is the disjunct `¬G @ #i`, and each equation guard `a` the
disjunct `¬a`. -/
theorem guardedOf_spec {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    g.xs = φ.peelAll.1 ∧ g.is = φ.peelAll.2.1 ∧ (g.xs ≠ [] ∨ g.is ≠ []) ∧
      (∀ p ∈ g.guards, NNFFormula.atom false (.action p.1 p.2) ∈ φ.peelAll.2.2.disjuncts) ∧
      ∀ a ∈ g.eqs, NNFFormula.atom false a ∈ φ.peelAll.2.2.disjuncts := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨hne, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  refine ⟨rfl, rfl, ?_, fun p hp' => ?_, fun a ha => ?_⟩
  · simp only [Bool.and_eq_true, List.isEmpty_iff, not_and_or] at hne
    exact hne
  · obtain ⟨d, hd, hdp⟩ := List.mem_filterMap.mp hp'
    split at hdp
    · split at hdp
      · cases hdp; exact hd
      · cases hdp
    · cases hdp
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
      rw [← SearchInstances.negEqAtom?_some hda]
      exact SearchInstances.mem_disjuncts_of_split (.inl hd)
    · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (SearchInstances.mem_bindingEqs ha)
      rw [← SearchInstances.negEqAtom?_some hda]
      exact SearchInstances.mem_disjuncts_of_split (.inr hd)

/-! ## The binders of a universal -/

section Peel

variable (T : GTheory Sig) (dt : GDetailedTrace Sig)

/-- **A universal holds where its body holds at every value of the binders it peels**
(`NNFFormula.peelAllAux`), each value a normal form: the converse of
`NNFFormula.peelAllAux_inst`. -/
theorem NNFFormula.evalT_of_peelAllAux (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId),
      (∀ (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat),
        (φ.peelAllAux xs is).2.2.evalT T dt
          (overM (φ.peelAllAux xs is).1 (fun x => T.normTerm (v x)) tv)
          (overT (φ.peelAllAux xs is).2.1 w iv)) →
      ∀ (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat),
        φ.evalT T dt (overM xs (fun x => T.normTerm (v x)) tv) (overT is w iv) := by
  intro φ
  induction φ with
  | allM s x b ih =>
      intro xs is h v w
      cases s with
      | msg =>
          simp only [NNFFormula.peelAllAux] at h
          intro t _
          have e : TermValuation.set (overM xs (fun x => T.normTerm (v x)) tv) x (T.normTerm t) =
              overM (x :: xs) (fun y => T.normTerm (if y = x then t else v y)) tv := by
            funext y
            simp only [TermValuation.set, overM, List.mem_cons]
            by_cases hy : y = x
            · subst hy; simp
            · simp [hy]
          rw [e]
          exact ih (x :: xs) is h _ w
      | fresh => simpa [NNFFormula.peelAllAux] using h v w
      | pub => simpa [NNFFormula.peelAllAux] using h v w
  | allT i b ih =>
      intro xs is h v w k
      simp only [NNFFormula.peelAllAux] at h
      have e : TimeValuation.set (overT is w iv) i k =
          overT (i :: is) (fun j => if j = i then k else w j) iv := by
        funext j
        simp only [TimeValuation.set, overT, List.mem_cons]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [e]
      exact ih xs (i :: is) h v _
  | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | exT _ _ =>
      intro xs is h v w; simpa [NNFFormula.peelAllAux] using h v w

/-- A universal holds where its body holds at every normal value of the binders it peels. -/
theorem NNFFormula.evalT_of_peelAll {φ : NNFFormula Sig} {tv : Sig.TermValuation}
    {iv : TimeValuation}
    (h : ∀ (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat),
      φ.peelAll.2.2.evalT T dt (overM φ.peelAll.1 (fun x => T.normTerm (v x)) tv)
        (overT φ.peelAll.2.1 w iv)) :
    φ.evalT T dt tv iv := by
  have := NNFFormula.evalT_of_peelAllAux T dt tv iv φ [] [] h (fun _ => .const "") (fun _ => 0)
  have e1 : overM ([] : List TermMetaId) (fun x => T.normTerm ((fun _ => .const "") x)) tv = tv := by
    funext y; simp [overM]
  have e2 : overT ([] : List TimeMetaId) (fun _ => 0) iv = iv := by
    funext j; simp [overT]
  rwa [e1, e2] at this

/-- A formula holds where one of its disjuncts does. -/
theorem NNFFormula.evalT_of_mem_disjuncts {tv : Sig.TermValuation} {iv : TimeValuation} :
    ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts → d.evalT T dt tv iv → φ.evalT T dt tv iv
  | .or a b, d, hd, h => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact .inl (NNFFormula.evalT_of_mem_disjuncts hd h)
      · exact .inr (NNFFormula.evalT_of_mem_disjuncts hd h)
  | .tt, d, hd, h | .ff, d, hd, h | .atom _ _, d, hd, h | .and _ _, d, hd, h
  | .allM _ _ _, d, hd, h | .exM _ _ _, d, hd, h | .allT _ _, d, hd, h | .exT _ _, d, hd, h => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

end Peel

/-! ## Nestings -/

/-- A disjunct is no disjunction. -/
theorem NNFFormula.not_or_of_mem_disjuncts :
    ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts → ∀ a b, d ≠ .or a b
  | .or l r, d, hd, a, b => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact NNFFormula.not_or_of_mem_disjuncts hd a b
      · exact NNFFormula.not_or_of_mem_disjuncts hd a b
  | .tt, d, hd, a, b | .ff, d, hd, a, b | .atom _ _, d, hd, a, b | .and _ _, d, hd, a, b
  | .allM _ _ _, d, hd, a, b | .exM _ _ _, d, hd, a, b | .allT _ _, d, hd, a, b
  | .exT _ _, d, hd, a, b => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; intro h; cases h

/-- A disjunct is no more nested than the formula. -/
theorem NNFFormula.nesting_le_of_mem_disjuncts :
    ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts → d.nesting ≤ φ.nesting
  | .or l r, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.nesting]
      rcases hd with hd | hd
      · have := NNFFormula.nesting_le_of_mem_disjuncts hd; omega
      · have := NNFFormula.nesting_le_of_mem_disjuncts hd; omega
  | .tt, d, hd | .ff, d, hd | .atom _ _, d, hd | .and _ _, d, hd
  | .allM _ _ _, d, hd | .exM _ _ _, d, hd | .allT _ _, d, hd | .exT _ _, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact Nat.le_refl _

/-- **Peeling binders lowers the nesting by one for each.** -/
theorem NNFFormula.nesting_peelAllAux :
    ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId),
      (φ.peelAllAux xs is).2.2.nesting + (φ.peelAllAux xs is).1.length +
        (φ.peelAllAux xs is).2.1.length = φ.nesting + xs.length + is.length := by
  intro φ
  induction φ with
  | allM s x b ih =>
      intro xs is
      cases s with
      | msg =>
          simp only [NNFFormula.peelAllAux, NNFFormula.nesting]
          have := ih (x :: xs) is
          simp only [List.length_cons] at this
          omega
      | fresh => simp [NNFFormula.peelAllAux]
      | pub => simp [NNFFormula.peelAllAux]
  | allT i b ih =>
      intro xs is
      simp only [NNFFormula.peelAllAux, NNFFormula.nesting]
      have := ih xs (i :: is)
      simp only [List.length_cons] at this
      omega
  | tt | ff | atom _ _ | and _ _ | or _ _ | exM _ _ _ | exT _ _ =>
      intro xs is; simp [NNFFormula.peelAllAux]

/-- A time equality put in canonical order keeps the nesting. -/
theorem NNFFormula.nesting_canonTEqAll : ∀ φ : NNFFormula Sig, (canonTEqAll φ).nesting = φ.nesting
  | .tt | .ff => rfl
  | .atom b a => by
      cases a with
      | tEq i j => simp only [canonTEqAll, canonTEq]; split <;> rfl
      | _ => rfl
  | .and a b | .or a b => by
      simp only [canonTEqAll, NNFFormula.nesting, nesting_canonTEqAll a, nesting_canonTEqAll b]
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => by
      simp only [canonTEqAll, NNFFormula.nesting, nesting_canonTEqAll b]

/-- A time equality put in canonical order is a disjunction only where the formula is. -/
theorem canonTEqAll_ne_or {φ : NNFFormula Sig} (h : ∀ a b, φ ≠ .or a b) :
    ∀ a b, canonTEqAll φ ≠ .or a b := by
  intro a b
  cases φ with
  | or l r => exact absurd rfl (h l r)
  | atom b' a' =>
      cases a' with
      | tEq i j => simp only [canonTEqAll, canonTEq]; split <;> intro he <;> cases he
      | _ => intro he; cases he
  | _ => intro he; cases he

/-- A substitution keeps a formula that is no disjunction one. -/
theorem NNFFormula.subst_ne_or {φ : NNFFormula Sig} (h : ∀ a b, φ ≠ .or a b)
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    ∀ a b, φ.subst σ ρ ≠ .or a b := by
  intro a b
  cases φ with
  | or l r => exact absurd rfl (h l r)
  | _ => intro he; cases he

theorem NNFFormula.substApart_ne_or {φ : NNFFormula Sig} (h : ∀ a b, φ ≠ .or a b)
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) :
    ∀ a b, φ.substApart σ ρ ≠ .or a b := by
  unfold NNFFormula.substApart
  split
  · exact NNFFormula.subst_ne_or h σ ρ
  · refine NNFFormula.subst_ne_or ?_ _ _
    intro a b
    cases φ with
    | or l r => exact absurd rfl (h l r)
    | _ => intro he; cases he

/-- The disjuncts of a disjunction of formulas none of which is one are the formulas. -/
theorem disjuncts_orList : ∀ {L : List (NNFFormula Sig)}, L ≠ [] → (∀ d ∈ L, ∀ a b, d ≠ .or a b) →
    (orList L).disjuncts = L
  | [], h, _ => absurd rfl h
  | [d], _, hL => by
      cases d with
      | or a b => exact absurd rfl (hL _ List.mem_cons_self a b)
      | _ => rfl
  | d :: e :: ds, _, hL => by
      simp only [orList, NNFFormula.disjuncts]
      rw [disjuncts_orList (List.cons_ne_nil _ _) fun d hd => hL d (List.mem_cons_of_mem _ hd)]
      cases d with
      | or a b => exact absurd rfl (hL _ List.mem_cons_self a b)
      | _ => rfl

/-- A disjunction of formulas holds only where one of them does. -/
theorem exists_of_orList_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ ds : List (NNFFormula Sig), (orList ds).evalT T dt tv iv → ∃ d ∈ ds, d.evalT T dt tv iv
  | [], h => by simp [orList, NNFFormula.evalT] at h
  | [d], h => ⟨d, List.mem_singleton_self _, h⟩
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.evalT] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨d', hd', h'⟩ := exists_of_orList_evalT T dt tv iv (e :: ds) h
        exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩

/-! ## What the leaf makes true -/

/-- **`before` is sound where the orderings, time equalities and adjacencies hold.** -/
theorem lt_of_before {iv : TimeValuation} {ctx : Ctx Sig}
    (hlt : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ ctx → iv a < iv b)
    (heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ ctx → iv a = iv b)
    (hadj : ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2)) {s i : TimeMetaId}
    (h : before ctx s i = true) : iv s < iv i := by
  have hlt' : ∀ e ∈ ltEdges ctx, iv e.1 < iv e.2 := by
    intro e he
    simp only [ltEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce; exact hlt _ _ hc
    · simp at hce
  have heq' : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
    intro e he
    simp only [eqEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce; exact heq _ _ hc
    · simp at hce
  simp only [before, List.contains_iff_mem] at h
  exact (reachN_sound (s := s) hlt' heq' (leEdges_sound hlt' hadj) _ _ (by simp)
    (by simp)).2 i h

/-- **A disjunct the context makes true holds** (`validIn`), where the definitions `defs` hold,
and the context's orderings, time equalities, adjacencies and atoms. -/
theorem validIn_evalT {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {ctx : Ctx Sig}
    (hdefs : ∀ d ∈ defs,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (hlt : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ ctx → iv a < iv b)
    (heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ ctx → iv a = iv b)
    (hadj : ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2))
    (hatoms : ∀ b a, Constraint.formula (.atom b a) ∈ ctx →
      (NNFFormula.atom b a).evalT registry.theory dt tv iv)
    {d : NNFFormula Sig} (h : validIn registry defs n ctx d = true) :
    d.evalT registry.theory dt tv iv := by
  have hany : ∀ {b : Bool} {a : FormulaAtom Sig}, (ctx.any fun c => match c with
      | .formula (.atom b' a') => (b' == b) && atomEquiv registry.theory defs n a a'
      | _ => false) = true → (NNFFormula.atom b a).evalT registry.theory dt tv iv := by
    intro b a h
    obtain ⟨c, hc, hca⟩ := List.any_eq_true.mp h
    cases c with
    | formula ψ =>
        cases ψ with
        | atom b' a' =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hca
            obtain ⟨rfl, he⟩ := hca
            have hiff := atomEquiv_sound registry.theory dt tv iv hdefs (a := a) (b := a') he
            have := hatoms _ _ hc
            cases b' <;> simp only [NNFFormula.evalT] at this ⊢ <;> [exact fun h => this (hiff.mp h);
              exact hiff.mpr this]
        | _ => simp at hca
    | _ => simp at hca
  cases d with
  | tt => trivial
  | atom b a =>
      simp only [validIn, Bool.or_eq_true] at h
      rcases h with h | h
      · cases b <;> cases a <;> simp only [Bool.false_eq_true] at h
        · rename_i i j
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT]
          rcases h with rfl | h
          · exact Nat.lt_irrefl _
          · have := lt_of_before hlt heq hadj h; omega
        · rename_i i j
          exact lt_of_before hlt heq hadj h
        · rename_i i j
          simp only [decide_eq_true_eq] at h
          subst h; rfl
        · rename_i p q
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq]
          rcases h with (rfl | hpq) | hpq
          · rfl
          · have := congrArg (fun r => registry.theory.normTerm (r.eval tv)) hpq
            simpa only [resolveN_sound registry.theory tv hdefs] using this
          · have := openEq_sound registry.theory hpq tv
            rwa [resolveN_sound registry.theory tv hdefs,
              resolveN_sound registry.theory tv hdefs] at this
      · exact hany h
  | _ => simp [validIn] at h

/-- The equations of a context that are mEq atoms are the ones its definitions read. -/
theorem ctxEqPairs_filter (T : GTheory Sig) (p : Constraint Sig → Bool)
    (hp : ∀ a b, p (.formula (.atom true (.mEq a b))) = true) :
    ∀ ctx : Ctx Sig, ctxEqPairs T (ctx.filter p) = ctxEqPairs T ctx
  | [] => rfl
  | c :: cs => by
      have ih := ctxEqPairs_filter T p hp cs
      simp only [ctxEqPairs] at ih ⊢
      by_cases hc : p c = true
      · rw [List.filter_cons_of_pos hc, List.flatMap_cons, List.flatMap_cons, ih]
      · rw [List.filter_cons_of_neg hc, List.flatMap_cons, ih]
        split
        · rename_i a b; exact absurd (hp a b) hc
        · rfl

/-- **The definitions of a context hold where its equations do.** -/
theorem ctxDefs_sound_of_eqs {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (h : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      (NNFFormula.atom true (.mEq a b)).evalT registry.theory dt tv iv) :
    ∀ d ∈ ctxDefs registry.theory ctx,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv) := by
  exact ctxDefs_sound_of registry.theory tv fun a b hab => by
    simpa [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] using h a b hab

/-! ## The residual as the checker writes it -/

/-- The normal form of a formula keeps its nesting. -/
theorem NNFFormula.nesting_toNormal (T : GTheory Sig) :
    ∀ (φ : NNFFormula Sig) (bound : List TermMetaId), (φ.toNormal T bound).nesting = φ.nesting
  | .tt, _ | .ff, _ | .atom _ _, _ => rfl
  | .and a b, bound | .or a b, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.nesting, nesting_toNormal T a,
        nesting_toNormal T b]
  | .allM _ x b, bound | .exM _ x b, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.nesting, nesting_toNormal T b]
  | .allT _ b, bound | .exT _ b, bound => by
      simp only [NNFFormula.toNormal, NNFFormula.nesting, nesting_toNormal T b]

/-- The normal form of a formula that is no disjunction is none. -/
theorem NNFFormula.toNormal_ne_or (T : GTheory Sig) {φ : NNFFormula Sig}
    (h : ∀ a b, φ ≠ .or a b) (bound : List TermMetaId) :
    ∀ a b, φ.toNormal T bound ≠ .or a b := by
  intro a b
  cases φ with
  | or l r => exact absurd rfl (h l r)
  | _ => simp [NNFFormula.toNormal]

/-- The normal form of a disjunction of a list is the disjunction of the normal forms. -/
theorem orList_toNormal (T : GTheory Sig) (bound : List TermMetaId) :
    ∀ L : List (NNFFormula Sig),
      (orList L).toNormal T bound = orList (L.map (·.toNormal T bound))
  | [] => rfl
  | [_] => rfl
  | d :: e :: ds => by
      simp only [orList, NNFFormula.toNormal, List.map_cons]
      rw [orList_toNormal T bound (e :: ds), List.map_cons]

/-- **The checker writes a disjunction of a list as the disjunction of its parts, each as it is or
each in normal form** (`Constraint.toNormal`), the choice being one for the whole list. -/
theorem formula_toNormal_orList {T : GTheory Sig} {L : List (NNFFormula Sig)}
    {ψN : NNFFormula Sig} (h : (Constraint.formula (orList L)).toNormal T = .formula ψN) :
    ∃ f : NNFFormula Sig → NNFFormula Sig, (∀ d, f d = d ∨ f d = d.toNormal T []) ∧
      ψN = orList (L.map f) := by
  unfold Constraint.toNormal at h
  split at h
  · refine ⟨id, fun _ => .inl rfl, ?_⟩
    rw [List.map_id]
    exact (Constraint.formula.inj h).symm
  · dsimp only at h
    refine ⟨(·.toNormal T []), fun _ => .inr rfl, ?_⟩
    rw [← orList_toNormal]
    exact (Constraint.formula.inj h).symm

/-! ## A guarded universal holds -/

/-- **The guards of the guarded universal `g` hold at the values `v`, `w` of its binders**, on
the trace `dt`, the other variables valued by `tv`, `iv` (normalized): each action guard and each
equation guard. -/
def GuardsHoldAt (T : GTheory Sig) (dt : GDetailedTrace Sig) (g : Guarded Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (v : TermMetaId → Sig.GTerm)
    (w : TimeMetaId → Nat) : Prop :=
  (∀ p ∈ g.guards, (FormulaAtom.action p.1 p.2).evalT T dt
      (overM g.xs (fun x => T.normTerm (v x)) fun y => T.normTerm (tv y)) (overT g.is w iv)) ∧
    ∀ a ∈ g.eqs, a.evalT T dt (overM g.xs (fun x => T.normTerm (v x)) fun y => T.normTerm (tv y))
      (overT g.is w iv)

/-- **The saturation reads a match at the values `v`, `w` of the binders of the guarded universal
`φ`** (its guards `g`), matched as `ga`, the bindings of an instance read back by `back`, in the
context `own`, the other variables valued by `tv`, `iv`: a run of the matcher of `ga`'s guards as
the saturation reads it (`SatRun`), from the guards' free variables bound to their values
(`guardFree`), extended to the equation guards (`matchEqGuards`, modulo the theory where the
carrier is not structural), at bindings `σ`/`ρ` that `back` reads as bindings that apply no
destructor and are well formed, as the saturation tests them; the checker accepts the instance of
`φ` there (`instantiateE`, with the residual `ψ`, which it writes as `ψN`, `Constraint.toNormal`),
with no action guard left in the residual as written and each equation guard refuted
(`refutedIn`), as the saturation's test of a useful instance reads them (`usefulInstance`); and the
bindings have the values `v` at the message binders and `w` at the time binders. -/
def MatchReadVia (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (own : Ctx Sig) (φ : NNFFormula Sig)
    (g ga : Guarded Sig) (back : Bindings Sig → Bindings Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat) : Prop :=
  ∃ (σ₁ σ : Bindings Sig) (ρ₁ ρ : List (TimeMetaId × TimeMetaId)) (ψ ψN : NNFFormula Sig),
    SatRun registry.theory own (ctxDefs registry.theory own)
      ((ctxDefs registry.theory own).length + 1) ga.xs true
      ga.guards (guardFree (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1)
        ga) [] σ₁ ρ₁ ∧
    (σ, ρ) ∈ matchEqGuards registry.theory (Thunk.mk fun _ => acSymbols registry.theory)
      (!registry.theory.constructorStructural)
      (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1) ga.xs ga.is true
      ga.eqs σ₁ ρ₁ ∧
    (back σ).all (fun b => b.2.constructorOnly && b.2.wellFormed) = true ∧
    instantiateE registry (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1)
      own φ (back σ) ρ = some ψ ∧
    (Constraint.formula ψ).toNormal registry.theory = .formula ψN ∧
    (g.guards.all fun (G, i) => !ψN.disjuncts.contains (.atom false
      (.action (G.subst (instSubst g.xs (back σ))) (instSlots g.is ρ i)))) = true ∧
    (g.eqs.all fun a => refutedIn registry (ctxDefs registry.theory own)
      ((ctxDefs registry.theory own).length + 1) own ((NNFFormula.atom false a).subst
        (instSubst g.xs (back σ)) (instSlots g.is ρ))) = true ∧
    (∀ x ∈ g.xs, registry.theory.normTerm ((instSubst g.xs (back σ) x).eval tv) =
        registry.theory.normTerm (v x)) ∧
    ∀ i ∈ g.is, iv (instSlots g.is ρ i) = w i

/-- **The saturation reads a match at the values `v`, `w` of the binders of the guarded universal
`φ`** (`MatchReadVia`), its guards `g` matched as the saturation matches them: over a carrier
matched modulo the theory with the binders renamed apart from `k` up (`Guarded.toMatch`), and the
bindings renamed back (`bindingsBack`). -/
def MatchRead (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (own : Ctx Sig) (φ : NNFFormula Sig)
    (g : Guarded Sig) (k : Nat) (tv : Sig.TermValuation) (iv : TimeValuation)
    (v : TermMetaId → Sig.GTerm) (w : TimeMetaId → Nat) : Prop :=
  MatchReadVia registry own φ g (g.toMatch (!registry.theory.constructorStructural) k)
    (bindingsBack (!registry.theory.constructorStructural) k
      (g.toMatch (!registry.theory.constructorStructural) k).xs) tv iv v w

/-- **The instance the checker accepts with a residual other than `⊥`** is its one case, which
adds the residual. -/
theorem checkInstantiateReduction_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply}
    {ctx : Ctx Sig} {φ ψ : NNFFormula Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (hc : Constraint.formula φ ∈ ctx)
    (hexp : ctx.expand = ctx)
    (h : instantiateE registry (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1) ctx φ σ ρ = some ψ) :
    checkInstantiateReduction registry next ctx φ σ ρ =
      if ψ = .ff then some [] else some [next.case registry.theory [.formula ψ] ctx] := by
  unfold checkInstantiateReduction
  rw [ite_eq_left (List.contains_iff_mem.mpr hc)]
  dsimp only
  rw [hexp, h]
  cases ψ <;> rfl

/-- **The test of a useful instance, where the checker accepts it with a residual other than
`⊥`**: the leaf lacks the residual as the checker writes it (`Constraint.toNormal`, `ψN`) and
makes none of its disjuncts true, no action guard is left in it, each equation guard is
refuted, and no formula of the leaf says what the instance says (`coveredIn`). -/
theorem usefulInstance_of_check {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {g : Guarded Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)}
    (h : checkInstantiateReduction registry next ctx φ σ ρ =
      some [next.case registry.theory [.formula ψ] ctx])
    {ψN : NNFFormula Sig} (hw : (Constraint.formula ψ).toNormal registry.theory = .formula ψN) :
    usefulInstance registry next ctx φ g σ ρ =
      (!(readCtx ctx).contains (.formula ψN) &&
        !ψN.disjuncts.any (validIn registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx)) &&
        (g.guards.all fun (G, i) => !ψN.disjuncts.contains (.atom false
          (.action (G.subst (instSubst g.xs σ)) (instSlots g.is ρ i)))) &&
        (g.eqs.all fun a => refutedIn registry (ctxDefs registry.theory (readCtx ctx))
          ((ctxDefs registry.theory (readCtx ctx)).length + 1) (readCtx ctx)
          ((NNFFormula.atom false a).subst (instSubst g.xs σ) (instSlots g.is ρ))) &&
        !coveredIn (readCtx ctx) ψN.disjuncts (instanceDisjuncts registry φ σ ρ)) := by
  unfold usefulInstance
  rw [h]
  simp only [Option.map_some, caseCtxs, Supply.case, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, hw]
  rfl

/-- **A disjunction of a leaf holds where its parts do**: the check finds one of them in the
leaf (`openedIn`), and so on down; a seeded lemma holds. -/
theorem exists_of_orList_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry] {X : Ctx Sig}
    {lemmas : List (NNFFormula Sig)} {next : Supply} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X → ψ.evalT registry.theory dt tv iv)
    {N : Nat} (ih : ∀ ψ : NNFFormula Sig, ψ.nesting < N → Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory dt tv iv) :
    ∀ L : List (NNFFormula Sig), (∀ d ∈ L, d.nesting < N) →
      Constraint.formula (orList L) ∈ readCtx X → ∃ d ∈ L, d.evalT registry.theory dt tv iv
  | [], _, h => by
      exfalso
      cases hl : lemmas.contains (orList ([] : List (NNFFormula Sig)))
      · have := openedIn_of_formulaFailure hform h hl
        simp [orList, openedIn] at this
      · exact hlem _ (List.contains_iff_mem.mp hl) h
  | [d], hN, h => ⟨d, List.mem_singleton_self _, ih d (hN d (List.mem_singleton_self _)) h⟩
  | d :: e :: ds, hN, h => by
      cases hl : lemmas.contains (orList (d :: e :: ds))
      · have hop := openedIn_of_formulaFailure hform h hl
        simp only [orList, openedIn, Bool.or_eq_true, List.contains_iff_mem] at hop
        rcases hop with hop | hop
        · exact ⟨d, List.mem_cons_self, ih d (hN d List.mem_cons_self) hop⟩
        · obtain ⟨d', hd', h'⟩ := exists_of_orList_mem hform hlem ih (e :: ds)
            (fun d hd => hN d (List.mem_cons_of_mem _ hd)) hop
          exact ⟨d', List.mem_cons_of_mem _ hd', h'⟩
      · exact exists_of_orList_evalT _ _ _ _ _ (hlem _ (List.contains_iff_mem.mp hl) h)

/-- A formula holds only where one of its disjuncts does. -/
theorem NNFFormula.exists_mem_disjuncts_of_evalT {T : GTheory Sig} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} :
    ∀ {φ : NNFFormula Sig}, φ.evalT T dt tv iv → ∃ d ∈ φ.disjuncts, d.evalT T dt tv iv
  | .or a b, h => by
      simp only [NNFFormula.evalT] at h
      rcases h with h | h
      · obtain ⟨d, hd, h'⟩ := NNFFormula.exists_mem_disjuncts_of_evalT h
        exact ⟨d, List.mem_append_left _ hd, h'⟩
      · obtain ⟨d, hd, h'⟩ := NNFFormula.exists_mem_disjuncts_of_evalT h
        exact ⟨d, List.mem_append_right _ hd, h'⟩
  | .tt, h | .ff, h | .atom _ _, h | .and _ _, h
  | .allM _ _ _, h | .exM _ _ _, h | .allT _ _, h | .exT _ _, h =>
      ⟨_, List.mem_singleton_self _, h⟩

/-- **A formula of a leaf holds at one of its disjuncts**, where the leaf's less nested formulas
hold: the check finds a part of each disjunction in the leaf (`openedIn`), and so on down to a
disjunct; a seeded lemma holds. -/
theorem exists_of_disjuncts_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    {lemmas : List (NNFFormula Sig)} {next : Supply} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X → ψ.evalT registry.theory dt tv iv)
    {N : Nat} (ih : ∀ ψ : NNFFormula Sig, ψ.nesting < N → Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory dt tv iv) :
    ∀ χ : NNFFormula Sig, (∀ d ∈ χ.disjuncts, d.nesting < N) →
      Constraint.formula χ ∈ readCtx X → ∃ d ∈ χ.disjuncts, d.evalT registry.theory dt tv iv
  | .or a b, hN, h => by
      cases hl : lemmas.contains (.or a b)
      · have hop := openedIn_of_formulaFailure hform h hl
        simp only [openedIn, Bool.or_eq_true, List.contains_iff_mem] at hop
        rcases hop with hop | hop
        · obtain ⟨d, hd, h'⟩ := exists_of_disjuncts_mem hform hlem ih a
            (fun d hd => hN d (List.mem_append_left _ hd)) hop
          exact ⟨d, List.mem_append_left _ hd, h'⟩
        · obtain ⟨d, hd, h'⟩ := exists_of_disjuncts_mem hform hlem ih b
            (fun d hd => hN d (List.mem_append_right _ hd)) hop
          exact ⟨d, List.mem_append_right _ hd, h'⟩
      · exact NNFFormula.exists_mem_disjuncts_of_evalT
          (hlem _ (List.contains_iff_mem.mp hl) h)
  | .tt, hN, h | .ff, hN, h | .atom _ _, hN, h | .and _ _, hN, h
  | .allM _ _ _, hN, h | .exM _ _ _, hN, h | .allT _ _, hN, h | .exT _ _, hN, h =>
      ⟨_, List.mem_singleton_self _, ih _ (hN _ (List.mem_singleton_self _)) h⟩

/-- A formula has a disjunct. -/
theorem NNFFormula.disjuncts_ne_nil : ∀ φ : NNFFormula Sig, φ.disjuncts ≠ []
  | .or a b => by
      simp only [NNFFormula.disjuncts, ne_eq, List.append_eq_nil_iff, not_and]
      exact fun h => absurd h (NNFFormula.disjuncts_ne_nil a)
  | .tt | .ff | .atom _ _ | .and _ _ | .allM _ _ _ | .exM _ _ _ | .allT _ _ | .exT _ _ => by
      simp [NNFFormula.disjuncts]

/-- **The disjuncts of an instance before the context refutes any** (`instanceDisjuncts`) are the
body's disjuncts at the bindings, each as it is or each in normal form, the choice being one for
the whole list. -/
theorem instanceDisjuncts_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (φ : NNFFormula Sig)
    (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    ∃ f : NNFFormula Sig → NNFFormula Sig, (∀ d, f d = d ∨ f d = d.toNormal registry.theory []) ∧
      instanceDisjuncts registry φ σ ρ = (φ.peelAll.2.2.disjuncts.map
        (canonTEqAll ∘ (·.substApart (instSubst φ.peelAll.1 σ)
          (instSlots φ.peelAll.2.1 ρ)))).map f := by
  unfold instanceDisjuncts
  dsimp only
  generalize hL : φ.peelAll.2.2.disjuncts.map (canonTEqAll ∘ (·.substApart
    (instSubst φ.peelAll.1 σ) (instSlots φ.peelAll.2.1 ρ))) = L
  have hne : L ≠ [] := by
    rw [← hL]
    simpa using NNFFormula.disjuncts_ne_nil φ.peelAll.2.2
  have hor : ∀ d ∈ L, ∀ a b, d ≠ .or a b := by
    intro d hd
    rw [← hL] at hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact canonTEqAll_ne_or (NNFFormula.substApart_ne_or
      (NNFFormula.not_or_of_mem_disjuncts hd') _ _)
  have hw : ∃ ψ, (Constraint.formula (orList L)).toNormal registry.theory = .formula ψ := by
    unfold Constraint.toNormal
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ := hw
  obtain ⟨f, hf, rfl⟩ := formula_toNormal_orList hψ
  refine ⟨f, hf, ?_⟩
  rw [hψ]
  dsimp only
  have horf : ∀ d ∈ L.map f, ∀ a b, d ≠ .or a b := by
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    rcases hf d₀ with h | h <;> rw [h]
    · exact hor d₀ hd₀
    · exact NNFFormula.toNormal_ne_or _ (hor d₀ hd₀) []
  exact disjuncts_orList (by simpa using hne) horf

/-- **A guarded universal of a solved leaf holds**, where the saturation reads a match at every
value of its binders at which its guards hold (`MatchRead`).  The leaf `X` passes the check's
condition on formulas; the seeded lemmas hold, and so do the leaf's
less nested formulas, its orderings, time equalities and adjacencies.  At the values of the
binders at which a guard is false, its negation, a disjunct of the body, holds.  At the others the
saturation reads a match, at which it proposes nothing (`saturationMove?_of_formulaFailure`), so
the instance is not useful (`usefulInstance_eq_false`): the leaf has its residual, a disjunction
of instances of the body's disjuncts, one of which holds (`exists_of_orList_mem`, also where the
leaf has the residual only as a seeded lemma), or one of them holds in the leaf
(`validIn_evalT`), or a formula of the leaf covers the instance (`coveredIn`), whose disjuncts are
disjuncts of the body at the instance (`instanceDisjuncts_eq`), one of which holds
(`exists_of_disjuncts_mem`).  That disjunct of the body holds at the match's values
(`NNFFormula.evalT_subst`), which are the binders'. -/
theorem evalT_guarded {registry : GRuleRegistry Sig} [RegistryCarrier registry] {X : Ctx Sig}
    {lemmas : List (NNFFormula Sig)} {next : Supply} {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    {φ : NNFFormula Sig} {g : Guarded Sig} (hφ : Constraint.formula φ ∈ readCtx X)
    (hl : lemmas.contains φ = false) (hg : guardedOf φ = some g)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X → ψ.evalT registry.theory dt tv iv)
    (ih : ∀ ψ : NNFFormula Sig, ψ.nesting < φ.nesting → Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory dt tv iv)
    (hlt : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ readCtx X → iv a < iv b)
    (heq : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ readCtx X → iv a = iv b)
    (hadj : ∀ e ∈ adjEdges (readCtx X), ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2))
    (hmatch : ∀ v w, GuardsHoldAt registry.theory dt g tv iv v w →
      MatchRead registry (readCtx X) φ g (apartBase next φ) tv iv v w) :
    φ.evalT registry.theory dt tv iv := by
  obtain ⟨hxs, his, hne, hgd, hge⟩ := guardedOf_spec hg
  -- the body is less nested than the universal
  have hbody : φ.peelAll.2.2.nesting < φ.nesting := by
    have hn := NNFFormula.nesting_peelAllAux φ [] []
    simp only [List.length_nil, Nat.add_zero] at hn
    have : 1 ≤ φ.peelAll.1.length + φ.peelAll.2.1.length := by
      rw [← hxs, ← his]
      rcases hne with h | h
      · exact Nat.le_add_right_of_le (List.length_pos_of_ne_nil h)
      · exact Nat.le_add_left_of_le (List.length_pos_of_ne_nil h)
    unfold NNFFormula.peelAll at this ⊢
    omega
  -- the context the check reads the universals of: the leaf's expansion, its seeded lemmas
  -- exempt
  have hsat := saturationMove?_of_formulaFailure (registry := registry) (next := next) hform
  set own := readCtx X with hown_def
  have hown : readCtx own = own := readCtx_readCtx X
  have hsub : ∀ c ∈ own, c ∈ readCtx X := fun c hc => hc
  have hφo : Constraint.formula φ ∈ own := hφ
  -- what the leaf has holds
  have hatoms : ∀ b a, Constraint.formula (.atom b a) ∈ own →
      (NNFFormula.atom b a).evalT registry.theory dt tv iv :=
    fun b a hc => ih _ (by simp only [NNFFormula.nesting]; omega) (hsub _ hc)
  have hdefs := ctxDefs_sound_of_eqs (registry := registry) (dt := dt) (tv := tv) (iv := iv)
    (ctx := own) fun a b hc => hatoms _ _ hc
  have hlt' : ∀ a b, Constraint.formula (.atom true (.tLt a b)) ∈ own → iv a < iv b :=
    fun a b hc => hlt a b (hsub _ hc)
  have heq' : ∀ a b, Constraint.formula (.atom true (.tEq a b)) ∈ own → iv a = iv b :=
    fun a b hc => heq a b (hsub _ hc)
  have hadj' : ∀ e ∈ adjEdges own, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2) := by
    intro e he
    obtain ⟨c, hc, hce⟩ := List.mem_filterMap.mp he
    exact hadj e (List.mem_filterMap.mpr ⟨c, hsub c hc, hce⟩)
  rw [NNFFormula.evalT_normalizeTv]
  apply NNFFormula.evalT_of_peelAll
  intro v w
  by_cases hG : GuardsHoldAt registry.theory dt g tv iv v w
  swap
  · -- a guard is false: its negation holds
    simp only [GuardsHoldAt, not_and_or, not_forall] at hG
    rcases hG with ⟨p, hp, hf⟩ | ⟨a, ha, hf⟩
    · refine NNFFormula.evalT_of_mem_disjuncts _ _ (hgd p hp) ?_
      simp only [NNFFormula.evalT]
      rw [← hxs, ← his]
      exact hf
    · refine NNFFormula.evalT_of_mem_disjuncts _ _ (hge a ha) ?_
      simp only [NNFFormula.evalT]
      rw [← hxs, ← his]
      exact hf
  obtain ⟨σ₁, σ, ρ₁, ρ, ψ, ψN, hrun, hm, hco, hinst, hw, hgu, heqs, hagM, hagT⟩ := hmatch v w hG
  -- the bindings of the instance, renamed back to the universal's binders
  set σx := bindingsBack (!registry.theory.constructorStructural) (apartBase next φ)
    (g.toMatch (!registry.theory.constructorStructural) (apartBase next φ)).xs σ with hσx
  -- the saturation reads the match, and finds the instance not useful
  have huse : usefulInstance registry next own φ g σx ρ = false := by
    refine usefulInstance_eq_false (σ₁ := σ₁) (ρ₁ := ρ₁) hsat ?_ hl hg rfl ?_ ?_ hco
    · rw [hown]; exact List.mem_filterMap.mpr ⟨_, hφo, rfl⟩
    · rw [hown]; exact hrun
    · rw [hown]; exact hm
  -- the residual
  set σs := instSubst g.xs σx with hσs
  set ρs := instSlots g.is ρ with hρs
  have hinst' := hinst
  unfold instantiateE at hinst'
  dsimp only at hinst'
  rw [← hxs, ← his] at hinst'
  set kept := φ.peelAll.2.2.disjuncts.filter fun d =>
    !refutedIn registry (ctxDefs registry.theory own) ((ctxDefs registry.theory own).length + 1)
      own (d.subst σs ρs) with hkept_def
  have hψ : ψ = orList (kept.map (canonTEqAll ∘ (·.substApart σs ρs))) :=
    (Option.some.inj hinst').symm
  -- an instance of a kept disjunct that holds gives the body at the binders' values
  have hval : (fun y => registry.theory.normTerm ((σs y).eval tv)) =
      overM φ.peelAll.1 (fun x => registry.theory.normTerm (v x))
        (fun id => registry.theory.normTerm (tv id)) := by
    funext y
    simp only [overM]
    split
    · rename_i hy
      exact hagM y (hxs ▸ hy)
    · rename_i hy
      have : σs y = .metaVar y := by
        simp only [hσs, instSubst]
        rw [ite_eq_right (by rw [hxs]; exact hy)]
      rw [this]; rfl
  have hvalT : (fun j => iv (ρs j)) = overT φ.peelAll.2.1 w iv := by
    funext j
    simp only [overT]
    split
    · rename_i hj
      exact hagT j (his ▸ hj)
    · rename_i hj
      have : ρs j = j := by
        simp only [hρs, instSlots]
        rw [ite_eq_right (by rw [his]; exact hj)]
      rw [this]
  have hkept : ∀ d ∈ kept, (canonTEqAll (d.substApart σs ρs)).evalT registry.theory dt tv iv →
      φ.peelAll.2.2.evalT registry.theory dt
        (overM φ.peelAll.1 (fun x => registry.theory.normTerm (v x))
          (fun id => registry.theory.normTerm (tv id))) (overT φ.peelAll.2.1 w iv) := by
    intro d hd h
    rw [canonTEqAll_evalT, NNFFormula.evalT_substApart _ _ d σs ρs tv iv, hval, hvalT] at h
    exact NNFFormula.evalT_of_mem_disjuncts _ _ (List.mem_filter.mp hd).1 h
  have hnest : ∀ d ∈ kept.map (canonTEqAll ∘ (·.substApart σs ρs)), d.nesting < φ.nesting := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    simp only [Function.comp, NNFFormula.nesting_canonTEqAll, NNFFormula.nesting_substApart]
    exact Nat.lt_of_le_of_lt
      (NNFFormula.nesting_le_of_mem_disjuncts (List.mem_filter.mp hd').1) hbody
  have hor : ∀ d ∈ kept.map (canonTEqAll ∘ (·.substApart σs ρs)), ∀ a b, d ≠ .or a b := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact canonTEqAll_ne_or (NNFFormula.substApart_ne_or
      (NNFFormula.not_or_of_mem_disjuncts (List.mem_filter.mp hd').1) σs ρs)
  have hfin : ∀ d ∈ kept.map (canonTEqAll ∘ (·.substApart σs ρs)),
      d.evalT registry.theory dt tv iv →
      φ.peelAll.2.2.evalT registry.theory dt
        (overM φ.peelAll.1 (fun x => registry.theory.normTerm (v x))
          (fun id => registry.theory.normTerm (tv id))) (overT φ.peelAll.2.1 w iv) := by
    intro d hd h
    obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
    exact hkept d' hd' h
  -- the instance is not useful: its residual is in the leaf, or a disjunct holds there
  have hexp : own.expand = own := hown
  have hcheck := checkInstantiateReduction_eq (registry := registry) (next := next) hφo hexp hinst
  by_cases hff : ψ = .ff
  · rw [ite_eq_left hff] at hcheck
    unfold usefulInstance at huse
    rw [hcheck] at huse
    cases huse
  rw [ite_eq_right hff] at hcheck
  rw [usefulInstance_of_check hcheck hw, hown, hgu, heqs, Bool.and_true, Bool.and_true] at huse
  have hcases : (own.contains (.formula ψN) = true ∨
      (ψN.disjuncts.any (validIn registry (ctxDefs registry.theory own)
        ((ctxDefs registry.theory own).length + 1) own)) = true) ∨
      coveredIn own ψN.disjuncts (instanceDisjuncts registry φ σx ρ) = true := by
    revert huse
    cases own.contains (.formula ψN) <;>
      cases ψN.disjuncts.any (validIn registry (ctxDefs registry.theory own)
        ((ctxDefs registry.theory own).length + 1) own) <;>
      cases coveredIn own ψN.disjuncts (instanceDisjuncts registry φ σx ρ) <;> simp
  have hne' : kept.map (canonTEqAll ∘ (·.substApart σs ρs)) ≠ [] := by
    intro he; rw [hψ, he] at hff; exact hff rfl
  -- the residual as the checker writes it: its parts, each as it is or each in normal form
  obtain ⟨f, hf, hψN⟩ := formula_toNormal_orList (hψ ▸ hw)
  have hnestN : ∀ d ∈ (kept.map (canonTEqAll ∘ (·.substApart σs ρs))).map f,
      d.nesting < φ.nesting := by
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    rcases hf d₀ with h | h <;> rw [h]
    · exact hnest d₀ hd₀
    · rw [NNFFormula.nesting_toNormal]; exact hnest d₀ hd₀
  have horN : ∀ d ∈ (kept.map (canonTEqAll ∘ (·.substApart σs ρs))).map f,
      ∀ a b, d ≠ .or a b := by
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    rcases hf d₀ with h | h <;> rw [h]
    · exact hor d₀ hd₀
    · exact NNFFormula.toNormal_ne_or _ (hor d₀ hd₀) []
  have hfinN : ∀ d ∈ (kept.map (canonTEqAll ∘ (·.substApart σs ρs))).map f,
      d.evalT registry.theory dt tv iv →
      φ.peelAll.2.2.evalT registry.theory dt
        (overM φ.peelAll.1 (fun x => registry.theory.normTerm (v x))
          (fun id => registry.theory.normTerm (tv id))) (overT φ.peelAll.2.1 w iv) := by
    intro d hd h
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    refine hfin d₀ hd₀ ?_
    rcases hf d₀ with he | he <;> rw [he] at h
    · exact h
    · exact (NNFFormula.evalT_toNormal _ _ d₀ [] tv iv).mp h
  rcases hcases with (hin | hval) | hcov
  · obtain ⟨d, hd, h⟩ := exists_of_orList_mem hform hlem ih _ hnestN
      (hψN ▸ hsub _ (List.contains_iff_mem.mp hin))
    exact hfinN d hd h
  · obtain ⟨d, hd, hv⟩ := List.any_eq_true.mp hval
    rw [hψN, disjuncts_orList (by simpa using hne') horN] at hd
    exact hfinN d hd (validIn_evalT hdefs hlt' heq' hadj' hatoms hv)
  · -- a formula of the leaf says what the instance says: each of its disjuncts is one of the
    -- body's at the bindings, and one of them holds
    obtain ⟨χ, hχ, hcov⟩ := List.any_eq_true.mp hcov
    have hsubχ : ∀ d ∈ χ.disjuncts, d ∈ instanceDisjuncts registry φ σx ρ := by
      intro d hd
      have := (Bool.and_eq_true _ _ ▸ hcov).2
      exact List.contains_iff_mem.mp (List.all_eq_true.mp this d hd)
    obtain ⟨g', hg', hfull⟩ := instanceDisjuncts_eq registry φ σx ρ
    -- the bindings as the instance reads them
    have hσe : instSubst φ.peelAll.1 σx = σs := by rw [hσs, hxs]
    have hρe : instSlots φ.peelAll.2.1 ρ = ρs := by rw [hρs, his]
    rw [hσe, hρe] at hfull
    have hfull' : ∀ d ∈ χ.disjuncts, ∃ b ∈ φ.peelAll.2.2.disjuncts,
        d = g' (canonTEqAll (b.substApart σs ρs)) := by
      intro d hd
      have h1 := hsubχ d hd
      rw [hfull] at h1
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp h1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hd₀
      exact ⟨b, hb, rfl⟩
    have hnestχ : ∀ d ∈ χ.disjuncts, d.nesting < φ.nesting := by
      intro d hd
      obtain ⟨b, hb, rfl⟩ := hfull' d hd
      have hb' : (canonTEqAll (b.substApart σs ρs)).nesting < φ.nesting := by
        simp only [NNFFormula.nesting_canonTEqAll, NNFFormula.nesting_substApart]
        exact Nat.lt_of_le_of_lt (NNFFormula.nesting_le_of_mem_disjuncts hb) hbody
      rcases hg' (canonTEqAll (b.substApart σs ρs)) with h | h <;> rw [h]
      · exact hb'
      · rw [NNFFormula.nesting_toNormal]; exact hb'
    have hχX : Constraint.formula χ ∈ readCtx X := by
      obtain ⟨c, hc, hcχ⟩ := List.mem_filterMap.mp hχ
      split at hcχ
      · cases hcχ; exact hsub _ hc
      · cases hcχ
    obtain ⟨d, hd, h⟩ := exists_of_disjuncts_mem hform hlem ih χ hnestχ hχX
    obtain ⟨b, hb, rfl⟩ := hfull' d hd
    have h' : (canonTEqAll (b.substApart σs ρs)).evalT registry.theory dt tv iv := by
      rcases hg' (canonTEqAll (b.substApart σs ρs)) with he | he <;> rw [he] at h
      · exact h
      · exact (NNFFormula.evalT_toNormal _ _ _ [] tv iv).mp h
    rw [canonTEqAll_evalT, NNFFormula.evalT_substApart _ _ b σs ρs tv iv, hval, hvalT] at h'
    exact NNFFormula.evalT_of_mem_disjuncts _ _ hb h'

/-! ## The universals of a solved leaf -/

/-- **A universal of a context whose universals the check decides is guarded**, unless it states
that no step lies between two slots (`GuardedUniversals`, `universalDecided`). -/
theorem guardedOf_of_guardedUniversals {X : Ctx Sig} (hg : GuardedUniversals X)
    {ψ : NNFFormula Sig} (hψ : Constraint.formula ψ ∈ readCtx X) (hu : isUniversal ψ = true)
    (ha : isAdjacency ψ = false) : ∃ g, guardedOf ψ = some g := by
  have hX : Constraint.formula ψ ∈ X := by
    rcases formula_of_mem_readCtx hψ with hX | ⟨i, j, rfl⟩
    · exact hX
    · simp [isUniversal] at hu
  have hd := (guardedIn_iff.mpr hg) _ hX
  have hdec : universalDecided ψ = true := by
    cases ψ with
    | allM so x b =>
        simp only [Constraint.guardOK, universalsDecided, Bool.false_or, Bool.and_eq_true] at hd
        exact hd.1
    | allT i b =>
        simp only [Constraint.guardOK, universalsDecided, Bool.false_or, Bool.and_eq_true] at hd
        exact hd.1
    | _ => simp [isUniversal] at hu
  unfold universalDecided at hdec
  cases hgo : guardedOf ψ with
  | some g => exact ⟨g, rfl⟩
  | none => rw [hgo, ha] at hdec; cases hdec

section Leaf

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
variable {X : Ctx Sig} {cert : Certificate Sig}

/-- **A universal of a solved leaf holds on the built trace** under the realization, where the
saturation reads a match at every value of its binders at which its guards hold (`MatchRead`),
the leaf's statements that no step lies between two slots hold, and so do its seeded lemmas and
its less nested formulas: the universal is guarded, the check deciding its universals
(`GuardedUniversals`, `guardedOf_of_guardedUniversals`), and holds (`evalT_guarded`), the leaf's
orderings and time equalities holding (`SolvedBuilt.lt_of_tLt_readCtx`,
`SolvedBuilt.eq_of_tEq`). -/
theorem SolvedBuilt.evalT_universal (h : SolvedBuilt registry X cert)
    {lemmas : List (NNFFormula Sig)} {next : Supply}
    (hform : formulaFailure registry lemmas (readCtx X) next = none)
    (hguard : GuardedUniversals X)
    (hlem : ∀ ψ ∈ lemmas, Constraint.formula ψ ∈ readCtx X →
      ψ.evalT registry.theory (traceOfD registry (laidTrace registry X cert))
        (laidRealization registry X cert).tv (laidRealization registry X cert).iv)
    (hadjacent : ∀ e ∈ adjEdges (readCtx X), ∀ k, ¬ ((laidRealization registry X cert).iv e.1 < k ∧
      k < (laidRealization registry X cert).iv e.2))
    (hmatch : ∀ ψ g, Constraint.formula ψ ∈ readCtx X → lemmas.contains ψ = false →
      guardedOf ψ = some g → ∀ v w, GuardsHoldAt registry.theory
        (traceOfD registry (laidTrace registry X cert)) g (laidRealization registry X cert).tv
        (laidRealization registry X cert).iv v w →
      MatchRead registry (readCtx X) ψ g (apartBase next ψ) (laidRealization registry X cert).tv
        (laidRealization registry X cert).iv v w)
    {ψ : NNFFormula Sig} (hψ : Constraint.formula ψ ∈ readCtx X) (hl : lemmas.contains ψ = false)
    (hu : isUniversal ψ = true) (ha : isAdjacency ψ = false)
    (ih : ∀ φ, φ.nesting < ψ.nesting → Constraint.formula φ ∈ readCtx X →
      φ.evalT registry.theory (traceOfD registry (laidTrace registry X cert))
        (laidRealization registry X cert).tv (laidRealization registry X cert).iv) :
    ψ.evalT registry.theory (traceOfD registry (laidTrace registry X cert))
      (laidRealization registry X cert).tv (laidRealization registry X cert).iv := by
  obtain ⟨g, hg⟩ := guardedOf_of_guardedUniversals hguard hψ hu ha
  exact evalT_guarded hform hψ hl hg hlem ih h.lt_of_tLt_readCtx
    (fun a b hc => SolvedBuilt.eq_of_tEq hc) hadjacent (hmatch ψ g hψ hl hg)

end Leaf

end Tamalean.Metatheory.Refutation.SolvedForm
