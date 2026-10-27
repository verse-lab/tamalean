import Tamalean.Core.Search.Invariant.GuardedUniversals

/-!
# Every binder of a context the checker reaches occurs in its body

A quantifier's variable occurs free in the quantifier's body in a guarded formula: Tamarin asks
every bound variable to occur in a guard.  This module calls a formula whose quantifiers all have
this property one whose binders occur (`NNFFormula.bindersOccur`).  The property matters for the
opening of an existential.  The checker opens `∃x. ψ` at the supply's next metavariable `?k`, and
`∃#i. ψ` at the supply's next slot `#p`.

* The opening is capture-free.  A binder of `ψ` occurs in `ψ`, so its name is below the context's
  ceilings, below `?k` and `#p`.
* The opening's case adds a constraint the context lacks.  The bound variable occurs in `ψ`, so
  the instance mentions `?k` or `#p`.

The invariant is one of the framework's, an invariant of formulas (`bindersInv`,
`LocalInv.ofFormulas`), kept as the universals the check decides are (`GuardedUniversals.lean`).

* The pieces that add formulas add parts of the context's formulas, and their bodies with a bound
  variable renamed, through a substitution that the checker asks to be capture-free, and such a
  substitution keeps the bound variables of every atom (`Sim`, `bindersOccur_subst`).
* They add the residuals of instances of the context's universals.  An instance whose substitution
  would capture first renames its binders by injective maps, which keeps them occurring too
  (`bindersOccur_substApart`).
* A case of a source table renames a leaf's formulas, capture-free.
* A substitution of a definition is capture-checked too (`Checker.substFormula`).
* A rewriting (`normalize`) in a context that passes the shape tests over a structural carrier
  rewrites a pattern into one with the same metavariables (`metas_iff_of_openEq`), so it runs
  where the shape tests hold (`binders_rewrites`).
* No piece makes up a universal.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Formulas whose binders occur -/

/-- **Every binder of the formula occurs free in its body**: the variable of each quantifier is a
free variable of the quantifier's body. -/
def _root_.Tamalean.Core.NNFFormula.bindersOccur : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.bindersOccur && b.bindersOccur
  | .allM _ x b | .exM _ x b => b.freeTermMetas.contains x && b.bindersOccur
  | .allT i b | .exT i b => b.freeTimeMetas.contains i && b.bindersOccur

/-- The constraint is no formula, or a formula whose binders occur. -/
def _root_.Tamalean.Core.Refutation.Checker.Constraint.bindersOK : Constraint Sig → Bool
  | .formula φ => φ.bindersOccur
  | _ => true

/-- **Every binder of the context's formulas occurs in its body** (`NNFFormula.bindersOccur`).
A guarded formula has this property: Tamarin asks every bound variable to occur in a guard. -/
def _root_.Tamalean.Core.Refutation.Checker.Ctx.bindersOccurB (ctx : Ctx Sig) : Bool :=
  ctx.all Constraint.bindersOK

/-- **Every binder of the formulas of `X` occurs in its body.** -/
def BindersIn (X : Ctx Sig) : Prop := ∀ c ∈ X, c.bindersOK = true

theorem bindersIn_iff {ctx : Ctx Sig} : BindersIn ctx ↔ ctx.bindersOccurB = true := by
  simp only [BindersIn, Ctx.bindersOccurB, List.all_eq_true]

/-! ## Formulas of one skeleton -/

/-- The free metavariables of an atom are its metavariables. -/
theorem freeTermMetas_atom (b : Bool) (a : FormulaAtom Sig) :
    (NNFFormula.atom b a).freeTermMetas = a.toTrace.termMetas := rfl

/-- **Two formulas of one skeleton whose atoms agree on the bound variables have the same free
bound variables**: a variable of `E` is free in one exactly when it is free in the other. -/
theorem Sim.freeTermMetas_iff {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : ∀ u ∈ E, u ∈ φ.freeTermMetas ↔ u ∈ ψ.freeTermMetas := by
  induction h with
  | tt => exact fun _ _ => Iff.rfl
  | ff => exact fun _ _ => Iff.rfl
  | atom b ha =>
      rename_i E T a a'
      intro u hu
      cases a <;> cases a' <;> simp only [AtomAgree] at ha <;>
        simp only [NNFFormula.freeTermMetas, FormulaAtom.toTrace, TraceFormula.termMetas,
          List.mem_append, List.not_mem_nil]
      · exact ha.2.1 u hu
      · exact or_congr (ha.1 u hu) (ha.2 u hu)
  | and _ _ ihl ihr | or _ _ ihl ihr =>
      intro u hu
      simp only [NNFFormula.freeTermMetas, List.mem_append]
      exact or_congr (ihl u hu) (ihr u hu)
  | allM s x _ ih | exM s x _ ih =>
      intro u hu
      simp only [NNFFormula.freeTermMetas, List.mem_filter, decide_eq_true_eq]
      exact and_congr_left fun _ => ih u (List.mem_cons_of_mem _ hu)
  | allT i _ ih | exT i _ ih =>
      intro u hu
      simp only [NNFFormula.freeTermMetas]
      exact ih u hu

/-- **Two formulas of one skeleton whose atoms agree on the bound slots have the same free bound
slots**: a slot of `T` is free in one exactly when it is free in the other. -/
theorem Sim.freeTimeMetas_iff {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : ∀ u ∈ T, u ∈ φ.freeTimeMetas ↔ u ∈ ψ.freeTimeMetas := by
  induction h with
  | tt => exact fun _ _ => Iff.rfl
  | ff => exact fun _ _ => Iff.rfl
  | atom b ha =>
      rename_i E T a a'
      intro u hu
      cases a <;> cases a' <;> simp only [AtomAgree] at ha <;>
        simp only [NNFFormula.freeTimeMetas, FormulaAtom.toTrace, TraceFormula.timeMetas,
          List.mem_cons, List.not_mem_nil, or_false]
      · exact ha.2.2 u hu
      · exact or_congr (ha.1 u hu) (ha.2 u hu)
      · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact or_congr (h1 u hu) (h2 u hu)
        · rw [h1 u hu, h2 u hu]; exact or_comm
  | and _ _ ihl ihr | or _ _ ihl ihr =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas, List.mem_append]
      exact or_congr (ihl u hu) (ihr u hu)
  | allM s x _ ih | exM s x _ ih =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas]
      exact ih u hu
  | allT i _ ih | exT i _ ih =>
      intro u hu
      simp only [NNFFormula.freeTimeMetas, List.mem_filter, decide_eq_true_eq]
      exact and_congr_left fun _ => ih u (List.mem_cons_of_mem _ hu)

/-- **Two formulas of one skeleton whose atoms agree on the bound variables have their binders
occur alike.** -/
theorem Sim.bindersOccur_eq {E : List TermMetaId} {T : List TimeMetaId} {φ ψ : NNFFormula Sig}
    (h : Sim E T φ ψ) : φ.bindersOccur = ψ.bindersOccur := by
  induction h with
  | tt => rfl
  | ff => rfl
  | atom => rfl
  | and _ _ ihl ihr | or _ _ ihl ihr => simp only [NNFFormula.bindersOccur, ihl, ihr]
  | allM s x hb ih | exM s x hb ih =>
      simp only [NNFFormula.bindersOccur, ih]
      congr 1
      exact Bool.eq_iff_iff.mpr (by
        simpa only [List.contains_iff_mem] using hb.freeTermMetas_iff x List.mem_cons_self)
  | allT i hb ih | exT i hb ih =>
      simp only [NNFFormula.bindersOccur, ih]
      congr 1
      exact Bool.eq_iff_iff.mpr (by
        simpa only [List.contains_iff_mem] using hb.freeTimeMetas_iff i List.mem_cons_self)

/-- **A capture-free substitution keeps the binders of a formula occurring.** -/
theorem bindersOccur_subst {φ : NNFFormula Sig} {σ : TermMetaId → Sig.GTermPattern}
    {ρ : TimeMetaId → TimeMetaId} (hc : φ.captureFree σ ρ = true) :
    (φ.subst σ ρ).bindersOccur = φ.bindersOccur :=
  (sim_subst φ (E := []) (T := []) nofun nofun (fun _ _ _ _ h => nomatch h)
    (fun _ _ _ h => nomatch h) hc).bindersOccur_eq.symm

/-- **A renaming by injective maps keeps the binders of a formula occurring.** -/
theorem bindersOccur_mapVars {f : TermMetaId → TermMetaId} {g : TimeMetaId → TimeMetaId}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∀ φ : NNFFormula Sig, (φ.mapVars f g).bindersOccur = φ.bindersOccur
  | .tt | .ff | .atom _ _ => rfl
  | .and l r | .or l r => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg l,
        bindersOccur_mapVars hf hg r]
  | .allM _ x b | .exM _ x b => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg b,
        NNFFormula.freeTermMetas_mapVars hf g b, contains_map hf]
  | .allT i b | .exT i b => by
      simp only [NNFFormula.mapVars, NNFFormula.bindersOccur, bindersOccur_mapVars hf hg b,
        NNFFormula.freeTimeMetas_mapVars f hg b, contains_map hg]

/-- **Substitution with the binders renamed apart keeps the binders of a formula occurring.** -/
theorem bindersOccur_substApart (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId)
    (φ : NNFFormula Sig) : (φ.substApart σ ρ).bindersOccur = φ.bindersOccur := by
  obtain ⟨f, g, τ, ρ', hf, hg, he, hc, -⟩ := NNFFormula.substApart_eq σ ρ φ
  rw [he, bindersOccur_subst hc, bindersOccur_mapVars hf hg]

/-! ## The residual of an instance -/

theorem bindersOccur_orList :
    ∀ (ds : List (NNFFormula Sig)), (∀ d ∈ ds, d.bindersOccur = true) →
      (orList ds).bindersOccur = true
  | [], _ => rfl
  | [d], h => h d List.mem_cons_self
  | d :: e :: ds, h => by
      simp only [orList, NNFFormula.bindersOccur, Bool.and_eq_true]
      exact ⟨h d List.mem_cons_self,
        bindersOccur_orList (e :: ds) fun d' hd' => h d' (List.mem_cons_of_mem _ hd')⟩

theorem bindersOccur_of_mem_disjuncts :
    ∀ (B : NNFFormula Sig), B.bindersOccur = true → ∀ d ∈ B.disjuncts, d.bindersOccur = true
  | .or l r, h, d, hd => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rcases hd with hd | hd
      · exact bindersOccur_of_mem_disjuncts l h.1 d hd
      · exact bindersOccur_of_mem_disjuncts r h.2 d hd
  | .tt, h, d, hd | .ff, h, d, hd | .atom _ _, h, d, hd | .and _ _, h, d, hd
  | .allM _ _ _, h, d, hd | .exM _ _ _, h, d, hd | .allT _ _, h, d, hd
  | .exT _ _, h, d, hd => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact h

/-- The body the check peels off a formula whose binders occur has its binders occurring. -/
theorem bindersOccur_peelAllAux : ∀ (φ : NNFFormula Sig) (X0 : List TermMetaId)
    (I0 : List TimeMetaId), φ.bindersOccur = true → (φ.peelAllAux X0 I0).2.2.bindersOccur = true
  | .allM s x b, X0, I0, h => by
      cases s with
      | msg =>
          simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
          exact bindersOccur_peelAllAux b (x :: X0) I0 h.2
      | fresh | pub => exact h
  | .allT i b, X0, I0, h => by
      simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h
      exact bindersOccur_peelAllAux b X0 (i :: I0) h.2
  | .tt, _, _, h | .ff, _, _, h | .atom _ _, _, _, h | .and _ _, _, _, h
  | .or _ _, _, _, h | .exM _ _ _, _, _, h | .exT _ _, _, _, h => h

/-- **The residual of an instance of a formula whose binders occur has its binders occurring**:
a disjunction of instances of disjuncts of its body, with their binders renamed apart where one
would capture. -/
theorem instantiateE_bindersOccur {registry : GRuleRegistry Sig}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig} {φ ψ : NNFFormula Sig}
    {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (hφ : φ.bindersOccur = true) : ψ.bindersOccur = true := by
  unfold instantiateE at h
  cases h
  refine bindersOccur_orList _ fun d hd => ?_
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
  simp only [Function.comp]
  rw [← (sim_canonTEqAll [] [] _).bindersOccur_eq, bindersOccur_substApart]
  exact bindersOccur_of_mem_disjuncts _ (bindersOccur_peelAllAux φ [] [] hφ) d₀
    (List.mem_filter.mp hd₀).1

/-! ## The invariant -/

/-- **The invariant**: a formula is good where its binders occur.  It constrains formulas. -/
def bindersInv : LocalInv Sig := .ofFormulas NNFFormula.bindersOccur fun _ _ => rfl

theorem holds_bindersInv {ctx : Ctx Sig} : (bindersInv (Sig := Sig)).Holds ctx ↔ BindersIn ctx :=
  ⟨fun h c hc => by cases c <;> first | rfl | exact h _ hc _ rfl,
    fun h _ hc φ he => by subst he; exact h _ hc⟩

/-- **Every piece keeps the invariant**: a conjunct or a disjunct of a formula whose binders occur
has them occurring, and so has the body of an existential, through a capture-free substitution, and
the residual of an instance; a case of the table renames a leaf that keeps it. -/
theorem binders_keeps (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    {table : List (SourceEntry Sig)} (ht : bindersInv.OnTable table) :
    ∀ p : Piece Sig, p.Keeps registry table bindersInv :=
  LocalInv.ofFormulas_keeps registry
    (fun hp h => by
      cases hp <;> simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h <;>
        first | exact h.1 | exact h.2)
    (fun h => by simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h; exact h.2)
    (fun h => by simp only [NNFFormula.bindersOccur, Bool.and_eq_true] at h; exact h.2)
    (fun hcf h => (bindersOccur_subst hcf).trans h)
    (fun hψ h => instantiateE_bindersOccur hψ h) ht

/-- **Both rewrites keep the invariant, with the shape tests**: a rewriting of a context that passes
them, over a structural carrier, rewrites a pattern into one with the same metavariables, or none
of the context's patterns. -/
theorem binders_rewrites (registry : GRuleRegistry Sig)
    (hT : registry.theory.constructorStructural = true) :
    (bindersInv (Sig := Sig)).RewritesWhere registry (shapeInv ShapeTest.scope) :=
  LocalInv.ofFormulas_rewritesWhere registry (fun hcf h => (bindersOccur_subst hcf).trans h)
    fun {_ p q φ} hf hsh hφ h => by
      cases hp' : p.passes ShapeTest.scope
      · rw [replaceFormula_of_passes hp' φ (hsh _ hφ)]
        exact h
      · have hp := GTermPattern.constructorOnly_of_scope hp'
        have hq := GTermPattern.constructorOnly_of_scope (Reduction.normalize_scope hf.2.2 hp')
        rw [← (sim_replaceFormula (metas_iff_of_openEq hT hp hq hf.2.1) [] [] φ).bindersOccur_eq]
        exact h

/-! ## The contexts the checker reaches -/

/-- **Every binder of a context the checker reaches occurs in its body**, over a structural
carrier without a table of variants and without a group, on a registry whose rules pass the shape
tests of the scope, from a seed whose binders occur and that passes the tests, with a source table
whose leaves keep both: the shape tests run with it, since a rewriting keeps it only in a context
that passes them. -/
theorem Reached.bindersOccur {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} {table : List (SourceEntry Sig)}
    (hT : registry.theory.constructorStructural = true) (hv : registry.theory.variants = [])
    (hg : registry.theory.groups = []) (hrules : RulesPass ShapeTest.scope registry)
    (hseed : ctx₀.bindersOccurB = true) (hseedPass : Passes ShapeTest.scope ctx₀)
    (hD : GraphTable D table) (ht : bindersInv.OnTable table)
    (htPass : TablePasses ShapeTest.scope table)
    (h : Reached registry D ctx₀ ctx) : BindersIn ctx :=
  holds_bindersInv.mp (LocalInv.holds_and.mp (h.holds hv hg hD
    (fun p => Piece.Keeps.and (shape_keeps registry hrules .scope htPass p)
      (binders_keeps registry ht p))
    ((shape_rewrites registry .scope).andWhere (binders_rewrites registry hT))
    (LocalInv.holds_and.mpr ⟨hseedPass, holds_bindersInv.mpr (bindersIn_iff.mpr hseed)⟩))).2

end Tamalean.Core.Refutation.Search
