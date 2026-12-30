module

public import Tamalean.Engine.Search.Reachable
public import Tamalean.Metatheory.Search.MatchModuloComplete
public import Tamalean.Metatheory.Search.VariableCarry
public import Tamalean.Metatheory.Search.FormulasHold
public import Tamalean.Metatheory.Search.OpeningMoves
import Tamalean.Metatheory.Proof.Constraints.ExpandSound

/-!
# Normal forms at argument-wise positions

The saturation reads a guarded universal's instances by matching its guards against the leaf's
observations, modulo the theory where the carrier is not structural.  The scope of the
completeness statements asks that a guard bind each binder it is the first to mention below
symbols at which the carrier normalizes argument-wise only (`varsArgwise` at `argwiseGate`).  This
file proves what that buys at the level of terms:

* **At a gated symbol the normal form is taken argument by argument** (`argwiseGate_sound`), for
  ground terms and for the open normal form of a pattern (`normPat_func_of_gate`), so a normal
  form with a gated head has normal forms as arguments (`normPat_args_of_gate`).
* **A gated symbol is not associative and commutative** (`acSymbols_contains_of_gate`): it would
  give `f(a, b)` and `f(b, a)` one normal form for two fresh names `a` and `b`.  So a pattern
  whose binders sit at argument-wise positions has them at positions the matcher modulo AC reads
  congruently (`varsCongruent_of_varsArgwise`), and a well-formed pattern applies every AC symbol
  to two arguments (`acBinary_of_wellFormed`).
* **Normalizing keeps the binders where they are** (`varsArgwise_normPat`,
  `mem_metas_normPat_of_varsArgwise`): a binder at argument-wise positions stays in the normal
  form there, and a subterm without one normalizes to a subterm without one, since normalization
  names no metavariable the term does not (`GTheory.NamesKept`).
* **The instance of a normal form at its binders normalizes to the instance at the binders'
  normal forms** (`normPat_subst_instVars`), and patterns with one normal form keep it under every
  substitution (`normPat_subst_congr`), by the carrier's open-comparison law
  (`GTheory.freshSubstStable`).
* **A binder at an argument-wise position is fixed by the normal form of the term**
  (`normTerm_var_eq_of_argwisePath`): two valuations under which the term has one normal form give
  the binder one normal form, which is a subterm of the term's
  (`isSubterm_normTerm_of_argwisePath`).
* **A subterm of the normal form of an instance at the construction's names is an instance of a
  pattern** (`exists_pattern_of_subterm_normTerm`): its names are the pattern's or the names the
  construction gives its variables, so replacing the latter by the variables gives a pattern
  without destructors, well formed and within the leaf's names.  The open normal form of such a
  pattern is such a pattern too (`normPat_bindable`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm Tamalean.Engine.Refutation.SolvedForm
  Tamalean.Metatheory.TraceEval Tamalean.Engine.TraceEval

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal forms at a gated symbol -/

/-- **At a gated symbol the carrier normalizes argument by argument.** -/
theorem argwiseGate_sound {T : GTheory Sig} {f : Sig.FunSym} (h : argwiseGate T f = true)
    (args : List Sig.GTerm) :
    T.normTerm (.func f args) = .func f (args.map T.normTerm) :=
  T.argwiseAt_sound h args

/-- **The open normal form of an application of a gated symbol is the application of the symbol
to the arguments' open normal forms.** -/
theorem normPat_func_of_gate {T : GTheory Sig} {f : Sig.FunSym} (h : argwiseGate T f = true)
    (ps : List Sig.GTermPattern) :
    normPat T (.func f ps) = .func f (ps.map (normPat T)) := by
  unfold normPat
  rw [GTermPattern.encode_func, argwiseGate_sound h, GTermPattern.decode_func, List.map_map,
    List.map_map]
  rfl

/-- **An open normal form with a gated head has open normal forms as arguments.** -/
theorem normPat_args_of_gate {T : GTheory Sig} {f : Sig.FunSym} (h : argwiseGate T f = true)
    {ps : List Sig.GTermPattern} (hn : normPat T (.func f ps) = .func f ps) :
    ∀ p ∈ ps, normPat T p = p := by
  rw [normPat_func_of_gate h, GTerm.func.injEq] at hn
  exact List.eq_of_map_eq_self hn.2

/-- **An atom is its own open normal form.** -/
theorem normPat_of_atom {T : GTheory Sig} {p : Sig.GTermPattern}
    (hp : ∀ f ps, p ≠ .func f ps) : normPat T p = p := by
  unfold normPat
  cases p with
  | metaVar m => rw [GTermPattern.encode, T.atomsFixed.1, ← GTermPattern.encode,
      GTermPattern.decode_encode]
  | fresh n => rw [GTermPattern.encode, T.atomsFixed.1, ← GTermPattern.encode,
      GTermPattern.decode_encode]
  | const c => rw [GTermPattern.encode, T.atomsFixed.2, ← GTermPattern.encode,
      GTermPattern.decode_encode]
  | func f ps => exact absurd rfl (hp f ps)

/-! ## A gated symbol is no AC symbol -/

/-- **A gated symbol is not one of the carrier's AC symbols**: normalized argument by argument,
`f(~0, ~1)` and `f(~1, ~0)` keep their atoms in place, so they have two normal forms. -/
theorem acSymbols_contains_of_gate {T : GTheory Sig} {f : Sig.FunSym}
    (h : argwiseGate T f = true) : (acSymbols T).contains f = false := by
  rcases hc : (acSymbols T).contains f
  · rfl
  · exfalso
    have hm : f ∈ acSymbols T := by simpa using hc
    simp only [acSymbols, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
    have hcomm := hm.2.1.2
    rw [argwiseGate_sound h, argwiseGate_sound h] at hcomm
    simp only [List.map_cons, List.map_nil, T.atomsFixed.1, GTerm.func.injEq, List.cons.injEq,
      GTerm.fresh.injEq] at hcomm
    omega

/-- **`varsArgwiseList` is `varsArgwise` of every pattern of the list.** -/
theorem varsArgwiseList_eq (arg : Sig.FunSym → Bool) (vars : List TermMetaId)
    (ps : List Sig.GTermPattern) : varsArgwiseList arg vars ps = ps.all (varsArgwise arg vars) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [varsArgwiseList, ih]

/-- **A pattern none of whose metavariables is in `vars` has none below any symbol.** -/
theorem varsArgwise_of_metas {arg : Sig.FunSym → Bool} {vars : List TermMetaId} :
    ∀ p : Sig.GTermPattern, (∀ v ∈ p.metas, v ∉ vars) → varsArgwise arg vars p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro h
      simp only [varsArgwise]
      split
      · rw [varsArgwiseList_eq, List.all_eq_true]
        exact fun q hq => ih q hq fun v hv => h v (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hv⟩)
      · exact List.all_eq_true.mpr fun v hv => by simpa using h v hv

/-- **`varsArgwise` at an application**: through a symbol at which `arg` holds argument by argument,
and below any other symbol no variable of `vars` at all. -/
theorem varsArgwise_func (arg : Sig.FunSym → Bool) (vars : List TermMetaId) (f : Sig.FunSym)
    (ps : List Sig.GTermPattern) :
    varsArgwise arg vars (.func f ps) = true ↔
      (arg f = true → ∀ p ∈ ps, varsArgwise arg vars p = true) ∧
        (arg f = false → ∀ v ∈ (GTermPattern.func f ps).metas, v ∉ vars) := by
  simp only [varsArgwise]
  split
  · rename_i hf
    simp [varsArgwiseList_eq, hf]
  · rename_i hf
    have hf' : arg f = false := by simpa using hf
    constructor
    · intro h
      exact ⟨fun h' => absurd h' hf, fun _ v hv => by simpa using List.all_eq_true.mp h v hv⟩
    · rintro ⟨-, h⟩
      exact List.all_eq_true.mpr fun v hv => by simpa using h hf' v hv

/-- **A substitution keeps the variables of `vars` at argument-wise positions** where, on the
pattern's variables, it leaves each of them alone and puts none of them in for another. -/
theorem varsArgwise_subst_true {arg : Sig.FunSym → Bool} {vars : List TermMetaId}
    {τ : TermMetaId → Sig.GTermPattern} :
    ∀ p : Sig.GTermPattern, varsArgwise arg vars p = true →
      (∀ m ∈ p.metas, m ∈ vars → τ m = .metaVar m) →
      (∀ m ∈ p.metas, m ∉ vars → ∀ v ∈ (τ m).metas, v ∉ vars) →
      varsArgwise arg vars (p.subst τ) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ hin hout
      by_cases hm : m ∈ vars
      · rw [GTermPattern.subst_metaVar, hin m (by simp) hm]; rfl
      · rw [GTermPattern.subst_metaVar]
        exact varsArgwise_of_metas _ (hout m (by simp) hm)
  | fresh _ | const _ => intro _ _ _; rfl
  | func f ps ih =>
      intro h hin hout
      rw [varsArgwise_func] at h
      rw [GTermPattern.subst_func, varsArgwise_func]
      have hmem : ∀ q ∈ ps, ∀ m ∈ q.metas, m ∈ (GTermPattern.func f ps).metas := fun q hq m hm => by
        simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hm⟩
      refine ⟨fun hf q hq => ?_, fun hf v hv => ?_⟩
      · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
        exact ih q₀ hq₀ (h.1 hf q₀ hq₀) (fun m hm => hin m (hmem q₀ hq₀ m hm))
          fun m hm => hout m (hmem q₀ hq₀ m hm)
      · have hv' : v ∈ ((GTermPattern.func f ps).subst τ).metas := by
          rw [GTermPattern.subst_func]; exact hv
        obtain ⟨m, hm, hvm⟩ := GTermPattern.mem_metas_subst_of τ _ hv'
        by_cases hmv : m ∈ vars
        · exact absurd hmv (h.2 hf m hm)
        · exact hout m hm hmv v hvm


/-- **A pattern none of whose metavariables is in `vars` has none below an AC symbol.** -/
theorem varsCongruent_of_metas {acs : List Sig.FunSym} {vars : List TermMetaId} :
    ∀ p : Sig.GTermPattern, (∀ v ∈ p.metas, v ∉ vars) → varsCongruent acs vars p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro h
      simp only [varsCongruent]
      split
      · exact List.all_eq_true.mpr fun v hv => by simpa using h v hv
      · rw [varsCongruentList_eq, List.all_eq_true]
        exact fun q hq => ih q hq fun v hv => h v (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hv⟩)

/-- **A pattern whose variables sit at argument-wise positions has them at positions the matcher
modulo AC reads congruently**: no gated symbol is an AC symbol. -/
theorem varsCongruent_of_varsArgwise {T : GTheory Sig} {vars : List TermMetaId} :
    ∀ p : Sig.GTermPattern, varsArgwise (argwiseGate T) vars p = true →
      varsCongruent (acSymbols T) vars p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro h
      rw [varsArgwise_func] at h
      cases hf : argwiseGate T f
      · have hm := h.2 hf
        simp only [varsCongruent]
        split
        · exact List.all_eq_true.mpr fun v hv => by simpa using hm v hv
        · rw [varsCongruentList_eq, List.all_eq_true]
          exact fun q hq => varsCongruent_of_metas q fun v hv => hm v (by
            simp only [GTermPattern.metas_func, List.mem_flatMap]; exact ⟨q, hq, hv⟩)
      · simp only [varsCongruent, acSymbols_contains_of_gate hf, Bool.false_eq_true, ↓reduceIte,
          varsCongruentList_eq, List.all_eq_true]
        exact fun q hq => ih q hq (h.1 hf q hq)

/-- **`varsCongruent_of_varsArgwise` for every pattern of a list.** -/
theorem varsCongruentList_of_varsArgwiseList {T : GTheory Sig} {vars : List TermMetaId}
    {ps : List Sig.GTermPattern} (h : varsArgwiseList (argwiseGate T) vars ps = true) :
    varsCongruentList (acSymbols T) vars ps = true := by
  rw [varsArgwiseList_eq, List.all_eq_true] at h
  rw [varsCongruentList_eq, List.all_eq_true]
  exact fun p hp => varsCongruent_of_varsArgwise p (h p hp)

/-- **A well-formed pattern applies every AC symbol to two arguments**: the carrier's AC symbols
are binary. -/
theorem acBinary_of_wellFormed {T : GTheory Sig} :
    ∀ p : Sig.GTermPattern, p.wellFormed = true → acBinary (acSymbols T) p = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro h
      rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      simp only [acBinary, acBinaryList_eq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq]
      refine ⟨?_, fun q hq => ih q hq (h.2 q hq)⟩
      cases hc : (acSymbols T).contains f
      · exact .inl rfl
      · right
        have hm : f ∈ acSymbols T := by simpa using hc
        simp only [acSymbols, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hm
        rw [h.1]
        exact hm.2.1.1

/-! ## Normalizing keeps the binders in place -/

/-- **Normalizing a pattern without destructors keeps its binders at argument-wise positions**,
and keeps each of them that it has: through a gated head normalization goes argument by argument,
and the normal form of a subterm without a binder has none, normalization naming no metavariable
the term does not (`Carries.mem_metas`). -/
theorem varsArgwise_normPat_and {T : GTheory Sig} (hK : T.NamesKept) {vars : List TermMetaId} :
    ∀ p : Sig.GTermPattern, p.constructorOnly = true → varsArgwise (argwiseGate T) vars p = true →
      varsArgwise (argwiseGate T) vars (normPat T p) = true ∧
        ∀ v ∈ vars, v ∈ p.metas → v ∈ (normPat T p).metas := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro _ _
      rw [normPat_of_atom (by intro f ps h; cases h)]
      exact ⟨rfl, fun _ _ h => h⟩
  | fresh n =>
      intro _ _
      rw [normPat_of_atom (by intro f ps h; cases h)]
      exact ⟨rfl, fun _ _ h => h⟩
  | const c =>
      intro _ _
      rw [normPat_of_atom (by intro f ps h; cases h)]
      exact ⟨rfl, fun _ _ h => h⟩
  | func f ps ih =>
      intro hco h
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [varsArgwise_func] at h
      cases hf : argwiseGate T f
      · have hm := h.2 hf
        refine ⟨varsArgwise_of_metas _ fun v hv => hm v ?_, fun v hv hvp => absurd hv (hm v hvp)⟩
        exact Carries.mem_metas hK (by
          rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
          exact hco) hv
      · rw [normPat_func_of_gate hf, varsArgwise_func]
        refine ⟨⟨fun _ q hq => ?_, fun h' => absurd h' (by simp [hf])⟩, fun v hv hvp => ?_⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
          exact (ih a ha (hco.2 a ha) (h.1 hf a ha)).1
        · simp only [GTermPattern.metas_func, List.mem_flatMap, List.mem_map] at hvp ⊢
          obtain ⟨a, ha, hva⟩ := hvp
          exact ⟨_, ⟨a, ha, rfl⟩, (ih a ha (hco.2 a ha) (h.1 hf a ha)).2 v hv hva⟩

/-- **The open normal form of a pattern without destructors has its binders where the pattern
has them**: at argument-wise positions only. -/
theorem varsArgwise_normPat {T : GTheory Sig} (hK : T.NamesKept) {vars : List TermMetaId}
    {p : Sig.GTermPattern} (hco : p.constructorOnly = true)
    (h : varsArgwise (argwiseGate T) vars p = true) :
    varsArgwise (argwiseGate T) vars (normPat T p) = true :=
  (varsArgwise_normPat_and hK p hco h).1

/-- **A binder at argument-wise positions stays in the open normal form.** -/
theorem mem_metas_normPat_of_varsArgwise {T : GTheory Sig} (hK : T.NamesKept)
    {vars : List TermMetaId} {p : Sig.GTermPattern} (hco : p.constructorOnly = true)
    (h : varsArgwise (argwiseGate T) vars p = true) :
    ∀ v ∈ vars, v ∈ p.metas → v ∈ (normPat T p).metas :=
  (varsArgwise_normPat_and hK p hco h).2

/-! ## Instances of normal forms -/

/-- **The instance of an open normal form at its binders normalizes to the instance at the
binders' normal forms**, where the binders sit at argument-wise positions: through a gated head
argument by argument, each argument a normal form, and below any other head no binder, so that
the substitution leaves the subterm as it is. -/
theorem normPat_subst_instVars {T : GTheory Sig} {U : List TermMetaId}
    {τ : TermMetaId → Sig.GTermPattern} :
    ∀ P : Sig.GTermPattern, normPat T P = P → varsArgwise (argwiseGate T) U P = true →
      normPat T (P.subst (instVars U τ)) = P.subst (instVars U fun v => normPat T (τ v)) := by
  intro P
  induction P using GTermPattern.inductionOn with
  | metaVar v =>
      intro _ _
      simp only [GTermPattern.subst_metaVar, instVars]
      split
      · rfl
      · exact normPat_of_atom (by intro f ps h; cases h)
  | fresh n => intro hP _; exact hP
  | const c => intro hP _; exact hP
  | func f ps ih =>
      intro hP h
      rw [varsArgwise_func] at h
      cases hf : argwiseGate T f
      · have hm := h.2 hf
        have hs : ∀ σ : TermMetaId → Sig.GTermPattern, (∀ v, v ∉ U → σ v = .metaVar v) →
            (GTermPattern.func f ps).subst σ = .func f ps := fun σ hσ =>
          GTermPattern.subst_eq_self_of _ fun m hm' => hσ m (hm m hm')
        rw [hs _ (fun v hv => by simp [instVars, hv]), hs _ (fun v hv => by simp [instVars, hv])]
        exact hP
      · have hargs := normPat_args_of_gate hf hP
        rw [GTermPattern.subst_func, GTermPattern.subst_func, normPat_func_of_gate hf, List.map_map]
        congr 1
        exact List.map_congr_left fun q hq => ih q hq (hargs q hq) (h.1 hf q hq)

/-- **The encoding of an instance is the encoding of the pattern with the encodings of the values
put in for the atoms of the variables.** -/
theorem encode_subst (τ : TermMetaId → Sig.GTermPattern) :
    ∀ p : Sig.GTermPattern, (p.subst τ).encode =
      p.encode.substFresh fun a =>
        ((GTermPattern.decodeAtom (OpenAtom.ofNat a)).subst τ).encode := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => simp [GTermPattern.encode, GTermPattern.decodeAtom]
  | fresh k => simp [GTermPattern.encode, GTermPattern.decodeAtom]
  | const c => rfl
  | func f ps ih =>
      simp only [GTermPattern.subst_func, GTermPattern.encode_func, GTerm.substFresh_func,
        List.map_map]
      congr 1
      exact List.map_congr_left fun q hq => ih q hq

/-- **Patterns with one open normal form keep it under every substitution**: their encodings
normalize alike, and by the carrier's open-comparison law (`GTheory.freshSubstStable`) so do they
with the encodings of the values put in for the atoms of the variables. -/
theorem normPat_subst_congr {T : GTheory Sig} {p q : Sig.GTermPattern}
    (h : normPat T p = normPat T q) (τ : TermMetaId → Sig.GTermPattern) :
    normPat T (p.subst τ) = normPat T (q.subst τ) := by
  have he : T.normTerm p.encode = T.normTerm q.encode := by
    have := congrArg GTermPattern.encode h
    simpa only [normPat, GTermPattern.encode_decode] using this
  unfold normPat
  rw [encode_subst, encode_subst, T.freshSubstStable _ _ _ he]

/-- **Substituting into the open normal form normalizes as substituting into the pattern.** -/
theorem normPat_subst_normPat {T : GTheory Sig} (p : Sig.GTermPattern)
    (τ : TermMetaId → Sig.GTermPattern) :
    normPat T ((normPat T p).subst τ) = normPat T (p.subst τ) :=
  normPat_subst_congr (normPat_idem T p) τ

/-! ## A binder at an argument-wise position -/

/-- **A binder of `vars` that the pattern has at argument-wise positions only has a path there.** -/
theorem argwisePath?_of_varsArgwise {arg : Sig.FunSym → Bool} {vars : List TermMetaId}
    {x : TermMetaId} (hx : x ∈ vars) :
    ∀ p : Sig.GTermPattern, x ∈ p.metas → varsArgwise arg vars p = true →
      (argwisePath? arg x p).isSome = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro hm _
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm
      subst hm
      simp [argwisePath?]
  | fresh _ | const _ => intro hm; simp at hm
  | func f ps ih =>
      intro hm h
      rw [varsArgwise_func] at h
      cases hf : arg f
      · exact absurd hx (h.2 hf x hm)
      · simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨a, ha, hxa⟩ := hm
        exact argwisePath?_func_isSome_iff.mpr ⟨hf, a, ha, ih a ha hxa (h.1 hf a ha)⟩

/-- **A binder at an argument-wise position has one normal form where the term has one**: two
valuations under which the term has one normal form give the binder one. -/
theorem normTerm_var_eq_of_argwisePath {T : GTheory Sig} {x : TermMetaId}
    {ν₁ ν₂ : Sig.TermValuation} :
    ∀ G : Sig.GTermPattern, (argwisePath? (argwiseGate T) x G).isSome = true →
      T.normTerm (G.eval ν₁) = T.normTerm (G.eval ν₂) → T.normTerm (ν₁ x) = T.normTerm (ν₂ x) := by
  intro G
  induction G using GTermPattern.inductionOn with
  | metaVar y =>
      intro hp h
      have hy := mem_metas_of_argwisePath _ hp
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hy
      subst hy
      exact h
  | fresh _ | const _ => intro hp; simp [argwisePath?] at hp
  | func f ps ih =>
      intro hp h
      obtain ⟨hf, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp hp
      rw [GTermPattern.eval_func, GTermPattern.eval_func, argwiseGate_sound hf,
        argwiseGate_sound hf, GTerm.func.injEq, List.map_map, List.map_map] at h
      exact ih a ha hs (List.map_inj_left.mp h.2 a ha)

/-- **The normal form of a binder at an argument-wise position is a subterm of the term's.** -/
theorem isSubterm_normTerm_of_argwisePath {T : GTheory Sig} {x : TermMetaId}
    {ν : Sig.TermValuation} :
    ∀ G : Sig.GTermPattern, (argwisePath? (argwiseGate T) x G).isSome = true →
      (T.normTerm (ν x)).IsSubterm (T.normTerm (G.eval ν)) := by
  intro G
  induction G using GTermPattern.inductionOn with
  | metaVar y =>
      intro hp
      have hy := mem_metas_of_argwisePath _ hp
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hy
      subst hy
      exact .refl _
  | fresh _ | const _ => intro hp; simp [argwisePath?] at hp
  | func f ps ih =>
      intro hp
      obtain ⟨hf, a, ha, hs⟩ := argwisePath?_func_isSome_iff.mp hp
      rw [GTermPattern.eval_func, argwiseGate_sound hf, List.map_map]
      exact .func (List.mem_map_of_mem ha) (ih a ha hs)

/-! ## Patterns within the leaf's names -/

/-- **A pattern is within `B` and `U` exactly where each of its names is**: a fresh name below
`B`, a public name in `U`. -/
theorem patWithin_iff_leaves {B : Nat} {U : List String} :
    ∀ q : Sig.GTermPattern, PatWithin B U q ↔
      ∀ x ∈ q.leaves, (∃ k, x = .fresh k ∧ k < B) ∨ ∃ c, x = .const c ∧ c ∈ U := by
  intro q
  induction q using GTermPattern.inductionOn with
  | metaVar m =>
      simp [PatWithin, GTerm.freshCeil, patConsts, GTermPattern.leaves]
  | fresh n =>
      simp only [PatWithin, GTerm.freshCeil, patConsts, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true, GTermPattern.leaves, List.mem_singleton,
        forall_eq, GTerm.fresh.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false,
        or_false]
      omega
  | const c =>
      simp [PatWithin, GTerm.freshCeil, patConsts, GTermPattern.leaves]
  | func f args ih =>
      rw [patWithin_func, GTermPattern.leaves_func]
      constructor
      · intro h x hx
        obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp hx
        exact (ih a ha).mp (h a ha) x hxa
      · intro h a ha
        exact (ih a ha).mpr fun x hx => h x (List.mem_flatMap.mpr ⟨a, ha, hx⟩)

/-- **The open normal form of a pattern without destructors and well formed is one, with no
metavariable and no name the pattern does not have**: normalization invents no name
(`GTheory.NamesKept`) and keeps constructor terms of the declared arities
(`GTheory.ConstructionLaws`), as in `normNodeTerm_eq_normPat`. -/
theorem normPat_bindable {T : GTheory Sig} (hK : T.NamesKept) (hL : T.ConstructionLaws)
    {p : Sig.GTermPattern} (hco : p.constructorOnly = true) (hwf : p.wellFormed = true) :
    (normPat T p).constructorOnly = true ∧ (normPat T p).wellFormed = true ∧
      (∀ m ∈ (normPat T p).metas, m ∈ p.metas) ∧
      ∀ B U, PatWithin B U p → PatWithin B U (normPat T p) := by
  obtain ⟨hco', hwf'⟩ := hL.constructible _ (encode_constructorOnly p hco)
    (encode_wellFormed p hwf)
  obtain ⟨hc, hw⟩ := decode_constructorOnly_wellFormed _ hco' hwf'
  refine ⟨hc, hw, fun m hm => Carries.mem_metas hK hco hm, fun B U hp => ?_⟩
  rw [patWithin_iff_leaves] at hp ⊢
  intro x hx
  have hx' := (mem_leaves_iff_encode (normPat T p)).mp hx
  rw [show (normPat T p).encode = T.normTerm p.encode from GTermPattern.encode_decode _] at hx'
  refine hp x ((mem_leaves_iff_encode p).mpr ?_)
  rcases hx' with ⟨k, rfl, h⟩ | ⟨c, rfl, h⟩
  · exact .inl ⟨k, rfl, hK.fresh_subterm _ (encode_constructorOnly p hco) h⟩
  · exact .inr ⟨c, rfl, hK.const_subterm _ (encode_constructorOnly p hco) h⟩

/-! ## Subterms of a normal form as instances of patterns -/

/-- **A subterm of a term without destructors has none.** -/
theorem constructorOnly_of_isSubterm {u t : Sig.GTerm} (hsub : u.IsSubterm t)
    (ht : t.constructorOnly = true) : u.constructorOnly = true := by
  induction hsub with
  | refl => exact ht
  | @func f args a ha _ ih =>
      refine ih ?_
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at ht
      exact ht.2 a ha

/-- **An atom of an instance is a name of the pattern or within the value of one of its
variables.** -/
theorem atom_subterm_eval {θ : Sig.TermValuation} {x : Sig.GTerm}
    (hx : ∀ f args, x ≠ .func f args) :
    ∀ R : Sig.GTermPattern, x.IsSubterm (R.eval θ) →
      (∃ m ∈ R.metas, x.IsSubterm (θ m)) ∨ x ∈ R.leaves := by
  intro R
  induction R using GTermPattern.inductionOn with
  | metaVar m => intro h; exact .inl ⟨m, by simp, h⟩
  | fresh n =>
      intro h
      cases h
      exact .inr (by simp [GTermPattern.leaves])
  | const c =>
      intro h
      cases h
      exact .inr (by simp [GTermPattern.leaves])
  | func f args ih =>
      intro h
      rw [GTermPattern.eval_func] at h
      cases h with
      | refl => exact absurd rfl (hx f _)
      | func ha hs =>
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          rcases ih b hb hs with ⟨m, hm, hsm⟩ | hl
          · refine .inl ⟨m, ?_, hsm⟩
            simp only [GTermPattern.metas_func, List.mem_flatMap]
            exact ⟨b, hb, hm⟩
          · rw [GTermPattern.leaves_func]
            exact .inr (List.mem_flatMap.mpr ⟨b, hb, hl⟩)

/-- **Terms each an instance of a pattern with a property are the instances of a list of patterns
with the property.** -/
theorem exists_map_eval {θ : Sig.TermValuation} {Q : Sig.GTermPattern → Prop} :
    ∀ args : List Sig.GTerm, (∀ a ∈ args, ∃ q : Sig.GTermPattern, q.eval θ = a ∧ Q q) →
      ∃ qs : List Sig.GTermPattern, qs.map (·.eval θ) = args ∧ ∀ q ∈ qs, Q q
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: as, h => by
      obtain ⟨q, hq, hQ⟩ := h a List.mem_cons_self
      obtain ⟨qs, hqs, hQs⟩ := exists_map_eval as fun b hb => h b (List.mem_cons_of_mem _ hb)
      refine ⟨q :: qs, by simp [hq, hqs], fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hQ
      · exact hQs r hr

/-- **A term without destructors and well formed, every atom of which is one of an instance of a
pattern `R` at values that are names, is an instance of a pattern without destructors and well
formed, within `R`'s bounds, with only `R`'s variables**: an atom that is a name of `R` stays, and
one that is the value of a variable of `R` becomes the variable. -/
theorem exists_pattern_of_atoms {θ : Sig.TermValuation}
    (hθ : ∀ m, (∃ c, θ m = .const c) ∨ ∃ k, θ m = .fresh k)
    {B : Nat} {U : List String} {R : Sig.GTermPattern} (hR : PatWithin B U R) :
    ∀ t : Sig.GTerm, t.constructorOnly = true → t.wellFormed = true →
      (∀ x : Sig.GTerm, x.IsSubterm t → (∀ f args, x ≠ .func f args) → x.IsSubterm (R.eval θ)) →
      ∃ q : Sig.GTermPattern, q.eval θ = t ∧ PatWithin B U q ∧ q.constructorOnly = true ∧
        q.wellFormed = true ∧ ∀ m ∈ q.metas, m ∈ R.metas := by
  -- an atom: a name of `R`, or the value of a variable of `R`
  have atom : ∀ x : Sig.GTerm, (∀ f args, x ≠ .func f args) → x.IsSubterm (R.eval θ) →
      ∃ q : Sig.GTermPattern, q.eval θ = x ∧ PatWithin B U q ∧ q.constructorOnly = true ∧
        q.wellFormed = true ∧ ∀ m ∈ q.metas, m ∈ R.metas := by
    intro x hx hs
    rcases atom_subterm_eval hx R hs with ⟨m, hm, hsm⟩ | hl
    · have hxm : θ m = x := by
        rcases hθ m with ⟨c, hc⟩ | ⟨k, hk⟩
        · rw [hc] at hsm ⊢; cases hsm; rfl
        · rw [hk] at hsm ⊢; cases hsm; rfl
      refine ⟨.metaVar m, hxm, (patWithin_iff_leaves _).mpr (by simp [GTermPattern.leaves]),
        rfl, rfl, fun m' hm' => ?_⟩
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hm'
      exact hm' ▸ hm
    · rcases (patWithin_iff_leaves R).mp hR x hl with ⟨k, rfl, hk⟩ | ⟨c, rfl, hc⟩
      · exact ⟨.fresh k, rfl, (patWithin_iff_leaves _).mpr (by simp [GTermPattern.leaves, hk]),
          rfl, rfl, by simp⟩
      · exact ⟨.const c, rfl, (patWithin_iff_leaves _).mpr (by simp [GTermPattern.leaves, hc]),
          rfl, rfl, by simp⟩
  intro t
  induction t using GTerm.inductionOn with
  | fresh n =>
      intro _ _ h
      exact atom _ (fun _ _ h => by cases h) (h _ (.refl _) fun _ _ h => by cases h)
  | const c =>
      intro _ _ h
      exact atom _ (fun _ _ h => by cases h) (h _ (.refl _) fun _ _ h => by cases h)
  | func f args ih =>
      intro hco hwf h
      rw [GTerm.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hco
      rw [GTerm.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hwf
      obtain ⟨qs, hqs, hQ⟩ := exists_map_eval (θ := θ) args fun a ha =>
        ih a ha (hco.2 a ha) (hwf.2 a ha) fun x hx => h x (.func ha hx)
      refine ⟨.func f qs, by rw [GTermPattern.eval_func, hqs], ?_, ?_, ?_, ?_⟩
      · exact (patWithin_func f qs).mpr fun q hq => (hQ q hq).1
      · rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true]
        exact ⟨hco.1, fun q hq => (hQ q hq).2.1⟩
      · rw [GTermPattern.wellFormed_func, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
        refine ⟨?_, fun q hq => (hQ q hq).2.2.1⟩
        rw [← hwf.1, ← hqs, List.length_map]
      · intro m hm
        simp only [GTermPattern.metas_func, List.mem_flatMap] at hm
        obtain ⟨q, hq, hmq⟩ := hm
        exact (hQ q hq).2.2.2 m hmq

/-- **A subterm of the normal form of an instance at the construction's names is an instance of a
pattern without destructors, well formed, within the leaf's names, with only the instance's
variables**: the normal form names no atom the instance does not (`GTheory.NamesKept`), an atom of
the instance is a name of the pattern or the name the construction gives one of its variables
(`openNames_cases`), and the normal form of a term without destructors and well formed is one
(`GTheory.ConstructionLaws`), and so is a subterm of it. -/
theorem exists_pattern_of_subterm_normTerm {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {X : Ctx Sig}
    (hK : registry.theory.NamesKept) (hL : registry.theory.ConstructionLaws)
    {R : Sig.GTermPattern} (hRw : PatWithin (openBase registry X) (usedNames registry X) R)
    (hco : R.constructorOnly = true) (hwf : R.wellFormed = true) {t : Sig.GTerm}
    (ht : t.IsSubterm (registry.theory.normTerm (R.eval (openNames registry X)))) :
    ∃ q : Sig.GTermPattern, q.eval (openNames registry X) = t ∧
      PatWithin (openBase registry X) (usedNames registry X) q ∧ q.constructorOnly = true ∧
      q.wellFormed = true ∧ ∀ m ∈ q.metas, m ∈ R.metas := by
  have hθ : ∀ m, (∃ c, openNames registry X m = .const c) ∨
      ∃ k, openNames registry X m = .fresh k := fun m =>
    (openNames_cases registry X m).imp id fun h => ⟨_, h⟩
  have hθa : ∀ m, (openNames registry X m).constructorOnly = true ∧
      (openNames registry X m).wellFormed = true := fun m => by
    rcases hθ m with ⟨c, h⟩ | ⟨k, h⟩ <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hRco := GTermPattern.eval_constructorOnly (fun m => (hθa m).1) R hco
  have hRwf := GTermPattern.wellFormed_eval R hwf fun m _ => (hθa m).2
  obtain ⟨hnco, hnwf⟩ := hL.constructible _ hRco hRwf
  refine exists_pattern_of_atoms hθ hRw t (constructorOnly_of_isSubterm ht hnco)
    (GTerm.wellFormed_of_subterm ht hnwf) fun x hx hxa => ?_
  have hs := hx.trans ht
  cases x with
  | metaVar e => exact e.elim
  | fresh n => exact hK.fresh_subterm _ hRco hs
  | const c => exact hK.const_subterm _ hRco hs
  | func f args => exact absurd rfl (hxa f args)

end Tamalean.Metatheory.Refutation.Search
