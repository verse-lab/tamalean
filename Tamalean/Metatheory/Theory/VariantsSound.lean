module

public import Tamalean.Engine.Theory.Variants
public import Tamalean.Metatheory.Theory.Canon

/-!
# The variants of a symbol through a layer

A carrier is rarely a theory alone: the frontend layers the model's equations, its destructor
equations and its ground ones, on top of the builtin's theory (`RTheory.withDestructors`).  A layer keeps a table of variants of the theory below it
(`SymbolVariants.CoverIn.layer`): the layer's normal forms are normal forms of the theory, they
are closed under subterms and under the theory's symbols, and the layer normalizes a pattern over
the theory's symbols as the theory does.  That is why a rewrite theory states the law in every
closed set of normal forms (`SymbolVariants.CoverIn`), from which the carrier's own law follows
(`CoverIn.cover`).  A layer keeps the rewriting law as it is (`SymbolVariants.Rewrites.layer`): on
its normal forms it normalizes the table's patterns, and their arguments, as the theory does, so a
case's arguments are what they are below, and an application of the table's symbol to them is
normalized as below.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

namespace Variant

theorem metas_of_mem_patterns {c : Variant TSig} {p : GTermPattern TSig} (hp : p ∈ c.patterns) :
    ∀ m ∈ p.metas, m ∈ c.metas :=
  fun _ hm => List.mem_flatMap.mpr ⟨p, hp, hm⟩

theorem mem_patterns_of_args {c : Variant TSig} {p : GTermPattern TSig} (hp : p ∈ c.args) :
    p ∈ c.patterns := by
  simp [patterns, hp]

theorem mem_patterns_of_normal {c : Variant TSig} {p : GTermPattern TSig} (hp : p ∈ c.normal) :
    p ∈ c.patterns := by
  simp [patterns, hp]

theorem mem_patterns_of_eqs {c : Variant TSig} {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ c.eqs) : e.1 ∈ c.patterns ∧ e.2 ∈ c.patterns := by
  constructor <;>
    simp only [patterns, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] <;>
    exact .inl (.inl (.inr ⟨e, he, by simp⟩))

theorem result_mem_patterns (c : Variant TSig) : c.result ∈ c.patterns := by
  simp [patterns]

/-- A variant that matches under one normalizer matches under another that agrees with it on the
instances of the variant's patterns and at the application. -/
theorem Matches.congr {n₁ n₂ : GTerm TSig → GTerm TSig} {f : TSig.FunSym} {c : Variant TSig}
    {args : List (GTerm TSig)} {σ : TermValuation TSig} (h : c.Matches n₁ f args σ)
    (hpat : ∀ p ∈ c.patterns, n₂ (p.eval σ) = n₁ (p.eval σ))
    (happ : n₂ (.func f args) = n₁ (.func f args)) : c.Matches n₂ f args σ := by
  obtain ⟨ha, he, hn, hr⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]
    exact List.map_congr_left fun p hp => hpat p (mem_patterns_of_args hp)
  · intro e he'
    rw [hpat _ (mem_patterns_of_eqs he').1, hpat _ (mem_patterns_of_eqs he').2]
    exact he e he'
  · intro p hp
    rw [hpat p (mem_patterns_of_normal hp)]
    exact hn p hp
  · rw [happ, hpat _ c.result_mem_patterns]
    exact hr

end Variant

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

theorem patInTheoryList_iff {isOpaque : TSig.FunSym → Bool} :
    ∀ {ps : List (GTermPattern TSig)},
      patInTheoryList isOpaque ps = true ↔ ∀ p ∈ ps, patInTheory isOpaque p = true
  | [] => by simp [patInTheoryList]
  | p :: ps => by
      simp only [patInTheoryList, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => patInTheoryList_iff

/-- The arguments of an application over the theory's symbols are over them. -/
theorem patInTheory_of_func {isOpaque : TSig.FunSym → Bool} {g : TSig.FunSym}
    {ps : List (GTermPattern TSig)} (h : patInTheory isOpaque (.func g ps) = true) :
    ∀ q ∈ ps, patInTheory isOpaque q = true := by
  simp only [patInTheory, Bool.and_eq_true] at h
  exact patInTheoryList_iff.mp h.2

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

namespace SymbolVariants

/-- The law in every closed set of normal forms gives the law, when the normal forms are one. -/
theorem CoverIn.cover {nrm : GTerm TSig → GTerm TSig} {inTh : TSig.FunSym → Bool}
    {V : SymbolVariants TSig} (h : V.CoverIn nrm inTh)
    (hP : NormalClosed nrm inTh (fun t => nrm t = t)) : V.Cover nrm :=
  fun args hl hargs => h _ hP args hl hargs

/-- The normal forms of a normalizing constructor that sends canonical arguments to canonical
results are a closed set, whatever the symbols of the theory. -/
theorem normalClosed_of_topCanon {nm : NormConstructor TSig} (ht : TopCanon nm)
    (inTh : TSig.FunSym → Bool) : NormalClosed (norm nm) inTh (fun t => norm nm t = t) where
  normal _ h := h
  sub _ _ ht' hu := isNormalized_of_subterm ht hu ht'
  app _ _ _ _ := norm_idempotent_of_topCanon ht _

/-- **A layer keeps the law**: `n₂` is the layer's normalizer over `n₁`'s theory.  Its normal
forms are normal forms of `n₁`; on its normal forms it normalizes an application of a symbol of
the theory, and an instance of a pattern of the table, as `n₁` does. -/
theorem CoverIn.layer {n₁ n₂ : GTerm TSig → GTerm TSig} {in₁ in₂ : TSig.FunSym → Bool}
    {V : SymbolVariants TSig} (h : V.CoverIn n₁ in₁) (hsym : in₁ V.sym = true)
    (hin : ∀ f, in₁ f = true → in₂ f = true)
    (hnormal : ∀ t, n₂ t = t → n₁ t = t)
    (happ : ∀ f args, in₁ f = true → (∀ a ∈ args, n₂ a = a) →
      n₂ (.func f args) = n₁ (.func f args))
    (hpat : ∀ c ∈ V.cases, ∀ p ∈ c.patterns, ∀ σ : TermValuation TSig,
      (∀ m ∈ p.metas, n₂ (σ m) = σ m) → n₂ (p.eval σ) = n₁ (p.eval σ)) :
    V.CoverIn n₂ in₂ := by
  intro P hP args hl hargs
  have hP₁ : NormalClosed n₁ in₁ P :=
    { normal := fun t ht => hnormal t (hP.normal t ht)
      sub := hP.sub
      app := fun f as hf has => by
        rw [← happ f as hf fun a ha => hP.normal a (has a ha)]
        exact hP.app f as (hin f hf) has }
  obtain ⟨c, hc, σ, hσ, hm⟩ := h P hP₁ args hl hargs
  exact ⟨c, hc, σ, hσ, hm.congr
    (fun p hp => hpat c hc p hp σ fun m hm' =>
      hP.normal _ (hσ m (Variant.metas_of_mem_patterns hp m hm')))
    (happ V.sym args hsym fun a ha => hP.normal a (hargs a ha))⟩

/-- The patterns of a table over the theory's symbols are over them. -/
theorem patInTheory_of_inTheory {isOpaque : TSig.FunSym → Bool} {V : SymbolVariants TSig}
    (h : V.inTheory isOpaque = true) :
    isOpaque V.sym = false ∧
      ∀ c ∈ V.cases, ∀ p ∈ c.patterns, patInTheory isOpaque p = true := by
  simp only [inTheory, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.all_eq_true] at h
  exact h

/-- **A layer keeps the rewriting law**: `n₂` is the layer's normalizer over `n₁`'s theory, and
the table is over the theory's symbols.  An instance of a pattern over them normalizes under `n₂`
as under `n₁` at the values' normal forms under `n₂`, and on `n₂`'s normal forms `n₂` normalizes
an application of the table's symbol as `n₁` does.  So the normal forms of a case's argument
patterns, and whether they are normal at their roots, are the same under `n₂` as under `n₁` at
those values, and so is the normal form of the application to them. -/
theorem Rewrites.layer {n₁ n₂ : GTerm TSig → GTerm TSig} {isOpaque : TSig.FunSym → Bool}
    {V : SymbolVariants TSig} (h : V.Rewrites n₁) (hth : V.inTheory isOpaque = true)
    (hidem : ∀ t, n₂ (n₂ t) = n₂ t)
    (happ : ∀ args, (∀ a ∈ args, n₂ a = a) → n₂ (.func V.sym args) = n₁ (.func V.sym args))
    (hpat : ∀ p, patInTheory isOpaque p = true → ∀ σ : TermValuation TSig,
      n₂ (p.eval σ) = n₁ (p.eval fun m => n₂ (σ m))) :
    V.Rewrites n₂ := by
  obtain ⟨-, hpats⟩ := patInTheory_of_inTheory hth
  intro c hc hk hmk σ hroot
  have hargs : ∀ p ∈ c.args, n₂ (p.eval σ) = n₁ (p.eval fun m => n₂ (σ m)) := fun p hp =>
    hpat p (hpats c hc p (Variant.mem_patterns_of_args hp)) σ
  have hbase := h c hc hk hmk (fun m => n₂ (σ m)) fun p hp hn => by
    have hr := hroot p hp hn
    cases p with
    | func g ps =>
        simp only [Variant.RootNormal] at hr ⊢
        rw [← hargs _ hp, hr]
        congr 1
        exact List.map_congr_left fun q hq =>
          hpat q (patInTheory_of_func (hpats c hc _ (Variant.mem_patterns_of_args hp)) q hq) σ
    | metaVar _ | fresh _ | const _ => trivial
  have hmap : (c.args.map fun p => n₂ (p.eval σ)) =
      c.args.map fun p => n₁ (p.eval fun m => n₂ (σ m)) := List.map_congr_left hargs
  rw [hmap, happ _ fun a ha => ?_]
  · exact hbase
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    rw [← hargs p hp, hidem]

/-- **The cases of a table are consequences of the equations `E`, in every theory that extends
them**: in the closure of any `E'` that includes `E`, at any values of a case's metavariables
whose side equations hold modulo `E'`, the application of the symbol to the instances of its
argument patterns is the instance of its result.  Unlike the law at one normalizer
(`SymbolVariants.Sound`), it survives a layer of further equations (`SoundModulo.mono`): a layer
can equate more side equations, and the proof of a case reads them modulo whatever theory it is
in.  Diffie–Hellman's table of exponentiation has it modulo the group's equations
(`Theories.DHGroup.expVariants_soundModulo`), and the table of a ground rule's head modulo its
equation (`GroundRules.ruleVariants_soundModulo`). -/
@[expose] def SoundModulo (E : Equations TSig) (V : SymbolVariants TSig) : Prop :=
  ∀ E' : Equations TSig, E ⊆ E' → ∀ c ∈ V.cases, ∀ σ : TermValuation TSig,
    (∀ e ∈ c.eqs, EquationalEq E' (e.1.eval σ) (e.2.eval σ)) →
      EquationalEq E' (.func V.sym (c.args.map (·.eval σ))) (c.result.eval σ)

/-- A table sound modulo `E` is sound modulo every extension of `E`. -/
theorem SoundModulo.mono {E E' : Equations TSig} {V : SymbolVariants TSig} (h : V.SoundModulo E)
    (hsub : E ⊆ E') : V.SoundModulo E' :=
  fun E'' h' => h E'' (List.Subset.trans hsub h')

/-- **A table sound modulo `E` says what the application is under a normalizer that decides
`E`** (`SymbolVariants.Sound`). -/
theorem SoundModulo.sound {E : Equations TSig} {nrm : GTerm TSig → GTerm TSig}
    {V : SymbolVariants TSig} (h : V.SoundModulo E) (hE : IsNormalizingFor E nrm) :
    V.Sound nrm := fun c hc σ heqs =>
  (hE _ _).mp (h E (List.Subset.refl _) c hc σ fun e he => (hE _ _).mpr (heqs e he))

end SymbolVariants

end Tamalean.Engine
