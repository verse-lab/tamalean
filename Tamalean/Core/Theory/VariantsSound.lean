module

public import Tamalean.Engine.Theory.Variants
public import Tamalean.Core.Theory.Canon

/-!
# The variants of a symbol through a layer

A carrier is rarely a theory alone: the frontend layers the model's destructor equations, and its
ground equations, on top of the builtin's theory (`RTheory.withDestructors`,
`RTheory.withGround`).  A layer keeps a table of variants of the theory below it
(`SymbolVariants.CoverIn.layer`): the layer's normal forms are normal forms of the theory, they
are closed under subterms and under the theory's symbols, and the layer normalizes a pattern over
the theory's symbols as the theory does.  That is why a rewrite theory states the law in every
closed set of normal forms (`SymbolVariants.CoverIn`), from which the carrier's own law follows
(`CoverIn.cover`).
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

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

end SymbolVariants

end Tamalean.Core
