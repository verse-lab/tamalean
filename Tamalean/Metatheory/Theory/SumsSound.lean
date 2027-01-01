module

public import Tamalean.Engine.Theory.Sums
public import Tamalean.Metatheory.Theories.ACU

/-!
# What a chain of a sum reads, and its law under a layer

The atoms a chain reads in a name, and in an application that is one atom of the first level
(`kept_name`, `kept_atom`), which the checker's closer reads (`sumAtomClash_sound`).  A layer of
further equations keeps the law (`Law.layer`): on its normal forms, it normalizes a sum of the
theory as the theory does.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.SumLevel

open Theories.Xor (xflat)
open Tamalean.Metatheory.Theories

variable {TSig : GTermSignature}

theorem mem_kept {L : SumLevel TSig} {Ls : List (SumLevel TSig)} {t a : GTerm TSig} :
    a ∈ kept (L :: Ls) t ↔ ∃ s ∈ xflat L.sum L.unit t, a = s ∨ a ∈ L.inside (kept Ls) s := by
  simp [kept, List.mem_flatMap]

/-- A chain reads a name in itself. -/
theorem kept_name {L : SumLevel TSig} {Ls : List (SumLevel TSig)} {a : GTerm TSig}
    (ha : isName a = true) : a ∈ kept (L :: Ls) a := by
  rw [mem_kept]
  refine ⟨a, ?_, .inl rfl⟩
  cases a <;> simp_all [isName, xflat]

/-- **An application that is one atom of the first level**, not a sum of two parts there and not
its unit: a name the chain reads there is one the rest of the chain reads in the value at the
position of the level's kept symbol. -/
theorem mem_kept_atom {L : SumLevel TSig} {Ls : List (SumLevel TSig)} {g : TSig.FunSym}
    {args : List (GTerm TSig)} (hs : ¬ (g = L.sum ∧ args.length = 2)) (hu : g ≠ L.unit)
    {a : GTerm TSig} (ha : isName a = true) :
    a ∈ kept (L :: Ls) (.func g args) ↔ ∃ i, L.inner = some (g, i) ∧
      ∃ v, args[i]? = some v ∧ a ∈ kept Ls v := by
  have hat : ACU.IsAtom L.sum L.unit (GTerm.func g args) :=
    ACU.isAtom_func hs (fun h => hu h.1)
  rw [mem_kept, ACU.xflat_atom hat]
  simp only [List.mem_singleton, exists_eq_left]
  have hne : a ≠ .func g args := by
    intro h; subst h; simp [isName] at ha
  simp only [hne, false_or, inside]
  rcases hin : L.inner with _ | ⟨g', i⟩
  · simp
  · by_cases hg : g = g'
    · subst hg
      cases hv : args[i]? <;> simp [hv]
    · simp [hg, Ne.symm hg]

theorem Law.cons {nf : GTerm TSig → GTerm TSig} {L : SumLevel TSig} {Ls : List (SumLevel TSig)} :
    Law nf (L :: Ls) ↔ (∀ x y a, isName a = true → a ∈ kept (L :: Ls) (nf x) →
      a ∈ kept (L :: Ls) (nf (.func L.sum [x, y])) ∧
        a ∈ kept (L :: Ls) (nf (.func L.sum [y, x]))) ∧ Law nf Ls :=
  Iff.rfl

/-- **A layer keeps the law**: where, on its normal forms, the layer's normalizer `nf₂`
normalizes a sum of the chain as `nf₁` does, and `nf₁` fixes `nf₂`'s normal forms. -/
theorem Law.layer {nf₁ nf₂ : GTerm TSig → GTerm TSig} (hfix : ∀ t, nf₁ (nf₂ t) = nf₂ t) :
    ∀ {c : List (SumLevel TSig)}, Law nf₁ c →
      (∀ L ∈ c, ∀ x y, nf₂ (.func L.sum [x, y]) = nf₁ (.func L.sum [nf₂ x, nf₂ y])) → Law nf₂ c
  | [], _, _ => trivial
  | L :: Ls, hl, happ => by
      obtain ⟨h, hs⟩ := Law.cons.mp hl
      refine Law.cons.mpr ⟨fun x y a ha hx => ?_,
        Law.layer hfix hs fun L' hL' => happ L' (by simp [hL'])⟩
      rw [← hfix x] at hx
      obtain ⟨h₁, h₂⟩ := h (nf₂ x) (nf₂ y) a ha hx
      rw [happ L (by simp) x y, happ L (by simp) y x]
      exact ⟨h₁, h₂⟩

end Tamalean.Engine.SumLevel
