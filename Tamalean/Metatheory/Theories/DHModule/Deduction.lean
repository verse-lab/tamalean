module

public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theories.NormalForm.Deduction

/-!
# The built-in redundancy criteria over the module

A model over `diffie-hellman-additive` gets the built-in criteria with Tamarin's normal-form tests
(`NormalForm.deduction`), where `add`, `mult`, `exp` and `gmult` do not follow themselves (two
deconstructions in a row at one of them are one, with the product or sum of their keys), `neg`
follows neither `add` nor itself, and `mult` does not follow `add` (`notFollows`).  The
requirements are the generic ones (`NormalForm.Requirements`), and so are the closures at `add`,
`neg` and `zero`, an abelian group's (`NormalForm/GroupNeg.lean`, `GroupSum.lean`), and at `mult`,
a commutative ring's (`NormalForm/RingProduct.lean`).  What is about the module is the closures
at `exp` and `gmult` (`ClosureExp.lean`), the carrier facts, and the carrier's construction laws
(`Construction.lean`), from which the criteria are sound with no gap left
(`DeductionRequirements.holds_iff_module`, `OrderKept.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Spec.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The pairs at which a deconstruction at the first argument does not follow another: each of
`add`, `mult`, `exp` and `gmult` after itself, `neg` after `add` and after itself, and `mult` after
`add`.  Where `d_add_0` concludes `KD(y + k)`, `-(y + k)` is `-y + -k` and `(y + k)·m` is
`y·m + k·m`; where `d_neg_0` concludes `KD(-y)`, `-(-y)` is `y`, which the run knows (the cores at
`neg` and `mult`, `NormalForm.Requirements.negCloses` and `prodCloses`). -/
def notFollows (S : Symbols Sig.toGTermSignature) : List (Sig.FunSym × Sig.FunSym) :=
  TheoryDeduction.notItself [S.add, S.mult, S.exp, S.gmult] ++
    [(S.add, S.neg), (S.neg, S.neg), (S.add, S.mult)]

/-- The arities of `add`, `neg` and `zero`. -/
theorem DeductionRequirements.arities (S : Symbols Sig.toGTermSignature) :
    Sig.funArity S.add = 2 ∧ Sig.funArity S.neg = 1 ∧ Sig.funArity S.zero = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every pair that does not follow and ends at a symbol other than `neg` and `mult` starts
there. -/
theorem notFollows_self (S : Symbols Sig.toGTermSignature) :
    ∀ p ∈ notFollows S, p.2 ≠ S.neg → p.2 ≠ S.mult → p.1 = p.2 := by
  intro p hp hn hm
  rcases List.mem_append.mp hp with hp | hp
  · exact ((TheoryDeduction.mem_notItself.mp hp).2).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact absurd rfl hn
    · exact absurd rfl hn
    · exact absurd rfl hm

/-- Every pair that does not follow and ends at `g`, other than `neg` and `mult`, starts at `g`. -/
theorem notFollows_at (S : Symbols Sig.toGTermSignature) {g : Sig.FunSym} (hg : g ≠ S.neg)
    (hgm : g ≠ S.mult) : ∀ p ∈ notFollows S, p.2 = g → p.1 = g :=
  fun p hp h => (notFollows_self S p hp (by rw [h]; exact hg) (by rw [h]; exact hgm)).trans h

/-- What the group's closures need of the pairs: each ending at `add` starts there, each ending at
`neg` starts at `add` or `neg`, and none ends at `zero`. -/
theorem notFollows_group (S : Symbols Sig.toGTermSignature) :
    ∀ p ∈ notFollows S, (p.2 = S.add → p.1 = S.add) ∧
      (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero := by
  have hd := S.distinct
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h1, h2⟩ := TheoryDeduction.mem_notItself.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    refine ⟨fun h => h2 ▸ h, fun h => ?_, ?_⟩
    · exfalso
      rw [h2] at h
      rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1] at h <;> rw [h] at hd <;> simp at hd
    · rw [h2]; intro e
      rcases h1 with h1 | h1 | h1 | h1 <;> rw [h1] at e <;> rw [e] at hd <;> simp at hd
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hnz : S.neg ≠ S.zero := fun e => by rw [e] at hd; simp at hd
    have hna : S.neg ≠ S.add := fun e => by rw [e] at hd; simp at hd
    have hmz : S.mult ≠ S.zero := fun e => by rw [e] at hd; simp at hd
    have hma : S.mult ≠ S.add := fun e => by rw [e] at hd; simp at hd
    have hmn : S.mult ≠ S.neg := fun e => by rw [e] at hd; simp at hd
    rcases hp with rfl | rfl | rfl
    · exact ⟨fun h => absurd h hna, fun _ => .inl rfl, hnz⟩
    · exact ⟨fun h => absurd h hna, fun _ => .inr rfl, hnz⟩
    · exact ⟨fun h => absurd h hma, fun h => absurd h hmn, hmz⟩

/-- What the ring's closures need of the pairs: the group's, and each ending at `mult` starts at
`mult` or `add`. -/
theorem notFollows_ring (S : Symbols Sig.toGTermSignature) :
    ∀ p ∈ notFollows S, ((p.2 = S.add → p.1 = S.add) ∧
      (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero) ∧
        (p.2 = S.mult → p.1 = S.mult ∨ p.1 = S.add) := by
  intro p hp
  refine ⟨notFollows_group S p hp, fun h => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl ((TheoryDeduction.mem_notItself.mp hp).2 ▸ h)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .inr rfl
    · exact absurd h (fun e => by
        have hd := S.distinct; change S.neg = S.mult at e; rw [e] at hd; simp at hd)
    · exact .inr rfl

/-- **What the criteria need of a registry over the module**: the generic requirements, with
`notFollows`. -/
abbrev DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type :=
  NormalForm.Requirements registry (notFollows S)

end Tamalean.Metatheory.Theories.DHModule
