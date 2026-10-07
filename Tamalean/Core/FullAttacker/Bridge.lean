import Tamalean.Core.FullAttacker.Simulation
import Tamalean.Core.FullAttacker.Inclusion

/-!
# The bridge to the full attacker

Tamarin's attacker applies every function symbol, destructors included (`c_sdec`, `c_fst`, …), so
it can build stuck terms such as `sdec('a', 'b')`.  The registry's attacker cannot; the full
registry (`GRuleRegistry.withDestructorConstructions`) can.  Every trace of the registry is one of
the full registry (`Inclusion.lean`); the converse fails, but not for the lemmas Tamarin accepts:

* **a stuck-invariant lemma holds against the full attacker exactly when it holds against the
  registry's** (`TraceFormula.holds_withDestructorConstructions_iff`), and
* **a stuck-invariant exists-trace lemma has a witness against the one exactly when it has one
  against the other** (`TraceFormula.sat_withDestructorConstructions_iff`);

and the same modulo the registry's equations (`ModuloTheory.holds_withDestructorConstructions_iff`,
`ModuloTheory.sat_withDestructorConstructions_iff`), the statements the frontend's lemmas make.
Stuck-invariant (`TraceFormula.stuckInvariantB`, decided by the kernel): no `KU` action, time
quantifiers guarded by actions, closed, every term pattern constructor-only, no message quantifier
over public names.  Tamarin's wellformedness check asks the last two of every lemma.

The proof puts the two sides together (`DestructorConstructions.exists_simulating_trace`): a valid
trace of the full registry is simulated by a valid trace of the registry, its stuck terms swapped
with stand-ins (`DestructorConstructions.simulate`, `Simulation.lean`), and a stuck-invariant
formula has the same value on both (`TraceFormula.evalT_congr_renaming`,
`RenamingInvarianceSound.lean`), since the swap is a renaming of normal forms
(`GTheory.StuckList.renaming`) whose stand-ins avoid the formula's constants.

What the model has to meet is `DestructorConstructions.Requirements` (`Requirements.lean`),
decided once per model: a structural normalizer, the requirements of deconstruction before
construction, and a closed walk from the top of every destructor equation.  The models without an
equational builtin or ground equations meet it; MinimalPSK does
(`Tamalean/Test/FullAttacker/Bridge.lean`).
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## The concrete terms of a constructor-only formula -/

/-- The concrete terms of a constructor-only pattern are constructor-only. -/
theorem GTermPattern.concretes_constructorOnly {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.constructorOnly = true → ∀ t ∈ p.concretes,
      t.constructorOnly = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro _ t ht; simp at ht
  | concrete t =>
      intro hp u hu
      simp only [GTermPattern.concretes_concrete, List.mem_singleton] at hu
      subst hu
      exact hp
  | func f args ih =>
      intro hp t ht
      rw [GTermPattern.constructorOnly_func, Bool.and_eq_true, List.all_eq_true] at hp
      simp only [GTermPattern.concretes_func, List.mem_flatMap] at ht
      obtain ⟨q, hq, ht⟩ := ht
      exact ih q hq (hp.2 q hq) t ht

theorem GActionPattern.concretes_constructorOnly (A : GActionPattern Sig)
    (hA : A.constructorOnly = true) : ∀ t ∈ A.concretes, t.constructorOnly = true := by
  cases A with
  | Fresh p | K p | KU p => exact GTermPattern.concretes_constructorOnly p hA
  | ProtoAction a args =>
      intro t ht
      simp only [GActionPattern.concretes, List.mem_flatMap] at ht
      obtain ⟨q, hq, ht⟩ := ht
      exact GTermPattern.concretes_constructorOnly q (List.all_eq_true.mp hA q hq) t ht

/-- **The concrete terms of a constructor-only formula are constructor-only**: the swap fixes
them once the stand-ins are longer than their constants. -/
theorem TraceFormula.concretes_constructorOnly :
    ∀ φ : TraceFormula Sig, φ.constructorOnly = true → ∀ t ∈ φ.concretes,
      t.constructorOnly = true := by
  intro φ
  induction φ with
  | tt | ff | tLt _ _ | tEq _ _ => intro _ t ht; simp [TraceFormula.concretes] at ht
  | action A _ => exact GActionPattern.concretes_constructorOnly A
  | mEq a b =>
      intro h t ht
      simp only [TraceFormula.constructorOnly, Bool.and_eq_true] at h
      simp only [TraceFormula.concretes, List.mem_append] at ht
      rcases ht with ht | ht
      · exact GTermPattern.concretes_constructorOnly a h.1 t ht
      · exact GTermPattern.concretes_constructorOnly b h.2 t ht
  | neg φ ih | allM _ _ φ ih | exM _ _ φ ih | allT _ φ ih | exT _ φ ih => exact ih
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | imp φ ψ ih₁ ih₂ =>
      intro h t ht
      simp only [TraceFormula.constructorOnly, Bool.and_eq_true] at h
      simp only [TraceFormula.concretes, List.mem_append] at ht
      rcases ht with ht | ht
      · exact ih₁ h.1 t ht
      · exact ih₂ h.2 t ht

namespace DestructorConstructions

variable {registry : GRuleRegistry Sig} {φ : TraceFormula Sig}

/-- **A valid trace of the full registry has a valid trace of the registry that no stuck-invariant
formula tells apart from it**: the simulation, with the stuck terms swapped for stand-ins that
avoid the formula's constants. -/
theorem exists_simulating_trace (hr : Requirements registry) (hφ : φ.stuckInvariantB = true)
    {dt₀ : GDetailedTrace Sig} (htr : registry.withDestructorConstructions.DetailedTraces dt₀)
    (hfu : dt₀.FreshUnique) :
    ∃ dt₁, registry.DetailedTraces dt₁ ∧ dt₁.FreshUnique ∧
      ∀ tv tv' iv iv', φ.evalT registry.theory dt₀ tv iv ↔ φ.evalT registry.theory dt₁ tv' iv' := by
  have hco : φ.constructorOnly = true := by
    simp only [TraceFormula.stuckInvariantB, Bool.and_eq_true] at hφ
    exact hφ.1.2
  have hs := hr.structural
  have hcon := TraceFormula.concretes_constructorOnly φ hco
  obtain ⟨L, N, hL, hfix, dt₁, htr₁, hfu₁, hlab⟩ :=
    simulate hr (φ.concretes.map registry.theory.normTerm)
      (fun t ht => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
        rw [GTheory.ConstructorStructural.normTerm_id _ hs u (hcon u hu)]
        exact hcon u hu)
      htr hfu
  exact ⟨dt₁, htr₁, hfu₁, fun tv tv' iv iv' =>
    TraceFormula.evalT_congr_renaming hφ (hL.renaming hs N)
      (fun t ht => hfix _ (List.mem_map_of_mem ht)) hlab tv tv' iv iv'⟩

end DestructorConstructions

/-! ## The bridge, over normalized traces -/

namespace TraceFormula

variable {registry : GRuleRegistry Sig} {φ : TraceFormula Sig}

/-- **A stuck-invariant lemma that holds against the registry's attacker holds against the full
attacker.** -/
theorem holds_withDestructorConstructions_of_holds
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true)
    (h : φ.Holds registry) : φ.Holds registry.withDestructorConstructions := by
  intro dt₀ htr hfu
  obtain ⟨dt₁, htr₁, hfu₁, he⟩ := DestructorConstructions.exists_simulating_trace hr hφ htr hfu
  exact (he _ _ _ _).mpr (h dt₁ htr₁ hfu₁)

/-- **A witness of a stuck-invariant formula against the full attacker gives one against the
registry's.** -/
theorem sat_of_sat_withDestructorConstructions
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true)
    (h : φ.Sat registry.withDestructorConstructions) : φ.Sat registry := by
  obtain ⟨dt₀, htr, hfu, hev⟩ := h
  obtain ⟨dt₁, htr₁, hfu₁, he⟩ := DestructorConstructions.exists_simulating_trace hr hφ htr hfu
  exact ⟨dt₁, htr₁, hfu₁, (he _ _ _ _).mp hev⟩

/-- **The bridge for lemmas over every trace**: a stuck-invariant lemma holds against the full
attacker exactly when it holds against the registry's. -/
theorem holds_withDestructorConstructions_iff
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    φ.Holds registry.withDestructorConstructions ↔ φ.Holds registry :=
  ⟨holds_of_holds_withDestructorConstructions, holds_withDestructorConstructions_of_holds hr hφ⟩

/-- **The bridge for exists-trace lemmas.** -/
theorem sat_withDestructorConstructions_iff
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    φ.Sat registry.withDestructorConstructions ↔ φ.Sat registry :=
  ⟨sat_of_sat_withDestructorConstructions hr hφ, sat_withDestructorConstructions_of_sat⟩

end TraceFormula

/-! ## The bridge, modulo the equations -/

namespace ModuloTheory

variable {registry : GRuleRegistry Sig} [ModuloTheory registry] {φ : TraceFormula Sig}

/-- **The bridge for lemmas over every trace, modulo the registry's equations**: a stuck-invariant
lemma holds against the full attacker exactly when it holds against the registry's. -/
theorem holds_withDestructorConstructions_iff
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    Holds registry.withDestructorConstructions φ ↔ Holds registry φ :=
  (holds_iff registry.withDestructorConstructions φ).trans
    ((TraceFormula.holds_withDestructorConstructions_iff hr hφ).trans (holds_iff registry φ).symm)

/-- **The bridge for exists-trace lemmas, modulo the registry's equations.** -/
theorem sat_withDestructorConstructions_iff
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true) :
    Sat registry.withDestructorConstructions φ ↔ Sat registry φ :=
  (sat_iff registry.withDestructorConstructions φ).trans
    ((TraceFormula.sat_withDestructorConstructions_iff hr hφ).trans (sat_iff registry φ).symm)

/-- A stuck-invariant lemma proved against the registry's attacker holds against the full
attacker, modulo the equations. -/
theorem holds_withDestructorConstructions_of_holds
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true)
    (h : Holds registry φ) : Holds registry.withDestructorConstructions φ :=
  (holds_withDestructorConstructions_iff hr hφ).mpr h

/-- A witness against the full attacker gives one against the registry's, modulo the
equations. -/
theorem sat_of_sat_withDestructorConstructions
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true)
    (h : Sat registry.withDestructorConstructions φ) : Sat registry φ :=
  (sat_withDestructorConstructions_iff hr hφ).mp h

/-- An attack on a stuck-invariant lemma against the full attacker is an attack against the
registry's. -/
theorem not_holds_of_not_holds_withDestructorConstructions
    (hr : DestructorConstructions.Requirements registry) (hφ : φ.stuckInvariantB = true)
    (h : ¬ Holds registry.withDestructorConstructions φ) : ¬ Holds registry φ :=
  fun h' => h (holds_withDestructorConstructions_of_holds hr hφ h')

end ModuloTheory

end Tamalean.Core
