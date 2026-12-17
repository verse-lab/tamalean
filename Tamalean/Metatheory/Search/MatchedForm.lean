module

public import Tamalean.Engine.Search.RefutationSearch

/-!
# The universal as the saturation matches it

Over a carrier matched modulo the theory the saturation matches a guarded universal with its
binders renamed apart (`Guarded.toMatch`, `Guarded.apart`) and reads the bindings back under the
binders' names (`bindingsBack`).  The facts the proofs about the saturation's moves share: the
universal as matched has the universal's slot binders, its guards at the guards' slots with the
guards' heads, and its equation guards between time points; and the bindings read back hold
patterns the match binds.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature}

/-- An action pattern renamed has the heads of the pattern. -/
theorem _root_.Tamalean.Spec.GActionPattern.sameHead_subst
    (θ : TermMetaId → Sig.GTermPattern)
    (G A : GActionPattern Sig) : (G.subst θ).sameHead A = G.sameHead A := by
  cases G <;> cases A <;> rfl

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
variable {Sig : GProtocolSignature}

/-- The universal as matched has the universal's slot binders. -/
theorem Guarded.toMatch_is (modE : Bool) (k : Nat) (g : Guarded Sig) :
    (g.toMatch modE k).is = g.is := by
  unfold Guarded.toMatch
  split <;> rfl

/-- **The guards of the universal as matched are its guards renamed**: each at the slot of a
guard of the universal, with that guard's head. -/
theorem Guarded.mem_toMatch_guards {modE : Bool} {k : Nat} {g : Guarded Sig}
    {p : GActionPattern Sig × TimeMetaId} (hp : p ∈ (g.toMatch modE k).guards) :
    ∃ q ∈ g.guards, p.2 = q.2 ∧ ∀ A, p.1.sameHead A = q.1.sameHead A := by
  unfold Guarded.toMatch at hp
  split at hp
  · obtain ⟨⟨G, i⟩, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(G, i), hq, rfl, fun A => GActionPattern.sameHead_subst _ G A⟩
  · exact ⟨p, hp, rfl, fun _ => rfl⟩

/-- Every guard of the universal is at the slot of a guard of the universal as matched. -/
theorem Guarded.mem_toMatch_guards_of_mem {modE : Bool} {k : Nat} {g : Guarded Sig}
    {q : GActionPattern Sig × TimeMetaId} (hq : q ∈ g.guards) :
    ∃ p ∈ (g.toMatch modE k).guards, p.2 = q.2 := by
  obtain ⟨G, i⟩ := q
  unfold Guarded.toMatch
  split
  · exact ⟨_, List.mem_map.mpr ⟨(G, i), hq, rfl⟩, rfl⟩
  · exact ⟨(G, i), hq, rfl⟩

/-- The universal as matched has guards where the universal has. -/
theorem Guarded.toMatch_guards_isEmpty (modE : Bool) (k : Nat) (g : Guarded Sig) :
    (g.toMatch modE k).guards.isEmpty = g.guards.isEmpty := by
  unfold Guarded.toMatch
  split
  · simp [Guarded.apart]
  · rfl

/-- **An equation guard of the universal as matched is one of the universal's, renamed**: with
its time points, and, between two time points, as it stands. -/
theorem Guarded.mem_toMatch_eqs {modE : Bool} {k : Nat} {g : Guarded Sig} {a : FormulaAtom Sig}
    (ha : a ∈ (g.toMatch modE k).eqs) :
    ∃ a₀ ∈ g.eqs,
      (NNFFormula.atom false a).timeMetas = (NNFFormula.atom false a₀).timeMetas := by
  unfold Guarded.toMatch at ha
  split at ha
  · simp only [Guarded.apart, List.mem_map] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    refine ⟨a₀, ha₀, ?_⟩
    cases a₀ <;> rfl
  · exact ⟨a, ha, rfl⟩

/-- An equation guard of the universal between two time points is one of the universal as
matched. -/
theorem Guarded.tEq_mem_toMatch_eqs {modE : Bool} {k : Nat} {g : Guarded Sig}
    {u v : TimeMetaId} (h : FormulaAtom.tEq u v ∈ g.eqs) :
    FormulaAtom.tEq u v ∈ (g.toMatch modE k).eqs := by
  unfold Guarded.toMatch
  split
  · exact List.mem_map.mpr ⟨_, h, rfl⟩
  · exact h

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
variable {Sig : GProtocolSignature}

/-- Where nothing is renamed, the bindings read back are those of the binders. -/
theorem bindingsBack_false (k : Nat) (xs : List TermMetaId) :
    bindingsBack (Sig := Sig) false k xs = fun σ => σ.filter fun b => xs.contains b.1 :=
  rfl

/-- **An entry of the bindings read back holds a pattern the match binds.** -/
theorem mem_bindingsBack {modE : Bool} {k : Nat} {xs : List TermMetaId} {σ : Bindings Sig}
    {b : TermMetaId × Sig.GTermPattern} (hb : b ∈ bindingsBack modE k xs σ) :
    ∃ b' ∈ σ, b.2 = b'.2 := by
  unfold bindingsBack at hb
  split at hb
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact ⟨b', (List.mem_filter.mp hb').1, rfl⟩
  · exact ⟨b, (List.mem_filter.mp hb).1, rfl⟩

end Tamalean.Metatheory.Refutation.Search
