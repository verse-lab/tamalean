module

public import Tamalean.Metatheory.Proof.Invariants.InvariantCoverSound
public import Tamalean.Metatheory.Theory.FreshSubstSound

/-!
# A cover domain read after replacing fresh names

A sound domain stays sound when its classes are read after replacing fresh names by terms
(`Sound.substFresh`): `γ a t` becomes `γ a (N (t.substFresh σ))`, for a normalizer `N` that
commutes with the replacement (`FreshSubstStable`) and keeps constants, once the domain reads no
pattern that holds a fresh atom (`CoverDomain.freshFree`): such a pattern evaluates to `top` and
gives no class to its variables.  A secret the protocol masks with other names, such as
ElGamal's `'g'^m` in `'g'^m * pk^y`, becomes a term of those names under the replacement
`m ↦ -(k * y)`, where a bound on the degree of honest names separates it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.InvariantCover

variable {Sig : GProtocolSignature} {A : Type}

/-- The domain `D`, reading no pattern that holds a fresh atom. -/
def CoverDomain.freshFree (D : CoverDomain Sig A) : CoverDomain Sig A :=
  { D with
    eval := fun env p => if p.freshFree then D.eval env p else D.top
    dec := fun p a => if p.freshFree then D.dec p a else [] }

end Tamalean.Engine.InvariantCover

namespace Tamalean.Metatheory.InvariantCover

open Tamalean.Engine Tamalean.Engine.InvariantCover Tamalean.Engine.Normalization

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {A : Type}
  {D : CoverDomain Sig A} {T : GTheory Sig} {γ : A → Sig.GTerm → Prop}

/-- **Soundness after the replacement** `σ` of fresh names. -/
theorem Sound.substFresh (hγ : Sound D T γ) (hst : FreshSubstStable T.normTerm)
    (hconst : ∀ c, T.normTerm (.const c) = .const c) (σ : ℕ → Sig.GTerm) :
    Sound D.freshFree T (fun a t => γ a (T.normTerm (t.substFresh σ))) := by
  -- the replacement reads the normal form as it reads the term
  have hN : ∀ t : Sig.GTerm,
      T.normTerm ((T.normTerm t).substFresh σ) = T.normTerm (t.substFresh σ) :=
    fun t => hst σ _ _ (T.normTerm_idempotent t)
  refine ⟨fun t => hγ.top _, fun t => hγ.bot _, fun a b t hab h => hγ.le a b _ hab h,
    fun a b t ha hb => hγ.meet a b _ ha hb, ?_, ?_, ?_⟩
  · intro t ht
    cases t with
    | const c =>
        show γ D.pubC (T.normTerm ((GTerm.const c : Sig.GTerm).substFresh σ))
        rw [GTerm.substFresh_const, hconst]
        exact hγ.pubC _ trivial
    | metaVar e => exact e.elim
    | fresh _ | func _ _ => exact ht.elim
  · intro env ρ p henv
    show γ (if p.freshFree then D.eval env p else D.top) _
    split
    · rename_i hp
      rw [hN, GTermPattern.eval_substFresh σ ρ p hp]
      exact hγ.eval env _ p fun m => by simpa [hN] using henv m
    · exact hγ.top _
  · intro p a ρ h e he
    change e ∈ (if p.freshFree then D.dec p a else []) at he
    split at he
    · rename_i hp
      rw [hN, GTermPattern.eval_substFresh σ ρ p hp] at h
      have := hγ.dec p a _ h e he
      simpa [hN] using this
    · simp at he

end Tamalean.Metatheory.InvariantCover
