import TamaleanCore.DestructorLayer
import TamaleanCore.TheorySources
import TamaleanCore.ACComposable

/-!
# L4: the alien-head law for the combined (builtin + destructors) carrier
-/

namespace TamaleanCore

open TamaleanCore.Normalization

variable {TSig : GTermSignature}

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

variable (hc : R.Composable) (hd : D.DisjointFrom R)
include hc hd

/-- `hargwise` for the combined carrier: direct from the layer's certified gate. -/
theorem destrTop_argwise (g : TSig.FunSym) (hg : (!destrOpaque R D g) = false)
    (args : List (GTerm TSig)) :
    norm (destrTop R D) (.func g args) = .func g (args.map (norm (destrTop R D))) :=
  (destrTop_gated R D hc hd).argwise g (by simpa using hg) args

theorem withDestructors_opaque_occurs :
    NormOpaqueOccurs (RTheory.withDestructors R D hc hd).rNorm
      (fun f => !(RTheory.withDestructors R D hc hd).isOpaque f) :=
  destrTop_opaque_occurs R D hc hd

end Layer

/-! ## At the protocol carrier -/

variable {Sig : GProtocolSignature}

theorem withDestructors_theory_opaque_occurs
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R) :
    NormOpaqueOccurs (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm
      (fun f => !destrOpaque R D f) :=
  destrTop_opaque_occurs R D hc hd

theorem withDestructors_theory_argwise
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (g : Sig.FunSym) (hg : (!destrOpaque R D g) = false) (args : List Sig.GTerm) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm (.func g args) =
      .func g (args.map (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).normTerm) :=
  destrTop_argwise R D hc hd g hg args

/-- **`KU` sources at any combined-opaque constructor, over builtin ⊎ destructors.** -/
theorem ku_opaque_sources_withDestructors
    {registry : GRuleRegistry Sig} {thys : List Sig.FunSym} (hstd : registry.StandardWith thys)
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hc : R.Composable) (hd : D.DisjointFrom R)
    (hth : registry.theory = GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
    (f : Sig.FunSym) (hf : destrOpaque R D f = true) (args : List Sig.GTerm)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt)
    {i : Nat} {state : GState Sig}
    (hpre : GSteps registry initialState (dt.take i) state)
    (hKU : GFact.KU (registry.theory.normTerm (.func f args)) ∈ state) :
    ReachableFactBefore registry dt i (GFact.KD (.func f args)) ∨
      (∀ a ∈ args, ReachableFactBefore registry dt i (GFact.KU a)) ∨
      ∃ u : Sig.GTerm, ReachableFactBefore registry dt i (GFact.KU u) ∧
        (registry.theory.normTerm (.func f args)).IsSubterm u := by
  refine ku_opaque_sources_weak hstd (fun g => !destrOpaque R D g) ?_ ?_ f
    (by simpa using hf) args htr hpre hKU
  · rw [hth]; exact withDestructors_theory_opaque_occurs R D hc hd
  · intro g hg as
    rw [hth]
    exact withDestructors_theory_argwise R D hc hd g hg as

end TamaleanCore
