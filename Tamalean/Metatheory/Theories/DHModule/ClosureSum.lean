module

public import Tamalean.Metatheory.Theories.DHModule.SumInvariant

/-!
# The closures at `add`, `neg` and `mult` from the sum invariant

At a registry that meets the sum invariant's requirements (`SumInvRequirements`), every run ends in
a state where `add`, `neg` or `mult` of known normal forms has its monomials multiplied
(`monomials_norm_ring`), so that a block of the mode makes that normal form known
(`closes_of_multiplied`).  `builtCloses` is the general statement; `builtCloses_plain` and
`builtCloses_kept` are its instances at the two modes.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.DeductionOrder (FreshFacts)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **`add`, `neg` or `mult` of known normal forms has its monomials multiplied**, in a state with
the sum invariant: the ring lemma, and the monomials of known terms (`monomials_known`). -/
theorem monomials_norm_ring {T : GTheory Sig} {S : Symbols Sig.toGTermSignature}
    {s : GState Sig} (hr : NormalForm.RingCarrier T S.toRing) (hs : SumInv T S s)
    {g : Sig.FunSym} (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) {args : List Sig.GTerm}
    (hlen : args.length = Sig.funArity g) (hargs : ∀ a ∈ args, T.normTerm a = a ∧ Known s a) :
    MonomialsMultiplied T S s (T.normTerm (.func g args)) := by
  have known : ∀ a ∈ args, MonomialsMultiplied T S s (T.normTerm a) := fun a ha => by
    rw [(hargs a ha).1]
    exact monomials_known hs (hargs a ha).1 (hargs a ha).2
  obtain ⟨har, hnar, -⟩ := DeductionRequirements.arities S
  obtain ⟨hmar, -⟩ := DeductionRequirements.arities_mult S
  rcases hg with rfl | rfl | rfl
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
    exact (known a (by simp)).norm_add hr (known b (by simp))
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hnar)
    exact (known a (by simp)).norm_neg hr
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans hmar)
    exact (known a (by simp)).norm_mult hr (known b (by simp))

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : Symbols Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (h : SumInvRequirements registry S) (C : Local registry nf)
  (hring : ∀ f, RingSym S f → C.inT f = true)
  {D D₀ : TheoryDeduction Sig} (hD : C.SameConstructions D₀)

include h hring hD in
/-- **The closures at `add`, `neg` and `mult`** under every mode that builds from public names
over tests with the criteria's constructions, whatever the tests admit. -/
theorem builtCloses {M : Mode registry D D₀} (hpub : M.BuildsPublic) {g : Sig.FunSym}
    (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) : M.ClosesAt g := by
  obtain ⟨L, hd, hT⟩ := h.carrier
  have hr := h.fullCarrier.toRing
  have hcomm : S.toRing.mult ∈ registry.theory.commutative := by
    rw [hT]
    exact mult_mem_commutative L hd
  intro acc t args hacc hnd _ hlen hargs
  exact closes_of_multiplied C hr hring hcomm hD hpub hacc hnd
    (registry.theory.normTerm_idempotent _)
    (monomials_norm_ring hr (sum_invariant h hacc) hg hlen hargs)

include h hring hD in
/-- **The closures at `add`, `neg` and `mult` under normal deduction** (`Mode.plain`). -/
theorem builtCloses_plain (hF : FreshFacts registry D)
    {hok : NormalConstruction.okB registry D₀.inT = true}
    {hsplit : ∃ axioms ps thys unions,
      KnowledgeInvariant.ProtocolSplit registry axioms ps thys unions}
    {hA : D.AgreesOn D₀}
    {hL : D.LandsOff registry.theory D₀} {g : Sig.FunSym}
    (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) : (Mode.plain hok hsplit hA hL).ClosesAt g :=
  builtCloses h C hring hD (Mode.plain_buildsPublic hF) hg

include h hring hD in
/-- **The closures at `add`, `neg` and `mult` under what the first pass keeps** (`Mode.kept`), with
fresh names or without. -/
theorem builtCloses_kept (hF : FreshFacts registry D)
    {hok : NormalConstruction.okB registry D₀.inT = true}
    {hsplit : ∃ axioms ps thys unions,
      KnowledgeInvariant.ProtocolSplit registry axioms ps thys unions}
    {hA : D.AgreesOn D₀}
    {hL : D.LandsOff registry.theory D₀} {hs : NotFollowsOk D}
    {harg : ∀ g, D.inT g = true → registry.theory.argwise g = false}
    {heads : List (TransparentHead registry)} {fresh : Bool}
    {hF' : fresh = true → FreshFacts registry D} {g : Sig.FunSym}
    (hg : g = S.add ∨ g = S.neg ∨ g = S.mult) :
    (Mode.kept hok hsplit hA hL hs harg heads fresh hF').ClosesAt g :=
  builtCloses h C hring hD (Mode.kept_buildsPublic hF) hg

end Tamalean.Metatheory.Theories.DHModule
