module

public import Tamalean.Metatheory.Theories.DHModule.OrderKept
public import Tamalean.Metatheory.Theories.SymbolNormalizer.RingActionEntry
public import Tamalean.Metatheory.Theories.Extracting

/-!
# Additive Diffie–Hellman's slice

What additive Diffie–Hellman gives a model over several theories (`slice`): normal deduction at its
eight symbols, with the pairs at which a deconstruction does not follow another (`notFollows`), its
local closures (`DeductionLocal.localClosure`, `DeductionLocal.localOrderClosure`), its test on
patterns (no deconstruction at its symbols reads a term off the model's theory symbols), and its
associative and commutative symbols, at which a normal application is its own normal form up to
the arrangement of its arguments.  It composes with any other theory's slice (`Slice.union`).  What
it reads of a registry is the carrier's additive Diffie–Hellman at the eight symbols, which a model
over a table with a ring action's part has (`NormalizedEquationalTheory.ringActionCarrier`), and
checks the kernel decides (`SliceLocal.ofCheck`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories.DHModule Tamalean.Engine.KnowledgeInvariant

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {registry : GRuleRegistry Sig} [RegistryCarrier registry] {S : Symbols Sig.toGTermSignature}

theorem symbolsAt_iff (f : Sig.FunSym) :
    symbolsAt S.add S.neg S.zero S.mult S.one S.exp S.neutral S.gmult f = true ↔ ModSym S f := by
  simp [symbolsAt, ModSym, RingSym, or_assoc]

/-- The pairs that do not follow are of the eight symbols, with arguments. -/
theorem DeductionLocal.notFollowsOk (L : DeductionLocal registry S)
    (hsyms : ∀ g, L.inT g = true ↔ ModSym S g) : NotFollowsOk L.tests := by
  have har := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at har
  have hin : ∀ f, ModSym S f → 0 < Sig.funArity f →
      L.tests.inT f = true ∧ 0 < Sig.funArity f := fun f hf ha => ⟨(hsyms f).2 hf, ha⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h₁, h₂⟩ := TheoryDeduction.mem_notItself.mp hp
    rw [h₂]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
    have h : ModSym S p.1 ∧ 0 < Sig.funArity p.1 := by
      rcases h₁ with h | h | h | h <;> rw [h] <;> simp [ModSym, RingSym, har]
    exact ⟨hin _ h.1 h.2, hin _ h.1 h.2⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact ⟨hin _ (by simp [ModSym, RingSym]) (by simp [har]),
        hin _ (by simp [ModSym, RingSym]) (by simp [har])⟩

/-- **What additive Diffie–Hellman's slice reads of a registry**: what its closures read, the
carrier's additive Diffie–Hellman, its tests' symbols the eight, and the model's theory symbols
`inJ`, among them the eight, off whose layer the other constructors keep their roots. -/
structure SliceLocal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) where
  loc : DeductionLocal registry S
  carrier : FullCarrier registry.theory S
  syms : ∀ g, loc.inT g = true ↔ ModSym S g
  inJ : Sig.FunSym → Bool
  inJ_of : ∀ g, loc.inT g = true → inJ g = true
  roots : registry.theory.OffLayerRoots inJ

namespace SliceLocal

variable (C : SliceLocal registry S)

/-- **The tests on the patterns of a context**: no deconstruction at the eight symbols reads `KD`
of a term off the model's theory symbols (`offLayerPattern`: a term the context sorts, an
application of another constructor, such as `pk(~k)`). -/
def patterns : NormalDeduction.PatternTests registry C.loc.tests where
  never := constFalse₂
  unadmitted := Tamalean.Engine.Theories.NormalForm.unadmitted registry.theory C.inJ
  cancels := constFalse₃
  cancelsTo := constFalse₃
  never_sound h := absurd h Bool.false_ne_true
  unadmitted_sound hs h keys :=
    admits_of_offLayer (Extracting.onLayer_of_le C.inJ_of (offLayerPattern_sound_of C.roots hs h))
      keys
  cancels_sound _ h := absurd h Bool.false_ne_true
  cancelsTo_sound _ h := absurd h Bool.false_ne_true

/-- **Additive Diffie–Hellman's slice.** -/
def slice (heads : List (TransparentHead registry)) : Slice registry heads where
  tests := C.loc.tests
  onLayer := C.loc.normalOnLayer
  notFollows := C.loc.notFollowsOk C.syms
  commutative _ hg _ t keys := admits_one_comm hg t keys
  canonical _ _ _ h := normalApp_of_normal h
  closure := C.loc.localClosure C.carrier C.syms
  patterns := C.patterns
  order := some (C.loc.localOrderClosure C.carrier heads C.syms)
  rewrites := constTrue
  rewrites_sound _ _ _ _ _ _ _ ha := by
    simp only [NormalForm.Local.tests, deduction, admits, argsAt, Bool.and_eq_true,
      Bool.not_eq_true'] at ha
    exact ha.2
  irreducibleACAt := registry.theory.commutative.filter C.loc.inT
  irreducibleACAt_sound _ hg := ⟨(List.mem_filter.mp hg).2, fun _ _ _ hn => by
    simpa [NormalForm.Local.tests, deduction, normalApp] using hn⟩

end SliceLocal

end Tamalean.Metatheory.Theories.DHModule
