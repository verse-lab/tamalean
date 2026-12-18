module

public import Tamalean.Spec.Model.Builtin
public import Tamalean.Metatheory.Theory.LayerAtomsSound
public import Tamalean.Metatheory.Theory.LocalSwap
public import Tamalean.Metatheory.Textbook.DestructorConstructions.Requirements
public import Tamalean.Metatheory.Textbook.DestructorConstructions.SwapAtEach

/-!
# An equational theory with a certified normalizer

`NormalizedEquationalTheory` bundles a theory's data (`EquationalTheory`, the specification's) with
what the engine needs to search over every trace of a model with it: a rewrite theory with a
certified normalizer for the theory's equations, and the laws the frontend's emitters take.  A
model's own checks are not here: the frontend has the kernel decide them for each model.

`tamarin_theory_file "m.spthy" with_theories [T]` (and `tamarin_theory NAME with_theories [T] …
end`) adds such a theory `T`, one the model supplies itself, to the model it reads, and emits for it
what it emits for a builtin.  The file declares the theory's symbols in `functions:`, under the
names of the fields of `T`'s `Symbols` that are function symbols.  The model's statements read the
theory's data only, so `T` names its data as an instance of its own (`toEquationalTheory := …`).
-/

@[expose] public section

namespace Tamalean.Metatheory.Theories

open Tamalean.Spec Tamalean.Engine

/-- **An equational theory with a certified normalizer and the laws the frontend's emitters take**:
enough for the search over every trace of a model with it. -/
class NormalizedEquationalTheory (Symbols : GTermSignature → Type) extends EquationalTheory Symbols
    where
  /-- the theory as a rewrite theory modulo AC, with its certified normalizer -/
  rtheory {TSig : GTermSignature} [Destructors TSig] : Symbols TSig → RTheory TSig
  /-- the normalizer is for the theory's equations: both lists have the same members -/
  rtheory_equations {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    ∀ e, e ∈ (rtheory S).equations ↔ e ∈ equations S
  /-- a model's destructor equations go on top of it (`RTheory.withDestructors`) -/
  composable {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    (rtheory S).Composable
  /-- the layer-atom law, for the exposure sources and normal construction -/
  layerAtomsClosed {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    LayerAtomsClosed (fun f => !(rtheory S).isOpaque f) (rtheory S).top
  /-- the swap law at each of its symbols, for the bridge from the textbook attacker -/
  swapAtEach {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) :
    (rtheory S).SwapAtEach
  /-- a symbol at which the rewrite theory is a union, whose multiset facts the leaf tactics read;
  none by default -/
  leafUnion? {TSig : GTermSignature} : Symbols TSig → Option TSig.FunSym := fun _ => none
  /-- `leafUnion?`'s symbol is a union -/
  leafUnion_unionAt {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig)
    (u : TSig.FunSym) : leafUnion? S = some u → (rtheory S).UnionAt u := by
    intro _ _ _ _ h
    cases h

namespace NormalizedEquationalTheory

variable {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
  {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The rewrite theory's equations, in its order, have the members of the equations of a model
whose builtin is the theory (`SplitAttacker.isNormalizingFor_equations` reads it). -/
theorem mem_builtin_equations {TSig : GTermSignature} [Destructors TSig] (S : Symbols TSig) (e) :
    e ∈ (rtheory S).equations ↔
      e ∈ [(⟨S⟩ : Model.Builtin TSig)].flatMap fun b => b.theory.equations b.S := by
  simp [rtheory_equations]

/-- **The carrier of a model over the theory with ground equations** (the layer of its destructor
equations `D` and its ground equations `G` on the theory) reads its destructor equations
(`GTheory.DestructorNormal`), by the theory's swap law. -/
theorem destructorNormal_addGround (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (G : GroundRules Sig.toGTermSignature)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head))
    (hc : (rtheory S).Composable) (hd : (D.addGround G h).DisjointFrom (rtheory S))
    (hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true)
    (hshape : G.rules.all GRewriteRule.groundShapeB = true) :
    (GTheory.ofRTheory (RTheory.withDestructors (rtheory S) (D.addGround G h) hc hd)).DestructorNormal
      D :=
  have hl := GTheory.swapLaw_addGround (rtheory S) D G h hc hd hDd hshape hRd
    fun f hf β hβ args hargs => by
      have hf' : (rtheory S).isOpaque f = false := by simpa using hf
      have hβ' : ∀ g, (rtheory S).isOpaque g = false → ∀ args,
          β (.func g args) = .func g (args.map β) := fun g hg => hβ g (by simp [hg])
      rcases swapAtEach S f hf' with hs | hu
      · exact RTheory.withDestructors_swap _ _ hc hd hs β hβ' args hargs
      · exact (RTheory.withDestructors_unionAt _ _ hc hd hu).swap_theory (hβ' f hf') args hargs
  ⟨hl.1, _, _, hl.2⟩

end NormalizedEquationalTheory

end Tamalean.Metatheory.Theories
