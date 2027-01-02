module

public import Tamalean.Metatheory.Theory.DestructorLayerSound

/-!
# Root heads: when normalization never brings an argument-wise head to the root

The checker's eager splitting of a logged `KU(<a, b>)` (`Refutation.Checker.TransparentSplit`)
rests on one fact about the carrier: a construction step concludes a pair only when it is the
pair's own construction.  That is a law about the normalizer's root alone:

    normalizing an application of a constructor `g` never yields an application of another
    symbol at which normalization is argument-wise  (`GTheory.KeepsArgwiseRoots`).

Implicit pairing's `pair` is argument-wise under every carrier, so a carrier with the law never
turns a construction at another symbol into a pair.  Deconstruction before construction reads the
law too (`DeconstructionFirst.Requirements`): a `KU` of an application of an argument-wise symbol
that came first is that symbol's own construction, whose arguments are known.  Where the law
holds:

* **A structural normalizer** (no equational builtin, no ground equation) keeps the head of every
  constructor (`GTheory.keepsArgwiseRoots_of_constructorStructural`).
* **A rewrite theory modulo AC** keeps the head of every symbol it declares shape-safe
  (`GTermPattern.GatedShape.shape`).  `RTheory.rootsKeptB` asks that every constructor be
  argument-wise or shape-safe, decidably, and `RTheory.keepsArgwiseRoots` is its soundness.
  Multiset union passes, with any destructors on top: AC flattening and sorting keep the
  root.
* **A model's ground equations** normalize a ground rule's head to itself or to a right-hand
  side, a quoted constant or a nullary symbol that is not argument-wise; the layer of the model's
  equations keeps the law where every other constructor is argument-wise or shape-safe
  (`RTheory.headsKeptB`, `RTheory.withDestructors_keepsArgwiseRoots`).  Where such a constructor
  lands is one lemma (`RTheory.withDestructors_head`), which the off-layer roots of a theory's
  layer and the roots of a union read too.

Diffie-Hellman and xor fail it, as they should: `(<a, b>^x)^(x⁻¹) = <a, b>` and
`(<a, b> ⊕ c) ⊕ c = <a, b>` bring a pair to the root of an exponentiation or a sum.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The carrier brings no argument-wise head to the root**: normalizing an application of a
constructor `g` never yields an application of a different symbol at which normalization is
argument-wise. -/
def GTheory.KeepsArgwiseRoots (T : GTheory Sig) : Prop :=
  ∀ g : Sig.FunSym, Sig.isDestructor g = false → ∀ f : Sig.FunSym, T.argwise f = true →
    ∀ vs bs : List Sig.GTerm, T.normTerm (.func g vs) = .func f bs → g = f

/-- A structural normalizer keeps every constructor at the root. -/
theorem GTheory.keepsArgwiseRoots_of_constructorStructural (T : GTheory Sig)
    (h : T.constructorStructural = true) : T.KeepsArgwiseRoots := by
  intro g hg f _ vs bs heq
  rw [(T.constructorStructural_sound h).2.2 g hg vs] at heq
  injection heq

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- An application whose top shape is `g`'s is an application of `g`. -/
private theorem head_of_topShape {t : Sig.GTerm} {g f : Sig.FunSym} {n : Nat}
    {bs : List Sig.GTerm} (hs : Spine.topShape t = some (g, n)) (ht : t = .func f bs) : g = f := by
  subst ht
  simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at hs
  exact hs.1.symm

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every constructor of the signature is argument-wise or shape-safe** under `R`: decided
once per model. -/
def RTheory.rootsKeptB (R : RTheory Sig.toGTermSignature) : Bool :=
  Sig.funSymbols.all fun g => Sig.isDestructor g || R.isOpaque g || R.shapeSafe g

/-- `rootsKeptB` gives every constructor its gate. -/
theorem RTheory.rootsKeptB_spec {R : RTheory Sig.toGTermSignature} (h : R.rootsKeptB = true)
    {g : Sig.FunSym} (hg : Sig.isDestructor g = false) : R.shapeSafe g = true := by
  have := List.all_eq_true.mp h g (Sig.funSymbols_complete g)
  simp only [hg, Bool.false_or, Bool.or_eq_true] at this
  rcases this with ho | hs
  · exact R.gated.opaque_shape g ho
  · exact hs

/-- **`rootsKeptB` is sound**: such a theory brings no argument-wise head to the root, since it
keeps every constructor's head (`GatedShape.shape`). -/
theorem RTheory.keepsArgwiseRoots (R : RTheory Sig.toGTermSignature) (h : R.rootsKeptB = true) :
    (GTheory.ofRTheory R).KeepsArgwiseRoots := by
  intro g hg f _ vs bs heq
  exact head_of_topShape (R.gated.shape g (R.rootsKeptB_spec h hg) vs) heq

/-- **Every constructor outside `inT` keeps its root in the layer of the model's equations**: it
heads a ground rule, or has no rule and is argument-wise or shape-safe under `R`.  Decided once
per model. -/
def RTheory.headsKeptB (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (inT : Sig.FunSym → Bool) : Bool :=
  Sig.funSymbols.all fun g => Sig.isDestructor g || inT g ||
    match D.ruleFor g with
    | some r => GRewriteRule.publicGround r.rhs
    | none => R.isOpaque g || R.shapeSafe g

/-- **Where such a constructor lands**: at itself, at a quoted constant, or at the constant on the
right of a ground equation. -/
theorem RTheory.withDestructors_head (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    {inT : Sig.FunSym → Bool} (h : R.headsKeptB D inT = true) {g : Sig.FunSym}
    (hg : Sig.isDestructor g = false) (hgT : inT g = false) (vs : List Sig.GTerm) :
    (∃ ws, norm (destrTop R D) (.func g vs) = .func g ws) ∨
      (∃ s, norm (destrTop R D) (.func g vs) = .const s) ∨
      ∃ c, norm (destrTop R D) (.func g vs) = .func c [] ∧ R.isOpaque c = true ∧
        D.isRhsHead c = true := by
  have hgk := List.all_eq_true.mp h g (Sig.funSymbols_complete g)
  simp only [hg, hgT, Bool.false_or] at hgk
  cases hr : D.ruleFor g with
  | none =>
      rw [hr] at hgk
      have hshape : destrShapeSafe R D g = true := by
        have hs : R.shapeSafe g = true := by
          rcases Bool.or_eq_true_iff.mp hgk with ho | hs
          · exact R.gated.opaque_shape g ho
          · exact hs
        simp [destrShapeSafe, hs, hr]
      have hts := (destrTop_gated R D hc hd).shape g hshape vs
      refine .inl ?_
      revert hts
      cases norm (destrTop R D) (.func g vs) with
      | func f ws =>
          intro hts
          simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at hts
          exact ⟨ws, by rw [hts.1]⟩
      | _ => intro hts; simp [Spine.topShape] at hts
  | some r =>
      rw [hr] at hgk
      obtain ⟨hrmem, rfl⟩ := D.ruleFor_some hr
      rw [norm_func]
      have hcsR : ∀ c ∈ vs.map (norm (destrTop R D)), Canon R.top c := by
        intro c hc'
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
        exact canon_c_to_r R D hd (canon_norm (destrTop_topCanon R D hc hd) a)
      cases hm : dmatchList r.args (vs.map (norm (destrTop R D))) [] with
      | none =>
          rw [destrTop_of_nomatch R D hr hm, top_opaque_id R (hd.head_opaque r hrmem) hcsR]
          exact .inl ⟨_, rfl⟩
      | some σ =>
          rw [destrTop_of_match R D hr hm]
          rcases ground_result_cases R D hd hrmem hgk (DBind.toVal σ) with ⟨s, hs⟩ |
            ⟨c, -, hv, hco, -, hrhs⟩
          · exact .inr (.inl ⟨s, hs⟩)
          · exact .inr (.inr ⟨c, hv, hco, hrhs⟩)

/-- **The layer of the model's equations brings no argument-wise head to the root**, where every
constructor keeps its root there (`headsKeptB` with no theory symbol): the constant on the right
of a ground equation heads a right-hand side, so it is not argument-wise in the layer. -/
theorem RTheory.withDestructors_keepsArgwiseRoots (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (h : R.headsKeptB D (fun _ => false) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors R D hc hd)).KeepsArgwiseRoots := by
  intro g hg f hf vs bs heq
  change norm (destrTop R D) (.func g vs) = .func f bs at heq
  rcases R.withDestructors_head D hc hd h hg rfl vs with ⟨ws, hw⟩ | ⟨s, hs⟩ | ⟨c, hv, -, hrhs⟩
  · rw [hw] at heq; injection heq
  · rw [hs] at heq; cases heq
  · rw [hv] at heq
    injection heq with hcf _
    subst hcf
    simp [((destrOpaque_iff R D).mp hf).2.2] at hrhs

end Tamalean.Engine
