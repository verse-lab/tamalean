module

public import Tamalean.Core.Theory.GroundLayerSound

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
* **A ground layer** on such a theory (`RTheory.withGround`) normalizes a ground head to itself
  or to a right-hand side, a quoted constant or a nullary symbol that is not argument-wise
  (`RTheory.withGround_keepsArgwiseRoots`), so it keeps the law of the theory below it.

Diffie-Hellman and xor fail it, as they should: `(<a, b>^x)^(x⁻¹) = <a, b>` and
`(<a, b> ⊕ c) ⊕ c = <a, b>` bring a pair to the root of an exponentiation or a sum.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {Sig : GProtocolSignature}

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

/-- An application whose top shape is `g`'s is an application of `g`. -/
private theorem head_of_topShape {t : Sig.GTerm} {g f : Sig.FunSym} {n : Nat}
    {bs : List Sig.GTerm} (hs : Spine.topShape t = some (g, n)) (ht : t = .func f bs) : g = f := by
  subst ht
  simp only [Spine.topShape, Option.some.injEq, Prod.mk.injEq] at hs
  exact hs.1.symm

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

/-- **A ground layer keeps the law of the theory below it**: a ground head normalizes to itself
(`B` keeps it, as it is `B`-opaque) or to a ground right-hand side, which is a quoted constant
or a nullary right-hand-side head, not argument-wise in the combination; every other head is
normalized by `B`. -/
theorem RTheory.withGround_keepsArgwiseRoots (B : RTheory Sig.toGTermSignature)
    (G : GroundRules Sig.toGTermSignature) (hB : B.AlienSubterm) (hG : G.DisjointFrom B)
    (h : B.rootsKeptB = true) :
    (GTheory.ofRTheory (RTheory.withGround B G hB hG)).KeepsArgwiseRoots := by
  intro g hg f hf vs bs heq
  have hshape : B.shapeSafe g = true := B.rootsKeptB_spec h hg
  change norm (groundTop B G) (.func g vs) = .func f bs at heq
  rw [norm_func] at heq
  -- `B` keeps the head of `g` on the combination's (canonical) arguments
  have hB' : Spine.topShape (B.top g (vs.map (norm (groundTop B G)))) =
      some (g, (vs.map (norm (groundTop B G))).length) := by
    have := B.gated.shape g hshape (vs.map (norm (groundTop B G)))
    rwa [norm_func, map_norm_of_canon B (canon_b_of_norm B G hB hG vs)] at this
  cases hr : G.ruleFor g with
  | none =>
      rw [groundTop_of_none B G hr] at heq
      exact head_of_topShape hB' heq
  | some r =>
      cases hm : dmatchList r.args (vs.map (norm (groundTop B G))) [] with
      | none =>
          rw [groundTop_of_nomatch B G hr hm] at heq
          exact head_of_topShape hB' heq
      | some σ =>
          rw [groundTop_of_match B G hr hm] at heq
          obtain ⟨hrmem, -⟩ := G.ruleFor_some hr
          rcases ground_result_cases B G hG hrmem with ⟨s, hs⟩ | ⟨c, -, hv, -, -, hrhs⟩
          · rw [hs] at heq; cases heq
          · rw [hv] at heq
            injection heq with hcf _
            subst hcf
            have : groundOpaque B G c = true := hf
            simp [groundOpaque, hrhs] at this

end Tamalean.Core
