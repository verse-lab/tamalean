module

import Tamalean.Metatheory.Theories.Multiset.Theory
public import Tamalean.Metatheory.Normalized.UnionDeconstruction
import Tamalean.Metatheory.Theory.ACNormalizeSpec
import Tamalean.Metatheory.ModuloE.EquationsSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The attacker's rules for multiset union

Tamarin's intruder rules for `builtins: multiset` (`multisetIntruderRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`) are, modulo AC,

    d_union: [KD(x ++ y)] --> [KD(x)]
    c_union: [KU(x), KU(y)] --[KU(x ++ y)]-> [KU(x ++ y)]

Tamalean's default attacker has both for a model that passes the union symbol `mun` to
`defaultAttackerRules`, as the frontend does: `c_union` is the construction rule of `mun`
(`AttackerRules.kuApplyRule`), and `d_union` is its union deconstruction
(`AttackerRules.kdUnionRule`).

`d_union` is one rule for the first argument only.  This file proves that, modulo the equations
of the union, it takes out **every non-empty proper sub-multiset**, as Tamarin's rule does
(`kdUnionStep_submultiset`): for the elements `l` of a union, split in any order into non-empty
`xs` and `ys`, a step of the rule reads `KD` of the union of `l` and concludes `KD` of the union
of `xs`.  In particular it takes out the second argument of a union as well as the first
(`kdUnionStep_right`).

The statements are for a registry whose equations contain the union's (`AC.acSpec₁ mun`): the
multiset theory itself (`theory`), and a frontend model, whose equations are the union's
followed by its destructors'.
-/

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
  Tamalean.Metatheory.AttackerRules Tamalean.Engine.AttackerRules

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The union symbols of the multiset theory**: `mun` alone.  A registry over the theory passes
them to `defaultAttackerRules`, which gives the attacker Tamarin's `d_union`. -/
def unions (mun : Sig.FunSym) : List Sig.FunSym := [mun]

/-- The union of two non-empty lists of elements is, modulo AC, the union of their unions. -/
theorem eq_comb_append (mun : Sig.FunSym) {xs ys : List Sig.GTerm} (hxs : xs ≠ [])
    (hys : ys ≠ []) :
    EquationalEq (AC.acSpec₁ mun).equations (AC.comb mun (xs ++ ys))
      (.func mun [AC.comb mun xs, AC.comb mun ys]) := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hxs
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hys
  have hd : (⟨mun⟩ : AC.SpineDecl Sig.toGTermSignature) ∈ (AC.acSpec₁ mun).decls := by
    simp [AC.acSpec₁]
  have h := AC.eq_flatten_right (AC.acSpec₁ mun) hd (Spine.rebuild mun a as) b bs
  rw [AC.rebuild_append] at h
  exact h.symm

section Registry

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry] {mun : Sig.FunSym}
  {hu : Sig.isDestructor mun = false} {har : Sig.funArity mun = 2}

/-- **`d_union` takes every non-empty proper sub-multiset out of a union.**  For the elements
`l` of a union and any split of them, in any order, into non-empty `xs` and `ys`: the step at the
union of `xs` and the union of `ys` reads `KD` of the normal form of the union of `l`, and
concludes `KD` of the normal form of the union of `xs`. -/
theorem kdUnionStep_submultiset
    (hE : (AC.acSpec₁ mun).equations ⊆ ModuloTheory.equations registry)
    {l xs ys : List Sig.GTerm} (hxs : xs ≠ []) (hys : ys ≠ []) (hperm : l.Perm (xs ++ ys)) :
    (kdUnionStep registry mun hu har (AC.comb mun xs) (AC.comb mun ys)).premise =
        {GFact.KD (registry.theory.normTerm (AC.comb mun l))} ∧
      (kdUnionStep registry mun hu har (AC.comb mun xs) (AC.comb mun ys)).conclusion =
        {GFact.KD (registry.theory.normTerm (AC.comb mun xs))} := by
  have hd : (⟨mun⟩ : AC.SpineDecl Sig.toGTermSignature) ∈ (AC.acSpec₁ mun).decls := by
    simp [AC.acSpec₁]
  exact kdUnionStep_instance
    (((AC.eq_comb_perm (AC.acSpec₁ mun) hd hperm).trans (eq_comb_append mun hxs hys)).mono hE)
    (.refl _)

/-- **One rule serves both arguments**: the step at `y`, `x` reads `KD` of the normal form of
`x ++ y`, and concludes `KD` of the normal form of `y`. -/
theorem kdUnionStep_right
    (hE : (AC.acSpec₁ mun).equations ⊆ ModuloTheory.equations registry) (x y : Sig.GTerm) :
    (kdUnionStep registry mun hu har y x).premise =
        {GFact.KD (registry.theory.normTerm (.func mun [x, y]))} ∧
      (kdUnionStep registry mun hu har y x).conclusion =
        {GFact.KD (registry.theory.normTerm y)} := by
  have hd : (⟨mun⟩ : AC.SpineDecl Sig.toGTermSignature) ∈ (AC.acSpec₁ mun).decls := by
    simp [AC.acSpec₁]
  exact kdUnionStep_instance ((AC.eq_comm (AC.acSpec₁ mun) hd x y).mono hE) (.refl _)

end Registry

end Tamalean.Metatheory.Theories.Multiset
