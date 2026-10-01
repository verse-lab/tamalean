import TamaleanEngine.Theory.RTheoryFresh
import TamaleanEngine.Normalized.DestructorFree
import TamaleanEngine.Theory.DestructorConservative
import TamaleanEngine.Proof.Sources.AtomicSources

/-! # The freshness law a destructor carrier *does* satisfy

`GTheory.FreshSafe` ("a function application never normalizes to a fresh atom") is
genuinely false once a model's `equations:` are folded into the carrier:
`normTerm (sdec (senc ~n k) k) = ~n`.  So `GTheory.ofRTheory` sets `freshSafe := false`
and every consumer written as `GTheory.freshSafe_of_flag _ rfl` stops elaborating.

The law survives **at every constructor head**, which is all the attacker's construction
rules ever use: `AttackerRules.kuApplyRules` is generated only for symbols with
`Sig.isDestructor f = false` (`Attacker.lean:197-198`), and a step's own `valid` certificate
re-derives that from its `constructorOnly` conjunct.  So the whole `FreshSafe` hypothesis
of the `KU` source analysis can be replaced by the weaker

    ∀ f, Sig.isDestructor f = false → ∀ args, ¬ (normTerm (.func f args)).IsFresh

with *no* side condition at the call site, and no reachability argument: the
destructor-freeness that `DestructorFree.lean` supplies is not even needed, because the
head alone decides the branch.

Two carriers discharge it:

* a `ConstructorStructural` carrier (`GTheory.ofRTheoryCS`, MinimalPSK) — normalization is
  argument-wise at a constructor head, so the normal form is still headed by that symbol;
* `GTheory.ofRTheory (R.withDestructors D)` over a base whose `top` is never fresh (pure
  AC / the tower fragment, i.e. the signed-DH model) — at a head carrying no destructor
  rule `destrTop` *is* the base's `top`.

Nothing here helps a base with a collapsing constructor law (`exp(x, one) = x`,
`x ⊕ 0 = x`): there `KU(~n)` really can be concluded by a construction step, and the
one-disjunct source lemma is false, not merely unproved.  Use
`AtomicSources.honestFresh_KU_source_KD_or_super` for those. 

The proofs about these definitions are in `FreshSafeOnConstructorsSound.lean`.
-/

namespace TamaleanCore

open TamaleanCore.Normalization

/-! ## §1 The predicate and its two providers -/

/-- **The strong freshness law, restricted to constructor heads.**  Weaker than
`GTheory.FreshSafe`, and strong enough for every `kuApply` rule-out. -/
def GTheory.FreshSafeOnConstructors {Sig : GProtocolSignature} (T : GTheory Sig) : Prop :=
  ∀ f : Sig.FunSym, Sig.isDestructor f = false →
    ∀ args : List Sig.GTerm, ¬ (T.normTerm (.func f args)).IsFresh

end TamaleanCore

/-! ## §4 The atomic `KU` source analysis without `FreshSafe`

Verbatim copies of `AtomicSources.honestFresh_KU_source_KD`,
`AtomicSources.honestFreshKURefined`, `AtomicSources.honestFreshKUSources`,
`AtomicSources.honestFreshKUAliasedRefined` and
`AtomicSources.honestFreshKUAliasedSources`, with the single hypothesis
`registry.theory.FreshSafe` weakened to `registry.theory.FreshSafeOnConstructors`.  It is
the *only* place the strong law was used: `pub` is excluded by its `isConst` side
condition and `gen_fresh` by freshness uniqueness, neither of which mentions the theory.

The default value of the new hypothesis covers a `constructorStructural` carrier
(`GTheory.ofRTheoryCS`, i.e. every frontend model with no equational builtin), so those
models need no argument at all; a model over an AC builtin passes
`GRuleRegistry.freshSafeOnConstructors_of_ofAC_destructors rfl (by decide)`. -/

namespace TamaleanCore.AtomicSources

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanCore.DerivedSources

variable {Sig : GProtocolSignature}

/-- The derived refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKURefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys) (_hwf : registry.frFromFresh)
    (_hfs : registry.theory.FreshSafeOnConstructors) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAlternatives t

/-- **The plug-in refinement**, under the conditional law. -/
def honestFreshKUSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with refined := some (honestFreshKURefined_of_constructors registry hstd hwf hfs t) }

/-- The alias-aware refinement for an atomic `KU` query, under the conditional law. -/
def honestFreshKUAliasedRefined_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (_hstd : registry.StandardWith thys) (_hwf : registry.frFromFresh)
    (_hfs : registry.theory.FreshSafeOnConstructors) (inj : Sig.FunSym → Bool)
    (_hinj : HeadInjective registry.theory inj) (t : Sig.GTermPattern) :
    RefinedSources registry (.KU t) where
  alternatives := honestFreshKUAliasedAlternatives inj t

/-- **The alias-aware plug-in refinement**, under the conditional law. -/
def honestFreshKUAliasedSources_of_constructors (registry : GRuleRegistry Sig)
    {thys : List Sig.FunSym} (hstd : registry.StandardWith thys) (hwf : registry.frFromFresh) (inj : Sig.FunSym → Bool)
    (hinj : HeadInjective registry.theory inj)
    (hfs : registry.theory.FreshSafeOnConstructors := by
      exact GTheory.ConstructorStructural.freshSafeOnConstructors
        (GTheory.constructorStructural_spec _ rfl)) :
    SourceRefinement registry where
  pattern := .KU (.metaVar ⟨0⟩)
  sourcesFor := fun σ =>
    let t := (GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst
    let raw := registry.rawSources (GFactPattern.KU t)
    { raw with
      refined :=
        some (honestFreshKUAliasedRefined_of_constructors registry hstd hwf hfs inj hinj t) }

end TamaleanCore.AtomicSources
