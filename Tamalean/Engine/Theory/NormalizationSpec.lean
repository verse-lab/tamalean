module

public import Tamalean.Engine.ModuloE.Equations

/-!
# What a normalization function has to satisfy

A concrete normalizer (the Diffie–Hellman one, say) computes a normal form, and nothing
says what it *is*.  This module supplies the specification, and the two theorems that
make it worth discharging: Theorem 1, a decision procedure, here, and Theorem 2 in
`NormalizationSpecSound.lean`.

The shape is the one Bob DyLean uses (ePrint 2026/1493, §2.2, and
`DY/Bytes/NormalizationMetaTheory.lean`), restated here over `GTerm`:

* an equational theory `E` is a list of pattern pairs — metavariables are the
  equation's variables, and an instance is both sides evaluated at one valuation;
* `EquationalEq E` is the equational closure: reflexivity, symmetry, transitivity,
  congruence, and the instances of `E` (these two are defined in `Equations.lean`);
* a **normalizing constructor** `nm : FunSym → List (GTerm) → GTerm` is a smart
  replacement for `GTerm.func`, and `norm nm` is the bottom-up traversal that applies
  it — every `nm` call therefore sees already-normalized arguments;
* `IsNormalizingFor E N` is the property that makes syntactic equality of normal forms
  *be* equality modulo `E`.

The payoff is `isNormalizingFor`: three local conditions on `nm`, none of them
mentioning the closure's induction, imply the global property.  A protocol author who
wants a new equational theory writes `nm` and discharges `NormalizerCert`; exact
correspondence between its normal forms and the equation closure then follows.  The
first two conditions alone (`SoundNormalizer`) already give idempotence and
`t ≈_E norm nm t`; the third (`equations_agree`) is faithfulness — no equality of `E`
is missed.

Two deliberate differences from DyLean's version, both forced by this framework:

* terms here are the framework's own three-constructor `GTerm` with `List`-valued
  arguments, not an arity-indexed `Fin`-valued `Term`.  So the recursions are written
  in the mutual-with-list-helper shape (`Pattern.lean`'s discipline), which is what
  keeps them structural and hence reducible in the **kernel** — plan acceptance is a
  kernel `decide`, so a well-founded normalizer would be unusable downstream.
* `NormalizerCert.equations_agree` quantifies over valuations rather than substitutions, matching
  `GTermPattern.eval`.

This module is the metatheory for constructing and certifying a normalizer; the
operational bridge is `GTheory` in `Theory.lean`.  A protocol author installs a term
normalizer (and its required laws) with `GTheory.ofNormalizer`, which lifts it to facts
and actions.  Rule projections, state/trace observations, formula equality, and
checker constraints then use normalized evaluation, so equality modulo the theory is
ordinary syntactic equality of the resulting normal forms.

One free-algebra operation deliberately cannot be inherited unchanged:
`Determinacy.eval_determines` is false modulo a non-trivial theory.  Reductions that
recover a valuation from syntactic pattern matching are therefore guarded by the carrier's
`constructorStructural` and `argwise` declarations; theory-aware reductions instead compare
normalized evaluations or emit normalized argument equations for the kernel checker.

The proofs about these definitions are in `NormalizationSpecSound.lean`.
-/

public section

namespace Tamalean.Core.Normalization

variable {TSig : GTermSignature}

/-! ## Normalizing constructors -/

/-- A smart replacement for `GTerm.func`, applied bottom-up by `norm`. -/
abbrev NormConstructor (TSig : GTermSignature) : Type :=
  TSig.FunSym → List (GTerm TSig) → GTerm TSig

mutual

/-- Normalize a term by rebuilding it with `nm` instead of `GTerm.func`.  Structural,
so it reduces in the kernel. -/
@[expose] def norm (nm : NormConstructor TSig) : GTerm TSig → GTerm TSig
  | .fresh n => .fresh n
  | .const s => .const s
  | .func f args => nm f (normList nm args)

@[expose] def normList (nm : NormConstructor TSig) : List (GTerm TSig) → List (GTerm TSig)
  | [] => []
  | t :: ts => norm nm t :: normList nm ts

end

/-- `t` is already in normal form. -/
@[expose] def IsNormalized (nm : NormConstructor TSig) (t : GTerm TSig) : Prop := norm nm t = t

/-- **The property worth having**: syntactic equality of normal forms *is* equality
modulo `E`.  Everything downstream of a normalizer needs exactly this. -/
@[expose] def IsNormalizingFor (E : Equations TSig) (N : GTerm TSig → GTerm TSig) : Prop :=
  ∀ s t, EquationalEq E s t ↔ N s = N t

/-- The two local conditions that make a normalizing constructor **sound**: it never
leaves the equivalence class, and it returns normal forms.  Together they give
`t ≈_E norm nm t` (`eq_norm`) and idempotence (`norm_idempotent`) — everything the
checker needs.  A generic rewrite engine meets them for any rule set.

* `stays_equal` — `nm` only ever returns something `E`-equal to what it replaced;
* `output_normal` — `nm` applied to normalized arguments returns a normalized term. -/
structure SoundNormalizer (E : Equations TSig) (nm : NormConstructor TSig) : Prop where
  stays_equal : ∀ f args, EquationalEq E (.func f args) (nm f args)
  output_normal : ∀ f args, (∀ a ∈ args, IsNormalized nm a) → IsNormalized nm (nm f args)

/-- A **certified** normalizing constructor: sound, and *faithful* to `E` — it misses
none of `E`'s equalities.  None of the three conditions mentions the closure's
induction, so they are what a theory author actually proves; `isNormalizingFor` turns
them into the global property.

* `equations_agree` — `nm` identifies both sides of every instance of every equation. -/
structure NormalizerCert (E : Equations TSig) (nm : NormConstructor TSig) : Prop
    extends SoundNormalizer E nm where
  equations_agree : ∀ lhs rhs, (lhs, rhs) ∈ E →
    ∀ tv, norm nm (lhs.eval tv) = norm nm (rhs.eval tv)

/-! ## The two theorems -/

variable {E : Equations TSig} {nm : NormConstructor TSig}

/-- **Theorem 1.**  A normalization function decides equality modulo `E`: normalize
and compare.  This is the whole reason to want one. -/
def decEquationalEq {N : GTerm TSig → GTerm TSig} (h : IsNormalizingFor E N)
    (s t : GTerm TSig) : Decidable (EquationalEq E s t) :=
  decidable_of_iff (N s = N t) (h s t).symm

/-! ## Sanity: the free algebra is the empty theory

The degenerate instance, which also exercises every part of the interface: with no
equations and `GTerm.func` itself as the normalizing constructor, `norm` is the
identity and `≈_E` is syntactic equality.  If the definitions above were subtly wrong
this is the first thing that would break. -/

section Free

/-- `GTerm.func`, as a normalizing constructor. -/
@[expose] def freeNorm (TSig : GTermSignature) : NormConstructor TSig := fun f args => .func f args

end Free

end Tamalean.Core.Normalization
