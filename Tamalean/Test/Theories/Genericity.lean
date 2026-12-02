module

public import Tamalean.Core
public import Tamalean.Examples.DH
public import Tamalean.Examples.Xor
public import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Core
meta import Tamalean.Examples.DH
meta import Tamalean.Examples.Xor
meta import Tamalean.Test.Sources.MultisetSources
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Genericity of the builtin theories' carriers

The check is exact for the trace read off a solved leaf where the carrier is generic
(`Normalization.Generic`): an injective renaming of fresh atoms into names two terms do not
mention, fresh or public, reflects equality of their normal forms.  This file checks that the
carriers of the frontend's models over the builtin theories are generic, and that the free
constructors are one instance:

* Diffie–Hellman (`dh.spthy`, with its ground equation `verify(sign(m, k), m, pk(k)) = true`, and
  its base model without it), xor (LAK06) and multiset union (`multiset_secrecy.spthy`): their
  equations, the builtin's with the destructors' and the ground ones, mention no name
  (`Equations.nameFree`), so their carriers are generic (`ModuloTheory.generic`);
* the free constructors (`GTheory.free`) and every carrier argument-wise at every constructor
  (`GTheory.generic_of_normArgwise`).

**The roadmap's example**, `¬(?x = ?y ⊕ ~a)` under xor: the check compares the two sides as open
terms (`openEq`), each variable an atom of its own, and finds them different.  The construction
gives `?x` and `?y` names of their own, fresh or primed public ones; whichever they get, the two
values have two normal forms, since genericity reflects the equality back to the encodings.
-/

public section

namespace Tamalean.Test.Theories.Genericity

open Tamalean.Core Tamalean.Core.Refutation.Checker

/-! ## Diffie–Hellman -/

section DH

open Tamalean.Examples.DH.Dh

-- The equations of `dh.spthy`, ground equation included, and of its base model mention no name.
#guard (ModuloTheory.equations registry).nameFree
#guard (ModuloTheory.equations baseRegistry).nameFree

/-- `dh.spthy`'s carrier is generic, with its ground equation… -/
example : Normalization.Generic registry.theory.normTerm :=
  ModuloTheory.generic registry (by decide +kernel)

/-- …and without it. -/
example : Normalization.Generic baseRegistry.theory.normTerm :=
  ModuloTheory.generic baseRegistry (by decide +kernel)

end DH

/-! ## xor -/

section Xor

open Tamalean.Examples.Xor Tamalean.Examples.Xor.LAK06

-- The equations of LAK06, xor's and the pairs', mention no name.
#guard (ModuloTheory.equations registry).nameFree

/-- **LAK06's carrier is generic.** -/
theorem lak06Generic : Normalization.Generic registry.theory.normTerm :=
  ModuloTheory.generic registry (by decide +kernel)

/-- `?x`, encoded as the fresh atom `~4`. -/
private def lhs : protocolSig.GTerm := (GTermPattern.metaVar ⟨0⟩).encodeMetas 4

/-- `?y ⊕ ~a`, with `~a` the fresh name `~3` and `?y` encoded as the fresh atom `~5`. -/
private def rhs : protocolSig.GTerm :=
  (GTermPattern.func Fun.xor [.metaVar ⟨1⟩, .fresh 3]).encodeMetas 4

-- The check compares `?x` and `?y ⊕ ~a` as open terms and finds them different.
#guard !openEq registry.theory (.metaVar ⟨0⟩) (.func Fun.xor [.metaVar ⟨1⟩, .fresh 3])

/-- **The roadmap's example**: whatever names, fresh or public, an injective renaming gives the
encodings' atoms, provided it gives no public name of the two terms, the values of `?x` and of
`?y ⊕ ~a` have two normal forms modulo xor; for instance `?x` a fresh name and `?y` the public
name `A'`. -/
example (σ : Nat → protocolSig.GTerm) (hinj : ∀ k k', σ k = σ k' → k = k')
    (hatom : ∀ k, (∃ n, σ k = .fresh n) ∨ ∃ c, σ k = .const c) :
    registry.theory.normTerm (lhs.substFresh σ) ≠ registry.theory.normTerm (rhs.substFresh σ) :=
  fun h => absurd (lak06Generic σ hinj hatom lhs rhs (by decide) (by decide)
    (fun _ _ _ => ⟨by simp [lhs, Refutation.SolvedForm.termConsts, GTermPattern.encodeMetas],
      by simp [rhs, Refutation.SolvedForm.termConsts, GTermPattern.encodeMetas,
        GTermPattern.encodeMetasList]⟩) h) (by decide +kernel)

end Xor

/-! ## Multiset union -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy

-- The equations of `multiset_secrecy.spthy` mention no name.
#guard (ModuloTheory.equations registry).nameFree

/-- **The carrier of a model over multiset union that the frontend reads is generic.** -/
example : Normalization.Generic registry.theory.normTerm :=
  ModuloTheory.generic registry (by decide +kernel)

end Multiset

/-! ## Free constructors -/

/-- **The free constructors are generic**: the identity on terms without destructors, where an
injective renaming of atoms keeps two terms apart. -/
example (Sig : GProtocolSignature) : Normalization.Generic (GTheory.free Sig).normTerm :=
  GTheory.generic_of_normArgwise GTheory.free_normArgwise

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Normalization.IsNormalizingFor.generic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Normalization.IsNormalizingFor.generic

/--
info: 'Tamalean.Core.GTheory.generic_of_normArgwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GTheory.generic_of_normArgwise

/--
info: 'Tamalean.Test.Theories.Genericity.lak06Generic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lak06Generic

end Tamalean.Test.Theories.Genericity
