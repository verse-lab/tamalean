module

import Tamalean.Metatheory.Theories.Multiset.Attacker
import Tamalean.Metatheory.Proof.Checker.RedundancyUnion
public import Tamalean.Metatheory.Theory.UnionNormalForm
public import Tamalean.Metatheory.Theories.Multiset.Theory
public import Mathlib.Data.List.GetD

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec

/-!
# The normal form of a multiset union, and the multiset builtin's redundancy criterion

Tamarin's constraint solving reads the attacker's knowledge of a multiset union as knowledge of
its elements: a `KU` action of `m₁ ++ … ++ mₙ` gets the `KU` action of every `mₖ` at an earlier
node (`insertAction`, `lib/theory/src/Theory/Constraint/Solver/Reduction.hs`), and the union's
own `KU` is never solved by a rule instance.  The redundancy criterion that states it,
`ElementsFirst mun` with its elimination (`unionElementsStep`, `Builtin.unionCriteria`, in
`Tamalean/Metatheory/Proof/Checker/RedundancyUnion.lean`), is the multiset builtin's own: the frontend
declares it for a model under `builtins: multiset`, on top of pairing, the merges and one element
out, Tamarin's chain step at a union (`oneElementOutStep`, in
`Tamalean/Metatheory/Proof/Checker/RedundancyOneElementOut.lean`).

The criterion is about normal forms, and this file is what it reads of the multiset theory's:

* `unionAt`: `mun` is a union of the theory's rewrite theory, `RTheory.ofAC (AC.acSpec₁ mun)`: it
  is declared associative-commutative, and the normalizer at `mun` flattens both arguments and
  sorts.  A model's destructor equations and ground equations are layered on that theory, and
  keep it (`RTheory.withDestructors_unionAt`);
* `unionCarrier`: so `mun` is a union of the theory's carrier (`GTheory.UnionCarrier`): the
  normal form of `x ++ y` is a union whose elements (`AC.bag mun`) are the elements of the
  normal forms of `x` and of `y`, each element can be taken out of a union in normal form, the
  elements of a normal form are normal forms and none is a union, the two parts of a union in
  normal form are in normal form, the union is commutative, and no other constructor's
  application normalizes to a union.
-/

namespace Tamalean.Metatheory.Theories.Multiset
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Multiset

open Tamalean.Engine.Theories.Multiset

/-- **`mun` is a union of the multiset theory's rewrite theory**: the one symbol it declares
associative-commutative. -/
theorem unionAt {TSig : GTermSignature} [Destructors TSig] (mun : TSig.FunSym) :
    (RTheory.ofAC (AC.acSpec₁ mun)).UnionAt mun :=
  RTheory.ofAC_unionAt _ (d := ⟨mun⟩) (by simp [AC.declFor_acSpec₁])

/-- **`mun` is a union of the multiset theory's carrier.** -/
theorem unionCarrier {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (S : Symbols Sig.toGTermSignature) :
    (theory Sig S).UnionCarrier S.mun :=
  GTheory.UnionCarrier.of_normTerm_eq (GTheory.ofRTheory_ofAC_normTerm (AC.acSpec₁ S.mun)).symm
    ((unionAt S.mun).carrier
      (RTheory.unionRoots _ (by simp [RTheory.rootsKeptB, RTheory.ofAC]) S.mun))

end Tamalean.Metatheory.Theories.Multiset
