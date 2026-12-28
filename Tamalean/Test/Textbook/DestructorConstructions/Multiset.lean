module

public import Tamalean.Metatheory
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Metatheory
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Sources.MultisetSources
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The bridge to the split attacker with destructor constructions over multiset union

A model over multiset union meets the bridge's requirements
(`DestructorConstructions.Requirements`): the frontend's carrier reads the destructor equations and
has the union's equations at constructors, whose normalization commutes with the swap
(`RTheory.UnionAt.swap_theory`, `GTheory.destructorNormal_withDestructors_theory`); the union does
not cancel, so the attacker's knowledge comes from his constructions
(`DestructorConstructions.KUOrigin.of_roots` with `GTheory.noCancel_withDestructors_theory`).  The
model's two lemmas, which `certify` proves, hold against the split attacker with destructor
constructions; a model with a ground equation over the union meets the requirements too.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.DestructorConstructions.Multiset

open Tamalean.Metatheory Tamalean.Engine

/-! ## A model over multiset union

`builtins: multiset`: the normalizer sorts the elements of a union, so the swap is followed by
normalization (`GTerm.swapNorm`), and the union's law is that normalizing at it commutes with the
swap (`RTheory.UnionAt.swap_theory`).  The model is `spthy/multiset_secrecy.spthy`, whose two
lemmas `certify` proves (`Tamalean/Test/Sources/MultisetSources.lean`). -/

section Multiset

open Tamalean.Test.Sources.MultisetSecrecy

/-- **The multiset model meets the bridge's requirements**: the check is decided by the kernel,
and the frontend's carrier reads the destructor equations and has the union as its theory
(`GTheory.destructorNormal_withDestructors_theory`). -/
def msRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_withDestructors_theory _ _ _ _ (by decide)
    (GTermSignature.forall_of_funSymbols (by decide +kernel))
    (Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_withDestructors_theory _ _ _ _ (by decide)
      (GTermSignature.forall_of_funSymbols (by decide +kernel))
      (Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide)))

/-- The key is secret against the split attacker with destructor constructions, through the bridge,
applied by hand to these requirements and to the lemma against the registry's attacker (which the
reader's lemma, stated against the textbook attacker and proved by `certify`, gives by the bridge
from it one way). -/
theorem ms_key_secret_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% key_secret) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds msRequirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp key_secret)))

/-- A name sent only inside a hashed multiset is secret against the split attacker with destructor
constructions. -/
theorem ms_hashed_secret_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% hashed_secret) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds msRequirements (by decide)
    ((ModuloTheory.holds_iff _ _).mpr
      (TextbookAttacker.holds_of_holds (by decide)
        ((model_holds_iff (by decide +kernel)).mp hashed_secret)))

/-- A model over multiset union with a ground equation meets the requirements too: the ground
layer over the union's, with the ground equations in it (`GTheory.destructorNormal_addGround_theory`). -/
example : DestructorConstructions.Requirements Tamalean.Test.Sources.GroundUnion.registry where
  destructors := Tamalean.Test.Sources.GroundUnion.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround_theory _ _ _ _ _ _ (by decide) (by decide)
    (GTermSignature.forall_of_funSymbols (by decide +kernel))
    (Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))
  origin hok := DestructorConstructions.KUOrigin.of_roots hok
    (GTheory.noCancel_addGround_theory _ _ _ _ _ _ (by decide) (by decide)
      (GTermSignature.forall_of_funSymbols (by decide +kernel))
      (Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide)))

end Multiset

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Multiset.ms_key_secret_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ms_key_secret_full

end Tamalean.Test.Textbook.DestructorConstructions.Multiset
