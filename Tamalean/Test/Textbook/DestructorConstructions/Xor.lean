module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Semantics.RenamingInvariance
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Attacker.XorGap
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Examples.Xor
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Semantics.RenamingInvariance
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Attacker.XorGap
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Examples.Xor
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The bridge to the split attacker with destructor constructions over xor

xor cancels (`x ⊕ x = 0`), so the attacker can know a term without knowing its arguments or having
received it.  A model over xor meets the bridge's requirements (`DestructorConstructions.Requirements`):
its carrier reads the destructor equations and has xor's equations at constructors, whose
normalization commutes with the swap (`GTheory.destructorNormal_of_swapAtEach`, and
`…_addGround_of_swapAtEach` with ground equations, from xor's swap law), and the attacker's
knowledge comes from the normal-construction evidence the frontend emits
(`DestructorConstructions.KUOrigin.of_normalConstruction`).  The frontend's xor model, Tamarin's
model of the xor deconstruction gap, the LAK06 case study and a model with
`builtins: xor, signing` meet them, and LAK06's `noninjectiveagreementTAG` and a lemma of the
signing model hold against the split attacker with destructor constructions.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.DestructorConstructions.Xor

open Tamalean.Metatheory Tamalean.Engine

/-! ## Models over xor

xor cancels (`x ⊕ x = 0`), so the attacker can know `senc(m, k)` from `senc(m, k) ⊕ c` and `c`,
without knowing `m` and `k` or having received the encryption.  Where his knowledge comes from is
then the normal-construction evidence the frontend emits for the model: `d_xor` gives him the
`KD` of the encryption (`DestructorConstructions.KUOrigin.of_normalConstruction`).  The carrier
reads the destructor equations, and its only equations at constructors are xor's, which meet the
swap's law (`GTheory.destructorNormal_of_swapAtEach`). -/

section Xor

/-- **The frontend's xor test model meets the requirements.** -/
def xorRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Frontend.Builtins.FbXor.registry where
  destructors := Tamalean.Test.Frontend.Builtins.FbXor.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_of_swapAtEach _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Frontend.Builtins.FbXor.registryNormalConstruction

/-- **Tamarin's model of the xor deconstruction gap meets the requirements too**
(`Tamalean/Test/Attacker/XorGap.lean`). -/
def pairGapRequirements :
    DestructorConstructions.Requirements Tamalean.Test.Attacker.XorPairGap.registry where
  destructors := Tamalean.Test.Attacker.XorPairGap.destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_of_swapAtEach _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction
    Tamalean.Test.Attacker.XorPairGap.registryNormalConstruction

open Tamalean.Examples.Xor.LAK06 in
/-- **The LAK06 case study meets the requirements**: the check is decided by the kernel, the
carrier is the destructor layer over xor, and the knowledge's origin is the model's
normal-construction evidence. -/
def lakRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_of_swapAtEach _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide)
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- **LAK06's `noninjectiveagreementTAG` holds against the split attacker with destructor
constructions**, from its proof against the registry's (`noninjectiveagreementTAG_checker`, an
invariant over the registry's traces), through the bridge, with the requirements built by hand: the
tag's commitment is matched by the reader's run also when the attacker applies `fst` and `snd` to
terms that are no pairs.  The case study's own statement is this one
(`Properties.noninjectiveagreementTAG`). -/
theorem lak_noninjectiveagreementTAG_full :
    ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry.withDestructorConstructions
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula :=
  ModuloTheory.holds_withDestructorConstructions_of_holds lakRequirements (by decide)
    (ModuloTheory.holds_of_checker _ Tamalean.Examples.Xor.LAK06.noninjectiveagreementTAG_checker)

/-- Both directions: the lemma holds against the split attacker with destructor constructions
exactly when it holds against the registry's. -/
example : ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry.withDestructorConstructions
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula ↔
    ModuloTheory.Holds Tamalean.Examples.Xor.LAK06.registry
      Tamalean.Examples.Xor.Properties.noninjectiveagreementTAGFormula :=
  ModuloTheory.holds_withDestructorConstructions_iff lakRequirements (by decide)

end Xor

/-! ## A model over xor with a ground equation

`builtins: xor, signing`: the carrier is the layer of its destructor and ground equations over xor,
and xor's law holds there too, since it is stated for every normalizer that is xor's at `⊕` and `0`
(`GTheory.destructorNormal_addGround_of_swapAtEach`).  The model signs a sum, and accepts a
message with the outcome of its signature check.  Normal deduction's carrier laws hold for xor with
any layer of equations, the ground one among them (`Xor.deductionCarrier_withDestructors`,
`Xor.constructionLaws_withDestructors`), so the model has the built-in criteria, its source table
and xor's lemma set for Lean's context.  One lemma is proved over every trace (`certify_all_traces`)
and lifted to the split attacker with destructor constructions by hand; one by `certify` over the
model's non-redundant traces, with its criteria (`xs_accepted_signed`); `Tactics.lean` proves a
third by `certify` against the split attacker with destructor constructions. -/

tamarin_theory XorSig
builtins: xor, signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m), Fr(~r) ] --[ Signed(~m, k) ]->
  [ Out(<~m ⊕ ~r, sign(~m ⊕ ~r, k)>), Out(~r) ]
rule Accept: [ !Ltk(k), In(<m, s>) ] --[ Accepted(m, verify(s, m, pk(k))) ]-> [ ]
end

section XorGround

open XorSig

/-- **The model over xor with a ground equation meets the requirements**: the layer of its
equations over xor reads the destructor equations and has only the ground equation and xor's at constructors,
and the knowledge's origin is the model's normal-construction evidence. -/
def xorSigRequirements : DestructorConstructions.Requirements registry where
  destructors := destructors
  ok := by decide +kernel
  normal := GTheory.destructorNormal_addGround_of_swapAtEach _ _ _ _ _ _
    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide)) (by decide) (by decide)
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _).swapAtEach
  origin _ := DestructorConstructions.KUOrigin.of_normalConstruction registryNormalConstruction

/-- Each key is generated once, stated explicitly over the registry's attacker, for the bridge
to be applied by hand below. -/
theorem xs_key_unique :
    ModuloTheory.Holds registry
      (tamarinFormula All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j) := by
  certify_all_traces

/-- **Against the split attacker with destructor constructions**, through the bridge. -/
theorem xs_key_unique_full :
    ModuloTheory.Holds registry.withDestructorConstructions (formula_of% xs_key_unique) :=
  ModuloTheory.holds_withDestructorConstructions_of_holds xorSigRequirements (by decide)
    xs_key_unique

/--
info: certify: plan of 19 nodes, 3 leaves, all by a reflected closer: freshTwiceClash ×2, irreducibleHead ×1, 1 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 17, instantiate 7, solveFor 6, solveAction 3, substituteSlot 3, freshUnique 1, kdBeforeKu 1, kuImplicit 1, kuUnique 1, solvePremise 1, variants 1; 9 substitute steps right after a source case or table entry; 14 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
/-- **A message accepted with a valid signature check was signed before**, by `certify` over the
model with its criteria.  `verify(s, m, pk(k))` is `true()` exactly when `s` is `sign(m, k)`: the
search splits the action's equation on `verify`'s two variants, the application that reduces and
the one that does not, which the constant `true()` is not.  Without the ground equation the check
never reduces, and the lemma would say nothing. -/
theorem xs_accepted_signed :
    ModuloTheory.Holds registry
      (tamarinFormula All m #i. Accepted(m, true()) @ #i ==>
        Ex m2 k #j. Signed(m2, k) @ #j & #j < #i) := by
  certify

end XorGround

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Xor.lak_noninjectiveagreementTAG_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lak_noninjectiveagreementTAG_full

/--
info: 'Tamalean.Test.Textbook.DestructorConstructions.Xor.xs_key_unique_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms xs_key_unique_full

end Tamalean.Test.Textbook.DestructorConstructions.Xor
