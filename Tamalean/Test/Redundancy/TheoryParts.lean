module

public import Tamalean
public import Tamalean.Test.Theories.SumTally
public import Tamalean.Test.Theories.SumXor
public import Tamalean.Test.Theories.SumGroup
public import Tamalean.Test.Theories.SumHom
public import Tamalean.Test.Theories.HEncGroup
meta import Tamalean
meta import Tamalean.Test.Theories.SumTally
meta import Tamalean.Test.Theories.SumXor
meta import Tamalean.Test.Theories.SumGroup
meta import Tamalean.Test.Theories.SumHom
meta import Tamalean.Test.Theories.HEncGroup

/-!
# Criteria per theory of a table

Models over a theory whose normalizer is a union of tables, read as a table (`PerSymbolTheory`).
The frontend groups the table's symbols into its theories and gives each the slice of the check
the kernel decides for it:

* **the homomorphic tally next to a sum** (`sum_tally_parts.spthy`, `Test/Theories/SumTally.lean`):
  the sum's non-cancelling slice and the tally's extracting slice at `hdec`;
* **xor next to a sum** (`sum_xor.spthy`, `Test/Theories/SumXor.lean`): the sum's non-cancelling
  slice and xor's, from the table's cancelling entry, also with `signing`'s ground equation;
* **an abelian group next to a sum** (`sum_group.spthy`, `Test/Theories/SumGroup.lean`): the sum's
  non-cancelling slice and the group's, from the table's group entry;
* **an additive homomorphism next to a sum** (`sum_hom_parts.spthy`, `Test/Theories/SumHom.lean`):
  the homomorphism's theory, whose plaintexts form a group, passes no check, so it gets the exempt
  slice, with an info that says why; the sum keeps its slice;
* **homomorphic encryption over groups** (`henc_group_whole.spthy`, `Test/Theories/HEncGroup.lean`):
  one theory, some of whose entries are no primitives of it, such as the sum of ciphertexts, a
  group with a merge, so it gets the exempt slice with the table's own layer-atom law.

Where each slice has an order closure, their union gives the model the full set of built-in
criteria; with the exempt slice, those up to the commutative criterion.  `certify` proves the
tally's lemmas and the exempt models' exists-trace lemmas over the traces they keep.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.TheoryParts

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories

/-! ## The tally next to a sum -/

open Tamalean.Test.Theories.SumTally (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_tally_parts.spthy"
  with_theories [Tamalean.Test.Theories.SumTally.theory]

namespace SumTallyParts

/-- The sum's theory and the tally's, each with its order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.hdec := by decide
example : registrySlices.order.isSome := rfl

/-- `d_msum_0` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the tally**: no deconstruction at the sum. -/
example : ¬ normalDeduction registrySlices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

/- The table's normalizer is a test theory's code, which no library precompiles, so the search runs
it interpreted, which the check of the test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false in
theorem tally_executable : Lemmas.tally_executable := by
  certify

set_option tamalean.searchCompiled false in
theorem tally_integrity : Lemmas.tally_integrity := by
  certify

end SumTallyParts

/-! ## xor next to a sum -/

open Tamalean.Test.Theories.SumXor (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_xor.spthy"
  with_theories [Tamalean.Test.Theories.SumXor.theory]

#guard_msgs in
tamarin_theory SumXorSigned with_theories [Tamalean.Test.Theories.SumXor.theory]
builtins: signing
functions: msum/2, tag/1, xx/2, zz/0
rule A: [Fr(~x), Fr(~y)] --> [Out(sign(msum(tag(~x), ~y), ~x)), Out(xx(~x, ~y))]
end

/-- With `signing`'s ground equation on top, the same two slices. -/
example : SumXorSigned.registrySlices.order.isSome := rfl

namespace SumXor

/-- The sum's theory and xor's, each with its order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.xx ∧
    registryPart1 Fun.zz := by
  decide
example : registrySlices.order.isSome := rfl

end SumXor

/-! ## A group next to a sum -/

open Tamalean.Test.Theories.SumGroup (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_group.spthy"
  with_theories [Tamalean.Test.Theories.SumGroup.theory]

namespace SumGroup

/-- The sum's theory and the group's, each with its order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.gm ∧
    registryPart1 Fun.gi ∧ registryPart1 Fun.gu := by
  decide
example : registrySlices.order.isSome := rfl

/-- `d_gm_1` at a fresh name. -/
def dgm₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.gm 1 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The group keeps its restriction next to the sum**: no deconstruction at the product's second
argument. -/
example : ¬ normalDeduction registrySlices.tests [dgm₁] := by
  intro h
  have := (h.1 dgm₁ (by simp)).2 Fun.gm 1 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

end SumGroup

/-! ## An additive homomorphism next to a sum -/

open Tamalean.Test.Theories.SumHom (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `henc`,
`hadd`, `hzero`, `padd`, `pneg`, `pzero` passes none of the kernel's checks (non-cancelling,
cancelling, group, extracting): its entries at `hadd`, `padd`, `pneg` cancel beyond an argument,
it is not xor's cancelling entry nor a group without a merge, and none of its rules extracts an
argument.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the
model's criteria stop at deconstruction at the first argument of a commutative symbol
(`Slice.deductionCriteria`); the other theories keep their slices.
-/
#guard_msgs (whitespace := lax) in
tamarin_theory_file "../Spthy/spthy/sum_hom_parts.spthy"
  with_theories [Tamalean.Test.Theories.SumHom.theory]

namespace SumHomParts

/-- The sum's theory, and the homomorphism's exempt one, which has no order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.henc ∧
    registryPart1 Fun.hadd ∧ registryPart1 Fun.hzero ∧ registryPart1 Fun.padd ∧
    registryPart1 Fun.pneg ∧ registryPart1 Fun.pzero := by
  decide
example : registrySlices.order = none := rfl

/-- `d_msum_0` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the exempt theory**: no deconstruction at the sum. -/
example : ¬ normalDeduction registrySlices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end SumHomParts

/-! ## Homomorphic encryption over groups, one theory -/

open Tamalean.Test.Theories.HEncGroup (normalized perSymbol eqsWithoutAC laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol eqsWithoutAC laws

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `henc`,
`pzero`, `hzero`, `hdec`, `hpk`, `hadd`, `hneg`, `padd`, `pneg` passes none of the kernel's checks
(non-cancelling, cancelling, group, extracting): its entries at `hdec`, `hadd`, `hneg` are no
primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law
alone and no order closure, so the model's criteria stop at deconstruction at the first argument
of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs (whitespace := lax) in
tamarin_theory_file "../Spthy/spthy/henc_group_whole.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.theory]

namespace HEncGroupWhole

/-- One theory, exempt with the table's own layer-atom law. -/
example : registrySlices.order = none := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncGroupWhole

end Tamalean.Test.Redundancy.TheoryParts
