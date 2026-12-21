module

public import Tamalean
public import Tamalean.Test.Theories.SumTally
public import Tamalean.Test.Theories.SumXor
public import Tamalean.Test.Theories.SumGroup
public import Tamalean.Test.Theories.SumHom
public import Tamalean.Test.Theories.HEncGroup
public import Tamalean.Test.Theories.HEncCipher
public import Tamalean.Test.Theories.RootFn
meta import Tamalean
meta import Tamalean.Test.Theories.SumTally
meta import Tamalean.Test.Theories.SumXor
meta import Tamalean.Test.Theories.SumGroup
meta import Tamalean.Test.Theories.SumHom
meta import Tamalean.Test.Theories.HEncGroup
meta import Tamalean.Test.Theories.HEncCipher
meta import Tamalean.Test.Theories.RootFn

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
* **homomorphic encryption over groups** (`henc_group_whole.spthy`, `henc_tally_group.spthy`,
  `Test/Theories/HEncGroup.lean`): one theory, whose rule at `hdec` extracts over a group whose
  atoms merge, the ciphertexts', so it gets decryption over the plaintexts' group, the public key
  and the ciphertexts' merged group (`Slice.over`);
* **the ciphertexts' group alone** (`henc_cipher_whole.spthy`, `Test/Theories/HEncCipher.lean`):
  one theory with a group whose atoms merge, the ciphertexts', and no rule over it, so it gets the
  plaintexts' group and the merged group;
* **a table that passes no check** (`root_fn_whole.spthy`, `Test/Theories/RootFn.lean`): one
  theory whose rule is given by a function, no primitive, so it gets the exempt slice with the
  table's own layer-atom law.

Where each slice has an order closure, their union gives the model the full set of built-in
criteria; with the exempt slice, those up to the commutative criterion.  `certify` proves the
tally's lemmas, the exists-trace lemmas over homomorphic encryption, one of which decrypts, and
the exempt model's exists-trace lemma over the traces it keeps.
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
  with_theories [Tamalean.Test.Theories.SumTally.normalized]

namespace SumTallyParts

/-- The sum's theory and the tally's, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .hdec := by decide
example : registrySlices.order.isSome := rfl

/-- `d_msum_0` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig .msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the tally**: no deconstruction at the sum. -/
example : ¬ normalDeduction registrySlices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 .msum 0 (by decide) (by decide) rfl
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
  with_theories [Tamalean.Test.Theories.SumXor.normalized]

#guard_msgs in
tamarin_theory SumXorSigned with_theories [Tamalean.Test.Theories.SumXor.normalized]
builtins: signing
functions: msum/2, tag/1, xx/2, zz/0
rule A: [Fr(~x), Fr(~y)] --> [Out(sign(msum(tag(~x), ~y), ~x)), Out(xx(~x, ~y))]
end

/-- With `signing`'s ground equation on top, the same two slices. -/
example : SumXorSigned.registrySlices.order.isSome := rfl

namespace SumXor

/-- The sum's theory and xor's, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .xx ∧ registryPart1 .zz := by
  decide
example : registrySlices.order.isSome := rfl

end SumXor

/-! ## A group next to a sum -/

open Tamalean.Test.Theories.SumGroup (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_group.spthy"
  with_theories [Tamalean.Test.Theories.SumGroup.normalized]

namespace SumGroup

/-- The sum's theory and the group's, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .gm ∧ registryPart1 .gi ∧
    registryPart1 .gu := by
  decide
example : registrySlices.order.isSome := rfl

/-- `d_gm_1` at a fresh name. -/
def dgm₁ : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig .gm 1 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The group keeps its restriction next to the sum**: no deconstruction at the product's second
argument. -/
example : ¬ normalDeduction registrySlices.tests [dgm₁] := by
  intro h
  have := (h.1 dgm₁ (by simp)).2 .gm 1 (by decide) (by decide) rfl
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
  with_theories [Tamalean.Test.Theories.SumHom.normalized]

namespace SumHomParts

/-- The sum's theory, and the homomorphism's exempt one, which has no order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .henc ∧ registryPart1 .hadd ∧
    registryPart1 .hzero ∧ registryPart1 .padd ∧ registryPart1 .pneg ∧ registryPart1 .pzero := by
  decide
example : registrySlices.order = none := rfl

/-- `d_msum_0` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig .msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the exempt theory**: no deconstruction at the sum. -/
example : ¬ normalDeduction registrySlices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 .msum 0 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end SumHomParts

/-! ## Homomorphic encryption over groups, one theory -/

open Tamalean.Test.Theories.HEncGroup (normalized perSymbol eqsWithoutAC laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol eqsWithoutAC laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_group_whole.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.normalized]

namespace HEncGroupWhole

/-- One theory whose rule at `hdec` extracts over its groups, with an order closure. -/
example : registrySlices.order.isSome = true := rfl

/-- Decryption sits over the slices below it. -/
example : registryOver0Base.tests.inT .hdec = false ∧ registrySlices.tests.inT .hdec = true :=
  ⟨rfl, rfl⟩

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncGroupWhole

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_tally_group.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.normalized]

namespace HEncTallyGroup

example : registrySlices.order.isSome = true := rfl

set_option tamalean.searchCompiled false in
/-- A tally that decrypts what it receives. -/
theorem tallied : Lemmas.tallied := by
  certify

end HEncTallyGroup

/-! ## The ciphertexts' group alone, one theory -/

open Tamalean.Test.Theories.HEncCipher (normalized perSymbol eqsWithoutAC laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol eqsWithoutAC laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_cipher_whole.spthy"
  with_theories [Tamalean.Test.Theories.HEncCipher.normalized]

namespace HEncCipherWhole

/-- One theory: the plaintexts' group and the merged group, with an order closure. -/
example : registrySlices.order.isSome = true := rfl
example : registryMerged0Low.tests.inT .padd = true ∧ registrySlices.tests.inT .henc = true :=
  ⟨rfl, rfl⟩

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncCipherWhole

/-! ## A table that passes no check, one theory -/

open Tamalean.Test.Theories.RootFn (perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (fun _ => []) laws

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `wrap` passes
none of the kernel's checks (non-cancelling, cancelling, group, extracting): its entries at `wrap`
are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its
layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the
first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs (whitespace := lax) in
tamarin_theory_file "../Spthy/spthy/root_fn_whole.spthy"
  with_theories [Tamalean.Test.Theories.RootFn.normalized]

namespace RootFnWhole

/-- One theory, exempt with the table's own layer-atom law. -/
example : registrySlices.order = none := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end RootFnWhole

end Tamalean.Test.Redundancy.TheoryParts
