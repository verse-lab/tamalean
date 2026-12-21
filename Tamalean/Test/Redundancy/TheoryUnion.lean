module

public import Tamalean
public import Tamalean.Test.Theories.PerSymbolNonCancelling
public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Test.Theories.AddHom
public import Tamalean.Test.Theories.HEncGroup
public import Tamalean.Test.Theories.HEncCipher
public import Tamalean.Test.Theories.RootFn
meta import Tamalean
meta import Tamalean.Test.Theories.PerSymbolNonCancelling
meta import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Test.Theories.AddHom
meta import Tamalean.Test.Theories.HEncGroup
meta import Tamalean.Test.Theories.HEncCipher
meta import Tamalean.Test.Theories.RootFn

/-!
# Criteria over theories united as one table

Models over theories whose normalizers are tables (`PerSymbolTheory`), which the frontend
unites as one table (`PerSymbolTheory.Union`), checked once by the kernel, and whose theories it
gives their slices one by one.  Each model names each theory as a builtin of its own, so its lemmas
read the theories, not their union:

* **the homomorphic tally and a sum, as two theories** (`sum_tally_parts.spthy`,
  `with_theories [MSum.normalized, HEnc.normalized]`): the sum's non-cancelling slice and the
  tally's extracting slice at `hdec`;
* **a sum next to xor** (`sum_xor_union.spthy`, `builtins: xor` and `with_theories
  [MSum.normalized]`): the sum's non-cancelling slice and xor's cancelling one, from xor's table
  (`Xor.normalized`);
* **a sum next to an additive homomorphism, as two theories** (`sum_hom_parts.spthy`,
  `with_theories [MSum.normalized, AddHom.normalized]`): the homomorphism passes no check, so it
  gets the exempt slice, with an info that says why, and the sum keeps its slice;
* **homomorphic encryption over groups next to xor** (`henc_xor_union.spthy`, `builtins: xor` and
  `with_theories [HEncGroup.normalized]`): xor's cancelling slice, and decryption over the slices
  below it, as for the theory alone, with its own layer-atom law;
* **the ciphertexts' group next to xor** (`henc_cipher_union.spthy`, `builtins: xor` and
  `with_theories [HEncCipher.normalized]`): the merged group's slices, as for the theory alone;
* **homomorphic encryption over groups and a sum, as two theories** (`henc_sum_parts.spthy`,
  `with_theories [HEncGroup.normalized, MSum.normalized]`): the same, next to the sum's
  non-cancelling slice;
* **a theory with a table that passes no check, next to xor and a sum** (`root_fn_union.spthy`,
  `builtins: xor` and `with_theories [RootFn.Pair.normalized, MSum.normalized]`): `wrap` passes
  no check, so `wrap` and `box` get the exempt slice together, with their theory's layer-atom law,
  and xor and the sum keep theirs.

Where each slice has an order closure, their union gives the model the full set of built-in
criteria; with the exempt slice, those up to the commutative criterion.  `certify` proves each
model's exists-trace lemma.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.TheoryUnion

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories

open Tamalean.Test.Theories.PerSymbolNonCancelling.MSum (normalized perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (perSymbol · |>.equations) laws

open Tamalean.Examples.HEncMonoid in
instance : PerSymbolTheory HEnc.Symbols :=
  PerSymbolTheory.ofPerSymbol HEnc.perSymbol (HEnc.perSymbol · |>.equations) HEnc.laws

/-! ## The tally and a sum, two theories -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_tally_parts.spthy"
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.normalized,
    Tamalean.Examples.HEncMonoid.HEnc.normalized]

namespace SumTallyParts

/-- The sum's theory and the tally's, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .hdec := by decide
example : registrySlices.order.isSome := rfl

/- The sum's table is a test theory's code, which no library precompiles, so the search runs it
interpreted, which the check of the test library refuses (`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false in
theorem tally_executable : Lemmas.tally_executable := by
  certify

end SumTallyParts

/-! ## A sum next to xor -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_xor_union.spthy"
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.normalized]

namespace SumXorUnion

/-- xor's theory and the sum's, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .xor ∧ registryPart1 .zero := by
  decide
example : registrySlices.order.isSome := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end SumXorUnion

/-! ## A sum next to an additive homomorphism, two theories -/

open Tamalean.Test.Theories.AddHom (perSymbol laws Symbols) in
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
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.normalized,
    Tamalean.Test.Theories.AddHom.normalized]

namespace SumHomParts

/-- The sum's theory, and the homomorphism's exempt one, which has no order closure. -/
example : registryPart0 .msum ∧ registryPart0 .tag ∧ registryPart1 .henc ∧ registryPart1 .hadd ∧
    registryPart1 .hzero ∧ registryPart1 .padd ∧ registryPart1 .pneg ∧ registryPart1 .pzero := by
  decide
example : registrySlices.order = none := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end SumHomParts

/-! ## Homomorphic encryption over groups next to xor -/

open Tamalean.Test.Theories.HEncGroup (perSymbol eqsWithoutAC laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol eqsWithoutAC laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_xor_union.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.normalized]

namespace HEncXorUnion

/-- xor's theory, and decryption over the slices below it, each with its order closure. -/
example : registryPart0 .xor ∧ registryPart1 .hdec ∧ registryOver1Base.tests.inT .hdec = false ∧
    registryOver1Base.tests.inT .padd = true := by decide
example : registrySlices.order.isSome = true := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncXorUnion

/-! ## The ciphertexts' group next to xor -/

open Tamalean.Test.Theories.HEncCipher (perSymbol eqsWithoutAC laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol eqsWithoutAC laws

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_cipher_union.spthy"
  with_theories [Tamalean.Test.Theories.HEncCipher.normalized]

namespace HEncCipherUnion

/-- xor's theory, and the plaintexts' group and the merged group, each with its order closure. -/
example : registryPart0 .xor ∧ registryPart1 .henc ∧ registryMerged1Low.tests.inT .padd = true :=
  by decide
example : registrySlices.order.isSome = true := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncCipherUnion

/-! ## Homomorphic encryption over groups and a sum, two theories -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_sum_parts.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.normalized,
    Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.normalized]

namespace HEncSumParts

/-- The sum's theory, and decryption over the slices below it, each with its order closure. -/
example : registryPart0 .msum ∧ registryPart1 .hdec ∧ registryOver1Base.tests.inT .hdec = false ∧
    registryOver1Base.tests.inT .padd = true := by decide
example : registrySlices.order.isSome = true := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncSumParts

/-! ## A theory with a table that passes no check, next to xor and a sum -/

open Tamalean.Test.Theories.RootFn.Pair (perSymbol laws Symbols) in
instance : PerSymbolTheory Symbols :=
  PerSymbolTheory.ofPerSymbol perSymbol (fun _ => []) laws

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `wrap`, `box`
passes none of the kernel's checks (non-cancelling, cancelling, group, extracting): its entries at
`wrap` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its
layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the
first argument of a commutative symbol (`Slice.deductionCriteria`); the other theories keep their
slices.
-/
#guard_msgs (whitespace := lax) in
tamarin_theory_file "../Spthy/spthy/root_fn_union.spthy"
  with_theories [Tamalean.Test.Theories.RootFn.Pair.normalized,
    Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.normalized]

namespace RootFnUnion

/-- The sum's theory and xor's, and the exempt one of `wrap` and `box`, which has no order
closure. -/
example : registryPart0 .msum ∧ registryPart1 .xor ∧ registryPart2 .wrap ∧ registryPart2 .box := by
  decide
example : registrySlices.order = none := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end RootFnUnion

end Tamalean.Test.Redundancy.TheoryUnion
