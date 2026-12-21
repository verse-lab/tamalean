module

public import Tamalean
public import Tamalean.Test.Theories.PerSymbolNonCancelling
public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Test.Theories.AddHom
meta import Tamalean
meta import Tamalean.Test.Theories.PerSymbolNonCancelling
meta import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Test.Theories.AddHom

/-!
# Criteria over theories united as one table

Models over theories whose normalizers are tables (`PerSymbolTheory`), which the frontend
unites as one table (`PerSymbolTheory.Union`), checked once by the kernel, and whose theories it
gives their slices one by one.  Each model lists each theory as a theory of its own, so its lemmas
read the theories, not their union:

* **the homomorphic tally and a sum, as two theories** (`sum_tally_parts.spthy`,
  `with_theories [MSum.theory, HEnc.theory]`): the sum's non-cancelling slice and the
  tally's extracting slice at `hdec`;
* **a sum next to xor** (`sum_xor_union.spthy`, `builtins: xor` and `with_theories
  [MSum.theory]`): the sum's non-cancelling slice and xor's cancelling one, from xor's table
  (`Xor.normalized`);
* **a sum next to an additive homomorphism, as two theories** (`sum_hom_parts.spthy`,
  `with_theories [MSum.theory, AddHom.theory]`): the homomorphism passes no check, so it
  gets the exempt slice, with an info that says why, and the sum keeps its slice.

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
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.theory,
    Tamalean.Examples.HEncMonoid.HEnc.theory]

namespace SumTallyParts

/-- The sum's theory and the tally's, each with its order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.hdec := by decide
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
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.theory]

namespace SumXorUnion

/-- xor's theory and the sum's, each with its order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.xor ∧
    registryPart1 Fun.zero := by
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
  with_theories [Tamalean.Test.Theories.PerSymbolNonCancelling.MSum.theory,
    Tamalean.Test.Theories.AddHom.theory]

namespace SumHomParts

/-- The sum's theory, and the homomorphism's exempt one, which has no order closure. -/
example : registryPart0 Fun.msum ∧ registryPart0 Fun.tag ∧ registryPart1 Fun.henc ∧
    registryPart1 Fun.hadd ∧ registryPart1 Fun.hzero ∧ registryPart1 Fun.padd ∧
    registryPart1 Fun.pneg ∧ registryPart1 Fun.pzero := by
  decide
example : registrySlices.order = none := rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end SumHomParts

end Tamalean.Test.Redundancy.TheoryUnion
