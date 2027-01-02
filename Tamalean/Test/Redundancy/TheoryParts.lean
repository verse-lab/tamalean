module

public import Tamalean
public import Tamalean.Test.Theories.SumTally
public import Tamalean.Test.Theories.SumXor
public import Tamalean.Test.Theories.SumGroup
public import Tamalean.Test.Theories.SumHom
public import Tamalean.Test.Theories.HEncGroup
public import Tamalean.Test.Theories.HEncCipher
public import Tamalean.Test.Theories.DHModuleXor
meta import Tamalean
meta import Tamalean.Test.Theories.SumTally
meta import Tamalean.Test.Theories.SumXor
meta import Tamalean.Test.Theories.SumGroup
meta import Tamalean.Test.Theories.SumHom
meta import Tamalean.Test.Theories.HEncGroup
meta import Tamalean.Test.Theories.HEncCipher
meta import Tamalean.Test.Theories.DHModuleXor

/-!
# Criteria per theory of a table

Models over a theory whose normalizer is a union of tables, read as a table, which states the
table's parts once (`TableParts`).  The frontend gives each part the slice of the check it passes,
for the model:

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
* **homomorphic encryption next to xor** (`HEncXor`): one table of both, with the encryption's
  slices built by hand, since the frontend gives a group whose atoms merge its slices only where it
  is the whole table.

Where each slice has an order closure, their union gives the model the full set of built-in
criteria; with the exempt slice, those up to the commutative criterion.  `certify` proves the
tally's lemmas, the exempt model's exists-trace lemma, and the exists-trace lemmas over
homomorphic encryption, one of which decrypts, over the traces they keep.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Redundancy.TheoryParts

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories

/-- The symbols of the `k`th of the table parts `ps`. -/
def partSel {TSig : GTermSignature} (ps : List (SymbolNormalizer.TablePart TSig)) (k : Nat)
    (f : TSig.FunSym) : Bool :=
  (ps.getD k ⟨[], none⟩).sel f

/-- The kernel computes the kinds the theory `T` states from its table's shape
(`SymbolNormalizer.parts`). -/
abbrev KindsFromShape (T : Theory) {Symbols : GTermSignature → Type}
    [NormalizedEquationalTheory Symbols] [TheoryImpl T Symbols] [TableParts T] : Prop :=
  (SymbolNormalizer.parts (NormalizedEquationalTheory.table
      (TheoryImpl.symbolsIn (T := T) (TableParts.self T.decls)))).map (·.kind) =
    (TableParts.parts (T := T)).map (·.kind)

/-! ## The tally next to a sum -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_tally_parts.spthy"
  with_theories [Tamalean.Test.Theories.SumTally.theory]

namespace SumTallyParts

/-- The symbols of the model's `k`th table part. -/
abbrev part := partSel registryTableParts.parts

/-- The sum's theory and the tally's, each with its order closure. -/
example : part 0 Fun.msum ∧ part 0 Fun.tag ∧ part 1 Fun.hdec := by decide
example : registrySlices.order.isSome := rfl

/-- `d_msum_0` at a fresh name. -/
def dmsum : GStep protocolSig :=
  ⟨AttackerRules.kdTheory protocolSig Fun.msum 0 (by decide), fun _ => .fresh 0, registry.theory⟩

/-- **The sum keeps its restriction next to the tally**: no deconstruction at the sum. -/
example : ¬ normalDeduction registrySlices.tests [dmsum] := by
  intro h
  have := (h.1 dmsum (by simp)).2 Fun.msum 0 (by decide) (by decide) rfl
  exact absurd this (by decide +kernel)

/-- The search reads the table of a list of theories as data, so it runs compiled. -/
theorem tally_executable : Lemmas.tally_executable := by
  certify

/- The criteria read a part of the table by functions no library precompiles
(`SymbolNormalizer.restrict`), which the check of the test library refuses
(`tamalean.searchCompiled`). -/
set_option tamalean.searchCompiled false in
theorem tally_integrity : Lemmas.tally_integrity := by
  certify

end SumTallyParts

/-! ## xor next to a sum -/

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

/-- The symbols of the model's `k`th table part. -/
abbrev part := partSel registryTableParts.parts

/-- The sum's theory and xor's, each with its order closure. -/
example : part 0 Fun.msum ∧ part 0 Fun.tag ∧ part 1 Fun.xx ∧
    part 1 Fun.zz := by
  decide
example : registrySlices.order.isSome := rfl

/-- A normal application at xor's `xx` is its own normal form up to the arrangement of its
summands. -/
example : registrySlices.irreducibleACAt = [Fun.xx] := rfl

end SumXor

/-! ## A group next to a sum -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/sum_group.spthy"
  with_theories [Tamalean.Test.Theories.SumGroup.theory]

namespace SumGroup

/-- The symbols of the model's `k`th table part. -/
abbrev part := partSel registryTableParts.parts

/-- The sum's theory and the group's, each with its order closure. -/
example : part 0 Fun.msum ∧ part 0 Fun.tag ∧ part 1 Fun.gm ∧
    part 1 Fun.gi ∧ part 1 Fun.gu := by
  decide
example : registrySlices.order.isSome := rfl

/-- A normal application at the group's inverse `gi` is its own normal form. -/
example : registrySlices.irreducibleAt = [Fun.gi] := rfl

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

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `henc`,
`hadd`, `hzero`, `padd`, `pneg`, `pzero` passes none of the kernel's checks (non-cancelling,
cancelling, group, ring action, extracting): its entries at `hadd`, `padd`, `pneg` cancel beyond
an argument, it is not xor's cancelling entry nor a group without a merge, and none of its rules
extracts an argument.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the
model's criteria stop at deconstruction at the first argument of a commutative symbol
(`Slice.deductionCriteria`); the other theories keep their slices.
-/
#guard_msgs (whitespace := lax) in
tamarin_theory_file "../Spthy/spthy/sum_hom_parts.spthy"
  with_theories [Tamalean.Test.Theories.SumHom.theory]

namespace SumHomParts

/-- The symbols of the model's `k`th table part. -/
abbrev part := partSel registryTableParts.parts

/-- The sum's theory, and the homomorphism's exempt one, which has no order closure. -/
example : part 0 Fun.msum ∧ part 0 Fun.tag ∧ part 1 Fun.henc ∧
    part 1 Fun.hadd ∧ part 1 Fun.hzero ∧ part 1 Fun.padd ∧
    part 1 Fun.pneg ∧ part 1 Fun.pzero := by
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

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_group_whole.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.theory]

namespace HEncGroupWhole

/-- One theory whose rule at `hdec` extracts over its groups, with an order closure. -/
example : registrySlices.order.isSome = true := rfl

/-- Decryption sits over the slices below it. -/
example : (registryTableParts.parts.headD ⟨[], none⟩).kind = some (.merged Fun.hadd Fun.hneg
      Fun.hzero Fun.henc Fun.padd Fun.pneg Fun.pzero 2 0 (some Fun.hdec)) ∧
    registrySlices.tests.inT Fun.hdec = true :=
  ⟨rfl, rfl⟩

/-- The builtin's table gets the kind it states, with decryption over it, from its shape. -/
example : KindsFromShape Spec.Theories.AdditiveHomomorphicEncryption.theory := by kernel_rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncGroupWhole

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_tally_group.spthy"
  with_theories [Tamalean.Test.Theories.HEncGroup.theory]

namespace HEncTallyGroup

example : registrySlices.order.isSome = true := rfl

set_option tamalean.searchCompiled false in
/-- A tally that decrypts what it receives. -/
theorem tallied : Lemmas.tallied := by
  certify

end HEncTallyGroup

/-! ## The ciphertexts' group alone, one theory -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/henc_cipher_whole.spthy"
  with_theories [Tamalean.Test.Theories.HEncCipher.theory]

namespace HEncCipherWhole

/-- One theory: the plaintexts' group and the merged group, with an order closure. -/
example : registrySlices.order.isSome = true := rfl
example : (registryTableParts.parts.headD ⟨[], none⟩).kind = some (.merged Fun.hadd Fun.hneg
      Fun.hzero Fun.henc Fun.padd Fun.pneg Fun.pzero 2 0 none) ∧
    registrySlices.tests.inT Fun.henc = true :=
  ⟨rfl, rfl⟩

/-- The table gets the kind it states, with no rule over it, from its shape. -/
example : KindsFromShape Tamalean.Test.Theories.HEncCipher.theory := by kernel_rfl

set_option tamalean.searchCompiled false in
theorem sent_executable : Lemmas.sent_executable := by
  certify

end HEncCipherWhole

/-! ## Homomorphic encryption next to xor -/

namespace HEncXor

open Spec.Theories Engine.Theories AdditiveHomomorphicEncryption
open Spec.Theories.Xor (xor zero)

abbrev both : List Theory := [Xor.theory, AdditiveHomomorphicEncryption.theory]

/-- Xor and the encryption, as one theory. -/
def theory : Theory := ⟨Model.decls both, (Interpretation.embed both .none).equations, []⟩

/-- Their symbols. -/
structure Both (TSig : GTermSignature) extends Symbols TSig where
  x : Xor.Symbols TSig
  new : (x.xor :: x.zero :: (perSymbol toSymbols).entries.map (·.1)).Nodup

instance : EquationalTheory Both where
  equations S := EquationalTheory.equations S.x ++ EquationalTheory.equations S.toSymbols

instance : TheoryImpl theory Both where
  symbolsIn ι :=
    { TheoryImpl.symbolsIn (T := AdditiveHomomorphicEncryption.theory)
        (ι.comp (Theory.embed (theories := both) .none (by simp))) with
      x := ⟨ι.fn xor.sym, ι.fn zero.sym, by simp only [List.map, ι.fn_arity]; rfl⟩
      new := ι.nodup_map (l := [xor.sym, zero.sym, henc.sym, hdec.sym, hpk.sym, hadd.sym,
        hneg.sym, hzero.sym, padd.sym, pneg.sym, pzero.sym]) (by decide) }
  equations_symbolsIn _ _ _ := .rfl

instance : NormalizedEquationalTheory Both :=
  .ofSymbolNormalizer (P := fun S => ⟨(S.x.xor, .ac S.x.zero (some .cancel)) ::
      (S.x.zero, .kept) :: (perSymbol S.toSymbols).entries, S.new⟩)
    (rules := fun S => Xor.eqsWithoutAC S.x ++ eqsWithoutAC S.toSymbols) fun S => by
      symbol_normalizer_laws [perSymbol, eqsWithoutAC, decRules, Xor.eqsWithoutAC]

/-- states no table parts -/
#guard_msgs (substring := true) in
tamarin_theory Masked with_theories [theory]
rule Send: [Fr(~m), Fr(~k)] --> [Out(xor(~m, henc(~m, hpk(~k))))]
end

open Masked

def over : OverTheory theory registry theorySymbols :=
  ⟨interpretation.map (T := theory) (by simp [theories]), by kernel_rfl, destructors, _, rfl,
    registryNormalConstruction, .ofSplit registry_split⟩

open Fun in
/-- **The encryption's slices next to xor**: its groups, its public key and decryption. -/
def slice : Slice registry [] :=
  (TableCriteria.mergeSlice over [] ⟨hadd, hneg, hzero, henc, padd, pneg, pzero, 2, 0, some hdec,
    [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero]⟩
    (by decide +kernel) (by decide +kernel)).1

/-- **The other constructors stay off the table's symbols, but not off the encryption's alone**:
`hadd(~0, ~1) ⊕ zero` is `hadd(~0, ~1)`. -/
example : TableCriteria.rootsB over (TableCriteria.inTable (S := theorySymbols)) = true ∧
    TableCriteria.rootsB over slice.tests.inT = false ∧
    ¬ registry.theory.OffLayerRoots slice.tests.inT :=
  ⟨by decide +kernel, by decide +kernel, fun h => absurd (h Fun.xor rfl (by decide +kernel)
    [.func Fun.hadd [.fresh 0, .fresh 1], .func Fun.zero []]).1 (by decide +kernel)⟩

end HEncXor

/-! ## Additive Diffie–Hellman next to xor -/

#guard_msgs in
tamarin_theory_file "../Spthy/spthy/dh_module_xor.spthy"
  with_theories [Tamalean.Test.Theories.DHModuleXor.theory]

namespace DHModuleXor

/-- The symbols of the model's `k`th table part. -/
abbrev part := partSel registryTableParts.parts

/-- Additive Diffie–Hellman's slice and xor's, each with its order closure, in one model. -/
example : part 0 Fun.gmult ∧ part 0 Fun.add ∧ part 1 Fun.xx ∧ part 1 Fun.zz := by decide
example : registrySlices.order.isSome := rfl
example : HasRedundancyCriteria registry := inferInstance

theorem padded : Lemmas.padded := by
  certify

end DHModuleXor

end Tamalean.Test.Redundancy.TheoryParts
