module

public import Tamalean.Examples.HEncMonoid.Normalize
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Extracting

/-!
# The laws of homomorphic encryption's normalizer

The table is made of the builder's primitives only, so its laws are
`LawfulSymbolNormalizer.ofShapes` (`symbol_normalizer_laws`): the theory's equations are AC for
`padd` and `hadd` and the four the table stands for, and each primitive's facts are memberships in
the table.  The table passes the check that `hdec`'s rule extracts (`extractingB_perSymbol`),
which gives a model over the theory the built-in redundancy criteria.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Examples.HEncMonoid.HEnc

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature} (S : Symbols TSig)

/-- **The normalizer's laws**, from which `NormalizedEquationalTheory.ofSymbolNormalizer` derives
the rest. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [rules, perSymbol]

/-- **Decryption extracts, and the other entries cancel at most to an argument**: the table
passes `extractingB`, for any symbols.  `hdec(henc(x, pk(y)), y) ⇒ x` at the kept `henc`, and
`hadd`'s merge into `henc` is linear in the plaintext, which the rule extracts. -/
theorem extractingB_perSymbol : extractingB (perSymbol S) S.hdec = true := by
  have hd := S.distinct
  have ha := S.arities
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.map_cons,
    List.map_nil, List.cons.injEq] at hd ha
  simp [extractingB, extractRule, extractParts, SymbolNormalizer.lookup, perSymbol, sideOkB,
    entryOkB, keptAt, linearAt, hd, ha, eq_comm]

end Tamalean.Examples.HEncMonoid.HEnc
