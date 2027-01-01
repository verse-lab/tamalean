module

public import Tamalean
public import Tamalean.Examples.HEncMonoid.Laws
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.HEncMonoid.Laws

/-!
# The model over homomorphic encryption

`henc_tally.spthy` declares the seven symbols as free functions.  `with_theories [HEnc.theory]`
makes them the theory's: the reader puts the theory among the model's theories, and the frontend
emits for it what it emits for a builtin (the registry, its carrier, the sources and the bridges),
and, since its table's theory at `hdec` extracts, which is decided once here (`TableParts`), the
built-in redundancy criteria.
The file's lemmas are statements of that model (`HEncTally.Lemmas`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

open Tamalean.Metatheory in
/-- The theory with its normalizer described per symbol (`HEnc.perSymbol`) and the laws the
frontend reads, derived from `HEnc.laws`. -/
instance HEnc.normalized : Theories.NormalizedEquationalTheory HEnc.Symbols :=
  .ofSymbolNormalizer HEnc.laws

open Tamalean.Metatheory HEnc in
/-- **The theory's table parts, decided once**: the table is one theory, whose rule at `hdec`
extracts. -/
instance HEnc.tableParts : Theories.TableParts HEnc.theory where
  parts := [⟨[henc.sym, hdec.sym, pk.sym, hadd.sym, hunit.sym, padd.sym, pzero.sym],
    some (.extracting hdec.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

tamarin_theory_file "henc_tally.spthy" with_theories [HEnc.theory]

open Tamalean.Engine in
/-- At the model's signature, the table is the one read off the theory's equations, which are all
of a recognized shape. -/
example :
    let S := HEncTally.theorySymbols
    let R := SymbolNormalizer.ofEquations [S.henc, S.hdec, S.pk, S.hadd, S.hunit, S.padd, S.pzero]
      S.distinct (EquationalTheory.equations S)
    R.table.entries = (HEnc.perSymbol HEncTally.theorySymbols).entries ∧ R.unrecognized = [] :=
  ⟨rfl, rfl⟩

end Tamalean.Examples.HEncMonoid
