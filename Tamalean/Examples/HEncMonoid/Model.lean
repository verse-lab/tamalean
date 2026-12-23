module

public import Tamalean.Examples.HEncMonoid.Laws
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.HEncMonoid.Laws

/-!
# The model over homomorphic encryption

`henc_tally.spthy` declares the seven symbols as free functions.  `with_theories [HEnc.normalized]`
makes them the theory's: the reader puts the theory's value (`HEnc.theory`) among the model's
theories, and the frontend emits for it what it emits for a builtin (the registry, its carrier,
the sources and the bridges), and, since `hdec`'s rule extracts (`ExtractingTheory`), the built-in
redundancy criteria.  The file's lemmas are statements of that model (`HEncTally.Lemmas`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

open Tamalean.Metatheory in
/-- The theory with its normalizer described per symbol (`HEnc.perSymbol`) and the laws the
frontend reads, derived from `HEnc.laws`. -/
instance HEnc.normalized : Theories.NormalizedEquationalTheory HEnc.Symbols :=
  Theories.NormalizedEquationalTheory.ofPerSymbol HEnc.perSymbol (HEnc.perSymbol · |>.equations)
    HEnc.laws

open Tamalean.Metatheory in
/-- `hdec`'s rule extracts the plaintext, so a model over the theory gets the built-in criteria. -/
instance : Theories.ExtractingTheory HEnc.Symbols :=
  Theories.ExtractingTheory.ofCheck HEnc.perSymbol (HEnc.perSymbol · |>.equations) HEnc.laws
    (·.hdec) HEnc.extractingB_perSymbol

tamarin_theory_file "henc_tally.spthy" with_theories [HEnc.normalized]

open Tamalean.Engine in
/-- At the model's signature, the table is the one read off the theory's equations, which are all
of a recognized shape. -/
example :
    let R := PerSymbol.ofEquations (EquationalTheory.symbols HEncTally.theorySymbols)
      HEncTally.theorySymbols.distinct (EquationalTheory.equations HEncTally.theorySymbols)
    R.table.entries = (HEnc.perSymbol HEncTally.theorySymbols).entries ∧ R.unrecognized = [] :=
  ⟨rfl, rfl⟩

end Tamalean.Examples.HEncMonoid
