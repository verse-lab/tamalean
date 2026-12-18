module

public import Tamalean.Examples.HEncMonoid.Laws
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.HEncMonoid.Laws

/-!
# The model over homomorphic encryption

`henc_tally.spthy` declares the seven symbols as free functions.  `with_theories [HEnc.normalized]`
makes them the theory's: the reader puts the theory among the model's builtins, and the frontend
emits for it what it emits for a builtin (the registry, its carrier, the sources and the bridges).
The file's lemmas are statements of that model (`HEncTally.Lemmas`).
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

tamarin_theory_file "henc_tally.spthy" with_theories [HEnc.normalized]

end Tamalean.Examples.HEncMonoid
