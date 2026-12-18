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

open Tamalean.Metatheory Tamalean.Engine in
/-- The theory with its normalizer (`HEnc.top_cert`) and the laws the frontend reads. -/
instance HEnc.normalized : Theories.NormalizedEquationalTheory HEnc.Symbols where
  toEquationalTheory := HEnc.theory
  rtheory S := HEnc.rtheory S
  rtheory_equations S := HEnc.rtheory_equations S
  composable S := HEnc.rtheory_composable S
  layerAtomsClosed S := HEnc.rtheory_layerAtomsClosed S
  swapAtEach S := HEnc.rtheory_swapAtEach S

tamarin_theory_file "henc_tally.spthy" with_theories [HEnc.normalized]

end Tamalean.Examples.HEncMonoid
