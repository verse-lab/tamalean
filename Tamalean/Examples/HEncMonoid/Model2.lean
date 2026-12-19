module

public import Tamalean.Examples.HEncMonoid.Model
meta import Tamalean.Examples.HEncMonoid.Model

/-!
# The model of `henc_tally2.spthy`

`henc_tally.spthy` with a tally that publishes the sum it decrypts, read with the same theory
(`HEnc.normalized`).  The file's lemmas are statements of that model (`HEncTally2.Lemmas`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncMonoid

tamarin_theory_file "henc_tally2.spthy" with_theories [HEnc.normalized]

end Tamalean.Examples.HEncMonoid
