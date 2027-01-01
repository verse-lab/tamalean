module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# The tally over the builtin `additive-homomorphic-encryption`

`henc_group_tally.spthy` is the tally of `Tamalean/Examples/HEncMonoid/` over the builtin, whose
plaintexts and ciphertexts form abelian groups (`pneg`, `hneg`), with `hpk` for `pk`.  The
frontend gives the model the builtin's carrier, the built-in redundancy criteria from its table's
slices, the sources of the exposure analysis and the bridge from the textbook attacker.  The
file's lemmas are statements of that model (`HEncGroupTally.Lemmas`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.HEncGroup

tamarin_theory_file "henc_group_tally.spthy"

end Tamalean.Examples.HEncGroup
