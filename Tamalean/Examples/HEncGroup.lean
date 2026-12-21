module

public import Tamalean.Examples.HEncGroup.Model
public import Tamalean.Examples.HEncGroup.Proofs

/-!
# The homomorphic tally over the builtin `additive-homomorphic-encryption`

The tally of `Tamalean/Examples/HEncMonoid` over the builtin, whose plaintexts and ciphertexts form
abelian groups: the model the reader reads from `henc_group_tally.spthy` (`Model.lean`), and the
file's lemmas (`Proofs.lean`), among them the attack in which the attacker cancels a cast vote.
-/
