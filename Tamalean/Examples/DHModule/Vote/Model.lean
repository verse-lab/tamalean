module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# A Helios-style election over exponential ElGamal, read from its `.spthy` file

`vote.spthy` models an election with two trustees who share the key and two voters, over the
builtin `diffie-hellman-additive`; its comment says what is modelled and how.  A ballot is an
exponential ElGamal ciphertext with a proof that names its election and its voter, the board
has one slot per voter, the tally multiplies the ballots, and the trustees decrypt only the
product, each with its share.

The lemmas are trace properties, against the textbook attacker, over every trace, modulo the
module.  `Lemmas.lean` proves `executable` by the whole election, and `recorded_as_cast` and
`tally_correct` by `certify`.  Open: `ballot_not_copied`, where the search leaves the equation
`'g'^x = 'g'^~r` of a dishonest ballot's proof open, and `vote_secrecy`, whose vote is masked by
the election key as ElGamal's message is.  Ballot privacy is an equivalence property, outside
Tamalean's trace properties.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Examples.DHModule.VoteCase

tamarin_theory_file "vote.spthy"

end Tamalean.Examples.DHModule.VoteCase
