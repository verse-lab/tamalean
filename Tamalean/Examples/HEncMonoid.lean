module

public import Tamalean.Examples.HEncMonoid.Theory
public import Tamalean.Examples.HEncMonoid.Normalize
public import Tamalean.Examples.HEncMonoid.Laws
public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Examples.HEncMonoid.NoCancellation
public import Tamalean.Examples.HEncMonoid.Proofs

/-!
# A user-defined theory: additively homomorphic encryption

A theory supplied with a model rather than by Tamalean (its value in the specification,
`Theory.lean`): its normalizer, described per symbol (`Normalize.lean`), the facts per symbol from
which the engine's laws follow (`Laws.lean`), the model the reader reads from `henc_tally.spthy`
with the theory supplied (`Model.lean`), the file's lemmas (`Proofs.lean`), and the fact that no
ballot cancels a vote, which one of them reads (`NoCancellation.lean`).
-/
