module

public import Tamalean.Examples.HEncMonoid.Model
public import Tamalean.Examples.HEncMonoid.Normalize
public import Tamalean.Examples.HEncMonoid.NormalForm
public import Tamalean.Examples.HEncMonoid.Faithful
public import Tamalean.Examples.HEncMonoid.RTheory
public import Tamalean.Examples.HEncMonoid.Laws

/-!
# A user-defined theory: additively homomorphic encryption

A theory supplied with a model rather than by Tamalean, added to the model that the reader reads
from `henc_tally.spthy` (`Model.lean`): its normalizer (`Normalize.lean`), its normal forms
(`NormalForm.lean`), the proof that it decides exactly the theory's equations (`Faithful.lean`),
and the laws the engine and the bridges read (`RTheory.lean`, `Laws.lean`).
-/
