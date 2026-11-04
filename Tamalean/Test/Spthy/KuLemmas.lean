module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# A lemma on `KU` read from a file: stated as Tamarin reads it

The reader states a lemma that mentions `KU` over the registry's non-redundant traces
(`ModuloTheory.HoldsNonRedundant registry φ`), which is what it means in Tamarin, and every other
lemma against the full attacker over every trace.  `spthy/ku_sources.spthy` is a model over
Diffie–Hellman with a sources lemma in the shape of one conjunct of the sources lemma of
Tamigloo's WireGuard model: `Resp` receives `format(t, X)`, and the lemma says that it is the
message `Init` sent, or that the attacker knew `t` and `X` before.  Tamarin 1.12.0 verifies it
(8 steps).  `certify` proves it from the reader's statement.
-/

@[expose] public section

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/ku_sources.spthy"

namespace KuSources

open Tamalean.Core

/-- The formula of `sources`. -/
abbrev sourcesFormula : TraceFormula protocolSig :=
  tamarinFormula All x1 x2 #i. InFormat(format(x1, x2)) @ #i ==>
    (Ex #j. OutFormat(format(x1, x2)) @ #j) |
    ((Ex #k. KU(x1) @ #k & #k < #i) & (Ex #k. KU(x2) @ #k & #k < #i))

/-- The reader states it over the registry's non-redundant traces. -/
example : Lemmas.sources = ModuloTheory.HoldsNonRedundant registry sourcesFormula := rfl

/-- **`certify` proves the lemma as the reader states it.** -/
theorem sources : Lemmas.sources := by
  certify

/--
info: 'Tamalean.Test.Spthy.KuSources.sources' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sources

end KuSources

end Tamalean.Test.Spthy
