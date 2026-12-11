module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Theories.DHModule.NormalForm
public import Tamalean.Theories.DHModule.Steps
public import Tamalean.Theories.DHModule.NormalizeSpec
public import Tamalean.Theories.DHModule.RTheory
public import Tamalean.Theories.DHModule.Theory
public import Tamalean.Theories.DHModule.Atoms
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Theories.DHModule.ZMod
-- Privately, for the same reason: the module's law for the swap of stuck terms, in the bridge from
-- the textbook attacker.
import Tamalean.Theories.DHModule.Swap

public section
