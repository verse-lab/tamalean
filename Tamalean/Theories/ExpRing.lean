module

public import Tamalean.Engine.Theory.ExpRingNormalize
public import Tamalean.Theories.ExpRing.NormalForm
public import Tamalean.Theories.ExpRing.Steps
public import Tamalean.Theories.ExpRing.NormalizeSpec
public import Tamalean.Theories.ExpRing.RingLaws
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Theories.ExpRing.ZMod

public section
