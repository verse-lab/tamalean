module

public import Tamalean.Engine.Theory.ExpRingNormalize
public import Tamalean.Metatheory.Theories.ExpRing.NormalForm
public import Tamalean.Metatheory.Theories.ExpRing.Steps
public import Tamalean.Metatheory.Theories.ExpRing.NormalizeSpec
public import Tamalean.Metatheory.Theories.ExpRing.RingLaws
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Metatheory.Theories.ExpRing.ZMod

public section
