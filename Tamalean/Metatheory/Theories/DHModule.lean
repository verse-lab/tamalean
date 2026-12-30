module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Metatheory.Theories.DHModule.NormalForm
public import Tamalean.Metatheory.Theories.DHModule.NormalizeSpec
public import Tamalean.Metatheory.Theories.DHModule.Construction
public import Tamalean.Metatheory.Theories.DHModule.Deduction
public import Tamalean.Metatheory.Theories.DHModule.Group
public import Tamalean.Metatheory.Theories.DHModule.OrderFresh
public import Tamalean.Metatheory.Theories.DHModule.ClosureMult
public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Metatheory.Theories.DHModule.ZMod
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer

public section
