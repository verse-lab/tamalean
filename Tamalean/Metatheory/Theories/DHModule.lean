module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Metatheory.Theories.DHModule.NormalForm
public import Tamalean.Metatheory.Theories.DHModule.NormalizeSpec
public import Tamalean.Metatheory.Theories.DHModule.Construction
public import Tamalean.Metatheory.Theories.DHModule.Deduction
public import Tamalean.Metatheory.Theories.DHModule.Group
public import Tamalean.Metatheory.Theories.DHModule.ClosureMult
public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.DHModule.OrderKept
public import Tamalean.Metatheory.Theories.DHModule.Criteria
public import Tamalean.Metatheory.Theories.DHModule.SumRestricted
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Metatheory.Theories.DHModule.ZMod
-- Privately, for the same reason.
import Tamalean.Metatheory.Theories.DHModule.Monomials
import Tamalean.Metatheory.Theories.DHModule.ClosureBuilt
import Tamalean.Metatheory.Theories.DHModule.SumInvariant
import Tamalean.Metatheory.Theories.DHModule.ClosureSum
public import Tamalean.Metatheory.Theories.DHModule.SymbolNormalizer

public section
