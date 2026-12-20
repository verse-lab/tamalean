module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Metatheory.Theories.DHModule.NormalForm
public import Tamalean.Metatheory.Theories.DHModule.Steps
public import Tamalean.Metatheory.Theories.DHModule.NormalizeSpec
public import Tamalean.Metatheory.Theories.DHModule.RTheory
public import Tamalean.Metatheory.Theories.DHModule.Theory
public import Tamalean.Metatheory.Theories.DHModule.Atoms
public import Tamalean.Metatheory.Theories.DHModule.Construction
public import Tamalean.Metatheory.Theories.DHModule.Deduction
public import Tamalean.Metatheory.Theories.DHModule.Group
public import Tamalean.Metatheory.Theories.DHModule.Mode
public import Tamalean.Metatheory.Theories.DHModule.ModeKept
public import Tamalean.Metatheory.Theories.DHModule.ClosureNeg
public import Tamalean.Metatheory.Theories.DHModule.ClosureAdd
public import Tamalean.Metatheory.Theories.DHModule.OrderFresh
public import Tamalean.Metatheory.Theories.DHModule.ClosureMult
public import Tamalean.Metatheory.Theories.DHModule.ClosureExp
public import Tamalean.Metatheory.Theories.DHModule.OrderKept
-- Privately: it brings Mathlib's `MvPolynomial` notation, and among it the token `~r`, which would
-- break a fresh name `~r…` in the embedded Tamarin syntax of every model (see the module).
import Tamalean.Metatheory.Theories.DHModule.ZMod
-- The carrier's law of the swap of stuck terms, in the bridge from the textbook attacker, which
-- the frontend's code names; it imports the law's proof (`Swap`) privately, for the same reason.
public import Tamalean.Metatheory.Theories.DHModule.SwapLaw

public section
