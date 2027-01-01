module

public import Tamalean.Metatheory.Theory.DestructorLayerSound
public import Tamalean.Metatheory.Theories.Xor.NormalizeSpec
public import Mathlib.Data.Finset.Basic

/-!
# xor is composable

`rtheory xr zr` satisfies the destructor layer's `Composable` obligations, by its table
(`SymbolNormalizer.composable`), so `builtins: xor` combines with a model's own
destructor equations.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.Xor
open Tamalean.Engine.Theories Tamalean.Engine.Theories.Xor

open Tamalean.Engine.Theories.Xor
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Spine Tamalean.Engine.Spine

variable {TSig : GTermSignature} (xr zr : TSig.FunSym)

/-- **xor is composable.** -/
theorem rtheory_composable : (rtheory xr zr).Composable :=
  SymbolNormalizer.composable (laws xr zr)

end Tamalean.Metatheory.Theories.Xor
