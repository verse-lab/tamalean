module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Examples.DH.Model
public import Tamalean.Examples.Native.WireGuard.Model
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# The frontend's nesting fact

The frontend decides, for every model with ground equations it reads, whether a ground rule's
argument patterns put a symbol with a table of its own below the root
(`GroundRules.nestsTabled`), and emits the kernel's value (`registry_nestsTabled`).  Where it is
`false`, the ground heads' tables avoid every such symbol (`GroundHeads.argsAvoid_of_not_nests`);
where it is `true`, the model keeps the narrowed residual case `GroundResidual.split`.  The checks
are the kernel's.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Frontend

namespace Tamalean.Test.Search.SplitNesting

/-- **`dh.spthy` nests no symbol with a table**: `verify(sign(m, k), m, pk(k))` has `sign` and `pk`
below its root, which have none. -/
example : Tamalean.Examples.DH.Dh.groundRules.nestsTabled Tamalean.Examples.DH.Dh.registry.theory =
    false :=
  Tamalean.Examples.DH.Dh.registry_nestsTabled

/-- **WireGuard nests no symbol with a table either.** -/
example : Tamalean.Examples.Native.WireGuard.groundRules.nestsTabled
    Tamalean.Examples.Native.WireGuard.registry.theory = false :=
  Tamalean.Examples.Native.WireGuard.registry_nestsTabled

/-! ## Equations that nest

The frontend reads no model whose equations nest: it asks a ground rule's argument patterns to
apply only constructors outside the theory without a rule (`patConstructorList`, checked where the
model's equations are read), so `check(unbox(c, c), d) = true` next to `unbox(box(m, k), k) = ok`
is refused, and so is `exp` below a ground rule's root.  Every model it reads therefore gets the
fact `false`.  Written by hand over `dh.spthy`'s carrier, equations with `exp`, a symbol with a
table, below `verify`'s root nest, and keep the residual case. -/

open Tamalean.Examples.DH.Dh in
/-- `verify(exp(x, y), x, y) = true`, by hand. -/
def nestingRules : GroundRules protocolSig.toGTermSignature where
  rules := [{ head := .verify, args := [.func .exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩,
    .metaVar ⟨1⟩], rhs := .func .true [] }]
  rhs_ground := by decide +kernel
  heads_nodup := by simp
  args_freshFree := by decide +kernel

/-- **`exp` has a table in `dh.spthy`'s carrier, so the hand-written equations nest.** -/
example : nestingRules.nestsTabled Tamalean.Examples.DH.Dh.registry.theory = true := by
  decide +kernel

end Tamalean.Test.Search.SplitNesting
