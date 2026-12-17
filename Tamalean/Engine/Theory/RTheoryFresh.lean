module

import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec

/-!
# Freshness of rewrite carriers: the syntactic test

`Equations.noFreshCollapse`: no equation of a theory has a side that can evaluate to a fresh atom
(`GTermPattern.neverFresh`), and the empty destructor rules
(`DestructorRules.empty`).  The proofs about these definitions are in `RTheoryFreshSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Engine
open Tamalean.Engine.Normalization

/-! ## Part 2 — deriving the hypothesis from a decidable syntactic test

The normalizer is only constrained by its certificate, so nothing can be read off
`R.top` directly.  But `SoundNormalizer.stays_equal` gives `t ≈_E norm nm t`, and
`GTerm.IsFresh` is an **invariant of `EquationalEq E`** as soon as no equation of `E` can
equate a fresh atom with anything: the congruence rule only ever relates two
`func`-headed terms, and the equation rule relates two instances that are, by the test,
never fresh.  So the test is on the equations alone. -/

/-- **The syntactic test on one side of an equation**: a pattern that can never evaluate
to a fresh atom.  A bare metavariable can (`x := ~n`), a fresh name is one, and a public
name and an application never are. -/
def GTermPattern.neverFresh {TSig : GTermSignature} : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ => false
  | .const _ | .func _ _ => true

end Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine Tamalean.Engine.Normalization
open Tamalean.Engine.Normalization
variable {TSig : GTermSignature}

/-- **The decidable condition**: no equation of the theory has a side that can be a fresh
atom.  (`Equations` is a `List`, so this computes; `by decide`/`by rfl` discharges it for
any concrete rule set.) -/
def Equations.noFreshCollapse (E : Equations TSig) : Bool :=
  E.all fun e => e.1.neverFresh && e.2.neverFresh

end Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

/-! ### The case the migration is for: AC builtins and no user equations

A frontend model's theory is `R.withDestructors D` — the builtin's rules together with the
model's own destructor equations.  The test is `List.all`, so it splits over the two, and a
model that declares **no equations of its own** over an AC builtin passes by `rfl`. -/

section NoUserEquations

variable {TSig : GTermSignature}

/-- No destructor rules: the model declares no equations of its own. -/
@[instance_reducible] def DestructorRules.empty (TSig : GTermSignature) : DestructorRules TSig where
  rules := []
  rhs_admitted := by simp
  heads_nodup := List.Pairwise.nil
  args_freshFree := by simp

end NoUserEquations

end Tamalean.Engine

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (neverFresh)
end Tamalean.Spec.GTerm
