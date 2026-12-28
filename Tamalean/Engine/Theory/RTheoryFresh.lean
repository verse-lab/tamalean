module

import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec

/-!
# Freshness of rewrite carriers: the syntactic test

`Equations.noFreshCollapse`: no equation of a theory has a side that can evaluate to a fresh atom
(`GTermPattern.neverFresh`).  A rewrite theory whose rules pass it has the strong freshness law
(`GTheory.ofRTheory`'s `freshSafe`).  The proofs are in `RTheoryFreshSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Spec

/-- **The syntactic test on one side of an equation**: a pattern that can never evaluate
to a fresh atom.  A bare metavariable can (`x := ~n`), a fresh name is one, and a public
name and an application never are. -/
def GTermPattern.neverFresh {TSig : GTermSignature} : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ => false
  | .const _ | .func _ _ => true

variable {TSig : GTermSignature}

/-- **The decidable condition**: no equation of the theory has a side that can be a fresh
atom.  (`Equations` is a `List`, so this computes; `by decide`/`by rfl` discharges it for
any concrete rule set.) -/
def Equations.noFreshCollapse (E : Equations TSig) : Bool :=
  E.all fun e => e.1.neverFresh && e.2.neverFresh

end Tamalean.Spec

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (neverFresh)
end Tamalean.Spec.GTerm
