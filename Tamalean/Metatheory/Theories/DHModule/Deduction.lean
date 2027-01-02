module

public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.NormalForm.Deduction

/-!
# The built-in redundancy criteria over the module

A model over `diffie-hellman-additive` gets the built-in criteria with Tamarin's normal-form tests
(`NormalForm.deduction`), where `add`, `mult`, `exp` and `gmult` do not follow themselves (two
deconstructions in a row at one of them are one, with the product or sum of their keys), `neg`
follows neither `add` nor itself, `mult` does not follow `add`, and `exp` does not follow `gmult`
(`notFollows`).  Each pair is a normal-form condition of normal deduction, proved once for the
module by the closures.  The requirements are the generic ones (`NormalForm.Requirements`), and so
are the closures at `add` and `neg`, an abelian group's (`NormalForm/GroupSum.lean`), and at
`mult`, a commutative ring's (`NormalForm/RingProduct.lean`).  What is about the module is the
closures at `exp` and `gmult` (`ClosureExp.lean`), the carrier facts, and the carrier's
construction laws (`Construction.lean`), from which the module enables the criteria
(`DHModule.criteria`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Engine.Theories.DHModule

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The pairs at which a deconstruction at the first argument does not follow another: each of
`add`, `mult`, `exp` and `gmult` after itself, `neg` after `add` and after itself, `mult` after
`add`, and `exp` after `gmult`.  Where `d_add_0` concludes `KD(y + k)`, `-(y + k)` is `-y + -k` and
`(y + k)·m` is `y·m + k·m`; where `d_neg_0` concludes `KD(-y)`, `-(-y)` is `y`, which the run knows
(the closures of a sum and of a product, `NormalForm.Local.sumCloses` and `prodCloses`).  Where
`d_gmult_0` concludes `KD(y·k)`, `(y·k)^z` is `y^z · k^z` (the closure of a product of powers,
`prodPowCloses`).  Tamarin has the same kind of pair across symbols: `demap` does not follow
`dpmult` (`forbiddenEdge`, `Theory/Constraint/Solver/Goals.hs`). -/
def notFollows (S : Symbols Sig.toGTermSignature) : List (Sig.FunSym × Sig.FunSym) :=
  TheoryDeduction.notItself [S.add, S.mult, S.exp, S.gmult] ++
    [(S.add, S.neg), (S.neg, S.neg), (S.add, S.mult), (S.gmult, S.exp)]

/-- **Where the pairs that do not follow start**, by the symbol they end at: what the closures of
the group, of the ring and of the module need of them. -/
theorem notFollows_start (S : Symbols Sig.toGTermSignature) :
    ∀ p ∈ notFollows S,
      ((p.2 = S.add → p.1 = S.add) ∧ (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg)) ∧
      (p.2 = S.mult → p.1 = S.mult ∨ p.1 = S.add) ∧
      (p.2 = S.exp → p.1 = S.exp ∨ p.1 = S.gmult) ∧ (p.2 = S.gmult → p.1 = S.gmult) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [(TheoryDeduction.mem_notItself.mp hp).2]
    tauto
  · have hd := S.distinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> tauto

/-- **What the criteria need of a registry over the module**: the generic requirements, with
`notFollows`. -/
abbrev DeductionRequirements (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type :=
  NormalForm.Requirements registry (notFollows S)

/-- **What the closures read of a registry over the module**: its symbols, the registry's shape
and normal construction's check at them, with `notFollows`. -/
abbrev DeductionLocal (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (S : Symbols Sig.toGTermSignature) : Type :=
  NormalForm.Local registry (notFollows S)

end Tamalean.Metatheory.Theories.DHModule
