module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# A recorded split whose side changes head is split again

The search records each equation it splits by the variants of its side's head
(`Memo.variantSplit`), so that it does not split it again.  A substitution rewrites the record as
it rewrites the equation, and the bookkeeping writes the sides in normal form, which can change
the side's head: over Diffie–Hellman with signatures, `exp(verify(?2, ?3, ?4), ?1)` is
`verify(?2, ?3, ?4)` once `?1` is `one`, since `exp(b, one)` is `b`.  The record said the path
had split the equation by the table of `exp`; it said nothing of `verify`'s, and it blocked that
split all the same, which the path had never taken.  The bookkeeping now drops a record whose
side's head the substitution changes (`Memo.substitute`, `patHead?`), and the search splits the
equation by `verify`'s table.  Tamarin keeps no record of the splits it made, and splits again
whatever a substitution changed.

The model is `spthy/braces.spthy`, whose carrier has `exp`, `one` and the ground equation
`verify(sign(m, k), m, pk(k)) = true`.  The checks below are the kernel's.
-/

@[expose] public section

namespace Tamalean.Test.Search.ResplitChangedHead

tamarin_theory_file "../Spthy/spthy/braces.spthy"

namespace SpthyBraces

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

/-- A term pattern of the model. -/
abbrev Pat := protocolSig.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩

/-- `verify(?2, ?3, ?4)`. -/
private def verifyP : Pat := .func .verify [mv 2, mv 3, mv 4]

/-- `exp(verify(?2, ?3, ?4), ?1)`. -/
private def expVerifyP : Pat := .func .exp [verifyP, mv 1]

/-- `true`, the right-hand side of the signing equation. -/
private def trueP : Pat := .func .true []

/-- The bookkeeping of a path that split `exp(verify(?2, ?3, ?4), ?1) = true` by `exp`'s table. -/
private def memo₀ : Memo protocolSig := { variantSplit := [(expVerifyP, trueP)] }

/-- The substitution of `one` for `?1`. -/
private def memo₁ : Memo protocolSig := memo₀.substitute registry.theory ⟨1⟩ (.func .one [])

/-- **The record is dropped**: under the substitution its side is `verify(?2, ?3, ?4)`, whose
head is not `exp`. -/
example : memo₁.variantSplit = [] := by decide +kernel

/-- A substitution that keeps the side's head keeps the record, rewritten. -/
example : (memo₀.substitute registry.theory ⟨2⟩ (.const "a")).variantSplit =
    [(.func .exp [.func .verify [.const "a", mv 3, mv 4], mv 1], trueP)] := by decide +kernel

/-- The equation the record was about, after the substitution. -/
private def ctx₁ : Ctx protocolSig := [Constraint.eqTerm verifyP trueP]

/-- The move is the split of `verify(?2, ?3, ?4) = true` by the variants of its side's head. -/
private def isVerifySplit : Reduction protocolSig → Bool
  | .variants l r => decide (l = verifyP) && decide (r = trueP)
  | _ => false

/-- **The search splits it by `verify`'s table** (`variantEquationMoves`). -/
example : (variantEquationMoves registry ctx₁ memo₁).any isVerifySplit = true := by
  decide +kernel

/-- The record as the bookkeeping kept it before, rewritten, blocked that split. -/
example : (variantEquationMoves registry ctx₁ { variantSplit := [(verifyP, trueP)] }).any
    isVerifySplit = false := by
  decide +kernel

end SpthyBraces

end Tamalean.Test.Search.ResplitChangedHead
