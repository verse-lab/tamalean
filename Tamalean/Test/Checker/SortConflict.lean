import Tamalean.Core.Proof.Checker.RefutationCheckerSound
import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Examples.Minimal.Pattern

/-!
# Two sorts on one term: regression examples

Regression examples for `sortConflict` (`Tamalean/Engine/Proof/Constraints/SortedClash.lean`,
its soundness in `Tamalean/Core/Proof/Constraints/SortedClashSound.lean`), on MinimalPSK's
registry, whose theory has the equations `fst(<x, y>) = x`, `snd(<x, y>) = y` and
`sdec(senc(m, k), k) = m`.  The closer fires on a pattern the context sorts both fresh and
public, read after the context's definitions, and on a concrete term sorted as a name its
normal form is not.  It does not fire where the two sorts are on two terms the context does not
identify, nor on a sort of a term whose normal form it cannot know.  The closer the plan checker
runs, and the search's leaf test, have it as their last disjunct.
-/

namespace Tamalean.Test.Checker.SortConflict

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern

private def fresh (p : TermPattern) : Constraint protocolSig := .termCondition (.isFresh p)
private def pub (p : TermPattern) : Constraint protocolSig := .termCondition (.isConst p)
private def fstP (a : TermPattern) : TermPattern := .func .fst [a]
private def freshP (n : Nat) : TermPattern := .concrete (.fresh n)

/-! ## A pattern sorted fresh and public -/

/-- `?0` is a fresh name and a public one: the case of the rule `pub` for the attacker's
knowledge of a fresh name. -/
def bothCtx : List (Constraint protocolSig) := [fresh (mv 0), pub (mv 0)]

example : sortConflict registry bothCtx = true := by decide

/-- The plan checker's closer closes it, by this disjunct alone: the sort closer reads a sort on
a term that can never be a name. -/
example : checkCloserT registry bothCtx .contra = true := by decide

example : sortedClash registry bothCtx = false := by decide

/-- No realization: no term is both. -/
theorem bothCtx_unrealized {dt : GDetailedTrace protocolSig} :
    ¬ CtxRealized registry dt bothCtx :=
  checkCloserT_contra_sound registry bothCtx (by decide)

/-- **Through the definitions**: `?0` fresh, `?1` public, and `?0 = ?1`, in either
orientation. -/
example : sortConflict registry [fresh (mv 0), pub (mv 1), Constraint.eqTerm (mv 0) (mv 1)] =
    true := by decide

example : sortConflict registry [fresh (mv 1), pub (mv 0), Constraint.eqTerm (mv 0) (mv 1)] =
    true := by decide

/-- Two variables the context does not identify may be one fresh name and one public one. -/
example : sortConflict registry [fresh (mv 0), pub (mv 1)] = false := by decide

/-! ## A concrete term sorted as a name it is not -/

/-- `'c'` is no fresh name, `~0` no public one. -/
example : sortConflict registry [fresh (constP "c")] = true := by decide
example : sortConflict registry [pub (freshP 0)] = true := by decide

/-- …also when the context's definitions make the sorted pattern that term. -/
example : sortConflict registry [fresh (mv 0), Constraint.eqTerm (mv 0) (constP "c")] = true := by
  decide

example : sortConflict registry [pub (mv 0), Constraint.eqTerm (freshP 0) (mv 0)] = true := by
  decide

/-- The sorts that hold. -/
example : sortConflict registry [fresh (freshP 0), pub (constP "c")] = false := by decide

/-- **The normal form decides**: `sdec(senc(~0, 'k'), 'k')` is `~0`, a fresh name and no public
one. -/
private def decrypted : TermPattern :=
  .concrete (.func .sdec [.func .senc [.fresh 0, .const "k"], .const "k"])

example : sortConflict registry [fresh decrypted] = false := by decide
example : sortConflict registry [pub decrypted] = true := by decide

/-! ## What it does not read -/

/-- A sort on an application of a destructor: `fst(?0)` is a fresh name when `?0` is a pair
whose first component is one.  Neither this closer nor the sort closer reads it…  -/
example : sortConflict registry [fresh (fstP (mv 0))] = false := by decide
example : sortedClash registry [fresh (fstP (mv 0))] = false := by decide

/-- …though the two sorts on one such term are read, as on any pattern. -/
example : sortConflict registry [fresh (fstP (mv 0)), pub (fstP (mv 0))] = true := by decide

/-- A sort on an application of a constructor is the sort closer's. -/
example : sortConflict registry [fresh (hashP (mv 0))] = false := by decide
example : sortedClash registry [fresh (hashP (mv 0))] = true := by decide

/-- A context without a sort condition is not looked at further. -/
example : sortConflict registry [Constraint.eqTerm (mv 0) (constP "c")] = false := by decide

/-! ## The search's leaf test -/

/-- The search closes the leaf as the checker does (`Search.leafCloses` is `checkCloserT`
written out, `Tamalean/Test/Search/RefutationSearch.lean`). -/
example : Search.leafCloses registry bothCtx = true := by decide

/-! ## Axioms -/

/--
info: 'Tamalean.Core.Refutation.Checker.sortConflict_sound' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sortConflict_sound

end Tamalean.Test.Checker.SortConflict
