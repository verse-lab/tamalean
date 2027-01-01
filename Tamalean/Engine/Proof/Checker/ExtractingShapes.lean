module

public import Tamalean.Engine.Proof.Checker.RedundancyShapes

/-!
# The tests of a theory whose rule at one symbol extracts an argument

Normal deduction's tests (`TheoryDeduction`) for a theory with one symbol `d` whose rule extracts
from its first argument (`hdec(henc(m, pk(s)), s) ⇒ m`): a construction at `d` is normal where the
rule does not fire (Tamarin's N1); `d`'s deconstruction at its first argument is admitted where it
fires, and a pattern it never fires on is no admitted premise.  Here, in the precompiled engine,
so that the search runs them compiled.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The rule at `d` fires on the arguments**: the application is not its own normal form. -/
@[noinline] def extractingFires (T : GTheory Sig) (d : Sig.FunSym) (args : List Sig.GTerm) : Bool :=
  !decide (T.normTerm (.func d args) = .func d args)

/-- **A normal application**: at `d`, one where the rule does not fire; elsewhere, one whose normal
form is on the layer. -/
@[noinline] def extractingNormalApp (T : GTheory Sig) (inT : Sig.FunSym → Bool) (d g : Sig.FunSym)
    (args : List Sig.GTerm) : Bool :=
  if g = d then !extractingFires T d args else onLayer inT (T.normTerm (.func g args))

/-- **The admitted deconstructions**: `d`'s at its first argument, where the rule fires on the
normalized keys. -/
@[noinline] def extractingAdmits (T : GTheory Sig) (d g : Sig.FunSym) (i : Nat) (t : Sig.GTerm)
    (keys : List Sig.GTerm) : Bool :=
  decide (g = d) && i == 0 && extractingFires T d (t :: keys.map T.normTerm)

/-- **No instance of the pattern is admitted as the `KD` premise of `d`'s deconstruction**: it is
sorted as a fresh name or a public constant, or it is an application of a constructor off the
theory or of a symbol whose applications the rule never fires on (`stuck`). -/
@[noinline] def extractingUnadmitted (inT stuck : Sig.FunSym → Bool) (d g : Sig.FunSym) (i : Nat)
    (sorted : Sig.GTermPattern → Bool) (p : Sig.GTermPattern) : Bool :=
  decide (g = d) && i == 0 &&
    (sorted p || match p with
      | .func h _ => (!Sig.isDestructor h && !inT h) || stuck h
      | _ => false)

/-- **No deconstruction is admitted** at this symbol and position. -/
@[noinline] def extractingNever (d g : Sig.FunSym) (i : Nat) : Bool :=
  !(decide (g = d) && i == 0)

end Tamalean.Engine
