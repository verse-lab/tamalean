module

public import Tamalean.Spec.Model.Term

/-!
# The destructors of a signature

The engine treats some function symbols as destructors: `fst`, `snd`, `sdec`, the symbols that
head a destructor equation `f(args) = x`, with `x` a variable of an argument.  The attacker has no
construction rule for a destructor, a destructor equation gives a deconstruction rule, and the
engine's protocol rules apply no destructor (`GProtocolRule.constructorOnly`).

The specification has no such notion: a signature is symbols and arities, a model's rules may
apply any symbol, and the textbook attacker applies every one.  So the destructors are the
engine's, a class over the signature (`Destructors`), and `Sig.isDestructor f` reads it.  A model's
instance is computed from its theory: its layer of destructor equations is an instance
(`DestructorRules`, the frontend's `destructors`), and its destructors are the heads of the
layer's equations (`DestructorRules.isDestructor`, `DestructorRules.instDestructors`).  A ground
equation's head (`verify`) is reducible, and no destructor.  A signature with neither has no
destructor: it says so with an instance (`Destructors.none`).  There is no default instance, so
that a term whose signature is not known yet does not get the destructors of none.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

/-- **The destructors of a signature**, as the engine reads them.  A model's instance is the heads
of its destructor equations (`DestructorRules.instDestructors`). -/
class Destructors (TSig : GTermSignature) where
  /-- The symbol is a destructor. -/
  isDestructor : TSig.FunSym → Bool

/- The compiler does not specialize code to a signature's destructors, as it does not to a
registry's normalizer (`RegistryCarrier`): the search takes them as an argument, and the
compiled engine is the code it runs.  Specialized, the functions of the search are compiled again
where a model's search is evaluated, and a model's tactics spent their time in the compiler.
A function with an instance argument is compiled as a template, whose body the compiler does not
specialize, unless it is itself `@[nospecialize]`: the search's hot functions are, so that their
loops are specialized and borrow what they read. -/
attribute [nospecialize] Destructors

/-- **No symbol is a destructor**: the destructors of a signature with no layer of destructor
equations, such as one written by hand in a test, which declares it as its instance
(`instance : Destructors S.toGTermSignature := .none _`). -/
@[reducible] def Destructors.none (TSig : GTermSignature) : Destructors TSig :=
  ⟨fun _ => false⟩

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Engine

/-- **The symbol is a destructor** (`Destructors`): `Sig.isDestructor f`, for a term, an action and
a protocol signature alike. -/
@[reducible] def GTermSignature.isDestructor (TSig : GTermSignature) [d : Destructors TSig] :
    TSig.FunSym → Bool :=
  d.isDestructor

end Tamalean.Spec
