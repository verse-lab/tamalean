module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories
import Tamalean.Metatheory.Proof.Constraints.GroupConflictSound

/-!
# Group terms against atoms

The search judges a leaf closed where a group term the carrier records meets what no instance
of it is (`Checker.groupConflict`): a term of another degree, its atoms counted with their signs
(modulo 2 under xor, `SymbolGroup.degree`), of all atoms or of those with one head.  Such a leaf
goes to the test's reflected closer (`NamedCloser.groupConflict`), sound by the carrier's degree
law of the group (`groupConflict_sound`); the theory's lemma set on degrees closes it in Lean's
context too.  Where every atom
of a product is a fresh name and its degree is `1`, the product is a name exactly when two of
them are one, and the search splits on that (`Search.splitEqMoves`).  On contexts of a model
over Diffie–Hellman with a hash, and of one over xor:

1. **closed**, where the leaf test closed none of them before (`closedBefore`): a hash and an
   irreducible exponentiation against `(~a·~b)·(~c·~d)⁻¹`, of degree `0` (and a fresh name and a
   public name, which the distinct-names closer refutes too, whichever of the names are one); a
   hash against `~a·~b·~c⁻¹`, of degree `1` but `0` at the hashes; under xor, a fresh name
   against `~a ⊕ h(~b)`, a pair against `<~a, ~b> ⊕ ~c`, and a hash against `~a ⊕ ~b ⊕ ~c`;
2. **not closed, where a solution exists**: a product with an unsorted factor, `h(?0) = ?2·~1`,
   which the search solves for `?2`; a hash against a product with another hash among its
   factors; an exponentiation not known irreducible, which the variants split; `~0` sorted
   fresh against `~1·~2·~3⁻¹`, of degree `1`, which is `~1` where `~2` is `~3`, and on which
   the search splits; under xor, `~0 = ~1 ⊕ ~2 ⊕ ~3`, and `~1 ⊕ ~2 ⊕ $3` sorted public, on whose
   fresh names the search splits.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.GroupConflict

open Tamalean.Engine.Frontend

tamarin_theory Hashed

builtins: diffie-hellman, hashing

rule Send:
  [ Fr(~x) ] --[ Sent(h(~x)) ]-> [ Out('g'^~x) ]

end

tamarin_theory Summed

builtins: xor, hashing

rule Send:
  [ Fr(~x) ] --[ Sent(h(~x)) ]-> [ Out(~x) ]

end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

/-- What the leaf test closed before it read the degrees: the checker's closer and the sort
conflict. -/
private def closedBefore {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (ctx : Ctx Sig) : Bool :=
  Checker.checkCloserT registry ctx .contra || sortConflict registry ctx

namespace DH

open Hashed

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def g : Pat := .const "g"
private def expP (b e : Pat) : Pat := .func Fun.exp [b, e]
private def multP (a b : Pat) : Pat := .func Fun.mult [a, b]
private def invP (a : Pat) : Pat := .func Fun.inv [a]
private def hP (a : Pat) : Pat := .func Fun.h [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def isConst (t : Pat) : Constraint S := .termCondition (.isConst t)
private def fresh (ks : List Nat) : Ctx S := ks.map (isFresh ∘ mv)

/-- `(~1·~2)·(~3·~4)⁻¹`, of degree `0`. -/
private def even : Pat := multP (multP (mv 1) (mv 2)) (invP (multP (mv 3) (mv 4)))

/-- `~1·~2·~3⁻¹`, of degree `1`. -/
private def odd : Pat := multP (multP (mv 1) (mv 2)) (invP (mv 3))

/-! ## 1. Closed -/

/- A hash is no product of degree `0`… -/
#guard groupConflict registry (eq (hP (mv 0)) even :: fresh [1, 2, 3, 4])
#guard !closedBefore registry (eq (hP (mv 0)) even :: fresh [1, 2, 3, 4])

/- …a fresh name, sorted so or equated with it… -/
#guard groupConflict registry (isFresh even :: fresh [1, 2, 3, 4])
#guard closedBefore registry (isFresh even :: fresh [1, 2, 3, 4])
#guard groupConflict registry (eq (mv 0) even :: fresh [0, 1, 2, 3, 4])
#guard closedBefore registry (eq (mv 0) even :: fresh [0, 1, 2, 3, 4])

/- …a public name… -/
#guard groupConflict registry (isConst even :: fresh [1, 2, 3, 4])
#guard closedBefore registry (isConst even :: fresh [1, 2, 3, 4])
#guard groupConflict registry (eq g even :: fresh [1, 2, 3, 4])
#guard !closedBefore registry (eq g even :: fresh [1, 2, 3, 4])

/- …and an irreducible exponentiation. -/
#guard groupConflict registry
  (.irreducible (expP g (mv 0)) :: eq (expP g (mv 0)) even :: fresh [1, 2, 3, 4])
#guard !closedBefore registry
  (.irreducible (expP g (mv 0)) :: eq (expP g (mv 0)) even :: fresh [1, 2, 3, 4])

/- A hash is no product of names of degree `1` either: at the hashes its degree is `0`. -/
#guard groupConflict registry (eq (hP (mv 0)) odd :: fresh [1, 2, 3])
#guard !closedBefore registry (eq (hP (mv 0)) odd :: fresh [1, 2, 3])

/-- **The kernel's closer**: the test, evaluated by the kernel, and its soundness theorem, by the
degree law the carrier records of the group of exponents. -/
example (dt : GDetailedTrace S) :
    CtxRealized registry dt (eq (hP (mv 0)) odd :: fresh [1, 2, 3]) → False :=
  groupConflict_sound registry _ (by decide)

/-! ## 2. Not closed, where a solution exists -/

/- A factor of no sort: `h(?0) = ?2·~1` has the solution `?2 = h(?0)·~1⁻¹`, which the search
takes. -/
#guard !groupConflict registry [eq (hP (mv 0)) (multP (mv 2) (mv 1)), isFresh (mv 1)]
#guard (groupEquationMoves registry [eq (hP (mv 0)) (multP (mv 2) (mv 1)), isFresh (mv 1)]).length
  == 1

/- A hash among the factors: `h(?0) = h(?3)·~1·~2⁻¹` holds where `?0` is `?3` and `~1` is `~2`. -/
#guard !groupConflict registry
  (eq (hP (mv 0)) (multP (hP (mv 3)) (multP (mv 1) (invP (mv 2)))) :: fresh [1, 2])

/- An exponentiation not known irreducible: `'g'^?0` is `'g'` where `?0` is `one`; the variants
split it. -/
#guard !groupConflict registry (eq (expP g (mv 0)) even :: fresh [1, 2, 3, 4])

/- A product of degree `1` over fresh names, sorted fresh: it is `~1` where `~2` is `~3`.  The
search splits on the pairs of its names. -/
#guard !groupConflict registry (isFresh odd :: fresh [1, 2, 3])
#guard (splitEqMoves registry (isFresh odd :: fresh [1, 2, 3])).length == 3

end DH

namespace Xor

open Summed

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def xorP (a b : Pat) : Pat := .func Fun.xor [a, b]
private def pairP (a b : Pat) : Pat := .func Fun.pair [a, b]
private def hP (a : Pat) : Pat := .func Fun.h [a]
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
private def fresh (ks : List Nat) : Ctx S := ks.map (isFresh ∘ mv)

/- Two summands, `~1 ⊕ h(?2)`, are no fresh name, and `<~1, ~2> ⊕ ~3` no pair; three names are
no hash, which has degree `1` at the hashes and they `0`. -/
#guard groupConflict registry (eq (mv 0) (xorP (mv 1) (hP (mv 2))) :: fresh [0, 1])
#guard !closedBefore registry (eq (mv 0) (xorP (mv 1) (hP (mv 2))) :: fresh [0, 1])
#guard groupConflict registry (eq (pairP (mv 4) (mv 5)) (xorP (pairP (mv 1) (mv 2)) (mv 3)) ::
  fresh [1, 2, 3])
#guard !closedBefore registry (eq (pairP (mv 4) (mv 5)) (xorP (pairP (mv 1) (mv 2)) (mv 3)) ::
  fresh [1, 2, 3])

#guard groupConflict registry (eq (hP (mv 0)) (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: fresh [1, 2, 3])
#guard !closedBefore registry (eq (hP (mv 0)) (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: fresh [1, 2, 3])

/- Three summands may be one name: `~0 = ~1 ⊕ ~2 ⊕ ~3` where `~0` is `~1` and `~2` is `~3`. -/
#guard !groupConflict registry (eq (mv 0) (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: fresh [0, 1, 2, 3])

/- A sum sorted public with a public summand, `~1 ⊕ ~2 ⊕ $3`: the search splits on its two fresh
names, and where they are apart the atom conflict closes it; so on the two public names of
`~1 ⊕ $2 ⊕ $3` sorted fresh. -/
private def isConst (t : Pat) : Constraint S := .termCondition (.isConst t)
#guard splitEqMoves registry
    (isConst (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: isConst (mv 3) :: fresh [1, 2]) ==
  [.splitEq ⟨1⟩ ⟨2⟩]
#guard splitEqMoves registry
    (isFresh (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: isConst (mv 2) :: isConst (mv 3) :: fresh [1]) ==
  [.splitEq ⟨2⟩ ⟨3⟩]
#guard atomConflict registry (.formula (.atom false (.mEq (mv 1) (mv 2))) ::
  isConst (xorP (xorP (mv 1) (mv 2)) (mv 3)) :: isConst (mv 3) :: fresh [1, 2])

end Xor

/-! The degree laws, for every carrier of the Diffie–Hellman group and every carrier with xor. -/

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.DHCarrier.degreeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.DHCarrier.degreeLaw

/--
info: 'Tamalean.Metatheory.Theories.Xor.XorCarrier.degreeLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.Xor.XorCarrier.degreeLaw

end Tamalean.Test.Search.GroupConflict
