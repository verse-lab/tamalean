module

public import Tamalean.Metatheory.Theory.DestructorConservativeSound
import Tamalean.Metatheory

/-!
# Destructor-freeness reduces in the kernel

A sanity check of `destrFree` (`Tamalean/Metatheory/Theory/DestructorConservativeSound.lean`) on a tiny
signature.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DestructorConservative

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

/-! ## Sanity: `destrFree` reduces in the kernel

Plan acceptance is a kernel `decide`, so the predicate has to be structural.  A tiny
signature with one destructor rule `sdec(senc(x, y), y) = x` exercises both branches.
-/

section Sanity

private inductive Fn where
  | senc | sdec | pair
  deriving DecidableEq

private def sig : GTermSignature where
  FunSym := Fn
  funArity := fun f => match f with | .senc => 2 | .sdec => 2 | .pair => 2
  funName := fun f => match f with | .senc => "senc" | .sdec => "sdec" | .pair => "pair"
  funSymbols := [.senc, .sdec, .pair]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
private instance : Destructors sig := .none _

private def x : GTermPattern sig := .metaVar ⟨0⟩

private def y : GTermPattern sig := .metaVar ⟨1⟩

private def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [x, y], y], rhs := x }

@[instance_reducible] private def D : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

-- a constructor-built term is destructor-free …
example : destrFree D (.func .pair [.func .senc [.fresh 0, .const "k"], .const "c"]) = true := by
  decide

-- … and one with `sdec` in it is not.
example : destrFree D (.func .pair [.func .sdec [.fresh 0, .const "k"], .const "c"]) = false := by
  decide

-- the rules really are disjoint from the free base, by `decide`
private theorem D_disjoint : D.DisjointFrom (freeBase sig) :=
  freeBase_disjointFrom D (by decide) (by decide)

-- so the combined theory exists, and its normalizer is the identity on the term above
example :
    (RTheory.withDestructors (freeBase sig) D freeBase_composable D_disjoint).rNorm
      (.func .pair [.func .senc [.fresh 0, .const "k"], .const "c"])
      = .func .pair [.func .senc [.fresh 0, .const "k"], .const "c"] :=
  withDestructors_free_rNorm_id D D_disjoint _ (by decide)

end Sanity

end Tamalean.Test.Theories.DestructorConservative
