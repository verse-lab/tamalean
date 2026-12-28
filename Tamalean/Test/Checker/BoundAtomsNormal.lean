module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# An atom over a bound variable, written in normal form around the variable

The checker writes a formula's atoms in normal form (`Constraint.toNormal`), but for the variables
a binder of the formula binds: normalizing a term over such a variable can drop the variable from a
guard (`verify(sign(x, k), x, pk(k))` is `true`).  So a term over a bound variable keeps its head
and the variable, and its largest subterms that mention no bound variable are written in normal
form (`GTermPattern.normFree`).  Here, by the kernel:

* under Diffie–Hellman, `∀ x. A(x, <x, ('g'^?1)^?2>) @ #0` is written
  `∀ x. A(x, <x, 'g'^(?1·?2)>) @ #0`: the pair over `x` keeps its head, and the tower beside it
  is in normal form;
* under signing, `∀ x. B(verify(sign(x, ?1), x, pk(?1))) @ #0` keeps the check, `x` and its head,
  where the check of a free variable is written `true`;
* writing such a formula again changes nothing (`Constraint.toNormal_idem`).
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Checker.BoundAtomsNormal

/-! ## Under Diffie–Hellman -/

namespace DH

tamarin_theory BoundAtomsDH
builtins: diffie-hellman
rule R: [ Fr(~a), Fr(~b) ] --[ A(~a, <~a, 'g'^~b>) ]-> [ ]
end

open BoundAtomsDH

abbrev S := protocolSig
abbrev T := registry.theory

def x : S.GTermPattern := .metaVar ⟨5⟩
def tower : S.GTermPattern :=
  .func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨1⟩], .metaVar ⟨2⟩]

/-- `∀ x. ¬A(x, <x, ('g'^?1)^?2>) @ #0`. -/
def phi : NNFFormula S :=
  .allM .msg ⟨5⟩ (.atom false (.action (.ProtoAction .A [x, .func Fun.pair [x, tower]]) ⟨0⟩))

/-- The tower's normal form, `'g'^(?1·?2)`. -/
def towerNF : S.GTermPattern := normNodeTerm T tower

example : towerNF = .func Fun.exp [.const "g", .func Fun.mult [.metaVar ⟨1⟩, .metaVar ⟨2⟩]] := by
  decide +kernel

/-- The pair over `x` keeps its head and `x`; the tower beside it is in normal form. -/
example : (Constraint.formula phi).toNormal T =
    .formula (.allM .msg ⟨5⟩ (.atom false
      (.action (.ProtoAction .A [x, .func Fun.pair [x, towerNF]]) ⟨0⟩))) := by
  decide +kernel

/-- Written again, it stays. -/
example : ((Constraint.formula phi).toNormal T).toNormal T = (Constraint.formula phi).toNormal T := by
  decide +kernel

end DH

/-! ## Under signing -/

namespace Signing

tamarin_theory BoundAtomsSign
builtins: signing
rule R: [ Fr(~k), Fr(~m) ] --[ B(verify(sign(~m, ~k), ~m, pk(~k))) ]-> [ ]
end

open BoundAtomsSign

abbrev S := protocolSig
abbrev T := registry.theory

/-- `verify(sign(?n, ?1), ?n, pk(?1))`. -/
def check (n : Nat) : S.GTermPattern :=
  .func Fun.verify [.func Fun.sign [.metaVar ⟨n⟩, .metaVar ⟨1⟩], .metaVar ⟨n⟩, .func Fun.pk [.metaVar ⟨1⟩]]

/-- `∀ x. ¬B(verify(sign(x, ?1), x, pk(?1))) @ #0`, with `x` as `?5`. -/
def phi : NNFFormula S :=
  .allM .msg ⟨5⟩ (.atom false (.action (.ProtoAction .B [check 5]) ⟨0⟩))

/-- The check over the bound `x` is written as it is: it keeps `x` and its head. -/
example : (Constraint.formula phi).toNormal T = .formula phi := by
  decide +kernel

/-- The check of a variable no binder binds is written in normal form, `true`, which drops it. -/
example : (Constraint.formula (.atom false (.action (.ProtoAction .B [check 0]) ⟨0⟩)) :
      Constraint S).toNormal T =
    .formula (.atom false (.action (.ProtoAction .B [.func Fun.«true» []]) ⟨0⟩)) := by
  decide +kernel

end Signing

end Tamalean.Test.Checker.BoundAtomsNormal
