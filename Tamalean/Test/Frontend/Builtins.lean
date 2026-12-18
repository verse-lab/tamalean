module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Metatheory.Theories.Multiset
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Metatheory.Theories.Multiset
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Frontend builtins: one small `tamarin_theory` per equational builtin

Each block below selects one equational builtin and checks, by `rfl`, that the emitted
registry's theory is the certified theory carrier from `Tamalean.Metatheory.Theories` with Tamarin's
implicit pair projections layered on top as destructors (`RTheory.withDestructors`):

* `diffie-hellman` — Tamarin's full DH theory, `Tamalean.Metatheory.Theories.DHGroup.theory`
  (`^`, `*`, `inv(·)`, `one` (also the literal `1`), `DH_neutral`);
* `xor` — `Tamalean.Metatheory.Theories.Xor.theory` (`⊕`, `zero`; Tamarin's `XOR` spelling is not
  supported, because it would have to become a global Lean token);
* `multiset` — `Tamalean.Metatheory.Theories.Multiset.theory` (`+`, or its printed form `++`).

`diffie-hellman-additive`, the module of group elements over the ring of exponents, has its own
test (`ModuleBuiltin.lean`).

The `decide +kernel` equalities are written in the surface syntax: each rule's output
term is read off the generated rule and normalized by `registry.theory.normTerm`.
The error tests pin the frontend's rejections: two equational builtins, an unknown
builtin, and operators used without their builtin.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.Builtins

/-- The normal form of a generated rule's (single) output term, with metavariable `k`
instantiated to the fresh name `k` (rules below bind `~x`, `~y`, `~z` first, so the ids
agree across rules).  Reads surface-syntax terms off the generated rules. -/
def nfOut {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (T : GTheory Sig) (r : GProtocolRule Sig) :
    Option Sig.GTerm :=
  match r.conclusions with
  | [.Out t] => some (T.normTerm (t.eval fun m => .fresh m.val))
  | _ => none

/-! ## `diffie-hellman`: Tamarin's full DH group -/

tamarin_theory FbDHG
builtins: diffie-hellman
rule L1: [Fr(~x), Fr(~y)] --> [Out('g'^~x^~y)]
rule R1: [Fr(~x), Fr(~y)] --> [Out('g'^~y^~x)]
rule L2: [Fr(~x), Fr(~y)] --> [Out(('g'^(~x*~y))^inv(~y))]
rule R2: [Fr(~x), Fr(~y)] --> [Out('g'^~x)]
rule L3: [Fr(~x)] --> [Out('g'^one)]
rule L4: [Fr(~x)] --> [Out('g'^1)]
rule R4: [Fr(~x)] --> [Out('g')]
rule L5: [Fr(~x)] --> [Out(DH_neutral^~x)]
rule R5: [Fr(~x)] --> [Out(DH_neutral)]
end

example : FbDHG.registry.theory = GTheory.ofRTheory FbDHG.rtheory := rfl
example : FbDHG.rtheory.equations =
    (Tamalean.Metatheory.Theories.DHGroup.rtheory FbDHG.theorySymbols).equations
      ++ FbDHG.destructors.equations := rfl
example : FbDHG.axioms.map (·.rule) = [FbDHG.fstAxiom, FbDHG.sndAxiom] := rfl

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own symbols
and its groups' operations are no destructors, and the destructors' heads are destructors. -/
example : FbDHG.registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)

section
open FbDHG
/-- `^` is left-associative, and exponents commute: `("g"^x)^y = ("g"^y)^x`. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- The inverse cancels: `("g"^(x*y))^inv(y) = "g"^x`. -/
example : nfOut registry.theory L2Rule = nfOut registry.theory R2Rule := by decide +kernel
/-- `one` and the literal `1` are the unit. -/
example : nfOut registry.theory L3Rule = nfOut registry.theory R4Rule := by decide +kernel
example : nfOut registry.theory L4Rule = nfOut registry.theory R4Rule := by decide +kernel
/-- `DH_neutral` absorbs exponentiation. -/
example : nfOut registry.theory L5Rule = nfOut registry.theory R5Rule := by decide +kernel
/-- Distinct exponents stay distinct. -/
example : nfOut registry.theory L1Rule ≠ nfOut registry.theory R2Rule := by decide +kernel
end

/-! Parse shape, as in Tamarin 1.10: `^` is LEFT-associative and binds tighter than `*`. -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `P2`
-/
#guard_msgs (substring := true) in
tamarin_theory FbPrec
builtins: diffie-hellman
rule P1: [Fr(~x), Fr(~y)] --> [Out('g'^~x^~y)]
rule P2: [Fr(~x), Fr(~y)] --> [Out('g'^~x * ~y)]
end

section
open FbPrec
example : P1Rule.conclusions =
    [.Out (.func Fun.exp [.func Fun.exp [.const "g", .metaVar ⟨0⟩], .metaVar ⟨1⟩])] := by decide +kernel
example : P2Rule.conclusions =
    [.Out (.func Fun.mult [.func Fun.exp [.const "g", .metaVar ⟨0⟩], .metaVar ⟨1⟩])] := by decide +kernel
end

/-! ## `xor` -/

tamarin_theory FbXor
builtins: xor
rule L1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~x ⊕ ~y ⊕ ~z)]
rule R1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~z ⊕ (~y ⊕ ~x))]
rule L2: [Fr(~x), Fr(~y)] --> [Out(~x ⊕ ~y ⊕ ~x)]
rule R2: [Fr(~x), Fr(~y)] --> [Out(~y)]
rule L3: [Fr(~x)] --> [Out(~x ⊕ zero)]
rule R3: [Fr(~x)] --> [Out(~x)]
rule L4: [Fr(~x)] --> [Out(~x ⊕ ~x)]
rule R4: [Fr(~x)] --> [Out(zero)]
end

example : FbXor.registry.theory = GTheory.ofRTheory FbXor.rtheory := rfl
example : FbXor.rtheory.equations =
    (Tamalean.Metatheory.Theories.Xor.rtheory FbXor.Fun.xor FbXor.Fun.zero).equations
      ++ FbXor.destructors.equations := rfl

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own symbols
and its groups' operations are no destructors, and the destructors' heads are destructors. -/
example : FbXor.registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)

section
open FbXor
/-- `⊕` is associative and commutative. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- `x ⊕ y ⊕ x = y` (nilpotence under AC). -/
example : nfOut registry.theory L2Rule = nfOut registry.theory R2Rule := by decide +kernel
/-- `zero` is the unit, written as a bare identifier. -/
example : nfOut registry.theory L3Rule = nfOut registry.theory R3Rule := by decide +kernel
example : nfOut registry.theory L4Rule = nfOut registry.theory R4Rule := by decide +kernel
example : nfOut registry.theory L1Rule ≠ nfOut registry.theory R3Rule := by decide +kernel
end

/-! ## `multiset` -/

tamarin_theory FbMset
builtins: multiset
rule L1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~x + ~y + ~z)]
rule R1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~z ++ (~y + ~x))]
rule L2: [Fr(~x), Fr(~y)] --> [Out(~x + ~x)]
rule R2: [Fr(~x), Fr(~y)] --> [Out(~x)]
end

example : FbMset.registry.theory = GTheory.ofRTheory FbMset.rtheory := rfl
example : FbMset.rtheory.equations =
    (RTheory.ofAC (AC.acSpec₁ FbMset.Fun.mun)).equations ++ FbMset.destructors.equations := rfl

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own symbols
and its groups' operations are no destructors, and the destructors' heads are destructors. -/
example : FbMset.registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)

section
open FbMset
/-- `+` and `++` are the same AC union. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- A multiset keeps multiplicities: `x + x ≠ x`. -/
example : nfOut registry.theory L2Rule ≠ nfOut registry.theory R2Rule := by decide +kernel
end

/-! ## Rejections -/

/--
error: tamarin_theory: builtin `xor` cannot be combined with `builtins: diffie-hellman`: at most one equational theory per model (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory FbErrTwo
builtins: diffie-hellman, xor
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: unsupported builtin `bilinear-pairing` (supported: hashing, symmetric-encryption, asymmetric-encryption, signing, revealing-signing, diffie-hellman, xor, multiset, diffie-hellman-additive, additive-homomorphic-encryption)
-/
#guard_msgs in
tamarin_theory FbErrUnknown
builtins: bilinear-pairing
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: infix `*` needs `builtins: diffie-hellman or diffie-hellman-additive`
-/
#guard_msgs in
tamarin_theory FbErrMult
builtins: xor
rule A: [Fr(~x), Fr(~y)] --> [Out(~x*~y)]
end

/--
error: tamarin_theory: `exp(…)` is not Tamarin syntax under this builtin; write it infix with `^`
-/
#guard_msgs in
tamarin_theory FbErrExpApp
builtins: diffie-hellman
rule A: [Fr(~x)] --> [Out(exp('g', ~x))]
end

/-! ## `Fr` of a term other than a variable

Tamarin's wellformedness check asks that `Fr` take a fresh or a message variable
(`freshFactArguments`); the frontend warns.  Over Diffie–Hellman, whose constructors have
equations, a rule whose `Fr` takes an application is outside the completeness statements: the
model's part of the scope asks that every `Fr` take a name or a variable
(`GRuleRegistry.frTakesAtomB`, `ModelScope.frTakesAtom`). -/

/--
warning: tamarin_theory: rule `A`: Fr facts must only use a fresh- or a msg-variable (Tamarin's wellformedness check): Fr('g'^~x). Over a theory whose constructors have equations, a model with such a rule is outside the completeness statements
-/
#guard_msgs in
tamarin_theory FbFrApp
builtins: diffie-hellman
rule A: [Fr(~x), Fr('g'^~x)] --> [Out(~x)]
end

example : FbFrApp.registry.frTakesAtomB = false := by decide +kernel

/-! ## The laws of the carrier the completeness proofs read

The frontend emits them for every model where they elaborate (`emitCarrierLaws`): the laws of the
tables of variants (`TableLaws`, Diffie–Hellman's table of exponentiation over the model's
layer), the shape law (`SearchFacts`) and genericity. -/

example : Refutation.Search.TableLaws FbDHG.registry := FbDHG.registry_tableLaws
example : Refutation.Search.SearchFacts FbDHG.registry := FbDHG.registry_searchFacts
example : Normalization.Generic FbDHG.registry.theory.normTerm := FbDHG.registry_generic
example : Refutation.Search.TableLaws FbXor.registry := FbXor.registry_tableLaws
example : Refutation.Search.SearchFacts FbXor.registry := FbXor.registry_searchFacts
example : Normalization.Generic FbXor.registry.theory.normTerm := FbXor.registry_generic
example : Refutation.Search.TableLaws FbMset.registry := FbMset.registry_tableLaws
example : Refutation.Search.SearchFacts FbMset.registry := FbMset.registry_searchFacts
example : Normalization.Generic FbMset.registry.theory.normTerm := FbMset.registry_generic

end Tamalean.Test.Frontend.Builtins
