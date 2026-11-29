module

public import Tamalean.Core
public import Tamalean.Core.Normalized.GroundConservativeSound
public import Tamalean.Theories.DHGroup
meta import Tamalean.Core
meta import Tamalean.Core.Normalized.GroundConservativeSound
meta import Tamalean.Theories.DHGroup
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Frontend: equations with a ground right-hand side

`equations: verify(sign(m, k), pk(k)) = true` has a **ground** right-hand side, a declared
nullary function (`true/0`).  The frontend accepts it and handles it as Tamarin does.  It is
an equation only.  `verify` and `true` stay attacker constructors, and no deconstruction rule
is generated: the equation is not among `axioms`, and `verify` is not a destructor.  It joins
the destructor equations in the one layer of the model's equations
(`DestructorRules.addGround`, `RTheory.withDestructors`).

The block emits two registries with the same rules:

* `baseRegistry` is the model without its ground equations;
* `registry` is the model with all its equations.

`GroundConservative.lean` relates them.  Each model below instantiates its
`GroundExtension` with every side condition by `decide`.  Every theory has destructors (at
least implicit pairing's `fst` and `snd`), so the base has one of two shapes:

* `GrPair`: no builtin, and only implicit pairing's destructors.
* `GrDestr`: no builtin, with destructors (its own `extract`, and implicit pairing's `fst`
  and `snd`).  The base carrier is `ofRTheoryCS`, as for any destructor model without a
  builtin.
* `GrDH`: `diffie-hellman` with destructors, the shape of `Tamalean/Examples/DH/Model.lean`.

The rejection test pins the error for an equation that is neither a destructor equation nor
a ground one.
-/

@[expose] public section

open Tamalean.Core Tamalean.Core.Frontend

namespace Tamalean.Test.Frontend.GroundEquations

/-- The verify redex `verify(sign(~0, ~1), pk(~1))`, over any signature with those symbols. -/
def redex {Sig : GProtocolSignature} (verify sign pk : Sig.FunSym) : Sig.GTerm :=
  .func verify [.func sign [.fresh 0, .fresh 1], .func pk [.fresh 1]]

/-! ## No builtin, only implicit pairing's destructors -/

tamarin_theory GrPair
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true
rule Sign: [ Fr(~k), Fr(~m) ] --> [ Out(sign(~m, ~k)), Out(pk(~k)) ]
end

namespace GrPair
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : axioms = [fstAxiom, sndAxiom] := rfl
example : protocolSig.isDestructor Fun.verify = false := rfl
example : registry.rules = baseRegistry.rules := rfl
example : rtheory.equations = baseRtheory.equations ++ groundRules.equations := by
  erw [rtheory, baseRtheory, withDestructors_equations, withDestructors_equations, equationRules,
    DestructorRules.addGround_equations, List.append_assoc]
/-- The redex collapses in the model, and stays stuck in the base. -/
example : registry.theory.normTerm (redex (Sig := protocolSig) .verify .sign .pk) =
    .func .«true» [] := by decide
example : baseRegistry.theory.normTerm (redex (Sig := protocolSig) .verify .sign .pk) =
    redex (Sig := protocolSig) .verify .sign .pk := by decide

/-- The conservativity setup, every check by `decide`. -/
def groundExtension : GroundExtension baseRegistry registry where
  base := _
  destructors := destructors
  ground := groundRules
  composable := _
  nodup := by decide
  disjointB := ⟨by decide, by decide, by decide⟩
  disjointV := ⟨by decide, by decide, by decide⟩
  rules_eq := rfl
  normB := rfl
  normV := rfl
  admissible := by decide
  rhs_constructible := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (fun f hf => by cases f <;> first | rfl | (revert hf; decide)) (by decide) (by decide)
/-- The laws of both carriers that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Core.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Core.Refutation.Search.TableLaws baseRegistry := baseRegistry_tableLaws
example : Tamalean.Core.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Tamalean.Core.Refutation.Search.SearchFacts baseRegistry := baseRegistry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
example : Normalization.Generic baseRegistry.theory.normTerm := baseRegistry_generic
/-- Over free constructors, the carrier has what the progress cases at `verify` and `true` read,
with no heads of the base, emitted by the frontend (`emitGroundHeads`). -/
example : Tamalean.Core.Refutation.Search.GroundHeads registry.theory groundRules fun _ => false :=
  registry_groundHeads
end GrPair

/-! ## No builtin, with a destructor, and the `true()` spelling -/

tamarin_theory GrDestr
functions: sign/2, pk/1, verify/2, extract/1, true/0
equations: extract(sign(m, k)) = m, verify(sign(m, k), pk(k)) = true()
rule Sign: [ Fr(~k), Fr(~m) ] --> [ Out(sign(~m, ~k)), Out(pk(~k)) ]
end

namespace GrDestr
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : axioms = [extractAxiom, fstAxiom, sndAxiom] := rfl
example : protocolSig.isDestructor Fun.extract = true := rfl
example : protocolSig.isDestructor Fun.verify = false := rfl
example : registry.theory.normTerm (redex (Sig := protocolSig) .verify .sign .pk) =
    .func .«true» [] := by decide
/-- A redex exposed by the destructor collapses too. -/
example : registry.theory.normTerm (.func .verify
    [.func .extract [.func .sign [.func .sign [.fresh 0, .fresh 1], .fresh 2]],
     .func .pk [.fresh 1]]) = .func .«true» [] := by decide

def groundExtension : GroundExtension baseRegistry registry where
  base := _
  destructors := destructors
  ground := groundRules
  composable := _
  nodup := by decide
  disjointB := ⟨by decide, by decide, by decide⟩
  disjointV := ⟨by decide, by decide, by decide⟩
  rules_eq := rfl
  normB := rfl
  normV := rfl
  admissible := by decide
  rhs_constructible := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (fun f hf => by cases f <;> first | rfl | (revert hf; decide)) (by decide) (by decide)
/-- The laws of both carriers that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Core.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Core.Refutation.Search.TableLaws baseRegistry := baseRegistry_tableLaws
example : Tamalean.Core.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Tamalean.Core.Refutation.Search.SearchFacts baseRegistry := baseRegistry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
example : Normalization.Generic baseRegistry.theory.normTerm := baseRegistry_generic
/-- Over free constructors, the carrier has what the progress cases at `verify` and `true` read,
with no heads of the base, emitted by the frontend (`emitGroundHeads`). -/
example : Tamalean.Core.Refutation.Search.GroundHeads registry.theory groundRules fun _ => false :=
  registry_groundHeads
/-- The tables' argument patterns are as the closer of irreducible applications reads them, by
construction (`TablesArgsNormal.withDestructors`): the base has no table, and the argument
patterns of `verify(sign(m, k), pk(k)) = true` mention no `true`. -/
example : Tamalean.Core.Refutation.Search.TablesArgsNormal registry :=
  .withDestructors _ equationRules _ _ rfl rfl rfl (RTheory.caseArgs_of_nil _ rfl)
    (by decide +kernel)
end GrDestr

/-! ## `diffie-hellman`, with a destructor -/

tamarin_theory GrDH
builtins: diffie-hellman
functions: sign/2, pk/1, verify/2, extract/1, true/0
equations: extract(sign(m, k)) = m
equations: verify(sign(m, k), pk(k)) = true
rule Sign: [ Fr(~k), Fr(~m) ] --> [ Out(sign('g'^~m, ~k)), Out(pk(~k)) ]
end

namespace GrDH
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : axioms = [extractAxiom, fstAxiom, sndAxiom] := rfl
/-- The key is matched modulo DH. -/
example : registry.theory.normTerm (.func .verify [
    .func .sign [.fresh 0, .func .exp [.func .exp [.const "g", .fresh 1], .fresh 2]],
    .func .pk [.func .exp [.func .exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func .«true» [] := by decide

def groundExtension : GroundExtension baseRegistry registry where
  base := _
  destructors := destructors
  ground := groundRules
  composable := _
  nodup := by decide
  disjointB := ⟨by decide, by decide, by decide⟩
  disjointV := ⟨by decide, by decide, by decide⟩
  rules_eq := rfl
  normB := rfl
  normV := rfl
  admissible := by decide
  rhs_constructible := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (fun f hf => by cases f <;> first | rfl | (revert hf; decide)) (by decide) (by decide)
/-- The laws of both carriers that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Core.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Core.Refutation.Search.TableLaws baseRegistry := baseRegistry_tableLaws
example : Tamalean.Core.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Tamalean.Core.Refutation.Search.SearchFacts baseRegistry := baseRegistry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
example : Normalization.Generic baseRegistry.theory.normTerm := baseRegistry_generic
/-- The carrier has what the progress cases at `verify` and `true` read, with the builtin's
symbols as the base's heads, emitted by the frontend (`emitGroundHeads`): the rule names `m` only
inside `sign(m, k)`. -/
example : Tamalean.Core.Refutation.Search.GroundHeads registry.theory groundRules
    fun f => !(Tamalean.Theories.DHGroup.rtheory theorySymbols).isOpaque f :=
  registry_groundHeads
/-- The tables' argument patterns are as the closer of irreducible applications reads them, by
construction (`TablesArgsNormal.withDestructors`): the cases of `exp`
(`DHGroup.rtheory_caseArgs`), and those of `verify`. -/
example : Tamalean.Core.Refutation.Search.TablesArgsNormal registry :=
  .withDestructors _ equationRules _ _ rfl rfl rfl
    (Tamalean.Theories.DHGroup.rtheory_caseArgs theorySymbols) (by decide +kernel)
end GrDH

/-! ## A ground equation whose argument mentions a ground right-hand side's head

`f(<true, x>) = true`: the argument pattern `<true, ?x>` of the case of `f`'s table that is the
equation has a metavariable and mentions `true`, the head of a ground right-hand side, at which
the carrier is not argument-wise (`destrOpaque`).  So it is no pattern the closer of irreducible
applications reads (`caseArgsB`), the model's carrier does not have the law
(`TableLaws.argsNormal`), and the frontend emits no `registry_tableLaws`: the model is outside
the completeness theorem's class.  The model's base, without the equation, has it. -/

tamarin_theory GrNested
functions: f/1, true/0
equations: f(<true, x>) = true
rule R: [ Fr(~k) ] --> [ Out(f(<true, ~k>)) ]
end

namespace GrNested
example : equationRules.groundArgsB = false := by decide +kernel
example : Tamalean.Core.Refutation.Search.TableLaws baseRegistry := baseRegistry_tableLaws
/-- error: Unknown identifier `registry_tableLaws` -/
#guard_msgs in
example : Tamalean.Core.Refutation.Search.TableLaws registry := registry_tableLaws
end GrNested

/-! ## Rejection -/

/--
error: tamarin_theory: equation `f(…) = …` is not representable — the framework represents destructor equations whose right-hand side is a variable occurring in an argument, and ground equations whose right-hand side is a declared nullary function (`true/0`). Rewrite it in one of those forms or remove it from the theory (it cannot be silently dropped).
  g
-/
#guard_msgs in
tamarin_theory GrErrNotNullary
functions: f/1, g/1
equations: f(x) = g
rule R: [ Fr(~k) ] --> [ Out(f(~k)) ]
end

/--
error: tamarin_theory: `verify` heads both a destructor equation and a ground equation; a ground equation's head must be a constructor
-/
#guard_msgs in
tamarin_theory GrErrBoth
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true, verify(sign(m, k), k) = m
rule R: [ Fr(~k) ] --> [ Out(pk(~k)) ]
end

end Tamalean.Test.Frontend.GroundEquations
