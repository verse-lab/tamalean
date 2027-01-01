module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Frontend: equations with a ground right-hand side

`equations: verify(sign(m, k), pk(k)) = true` has a **ground** right-hand side, a declared
nullary function (`true/0`).  The frontend accepts it and handles it as Tamarin does.  It is
an equation only.  `verify` and `true` stay attacker constructors, and no deconstruction rule
is generated: the equation is not among `axioms`, and `verify` is not a destructor.  It joins
the destructor equations in the one layer of the model's equations
(`DestructorRules.addGround`, `RTheory.withDestructors`).

The block emits one registry, `registry`, the model with all its equations, as Tamarin has one
theory with all of a model's equations.  Every theory has destructors (at least implicit
pairing's `fst` and `snd`), so the layer below the ground equations has one of three shapes:

* `GrPair`: no builtin, and only implicit pairing's destructors.
* `GrDestr`: no builtin, with destructors (its own `extract`, and implicit pairing's `fst`
  and `snd`).
* `GrDH`: `diffie-hellman` with destructors, the shape of `dh.spthy`
  (`Tamalean/Examples/DH/Model.lean`).

The rejection test pins the error for an equation that is neither a destructor equation nor
a ground one.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.GroundEquations

/-- The verify redex `verify(sign(~0, ~1), pk(~1))`, over any signature with those symbols. -/
def redex {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (verify sign pk : Sig.FunSym) : Sig.GTerm :=
  .func verify [.func sign [.fresh 0, .fresh 1], .func pk [.fresh 1]]

/-! ## No builtin, only implicit pairing's destructors -/

tamarin_theory GrPair
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true
rule Sign: [ Fr(~k), Fr(~m) ] --> [ Out(sign(~m, ~k)), Out(pk(~k)) ]
end

namespace GrPair
example : groundRules.rules = [verifyGroundAxiom] := rfl
example : axioms.map (·.rule) = [fstAxiom, sndAxiom] := rfl
example : protocolSig.isDestructor Fun.verify = false := rfl
/-- The model's equations are the destructor equations followed by the ground ones. -/
example : rtheory.equations = (RTheory.ofAC (AC.ACSpec.empty _)).equations ++
    destructors.equations ++ groundRules.equations := by
  erw [rtheory, withDestructors_equations, equationRules, DestructorRules.addGround_equations,
    List.append_assoc]
/-- The redex collapses in the model. -/
example : registry.theory.normTerm (redex (Sig := protocolSig) Fun.verify Fun.sign Fun.pk) =
    .func Fun.«true» [] := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)
/-- The laws of the carrier that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Metatheory.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Metatheory.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
/-- Over free constructors, the carrier has what the progress cases at `verify` and `true` read,
with no heads of the base, emitted by the frontend (`emitGroundHeads`). -/
example : Tamalean.Metatheory.Refutation.Search.GroundHeads registry.theory groundRules fun _ => false :=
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
example : axioms.map (·.rule) = [fstAxiom, sndAxiom, extractAxiom] := rfl
example : protocolSig.isDestructor Fun.extract = true := rfl
example : protocolSig.isDestructor Fun.verify = false := rfl
example : registry.theory.normTerm (redex (Sig := protocolSig) Fun.verify Fun.sign Fun.pk) =
    .func Fun.«true» [] := by decide
/-- A redex exposed by the destructor collapses too. -/
example : registry.theory.normTerm (.func Fun.verify
    [.func Fun.extract [.func Fun.sign [.func Fun.sign [.fresh 0, .fresh 1], .fresh 2]],
     .func Fun.pk [.fresh 1]]) = .func Fun.«true» [] := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)
/-- The laws of the carrier that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Metatheory.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Metatheory.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
/-- Over free constructors, the carrier has what the progress cases at `verify` and `true` read,
with no heads of the base, emitted by the frontend (`emitGroundHeads`). -/
example : Tamalean.Metatheory.Refutation.Search.GroundHeads registry.theory groundRules fun _ => false :=
  registry_groundHeads
/-- The tables' argument patterns are as the closer of irreducible applications reads them, by
construction (`TablesArgsNormal.withDestructors`): the base has no table, and the argument
patterns of `verify(sign(m, k), pk(k)) = true` mention no `true`. -/
example : Tamalean.Metatheory.Refutation.Search.TablesArgsNormal registry :=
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
example : axioms.map (·.rule) = [fstAxiom, sndAxiom, extractAxiom] := rfl
/-- The key is matched modulo DH. -/
example : registry.theory.normTerm (.func Fun.verify [
    .func Fun.sign [.fresh 0, .func Fun.exp [.func Fun.exp [.const "g", .fresh 1], .fresh 2]],
    .func Fun.pk [.func Fun.exp [.func Fun.exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func Fun.«true» [] := by decide

/-- The carrier has the shape law (`RTheory.withDestructors_shapeLaw`): the builtin's own
symbols and its groups' operations are no destructors, and every equation's head is a destructor
or its right-hand side, here `true`, a nullary constructor. -/
example : registry.theory.ShapeLaw :=
  RTheory.withDestructors_shapeLaw _ _ _ _
    (GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide) (by decide)
/-- The laws of the carrier that the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`). -/
example : Tamalean.Metatheory.Refutation.Search.TableLaws registry := registry_tableLaws
example : Tamalean.Metatheory.Refutation.Search.SearchFacts registry := registry_searchFacts
example : Normalization.Generic registry.theory.normTerm := registry_generic
/-- The carrier has what the progress cases at `verify` and `true` read, with the builtin's
symbols as the base's heads, emitted by the frontend (`emitGroundHeads`): the rule names `m` only
inside `sign(m, k)`. -/
example : Tamalean.Metatheory.Refutation.Search.GroundHeads registry.theory groundRules
    fun f => !(Tamalean.Metatheory.Theories.DHGroup.rtheory theorySymbols).isOpaque f :=
  registry_groundHeads
/-- The tables' argument patterns are as the closer of irreducible applications reads them, by
construction (`TablesArgsNormal.withDestructors`): the cases of `exp`
(`DHGroup.rtheory_caseArgs`), and those of `verify`. -/
example : Tamalean.Metatheory.Refutation.Search.TablesArgsNormal registry :=
  .withDestructors _ equationRules _ _ rfl rfl rfl
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_caseArgs theorySymbols) (by decide +kernel)
end GrDH

/-! ## A ground equation whose argument mentions a ground right-hand side's head

`f(<true, x>) = true`: the argument pattern `<true, ?x>` of the case of `f`'s table that is the
equation has a metavariable and mentions `true`, the head of a ground right-hand side, at which
the carrier is not argument-wise (`destrOpaque`).  So it is no pattern the closer of irreducible
applications reads (`caseArgsB`), the model's carrier does not have the law
(`TableLaws.argsNormal`), and the frontend emits no `registry_tableLaws`: the model is outside
the completeness theorem's class. -/

tamarin_theory GrNested
functions: f/1, true/0
equations: f(<true, x>) = true
rule R: [ Fr(~k) ] --> [ Out(f(<true, ~k>)) ]
end

namespace GrNested
example : equationRules.groundArgsB = false := by decide +kernel
/-- error: Unknown identifier `registry_tableLaws` -/
#guard_msgs in
example : Tamalean.Metatheory.Refutation.Search.TableLaws registry := registry_tableLaws
end GrNested

/-! ## Rejection -/

/--
error: tamarin_theory: equation `f(…) = …` is not representable — the framework represents destructor equations whose right-hand side is a variable occurring in an argument, and ground equations whose right-hand side is a declared nullary function (`true/0`). Rewrite it in one of those forms or remove it from the theory (it cannot be silently dropped).
  g(x)
-/
#guard_msgs in
tamarin_theory GrErrNotNullary
functions: f/1, g/1
equations: f(x) = g(x)
rule R: [ Fr(~k) ] --> [ Out(f(~k)) ]
end

/--
error: tamarin_theory: two equations for `verify` in the model's own theory; the destructor layer takes one equation per head symbol
-/
#guard_msgs in
tamarin_theory GrErrBoth
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true, verify(sign(m, k), k) = m
rule R: [ Fr(~k) ] --> [ Out(pk(~k)) ]
end

end Tamalean.Test.Frontend.GroundEquations
