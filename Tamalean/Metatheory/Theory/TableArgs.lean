module

public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Theory.DestructorLayer

/-!
# The argument patterns of a model's tables of variants, part by part

The closer of irreducible applications reads a case of a table off the arguments of an
application, so the completeness proof asks of every case of the carrier's tables that its
argument patterns are normal forms at its values (`Search.caseArgsB`,
`Search.TableLaws.argsNormal`).  The carrier of a model of the frontend is a layer of the model's
equations over the builtin's rewrite theory (`RTheory.withDestructors`): its tables are the
theory's own, and one per head of a ground equation (`DestructorRules.groundVariants`).  This
module says what each part must have so that every such carrier has the law
(`Search.TablesArgsNormal.withDestructors`):

* **the theory's tables** (`RTheory.CaseArgs`): each argument pattern of a case is one of the
  case's normal-form patterns at a symbol with a table of the theory that the search splits on, a
  metavariable, or a closed pattern that is its own normal form.  A layer keeps each of the
  three: the theory's symbols stay where the carrier is not argument-wise, the layer puts its
  tables after the theory's, and normalizes a term of the theory's symbols as the theory does.
  Diffie–Hellman's table of exponentiation has it (`DHGroup.rtheory_caseArgs`): `exp(?0, ?1)`
  under the case's normal-form condition, `?0`, `one` and `DH-neutral`.  A theory without tables
  (xor, multiset union, no builtin) has it trivially (`RTheory.caseArgs_of_nil`).
* **the ground equations** (`DestructorRules.groundArgsB`): each argument pattern is closed or
  mentions no head of a ground right-hand side.  The argument patterns of an equation are
  constructor patterns, which the layer normalizes argument-wise everywhere but at such heads
  (`destrOpaque`), so the law at the layer needs exactly this.  `verify(sign(m, k), pk(k)) = true`
  has it; `f(<true, x>) = true` does not, and no carrier of a model with that equation has the
  law.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine
variable {TSig : GTermSignature}

namespace RTheory

/-- **The theory's table for `f` at `n` arguments that the search splits on**: its first table of
the symbol at that number of arguments, where the search splits more than equations on it
(`SymbolVariants.equationsOnly`).  A layer of further equations puts its own tables after the
theory's (`RTheory.withDestructors`), so the layer's carrier finds this table
(`Search.splitVariantsOf`). -/
def splitTableOf (R : RTheory TSig) (f : TSig.FunSym) (n : Nat) :
    Option (SymbolVariants TSig) :=
  (R.variants.find? fun V => decide (V.sym = f) && V.arity == n).filter (!·.equationsOnly)

/-- **The argument patterns of a case of the theory's tables, as the closer of irreducible
applications reads them over every layer of further equations** (`Search.caseArgsB`): the case
is not marked as one that may keep the application (`Variant.mayKeep`), and each one of the
case's normal-form patterns at a symbol with a table of the theory that the search splits on
(`splitTableOf`), a metavariable, or a closed pattern that is its own normal form.  Diffie–
Hellman's cases of `exp`: `exp(?0, ?1)` under the case's normal-form condition, `?0`, `one`,
`DH-neutral`. -/
def caseArgsB (R : RTheory TSig) (c : Variant TSig) : Bool :=
  !c.mayKeep && c.args.all fun p =>
    if c.normal.contains p then
      match p with
      | .func g qs => (R.splitTableOf g qs.length).isSome
      | _ => false
    else
      match p with
      | .metaVar _ => true
      | _ => p.metas.isEmpty &&
          decide (R.rNorm (p.eval fun _ => .const "") = p.eval fun _ => .const "")

/-- **Every case of the theory's tables has its argument patterns as the closer of irreducible
applications reads them over every layer** (`caseArgsB`). -/
def CaseArgs (R : RTheory TSig) : Prop :=
  ∀ V ∈ R.variants, ∀ c ∈ V.cases, R.caseArgsB c = true

/-- **A theory without tables has its tables' argument patterns as the closer reads them**: the
rewrite theories of xor, of multiset union and without a builtin. -/
theorem caseArgs_of_nil (R : RTheory TSig) (h : R.variants = []) : R.CaseArgs := by
  intro V hV
  rw [h] at hV
  cases hV

end RTheory

/-- **Every argument pattern of the layer's ground equations is closed or mentions no head of
a ground right-hand side.**  The argument patterns of the layer's equations are constructor
patterns (`DestructorRules.DisjointFrom`), at which the layer's carrier is argument-wise but at
the heads of ground right-hand sides (`destrOpaque`); a closed one is its own normal form.  So
the tables of the ground equations' heads have their argument patterns as the closer of
irreducible applications reads them exactly where this holds
(`Search.TablesArgsNormal.withDestructors`).  `verify(sign(m, k), pk(k)) = true` passes;
`f(<true, x>) = true` does not. -/
def DestructorRules.groundArgsB (D : DestructorRules TSig) : Bool :=
  D.groundRules.all fun r => r.args.all fun p => p.metas.isEmpty || patAvoids D.isRhsHead p

end Tamalean.Engine
