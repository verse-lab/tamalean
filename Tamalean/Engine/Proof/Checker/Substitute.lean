module

public import Tamalean.Engine.Proof.Constraints.Irreducible
public import Tamalean.Engine.Normalized.FormulaInst

/-!
# Substituting a definition

The checker keeps the equations of a context.  One of them may define a metavariable: `?x = t`,
with `?x` not in `t`.  Every reader of a context resolves such definitions when it looks
(`ctxDefs`, `resolveN`, `OpenEquality.lean`), and until then the context mentions `?x` wherever
it did.  Tamarin keeps the solved equations as a substitution of its equation store and applies
it to the rest of the constraint system (`substSystem`,
`Theory/Constraint/Solver/Reduction.hs`): to the nodes, the edges, the orderings, the formulas,
the lemmas and the goals, a goal keeping its status (`substGoals`); its simplifier does so before
anything else (`simplifySystem`, `Simplify.hs`).

`Reduction.substitute x t` is that step, for one definition (`checkSubstituteReduction`): where
the context has the equation of `?x` with `t`, in either orientation, and `?x` does not occur in
`t`, its one case is the context with `?x` replaced by `t` in every other constraint
(`Constraint.substitute`).  **The defining equation stays**, so the case says what the context
says, of the same valuation: nothing is forgotten.  An equation the context has only below
symbols at which the carrier normalizes argument-wise (one of `ctxEqPairs`, which is where the
context's definitions are read from) is a definition too; the case then states it, in front.

It needs nothing of the theory.  Every constraint is read up to the normalizer, and a pattern in
which a metavariable is replaced by a pattern of the same value up to the normalizer keeps its
value up to the normalizer (`GTheory.normFunc_congr`).  A constraint that is left as it is holds
as it did.  Three kinds of constraint are, or may be, left as they are:

* **the defining equation** itself, in either orientation;
* **the normal-form condition** `irreducible p`, which is about the pattern as written: the
  instance of `p` under the normal forms of the valuation's values.  `?x` is replaced in it only
  when the instance of `t` under normal forms is a normal form (`evalNormal`): then that instance
  is the normal form of `?x`'s value, and the two patterns have one instance.  Modulo
  Diffie–Hellman, `irreducible (exp(?x, ?y))` next to `?x = exp('g', ?z)` is left as it is.  The
  condition up to the arrangement of AC factors (`irreducibleAC p`) reads the same instance, and
  is treated alike;
* **a formula in which the replacement would be captured**: `?x` free below a binder of a
  variable of `t` (`NNFFormula.captureFree`).  It is left as it is, and not a reason to reject
  the reduction: a context's formulas bind variables of their own, and one clash should not keep
  `?x` in every fact and node of the context.  The defining equation stays, so a reader that
  resolves definitions still reads such a formula as it did.

Constraints that name no term (`edge`, `chain`) are untouched: an edge or a chain is
two positions of two nodes' rules, and a premise it solves is that position under the substituted instance
(`Node.subst`).

The proofs about these definitions are in `SubstituteSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The substitution of `t` for `?x`**: every other metavariable stands for itself. -/
def substAt (x : TermMetaId) (t : Sig.GTermPattern) : TermMetaId → Sig.GTermPattern :=
  fun m => if m = x then t else .metaVar m

/-- The formula is the equation of `?x` with `t`, in either orientation. -/
def definesAt (x : TermMetaId) (t : Sig.GTermPattern) : NNFFormula Sig → Bool
  | .atom true (.mEq a b) =>
      (decide (a = .metaVar x) && decide (b = t)) || (decide (a = t) && decide (b = .metaVar x))
  | _ => false

/-- **A formula with `?x` replaced by `t`**; the defining equation itself, and a formula in which
the replacement would be captured by a binder (`NNFFormula.captureFree`), are left as they
are. -/
def substFormula (x : TermMetaId) (t : Sig.GTermPattern) (φ : NNFFormula Sig) : NNFFormula Sig :=
  if definesAt x t φ then φ
  else if φ.captureFree (substAt x t) id then φ.subst (substAt x t) id else φ

/-- **A constraint with `?x` replaced by `t`**, in every pattern it has: a fact's, a sort
condition's, a chain's two terms, a node's instance, and a formula's (`substFormula`, which
leaves the defining equation and a capturing formula as they are).  A normal-form condition has
`?x` replaced only when the instance of `t` under normal forms is a normal form (`evalNormal`).
An edge, a chain by positions and a step's rule name no term. -/
def Constraint.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Constraint Sig → Constraint Sig
  | .formula φ => .formula (substFormula x t φ)
  | .termCondition c => .termCondition (c.subst (substAt x t))
  | .node s n => .node s (n.subst (substAt x t))
  | .edge s k u l => .edge s k u l
  | .chain s k u l => .chain s k u l
  | .irreducible p =>
      if evalNormal T t then .irreducible (p.subst (substAt x t)) else .irreducible p
  | .irreducibleAC p =>
      if evalNormal T t then .irreducibleAC (p.subst (substAt x t)) else .irreducibleAC p

/-- **The open pattern is normal**: its encoding, every atom the normalizer's atom it encodes to
(`GTermPattern.encode`), is a normal form of the carrier. -/
def openNormal (T : GTheory Sig) (p : Sig.GTermPattern) : Bool :=
  decide (T.normTerm p.encode = p.encode)

mutual
/-- **Every occurrence of `?x` in the pattern lies below symbols at which the carrier normalizes
argument-wise only** (`arg`): an application that mentions `?x` is at such a symbol, and so is
every one of its arguments that does. -/
def _root_.Tamalean.Core.GTermPattern.belowArgwise (arg : Sig.FunSym → Bool) (x : TermMetaId) :
    Sig.GTermPattern → Bool
  | .func f args =>
      !(GTermPattern.metasList args).contains x
        || (arg f && GTermPattern.belowArgwiseList arg x args)
  | _ => true

/-- `GTermPattern.belowArgwise` of every pattern of the list. -/
def _root_.Tamalean.Core.GTermPattern.belowArgwiseList (arg : Sig.FunSym → Bool) (x : TermMetaId) :
    List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => p.belowArgwise arg x && GTermPattern.belowArgwiseList arg x ps
end

/-- The public names of a pattern. -/
def _root_.Tamalean.Core.GTermPattern.consts (p : Sig.GTermPattern) : List String :=
  p.leaves.filterMap fun l => match l with
    | .const c => some c
    | _ => none

/-- The terms of a formula's atoms: an action's arguments, an equation's two sides. -/
def _root_.Tamalean.Core.NNFFormula.terms : NNFFormula Sig → List Sig.GTermPattern
  | .atom _ (.action (.Fresh t) _) | .atom _ (.action (.K t) _) | .atom _ (.action (.KU t) _) => [t]
  | .atom _ (.action (.ProtoAction _ args) _) => args
  | .atom _ (.mEq a b) => [a, b]
  | .and l r | .or l r => l.terms ++ r.terms
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => b.terms
  | _ => []

/-- The terms of a constraint the normal form reads: a formula's atoms', a sort condition's, a
node's instance; none of a normal-form condition, an edge or a chain. -/
def Constraint.normTerms : Constraint Sig → List Sig.GTermPattern
  | .formula φ => φ.terms
  | .termCondition c => [condPattern c]
  | .node _ n => n.inst
  | _ => []

/-- **The constraint keeps its normal form under `?x ↦ t` without being renormalized**: every
term of it the normal form reads that mentions `?x` has it below symbols at which the carrier
normalizes argument-wise only, and names every public name of `t`.  Where `t` is its own open
normal form and the carrier invents no fresh atom (`GTheory.freshKept`), such a term in normal
form stays in normal form: the normal form of an argument-wise application is the application of
its arguments' normal forms, and a term whose normal form the reading declines (`normNodeTerm`)
is declined again, since its normal form names nothing new but a public name `t` could give it. -/
def Constraint.keepsNormal (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Bool :=
  c.normTerms.all fun p =>
    !p.metas.contains x || (p.belowArgwise T.argwise x && t.consts.all p.consts.contains)

/-- **A constraint with `?x` replaced by `t`, as the checker writes it**: `Constraint.substitute`,
in normal form (`Constraint.toNormal`) where that changes the constraint, as Tamarin keeps the terms
of its constraint systems normal after it applies a substitution.  A constraint without `?x` stays
as written, and so does one the substitution leaves as it is; one that keeps its normal form
without being renormalized (`Constraint.keepsNormal`) is written as the substitution gives it.
Over a carrier whose constructors have no equations, the substitution as it is. -/
def Constraint.substituteNormal (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Constraint Sig :=
  if T.constructorStructural then c.substitute T x t
  else if !c.termMetas.contains x then c
  else
    let c' := c.substitute T x t
    if c' = c then c
    -- where it stays normal without renormalizing (`Constraint.keepsNormal`), it is not
    else if T.freshKept && c.keepsNormal T x t && openNormal T t then c'
    else c'.toNormal T

/-- **The `substitute x t` reduction**: `?x` does not occur in `t`, and the context has the
equation of `?x` with `t`, in either orientation.  One case: the context with `?x` replaced by
`t` in every other constraint, each that changes in normal form (`Constraint.substituteNormal`).
The equation is one the context records, which stays where it is; or one it has below symbols at
which the carrier normalizes argument-wise (`ctxEqPairs`), which the case then states in
front.  The case has no name the
context lacks, but those of `t` where the case states the equation, so its supply is the
context's, raised above the equation's names there. -/
def checkSubstituteReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  if t.metas.contains x then none
  else if ctx.contains (Constraint.eqTerm (.metaVar x) t)
      || ctx.contains (Constraint.eqTerm t (.metaVar x)) then
    some [(next, ctx.map (Constraint.substituteNormal registry.theory x t))]
  else if (ctxEqPairs registry.theory ctx).any fun e =>
      decide (e = (.metaVar x, t)) || decide (e = (t, .metaVar x)) then
    some [next.case registry.theory [Constraint.eqTerm (.metaVar x) t]
      (ctx.map (Constraint.substituteNormal registry.theory x t))]
  else none

end Tamalean.Core.Refutation.Checker
