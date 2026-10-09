import Tamalean.Engine.Proof.Constraints.Irreducible
import Tamalean.Engine.Normalized.FormulaInst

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
  Diffie–Hellman, `irreducible (exp(?x, ?y))` next to `?x = exp('g', ?z)` is left as it is;
* **a formula in which the replacement would be captured**: `?x` free below a binder of a
  variable of `t` (`NNFFormula.captureFree`).  It is left as it is, and not a reason to reject
  the reduction: a context's formulas bind variables of their own, and one clash should not keep
  `?x` in every fact and node of the context.  The defining equation stays, so a reader that
  resolves definitions still reads such a formula as it did.

Constraints that name no term (`edge`, `ruleAt`) are untouched: an edge is two positions of two
nodes' rules, and a premise it solves is that position under the substituted instance
(`Node.subst`).

The proofs about these definitions are in `SubstituteSound.lean`.
-/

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
An edge and a step's rule name no term. -/
def Constraint.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Constraint Sig → Constraint Sig
  | .formula φ => .formula (substFormula x t φ)
  | .frPremise n s => .frPremise (n.subst (substAt x t)) s
  | .factInState F s => .factInState (F.subst (substAt x t)) s
  | .premiseAt F s => .premiseAt (F.subst (substAt x t)) s
  | .termCondition c => .termCondition (c.subst (substAt x t))
  | .ruleAt r s => .ruleAt r s
  | .conclusionAt F s => .conclusionAt (F.subst (substAt x t)) s
  | .kdChain a c b s => .kdChain (a.subst (substAt x t)) c (b.subst (substAt x t)) s
  | .node s n => .node s (n.subst (substAt x t))
  | .edge s k u l => .edge s k u l
  | .irreducible p =>
      if evalNormal T t then .irreducible (p.subst (substAt x t)) else .irreducible p

/-! ### EXPERIMENT: a constraint that does not mention `?x` is left as the term it is -/

mutual
/-- `?x` occurs in the pattern. -/
def patMentions (x : TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar m => m == x
  | .concrete _ => false
  | .func _ args => patMentionsList x args
/-- `patMentions`, in one of the patterns. -/
def patMentionsList (x : TermMetaId) : List Sig.GTermPattern → Bool
  | [] => false
  | p :: ps => patMentions x p || patMentionsList x ps
end

/-- `?x` occurs in the formula, bound or free. -/
def formulaMentions (x : TermMetaId) : NNFFormula Sig → Bool
  | .tt | .ff => false
  | .atom _ (.action (.Fresh a) _) | .atom _ (.action (.K a) _) | .atom _ (.action (.KU a) _) =>
      patMentions x a
  | .atom _ (.action (.ProtoAction _ as) _) => patMentionsList x as
  | .atom _ (.mEq a b) => patMentions x a || patMentions x b
  | .atom _ (.tLt _ _) | .atom _ (.tEq _ _) => false
  | .and l r | .or l r => formulaMentions x l || formulaMentions x r
  | .allM _ _ b | .exM _ _ b | .allT _ b | .exT _ b => formulaMentions x b

/-- `?x` occurs in a pattern of the constraint. -/
def Constraint.mentions (x : TermMetaId) : Constraint Sig → Bool
  | .formula φ => formulaMentions x φ
  | .frPremise a _ | .termCondition (.isFresh a) | .termCondition (.isConst a)
  | .irreducible a => patMentions x a
  | .factInState F _ | .premiseAt F _ | .conclusionAt F _ =>
      match F with
      | .In a | .Out a | .Fr a | .KD a | .KU a => patMentions x a
      | .ProtoFact _ as => patMentionsList x as
  | .kdChain a _ b _ => patMentions x a || patMentions x b
  | .node _ n => patMentionsList x n.inst
  | .ruleAt _ _ | .edge _ _ _ _ => false

/-- A constraint with `?x` replaced by `t` if it mentions `?x`, and the constraint itself, not a
copy of it, otherwise. -/
def Constraint.substituteShared (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Constraint Sig :=
  if c.mentions x then c.substitute T x t else c

/-- EXPERIMENT: the context with `?x` replaced by `t`, or `none` when no constraint of it
mentions `?x`: the part of the context below the last constraint that mentions `?x` is the list
it was, not a copy of it. -/
def substituteCtx? (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Ctx Sig → Option (Ctx Sig)
  | [] => none
  | c :: cs =>
      match substituteCtx? T x t cs with
      | some cs' => some (Constraint.substituteShared T x t c :: cs')
      | none => if c.mentions x then some (c.substitute T x t :: cs) else none

/-- EXPERIMENT: `ctx.map (Constraint.substituteShared T x t)`, sharing the unchanged tail. -/
def substituteCtx (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Ctx Sig :=
  (substituteCtx? T x t ctx).getD ctx

/-- **The `substitute x t` reduction**: `?x` does not occur in `t`, and the context has the
equation of `?x` with `t`, in either orientation.  One case: the context with `?x` replaced by
`t` in every other constraint (`Constraint.substitute`).  The equation is one the context
records, which stays where it is; or one it has below symbols at which the carrier normalizes
argument-wise (`ctxEqPairs`), which the case then states in front. -/
def checkSubstituteReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  if t.metas.contains x then none
  else if ctx.contains (Constraint.eqTerm (.metaVar x) t)
      || ctx.contains (Constraint.eqTerm t (.metaVar x)) then
    some [substituteCtx registry.theory x t ctx]
  else if (ctxEqPairs registry.theory ctx).any fun e =>
      decide (e = (.metaVar x, t)) || decide (e = (t, .metaVar x)) then
    some [Constraint.eqTerm (.metaVar x) t :: substituteCtx registry.theory x t ctx]
  else none

end Tamalean.Core.Refutation.Checker
