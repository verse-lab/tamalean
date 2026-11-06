module

public import Tamalean.Engine.Proof.Constraints.OpenEquality
public import Tamalean.Engine.Proof.Constraints.Constraint

/-!
# Rewriting a term of a context into its normal form

The checker writes what a reduction adds, and every constraint a substitution changes, in normal
form (`Constraint.toNormal`, `ConstraintNormal.lean`), but a term whose normal form applies a
destructor or breaks an arity stays as written (`normNodeTerm`), and so does what is in it: where
an equation between exponents was solved for a metavariable (`Reduction.solveFor`), the solution
is a product with an inverse, and a later substitution leaves `'g'^(~a·((~b·~c)·~a⁻¹)·~b⁻¹)` in
such a term where `'g'^~c` is meant.  Every reader that compares patterns as written then misses
what it would see on the normal form.

Tamarin has no such term to simplify: it keeps every term of a constraint system in normal form.
A rule instance is an instance of a variant of its rule, equations are solved by unification
modulo AC, a substitution that would create a term that is not a normal form is dropped from the
equation store (`substCreatesNonNormalTerms`, which `solveTermEqs` hands to the store's
simplification, `Theory/Constraint/Solver/Reduction.hs`), and a system with such a term in a node
is contradictory (`hasNonNormalTerms`, `Theory/Constraint/Solver/Contradictions.hs`).  Here the
semantics normalizes, so a term that is not a normal form is no contradiction, and rewriting it
is sound.

`Reduction.normalize p q` is that step (`checkNormalizeReduction`): where the open patterns `p`
and `q` are equal modulo the theory (`openEq`), and every metavariable of `q` is one of `p`, its
one case is the context with every occurrence of `p` replaced by `q` (`Constraint.replaceP`), each
constraint that changes written in normal form, as the checker writes every constraint
(`Constraint.replaceNormal`).
The search gives the normal form of `p` for `q`; the check asks only that the two are equal, so
the step rewrites a term into any term of its value.

**What is rewritten.**  Every pattern a constraint has: a fact's, a sort condition's, a chain's
two terms, each entry of a node's instance, and every atom of a formula, under every binder.
`substitute` leaves a formula whose binder would capture the replacement, because the equation
it rests on holds under the context's valuation only.  The equality here holds under every
valuation, so it holds under the valuation a binder updates, and nothing is captured.  For the
same reason no equation is set apart: one whose side is rewritten says what it said.

**What is not.**  The normal-form condition `irreducible p₀` is about the pattern as written:
the instance of `p₀` under the normal forms of the valuation's values.  Replacing a subterm by
one of equal value changes which term the condition says is a normal form, and no law of the
carrier makes an instance of `q` a normal form where an instance of `p` is one.  It is never
rewritten, and neither is the condition up to the arrangement of AC factors (`irreducibleAC p₀`),
whose canonical arrangement a replacement changes too.

**What the step does not reach.**  A node's premise is its rule's pattern under its instance
(`Node.premise?`), which the context stores nowhere.  The entries of the instance are rewritten,
and with them every term inside one; a term that the rule's own pattern builds over the instance
is not, as it has no place in the context.

**Normal.**  An open pattern is normal when its encoding, every metavariable a fresh atom above
the atoms it mentions, is a normal form of the carrier (`openNormal`).  `exp(?Y, ~a)` is normal;
with `exp('g', ~b)` substituted for `?Y` it is not.  So a later substitution can make a term
reducible again, and the step is taken again.

The proofs about these definitions are in `NormalizeSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The open pattern is normal**: its encoding, every metavariable a fresh atom above the atoms
it mentions, is a normal form of the carrier. -/
def openNormal (T : GTheory Sig) (p : Sig.GTermPattern) : Bool :=
  decide (T.normTerm (p.encodeMetas p.freshCeil) = p.encodeMetas p.freshCeil)

/-- **A formula with every occurrence of `p` replaced by `q`**, in every atom and under every
binder. -/
def replaceFormula (p q : Sig.GTermPattern) : NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b (.action A i) => .atom b (.action (A.replaceP p q) i)
  | .atom b (.mEq l r) => .atom b (.mEq (l.replaceP p q) (r.replaceP p q))
  | .atom b (.tLt i j) => .atom b (.tLt i j)
  | .atom b (.tEq i j) => .atom b (.tEq i j)
  | .and l r => .and (replaceFormula p q l) (replaceFormula p q r)
  | .or l r => .or (replaceFormula p q l) (replaceFormula p q r)
  | .allM s x b => .allM s x (replaceFormula p q b)
  | .exM s x b => .exM s x (replaceFormula p q b)
  | .allT i b => .allT i (replaceFormula p q b)
  | .exT i b => .exT i (replaceFormula p q b)

/-- **The node with every occurrence of `p` replaced by `q` in its instance**: the pattern of
each parameter, rewritten.  The rule and the positions stay.  A term that the rule's own pattern
builds over the instance is no term of the instance, and is not reached. -/
def Node.replaceP (p q : Sig.GTermPattern) (n : Node Sig) : Node Sig :=
  { n with inst := n.inst.map (·.replaceP p q) }

/-- **A constraint with every occurrence of `p` replaced by `q`**, in every pattern it has: a
fact's, a sort condition's, a chain's two terms, a node's instance, and a formula's
(`replaceFormula`).  A normal-form condition, strict or up to the arrangement of AC factors, is
left as it is: it is about its pattern as written.  An edge, a chain by positions and a step's
rule name no term. -/
def Constraint.replaceP (p q : Sig.GTermPattern) : Constraint Sig → Constraint Sig
  | .formula φ => .formula (replaceFormula p q φ)
  | .termCondition (.isFresh t) => .termCondition (.isFresh (t.replaceP p q))
  | .termCondition (.isConst t) => .termCondition (.isConst (t.replaceP p q))
  | .node s n => .node s (n.replaceP p q)
  | .edge s k u l => .edge s k u l
  | .chain s k u l => .chain s k u l
  | .irreducible p₀ => .irreducible p₀
  | .irreducibleAC p₀ => .irreducibleAC p₀

/-- **A constraint with `p` replaced by `q`, as the checker writes it**: in normal form
(`Constraint.toNormal`) where the replacement changes it, as every constraint the checker writes. -/
def Constraint.replaceNormal (T : GTheory Sig) (p q : Sig.GTermPattern) (c : Constraint Sig) :
    Constraint Sig :=
  let c' := c.replaceP p q
  if c' = c then c else c'.toNormal T

/-- **The `normalize p q` reduction**: every metavariable of `q` is one of `p`, and `p` and `q`
are equal modulo the theory (`openEq`).  One case: the context with every occurrence of `p`
replaced by `q`, each constraint that changes in normal form (`Constraint.replaceNormal`).  The
case has no name the context lacks, so its supply is the context's. -/
def checkNormalizeReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (p q : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  let T := registry.theory
  if q.metas.all (p.metas.contains ·) && openEq T p q then
    some [(next, ctx.map (Constraint.replaceNormal T p q))]
  else none

end Tamalean.Core.Refutation.Checker
