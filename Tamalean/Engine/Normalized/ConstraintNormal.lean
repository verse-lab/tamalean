module

public import Tamalean.Engine.Normalized.ConstraintLanguage
public import Tamalean.Engine.Normalized.NodeNormal

/-!
# A constraint in normal form

The checker writes every constraint a reduction adds (`Supply.case`) and every constraint a
substitution changes (`Constraint.substituteNormal`) in normal form, and the tactics start from the goal's context in normal form, as Tamarin keeps every
term of a constraint system normal:
each term in its open normal form, with the arguments of an AC symbol in the carrier's order
(`normNodeTerm`, which keeps a term whose normal form would apply a destructor, break an arity,
or name a metavariable or a name the term does not).  So two spellings of one value that the
context writes are one pattern.

Two exceptions, by design:
* a normal-form condition (`irreducible`, `irreducibleAC`) stays as written: it says that the term
  as written is in normal form, and a later substitution must be able to falsify it
  (`irreducibleClash`);
* an atom of a formula that mentions a variable a binder of the formula binds keeps the variable
  where it stands: normalizing the term over it can drop the variable from a guard
  (`verify(sign(x, k), x, pk(k))` is `true`; under xor, `x ⊕ x` is `0`).  Its largest subterms
  that mention no such variable are written in normal form (`GTermPattern.normFree`), and the
  instances of the atom are written in normal form when an opening or an instantiation adds them.

Over a carrier whose constructors have no equations (`GTheory.constructorStructural`) the
normalizer is the identity on the terms the checker writes, and nothing is computed.

A constraint and its normal form hold together, and the normal form names no metavariable the
constraint does not (`ConstraintNormalSound.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual
/-- **A term over variables of `bound`, its largest subterms without one in normal form**
(`normNodeTerm`): a term that mentions no variable of `bound` is read in normal form; one that
mentions one keeps its head and its variables, its arguments read so in turn. -/
def _root_.Tamalean.Spec.GTermPattern.normFree (T : GTheory Sig) (bound : List TermMetaId) :
    Sig.GTermPattern → Sig.GTermPattern
  | .func f args =>
      if (GTerm.metasList args).any bound.contains then
        .func f (Tamalean.Spec.GTermPattern.normFreeList T bound args)
      else normNodeTerm T (.func f args)
  | .metaVar m =>
      if (GTermPattern.metaVar m : Sig.GTermPattern).metas.any bound.contains then .metaVar m
      else normNodeTerm T (.metaVar m)
  | .fresh n => normNodeTerm T (.fresh n)
  | .const s => normNodeTerm T (.const s)

/-- `GTermPattern.normFree` of every pattern of the list. -/
def _root_.Tamalean.Spec.GTermPattern.normFreeList (T : GTheory Sig)
    (bound : List TermMetaId) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => p.normFree T bound :: Tamalean.Spec.GTermPattern.normFreeList T bound ps
end

/-- An action over variables of `bound`, its largest subterms without one in normal form. -/
def _root_.Tamalean.Spec.GActionPattern.normFree (T : GTheory Sig)
    (bound : List TermMetaId) : GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (GTermPattern.normFree T bound t)
  | .K t => .K (GTermPattern.normFree T bound t)
  | .KU t => .KU (GTermPattern.normFree T bound t)
  | .ProtoAction a args => .ProtoAction a (args.map (GTermPattern.normFree T bound))

/-- **An atom in normal form**, but for the variables of `bound`: each term with its largest
subterms that mention no variable of `bound` in normal form (`GTermPattern.normFree`).  A term
that mentions none is so in normal form (`normNodeTerm`); in one that mentions one, the variable
stays where it is, so a guard keeps it. -/
def _root_.Tamalean.Engine.FormulaAtom.toNormal (T : GTheory Sig) (bound : List TermMetaId) :
    FormulaAtom Sig → FormulaAtom Sig
  | .action A i => .action (A.normFree T bound) i
  | .mEq l r => .mEq (l.normFree T bound) (r.normFree T bound)
  | .tLt i j => .tLt i j
  | .tEq i j => .tEq i j

/-- **A formula in normal form**: every atom in normal form, but for the variables bound in scope
(`bound`, extended at each message binder), which stay where they are, with the largest subterms
that mention none in normal form (`FormulaAtom.toNormal`). -/
def _root_.Tamalean.Engine.NNFFormula.toNormal (T : GTheory Sig) (bound : List TermMetaId) :
    NNFFormula Sig → NNFFormula Sig
  | .tt => .tt
  | .ff => .ff
  | .atom b a => .atom b (a.toNormal T bound)
  | .and l r => .and (l.toNormal T bound) (r.toNormal T bound)
  | .or l r => .or (l.toNormal T bound) (r.toNormal T bound)
  | .allM k x f => .allM k x (f.toNormal T (x :: bound))
  | .exM k x f => .exM k x (f.toNormal T (x :: bound))
  | .allT i f => .allT i (f.toNormal T bound)
  | .exT i f => .exT i (f.toNormal T bound)

/-- A sort condition in normal form. -/
def _root_.Tamalean.Spec.GTermCondition.toNormal (T : GTheory Sig) :
    GTermCondition Sig.toGTermSignature → GTermCondition Sig.toGTermSignature
  | .isFresh t => .isFresh (normNodeTerm T t)
  | .isConst t => .isConst (normNodeTerm T t)

/-- A node with its instance in normal form. -/
def Node.toNormal (T : GTheory Sig) (n : Node Sig) : Node Sig :=
  { n with inst := n.inst.map (normNodeTerm T) }

/-! ## Terms the normalizer leaves as they are

An application of a symbol at which the carrier normalizes argument-wise (`GTheory.argwise`) to
normal forms is a normal form, and the normalizer fixes names and the metavariables, which the
open normal form reads as names. So a term with no application at another symbol is its own
normal form, and the checker writes it as it is without normalizing it. -/

mutual
/-- A pattern whose instance under a valuation of normal forms is a normal form: a
metavariable, a name, or an application at an argument-wise symbol of such patterns. -/
def evalNormal (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => T.argwise f && evalNormalList T args

/-- `evalNormal` on a list of patterns. -/
def evalNormalList (T : GTheory Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => evalNormal T p && evalNormalList T ps

end

/-- `evalNormal` of every term of the action. -/
def _root_.Tamalean.Spec.GActionPattern.argwiseOnly (T : GTheory Sig) :
    GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => evalNormal T t
  | .ProtoAction _ args => evalNormalList T args

/-- `evalNormal` of every term of the formula's atoms. -/
def _root_.Tamalean.Engine.NNFFormula.argwiseOnly (T : GTheory Sig) : NNFFormula Sig → Bool
  | .atom _ (.action A _) => A.argwiseOnly T
  | .atom _ (.mEq l r) => evalNormal T l && evalNormal T r
  | .and l r | .or l r => l.argwiseOnly T && r.argwiseOnly T
  | .allM _ _ f | .exM _ _ f | .allT _ f | .exT _ f => f.argwiseOnly T
  | _ => true

/-- **Every application in a term the checker writes in normal form is at a symbol at which the
carrier normalizes argument-wise**: in a formula's atoms, a sort condition and a node's
instance. -/
def Constraint.argwiseOnly (T : GTheory Sig) : Constraint Sig → Bool
  | .formula φ | .solved φ => φ.argwiseOnly T
  | .termCondition (.isFresh t) | .termCondition (.isConst t) => evalNormal T t
  | .node _ n => evalNormalList T n.inst
  | _ => true

/-- **A constraint in normal form**: a formula's atoms, but for the variables bound in them (their
largest subterms that mention none in normal form, `NNFFormula.toNormal`), a sort condition, a
node's instance; a normal-form condition, an edge and a chain as they are.  The
identity over a carrier whose constructors have no equations, and on a constraint whose terms
apply symbols at which the carrier normalizes argument-wise only (`Constraint.argwiseOnly`),
which are their own normal forms. -/
def Constraint.toNormal (T : GTheory Sig) (c : Constraint Sig) : Constraint Sig :=
  if T.constructorStructural || c.argwiseOnly T then c else
  match c with
  | .formula φ => .formula (φ.toNormal T [])
  | .solved φ => .solved (φ.toNormal T [])
  | .termCondition c => .termCondition (c.toNormal T)
  | .node s n => .node s (n.toNormal T)
  | c => c

/-- Every constraint of the context is in normal form (`Constraint.toNormal` leaves it as it
is). -/
def ctxNormalB (T : GTheory Sig) (ctx : Ctx Sig) : Bool :=
  ctx.all fun c => c.toNormal T == c

/-- **A context in normal form**: each of its constraints in normal form (`Constraint.toNormal`),
in order.  The tactics start every search and every step tactic from the goal's context so, the
seed of a lemma among them (`normalizeLeafGoal`, `normalSeed?`), as Tamarin keeps every term of a
constraint system in normal form; over a carrier whose constructors have no equations it is the
context as it is. -/
abbrev Ctx.toNormal (T : GTheory Sig) (ctx : Ctx Sig) : Ctx Sig :=
  ctx.map (Constraint.toNormal T)

/-- **The context has the constraint as given, or in normal form** (`Constraint.toNormal`), as the
checker writes what a case adds (`Supply.case`) and what a substitution rewrites
(`Constraint.substituteNormal`). -/
def Ctx.containsNormal (T : GTheory Sig) (ctx : Ctx Sig) (c : Constraint Sig) : Bool :=
  ctx.contains c || ctx.contains (c.toNormal T)

end Tamalean.Engine.Refutation.Checker

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (normFree normFreeList)
end Tamalean.Spec.GTerm

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GAction
export Tamalean.Spec.GActionPattern (normFree argwiseOnly)
end Tamalean.Spec.GAction
