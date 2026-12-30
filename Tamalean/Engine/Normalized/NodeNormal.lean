module

public import Tamalean.Engine.Normalized.Node
public import Tamalean.Engine.Theory.Theory
public import Tamalean.Engine.Syntax.Shape

/-!
# A node's facts in normal form

A node records its rule and its instance (`Node`); its premises, conclusions and actions are the
rule's patterns under the instance (`Node.premise?`, `Node.actions`), which spell a term the
rule's own pattern builds over the instance as it stands: `Y^x` with `Y ↦ 'g'^~y` is the tower
`exp(exp('g', ~y), x)`, though the carrier's normal form of every value is `'g'^(~y·x)`.  The
meaning of a node is up to the carrier's normalizer (`Constraint.holds`), so the engine may read
its facts in normal form instead, as Tamarin's constraint systems keep every term normal.  Where
the checker and the search unify a goal with a node's fact or compare two, they read the fact's
open normal form (`GFactPattern.normNode`): every term with its names and metavariables encoded
as the normalizer's atoms, normalized, and read back (`Search.normPat`).  A term whose normal
form could fail the shape tests the completeness statements are about keeps its spelling
(`normNodeTerm`), so what the engine writes from a node's facts passes them where the facts do:
the normal form is read where it applies no destructor, has every symbol at its arity and names
no metavariable and no name the term does not.  Over a carrier structural at constructors (`constructorStructural`),
whose normalization is the identity on the terms without destructors, which are all the terms
the checker reads, a term is read as it stands.

The node's own readers stay as they are: they are the rule instance, which the proofs read.

The passes that read a context after its definitions read its terms in normal form the same way
(`resolveNorm`): the solved check's view of a leaf, the search's logged `KU`, the merges and the
ordering of the criteria, and the forbidden patterns.  A definition put into a term can build a
redex no constraint has, `exp(?y, ~x)` with `?y` defined as `'g'^~b`, so reading the constraints
in normal form does not make their terms after the definitions normal.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Search

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Normal forms of open terms -/

/-- **The normal form of an open pattern**: its atoms, names and metavariables, encoded as the
normalizer's atoms (`GTermPattern.encode`), normalized, and read back (`GTermPattern.decode`).
The encoding does not depend on the pattern, so a subterm is normalized as it is encoded inside
the whole term, and the normal form is its own normal form. -/
def normPat (T : GTheory Sig) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  GTermPattern.decode (T.normTerm p.encode)

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

mutual
/-- The names of a pattern, fresh and public, as the ground terms they are. -/
def _root_.Tamalean.Spec.GTermPattern.leaves : Sig.GTermPattern → List Sig.GTerm
  | .metaVar _ => []
  | .fresh n => [.fresh n]
  | .const s => [.const s]
  | .func _ args => Tamalean.Spec.GTermPattern.leavesList args

/-- `GTermPattern.leaves` of every pattern of the list. -/
def _root_.Tamalean.Spec.GTermPattern.leavesList : List Sig.GTermPattern → List Sig.GTerm
  | [] => []
  | p :: ps => p.leaves ++ Tamalean.Spec.GTermPattern.leavesList ps
end

/-- **The normal form `q` of `t` is taken for it**: it applies no destructor, has every symbol at
its arity, and mentions no metavariable and no name `t` does not. -/
@[nospecialize] def normAccepts (q t : Sig.GTermPattern) : Bool :=
  q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) && q.metas.all t.metas.contains
    && q.leaves.all t.leaves.contains

/-- The open normal form of an atom `t` where it is taken for it (`normAccepts`), else `t`. -/
def normAtom (T : GTheory Sig) (t : Sig.GTermPattern) : Sig.GTermPattern :=
  let q := Search.normPat T t
  if normAccepts q t then q else t

mutual
/-- **A term read in normal form where the reading takes it**: its open normal form
(`Search.normPat`) where that is taken for it (`normAccepts`), else, at an application, the
application of its head to its arguments read so in turn, and an atom as it stands.  The normal
form is computed once, and the arguments are read only where it is not taken: the branch is
written out, since an argument of a function is computed before the call. -/
def normBelow (T : GTheory Sig) : Sig.GTermPattern → Sig.GTermPattern
  | .func f args =>
      let q := Search.normPat T (.func f args)
      if normAccepts q (.func f args) then q else .func f (normBelowList T args)
  | .metaVar m => normAtom T (.metaVar m)
  | .fresh n => normAtom T (.fresh n)
  | .const c => normAtom T (.const c)

/-- `normBelow` of every term of the list. -/
def normBelowList (T : GTheory Sig) : List Sig.GTermPattern → List Sig.GTermPattern
  | [] => []
  | p :: ps => normBelow T p :: normBelowList T ps
end

/-- **A term of a node's fact as the engine reads it**: its open normal form (`Search.normPat`)
where that applies no destructor, has every symbol at its arity, and mentions no metavariable and
no name the term does not; else, at an application, its head over its arguments read so in turn
(`normBelow`).  Over a carrier structural at constructors, the term as it stands.  The open normal
form is its own (`normPat_idem`), and an application whose normal form is not taken keeps it so
with its arguments read, so the term the engine reads is its own reading (`normNodeTerm_idem`). -/
def normNodeTerm (T : GTheory Sig) (t : Sig.GTermPattern) : Sig.GTermPattern :=
  if T.constructorStructural then t else normBelow T t

/-- A fact pattern with every term read as the engine reads a node's (`normNodeTerm`). -/
def _root_.Tamalean.Spec.GFactPattern.normNode (T : GTheory Sig) :
    GFactPattern Sig → GFactPattern Sig
  | .In t => .In (normNodeTerm T t)
  | .Out t => .Out (normNodeTerm T t)
  | .Fr t => .Fr (normNodeTerm T t)
  | .KD t => .KD (normNodeTerm T t)
  | .KU t => .KU (normNodeTerm T t)
  | .K t => .K (normNodeTerm T t)
  | .ProtoFact s args => .ProtoFact s (args.map (normNodeTerm T))

/-- An action pattern with every term read as the engine reads a node's (`normNodeTerm`). -/
def _root_.Tamalean.Spec.GActionPattern.normNode (T : GTheory Sig) :
    GActionPattern Sig → GActionPattern Sig
  | .Fresh t => .Fresh (normNodeTerm T t)
  | .K t => .K (normNodeTerm T t)
  | .KU t => .KU (normNodeTerm T t)
  | .ProtoAction a args => .ProtoAction a (args.map (normNodeTerm T))

namespace Node

/-- The premise of the node at position `l`, in normal form. -/
def premiseN? (T : GTheory Sig) (n : Node Sig) (l : Nat) : Option (GFactPattern Sig) :=
  (n.premise? l).map (·.normNode T)

/-- The conclusion of the node at position `k`, in normal form. -/
def conclusionN? (T : GTheory Sig) (n : Node Sig) (k : Nat) : Option (GFactPattern Sig) :=
  (n.conclusion? k).map (·.normNode T)

/-- The actions the node logs, in normal form. -/
def actionsN (T : GTheory Sig) (n : Node Sig) : List (GActionPattern Sig) :=
  n.actions.map (·.normNode T)

end Node

end Tamalean.Engine.Refutation.Checker

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GTerm
export Tamalean.Spec.GTermPattern (leaves leavesList)
end Tamalean.Spec.GTerm

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GFact
export Tamalean.Spec.GFactPattern (normNode)
end Tamalean.Spec.GFact

-- Dot notation on a pattern whose type reads as the general one (a constructor
-- applied, a match) finds these definitions there too.
namespace Tamalean.Spec.GAction
export Tamalean.Spec.GActionPattern (normNode)
end Tamalean.Spec.GAction
