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
open normal form (`GFactPattern.normNode`): every term with its metavariables encoded above the
atoms it mentions, normalized, and read back (`Search.normPat`).  A term whose normal form could
fail the shape tests the completeness statements are about keeps its spelling (`normNodeTerm`), so
what the engine writes from a node's facts passes them where the facts do: the normal form is read
where it applies no destructor, has every symbol at its arity and names no metavariable and no
name the term does not.  Over a carrier structural at constructors (`constructorStructural`),
whose normalization is the identity on the terms without destructors, which are all the terms
the checker reads, a term is read as it stands.

The node's own readers stay as they are: they are the rule instance, which the proofs read.

The passes that read a context after its definitions read its terms in normal form the same way
(`resolveNorm`): the solved check's view of a leaf, the search's logged `KU`, the merges and the
ordering of the criteria, and the forbidden patterns.  A definition put into a term can build a
redex no constraint has, `exp(?y, ~x)` with `?y` defined as `'g'^~b`, so the constraints being in
normal form (`Reached.normal`) does not make their terms after the definitions normal.  It does
make a term the definitions leave as it is normal, so the search reads the context's own atoms
(its logged `KU`, its observed and negated actions) in normal form only where the definitions
change them (`resolveOwn`, `View.ownAct`), and as they stand elsewhere.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Normal forms of open terms -/

/-- **The normal form of an open pattern at the offset `off`**: its metavariables encoded as fresh
atoms from `off` up, normalized, and read back.  The offset is above every atom the pattern
mentions. -/
def normPatAt (T : GTheory Sig) (off : Nat) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  GTermPattern.decodeMetas off (T.normTerm (p.encodeMetas off))

/-- The normal form of an open pattern at its own offset, just above every atom it mentions. -/
def normPat (T : GTheory Sig) (p : Sig.GTermPattern) : Sig.GTermPattern :=
  normPatAt T p.freshCeil p

end Tamalean.Core.Refutation.Search

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

mutual
/-- The names of a pattern, fresh and public, as the ground terms they are. -/
def _root_.Tamalean.Core.GTermPattern.leaves : Sig.GTermPattern → List Sig.GTerm
  | .metaVar _ => []
  | .fresh n => [.fresh n]
  | .const s => [.const s]
  | .func _ args => GTermPattern.leavesList args

/-- `GTermPattern.leaves` of every pattern of the list. -/
def _root_.Tamalean.Core.GTermPattern.leavesList : List Sig.GTermPattern → List Sig.GTerm
  | [] => []
  | p :: ps => p.leaves ++ GTermPattern.leavesList ps
end

/-- **A term of a node's fact as the engine reads it**: its open normal form (`Search.normPat`)
where that applies no destructor, has every symbol at its arity, and mentions no metavariable and
no name the term does not, and that is its own normal form, else the term as it stands.  Over a
carrier structural at constructors, the term as it stands.

The open normal form encodes the metavariables above the term's own fresh names, so a normal form
that lost the largest of them is read again from a lower offset; it is taken only where it reads
back as itself there (checked only then: at the same offset it does by idempotence).  So the term
the engine reads is its own reading (`normNodeTerm_idem`). -/
def normNodeTerm (T : GTheory Sig) (t : Sig.GTermPattern) : Sig.GTermPattern :=
  if T.constructorStructural then t else
  let q := Search.normPat T t
  if q.passes (ShapeTest.noDestructor.inf ShapeTest.wellFormed) && q.metas.all t.metas.contains
      && q.leaves.all t.leaves.contains
      && (q.freshCeil == t.freshCeil || Search.normPat T q == q)
  then q else t

/-- A fact pattern with every term read as the engine reads a node's (`normNodeTerm`). -/
def _root_.Tamalean.Core.GFactPattern.normNode (T : GTheory Sig) :
    GFactPattern Sig → GFactPattern Sig
  | .In t => .In (normNodeTerm T t)
  | .Out t => .Out (normNodeTerm T t)
  | .Fr t => .Fr (normNodeTerm T t)
  | .KD t => .KD (normNodeTerm T t)
  | .KU t => .KU (normNodeTerm T t)
  | .ProtoFact s args => .ProtoFact s (args.map (normNodeTerm T))

/-- An action pattern with every term read as the engine reads a node's (`normNodeTerm`). -/
def _root_.Tamalean.Core.GActionPattern.normNode (T : GTheory Sig) :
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

end Tamalean.Core.Refutation.Checker
