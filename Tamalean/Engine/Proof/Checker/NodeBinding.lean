module

import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Proof.Matching.Unify
public import Tamalean.Engine.Normalized.ConstraintLanguage

/-!
# Unifying a new node with its goal

A reduction that adds a node for a goal (the producer of a fact, the origin of an action, the
first step of a chain) takes a rule of the registry and one of its patterns, which has to be the
goal.  The rule's metavariables are its parameters; the goal's are the context's.  Tamarin
unifies the two and applies the unifier to the node it inserts (`solvePremise`, `solveAction`,
`solveChain`, `Theory/Constraint/Solver/Goals.hs`).  `unifyTerm` is that unification, as far as
it is valid for every carrier, in three kinds of step:

* **Binding.**  A parameter of the rule that faces a pattern of the goal is bound to it: the
  node's instance has that pattern at that parameter, and no equation is recorded.  This needs
  nothing of the theory.  The equation of the parameter with the pattern holds, since the step's
  value at the parameter is the pattern's, up to the normalizer; and a pattern in which a
  metavariable is replaced by a pattern of the same value up to the normalizer keeps its value up
  to the normalizer, for every carrier (`GTheory.normFunc_congr`).
  One exception, which is a choice and not a need of the proof: a parameter with a sort (`~x`,
  `$A`, one a side condition of the rule mentions) that faces an application of a function symbol
  keeps its equation.  Tamarin's sorted unification rejects that pair for a term in normal form;
  here the closers decide it, and the ones that compare a name with a term modulo the theory
  read a sorted metavariable and its equation, not a sort condition on an application.
* **Decomposition.**  The equation of two applications of one symbol is the equations of their
  arguments only where the carrier normalizes argument-wise at that symbol (`GTheory.splitsAt`), or
  keeps its arguments at the arity both applications have (`GTheory.splitsPair`).
  Modulo Diffie-Hellman, `exp(?y, ?z) = exp('g', ~a)` does not give `?y = 'g'`: such an equation
  is kept whole, and binds nothing.
* **Clash.**  A parameter bound to one pattern and facing another the theory tells apart from it
  (`GTheory.clashTerm`) has no value: the case is closed.  So is the case of two applications of a
  symbol the carrier normalizes argument-wise at, with different numbers of arguments.

Only a parameter of the rule is ever bound.  A metavariable of the context that faces a pattern
of the rule stays in an equation, which the context's definitions read as its definition
(`ctxDefs`): the context mentions it elsewhere.

What a unification finds is the rule's parameters it bound and the equations it kept
(`Unified`).  The parameters it left unbound are renamed above the context's metavariables
(`Bindings.toSubstOffset`), in the node's instance and in the equations kept
(`Unified.equations`).

The proofs about these definitions are in `NodeBindingSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **An equation of two applications of `f` is the equations of their arguments**: the carrier
normalizes argument-wise at `f`.  It says so itself (`argwise`), or it is structural at
constructors (`constructorStructural`) and `f` is not a destructor. -/
def GTheory.splitsAt (T : GTheory Sig) (f : Sig.FunSym) : Bool :=
  T.argwise f || (T.constructorStructural && !Sig.isDestructor f)

/-- **An equation of `f(xs)` and `f(ys)` is the equations of their arguments**: the carrier splits
at `f` (`splitsAt`), or keeps the arguments of `f` at the arity both have (`GTheory.splitsArgs`). -/
def GTheory.splitsPair (T : GTheory Sig) (f : Sig.FunSym) (m n : Nat) : Bool :=
  T.splitsAt f || (T.splitsArgs f m && T.splitsArgs f n)

end Tamalean.Engine

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What a unification has found**: the rule's parameters it bound, each to a pattern of the
goal, and the equations it kept, each of a pattern of the rule (over the rule's parameters) with
a pattern of the goal. -/
abbrev Unified (Sig : GProtocolSignature) :=
  Bindings Sig × List (Sig.GTermPattern × Sig.GTermPattern)

/-- The pattern is an application of a function symbol. -/
def isApplication : Sig.GTermPattern → Bool
  | .func _ _ => true
  | .metaVar _ | .fresh _ | .const _ => false

/-- **The parameters of a rule that have a sort**: those a side condition of the rule mentions
(`~x` is fresh, `$A` is public). -/
def sortedParams (lr : GLawfulProtocolRule Sig) : List TermMetaId :=
  lr.rule.sideConditions.flatMap (·.metas)

mutual

/-- **Unify a pattern of a rule with a pattern of the goal**, from what was found so far; `none`
when the two cannot be equal.  A parameter is bound to the pattern it faces, unless it is one of
the rule's parameters with a sort (`sorted`) and faces an application, which is kept as an
equation; one already bound must be bound to that pattern, or the two patterns are kept as an
equation, unless the theory tells them apart.  Two applications of one symbol the carrier
normalizes argument-wise at (`GTheory.splitsPair`) are unified argument by argument.  Any other
pair is kept as an equation. -/
def unifyTerm (T : GTheory Sig) (sorted : List TermMetaId) :
    Sig.GTermPattern → Sig.GTermPattern → Unified Sig → Option (Unified Sig)
  | .metaVar x, q, u =>
      match u.1.lookup x with
      | none =>
          if sorted.contains x && isApplication q then some (u.1, (.metaVar x, q) :: u.2)
          else some ((x, q) :: u.1, u.2)
      | some old =>
          if old = q then some u
          else if T.clashTerm old q then none
          else some (u.1, (.metaVar x, q) :: u.2)
  | .fresh n, .fresh m, u => if n = m then some u else some (u.1, (.fresh n, .fresh m) :: u.2)
  | .const c, .const d, u => if c = d then some u else some (u.1, (.const c, .const d) :: u.2)
  | .func f xs, .func g ys, u =>
      if f = g ∧ T.splitsPair f xs.length ys.length = true then unifyTermList T sorted xs ys u
      else some (u.1, (.func f xs, .func g ys) :: u.2)
  | l, r, u => some (u.1, (l, r) :: u.2)

/-- `unifyTerm`, argument by argument; `none` for two lists of different lengths. -/
def unifyTermList (T : GTheory Sig) (sorted : List TermMetaId) :
    List Sig.GTermPattern → List Sig.GTermPattern → Unified Sig → Option (Unified Sig)
  | [], [], u => some u
  | x :: xs, y :: ys, u => (unifyTerm T sorted x y u).bind (unifyTermList T sorted xs ys)
  | _, _, _ => none

end

/-- **Unify a fact pattern of a rule with a fact of the goal**: two facts of one kind are equal
exactly when their arguments are, for every carrier (`GTheory.normFact_eq`). -/
def unifyFact (T : GTheory Sig) (sorted : List TermMetaId) :
    GFactPattern Sig → GFactPattern Sig → Option (Unified Sig)
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b | .K a, .K b => unifyTerm T sorted a b ([], [])
  | .ProtoFact s as, .ProtoFact t bs =>
      if s = t then unifyTermList T sorted as bs ([], []) else none
  | _, _ => none

/-- **Unify an action pattern of a rule with an action of the goal** (`unifyFact`, for
actions). -/
def unifyAction (T : GTheory Sig) (sorted : List TermMetaId) :
    GActionPattern Sig → GActionPattern Sig → Option (Unified Sig)
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => unifyTerm T sorted a b ([], [])
  | .ProtoAction s as, .ProtoAction t bs =>
      if s = t then unifyTermList T sorted as bs ([], []) else none
  | _, _ => none

/-- **The equations a unification leaves**, in the order of the rule's pattern: each equation
kept, with the rule's parameters replaced by what they are bound to, or renamed above `off`.  An
equation of a pattern with itself is dropped. -/
def Unified.equations (u : Unified Sig) (off : Nat) : Ctx Sig :=
  u.2.reverse.filterMap fun e =>
    let l := e.1.subst (u.1.toSubstOffset off)
    if l = e.2 then none else some (Constraint.eqTerm l e.2)

end Tamalean.Engine.Refutation.Checker
