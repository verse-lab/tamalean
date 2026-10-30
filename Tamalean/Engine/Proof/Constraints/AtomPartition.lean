module

public import Tamalean.Engine.Proof.Constraints.AtomDistinct

/-!
# Splitting an equation over nonces on the ways to identify them

An equation between terms over fresh names, such as `(g^y₁)^x₁ = (g^y₂)^x₂`, holds exactly for
certain identifications of the names: here `x₁ = x₂ ∧ y₁ = y₂` or `x₁ = y₂ ∧ y₁ = x₂` (or all
four equal).  Tamarin finds them as the unifiers modulo the theory.  Tamalean enumerates the
identifications, keeps those under which the two sides are equal modulo the theory (`openEq`),
and branches on them (`Reduction.splitAtoms`).  An identification that is not kept cannot be
the one the valuation induces: with distinct names in distinct classes the open comparison is
exact (`openEq_of_freshInjective`).  If none is kept, the equation is contradictory and the
node closes.

An identification is an **assignment**: each metavariable, in order, is mapped to itself (it
opens a class) or to an earlier representative.  The assignments are exactly the partitions,
each written once with its first element as representative.  The one combinatorial fact needed
is that the assignment a valuation induces — each metavariable to the first earlier one with
the same value — is among the enumerated ones (`assignments_complete`).

The proofs about these definitions are in `AtomPartitionSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Assignments -/

section Assignments

variable {α β : Type} [DecidableEq α]

/-- The representatives of an assignment: the elements assigned to themselves. -/
def repsOf (A : List (α × α)) : List α :=
  A.filterMap fun p => if p.1 = p.2 then some p.1 else none

/-- Extend `A` by every assignment of the remaining elements, each to itself or to a current
representative. -/
def assignAux : List (α × α) → List α → List (List (α × α))
  | A, [] => [A]
  | A, m :: rest => (m :: repsOf A).flatMap fun r => assignAux (A ++ [(m, r)]) rest

/-- All identifications of the elements of a list. -/
def assignments (ms : List α) : List (List (α × α)) := assignAux [] ms

end Assignments

/-! ## Representatives -/

/-- The representative an assignment gives a metavariable (itself when unassigned). -/
def repOf (A : List (TermMetaId × TermMetaId)) (m : TermMetaId) : TermMetaId :=
  match A.find? (fun p => decide (p.1 = m)) with
  | some p => p.2
  | none => m

/-- The substitution sending every metavariable to its representative. -/
def assignSubst (A : List (TermMetaId × TermMetaId)) : TermMetaId → Sig.GTermPattern :=
  fun m => .metaVar (repOf A m)

/-- Insert by index. -/
def insertByVal (m : TermMetaId) : List TermMetaId → List TermMetaId
  | [] => [m]
  | x :: xs => if m.val ≤ x.val then m :: x :: xs else x :: insertByVal m xs

/-- Sort by index (so that each class's representative is its oldest metavariable, the one
the context's definitions resolve the class to). -/
def sortByVal : List TermMetaId → List TermMetaId
  | [] => []
  | x :: xs => insertByVal x (sortByVal xs)

/-! ## The identifications an equation admits -/

/-- An assignment fits `l = r` if the two sides are equal under it (modulo the theory) and it
identifies no two metavariables the context knows to be distinct. -/
def assignmentFits (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (ms : List TermMetaId)
    (l r : Sig.GTermPattern) (A : List (TermMetaId × TermMetaId)) : Bool :=
  (ms.all fun a => ms.all fun b =>
      !knownDistinct defs n neqs a b || decide (repOf A a ≠ repOf A b))
    && openEq T (l.subst (assignSubst A)) (r.subst (assignSubst A))

/-- The metavariables of an equation, oldest first. -/
def eqMetas (l r : Sig.GTermPattern) : List TermMetaId :=
  sortByVal (l.metas ++ r.metas).eraseDups

/-- The identifications of the metavariables of `l = r` that fit it, when every one of them
denotes a fresh name and no side mentions one; `none` otherwise. -/
def fittingAssignments (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (neqs : List (Sig.GTermPattern × Sig.GTermPattern)) (fresh : List TermMetaId)
    (l r : Sig.GTermPattern) : Option (List (List (TermMetaId × TermMetaId))) :=
  let ms := eqMetas l r
  if l.freshCeil == 0 && r.freshCeil == 0 && ms.all (fresh.contains ·) then
    some ((assignments ms).filter (assignmentFits T defs n neqs ms l r))
  else none

end Tamalean.Core.Refutation.Checker
