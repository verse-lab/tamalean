module

public import Tamalean.Engine.Proof.Checker.Substitute

/-!
# Substituting a definition named by its position

`Reduction.substitute x t pos` names the definition by value: the plan carries the term `t`, and
the checker looks for the equation of `?x` with `t` in the context (`checkSubstituteReduction`).
It compares the constraint at `pos` with that equation in both orientations by the decision
procedure of constraint equality (`isSubstEquation`), which costs the kernel a traversal of both
even when they are equal; and where that constraint is not the equation, because the equation
sits below a pair at `pos`, it compares every constraint of the context with it before it looks
below.

`checkSubstituteAt x pos` names the definition by position only.  It takes the constraint at
`pos` apart: an equation with `?x` on one side defines `?x` as the other side
(`Constraint.definitionOf?`).  Nothing is compared, the plan carries no term, and the reduction
returns the term it read with its case.  Where it returns a term and a case,
`checkSubstituteReduction` returns that case for that term at that position
(`checkSubstituteAt_eq`, in `SubstituteAtSound.lean`), so it is sound as that reduction is.

`checkSubstituteBelowAt x pos k` does the same for a definition below symbols at which the
carrier normalizes argument-wise: the `k`-th equation that the constraint at `pos` gives
(`alignArgwise`).  Its case states the equation in front, as `checkSubstituteReduction`'s does
for such a definition; it does not ask that the context lack the equation itself, which is what
`checkSubstituteReduction` scans the context for.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What an equation with `?x` on one side defines `?x` as**: the other side; `none` of an
equation neither side of which is `?x`.  Of `?x = ?x`, `?x`. -/
def definedAs? (x : TermMetaId) (l r : Sig.GTermPattern) : Option Sig.GTermPattern :=
  match l with
  | .metaVar y => if y = x then some r else
      match r with
      | .metaVar z => if z = x then some l else none
      | _ => none
  | _ =>
      match r with
      | .metaVar z => if z = x then some l else none
      | _ => none

/-- **What the constraint defines `?x` as**, where it is an equation with `?x` on one side
(`definedAs?`). -/
def Constraint.definitionOf? (x : TermMetaId) : Constraint Sig → Option Sig.GTermPattern
  | .formula (.atom true (.mEq l r)) => definedAs? x l r
  | _ => none

/-- **The `substitute` reduction for the definition at position `pos`**: the constraint there is
an equation with `?x` on one side, and `?x` does not occur in the other side `t`.  The term `t`
it read, and the one case of `checkSubstituteReduction registry next ctx x t pos`. -/
def checkSubstituteAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (x : TermMetaId) (pos : Nat) :
    Option (Sig.GTermPattern × List (Supply × Ctx Sig)) :=
  match ctx[pos]? with
  | some c =>
      match c.definitionOf? x with
      | some t =>
          if t.metas.contains x then none
          else some (t, [(next, substituteCase registry.theory x t [] ctx)])
      | none => none
  | none => none

/-- **What the constraint defines `?x` as below argument-wise symbols**: the `k`-th of the
equations it gives (`alignArgwise`), where that one has `?x` on one side. -/
def Constraint.definitionBelow? (T : GTheory Sig) (x : TermMetaId) (k : Nat) :
    Constraint Sig → Option Sig.GTermPattern
  | .formula (.atom true (.mEq a b)) =>
      match (alignArgwise T.argwise alignDepth a b)[k]? with
      | some e => definedAs? x e.1 e.2
      | none => none
  | _ => none

/-- **The `substitute` reduction for a definition below argument-wise symbols at position
`pos`**: the `k`-th equation the constraint there gives has `?x` on one side, and `?x` does not
occur in the other side `t`.  The term `t` it read, and the case with the equation of `?x` with
`t` stated in front, as `checkSubstituteReduction` gives it for a definition the context has only
below such symbols. -/
def checkSubstituteBelowAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig) (x : TermMetaId) (pos k : Nat) :
    Option (Sig.GTermPattern × List (Supply × Ctx Sig)) :=
  match ctx[pos]? with
  | some c =>
      match c.definitionBelow? registry.theory x k with
      | some t =>
          if t.metas.contains x then none
          else some (t, [(next.over [Constraint.eqTerm (.metaVar x) t],
            substituteCase registry.theory x t
              ([Constraint.eqTerm (.metaVar x) t].map (Constraint.toNormal registry.theory)) ctx)])
      | none => none
  | none => none

end Tamalean.Engine.Refutation.Checker
