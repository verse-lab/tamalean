module

public import Tamalean.Engine.Proof.Checker.DefVariants

/-!
# The naming of a sorted group term

A sort condition on a group term has no closer and no move that decides it: `isFresh(?x·?y)` is
met where `?x·?y` is a fresh name, which modulo Diffie–Hellman it can be.

* `Reduction.nameTerm c` (`checkNameTermReduction`) **names the term** of the sort condition `c`,
  an application of a symbol of a group the carrier records: the condition is on `?k` instead, the
  next metavariable of the supply, with the equation of the term with `?k`.  From
  `isFresh(?x·?y)`, the case has `isFresh(?k)` and `?x·?y = ?k`, which `solveFor` solves for `?y`.

The case says what the context says, of a valuation extended at `?k`: it adds the definition of a
new metavariable.  Nothing here is about Diffie–Hellman: the groups are the carrier's records, and
xor's sums are a group too.

The proofs about these definitions are in `GroupMovesSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The `nameTerm c` reduction**: the context has the sort condition `c`, on an application of
a symbol of a group the carrier records.  One case: the context with the condition on `?k`, the
next metavariable of the supply, instead, and the equation of the term with `?k`. -/
def checkNameTermReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Option (List (Supply × Ctx Sig)) :=
  let t := condPattern c
  let k : TermMetaId := ⟨next.term⟩
  if ctx.contains (Constraint.termCondition c) && registry.theory.groups.any (·.headed t) then
    some [next.case registry.theory [Constraint.termCondition (sortOn c (.metaVar k)),
      Constraint.eqTerm t (.metaVar k)] (ctx.filter fun d => !(d == Constraint.termCondition c))]
  else none

end Tamalean.Core.Refutation.Checker
