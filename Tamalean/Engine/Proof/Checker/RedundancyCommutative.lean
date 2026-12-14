module

import Tamalean.Engine.Proof.Checker.RedundancyPairing
public import Tamalean.Engine.Proof.Checker.RedundancyPatterns
public import Tamalean.Engine.Syntax.Attacker

/-!
# Deconstruction at a commutative symbol: the redundancy criterion of the second argument

Tamalean's attacker has a theory-deconstruction rule at every argument position of a symbol of
an equational builtin (`AttackerRules.kdTheoryRule f i`, `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD
f(x₁, …, xₙ)]`).  At a commutative symbol, Diffie–Hellman's `mult` or xor's `⊕`, the rule at the
second argument, `[KU x, KD y] --> [KD f(x, y)]`, does what the rule at the first does with its
arguments swapped, `[KD y, KU x] --> [KD f(y, x)]`: the same premises, and the same conclusion
once normalized.  Tamarin's rules are taken modulo AC, so it has one rule where Tamalean has two
(`xorIntruderRules` in `Theory/Tools/IntruderRules.hs` has one `d_xor`; `mult` has no
deconstruction rule at all), and a chain step in Tamalean had a case for each.

* **The criterion** (`CommutativeDeconstruction.criterion`, step-local): no step is an instance
  of the deconstruction rule at the second argument of a commutative symbol.
* **The redundancy elimination** (`CommutativeDeconstruction.eliminate`, a map): such a step
  becomes the rule at the first argument with the two arguments' values swapped.  Its premises
  (as a multiset), its conclusion (by the carrier's commutativity, `GTheory.commutative`) and its
  label (none) are the step's, so every transition of the trace is the same transition: the trace
  stays valid with the same labels, and every earlier criterion holds, since each reads, of a step
  that concludes no `KU` fact, only its conclusion and label.
* **What it needs of a registry** (`CommutativeDeconstruction.Requirements`, decided once per
  model by the kernel, `CommutativeDeconstruction.okB`): every symbol the carrier records as
  commutative is a constructor with two arguments whose deconstruction rule at the first argument
  is a rule of the registry.  A rewrite theory records its associative-commutative symbols
  (`GTheory.ofRTheory`), so a model over Diffie–Hellman (`mult`) or xor (`⊕`) passes.
* **The checker hook**: the forbidden pattern `kdSecondArgument` (`ForbiddenPattern.ofStep`): a
  context that names a step of such a rule.  A chain step's case for the rule at the second
  argument has that node, so the checker over non-redundant traces closes it, and the search
  closes it with its leaf test.

The criterion comes after normal construction, normal deduction, pairing and the merges among
the built-in criteria (`Builtin.deductionCriteria`): normal construction's elimination inserts
deconstruction steps at any argument (`kdRoute`).

The proofs about these definitions are in `RedundancyCommutativeSound.lean`.
-/

@[expose] public section

open Tamalean.Spec.Syntax

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace CommutativeDeconstruction

/-- **The step shape the criterion rules out**: a step of the deconstruction rule at the second
argument of one of the symbols `syms`. -/
@[noinline] def secondArgumentShape (syms : List Sig.FunSym) : ForbiddenPattern.StepShape Sig :=
  fun r _ _ => syms.any fun f => decide (r.rule = AttackerRules.kdTheoryRule Sig f 1)

end CommutativeDeconstruction

end Tamalean.Core
