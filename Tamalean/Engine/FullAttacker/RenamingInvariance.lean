import Tamalean.Engine.NonRedundant.GuardedInvariance

/-!
# Formulas that cannot tell a stuck term from its stand-in

The full attacker, which also applies destructors (Tamarin's `c_sdec`, `c_fst`, …), can build
*stuck* terms: applications of a destructor symbol that its equation does not reduce, such as
`sdec(m, k)` for an `m` that is no encryption under `k`.  The default attacker cannot.  To carry a
lemma from the default attacker over to the full one, a counterexample against the full attacker
is turned into one against the default attacker: every stuck term of its trace is swapped with a
*stand-in*, a public constant that occurs nowhere else, everywhere in the trace (a renaming of
normal forms, `NormalRenaming` in `RenamingInvarianceSound.lean`).  A formula has the same value on
the two traces when it is *stuck-invariant* (`TraceFormula.stuckInvariantB`):

* it is bridgeable (`TraceFormula.bridgeableB`): no `KU` action, every time quantifier guarded by
  an action or by an equality with a guarded time point, closed.  The simulation adds and drops
  attacker steps, which log `KU` only, so the positions shift and the `KU` labels change, as for a
  redundancy elimination;
* every term pattern in it is constructor-only (`TraceFormula.constructorOnly`), the concrete terms
  it holds included.  A pattern such as `sdec('a', 'b')` names a stuck term, and on the other trace
  its stand-in stands where it stood;
* no message quantifier ranges over public names (`TraceFormula.quantifiesPub`).  A stand-in is a
  public constant and a stuck term is not, so `∃ $x. Got(x) @ #i` tells the two traces apart.

A message quantifier of the other sorts needs no guard: the swap is a bijection of normal forms
that keeps fresh names fresh, so every value on one trace has its counterpart on the other
(`TraceFormula.evalT_congr_renaming`).  Tamarin's wellformedness check asks the same of a lemma
(`checkTerms`: no symbol with an equation in a formula's terms; `checkQuantifiers`: no `$x` or
`~x` binder), and the `.spthy` reader rejects both; the property DSL writes neither.

The condition is closed under negation (`TraceFormula.stuckInvariantB_neg`), so the invariance
serves `Holds` and `Sat` alike, and their negations.  The proofs are in
`RenamingInvarianceSound.lean`.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-- The sort of public names, `$x`. -/
def VarSort.isPub : VarSort → Bool
  | .pub => true
  | .msg | .fresh => false

/-- Every term pattern of the formula is constructor-only (`GTermPattern.constructorOnly`): no
destructor symbol in a pattern, nor in a concrete term it holds. -/
def TraceFormula.constructorOnly : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ => true
  | .action A _ => A.constructorOnly
  | .mEq a b => a.constructorOnly && b.constructorOnly
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.constructorOnly
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.constructorOnly && ψ.constructorOnly

/-- The formula has a message quantifier over public names, `∀ $x` or `∃ $x`. -/
def TraceFormula.quantifiesPub : TraceFormula Sig → Bool
  | .tt | .ff | .action _ _ | .tLt _ _ | .tEq _ _ | .mEq _ _ => false
  | .allM s _ φ | .exM s _ φ => s.isPub || φ.quantifiesPub
  | .neg φ | .allT _ φ | .exT _ φ => φ.quantifiesPub
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.quantifiesPub || ψ.quantifiesPub

/-- **The side condition of the bridge to the full attacker**: the formula is bridgeable (no `KU`
action, time quantifiers guarded, closed), its term patterns are constructor-only, and
no message quantifier ranges over public names.  Such a formula has the same value on two traces
whose labels without `KU` actions correspond under a renaming of normal forms
(`TraceFormula.evalT_congr_renaming`), such as the swap of a trace's stuck terms with their
stand-ins. -/
def TraceFormula.stuckInvariantB (φ : TraceFormula Sig) : Bool :=
  φ.bridgeableB && φ.constructorOnly && !φ.quantifiesPub

end Tamalean.Core
