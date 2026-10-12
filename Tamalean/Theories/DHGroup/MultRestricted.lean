import Tamalean.Theories.DHGroup.Normalize
import Tamalean.Engine.Normalized.DestructorFree

/-!
# Tamarin's multiplication restriction, as a check on a registry's rules

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps are complete for the
models whose rules do not multiply: the protocols the CSF'12 paper calls `*`-restricted (§V-C-1),
which Tamarin checks as a well-formedness condition of a theory (`multRestrictedReport'` in
`lib/theory/src/Theory/Tools/Wellformedness.hs`).  This module states the check for a registry's
rules, as Booleans the kernel evaluates; `FactorInvariant.lean` proves what it gives.

A rule is **multiplication restricted** (`multRestricted`) when

* no conclusion applies `mult` (`multFreeP`), anywhere, an exponent included; and
* every variable of a conclusion is exposed by a premise, or of sort public or fresh
  (`covered`).  A premise term exposes itself and, below a symbol at which the carrier normalizes
  argument-wise, what its arguments expose (`exposed`).  An application of a symbol of the theory
  is exposed as a whole, and a conclusion may repeat it as a whole: Tamarin replaces such a
  subterm of a premise by a new variable, in the conclusions too, and then asks for the variables
  of the conclusions among those of the premises.  So `[In(x), In(y)] --> [Out(x^y)]` and
  `[!Pk(A, 'g'^e)] --> [Out('g'^e)]` pass, and `[In('g'^e)] --> [Out(e)]` does not: an instance
  of it sends the exponent `a*b` of a received `'g'^(a*b)`, a product whose factors nobody knows.

The symbols of the theory are those at which the registry's carrier does not normalize
argument-wise (`GTheory.argwise`): the five Diffie–Hellman symbols, the destructors, and the heads
of ground equations.  `mult` is among them, as in the paper's definition, so a product in a
premise exposes neither factor: `[In(x*y)] --> [Out(x)]` does not pass.  Its instance at
`x := a*inv(b)`, `y := b` reads `In(a)` and sends `a*inv(b)`.

The attacker's own rules are checked with the model's.  All but three are multiplication
restricted as they stand (`ku_exp`, `d_exp_0`, `d_exp_1`, `ku_inv`, `d_inv_0`, the constructions
and deconstructions of the other symbols, `coerce`, `isend`, `irecv`).  The three that conclude a
product, `ku_mult`, `d_mult_0` and `d_mult_1`, multiply two terms they have as `KU` or `KD`
premises (`multipliesKnown`), which is what the invariant needs of them.  The check on a registry
(`multRestrictedB`) asks one or the other of every rule; `unrestrictedRules` names the rules that
fail it.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## No product -/

mutual

/-- No application of `mult` in the term. -/
def multFree (mult : TSig.FunSym) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => decide (f ≠ mult) && multFreeList mult args

def multFreeList (mult : TSig.FunSym) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => multFree mult t && multFreeList mult ts

end

mutual

/-- No application of `mult` in the pattern, its concrete subterms included. -/
def multFreeP (mult : TSig.FunSym) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => multFree mult t
  | .func f args => decide (f ≠ mult) && multFreePList mult args

def multFreePList (mult : TSig.FunSym) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => multFreeP mult p && multFreePList mult ps

end

/-! ## What the premises expose -/

mutual

/-- **What a premise term exposes**: the term itself and, below a symbol at which the carrier
normalizes argument-wise (`argwise`), what its arguments expose.  An application of a symbol of
the theory is exposed as a whole, with nothing below it. -/
def exposed (argwise : TSig.FunSym → Bool) : GTermPattern TSig → List (GTermPattern TSig)
  | .metaVar x => [.metaVar x]
  | .concrete t => [.concrete t]
  | .func f args => .func f args :: (if argwise f then exposedList argwise args else [])

def exposedList (argwise : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => exposed argwise p ++ exposedList argwise ps

end

mutual

/-- **A conclusion term is covered** by the exposed terms `bound` and the variables `sorted` of
sort public or fresh: it is exposed as a whole, or a variable of such a sort, or a concrete term,
or an application whose arguments are covered. -/
def covered (bound : List (GTermPattern TSig)) (sorted : List TermMetaId) :
    GTermPattern TSig → Bool
  | .metaVar x => bound.contains (.metaVar x) || sorted.contains x
  | .concrete _ => true
  | .func f args => bound.contains (.func f args) || coveredList bound sorted args

def coveredList (bound : List (GTermPattern TSig)) (sorted : List TermMetaId) :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => covered bound sorted p && coveredList bound sorted ps

end

/-! ## The check -/

/-- The terms a rule's premises expose. -/
def exposedTerms (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) : List Sig.GTermPattern :=
  exposedList argwise (r.premises.flatMap GFactPattern.termArgs)

/-- **Tamarin's multiplication restriction** on one rule (`multRestrictedReport'`): no conclusion
applies `mult`, and every conclusion term is covered by what the premises expose and by the
variables of sort public or fresh (`GProtocolRule.pinnedMetas`). -/
def multRestricted (mult : Sig.FunSym) (argwise : Sig.FunSym → Bool) (r : GProtocolRule Sig) :
    Bool :=
  (r.conclusions.flatMap GFactPattern.termArgs).all fun t =>
    multFreeP mult t && covered (exposedTerms argwise r) r.pinnedMetas t

/-- The term is the term of a `KU` or of a `KD` premise. -/
def knownPremise (prems : List (GFactPattern Sig)) (p : Sig.GTermPattern) : Bool :=
  prems.contains (.KU p) || prems.contains (.KD p)

/-- **A rule that multiplies two terms the attacker knows**: every term it concludes is
`mult(p, q)`, with `p` and `q` each the term of a `KU` or `KD` premise.  The attacker's `ku_mult`,
`d_mult_0` and `d_mult_1`; no protocol rule, which has no such premise. -/
def multipliesKnown (mult : Sig.FunSym) (r : GProtocolRule Sig) : Bool :=
  (r.conclusions.flatMap GFactPattern.termArgs).all fun t =>
    match t with
    | .func f [p, q] => decide (f = mult) && knownPremise r.premises p && knownPremise r.premises q
    | _ => false

/-- The check on one rule of a registry: multiplication restricted, or a multiplication of two
known terms. -/
def ruleRestricted (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    (r : GProtocolRule Sig) : Bool :=
  multRestricted S.mult registry.theory.argwise r || multipliesKnown S.mult r

/-- **The multiplication restriction of a registry**: every rule, the attacker's included, is
multiplication restricted or multiplies two terms it knows. -/
def multRestrictedB (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => ruleRestricted S registry lr.rule

/-- The rules that fail the check, by name: empty exactly when the registry passes. -/
def unrestrictedRules (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) :
    List String :=
  (registry.rules.filter fun lr => !ruleRestricted S registry lr.rule).map (·.name)

end Tamalean.Theories.DHGroup
