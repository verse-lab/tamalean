import Tamalean.Theories.DHGroup.Normalize
import Tamalean.Engine.Normalized.DestructorFree

/-!
# The multiplication restriction, as a check on a registry's rules

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps are complete for the
models whose rules do not multiply: the protocols the CSF'12 paper calls `*`-restricted (§V-C-1),
which Tamarin checks as a well-formedness condition of a theory (`multRestrictedReport'` in
`lib/theory/src/Theory/Tools/Wellformedness.hs`).  What the conditions need of a model is the
factor invariant, and this module states the check on the shape of a rule under which
`FactorInvariant.lean` proves it, as Booleans the kernel evaluates.  It asks what the proof
needs, and nothing that could be dropped: for each thing it asks, the tests have a rule that
fails by it alone and a run of the rule on which the invariant fails
(`Test/Theories/DHFactorInvariant.lean`).

A rule is **multiplication restricted** (`multRestricted`) when every term it concludes is
`covered`.  A conclusion term is read at its accessible positions only, those not under an
exponent, since the invariant speaks of no other: an exponent of a conclusion may hold anything,
a product or a variable that no premise has.  At an accessible position,

* a variable is exposed by a premise, or of sort public or fresh;
* a product is exposed by a premise as a whole, or one the attacker can make before the step
  (`multipliable`): it is built by `mult`, `inv` and `one` from the terms of the rule's `KU`, `KD`
  and `In` premises (`knownPremise`), each as a whole;
* any other application is exposed as a whole, or has its arguments covered, of an
  exponentiation the base alone.

So `[Fr(~x), Fr(~y)] --> [Out('g'^(~x*~y))]`, `[In(x), In(y)] --> [Out(h(x*inv(y)))]` and
`[!Pk(A, 'g'^e)] --> [Out('g'^e)]` pass, and `[Fr(~x), Fr(~y)] --> [Out(~x*~y)]` does not: nobody
knows `~x` before the step.

A premise term exposes itself and what its arguments expose (`exposed`): below a symbol at which
the carrier normalizes argument-wise, below `inv`, and in the base of an exponentiation, since an
instance of the premise keeps the factors of such an argument.  It exposes nothing in an exponent,
below `mult`, or below another symbol of the theory, a destructor or the head of a ground equation
(`GTheory.argwise`).  So `[In('g'^e)] --> [Out(e)]` does not pass: an instance of it sends the
exponent `a*b` of a received `'g'^(a*b)`, a product whose factors nobody knows.  Nor does
`[In(x*y)] --> [Out(x)]`, whose instance at `x := a*inv(b)`, `y := b` reads `In(a)` and sends
`a*inv(b)`.

The term of an `In` premise is one the attacker knows where the attacker alone sends
(`sendsKnown`): every rule of the registry that concludes `In(t)` has `t` as the term of a `KU`,
`KD` or `In` premise, or as a product or an inverse of such terms.  That is so of `isend`, the
one rule of a model that concludes an `In` fact; in a registry where it is not, the `In` premises
are left out of the known terms.

The attacker's own rules are checked with the model's, and all pass: `ku_mult`, `d_mult_0` and
`d_mult_1` multiply the terms of two `KU` or `KD` premises.  The check on a registry
(`multRestrictedB`) asks it of every rule; `unrestrictedRules` names the rules that fail it.

Where the check differs from `multRestrictedReport'`: that one reads the exponents of a
conclusion too, admits no product in a conclusion, and takes an inverse or an exponentiation of a
premise as a whole.  Here `mult` is among the symbols of the theory in a premise, as in the
paper's definition, so that a product there exposes no factor.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core

variable {TSig : GTermSignature} {Sig : GProtocolSignature}

/-! ## No product at an accessible position -/

mutual

/-- No product at an accessible position of the term: a binary `mult` occurs in exponents
only. -/
def multFree (exp mult : TSig.FunSym) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f [b, e] =>
      decide (f ≠ mult) && multFree exp mult b && (decide (f = exp) || multFree exp mult e)
  | .func _ args => multFreeList exp mult args

def multFreeList (exp mult : TSig.FunSym) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => multFree exp mult t && multFreeList exp mult ts

end

/-! ## What the premises expose -/

/-- **The applications of the theory that keep the factors of their first argument**: the inverse
of a term, and an exponentiation of it.  `rest` is the number of the other arguments. -/
def keepsFirst (S : Symbols TSig) (f : TSig.FunSym) (rest : Nat) : Bool :=
  (decide (f = S.inv) && rest == 0) || (decide (f = S.exp) && rest == 1)

mutual

/-- **What a premise term exposes**: the term itself and what its arguments expose, below a
symbol at which the carrier normalizes argument-wise (`argwise`), below `inv`, and in the base of
an exponentiation.  Any other application of a symbol of the theory is exposed as a whole, with
nothing below it, and so is the exponent of an exponentiation. -/
def exposed (S : Symbols TSig) (argwise : TSig.FunSym → Bool) :
    GTermPattern TSig → List (GTermPattern TSig)
  | .metaVar x => [.metaVar x]
  | .concrete t => [.concrete t]
  | .func f [] => [.func f []]
  | .func f (a :: as) => .func f (a :: as) ::
      (if argwise f then exposed S argwise a ++ exposedList S argwise as
       else if keepsFirst S f as.length then exposed S argwise a else [])

def exposedList (S : Symbols TSig) (argwise : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => exposed S argwise p ++ exposedList S argwise ps

end

/-! ## What the attacker can multiply -/

/-- **A term the attacker can make by multiplying**: one it knows (`known`), or a product, an
inverse or the unit of such terms.  What `ku_mult` and `ku_inv` build from the known terms. -/
def multipliable (S : Symbols TSig) (known : GTermPattern TSig → Bool) : GTermPattern TSig → Bool
  | .func f [a, b] => known (.func f [a, b]) ||
      (decide (f = S.mult) && multipliable S known a && multipliable S known b)
  | .func f [a] => known (.func f [a]) || (decide (f = S.inv) && multipliable S known a)
  | .func f [] => known (.func f []) || decide (f = S.one)
  | p => known p

/-! ## What a conclusion may hold -/

mutual

/-- **A conclusion term is covered** by the exposed terms `bound`, the terms the attacker knows
(`known`) and the variables `sorted` of sort public or fresh.  It is exposed as a whole; or a
variable of such a sort; or a concrete term without a product at an accessible position; or a
product the attacker can make; or another application whose arguments are covered, of an
exponentiation the base alone. -/
def covered (S : Symbols TSig) (bound : List (GTermPattern TSig))
    (known : GTermPattern TSig → Bool) (sorted : List TermMetaId) : GTermPattern TSig → Bool
  | .metaVar x => bound.contains (.metaVar x) || sorted.contains x
  | .concrete t => bound.contains (.concrete t) || multFree S.exp S.mult t
  | .func f [b, e] => bound.contains (.func f [b, e]) ||
      (if f = S.mult then multipliable S known (.func f [b, e])
       else covered S bound known sorted b &&
        (decide (f = S.exp) || covered S bound known sorted e))
  | .func f args => bound.contains (.func f args) || coveredList S bound known sorted args

def coveredList (S : Symbols TSig) (bound : List (GTermPattern TSig))
    (known : GTermPattern TSig → Bool) (sorted : List TermMetaId) :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => covered S bound known sorted p && coveredList S bound known sorted ps

end

/-! ## The check -/

/-- The terms a rule's premises expose. -/
def exposedTerms (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (r : GProtocolRule Sig) : List Sig.GTermPattern :=
  exposedList S argwise (r.premises.flatMap GFactPattern.termArgs)

/-- **The term is one the attacker knows before the step**: the term of a `KU` or of a `KD`
premise, or of an `In` premise where the attacker alone sends (`sent`). -/
def knownPremise (sent : Bool) (prems : List (GFactPattern Sig)) (p : Sig.GTermPattern) : Bool :=
  prems.contains (.KU p) || prems.contains (.KD p) || (sent && prems.contains (.In p))

/-- **The attacker alone sends**: every rule that concludes `In(t)` has `t` as the term of a
`KU`, `KD` or `In` premise, as `isend` has, or as a term the attacker can make from such terms by
multiplying.  Then the signed atoms of the term of an `In` fact of a state are known in it, up to
inverse. -/
def sendsKnown (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun F =>
    match F with
    | .In p => multipliable S (knownPremise true lr.rule.premises) p
    | _ => true

/-- **The multiplication restriction** on one rule: every conclusion term is covered by what the
premises expose, by the terms the attacker knows before the step, and by the variables of sort
public or fresh (`GProtocolRule.pinnedMetas`).  `sent` says whether the terms of `In` premises
are known. -/
def multRestricted (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool) (sent : Bool)
    (r : GProtocolRule Sig) : Bool :=
  (r.conclusions.flatMap GFactPattern.termArgs).all
    (covered S (exposedTerms S argwise r) (knownPremise sent r.premises) r.pinnedMetas)

/-- The check on one rule of a registry. -/
def ruleRestricted (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    (r : GProtocolRule Sig) : Bool :=
  multRestricted S registry.theory.argwise (sendsKnown S registry) r

/-- **The multiplication restriction of a registry**: every rule, the attacker's included, is
multiplication restricted. -/
def multRestrictedB (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => ruleRestricted S registry lr.rule

/-- The rules that fail the check, by name: empty exactly when the registry passes. -/
def unrestrictedRules (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) :
    List String :=
  (registry.rules.filter fun lr => !ruleRestricted S registry lr.rule).map (·.name)

end Tamalean.Theories.DHGroup
