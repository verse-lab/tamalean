module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Metatheory.Normalized.Constructible
public import Tamalean.Metatheory.Theories.DHGroup.MultRestricted

/-!
# The sum restriction, as a check on a registry's rules

At a model over additive Diffie–Hellman (`diffie-hellman-additive`), the attacker's
deconstructions at `add`, `neg` and `mult` give nothing that its constructions do not, if it can
build every monomial of every sum it can read from terms it knows and terms without a fresh name.
The CSF '26 paper of Giampietro, Sasse and Basin argues that the attacker needs no addition or
subtraction of exponents where the rules do not use them.  The module's ring is untyped and has no
inverse of exponents, so the paper's argument needs a condition on the model before it carries
over.  This file states that condition as a check on the shape of a rule, which the kernel
decides.  For each thing it asks, the tests have a model that fails by it alone, and an attack on
that model that takes a deconstruction at `add`, `neg` or `mult`
(`Test/Theories/DHModuleSumRestricted.lean`).

A rule is **sum restricted** (`sumRestricted`) when every term it concludes is covered
(`sumCovered`).  A conclusion is read at its accessible positions only, those not in an exponent,
since no deconstruction takes an exponent out.  There,

* a subterm that a premise keeps (`GProtocolRule.argwiseKept`) is covered, and so is a variable of
  sort fresh or public; no other variable is;
* a sum or a negation must be **ring-given** (`ringGiven`): built by `add`, `neg` and `mult` from
  known terms and from terms without a fresh name in any instance;
* a product must be ring-given, or have only **monomial-only** factors (`monomialOnly`: no
  instance is a sum or a negation) and arguments that are covered;
* any other application is covered when its arguments are, and an exponentiation when its base is.

The known terms are those of the rule's `KU` and `KD` premises (`DHGroup.knownTerms`), and those of
its `In` premises when every rule that concludes `In(p)` has `p` ring-given (`sendsKnownSum`), as
the attacker's `isend` has.

So `[In(x), In(y)] --> [Out(add(x, y))]` and `[Fr(~a), Fr(~b)] --> [Out(~a * ~b)]` pass, and
`[Fr(~a), Fr(~b)] --> [Out(add(~a, ~b)), Out(~b)]` does not: the attacker takes `~b` off the sum.
The attacker's own rules are checked with the model's, and pass by their shape: its rules at
`add`, `neg` and `mult` combine the terms of their premises.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory.Theories.DHGroup (knownTerms)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- No instance of the pattern has a fresh name: it has none, and its variables are among the
public ones `pub`. -/
def freshFreeAt (pub : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  p.freshFree && p.metas.all pub.contains

/-- **Ring-given**: built by `add`, `neg` and `mult` from the known terms `known` and from patterns
without a fresh name in any instance (`freshFreeAt`), `DH_zero` and `one` among them. -/
def ringGiven (S : Symbols Sig.toGTermSignature) (known : List Sig.GTermPattern)
    (pub : List TermMetaId) (p : Sig.GTermPattern) : Bool :=
  known.contains p || freshFreeAt pub p ||
    match p with
    | .func f [a, b] => (decide (f = S.add) || decide (f = S.mult)) &&
        ringGiven S known pub a && ringGiven S known pub b
    | .func f [a] => decide (f = S.neg) && ringGiven S known pub a
    | _ => false

/-- **Monomial-only**: no instance is a sum or a negation, so a product of such patterns is one
monomial.  A variable is monomial-only when it is pinned (`pinned`: of sort fresh or public). -/
def monomialOnly (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (pinned : List TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar m => pinned.contains m
  | .fresh _ | .const _ => true
  | .func f [] => decide (f = S.one) || decide (f = S.zero) || decide (f = S.neutral) ||
      (opaqueGate S f && argwise f)
  | .func f [b, e] => (decide (f = S.exp) && monomialOnly S argwise pinned b) ||
      ((decide (f = S.gmult) || decide (f = S.mult)) && monomialOnly S argwise pinned b &&
        monomialOnly S argwise pinned e) ||
      (opaqueGate S f && argwise f)
  | .func f _ => opaqueGate S f && argwise f

/-- The factors of a product: the arguments of its comb of `mult`. -/
def multFactors (S : Symbols Sig.toGTermSignature) : Sig.GTermPattern → List Sig.GTermPattern
  | .func f [a, b] => if f = S.mult then multFactors S a ++ multFactors S b else [.func f [a, b]]
  | p => [p]

/-- Every rule that concludes `In(p)` has `p` ring-given from the terms it knows; then the terms
of `In` premises count as known. -/
def sendsKnownSum (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun F =>
    match F with
    | .In p => ringGiven S (knownTerms true lr.rule.premises) lr.rule.publicMetas p
    | _ => true

mutual

/-- **A conclusion term of `r` is covered**, given the known terms `known`, read at its accessible
positions, those not in an exponent; the module's documentation lists the cases. -/
def sumCovered (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (known : List Sig.GTermPattern) (r : GProtocolRule Sig) : Sig.GTermPattern → Bool
  | .metaVar m => r.argwiseKept argwise (.metaVar m)
  | .fresh _ | .const _ => true
  | .func f [a, b] => r.argwiseKept argwise (.func f [a, b]) ||
      if f = S.exp then sumCovered S argwise known r a
      else if f = S.add ∨ f = S.neg then ringGiven S known r.publicMetas (.func f [a, b])
      else if f = S.mult then
        ringGiven S known r.publicMetas (.func f [a, b]) ||
          ((multFactors S a ++ multFactors S b).all (monomialOnly S argwise r.pinnedMetas) &&
            sumCovered S argwise known r a && sumCovered S argwise known r b)
      else sumCovered S argwise known r a && sumCovered S argwise known r b
  | .func f args => r.argwiseKept argwise (.func f args) ||
      if f = S.add ∨ f = S.neg ∨ f = S.mult then ringGiven S known r.publicMetas (.func f args)
      else sumCoveredList S argwise known r args

/-- `sumCovered` of every pattern of the list. -/
def sumCoveredList (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (known : List Sig.GTermPattern) (r : GProtocolRule Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => sumCovered S argwise known r p && sumCoveredList S argwise known r ps

end

/-- **The sum restriction on one rule**, at the carrier's gate `argwise`: each term it concludes is
covered, with the terms of its `In` premises known when `sent`. -/
def sumRestricted (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool) (sent : Bool)
    (r : GProtocolRule Sig) : Bool :=
  r.conclusions.all fun F => F.termArgs.all (sumCovered S argwise (knownTerms sent r.premises) r)

/-- **The sum restriction of a registry**: every rule, the attacker's included, is sum restricted
at the carrier's gate (`GTheory.argwiseAt`). -/
def sumRestrictedB (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : Bool :=
  registry.rules.all fun lr =>
    sumRestricted S registry.theory.argwiseAt (sendsKnownSum S registry) lr.rule

/-- The rules that fail the check, by name. -/
def unrestrictedSumRules (S : Symbols Sig.toGTermSignature) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List String :=
  (registry.rules.filter fun lr =>
    !sumRestricted S registry.theory.argwiseAt (sendsKnownSum S registry) lr.rule).map (·.name)

/-- `sumCoveredList` is `List.all` of `sumCovered`. -/
@[simp] theorem sumCoveredList_eq (S : Symbols Sig.toGTermSignature) (argwise : Sig.FunSym → Bool)
    (known : List Sig.GTermPattern) (r : GProtocolRule Sig) (ps : List Sig.GTermPattern) :
    sumCoveredList S argwise known r ps = ps.all (sumCovered S argwise known r) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumCoveredList, ih]

/-- No rule fails exactly when the registry passes. -/
theorem unrestrictedSumRules_eq_nil {S : Symbols Sig.toGTermSignature}
    {registry : GRuleRegistry Sig} [RegistryCarrier registry] :
    unrestrictedSumRules S registry = [] ↔ sumRestrictedB S registry = true := by
  simp [unrestrictedSumRules, sumRestrictedB, List.filter_eq_nil_iff]

end Tamalean.Metatheory.Theories.DHModule
