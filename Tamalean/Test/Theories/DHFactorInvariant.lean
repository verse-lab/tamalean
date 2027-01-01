module

public import Tamalean.Metatheory.Theories.DHGroup.FactorInvariant
public import Tamalean.Examples.DH.Model
public import Tamalean.Test.Spthy.DHExponent
public import Tamalean.Test.Spthy.DHExponentProduct
meta import Tamalean.Metatheory.Theories.DHGroup.FactorInvariant
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Test.Spthy.DHExponent
meta import Tamalean.Test.Spthy.DHExponentProduct
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The multiplication restriction and the factor invariant, end to end

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps hold for models whose
rules do not multiply, which Tamarin checks (`multRestrictedReport'`).  For the registries that
pass Tamalean's check (`multRestrictedB`), `DHGroup.factor_invariant` says that the attacker
knows, up to inverse, every factor of every product a concluded fact exposes.  The check asks no
more than the proof of that needs.  What is checked here:

* **the check on the shapes of a rule** (`Shapes`): which rules are multiplication restricted and
  which are not, with the attacker's own rules among the ones that pass, and what a rule is given
  modulo the group laws;
* **the check on the repository's models**, by the kernel: `dh_exponent.spthy`,
  `dh_exponent_product.spthy`, whose rule `Gen` publishes `'g'^(~x*~y)`, and the signed
  Diffie–Hellman example pass, with their ground equations and with a construction rule for every
  destructor;
* **the requirement** `FactorRestricted`, for a carrier with destructor equations and for one
  with ground equations on top, and for a model whose rules divide what they received
  (`Divides`);
* **the invariant on a trace** (`Leaks`): the attacker multiplies two received names, and the
  theorem gives that each factor of the product is known before the step;
* **that the check asks nothing it could drop**: for each thing it still asks, a rule that fails
  it alone and a run on which the rule concludes a product with a factor nobody knows.  A
  variable that the premises have only in an exponent (`Exponents`), only as a factor of a
  product (`Splits`), or only below a destructor or the head of a ground equation (`Projects`,
  `Verifies`); a product of terms the attacker does not know (`Names`, and of public names
  `Concretes`), or knows only as the parts of a term (`Pairs`), or has as `In` premises in a
  registry where a rule other than the attacker's sends (`Sends`);
* the accessible positions of a term, and the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.DHFactorInvariant

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
  Tamalean.Metatheory.Theories.DHGroup Tamalean.Engine.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
def vals {S : GProtocolSignature} [Destructors S.toGTermSignature] (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- A registry with one more rule, of the attacker's role: a rule the frontend does not write. -/
private def withRule {S : GProtocolSignature} [Destructors S.toGTermSignature] (registry : GRuleRegistry S)
    (r : GLawfulProtocolRule S) : GRuleRegistry S where
  rules := registry.rules ++ [r]
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

/-! ## The shapes of a rule -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Exponent`, `Split`, `Under`, `Names`, `Stored`, `Paired`, `Constant`, `Cubed`
-/
#guard_msgs (substring := true) in
tamarin_theory Shapes
builtins: diffie-hellman
functions: h/1
rule Forward: [ In(x) ] --> [ Out(h(x)) ]
rule Power: [ In(x), In(y) ] --> [ Out(x^y) ]
rule Inverse: [ In(x) ] --> [ Out(inv(x)) ]
rule Key: [ Fr(~x) ] --> [ !Pk($A, 'g'^~x), Out('g'^~x) ]
rule Repeat: [ !Pk(A, 'g'^e) ] --> [ Out(h('g'^e)) ]
rule Both: [ In(x*y), In(x) ] --> [ Out(x) ]
rule ExponentProduct: [ Fr(~x), Fr(~y) ] --> [ Out('g'^(~x*~y)) ]
rule ExponentOnly: [ In('g'^e), In(x) ] --> [ Out(x^(e*e)) ]
rule Same: [ St(x*y) ] --> [ Out(h(x*y)) ]
rule Reordered: [ St(x*y) ] --> [ Out(inv(y)*inv(x)) ]
rule Base: [ In(x^y) ] --> [ Out(x) ]
rule Inverted: [ In(inv(x)) ] --> [ Out(x) ]
rule Product: [ In(x), In(y) ] --> [ Out(x*y) ]
rule Quotient: [ In(x), In(y) ] --> [ Out(h(<x*inv(y), 'g'^x>)) ]
rule Divided: [ In(x*y), In(x) ] --> [ Out(y) ]
rule Root: [ In(x*x), In(y*y*y) ] --> [ Out(y*x) ]
rule Exponent: [ In('g'^e) ] --> [ Out(e) ]
rule Split: [ In(x*y) ] --> [ Out(x) ]
rule Under: [ In(h(x*y)) ] --> [ Out(x) ]
rule Names: [ Fr(~x), Fr(~y) ] --> [ Out(~x*~y) ]
rule Stored: [ St(x), In(y) ] --> [ Out(x*y) ]
rule Paired: [ In(<x, y>) ] --> [ Out(x*y) ]
rule Constant: [ In(x) ] --> [ Out(x*'g') ]
rule Cubed: [ St(x*x) ] --> [ Out(x*x*x) ]
end

namespace Shapes

/-- **Sixteen rules pass and eight do not.**

A conclusion may exponentiate and invert what the premises expose (`Power`, `Inverse`), and
repeat a term of a premise as a whole, a product too (`Repeat`, `Same`).  An exponent of a
conclusion may hold anything: a product (`ExponentProduct`), or a variable that the premises have
in an exponent only (`ExponentOnly`).  A premise exposes the base of an exponentiation and the
argument of an inverse (`Base`, `Inverted`).  And a conclusion may multiply and invert terms the
attacker knows, at any depth (`Product`, `Quotient`).

What a rule is given is read modulo the group laws.  `inv(y)*inv(x)` is the inverse of the
product `x*y` of a premise (`Reordered`); `y` is the received `x*y` divided by the received `x`
(`Divided`); and the sixth power of `y*x` is a product of the received `x*x` and `y*y*y`
(`Root`).

A conclusion may not use, outside an exponent, a variable that the premises have only below a
symbol of the theory: an exponent (`Exponent`) or a factor of a product (`Split`, `Under`), unless
a premise exposes it elsewhere (`Both`).  Nor multiply a term the attacker does not know before
the step: a fresh name or a public constant (`Names`, `Constant`), a term of a state fact
(`Stored`), a part of a known term (`Paired`).  `Cubed` shows that the check is not complete: the
factors of an instance of `x*x*x` are factors of the instance of `x*x`, but the conclusion is not
the term its premise exposes, and the premise is no term the attacker knows. -/
example : unrestrictedRules theorySymbols registry =
    ["Exponent", "Split", "Under", "Names", "Stored", "Paired", "Constant", "Cubed"] := by
  decide +kernel

example : multRestrictedB theorySymbols registry = false := by decide +kernel

/-- What a premise exposes: itself and, below `pair`, its components; of an exponentiation the
base, not the exponent; the argument of an inverse; a product as a whole. -/
example : exposed theorySymbols registry.theory.argwise
    (.func Fun.pair [.func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
      .func Fun.inv [.func Fun.mult [.metaVar ⟨2⟩, .metaVar ⟨3⟩]]]) =
    [.func Fun.pair [.func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩],
        .func Fun.inv [.func Fun.mult [.metaVar ⟨2⟩, .metaVar ⟨3⟩]]],
      .func Fun.exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩,
      .func Fun.inv [.func Fun.mult [.metaVar ⟨2⟩, .metaVar ⟨3⟩]],
      .func Fun.mult [.metaVar ⟨2⟩, .metaVar ⟨3⟩]] := by decide +kernel

/-- **The attacker's rules pass**, the three that conclude a product among them: `ku_mult`,
`d_mult_0` and `d_mult_1` multiply the terms of two `KU` or `KD` premises. -/
example : (registry.rules.filter fun lr =>
      decide (lr.role = .attacker) && !ruleRestricted theorySymbols registry lr.rule).map
    (·.name) = [] := by decide +kernel

section Given

abbrev P := protocolSig.GTermPattern

def x : P := .metaVar ⟨0⟩
def y : P := .metaVar ⟨1⟩
private def z : P := .metaVar ⟨2⟩
private def times (a b : P) : P := .func Fun.mult [a, b]
private def inverse (a : P) : P := .func Fun.inv [a]

/-- What the attacker can make by multiplying the terms it knows, as written… -/
example :
    multipliable theorySymbols [x, y] (times x (inverse (times y (.func Fun.one [])))) = true ∧
    multipliable theorySymbols [x, y] (times x z) = false ∧
    multipliable theorySymbols [times x y] (times y x) = false := by decide +kernel

/-- …and equality modulo the group laws: of products, inverses and the unit, over the factors as
they are written. -/
example : sameProduct theorySymbols (times x y) (times y x) = true ∧
    sameProduct theorySymbols (times (times x y) (inverse y)) x = true ∧
    sameProduct theorySymbols (times (inverse y) (inverse x)) (inverse (times x y)) = true ∧
    sameProduct theorySymbols (times x y) (times y y) = false := by decide +kernel

/-- **A root of a product of known terms**: a term whose exponents are a rational combination of
the known terms'.  `y*z` is `(x*y*z)*inv(x)`; the square of `x*y*z` is `(x*y)*(y*z)*(z*x)`; and
`x*z` is no such combination of `x*y` and `y*z`, where `x*inv(z)` is. -/
example : rooted theorySymbols [times (times x y) z, x] (times y z) = true ∧
    rooted theorySymbols [times x y, times y z, times z x] (times x (times y z)) = true ∧
    rooted theorySymbols [times x y, times y z] (times x z) = false ∧
    rooted theorySymbols [times x y, times y z] (times x (inverse z)) = true := by decide +kernel

/-- **The elimination gives up above `eliminateBound`**, and the term is then not given by it.
The square of `x` is a ninth root of a product of the three known terms, with powers up to 7,
which is found; and a seventeenth root of the square of `x^17`, which is not looked for. -/
example :
    let power : P → Nat → P := fun a n => (List.replicate n a).foldr times (.func Fun.one [])
    rooted theorySymbols
      [times x (times (power y 2) (power z 3)), times (power x 2) (times (power y 3) z),
        times (power x 3) (times y (power z 2))] (times x x) = true ∧
    rooted theorySymbols [power x 16] (times x x) = true ∧
    rooted theorySymbols [power x 17] (times x x) = false := by decide +kernel

end Given

/-- **The attacker alone sends**: `isend` is the one rule that concludes an `In` fact, and it
has the term as a `KU` premise.  So the term of an `In` premise is one the attacker knows; were
it not, the rules that multiply or divide what they received would fail too. -/
example : sendsKnown theorySymbols registry = true ∧
    (registry.rules.filter fun lr =>
      !multRestricted theorySymbols registry.theory.argwise false lr.rule).map (·.name) =
    ["Product", "Quotient", "Divided", "Root", "Exponent", "Split", "Under", "Names", "Stored",
      "Paired", "Constant", "Cubed"] := by decide +kernel

end Shapes

/--
info: tamarin_theory: `registry` gets the redundancy criteria up to the commutative criterion, as it fails fresh names' requirements: these of its rules have a variable of a conclusion in no subterm that a premise has below argument-wise symbols, nor from a side condition: `Divided`, `Root`.
-/
#guard_msgs (substring := true) in
tamarin_theory Divides
builtins: diffie-hellman
rule Divided: [ In(x*y), In(x) ] --> [ Out(y) ]
rule Root: [ In(x*x), In(y*y*y) ] --> [ Out(y*x) ]
end

/-- **The requirement, for a model whose rules pass modulo the group laws**: the kernel runs the
elimination that finds what power of a conclusion is a product of the received terms. -/
theorem Divides.restricted : FactorRestricted Divides.registry Divides.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

/-! ## The repository's models -/

section Models

open Tamalean.Test.Spthy

/-- `dh_exponent.spthy` passes: its rules read an exponentiation as a whole, and conclude none
of its parts. -/
example : unrestrictedRules DHExponent.theorySymbols DHExponent.registry = [] := by
  decide +kernel

/-- `dh_exponent_product.spthy` passes: the product that `Gen` publishes, in `'g'^(~x*~y)`, is
an exponent.  `Unblind` and `Recover`, which read a product in an exponent, conclude nothing. -/
example : unrestrictedRules DHExponentProduct.theorySymbols DHExponentProduct.registry = [] := by
  decide +kernel

open Tamalean.Examples.DH in
/-- The signed Diffie–Hellman example passes, over its whole theory, and so does its registry with
a construction rule for every destructor, the bridge's internal step. -/
example : unrestrictedRules Dh.theorySymbols Dh.registry = [] ∧
    unrestrictedRules Dh.theorySymbols Dh.registry.withDestructorConstructions = [] := by
  decide +kernel

/-- **The requirement of the invariant**, for a model with destructor equations… -/
theorem dhExponent_restricted : FactorRestricted DHExponent.registry DHExponent.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

/-- …for one whose rules multiply in an exponent… -/
theorem dhExponentProduct_restricted :
    FactorRestricted DHExponentProduct.registry DHExponentProduct.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

open Tamalean.Examples.DH in
/-- …and for one with ground equations on top. -/
theorem dh_restricted : FactorRestricted Dh.registry Dh.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

open Tamalean.Examples.DH in
theorem dhFull_restricted :
    FactorRestricted Dh.registry.withDestructorConstructions Dh.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

end Models

/-! ## The invariant on a trace -/

tamarin_theory Leaks
builtins: diffie-hellman
rule Leak: [ Fr(~n), Fr(~k) ] --> [ Out(~n), Out(~k) ]
end

namespace Leaks

abbrev S := protocolSig
abbrev Term := S.GTerm

theorem restricted : FactorRestricted registry theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

def n : Term := .fresh 0
def k : Term := .fresh 1
private def nk : Term := .func Fun.mult [n, k]

/-- The attacker receives `~n` and `~k` and coerces both… -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [n]),
   (TextbookAttacker.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [n]),
   (AttackerRules.coerce S, vals [n]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k])]

/-- …and multiplies them: `ku_mult` concludes `KU(~n*~k)`. -/
def product : GLawfulProtocolRule S × S.TermValuation :=
  (AttackerRules.kuApply S Fun.mult (by decide), vals [n, k])

def dt : GDetailedTrace S := registry.traceOf (received ++ [product])

private theorem dt_traces : registry.DetailedTraces dt :=
  GRuleRegistry.replay_traces (by decide +kernel)

example : dt[7].conclusion = {GFact.KU nk} := by decide +kernel

/-- **The theorem on the last step**: in a state the first seven steps reach, each factor of the
product the step concludes is known, itself or its inverse. -/
theorem factors_known : ∃ s, GSteps registry initialState (dt.take 7) s ∧
    KnownUpToInverse theorySymbols s n ∧ KnownUpToInverse theorySymbols s k := by
  obtain ⟨s, hs, h⟩ := factor_invariant_at restricted dt_traces (i := 7) (by decide)
  have hf : GFact.KU nk ∈ dt[7].conclusion := by decide +kernel
  have hacc : ∀ u ∈ [n, k], AFactor theorySymbols u nk := fun u hu =>
    ⟨n, k, .refl _, .inl hu⟩
  exact ⟨s, hs, h _ hf nk (List.mem_singleton_self _) n (hacc n (by simp)),
    h _ hf nk (List.mem_singleton_self _) k (hacc k (by simp))⟩

/-- The same by evaluation: both names are known as `KU` in the state before the step. -/
example : ((registry.replay received).map fun s =>
    decide (Known s n ∧ Known s k)) = some true := by decide +kernel

end Leaks

/-! ## What the check still asks

For each thing the check asks, a model that fails by one rule, which fails by that alone, and a
run of the model on which the rule concludes a product with a factor that nobody knows, itself or
its inverse, before the step: the invariant fails, so the check cannot drop it. -/

/-! ### A product in a premise exposes no factor -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Split`
-/
#guard_msgs (substring := true) in
tamarin_theory Splits
builtins: diffie-hellman
rule Leak: [ Fr(~a) ] --> [ Out(~a) ]
rule Split: [ In(x*y) ] --> [ Out(x) ]
end

namespace Splits

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- The model fails the check, by `Split`. -/
example : unrestrictedRules theorySymbols registry = ["Split"] := by decide +kernel

def a : Term := .fresh 0
def b : Term := .fresh 1
private def ib : Term := .func Fun.inv [b]
private def aib : Term := .func Fun.mult [a, ib]

/-- The attacker receives `~a` and sends it back… -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]),
   (Leak, vals [a]),
   (AttackerRules.irecv S, vals [a]),
   (AttackerRules.coerce S, vals [a]),
   (AttackerRules.isend S, vals [a])]

/-- …and `Split` reads it as the product of `~a*inv(~b)` and `~b`, for a name `~b` that no step
generates: `(~a*inv(~b))*~b` is `~a` modulo the theory. -/
private def split : GLawfulProtocolRule S × S.TermValuation :=
  (Split, vals [aib, b])

/-- The run is a run of the model… -/
example : (registry.replay (received ++ [split])).isSome = true := by decide +kernel

/-- …whose last step sends the product `~a*inv(~b)`… -/
example : ((registry.traceOf (received ++ [split])).getLast?.map (·.conclusion)) =
    some {GFact.Out aib} := by decide +kernel

/-- …and neither `~b` nor its inverse is known before it, though `~a` is: the invariant fails
for a rule that takes a factor out of a product in a premise. -/
example : ((registry.replay received).map fun s =>
    (decide (Known s a), decide (KnownUpToInverse theorySymbols s b))) = some (true, false) := by
  decide +kernel

end Splits

/-! ### An exponent in a premise is not exposed -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Exponent`
-/
#guard_msgs (substring := true) in
tamarin_theory Exponents
builtins: diffie-hellman
rule Leak: [ Fr(~a), Fr(~b) ] --> [ Out('g'^(~a*~b)) ]
rule Exponent: [ In('g'^e) ] --> [ Out(e) ]
end

namespace Exponents

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- The model fails by `Exponent`; `Leak`, which multiplies in an exponent, passes. -/
example : unrestrictedRules theorySymbols registry = ["Exponent"] := by decide +kernel

def a : Term := .fresh 0
def b : Term := .fresh 1
def ab : Term := .func Fun.mult [a, b]
def gab : Term := .func Fun.exp [.const "g", ab]

/-- The attacker receives `'g'^(~a*~b)` and sends it back… -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]),
   (TextbookAttacker.fr S, vals [b]),
   (Leak, vals [a, b]),
   (AttackerRules.irecv S, vals [gab]),
   (AttackerRules.coerce S, vals [gab]),
   (AttackerRules.isend S, vals [gab])]

/-- …and `Exponent` sends its exponent. -/
private def exponent : GLawfulProtocolRule S × S.TermValuation :=
  (Exponent, vals [ab])

example : (registry.replay (received ++ [exponent])).isSome = true := by decide +kernel

example : ((registry.traceOf (received ++ [exponent])).getLast?.map (·.conclusion)) =
    some {GFact.Out ab} := by decide +kernel

/-- The attacker knows `'g'^(~a*~b)` before the step, and neither name nor its inverse. -/
example : ((registry.replay received).map fun s =>
    (decide (Known s gab), decide (KnownUpToInverse theorySymbols s a),
      decide (KnownUpToInverse theorySymbols s b))) = some (true, false, false) := by
  decide +kernel

end Exponents

/-! ### A destructor in a premise exposes nothing -/

tamarin_theory Projects
builtins: diffie-hellman
rule Leak: [ Fr(~c) ] --> [ Out(~c) ]
end

namespace Projects

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- `[In(fst(x))] --> [Out(x)]`: a rule that reads the first component of a pair and sends the
pair.  A model's rule applies no destructor, so it is added as a rule of the attacker's role. -/
private def unproject : GLawfulProtocolRule S where
  rule :=
    { name := "Unproject"
      params := [⟨0⟩]
      premises := [.In (.func Fun.fst [.metaVar ⟨0⟩])]
      actions := []
      conclusions := [.Out (.metaVar ⟨0⟩)] }
  role := .attacker

private def projecting : GRuleRegistry S := withRule registry unproject

/-- Its normalizer is the model's. -/
private instance : RegistryCarrier projecting := ⟨registry.theory⟩

example : unrestrictedRules theorySymbols projecting = ["Unproject"] := by decide +kernel

def a : Term := .fresh 1
def b : Term := .fresh 2
def c : Term := .fresh 0
def ab : Term := .func Fun.mult [a, b]
def pair : Term := .func Fun.pair [c, ab]

/-- The attacker receives `~c` and sends it back… -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [c]),
   (Leak, vals [c]),
   (AttackerRules.irecv S, vals [c]),
   (AttackerRules.coerce S, vals [c]),
   (AttackerRules.isend S, vals [c])]

/-- …and the rule reads it as the first component of `<~c, ~a*~b>`, which it sends. -/
private def projected : GLawfulProtocolRule S × S.TermValuation :=
  (unproject, vals [pair])

example : (projecting.replay (received ++ [projected])).isSome = true := by decide +kernel

example : ((projecting.traceOf (received ++ [projected])).getLast?.map (·.conclusion)) =
    some {GFact.Out pair} := by decide +kernel

example : ((projecting.replay received).map fun s =>
    (decide (Known s c), decide (KnownUpToInverse theorySymbols s a),
      decide (KnownUpToInverse theorySymbols s b))) = some (true, false, false) := by
  decide +kernel

end Projects

/-! ### The head of a ground equation in a premise exposes nothing -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Checked`
-/
#guard_msgs (substring := true) in
tamarin_theory Verifies
builtins: diffie-hellman
functions: sign/2, pk/1, verify/2, true/0
equations: verify(sign(m, k), pk(k)) = true
rule Checked: [ In(verify(s, k)) ] --> [ Out(s) ]
end

namespace Verifies

abbrev S := protocolSig
abbrev Term := S.GTerm

example : unrestrictedRules theorySymbols registry = ["Checked"] := by decide +kernel

def a : Term := .fresh 0
def b : Term := .fresh 1
private def sk : Term := .fresh 2
private def signature : Term := .func Fun.sign [.func Fun.mult [a, b], sk]
private def key : Term := .func Fun.pk [sk]
private def tt : Term := .func Fun.true []

/-- The attacker makes `true` and sends it… -/
private def sent : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.kuApply S Fun.true (by decide), vals []),
   (AttackerRules.isend S, vals [tt])]

/-- …and `Checked` reads it as the verification of a signature of `~a*~b`, which it sends. -/
private def checked : GLawfulProtocolRule S × S.TermValuation :=
  (Checked, vals [signature, key])

example : (registry.replay (sent ++ [checked])).isSome = true := by decide +kernel

example : ((registry.traceOf (sent ++ [checked])).getLast?.map (·.conclusion)) =
    some {GFact.Out signature} := by decide +kernel

example : ((registry.replay sent).map fun s =>
    (decide (Known s tt), decide (KnownUpToInverse theorySymbols s a),
      decide (KnownUpToInverse theorySymbols s b))) = some (true, false, false) := by
  decide +kernel

end Verifies

/-! ### A product of terms nobody knows -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Names`
-/
#guard_msgs (substring := true) in
tamarin_theory Names
builtins: diffie-hellman
rule Names: [ Fr(~x), Fr(~y) ] --> [ Out(~x*~y) ]
end

namespace Names

abbrev S := protocolSig
abbrev Term := S.GTerm

example : unrestrictedRules theorySymbols registry = ["Names"] := by decide +kernel

def x : Term := .fresh 0
def y : Term := .fresh 1
private def xy : Term := .func Fun.mult [x, y]

private def generated : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [x]),
   (TextbookAttacker.fr S, vals [y])]

/-- The rule sends the product of two names it has just generated. -/
private def names : GLawfulProtocolRule S × S.TermValuation :=
  (Names, vals [x, y])

example : (registry.replay (generated ++ [names])).isSome = true := by decide +kernel

example : ((registry.traceOf (generated ++ [names])).getLast?.map (·.conclusion)) =
    some {GFact.Out xy} := by decide +kernel

example : ((registry.replay generated).map fun s =>
    (decide (KnownUpToInverse theorySymbols s x), decide (KnownUpToInverse theorySymbols s y))) =
    some (false, false) := by decide +kernel

end Names

/-! ### A product of public names nobody knows -/

tamarin_theory Concretes
builtins: diffie-hellman
rule Leak: [ Fr(~a) ] --> [ Out(~a) ]
end

namespace Concretes

abbrev S := protocolSig
abbrev Term := S.GTerm

private def cd : Term := .func Fun.mult [.const "c", .const "d"]

/-- `[] --> [Out('c'*'d')]`, a product of two public names that no premise gives, written as the
frontend writes it (`GTerm.toPattern`); the rule is added by hand, as a rule of the attacker's
role. -/
private def constants : GLawfulProtocolRule S where
  rule :=
    { name := "Constants"
      params := []
      premises := []
      actions := []
      conclusions := [.Out (cd.toPattern)] }
  role := .attacker

private def withConstants : GRuleRegistry S := withRule registry constants

private instance : RegistryCarrier withConstants := ⟨registry.theory⟩

example : unrestrictedRules theorySymbols withConstants = ["Constants"] := by decide +kernel

/-- The rule sends the product as the first step of a run, when nothing is known. -/
example : ((withConstants.replay [(constants, vals [])]).isSome,
    (withConstants.traceOf [(constants, vals [])]).map (·.conclusion)) =
    (true, [{GFact.Out cd}]) := by decide +kernel

example : (decide (KnownUpToInverse theorySymbols (initialState : GState S) (.const "c")),
    decide (KnownUpToInverse theorySymbols (initialState : GState S) (.const "d"))) =
    (false, false) := by decide +kernel

end Concretes

/-! ### A term the attacker knows is known as a whole -/

/--
error: tamarin_theory: the built-in redundancy criteria do not apply to `registry`: normal deduction's requirements: these of its rules fail the multiplication restriction: `Paired`
-/
#guard_msgs (substring := true) in
tamarin_theory Pairs
builtins: diffie-hellman
rule Leak: [ Fr(~a), Fr(~b) ] --> [ Out(<~a, ~b>) ]
rule Paired: [ In(<x, y>) ] --> [ Out(x*y) ]
end

namespace Pairs

abbrev S := protocolSig
abbrev Term := S.GTerm

example : unrestrictedRules theorySymbols registry = ["Paired"] := by decide +kernel

def a : Term := .fresh 0
def b : Term := .fresh 1
def ab : Term := .func Fun.mult [a, b]
def pair : Term := .func Fun.pair [a, b]

/-- The attacker receives the pair `<~a, ~b>` and sends it back, without taking it apart… -/
def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [a]),
   (TextbookAttacker.fr S, vals [b]),
   (Leak, vals [a, b]),
   (AttackerRules.irecv S, vals [pair]),
   (AttackerRules.coerce S, vals [pair]),
   (AttackerRules.isend S, vals [pair])]

/-- …and `Paired` sends the product of its components. -/
private def paired : GLawfulProtocolRule S × S.TermValuation :=
  (Paired, vals [a, b])

example : (registry.replay (received ++ [paired])).isSome = true := by decide +kernel

example : ((registry.traceOf (received ++ [paired])).getLast?.map (·.conclusion)) =
    some {GFact.Out ab} := by decide +kernel

/-- The attacker knows the pair before the step, and neither component nor its inverse. -/
example : ((registry.replay received).map fun s =>
    (decide (Known s pair), decide (KnownUpToInverse theorySymbols s a),
      decide (KnownUpToInverse theorySymbols s b))) = some (true, false, false) := by
  decide +kernel

end Pairs

/-! ### The term of an `In` premise is known where the attacker alone sends -/

tamarin_theory Sends
builtins: diffie-hellman
rule Product: [ In(x), In(y) ] --> [ Out(x*y) ]
end

namespace Sends

abbrev S := protocolSig
abbrev Term := S.GTerm

/-- The model passes: `Product` multiplies two terms it received, which the attacker sent. -/
theorem restricted : FactorRestricted registry theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

/-- `[Fr(x)] --> [In(x)]`: a rule that sends a name the attacker does not know.  A model's rule
concludes no `In` fact, so it is added as a rule of the attacker's role. -/
private def inject : GLawfulProtocolRule S where
  rule :=
    { name := "Inject"
      params := [⟨0⟩]
      premises := [.Fr (.metaVar ⟨0⟩)]
      actions := []
      conclusions := [.In (.metaVar ⟨0⟩)] }
  role := .attacker

private def injecting : GRuleRegistry S := withRule registry inject

private instance : RegistryCarrier injecting := ⟨registry.theory⟩

/-- With it the attacker no longer sends alone, and `Product` fails: the terms of its `In`
premises do not count as known. -/
example : sendsKnown theorySymbols registry = true ∧
    sendsKnown theorySymbols injecting = false ∧
    unrestrictedRules theorySymbols injecting = ["Product"] := by decide +kernel

def x : Term := .fresh 0
def y : Term := .fresh 1
private def xy : Term := .func Fun.mult [x, y]

private def injected : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(TextbookAttacker.fr S, vals [x]),
   (TextbookAttacker.fr S, vals [y]),
   (inject, vals [x]),
   (inject, vals [y])]

/-- `Product` multiplies the two names that were sent past the attacker. -/
def product : GLawfulProtocolRule S × S.TermValuation :=
  (Product, vals [x, y])

example : (injecting.replay (injected ++ [product])).isSome = true := by decide +kernel

example : ((injecting.traceOf (injected ++ [product])).getLast?.map (·.conclusion)) =
    some {GFact.Out xy} := by decide +kernel

example : ((injecting.replay injected).map fun s =>
    (decide (KnownUpToInverse theorySymbols s x), decide (KnownUpToInverse theorySymbols s y))) =
    some (false, false) := by decide +kernel

end Sends

/-! ## Accessible positions -/

section Positions

open Shapes

abbrev T := protocolSig.GTerm

def x : T := .fresh 0
def y : T := .fresh 1
private def g : T := .const "g"

/-- The factors of a product below a free symbol and in the base of an exponentiation are
accessible… -/
example : AFactor theorySymbols x (.func Fun.h [.func Fun.exp [.func Fun.mult [x, y], g]]) :=
  ⟨x, y, .arg (List.mem_singleton_self _) (.arg (by decide) (.refl _)), .inl (by decide)⟩

/-- …below an inverse too, where the product's atoms are denominators… -/
example : AFactor theorySymbols y (.func Fun.inv [.func Fun.mult [x, .func Fun.inv [y]]]) :=
  ⟨x, .func Fun.inv [y], .arg (List.mem_singleton_self _) (.refl _), .inr (by decide)⟩

/-- …and those of a product in an exponent are not. -/
example (u : T) : ¬ AFactor theorySymbols u (.func Fun.exp [g, .func Fun.mult [x, y]]) :=
  fun h => not_afactor_const _ _ (afactor_exp.mp h)

end Positions

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Metatheory.Theories.DHGroup.factor_invariant,
      ``Tamalean.Metatheory.Theories.DHGroup.factor_invariant_at,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorRestricted.atoms_known,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorRestricted.factorsKnown,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorRestricted.invariant,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorCarrier.rule_afactor,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorCarrier.sameProduct_sound,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorCarrier.rooted_atoms,
      ``Tamalean.Metatheory.Theories.DHGroup.FactorCarrier.withDestructors,
      ``Tamalean.Metatheory.Theories.DHGroup.top_afactorsClosed,
      ``Tamalean.Metatheory.Theories.DHGroup.DHCarrier.factor_cases,
      ``dhExponent_restricted, ``dhExponentProduct_restricted, ``dh_restricted,
      ``dhFull_restricted, ``Divides.restricted, ``Leaks.restricted, ``Leaks.factors_known,
      ``Sends.restricted] do
    for ax in ← Lean.collectAxioms thm (onUnresolved := .interactive) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Metatheory.Theories.DHGroup.factor_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.DHGroup.factor_invariant

end Tamalean.Test.Theories.DHFactorInvariant
