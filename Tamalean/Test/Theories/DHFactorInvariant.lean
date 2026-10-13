import Tamalean.Theories.DHGroup.FactorInvariant
import Tamalean.Examples.DH.Model
import Tamalean.Test.Spthy.DHExponent
import Tamalean.Test.Spthy.DHExponentProduct

/-!
# The multiplication restriction and the factor invariant, end to end

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps hold for models whose
rules do not multiply, which Tamarin checks (`multRestrictedReport'`).  For the registries that
pass the check, `DHGroup.factor_invariant` says that the attacker knows, up to inverse, every
factor of every product a concluded fact exposes.  What is checked here:

* **the check on the shapes of a rule** (`Shapes`): which rules are multiplication restricted and
  which are not, with the attacker's own rules among the ones that pass;
* **the check on the repository's models**, by the kernel: `dh_exponent.spthy` and the signed
  Diffie–Hellman example pass, with their ground layer and with the full attacker's destructor
  constructions; `dh_exponent_product.spthy` fails by its rule `Gen`, which publishes
  `'g'^(~x*~y)`;
* **the requirement** `FactorRestricted`, for a carrier with destructor equations and for one
  with ground equations on top;
* **the invariant on a trace** (`Leaks`): the attacker multiplies two received names, and the
  theorem gives that each factor of the product is known before the step;
* **why a product in a premise exposes nothing** (`Splits`): on a trace of
  `[In(x*y)] --> [Out(x)]` the rule sends `~a*inv(~b)` after reading `~a`, and neither `~b` nor
  its inverse is known;
* the accessible positions of a term, and the proofs' axioms.
-/

namespace Tamalean.Test.Theories.DHFactorInvariant

open Tamalean.Core Tamalean.Core.Frontend Tamalean.Theories.DHGroup

/-- A positional valuation, in the frontend's first-occurrence order of a rule's variables. -/
private def vals {S : GProtocolSignature} (ts : List S.GTerm) : S.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-! ## The shapes of a rule -/

tamarin_theory Shapes
builtins: diffie-hellman
functions: h/1
rule Forward: [ In(x) ] --> [ Out(h(x)) ]
rule Power: [ In(x), In(y) ] --> [ Out(x^y) ]
rule Inverse: [ In(x) ] --> [ Out(inv(x)) ]
rule Key: [ Fr(~x) ] --> [ !Pk($A, 'g'^~x), Out('g'^~x) ]
rule Repeat: [ !Pk(A, 'g'^e) ] --> [ Out(h('g'^e)) ]
rule Both: [ In(x*y), In(x) ] --> [ Out(x) ]
rule Product: [ In(x), In(y) ] --> [ Out(x*y) ]
rule ExponentProduct: [ Fr(~x), Fr(~y) ] --> [ Out('g'^(~x*~y)) ]
rule Exponent: [ In('g'^e) ] --> [ Out(e) ]
rule Split: [ In(x*y) ] --> [ Out(x) ]
rule Under: [ In(h(x*y)) ] --> [ Out(x) ]
end

namespace Shapes

/-- **Six rules pass and five do not.**  A conclusion may exponentiate and invert what the
premises expose (`Power`, `Inverse`), and repeat a theory term of a premise as a whole
(`Repeat`).  It may not multiply, in an exponent either (`Product`, `ExponentProduct`); nor use a
variable that the premises have only below a symbol of the theory: an exponent (`Exponent`) or a
factor of a product (`Split`, `Under`), unless a premise exposes it elsewhere (`Both`). -/
example : unrestrictedRules theorySymbols registry =
    ["Product", "ExponentProduct", "Exponent", "Split", "Under"] := by decide +kernel

example : multRestrictedB theorySymbols registry = false := by decide +kernel

/-- What a premise exposes: itself and, below `pair`, its components; an exponentiation as a
whole. -/
example : exposed registry.theory.argwise
    (.func .pair [.metaVar ⟨0⟩, .func .exp [.concrete (.const "g"), .metaVar ⟨1⟩]]) =
    [.func .pair [.metaVar ⟨0⟩, .func .exp [.concrete (.const "g"), .metaVar ⟨1⟩]],
      .metaVar ⟨0⟩, .func .exp [.concrete (.const "g"), .metaVar ⟨1⟩]] := by decide +kernel

/-- **The attacker's rules pass**: all are multiplication restricted but the three that conclude
a product, which multiply two terms they know. -/
example : (registry.rules.filter fun lr =>
      !multRestricted theorySymbols.mult registry.theory.argwise lr.rule).map (·.name) =
    ["ku_mult", "d_mult_0", "d_mult_1", "Product", "ExponentProduct", "Exponent", "Split",
      "Under"] := by decide +kernel

example : (registry.rules.filter fun lr => multipliesKnown theorySymbols.mult lr.rule).map
    (·.name) = ["iequality", "ku_mult", "d_mult_0", "d_mult_1"] := by decide +kernel

end Shapes

/-! ## The repository's models -/

section Models

open Tamalean.Test.Spthy

/-- `dh_exponent.spthy` passes: its rules read an exponentiation as a whole, and conclude none
of its parts. -/
example : unrestrictedRules DHExponent.theorySymbols DHExponent.registry = [] := by
  decide +kernel

/-- `dh_exponent_product.spthy` fails by `Gen`, which publishes `'g'^(~x*~y)`.  `Unblind` and
`Recover`, which read a product in an exponent and conclude nothing, pass. -/
example : unrestrictedRules DHExponentProduct.theorySymbols DHExponentProduct.registry =
    ["Gen"] := by decide +kernel

open Tamalean.Examples.DH in
/-- The signed Diffie–Hellman example passes, over its whole theory and without its ground
equation, and so does its full attacker, which also applies destructors. -/
example : unrestrictedRules DH.theorySymbols DH.registry = [] ∧
    unrestrictedRules DH.theorySymbols DH.baseRegistry = [] ∧
    unrestrictedRules DH.theorySymbols DH.registry.withDestructorConstructions = [] := by
  decide +kernel

/-- **The requirement of the invariant**, for a model with destructor equations… -/
theorem dhExponent_restricted : FactorRestricted DHExponent.registry DHExponent.theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

open Tamalean.Examples.DH in
/-- …and for one with ground equations on top. -/
theorem dh_restricted : FactorRestricted DH.registry DH.theorySymbols :=
  ⟨FactorCarrier.withGround _ _ _ _ _ _ _, by decide +kernel⟩

open Tamalean.Examples.DH in
theorem dhFull_restricted :
    FactorRestricted DH.registry.withDestructorConstructions DH.theorySymbols :=
  ⟨FactorCarrier.withGround _ _ _ _ _ _ _, by decide +kernel⟩

end Models

/-! ## The invariant on a trace -/

tamarin_theory Leaks
builtins: diffie-hellman
rule Leak: [ Fr(~n), Fr(~k) ] --> [ Out(~n), Out(~k) ]
end

namespace Leaks

private abbrev S := protocolSig
private abbrev Term := S.GTerm

theorem restricted : FactorRestricted registry theorySymbols :=
  ⟨FactorCarrier.withDestructors _ _ _ _, by decide +kernel⟩

private def n : Term := .fresh 0
private def k : Term := .fresh 1
private def nk : Term := .func .mult [n, k]

/-- The attacker receives `~n` and `~k` and coerces both… -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [n]),
   (AttackerRules.fr S, vals [k]),
   (Leak, vals [n, k]),
   (AttackerRules.irecv S, vals [n]),
   (AttackerRules.coerce S, vals [n]),
   (AttackerRules.irecv S, vals [k]),
   (AttackerRules.coerce S, vals [k])]

/-- …and multiplies them: `ku_mult` concludes `KU(~n*~k)`. -/
private def product : GLawfulProtocolRule S × S.TermValuation :=
  (AttackerRules.kuApply S .mult (by decide), vals [n, k])

private def dt : GDetailedTrace S := registry.traceOf (received ++ [product])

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

/-! ## A product in a premise exposes nothing -/

tamarin_theory Splits
builtins: diffie-hellman
rule Leak: [ Fr(~a) ] --> [ Out(~a) ]
rule Split: [ In(x*y) ] --> [ Out(x) ]
end

namespace Splits

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-- The model fails the check, by `Split`. -/
example : unrestrictedRules theorySymbols registry = ["Split"] := by decide +kernel

private def a : Term := .fresh 0
private def b : Term := .fresh 1
private def ib : Term := .func .inv [b]
private def aib : Term := .func .mult [a, ib]

/-- The attacker receives `~a` and sends it back… -/
private def received : List (GLawfulProtocolRule S × S.TermValuation) :=
  [(AttackerRules.fr S, vals [a]),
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

/-! ## Accessible positions -/

section Positions

open Shapes

private abbrev T := protocolSig.GTerm

private def x : T := .fresh 0
private def y : T := .fresh 1
private def g : T := .const "g"

/-- The factors of a product below a free symbol and in the base of an exponentiation are
accessible… -/
example : AFactor theorySymbols x (.func .h [.func .exp [.func .mult [x, y], g]]) :=
  ⟨x, y, .arg (List.mem_singleton_self _) (.arg (by decide) (.refl _)), .inl (by decide)⟩

/-- …below an inverse too, where the product's atoms are denominators… -/
example : AFactor theorySymbols y (.func .inv [.func .mult [x, .func .inv [y]]]) :=
  ⟨x, .func .inv [y], .arg (List.mem_singleton_self _) (.refl _), .inr (by decide)⟩

/-- …and those of a product in an exponent are not. -/
example (u : T) : ¬ AFactor theorySymbols u (.func .exp [g, .func .mult [x, y]]) :=
  fun h => not_afactor_const _ _ (afactor_exp.mp h)

end Positions

/-! ## Axioms -/

-- Lean's axioms only.
run_meta do
  for thm in [``Tamalean.Theories.DHGroup.factor_invariant,
      ``Tamalean.Theories.DHGroup.factor_invariant_at,
      ``Tamalean.Theories.DHGroup.FactorRestricted.atoms_known,
      ``Tamalean.Theories.DHGroup.FactorRestricted.factorsKnown,
      ``Tamalean.Theories.DHGroup.FactorCarrier.rule_afactor,
      ``Tamalean.Theories.DHGroup.FactorCarrier.withDestructors,
      ``Tamalean.Theories.DHGroup.FactorCarrier.withGround,
      ``Tamalean.Theories.DHGroup.top_afactorsClosed,
      ``Tamalean.Theories.DHGroup.DHCarrier.factor_cases,
      ``dhExponent_restricted, ``dh_restricted, ``dhFull_restricted, ``Leaks.restricted,
      ``Leaks.factors_known] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} depends on the axiom {ax}"

/--
info: 'Tamalean.Theories.DHGroup.factor_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.DHGroup.factor_invariant

end Tamalean.Test.Theories.DHFactorInvariant
