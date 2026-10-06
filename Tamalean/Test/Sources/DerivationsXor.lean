import Tamalean.Test.Attacker.XorGap

/-!
# Derivations through xor, run on instances

In a model with xor an extraction path may cross a sum: the attacker cancels the siblings of
the summand he is after, which he must know, with the theory's deconstruction rule `d_xor_0`,
`[KD x, KU y] --> [KD x ⊕ y]`.  A source case records such a derivation as a shape modulo the
equations (`DerivationShape.extractModulo`, `extractLiftModulo`): each step of its path names
its rule and the keys that are the rule's `KU` premises.  On the pair-gap model
(`Tamalean/Test/Attacker/XorGap.lean`), whose rule outputs `<~s, ~t> ⊕ ~m` and `~m`, this file
pins down:

* the steps of a derivation through the sum at an instance, by the names of their rules, and
  that they replay after the rule's step and end in a state that holds the queried fact;
* what `run` checks at the instance: the key must be among the ingredient facts, and it must
  be what cancels;
* that a derivation modulo the equations continues the trace as the others do: it resumes at a
  known `KD`, and the lift of a pair it reaches projects and rebuilds;
* a sum of three, crossed in two steps.

`Tamalean/Test/Sources/Derivations.lean` has the same for the shapes that cross no symbol of a
theory, on a model without a builtin.
-/

namespace Tamalean.Test.Sources.DerivationsXor

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Witness
open Tamalean.Test.Attacker.XorPairGap

private abbrev S := protocolSig
private abbrev Term := S.GTerm

/-! ## The setting -/

/-- The model's criteria, as the frontend declares them. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- What a derivation reads from them: `pair` is transparent.  The fresh-names criterion and the
ordering of deconstruction before construction are not among the criteria of a model with an
equational builtin. -/
example : criteria.checkerData.transparent = [(.pair, 2)] ∧
    criteria.checkerData.freshNames = false ∧ criteria.checkerData.kdBeforeKu = false := by
  decide +kernel

private def s : Term := .fresh 0
private def t : Term := .fresh 1
private def m : Term := .fresh 2
private def pairT (a b : Term) : Term := .func .pair [a, b]
private def xorT (a b : Term) : Term := .func .xor [a, b]

/-- The first output at the instance, `<~s, ~t> ⊕ ~m`, as the registry normalizes it. -/
private def C : Term := registry.theory.normTerm (xorT (pairT s t) m)

/-- The rule's step: the state then holds `Out(<~s, ~t> ⊕ ~m)` and `Out(~m)`. -/
private def setup : List (StepD S) := Witness.ofNamed registry
  [("fr", [s]), ("fr", [t]), ("fr", [m]), ("R", [s, t, m])]

/-- The names of the steps' rules. -/
private def names (steps : Option (List (StepD S))) : Option (List String) :=
  steps.map (·.map fun st => (registry.rules[st.rule]?.map (·.name)).getD "?")

/-- The index of the rule of that name in the registry. -/
private def rule (name : String) : Nat := registry.rules.findIdx (·.name == name)

/-- The steps replay after `pre`, and the state then holds `fact`. -/
private def runsTo (pre : List (StepD S)) (steps : Option (List (StepD S)))
    (fact : GFact S) : Bool :=
  match steps with
  | some steps =>
      match replayD registry (pre ++ steps) with
      | some st => st.persistent.contains fact || st.linear.contains fact
      | none => false
  | none => false

/-! ## The steps at the instance

The path to `~s` in the first output crosses the sum with `d_xor_0`, whose key is the first of
the keys, `~m`, and the pair with `kd_fst`, which names none. -/

private def pathS : List (Nat × List Nat) := [(rule "d_xor_0", [0]), (rule "kd_fst", [])]

/-- `KU(~m)`, received in the second output: `irecv`, `coerce`. -/
private def kuM : Option (List (StepD S)) :=
  (DerivationShape.extractLift []).steps registry criteria.checkerData {} (.KU m) [.Out m]

example : names kuM = some ["irecv", "coerce"] := by decide +kernel
example : runsTo setup kuM (.KU m) = true := by decide +kernel

/-- The trace so far: the rule's step, and the attacker learning `~m`. -/
private def withKey : List (StepD S) := setup ++ kuM.getD []

/-- `KU(~s)`: the sum received, `~m` cancelled, the pair projected, the name coerced. -/
private def kuS (known : Knowledge S := {}) : Option (List (StepD S)) :=
  (DerivationShape.extractLiftModulo pathS).steps registry criteria.checkerData known (.KU s)
    [.Out C, .KU m]

example : names kuS = some ["irecv", "d_xor_0", "kd_fst", "coerce"] := by decide +kernel
example : runsTo withKey kuS (.KU s) = true := by decide +kernel

/-- The step through the sum is `d_xor_0` at the sum and the key: it concludes `KD` of the
pair. -/
example : ((kuS).bind (·[1]?)).map (·.vals) = some [C, m] := by decide +kernel
example : registry.theory.normTerm (xorT C m) = pairT s t := by decide +kernel

/-- `KD(<~s, ~t>)`, by the extraction alone. -/
private def kdPair : Option (List (StepD S)) :=
  (DerivationShape.extractModulo [(rule "d_xor_0", [0])]).steps registry criteria.checkerData {}
    (.KD (pairT s t)) [.Out C, .KU m]

example : names kdPair = some ["irecv", "d_xor_0"] := by decide +kernel
example : runsTo withKey kdPair (.KD (pairT s t)) = true := by decide +kernel

/-! ## What is checked at the instance

A step of a path is the rule's instance at the current term and the keys the step names, and it
is emitted only if its premises are the current term's `KD` and ingredient facts.  The position
the path ends at must be the queried term. -/

/-- Without the key among the ingredient facts there is no step. -/
example : (DerivationShape.extractModulo [(rule "d_xor_0", [0])]).steps registry
    criteria.checkerData {} (.KD (pairT s t)) [.Out C] = none := by decide +kernel

/-- A key that is no sibling cancels nothing: the path does not end at the pair. -/
example : (DerivationShape.extractModulo [(rule "d_xor_0", [0])]).steps registry
    criteria.checkerData {} (.KD (pairT s t)) [.Out C, .KU t] = none := by decide +kernel

/-- A path that names a projection where the term is a sum is no derivation. -/
example : (DerivationShape.extractModulo [(rule "kd_fst", [])]).steps registry
    criteria.checkerData {} (.KD (pairT s t)) [.Out C, .KU m] = none := by decide +kernel

/-! ## What the attacker knows, and the lift

The extraction resumes at the deepest position whose `KD` is known, and a known fact has the
empty derivation.  The lift of a pair the path reaches projects and rebuilds it, as for every
extraction. -/

example : names (kuS { kd := [C] }) = some ["d_xor_0", "kd_fst", "coerce"] := by decide +kernel

example : names (kuS { kd := [pairT s t] }) = some ["kd_fst", "coerce"] := by decide +kernel

example : names (kuS { ku := [s] }) = some [] := by decide +kernel

/-- `KU(<~s, ~t>)` out of the sum: each component is projected and coerced, and the pair is
rebuilt. -/
private def kuPair : Option (List (StepD S)) :=
  (DerivationShape.extractLiftModulo [(rule "d_xor_0", [0])]).steps registry
    criteria.checkerData {} (.KU (pairT s t)) [.Out C, .KU m]

example : names kuPair =
    some ["irecv", "d_xor_0", "kd_fst", "coerce", "kd_snd", "coerce", "ku_pair"] := by
  decide +kernel
example : runsTo withKey kuPair (.KU (pairT s t)) = true := by decide +kernel

/-! ## A sum of three

`(~s ⊕ ~t) ⊕ ~m` is two applications of `⊕`, and the path to `~s` two steps of `d_xor_0`, each
with its own key: `~m`, then `~t`. -/

private def sum3 : Term := registry.theory.normTerm (xorT (xorT s t) m)

example : names ((DerivationShape.extractLiftModulo
      [(rule "d_xor_0", [0]), (rule "d_xor_0", [1])]).steps registry criteria.checkerData {}
      (.KU s) [.Out sum3, .KU m, .KU t]) =
    some ["irecv", "d_xor_0", "d_xor_0", "coerce"] := by decide +kernel

/-! ## The certificates

The certificates of recorded derivations (`DerivationShape.run_sound`) are stated for the
shapes that cross no symbol of a theory: they exclude these two. -/

example : (DerivationShape.extractModulo []).modulo = true ∧
    (DerivationShape.extractLiftModulo []).modulo = true ∧
    (DerivationShape.extractLift []).modulo = false := by decide

end Tamalean.Test.Sources.DerivationsXor
