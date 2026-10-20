import Tamalean.Test.Attacker.XorGap
import Tamalean.Examples.Xor.ExposureLaw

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
* a sum of three, crossed in two steps;
* the cases of `KU` of a name of the rule that are extracted from the outputs of the step that
  generated it (`TheoryExtraction.ownOutputCases`), with their keys and the shapes they record:
  through `d_xor_0` and `kd_fst` for `~s`; out of the sum with the pair as the key, or received
  as it is, for `~m`;
* the model's source, which has those cases in front of the cases of the exposure analysis;
* LAK06's source, which has them too, for the two names of LAK06 that reach the attacker.

`Tamalean/Test/Sources/Derivations.lean` has the same for the shapes that cross no symbol of a
theory, on a model without a builtin.
-/

namespace Tamalean.Test.Sources.DerivationsXor

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Witness
open Tamalean.Core.TheoryExtraction Tamalean.Test.Attacker.XorPairGap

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

/-! ## The cases extracted from the step's outputs

The context records the rule's step: the names it takes from `Fr`, and the outputs it
concludes.  `KU(~s)` has one case, from the first output: its key is the sibling `~m`, and its
path is the one above.  `KU(~m)` has two: out of the sum, with the pair for the key; and the
second output as it is, a path that crosses nothing, and so a shape of the kind the derived
sources record. -/

private def mv (i : Nat) : S.GTermPattern := .metaVar ⟨i⟩

/-- The pattern of the first output, `<?0, ?1> ⊕ ?2`. -/
private def sumP : S.GTermPattern := .func .xor [.func .pair [mv 0, mv 1], mv 2]

/-- The rule's step at `#0`, as the search records it: a node. -/
private def stepNode : Constraint S := .node ⟨0⟩ ⟨R, [mv 0, mv 1, mv 2]⟩

/-- A context with the rule's step and the queried fact, as a source reads it
(`Ctx.sourceView`). -/
private def stepCtx (F : GFactPattern S) : Ctx S := Ctx.sourceView [stepNode, .factInState F ⟨1⟩]

/-- The extracted cases of `KU(?i)` in the context `ctx`. -/
private def extracted (i : Nat) (ctx : Ctx S := stepCtx (.KU (mv i))) : List (FactSourceCase S) :=
  ownOutputCases registry axioms (Tamalean.Theories.Xor.cancelMoves Fun.xor) (mv i) ctx

/-- A shape, with the names of the rules on its path and, for each, the argument it selects
(a path that crosses no symbol of the theory) or the keys it names (a path modulo the
equations). -/
private def shape : Option DerivationShape → Option (String × List (String × List Nat))
  | none => none
  | some .construct => some ("construct", [])
  | some .lift => some ("lift", [])
  | some (.extract p) => some ("extract", p.map fun x => (registry.names[x.1]?.getD "?", [x.2]))
  | some (.extractLift p) =>
      some ("extractLift", p.map fun x => (registry.names[x.1]?.getD "?", [x.2]))
  | some (.extractModulo p) =>
      some ("extractModulo", p.map fun x => (registry.names[x.1]?.getD "?", x.2))
  | some (.extractLiftModulo p) =>
      some ("extractLiftModulo", p.map fun x => (registry.names[x.1]?.getD "?", x.2))

example : (extracted 0).map (·.description) = ["extracted from the output of R"] := by
  decide +kernel

example : (extracted 0).map (·.ingredientFacts) = [[.Out sumP, .KU (mv 2)]] := by decide +kernel

example : (extracted 0).map (shape ·.derivation) =
    [some ("extractLiftModulo", [("d_xor_0", [0]), ("kd_fst", [])])] := by decide +kernel

example : (extracted 2).map (·.ingredientFacts) =
    [[.Out sumP, .KU (.func .pair [mv 0, mv 1])], [.Out (mv 2)]] := by decide +kernel

example : (extracted 2).map (shape ·.derivation) =
    [some ("extractLiftModulo", [("d_xor_0", [0])]), some ("extractLift", [])] := by
  decide +kernel

/-- The valuation sending `?k` to the `k`-th term. -/
private def val (l : List Term) : S.TermValuation := fun id => l.getD id.val (.const "")

/-- At the instance the case of `KU(~s)` has the steps above. -/
example : names ((extracted 0)[0]?.bind
      (·.stepsAt registry criteria.checkerData {} (.KU (mv 0)) (val [s, t, m]))) =
    some ["irecv", "d_xor_0", "kd_fst", "coerce"] := by decide +kernel

/-- A name the context pins to no honest step has no case. -/
example : extracted 0 [.factInState (.KU (mv 0)) ⟨1⟩] = [] := by decide +kernel

/-- The step's outputs are read after the context's definitions.  Here a later instance of the
rule at `#3` takes `Fr(?5)`, and the context has identified `?5` with `?2`: the cases of
`KU(?5)` are those of `KU(?2)`, from the outputs of both steps, the second output of the two
one after the definitions. -/
example : (extracted 5 (Ctx.sourceView [.eqTerm (mv 5) (mv 2), .node ⟨3⟩ ⟨R, [mv 3, mv 4, mv 5]⟩,
      stepNode, .factInState (.KU (mv 5)) ⟨1⟩])).map (·.ingredientFacts) =
    [[.Out (.func .xor [.func .pair [mv 3, mv 4], mv 2]), .KU (.func .pair [mv 3, mv 4])],
     [.Out (mv 2)], [.Out sumP, .KU (.func .pair [mv 0, mv 1])]] := by decide +kernel

/-! ## In the model's source

The model's source (`XorPairGap.Sources.source`) has the extracted cases in front of the four
cases of the exposure analysis, which cover (`SourceRefinement.withCases`).  Three of those have
the name under `xor` and record no derivation; the fourth, the output `~m` itself, records its
receipt and lift (`extractLift []`). -/

/-- The cases the model's default sources give `KU(?i)`. -/
private def casesOf (i : Nat) : List (FactSourceCase S) :=
  ((registry.resolveSources DefaultSources.sources (.KU (mv i))).refined.bind
    (·.alternatives (Supply.ofCtx (stepCtx (.KU (mv i)))) (stepCtx (.KU (mv i))))).getD []

example : (casesOf 0).map (·.description) = ["extracted from the output of R", "R outputs it",
    "R outputs it", "R outputs it", "R outputs it"] := by decide +kernel

example : (casesOf 0).map (·.ingredientFacts) =
    [[.Out sumP, .KU (mv 2)],
     [.Out (.func .xor [.func .pair [mv 0, mv 4], mv 5])],
     [.Out (.func .xor [.func .pair [mv 3, mv 0], mv 5])],
     [.Out (.func .xor [.func .pair [mv 3, mv 4], mv 0])],
     [.Out (mv 0)]] := by decide +kernel

example : (casesOf 0).map (shape ·.derivation) =
    [some ("extractLiftModulo", [("d_xor_0", [0]), ("kd_fst", [])]), none, none, none,
      some ("extractLift", [])] := by
  decide +kernel

example : (casesOf 0).take 1 = extracted 0 ∧ (casesOf 2).take 2 = extracted 2 := by
  decide +kernel

/-! ## The certificates

The certificates of recorded derivations (`DerivationShape.run_sound`) are stated for the
shapes that cross no symbol of a theory: they exclude these two. -/

example : (DerivationShape.extractModulo []).modulo = true ∧
    (DerivationShape.extractLiftModulo []).modulo = true ∧
    (DerivationShape.extractLift []).modulo = false := by decide

end Tamalean.Test.Sources.DerivationsXor

namespace Tamalean.Test.Sources.DerivationsLAK06

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.Xor.LAK06

/-! ## LAK06

LAK06's source (`Tamalean/Examples/Xor/ExposureLaw.lean`) has the extracted cases in front of
the analysis's as well.  Its names that reach the attacker cross no sum: the reader's challenge
`~r0` is its own output, and the tag's nonce `~r1` is projected out of the tag's reply,
`<~r1, h(r0 ⊕ ~r1 ⊕ ~k)>`.  So their cases record `extractLift`, the analysis's case of the reply
as well as the extracted one.  Under `h` nothing is reached: the reply gives no case for `~k`. -/

private abbrev L := protocolSig

private def mv (i : Nat) : L.GTermPattern := .metaVar ⟨i⟩

/-- The tag's reply, with `?0` for `~k`, `?1` for `~r1` and `?2` for `r0`. -/
private def reply : L.GTermPattern :=
  .func .pair [mv 1, .func .h [.func .xor [.func .xor [mv 2, mv 1], mv 0]]]

/-- A context that records the tag's step at `#0`, a node, with the query, as a source reads it
(`Ctx.sourceView`). -/
private def tagCtx (i : Nat) : Ctx L :=
  Ctx.sourceView [.node ⟨0⟩ ⟨tag1, [mv 0, mv 1, mv 2]⟩, .factInState (.KU (mv i)) ⟨1⟩]

/-- The cases LAK06's default sources give `KU(?i)` there. -/
private def casesOf (i : Nat) : List (FactSourceCase L) :=
  ((registry.resolveSources DefaultSources.sources (.KU (mv i))).refined.bind
    (·.alternatives (Supply.ofCtx (tagCtx i)) (tagCtx i))).getD []

/-- The rules of an `extractLift` path, by name, with the argument each selects. -/
private def path : Option DerivationShape → Option (List (String × Nat))
  | some (.extractLift p) => some (p.map fun x => (registry.names[x.1]?.getD "?", x.2))
  | _ => none

example : (casesOf 1).map (·.description) =
    ["extracted from the output of tag1", "tag1 outputs it"] := by decide +kernel

example : (casesOf 1).map (·.ingredientFacts) = [[.Out reply],
    [.Out (.func .pair [mv 1, .func .h [.func .xor [.func .xor [mv 5, mv 1], mv 3]]])]] := by
  decide +kernel

example : (casesOf 1).map (path ·.derivation) = [some [("kd_fst", 0)], some [("kd_fst", 0)]] := by
  decide +kernel

/-- The key `~k`, which the tag's step reads from `!Tag` and takes no `Fr` of, and which its reply
has under `h` alone, has no case there. -/
example : casesOf 0 = [] := by decide +kernel

end Tamalean.Test.Sources.DerivationsLAK06
