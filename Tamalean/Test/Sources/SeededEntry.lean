module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Source tables: an entry with a proved lemma seeded

An entry's plan may start from its goal with proved lemmas in front, its seeds
(`SourceEntry.seeds`, `SourceEntry.start`), whose instances the plan may take; the cases leave
them out, and the certificate cites each lemma's theorem (`SourceEntry.CheckedOn.seedsHold`).

The model: a key, a sender who outputs `senc(~m, k)`, and a step `Open` that outputs
`senc('x', k)` and logs `Opened(k)`, but takes a `Gate(k)` that two rules produce from a fact no
rule produces.  `never_opened`, that no step logs `Opened`, is proved by `certify_all_traces`.

* **The entry of `KU(senc(?0, ?1))` with `never_opened` seeded**, its plan written by hand: the
  rules that log the goal; under `coerce`, the step that receives a message and the chain from it;
  the sending step.  In `Open`'s branch the lemma's instance at its action has no disjunct left,
  and the branch closes (`Reduction.instantiate`).  Two cases remain, the sender's and the
  construction, and neither has the seed; the leaves the plan checker returns have it.
* **The certificate** (`SourceEntry.CheckedOn`): the kernel evaluates the plan checker from the
  seed and the goal, the two closed leaves are closed in Lean's context, and the seed holds by the
  lemma's theorem (`ReusableLemma.seeded_holds`).
* **Without the seed** the same plan, without the instance, leaves `Open`'s branch a case: three.
* **A use**: the cases at `KU(senc(?3, ?4)) @ #2`, without the seed; the covering theorem and the
  entry's certificate as a graph source, instantiated.
* **The unfolding from a seed** (`Search.unfoldEntry … (seeds := …)`): with no fuel and the
  premise depth `4`, the bounded search that ends a branch takes the lemma's instance and drops
  `Open`'s branch, which stays a case without the seed; the entry records its seed, and its cases
  leave it out.  With the default depth, `0`, the unfolding closes that branch without the seed.
* **The seed proved over the traces the criteria keep**: the same certificate cites the lemma's,
  over those traces (`ReusableLemma.seeded_holdsOn`).
* An entry without seeds is as before (`Test/Sources/SourceCases.lean`, `SourceTables.lean`):
  its plan starts from its goal, and its certificate needs no proof for the seeds.
* **What a case keeps of a leaf**, on a leaf written by hand: of the formulas, the atoms that are
  not negated; in front, the atoms of each existential the leaf has not opened, at new names, a
  fresh variable with its sort, and of each part of a conjunction the leaf lacks.  A disjunction,
  a negated atom, a universal and an existential the leaf has opened add nothing, as Tamarin's
  refined sources keep no formula (`removeFormulas`).  An entry without seeds keeps the leaf as it
  is.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Spec

namespace Tamalean.Test.Sources.SeededEntry

tamarin_theory SeededGate

builtins: symmetric-encryption

rule Key:
  [ Fr(~k) ] --> [ !Key(~k) ]

rule Send:
  [ !Key(k), Fr(~m) ] --[ Sent(~m) ]-> [ Out(senc(~m, k)) ]

rule Open:
  [ !Key(k), Gate(k) ] --[ Opened(k) ]-> [ Out(senc('x', k)) ]

rule GateA:
  [ Never(k) ] --> [ Gate(k) ]

rule GateB:
  [ Never(k), In(x) ] --> [ Gate(k) ]

end

namespace SeededGate

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
def sencP (m k : S.GTermPattern) : S.GTermPattern := .func Fun.senc [m, k]

/-- A context, printed. -/
private def render (ctx : Ctx S) : List String :=
  ctx.map (Search.constraintText Graph.Printer.plain)

/-! ## The lemma -/

/-- No step logs `Opened`: its `Gate` comes from a `Never` that no rule produces. -/
theorem never_opened :
    ModuloTheory.Holds registry (tamarinFormula All k #i. Opened(k) @ #i ==> not (k = k)) := by
  certify_all_traces

/-- `never_opened`, ready to be seeded. -/
def neverOpened : ReusableLemma registry :=
  ReusableLemma.ofModuloHolds never_opened

/-! ## The entry -/

/-- The bare goal: `KU(senc(?0, ?1))` logged at `#0`. -/
def goal : Ctx S := [Constraint.observed (.KU (sencP (mv 0) (mv 1))) ⟨0⟩]

/-- The seed: the lemma, its variables moved above the goal's `?0`, `?1` and `#0`. -/
def seed : NNFFormula S := neverOpened.seeded 2 1

#guard render [.formula seed] == ["(∀?2. (∀#1. (¬Opened(?2) @ #1 ∨ ?2 ≠ ?2)))"]

/-- The plan, by hand: the rules that log the goal; under `coerce` the step that receives a
message, with the chain from it, and the sending step; at `Open`'s step, the lemma's instance. -/
def plan : LeafPlan S :=
  .reduce (.solveAction ⟨0⟩ (.KU (sencP (mv 0) (mv 1))))
    [.reduce (.solvePremise ⟨0⟩ 0) [.reduce (.solvePremise ⟨2⟩ 0)
      [.leaf .lean, .reduce (.instantiate seed [(⟨2⟩, mv 4)] [(⟨1⟩, ⟨3⟩)]) []]],
      .leaf .lean, .leaf .lean, .leaf .lean]

/-- The leaves the plan checker returns from the seed and the goal, with the criteria's data. -/
def leaves : List (Ctx S) := (checkLeafPlan registry D (.formula seed :: goal) plan).getD []

/-- **The entry**: the cases of `pub` and `gen_fresh` are closed, and `never_opened` is its
seed. -/
def entry : SourceEntry S :=
  { goal, plan, leaves := leaves.zip [false, true, true, false], seeds := [seed] }

-- The plan starts from the seed and the goal, and the plan checker returns the entry's leaves.
example : entry.start = .formula seed :: goal := rfl
example : entry.checks registry D = true := by decide +kernel

-- **Two cases, without the seed**: the sender's output received and coerced, with the chain from
-- it, and the construction.  `Open`'s branch is closed by the lemma's instance.
#guard entry.cases.map render ==
  [["the edge from conclusion 0 at #3 to premise 0 at #2", "the step Send(?4, ?5) at #3",
      "isFresh(?5)", "Sent(?5) @ #3", "senc(?5, ?4) = ?3", "the step fr(?5) at #6", "isFresh(?5)",
      "FreshBuiltin(?5) @ #6", "the edge from conclusion 0 at #6 to premise 1 at #3",
      "the step irecv(?3) at #2", "the chain from conclusion 0 at #2 to premise 0 at #0",
      "the step coerce(senc(?0, ?1)) at #0", "KU(senc(?0, ?1)) @ #0", "KU(senc(?0, ?1)) @ #0"],
    ["the step ku_senc(?0, ?1) at #0", "KU(senc(?0, ?1)) @ #0", "KU(?0) @ #2", "#2 < #0",
      "KU(?1) @ #4", "#4 < #0", "KU(senc(?0, ?1)) @ #0"]]

-- Every leaf the plan checker returns has the seed.
#guard entry.leafCtxs.all (·.contains (.formula seed))

/-! ## The certificate -/

/-- A public constant is no encryption. -/
theorem pub_closed (dt : GDetailedTrace S) (_htr : registry.DetailedTraces dt) :
    CtxRealized registry dt leaves[1]! → False := by
  rclose

/-- A fresh name is no encryption. -/
theorem genFresh_closed (dt : GDetailedTrace S) (_htr : registry.DetailedTraces dt) :
    CtxRealized registry dt leaves[2]! → False := by
  rclose

/-- **The entry's certificate over the traces the criteria keep**: the plan checker's verdict,
the closed leaves, and the seed by the lemma's theorem. -/
theorem entry_checked : entry.CheckedOn registry D criteria.NonRedundant where
  checks := by decide +kernel
  closed := by
    intro l hl dt hv _
    have h : entry.closed = [leaves[1]!, leaves[2]!] := by decide +kernel
    rw [h] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact pub_closed dt hv.1
    · rw [List.mem_singleton.mp hl]
      exact genFresh_closed dt hv.1
  seedsHold := by
    intro φ hφ dt hv hn tv iv
    obtain rfl : φ = seed := List.mem_singleton.mp hφ
    exact neverOpened.seeded_holds (ReusableLemma.ofModuloHolds_holds never_opened (by decide))
      2 1 hv hn tv iv

/-! ## The seed proved over the traces the criteria keep

An entry certified over the traces the criteria keep may seed a lemma proved over them only
(`ReusableLemma.ofHoldsNonRedundant`): its certificate cites the lemma's, over the same traces
(`ReusableLemma.seeded_holdsOn`). -/

/-- `never_opened` over the traces the criteria keep. -/
theorem never_opened_nonRedundant :
    ModuloTheory.HoldsNonRedundant registry
      (tamarinFormula All k #i. Opened(k) @ #i ==> not (k = k)) := by
  certify

/-- The same certificate, the seed by the lemma over the traces the criteria keep. -/
example : entry.CheckedOn registry D criteria.NonRedundant :=
  { entry_checked with
    seedsHold := by
      intro φ hφ dt hv hn tv iv
      obtain rfl : φ = seed := List.mem_singleton.mp hφ
      exact (ReusableLemma.ofHoldsNonRedundant never_opened_nonRedundant).seeded_holdsOn
        (ReusableLemma.ofHoldsNonRedundant_holdsOn never_opened_nonRedundant (by decide))
        2 1 hv hn tv iv }

/-! ## Without the seed -/

/-- The same plan from the bare goal, without the instance.  The goal's ceilings are below the
seed's binders, so the receiving step is at `#1`. -/
def planUnseeded : LeafPlan S :=
  .reduce (.solveAction ⟨0⟩ (.KU (sencP (mv 0) (mv 1))))
    [.reduce (.solvePremise ⟨0⟩ 0) [.reduce (.solvePremise ⟨1⟩ 0) [.leaf .lean, .leaf .lean]],
      .leaf .lean, .leaf .lean, .leaf .lean]

/-- The entry without the seed: `Open`'s branch is a case. -/
def entryUnseeded : SourceEntry S :=
  { goal, plan := planUnseeded
    leaves := ((checkLeafPlan registry D goal planUnseeded).getD []).zip
      [false, false, true, true, false] }

example : entryUnseeded.checks registry D = true := by decide +kernel
#guard entryUnseeded.cases.length == 3
#guard (entryUnseeded.cases.map render)[1]!.take 3 ==
  ["the edge from conclusion 0 at #2 to premise 0 at #1", "the step Open(?3) at #2",
    "Opened(?3) @ #2"]

/-! ## A use, and the covering theorem -/

/-- A using context: the goal's action at other names, and one more constraint.  Its supply is
`?5`, `#3`. -/
def useCtx : Ctx S :=
  [Constraint.observed (.KU (sencP (mv 3) (mv 4))) ⟨2⟩, Constraint.observed (.KU (mv 3)) ⟨1⟩]

/-- The use: `?0 ↦ ?3`, `?1 ↦ ?4`, `#0 ↦ #2`. -/
def use : EntryUse S := ⟨[(⟨1⟩, mv 4), (⟨0⟩, mv 3)], [(⟨0⟩, ⟨2⟩)]⟩

/-- **The entry's cases at the use.** -/
def useCases : List (Supply × Ctx S) :=
  (entry.casesAt? registry (Supply.ofCtx useCtx) useCtx use).getD []

example : entry.casesAt? registry (Supply.ofCtx useCtx) useCtx use = some useCases := by
  decide +kernel

-- The goal's names are the use's, the local ones are above the supply, and neither the goal's
-- action nor the seed is added.
#guard useCases.map (fun c => (c.1, render c.2)) ==
  [(⟨11, 9⟩, ["the edge from conclusion 0 at #5 to premise 0 at #4",
      "the step Send(?9, ?10) at #5", "isFresh(?10)", "Sent(?10) @ #5", "senc(?10, ?9) = ?8",
      "the step fr(?10) at #8", "isFresh(?10)", "FreshBuiltin(?10) @ #8",
      "the edge from conclusion 0 at #8 to premise 1 at #5", "the step irecv(?8) at #4",
      "the chain from conclusion 0 at #4 to premise 0 at #2",
      "the step coerce(senc(?3, ?4)) at #2", "KU(senc(?3, ?4)) @ #2", "KU(?3) @ #1"]),
    (⟨5, 7⟩, ["the step ku_senc(?3, ?4) at #2", "KU(?3) @ #4", "#4 < #2", "KU(?4) @ #6",
      "#6 < #2", "KU(senc(?3, ?4)) @ #2", "KU(?3) @ #1"])]

/-- **The covering theorem**: where the using context is realized on a valid trace the criteria
keep, one of the two cases at the use is. -/
theorem useCtx_covered {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (hreal : CtxRealized registry dt useCtx) :
    ∃ c ∈ useCases, CtxRealized registry dt c.2 :=
  SourceEntry.covers_realized registry criteria entry_checked hv hn
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) hreal

/-- **The entry as a graph source**, certified by its certificate. -/
example : entry.toGraphSource.ExtendsOn registry criteria.NonRedundant :=
  SourceEntry.graphExtendsOn registry criteria entry_checked

/-! ## The unfolding from a seed -/

/-- The unfolding of the bare goal with the seed, with no fuel, and the premise depth `4`: with
the default, `0`, the unfolding solves `Open`'s premise `Gate(k)` by its two producers, whose
`Never(k)` no rule produces, and closes the branch without the seed. -/
def unfolded : Search.Unfolded S :=
  Search.unfoldEntry registry D goal (depth := 4) (seeds := [seed])

-- Without the seed, `Open`'s branch is a case; with it, the bounded search that ends the branch
-- takes the lemma's instance, and drops it.
#guard (Search.unfoldEntry registry D goal (depth := 4)).entry.cases.length == 3
#guard unfolded.entry.cases.length == 2 && unfolded.dropped == 1
-- With the default depth the unfolding itself closes `Open`'s branch.
#guard (Search.unfoldEntry registry D goal).entry.cases.length == 2

-- The entry records its seed, and its plan starts from it; its cases leave it out.
#guard unfolded.entry.seeds == [seed]
#guard unfolded.entry.start == .formula seed :: goal
#guard unfolded.entry.cases.all (!·.contains (.formula seed))
#guard unfolded.entry.leafCtxs.all (·.contains (.formula seed))

-- The elaborator's data has the seed, as a formula constraint.
#guard ((unfolded.data? registry D).map (·.seeds.length)) == some 1

/-! ## What a case keeps of a leaf

A leaf written by hand, with the goal and the seed: an existential of a time point and one of a
fresh name that the leaf has not opened, one it has opened at `#3`, a disjunction, a negated
equation, and a conjunction one of whose parts the leaf lacks (`SourceEntry.unseed`). -/

/-- `∃#5. KU(?0) @ #5 ∧ #5 < #0`, which the leaf has not opened. -/
def exKU : NNFFormula S :=
  .exT ⟨5⟩ (.and (.atom true (.action (.KU (mv 0)) ⟨5⟩)) (.atom true (.tLt ⟨5⟩ ⟨0⟩)))

/-- `∃~x. KU(senc(~x, ?1)) @ #0`, which the leaf has not opened. -/
def exFresh : NNFFormula S :=
  .exM .fresh ⟨7⟩ (.atom true (.action (.KU (sencP (mv 7) (mv 1))) ⟨0⟩))

/-- `∃#6. KU(?1) @ #6`, which the leaf has opened at `#3`. -/
def exOpened : NNFFormula S := .exT ⟨6⟩ (.atom true (.action (.KU (mv 1)) ⟨6⟩))

/-- The leaf. -/
def handLeaf : Ctx S :=
  [.formula exKU, .formula exFresh, .formula exOpened, .solved exOpened,
    .observed (.KU (mv 1)) ⟨3⟩,
    .formula (.or (.atom true (.tLt ⟨3⟩ ⟨0⟩)) (.atom true (.tEq ⟨3⟩ ⟨0⟩))),
    .formula (.atom false (.mEq (mv 0) (mv 1))),
    .formula (.and (.atom true (.tLt ⟨3⟩ ⟨0⟩)) exOpened), .formula seed] ++ goal

#guard render handLeaf ==
  ["(∃#5. (KU(?0) @ #5 ∧ #5 < #0))", "(∃?7. KU(senc(?7, ?1)) @ #0)", "(∃#6. KU(?1) @ #6)",
    "the opened existential (∃#6. KU(?1) @ #6)", "KU(?1) @ #3", "(#3 < #0 ∨ #3 = #0)", "?0 ≠ ?1", "(#3 < #0 ∧ (∃#6. KU(?1) @ #6))",
    "(∀?2. (∀#1. (¬Opened(?2) @ #1 ∨ ?2 ≠ ?2)))", "KU(senc(?0, ?1)) @ #0"]

-- **The case**: the two existentials the leaf has not opened, at `#7` and at `?8` with its sort,
-- and the part of the conjunction the leaf lacks, in front; the leaf's atoms that are not
-- negated.  The existential opened at `#3`, the disjunction, the negated equation and the seed
-- add nothing.
#guard render (entry.unseed handLeaf) ==
  ["KU(?0) @ #7", "#7 < #0", "isFresh(?8)", "KU(senc(?8, ?1)) @ #0", "#3 < #0", "KU(?1) @ #3",
    "KU(senc(?0, ?1)) @ #0"]
example : (entry.unseed handLeaf).length = 7 := by decide +kernel

-- An entry without seeds keeps the leaf as it is.
example : entryUnseeded.unseed handLeaf = handLeaf := rfl

end SeededGate

end Tamalean.Test.Sources.SeededEntry
