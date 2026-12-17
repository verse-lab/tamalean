module

public import Tamalean.Examples.Native.WireGuard.Oracle
meta import Tamalean.Examples.Native.WireGuard.Oracle

/-!
# `lemma sources [sources]`, by `certify`, and the model's table refined by it

`sources` is WireGuard's sources lemma: a message of one of the three formats that a step
receives was sent as such by an honest step, or the attacker knew each of its fields before; and
a session identifier a loop step takes as known was sent by the session that made it, or known to
the attacker before.  It is about `KU`, so the model's command states it over the model's
non-redundant traces, Tamarin's reading of it (`restating_non_redundant [sources]`, `Model.lean`),
and it is proved there as Tamarin proves it: by
induction (`certify by_induction`, Tamarin's `inductionHint` for a sources lemma), with the
model's raw tables, which the frontend registers.  The search runs with the model's oracle
(`Oracle.lean`), as Tamarin's search does, at the fuel 35 that the step case of
`AlreadyKnownSIDI` needs.  The theorem has the lemma's name: `certify` passes it to the ranking,
as Tamarin passes the lemma's name to the oracle, which ranks the goals of `sources` only.

The lemma then refines the model's table (`source_table with [sources]`, which makes
`WireGuard.registry_refinedTable`), as Tamarin refines its precomputed sources by a sources
lemma: the line registers it, followed by the table of the model's premise goals, as the graph
sources the tactics read for the traces the criteria keep.

**Compiled code checks the plans of `sources`** (`set_option tamalean.check "native"`, for the
whole file), as it checks every proof of the WireGuard example (`Lemmas.lean` says why): the
search is the same, and the proof is the same soundness theorem, applied to the checker's result
that compiled code computes, so `sources` rests on Lean's compiler besides the kernel, and so does
everything that cites it, the refined table's certificate and the lemmas proved over the table.
So the example is under `Tamalean/Examples/Native/`, the folder of every proof that rests on the
compiler.  The option reaches the tactics' checks only: the kernel checks the refined table's
entries (`source_table` proves each entry's check by reflexivity, whatever the option says) and
decides the `example`s below.
-/

open Tamalean.Spec

-- every proof of the file is checked by compiled code (module documentation)
set_option tamalean.check "native"

@[expose] public section

namespace Tamalean.Examples.Native.WireGuard

open Tamalean.Metatheory Tamalean.Engine

/-- The formula of `lemma sources [sources]`, conjunct by conjunct, grouped as the file's reader
groups it (`&` to the left). -/
abbrev sourcesFormula : TraceFormula protocolSig :=
  .and (.and (.and (.and
    (tamarinFormula All x1 x2 x3 x4 x5 x6 x7 #i.
      InFormat1(format1(x1, x2, x3, x4, x5, x6, x7)) @ #i ==>
        (Ex #j. OutFormat1(format1(x1, x2, x3, x4, x5, x6, x7)) @ #j) |
        (((((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))
          & (Ex #k. KU(x5) @ #k & #k < #i))
          & (Ex #k. KU(x6) @ #k & #k < #i))
          & (Ex #k. KU(x7) @ #k & #k < #i)))
    (tamarinFormula All x1 x2 x3 x4 x5 x6 x7 #i.
      InFormat2(format2(x1, x2, x3, x4, x5, x6, x7)) @ #i ==>
        (Ex #j. OutFormat2(format2(x1, x2, x3, x4, x5, x6, x7)) @ #j) |
        (((((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))
          & (Ex #k. KU(x5) @ #k & #k < #i))
          & (Ex #k. KU(x6) @ #k & #k < #i))
          & (Ex #k. KU(x7) @ #k & #k < #i))))
    (tamarinFormula All x1 x2 x3 x4 #i.
      InFormat4(format4(x1, x2, x3, x4)) @ #i ==>
        (Ex #j. OutFormat4(format4(x1, x2, x3, x4)) @ #j) |
        ((((Ex #k. KU(x1) @ #k & #k < #i)
          & (Ex #k. KU(x2) @ #k & #k < #i))
          & (Ex #k. KU(x3) @ #k & #k < #i))
          & (Ex #k. KU(x4) @ #k & #k < #i))))
    (tamarinFormula All sidR #i. AlreadyKnownSIDR(sidR) @ #i ==>
      (Ex #j. SendSIDR(sidR) @ #j) | (Ex #k. KU(sidR) @ #k & #k < #i)))
    (tamarinFormula All sidI #i. AlreadyKnownSIDI(sidI) @ #i ==>
      (Ex #j. SendSIDI(sidI) @ #j) | (Ex #k. KU(sidI) @ #k & #k < #i))

/-- The file's statement of `sources` (`Lemmas.sources`) is this formula, over the model's
non-redundant traces. -/
example : Lemmas.sources = ModuloTheory.HoldsNonRedundant registry sourcesFormula := rfl

/-- **`lemma sources [sources]` of `wireguard.spthy`**, over the model's non-redundant traces,
modulo all of its equations.  Proved by Tamarin's induction (`certify by_induction`): one step
case per conjunct, each with the hypotheses of all five, with the model's raw source table and the
table of its premise goals, ranked by the model's oracle at the fuel 35. -/
theorem sources : Lemmas.sources := by
  certify by_induction 35 ranked_by oracle

/-- **`sources` passes the lemma's part of the scope of the statement about `certify
by_induction`** (`Refutation.Search.CasesScope`, all but its model and criteria): the induction
takes it (`Induction.casesReady`), each of its five step cases, in normal form, passes the checks
of the seed's part (`Ctx.seedScopeB`), and the witness evaluator decides its negation.  The negated consequent of each
step case has universals guarded by `KU`, `∀ #k. ¬ KU(x1) @ #k ∨ ¬ #k < #i`, which the scope admits,
as Tamarin admits any action as a guard.  The model enters the scope modulo its carrier's gaps,
with the tables `certify` proves `sources` with: the entries of its raw table, every one of which
is in the scope, and its table of premise goals, as premise sources (`Completeness.lean`). -/
example : Refutation.Induction.casesReady [] sourcesFormula = true ∧
    (∀ ctx ∈ Refutation.Induction.stepCases [] sourcesFormula,
      ((Refutation.Induction.certifyCase ctx ([] : List (ReusableLemma registry))).toNormal
        registry.theory).seedScopeB registry.theory = true) ∧
    TraceEval.decidesB registry.theory ((sourcesFormula.restricted []).toNNF false) = true := by
  decide +kernel

/-! **The model's table refined by its sources lemma**, Tamarin's refined sources: every goal's
entry computed with the model's criteria and refined by `sources`, each entry's certificate
citing that theorem.  The line names the table `WireGuard.registry_refinedTable` and
registers it, followed by the table of the model's premise goals
(`WireGuard.registry_premiseTable`), as the graph sources the tactics read for the traces the
criteria keep, in place of the frontend's raw table. -/

source_table with [sources]

/-- **Which entries of the refined table pass the test of the completeness statements' scope**,
by the kernel's verdict (`SourceEntry.scopeB`): all fourteen, those of `exp` and `verify` among
them, whose goals have a normal-form condition as the checker writes it
(`Constraint.normalShapedB`), as their raw entries do.  In every entry the seed, `sources`,
passes: it is no atom (`SourceEntry.seedsNoAtomB`), and the entry's start, the seed in front of
the goal, is as a seed of the scope is.  No entry has a leaf closed in Lean's context.  The seed holds on the traces the
criteria keep by `sources` itself, which the table's certificate cites
(`Refutation.Search.SeedsCertified.ofChecked` on `registry_refinedTable.checked`).  The model is
in the scope modulo its carrier's gaps (`Completeness.lean`). -/
example : registry_refinedTable.map (·.scopeB registry.theory) =
      [true, true, true, true, true, true, true, true, true, true, true, true, true, true] ∧
    registry_refinedTable.all (·.seedsNoAtomB) = true ∧
    registry_refinedTable.all (·.closed.isEmpty) = true := by
  decide +kernel

/-- The seeds of the refined table hold on the traces the criteria keep: the table's certificate
cites `sources`. -/
example : Refutation.Search.SeedsCertified registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant registry_refinedTable :=
  .ofChecked registry_refinedTable.checked

end Tamalean.Examples.Native.WireGuard
