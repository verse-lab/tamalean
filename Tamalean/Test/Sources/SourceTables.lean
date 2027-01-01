module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.SourceTables
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Source tables: a model's table computed, emitted and certified

`source_table T for registry` computes a model's table of checked plans with compiled code and
emits it with its certificate (`Engine/Tactics/SourceTables.lean`): every entry a definition, the
plan checker's verdict on it a theorem the kernel evaluates, with the reflected closer of every
leaf the search judges closed, and from these the entry's certificate (`SourceEntry.CheckedOn`).
`source_table_all_traces` does the same with the data of no criteria, over every trace.

* **`minimal.spthy`**, the running example: with the criteria, the three entries of
  `KU(senc(t1, t2))`, `KU(h(t))` and `KU(~t)`, with the cases of Tamarin's sources (three, two
  and three), and no closed leaf in Lean's context: the search judges each closed by a test whose
  reflected closer the entry's plan names; over every trace, the pair's entry too, and in the
  fresh name's entry the branches in which the name would be a public constant, closed by
  `sortConflict`.  The emitted entries are the unfolding's, and their certificates have the
  axioms of an ordinary proof.
* **An emitted entry at a use**: the cases of the entry of `KU(senc(?0, ?1))` at
  `KU(senc(?3, ?4)) @ #2`, which the kernel computes (`SourceEntry.casesAt?`), with their steps
  at the use's names; and the covering theorems instantiated with the emitted certificates
  (`SourceEntry.covers_realized`, `tableCasesAt?_covers`, `SourceEntry.covers_all`).
* **`chain_wrapped.spthy`, `chain_aenc.spthy`, `deep.spthy`**: their tables, with the criteria
  and over every trace.
* **`dh_exponent.spthy`**, a model over Diffie–Hellman: the table over every goal, computed with
  the criteria, whose normal deduction ends the chains of `d_exp`, and registered by the frontend;
  the model is outside the completeness statements' scope by its carrier, so the table keeps the
  entry of `KU(exp(?0, ?1))`, outside the scope and marked so.  Over every trace the command
  refuses the table.  Refined by its lemma `no_other_base` (`source_table with`), the table is
  registered in place of the frontend's, still followed by the frontend's table of premise goals.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
open Tamalean.Spec

namespace Tamalean.Test.Sources.SourceTables

tamarin_theory_file "../../../minimal.spthy"
tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"
tamarin_theory_file "../Spthy/spthy/chain_aenc.spthy"
tamarin_theory_file "../Spthy/spthy/deep.spthy"
tamarin_theory_file "../Spthy/spthy/dh_exponent.spthy"

/-- Print an emitted table: per entry its goal, its cases and its closed leaves in Lean's context
(none here), and one line per case in the comparison form (`Search.caseView`). -/
private meta def printTable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{goalText registry e.goal}: {plural e.cases.length "case" "cases"}\
      {if e.closed.isEmpty then ""
        else s!", {plural e.closed.length "closed leaf" "closed leaves"} in Lean's context"}"
    for c in e.cases do IO.println s!"  {(caseView registry c).render}"

/-- Whether the emitted table is the unfolding's: goal by goal and leaf by leaf, every leaf the
search judged closed emitted closed. -/
private def sameAs {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (table : List (SourceEntry Sig))
    (unfolded : List (Unfolded Sig)) : Bool :=
  table.map (fun e => (e.goal, e.leaves)) == unfolded.map fun u => (u.entry.goal, u.entry.leaves)

namespace MinimalExample

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData
abbrev DAll : CriteriaData S :=
  (RedundancyCriteria.none (registry := registry)).checkerData
def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
def sencP (m k : S.GTermPattern) : S.GTermPattern := .func Fun.senc [m, k]

/-! ## The table with the model's criteria -/

source_table sources for registry

/--
info: KU(senc(?0, ?1)): 3 cases
  KU(senc(pair($1, ~?7), ~?6)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?6)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?6)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?6)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?6)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

-- the emitted table is the unfolding's: no leaf the search judged closed was emitted open
#guard sameAs sources (unfoldTable registry D)

-- **The certificates**: of each entry, and of the table, over the traces the criteria keep.
example : sources.entry0.CheckedOn registry D criteria.NonRedundant := sources.entry0_checked
example : ∀ e ∈ sources, e.CheckedOn registry D criteria.NonRedundant := sources.checked

-- **The certificate gives what the completeness statements ask of a table** (`TableScope`): the
-- plan checker's verdict on each entry's plan from its start, which is its goal (no entry has
-- seeds), with data without graph sources and the model's evidence, which logs a node's
-- `KU` premises, so that the entry's leaves are contexts the checker reaches from its goal.  Every
-- entry is of the scope (`SourceEntry.inScopeB`), that of a fresh name too, whose goal sorts it
-- fresh: the using context has the sort condition as it is.
example : ∀ e ∈ sources, ∃ (E : RegistryEvidence registry) (D' : CriteriaData S),
    E.kuLogged = true ∧ D'.graphSources = [] ∧
      @checkLeafPlan S _ registry _ E D' e.start e.plan = some e.leafCtxs :=
  fun e he => ⟨_, D, rfl, rfl, (sources.checked e he).checks⟩

-- No entry has a leaf closed in Lean's context (`SourceEntry.closed`), as the scope asks.
example : sources.map (·.closed.isEmpty) = [true, true, true] := by decide +kernel

example : sources.map (fun e => e.start == e.goal) = [true, true, true] := by decide +kernel

example : sources.map SourceEntry.inScopeB = [true, true, true] := by decide +kernel

-- Every case of each entry contains a node at the slot of the goal
-- (`SourceEntry.recordsGoalStepB`).  The scope asks this, so that a case of the table at an
-- action goal adds the step that the goal lacks.
example : sources.map SourceEntry.recordsGoalStepB = [true, true, true] := by decide +kernel

-- **The table is in the scope**, by the test `source_table` asks the kernel of every entry
-- (`SourceEntry.scopeB`, `Search.TableScope.of_scopeB`), with the criteria's own data and the
-- model's evidence, which is the checks' own record (`registryEvidence_eq`,
-- `RegistryEvidence.ofSplit_eq_ofChecks`).
example : Search.TableScope registry D sources :=
  Search.TableScope.of_scopeB registryEvidence_eq rfl (fun e he => (sources.checked e he).checks)
    registry_facts.kuLogged (by decide +kernel) (by decide +kernel)

-- The entry of a fresh name has the guard of the atomic source: it declines where no honest
-- step of the context takes `Fr` of the query, although its goal occurs there.
example : (sources.entry2.useAt? (.KU (mv 2)) ⟨1⟩).bind
    (sources.entry2.casesAt? registry ⟨3, 2⟩
      [Constraint.observed (.KU (mv 2)) ⟨1⟩, .termCondition (.isFresh (mv 2))]) = none := by
  decide +kernel

/-! ## The table over every trace -/

source_table_all_traces sourcesAll for registry

/--
info: KU(pair(?0, ?1)): 3 cases
  KU(pair($1, ~?7)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?6)) | premises from Init_A, Register_psk | chain kd_sdec | open KU: ~?6
  KU(pair($2, h(?7))) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?6)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec | open KU: senc(pair($1, ?7), ~?6), ~?6
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(senc(?0, ?1)): 3 cases
  KU(senc(pair($1, ~?7), ~?6)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?6)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?6)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?6)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?6)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sourcesAll

#guard sameAs sourcesAll (unfoldTable registry DAll)

example : ∀ e ∈ sourcesAll, e.CheckedOn registry DAll fun _ => True := sourcesAll.checked

/-! ## An emitted entry at a use -/

/-- A using context: `KU(senc(?3, ?4)) @ #2`, and one more constraint.  Its supply is `?5`,
`#3`. -/
def useCtx : Ctx S :=
  [Constraint.observed (.KU (sencP (mv 3) (mv 4))) ⟨2⟩, Constraint.observed (.KU (mv 3)) ⟨1⟩]

/-- The use: `?0 ↦ ?3`, `?1 ↦ ?4`, `#0 ↦ #2`, the match of the entry's goal against the
context's action. -/
def use : EntryUse S := ⟨[(⟨1⟩, mv 4), (⟨0⟩, mv 3)], [(⟨0⟩, ⟨2⟩)]⟩

#guard (sources.entry0.useAt? (.KU (sencP (mv 3) (mv 4))) ⟨2⟩).map (fun u => (u.terms, u.slots))
  == some (use.terms, use.slots)

/-- **The cases of the emitted entry at the use.** -/
def useCases : List (Supply × Ctx S) :=
  (sources.entry0.casesAt? registry (Supply.ofCtx useCtx) useCtx use).getD []

-- The entry applies there, by the kernel's evaluation; and so does the table.
example : sources.entry0.casesAt? registry (Supply.ofCtx useCtx) useCtx use =
    some useCases := by decide +kernel
example : tableCasesAt? registry sources (Supply.ofCtx useCtx) useCtx ⟨2⟩
    (.KU (sencP (mv 3) (mv 4))) = some useCases := by decide +kernel

/-- The steps of a case, printed. -/
private def steps (ctx : Ctx S) : List String :=
  (ctx.filter Constraint.isNode).map (Search.constraintText Graph.Printer.plain)

-- The cases at the use, each with its supply and its steps: the goal's names are the use's,
-- and the local ones are above the context's supply.
/--
info: { term := 13, slot := 12 }: [the step Register_psk(?11, ?8, ?10) at #10, the step fr(?11) at #11, the step Init_A(?9, ?8, ?10, ?11) at #8, the step fr(?9) at #9, the step I_1_send(?8, ?9, ?10, ?11, ?12) at #4, the step fr(?12) at #7, the step irecv(?7) at #3, the step coerce(senc(?3, ?4)) at #2]
{ term := 13, slot := 14 }: [the step Register_psk(?11, ?10, ?8) at #12, the step fr(?11) at #13, the step Init_B(?9, ?10, ?8, ?11) at #10, the step fr(?9) at #11, the step R_1_receive(?8, ?9, ?10, ?11, ?12) at #5, the step isend(senc(pair($1, ?12), ?11)) at #8, the step B_2_send(?8, ?9, ?10, ?11, ?12) at #4, the step irecv(?7) at #3, the step coerce(senc(?3, ?4)) at #2]
{ term := 5, slot := 6 }: [the step ku_senc(?3, ?4) at #2]
-/
#guard_msgs in
#eval for c in useCases do IO.println s!"{repr c.1}: {steps c.2}"

/-- **Over the traces the criteria keep**: where the using context is realized, one of the cases
of the emitted entry at the use is. -/
theorem useCtx_covered {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (hreal : CtxRealized registry dt useCtx) :
    ∃ c ∈ useCases, CtxRealized registry dt c.2 :=
  SourceEntry.covers_realized registry criteria sources.entry0_checked
    hv hn (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) hreal

/-- The same from the table's certificate, in the extending form. -/
theorem useCtx_extends {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCases, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  tableCasesAt?_covers registry criteria sources.checked hv hn hπ
    (Supply.ofCtx_bounds useCtx) (s := ⟨2⟩) (A := .KU (sencP (mv 3) (mv 4))) (by decide +kernel)
    henv

/-- The cases of the entry over every trace at the use. -/
def useCasesAll : List (Supply × Ctx S) :=
  (sourcesAll.entry1.casesAt? registry (Supply.ofCtx useCtx) useCtx use).getD []

/-- **Over every trace**: the using context has a case in the extending form. -/
theorem useCtx_extends_all {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCasesAll, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  SourceEntry.covers_all registry sourcesAll.entry1_checked hv hπ
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) henv

end MinimalExample

namespace ChainWrapped

abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(senc(?0, ?1)): 2 cases
  KU(senc(?0, ~?4)) by coerce | Wrap sends Out(senc(?0, ~?4)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 2 cases
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(pair(?0, ?1)): 2 cases
  KU(pair(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(senc(?0, ?1)): 3 cases
  KU(senc(?0, ~?4)) by coerce | Wrap sends Out(senc(?0, ~?4)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by coerce | Wrap sends Out(senc(?2, ~?3)) | premises from Setup | chain kd_sdec | open KU: ~?3 | KU that is no goal: ?2 | chain left: (#7, 0) ~~> (#0, 0) waits at ?2
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sourcesAll

#guard sameAs sources (unfoldTable registry D)
#guard sameAs sourcesAll (unfoldTable registry {})

end ChainWrapped

namespace ChainAenc

abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(aenc(?0, ?1)): 2 cases
  KU(aenc(~?3, pk(~?6))) by coerce | Send sends Out(aenc(~?3, pk(~?6))) | premises from Register | open KU: —
  KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 2 cases
  KU(pk(~?2)) by coerce | Register sends Out(pk(~?2)) | open KU: —
  KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Reveal sends Out(~?0) | premises from Register | open KU: —
  KU(~?0) by coerce | Send sends Out(aenc(~?0, pk(~?5))) | premises from Register | chain kd_adec | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(pair(?0, ?1)): 1 case
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(aenc(?0, ?1)): 2 cases
  KU(aenc(~?3, pk(~?6))) by coerce | Send sends Out(aenc(~?3, pk(~?6))) | premises from Register | open KU: —
  KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 2 cases
  KU(pk(~?2)) by coerce | Register sends Out(pk(~?2)) | open KU: —
  KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Reveal sends Out(~?0) | premises from Register | open KU: —
  KU(~?0) by coerce | Send sends Out(aenc(~?0, pk(~?5))) | premises from Register | chain kd_adec | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sourcesAll

#guard sameAs sources (unfoldTable registry D)
#guard sameAs sourcesAll (unfoldTable registry {})

end ChainAenc

namespace Deep

abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(g(?0)): 2 cases
  KU(g(~?2)) by coerce | Setup sends Out(g(~?2)) | open KU: —
  KU(g(?0)) by ku_g | open KU: — | KU that is no goal: ?0
KU(enc(?0, ?1)): 1 case
  KU(enc(?0, ?1)) by ku_enc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Setup sends Out(g(~?0)) | chain kd_0_0_dec_enc | open KU: — | KU that is no goal: ?5, ?5
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(pair(?0, ?1)): 1 case
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(g(?0)): 2 cases
  KU(g(~?2)) by coerce | Setup sends Out(g(~?2)) | open KU: —
  KU(g(?0)) by ku_g | open KU: — | KU that is no goal: ?0
KU(enc(?0, ?1)): 1 case
  KU(enc(?0, ?1)) by ku_enc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases
  KU(~?0) by coerce | Setup sends Out(g(~?0)) | chain kd_0_0_dec_enc | open KU: — | KU that is no goal: ?5, ?5
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sourcesAll

#guard sameAs sources (unfoldTable registry D)
#guard sameAs sourcesAll (unfoldTable registry {})

end Deep

/-! ## A model over Diffie–Hellman

Normal deduction is among the criteria of a model over Diffie–Hellman, and its forbidden patterns
end the chains of `d_exp`, so the command computes the table over every goal, and the frontend
registers it.  The model is outside the completeness statements' scope by its carrier (a group, a
table of variants: `GTheory.scopeCarrierB` is false).  The entry of `KU(exp(?0, ?1))`, whose goal
says that the application is irreducible, is in the scope: the condition is one as the checker
writes it (`Constraint.normalShapedB`).  Over every trace the command refuses the table: no
criterion ends the chains there. -/

namespace DHExponent

#guard registry.theory.scopeCarrierB == false

/--
info: KU(exp(?0, ?1)): 3 cases
  KU(exp($g, ~?3)) by coerce | Register sends Out(exp($g, ~?3)) | open KU: —
  KU(exp($g, mult(~?3, ?6))) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0 | open KU: — | KU that is no goal: ?6
  KU(exp(?0, ?1)) by ku_exp | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 1 case
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry registry_sourceTable

-- Both entries are in the scope, `exp`'s with the normal-form condition of its goal.
#guard registry_sourceTable.map (·.scopeB registry.theory) == [true, true]

/-- The frontend registers the table as the model's sources for its criteria, with the table of
its premise goals, the model being outside the completeness scope by its carrier. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSources registry_sourceTable ++
      SourceEntry.graphSourcesWithPremises registry_premiseTable := by
  rw [← SourceEntry.graphSourcesD_map_eq registry_sourceTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq registry_premiseTable_data_eq]
  rfl

-- So the entry of `exp` is not marked outside the scope in its documentation.
open Lean Elab Command in
run_cmd do
  if let some doc ← findDocString? (← getEnv) ``registry_sourceTable.entry0 then
    if (doc.splitOn "outside the completeness").length > 1 then
      throwError "unexpected mark: {doc}"

/--
error: source_table: no table for this registry: its theory is no destructor layer over free constructors, with ground equations or without, as with an equational builtin (`GTheory.structuralOrGroundLayerB` is false), and normal deduction is not among the criteria the table is computed with.  The deconstruction rules such a theory brings apply to every term it does not tell apart, so the chains of an entry multiply up to the search's bound on their steps, and the table is too large to use; normal deduction ends them.
-/
#guard_msgs in
source_table_all_traces sourcesAll for registry

/-- `no_other_base`, as the reader states it, against the textbook attacker. -/
theorem no_other_base : Lemmas.no_other_base := by
  certify

source_table with [no_other_base]

/-- The line registers the refined table in place of the frontend's, followed by the frontend's
table of premise goals, with their certificate over the traces the criteria keep. -/
example : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSourcesD false registry_refinedTable registry_refinedTable_cases
        registry_refinedTable_data registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTable
        (List.map SourceEntry.cases registry_premiseTable)
        registry_premiseTable_data registry_premiseTable_data_eq := rfl

/-- The cases the line writes out are the entries' own (`registry_refinedTable_cases_eq`, which the
kernel checks once), so the sources it registers are the refined table's graph sources. -/
theorem registeredSources : DefaultGraphSourcesUnderCriteria.sources (registry := registry) =
    SourceEntry.graphSources registry_refinedTable ++
      SourceEntry.graphSourcesWithPremises registry_premiseTable := by
  rw [← SourceEntry.graphSourcesWith_eq registry_refinedTable_cases_eq,
    ← SourceEntry.graphSourcesD_false_eq registry_refinedTable_data_eq,
    ← SourceEntry.graphSourcesD_true_eq registry_premiseTable_data_eq]
  rfl

example : CertifiedGraphSourcesOn registry
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant
    (SourceEntry.graphSourcesD false registry_refinedTable registry_refinedTable_cases
        registry_refinedTable_data registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTable
        (List.map SourceEntry.cases registry_premiseTable)
        registry_premiseTable_data registry_premiseTable_data_eq) :=
  inferInstance

-- Every entry of the refined table has the lemma seeded in front.
#guard registry_refinedTable.all (·.seeds.length == 1)

end DHExponent

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Sources.SourceTables.MinimalExample.sources.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinimalExample.sources.checked

/--
info: 'Tamalean.Test.Sources.SourceTables.MinimalExample.sourcesAll.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinimalExample.sourcesAll.checked

/--
info: 'Tamalean.Test.Sources.SourceTables.MinimalExample.useCtx_extends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinimalExample.useCtx_extends

/--
info: 'Tamalean.Test.Sources.SourceTables.MinimalExample.useCtx_extends_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MinimalExample.useCtx_extends_all

/--
info: 'Tamalean.Test.Sources.SourceTables.Deep.sourcesAll.checked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Deep.sourcesAll.checked

end Tamalean.Test.Sources.SourceTables
