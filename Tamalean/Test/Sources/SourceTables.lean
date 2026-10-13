import Tamalean.Core
import Tamalean.Theories.DHGroup
import Tamalean.Engine.Tactics.SourceTables

/-!
# Source tables: a model's table computed, emitted and certified

`source_table T for registry` computes a model's table of checked plans with compiled code and
emits it with its certificate (`Engine/Tactics/SourceTables.lean`): every entry a definition, the
plan checker's verdict on it a theorem the kernel evaluates, every closed leaf a theorem proved
in Lean's context, and from these the entry's certificate (`SourceEntry.CheckedOn`).
`source_table_all_traces` does the same with the data of no criteria, over every trace.

* **`minimal.spthy`**, the running example: with the criteria, the three entries of
  `KU(senc(t1, t2))`, `KU(h(t))` and `KU(~t)`, with the cases of Tamarin's sources (three, two
  and three), and 35 closed leaves, all proved; over every trace, the pair's entry too, and 47
  closed leaves, two of them the branches of the fresh name's entry in which the name would be
  a public constant.  The emitted entries are the unfolding's, and their certificates have the
  axioms of an ordinary proof.
* **An emitted entry at a use**: the cases of the entry of `KU(senc(?0, ?1))` at
  `KU(senc(?3, ?4)) @ #2`, which the kernel computes (`SourceEntry.casesAt?`), with their steps
  at the use's names; and the covering theorems instantiated with the emitted certificates
  (`SourceEntry.covers_realized`, `tableCasesAt?_covers`, `SourceEntry.covers_all`).
* **`chain_wrapped.spthy`, `chain_aenc.spthy`, `deep.spthy`**: their tables, with the criteria
  and over every trace.
* **`dh_exponent.spthy`, a model over Diffie–Hellman with normal deduction among its criteria**:
  its table with them, in which no chain is stopped by the search's bound; the frontend
  registers it as the model's on request (`tamalean.theorySourceTables`), and `certify` then
  proves the secrecy of a registered exponent by a smaller plan.
* **Where the command declines**: the same model over every trace, and a model over
  Diffie–Hellman without normal deduction (`chain_exp.spthy`), where nothing but the bound ends
  a chain through the theory's deconstruction rules.
-/

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
  Tamalean.Core.Refutation.Search

namespace Tamalean.Test.Sources.SourceTables

tamarin_theory_file "../../../minimal.spthy"
tamarin_theory_file "../Spthy/spthy/chain_wrapped.spthy"
tamarin_theory_file "../Spthy/spthy/chain_aenc.spthy"
tamarin_theory_file "../Spthy/spthy/deep.spthy"
set_option tamalean.theorySourceTables true in
tamarin_theory_file "../Spthy/spthy/dh_exponent.spthy"
tamarin_theory_file "../Spthy/spthy/dh_exponent_product.spthy"
tamarin_theory_file "../Spthy/spthy/chain_exp.spthy"

/-- Print an emitted table: per entry its goal, its cases and its closed leaves, and one line per
case in the comparison form (`Search.caseView`). -/
private def printTable {Sig : GProtocolSignature} (registry : GRuleRegistry Sig)
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{goalText registry e.goal}: {plural e.cases.length "case" "cases"}, \
      {plural e.closed.length "closed leaf" "closed leaves"}"
    for c in e.cases do IO.println s!"  {(caseView registry c).render}"

/-- Whether the emitted table is the unfolding's: goal by goal and leaf by leaf, every leaf the
search judged closed emitted closed. -/
private def sameAs {Sig : GProtocolSignature} (table : List (SourceEntry Sig))
    (unfolded : List (Unfolded Sig)) : Bool :=
  table.map (fun e => (e.goal, e.leaves)) == unfolded.map fun u => (u.entry.goal, u.entry.leaves)

namespace MinimalExample

private abbrev S := protocolSig
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
private abbrev D : CriteriaData S := criteria.checkerData
private abbrev DAll : CriteriaData S :=
  (RedundancyCriteria.none (registry := registry)).checkerData
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def sencP (m k : S.GTermPattern) : S.GTermPattern := .func .senc [m, k]

/-! ## The table with the model's criteria -/

source_table sources for registry

/--
info: KU(senc(?0, ?1)): 3 cases, 10 closed leaves
  KU(senc(pair($1, ~?7), ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?1)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?1)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?1)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?1)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases, 10 closed leaves
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases, 15 closed leaves
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

-- the emitted table is the unfolding's: no leaf the search judged closed was emitted open
#guard sameAs sources (unfoldTable registry D)

-- **The certificates**: of each entry, and of the table, over the traces the criteria keep.
example : sources.entry0.CheckedOn registry [] D criteria.NonRedundant := sources.entry0_checked
example : ∀ e ∈ sources, e.CheckedOn registry [] D criteria.NonRedundant := sources.checked

-- The entry of a fresh name has the guard of the atomic source: it declines where no honest
-- step of the context takes `Fr` of the query, although its goal occurs there.
example : (sources.entry2.useAt? (.KU (mv 2)) ⟨1⟩).bind
    (sources.entry2.casesAt? registry ⟨3, 2⟩
      [Constraint.observed (.KU (mv 2)) ⟨1⟩, .termCondition (.isFresh (mv 2))]) = none := by
  decide +kernel

/-! ## The table over every trace -/

source_table_all_traces sourcesAll for registry

/--
info: KU(senc(?0, ?1)): 3 cases, 10 closed leaves
  KU(senc(pair($1, ~?7), ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?7), ~?1)) | premises from Init_A, Register_psk | open KU: —
  KU(senc(pair($2, h(?7)), ~?1)) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?1)) | premises from R_1_receive, Init_B, Register_psk | open KU: senc(pair($1, ?7), ~?1)
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(h(?0)): 2 cases, 10 closed leaves
  KU(h(?0)) by coerce | B_2_send sends Out(senc(pair($2, h(?0)), ~?5)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec, kd_snd | open KU: senc(pair($1, ?0), ~?5), ~?5
  KU(h(?0)) by ku_h | open KU: — | KU that is no goal: ?0
KU(pair(?0, ?1)): 3 cases, 10 closed leaves
  KU(pair($1, ~?1)) by coerce | I_1_send sends Out(senc(pair($1, ~?1), ~?6)) | premises from Init_A, Register_psk | chain kd_sdec | open KU: ~?6
  KU(pair($2, h(?7))) by coerce | B_2_send sends Out(senc(pair($2, h(?7)), ~?6)) | premises from R_1_receive, Init_B, Register_psk | chain kd_sdec | open KU: senc(pair($1, ?7), ~?6), ~?6
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 17 closed leaves
  KU(~?0) by coerce | Reveal_psk sends Out(~?0) | premises from Register_psk | open KU: —
  KU(~?0) by coerce | I_1_send sends Out(senc(pair($1, ~?0), ~?5)) | premises from Init_A, Register_psk | chain kd_sdec, kd_snd | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sourcesAll

#guard sameAs sourcesAll (unfoldTable registry DAll)

example : ∀ e ∈ sourcesAll, e.CheckedOn registry [] DAll fun _ => True := sourcesAll.checked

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
info: { term := 11, slot := 12 }: [the step Register_psk(?9, ?6, ?8) at #10, the step fr(?9) at #11, the step Init_A(?7, ?6, ?8, ?9) at #8, the step fr(?7) at #9, the step I_1_send(?6, ?7, ?8, ?9, ?10) at #4, the step fr(?10) at #7, the step irecv(?5) at #3, the step coerce(senc(?3, ?4)) at #2]
{ term := 11, slot := 14 }: [the step Register_psk(?9, ?8, ?6) at #12, the step fr(?9) at #13, the step Init_B(?7, ?8, ?6, ?9) at #10, the step fr(?7) at #11, the step R_1_receive(?6, ?7, ?8, ?9, ?10) at #5, the step isend(senc(pair($1, ?10), ?9)) at #8, the step B_2_send(?6, ?7, ?8, ?9, ?10) at #4, the step irecv(?5) at #3, the step coerce(senc(?3, ?4)) at #2]
{ term := 5, slot := 6 }: [the step ku_senc(?3, ?4) at #2]
-/
#guard_msgs in
#eval for c in useCases do IO.println s!"{repr c.1}: {steps c.2}"

/-- **Over the traces the criteria keep**: where the using context is realized, one of the cases
of the emitted entry at the use is. -/
theorem useCtx_covered {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) (hreal : CtxRealized registry dt useCtx) :
    ∃ c ∈ useCases, CtxRealized registry dt c.2 :=
  SourceEntry.covers_realized registry [] criteria (by simp) (by simp) sources.entry0_checked
    hv hn (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) hreal

/-- The same from the table's certificate, in the extending form. -/
theorem useCtx_extends {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    (hn : criteria.NonRedundant dt) {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCases, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  tableCasesAt?_covers registry [] criteria (by simp) (by simp) sources.checked hv hn hπ
    (Supply.ofCtx_bounds useCtx) (s := ⟨2⟩) (A := .KU (sencP (mv 3) (mv 4))) (by decide +kernel)
    henv

/-- The cases of the entry over every trace at the use. -/
def useCasesAll : List (Supply × Ctx S) :=
  (sourcesAll.entry0.casesAt? registry (Supply.ofCtx useCtx) useCtx use).getD []

/-- **Over every trace**: the using context has a case in the extending form. -/
theorem useCtx_extends_all {dt : GDetailedTrace S} (hv : registry.ValidTrace dt)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {tv : S.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ useCtx, c.holds registry dt tv iv π) :
    ∃ c ∈ useCasesAll, CaseExtends registry dt π (Supply.ofCtx useCtx) tv iv c :=
  SourceEntry.covers_all registry [] (by simp) (by simp) sourcesAll.entry0_checked hv hπ
    (Supply.ofCtx_bounds useCtx) (u := use) (by decide +kernel) henv

end MinimalExample

namespace ChainWrapped

private abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(senc(?0, ?1)): 2 cases, 7 closed leaves
  KU(senc(?0, ~?1)) by coerce | Wrap sends Out(senc(?0, ~?1)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 2 cases, 8 closed leaves
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(senc(?0, ?1)): 3 cases, 6 closed leaves
  KU(senc(?0, ~?1)) by coerce | Wrap sends Out(senc(?0, ~?1)) | premises from Setup | open KU: — | KU that is no goal: ?0
  KU(senc(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(senc(?0, ?1)) by ku_senc | open KU: — | KU that is no goal: ?1, ?0
KU(pair(?0, ?1)): 2 cases, 6 closed leaves
  KU(pair(?0, ?1)) by coerce | Wrap sends Out(senc(?3, ~?4)) | premises from Setup | chain kd_sdec | open KU: ~?4 | KU that is no goal: ?3 | chain left: (#7, 0) ~~> (#0, 0) waits at ?3
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 7 closed leaves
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

private abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(aenc(?0, ?1)): 2 cases, 10 closed leaves
  KU(aenc(~?0, pk(~?6))) by coerce | Send sends Out(aenc(~?0, pk(~?6))) | premises from Register | open KU: —
  KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 2 cases, 10 closed leaves
  KU(pk(~?0)) by coerce | Register sends Out(pk(~?0)) | open KU: —
  KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(~?0): 3 cases, 12 closed leaves
  KU(~?0) by coerce | Reveal sends Out(~?0) | premises from Register | open KU: —
  KU(~?0) by coerce | Send sends Out(aenc(~?0, pk(~?5))) | premises from Register | chain kd_adec | open KU: ~?5
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(aenc(?0, ?1)): 2 cases, 10 closed leaves
  KU(aenc(~?0, pk(~?6))) by coerce | Send sends Out(aenc(~?0, pk(~?6))) | premises from Register | open KU: —
  KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 2 cases, 10 closed leaves
  KU(pk(~?0)) by coerce | Register sends Out(pk(~?0)) | open KU: —
  KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(pair(?0, ?1)): 1 case, 10 closed leaves
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 12 closed leaves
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

private abbrev D : CriteriaData protocolSig :=
  (HasRedundancyCriteria.criteria (registry := registry)).checkerData

source_table sources for registry
source_table_all_traces sourcesAll for registry

/--
info: KU(g(?0)): 2 cases, 12 closed leaves
  KU(g(~?0)) by coerce | Setup sends Out(g(~?0)) | open KU: —
  KU(g(?0)) by ku_g | open KU: — | KU that is no goal: ?0
KU(enc(?0, ?1)): 1 case, 12 closed leaves
  KU(enc(?0, ?1)) by ku_enc | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 13 closed leaves
  KU(~?0) by coerce | Setup sends Out(g(~?0)) | chain kd_0_0_dec_enc | open KU: — | KU that is no goal: ?5, ?5
  KU(~?0) by coerce | Setup sends Out(~?0) | open KU: —
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

/--
info: KU(g(?0)): 2 cases, 12 closed leaves
  KU(g(~?0)) by coerce | Setup sends Out(g(~?0)) | open KU: —
  KU(g(?0)) by ku_g | open KU: — | KU that is no goal: ?0
KU(enc(?0, ?1)): 1 case, 12 closed leaves
  KU(enc(?0, ?1)) by ku_enc | open KU: — | KU that is no goal: ?1, ?0
KU(pair(?0, ?1)): 1 case, 12 closed leaves
  KU(pair(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?1, ?0
KU(~?0): 3 cases, 13 closed leaves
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

The theory brings deconstruction rules of its own (`d_exp_0`, `d_inv_0`), which apply to every
term.  With normal deduction among the model's criteria its forbidden patterns end the chains
through them, and the model has a table; over every trace, and for a model without that
criterion, only the search's bound does, and the command declines. -/

namespace DHExponent

/-- The criteria's data as the command computes the table with it: the theory has a lemma set for
Lean's context, and the search substitutes definitions (`withTheoryLeaves`). -/
private abbrev D : CriteriaData protocolSig :=
  { (HasRedundancyCriteria.criteria (registry := registry)).checkerData with
    theoryLeaves := true, eagerSubstitution := true }

source_table sources for registry

/--
info: KU(exp(?0, ?1)): 12 cases, 2 closed leaves
  KU(exp(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | open KU: —
  KU(exp(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0 | open KU: — | KU that is no goal: ?6
  KU(exp(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0, kd_fst | open KU: — | KU that is no goal: ?6 | chain left: (#8, 0) ~~> (#0, 0) waits at ?7
  KU(exp(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0, kd_snd | open KU: — | KU that is no goal: ?6 | chain left: (#8, 0) ~~> (#0, 0) waits at ?8
  KU(exp(?0, ?1)) by pub | open KU: —
  KU(exp(?0, ?1)) by gen_fresh | open KU: —
  KU(exp(?0, ?1)) by ku_exp | open KU: — | KU that is no goal: ?3, ?2
  KU(exp(?0, ?1)) by ku_mult | open KU: — | KU that is no goal: ?3, ?2
  KU(exp(?0, ?1)) by ku_inv | open KU: — | KU that is no goal: ?2
  KU(exp(?0, ?1)) by ku_one | open KU: —
  KU(exp(?0, ?1)) by ku_DH_neutral | open KU: —
  KU(exp(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?3, ?2
KU(mult(?0, ?1)): 12 cases, 2 closed leaves
  KU(mult(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | open KU: —
  KU(mult(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0 | open KU: — | KU that is no goal: ?6
  KU(mult(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0, kd_fst | open KU: — | KU that is no goal: ?6 | chain left: (#8, 0) ~~> (#0, 0) waits at ?7
  KU(mult(?0, ?1)) by coerce | Register sends Out(exp($g, ~?3)) | chain d_exp_0, kd_snd | open KU: — | KU that is no goal: ?6 | chain left: (#8, 0) ~~> (#0, 0) waits at ?8
  KU(mult(?0, ?1)) by pub | open KU: —
  KU(mult(?0, ?1)) by gen_fresh | open KU: —
  KU(mult(?0, ?1)) by ku_exp | open KU: — | KU that is no goal: ?3, ?2
  KU(mult(?0, ?1)) by ku_mult | open KU: — | KU that is no goal: ?3, ?2
  KU(mult(?0, ?1)) by ku_inv | open KU: — | KU that is no goal: ?2
  KU(mult(?0, ?1)) by ku_one | open KU: —
  KU(mult(?0, ?1)) by ku_DH_neutral | open KU: —
  KU(mult(?0, ?1)) by ku_pair | open KU: — | KU that is no goal: ?3, ?2
KU(inv(?0)): 12 cases, 2 closed leaves
  KU(inv(?0)) by coerce | Register sends Out(exp($g, ~?2)) | open KU: —
  KU(inv(?0)) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0 | open KU: — | KU that is no goal: ?5
  KU(inv(?0)) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0, kd_fst | open KU: — | KU that is no goal: ?5 | chain left: (#8, 0) ~~> (#0, 0) waits at ?6
  KU(inv(?0)) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0, kd_snd | open KU: — | KU that is no goal: ?5 | chain left: (#8, 0) ~~> (#0, 0) waits at ?7
  KU(inv(?0)) by pub | open KU: —
  KU(inv(?0)) by gen_fresh | open KU: —
  KU(inv(?0)) by ku_exp | open KU: — | KU that is no goal: ?2, ?1
  KU(inv(?0)) by ku_mult | open KU: — | KU that is no goal: ?2, ?1
  KU(inv(?0)) by ku_inv | open KU: — | KU that is no goal: ?1
  KU(inv(?0)) by ku_one | open KU: —
  KU(inv(?0)) by ku_DH_neutral | open KU: —
  KU(inv(?0)) by ku_pair | open KU: — | KU that is no goal: ?2, ?1
KU(~?0): 4 cases, 7 closed leaves
  KU(exp(exp($g, ~?2), ?5)) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0 | open KU: — | KU that is no goal: ?5
  KU(~?0) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0, kd_fst | open KU: — | KU that is no goal: ?5 | chain left: (#8, 0) ~~> (#0, 0) waits at ?6
  KU(~?0) by coerce | Register sends Out(exp($g, ~?2)) | chain d_exp_0, kd_snd | open KU: — | KU that is no goal: ?5 | chain left: (#8, 0) ~~> (#0, 0) waits at ?7
  KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry sources

#guard sameAs sources (unfoldTable registry D)

-- No chain of a case is stopped by the search's bound; over every trace, 625 are.
#guard (unfoldTable registry D).all (·.atBound == 0)
#guard ((unfoldTable registry {}).map (·.atBound)).sum == 625

example : ∀ e ∈ sources, e.CheckedOn registry []
    (HasRedundancyCriteria.criteria (registry := registry)).checkerData
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant := sources.checked

-- With `tamalean.theorySourceTables`, the frontend registers this table as the model's, with its
-- certificate, and none over every trace.
example : DefaultSourceTableUnderCriteria.table (registry := registry) = registry_sourceTable :=
  rfl
#guard sameAs registry_sourceTable (unfoldTable registry D)

/--
error: failed to synthesize
  DefaultSourceTable registry

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth DefaultSourceTable registry

/-! ### The table in a search -/

set_option tamalean.certifyStats true in
/--
info: certify: plan of 30 nodes, 16 leaves, all closed in Lean's context, 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
/-- **A registered exponent stays secret**, with the model's table: the entry of a fresh name has
the chain from `'g'^~x` unfolded. -/
theorem exponent_secret : Lemmas.exponent_secret := by
  certify

set_option tamalean.certifyStats true in
set_option tamalean.certifySourceTables false in
/--
info: certify: plan of 53 nodes, 35 leaves (23 closed in Lean's context, 12 by a reflected closer: forbidden pattern 3 ×1, forbidden pattern 1 ×6, forbidden pattern 2 ×2, forbidden pattern 0 ×3), 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
/-- The same without the table (`tamalean.certifySourceTables`), by the rules and by chains: the
plan the model has by default (`Test/Spthy/DHExponent.lean`). -/
theorem exponent_secret_rules : Lemmas.exponent_secret := by
  certify

/-! ### Where the command declines -/

/--
error: source_table: no table for this registry: in the entry of KU(exp(?0, ?1)), a chain took 3 steps of the theory's deconstruction rules, the search's bound on them (`chainDepthBound`), and did not end.  Such a rule applies to every term the theory does not tell apart, so a chain through them ends only where the criteria the table is computed with close one of its steps (normal deduction, for a model over Diffie–Hellman whose rules pass the multiplication restriction), or at the bound.  The chains of an entry then multiply up to the bound, the table is too large to use, and a case whose chain the bound stopped is a dead end where it is read.  Over every trace the table is computed with the data of no criteria; `source_table` computes it with the registry's.
-/
#guard_msgs in
source_table_all_traces sourcesAll for registry

end DHExponent

namespace DHExponentProduct

-- By default the frontend registers no table for a model over Diffie–Hellman.
/--
error: failed to synthesize
  DefaultSourceTableUnderCriteria registry

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth DefaultSourceTableUnderCriteria registry

end DHExponentProduct

namespace ChainExp

-- `Share` outputs a product outside an exponent: the model fails the multiplication restriction
-- and has the criteria without normal deduction.
/--
error: source_table: no table for this registry: in the entry of KU(exp(?0, ?1)), a chain took 3 steps of the theory's deconstruction rules, the search's bound on them (`chainDepthBound`), and did not end.  Such a rule applies to every term the theory does not tell apart, so a chain through them ends only where the criteria the table is computed with close one of its steps (normal deduction, for a model over Diffie–Hellman whose rules pass the multiplication restriction), or at the bound.  The chains of an entry then multiply up to the bound, the table is too large to use, and a case whose chain the bound stopped is a dead end where it is read.
-/
#guard_msgs in
source_table sources for registry

end ChainExp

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

/--
info: 'Tamalean.Test.Sources.SourceTables.DHExponent.sources.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms DHExponent.sources.checked

end Tamalean.Test.Sources.SourceTables
