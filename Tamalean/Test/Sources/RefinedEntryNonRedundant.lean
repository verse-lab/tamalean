module

public import Tamalean.Test.Tactics.TraceInduction
public import Tamalean.Engine.Tactics.SourceTables
meta import Tamalean.Test.Tactics.TraceInduction
meta import Tamalean.Engine.Tactics.SourceTables

/-!
# Source tables refined by a sources lemma proved over the non-redundant traces

NSLPK3's sources lemma `types` (`spthy/nslpk3.spthy`) is about `KU`, so it is restated over the
model's non-redundant traces, Tamarin's reading of it, and proved there by `certify by_induction`
(`Test/Tactics/TraceInduction.lean`: `typesNR`, and `typesLemma`, ready to be seeded over those
traces).  Tamarin uses it once, to refine its precomputed sources: its raw sources of `KU(~t)`,
`KU(aenc(t.1, t.2))` and `KU(pk(t))` have partial deconstructions, `R_1`'s and `I_2`'s outputs
decrypted down to the nonce each received, where the chain waits; its refined sources have none.

* **The raw entries** (`source_table … goals [~?0, aenc(?0, ?1), pk(?0)]`) have the same partial
  deconstructions: the chain from `R_1`'s output waits at the nonce `ni` it received, the one from
  `I_2`'s output at `nr`.
* **The refined entries** (`source_table with [typesNR]`: the model's table refined by the theorem
  `typesNR`, `registry_refinedTable`) start from their goals with `types` seeded in front.  At a
  partial deconstruction the unfolding takes the instance of `types` at the receiving step and
  splits it: `KU(ni)` before the step, while the chain's `KD(ni)` is after it, a cycle; or
  `OUT_I_1(m1)` before it, solved by `I_1`, so that `ni` is the initiator's nonce (likewise
  `OUT_R_1(m2)` and `nr`).  They have Tamarin's refined cases, with Tamarin's names: four, two and
  six.  The premises of the step that solves such an action are solved as a sending step's: in the
  case `R_1` of `KU(~?0)` the `!Pk` premise of `I_1`, in the case `I_2` the `!Ltk` and `!Pk`
  premises of `R_1`, each by `Register_pk`, as Tamarin 1.12.0's refined source of `KU(~t)` solves
  them (its `▶₁` of `I_1`, and `▶₀` and `▶₂` of `R_1`): no case leaves a premise open.
* **The certificate** cites `types`' theorem over the traces the criteria keep
  (`ReusableLemma.seeded_holdsOn`), and the line registers the table, with it, as the model's graph
  sources for those traces, in place of the model's table and followed by the frontend's table of
  premise goals (`registry_premiseTable`).
* **A lemma of the `.spthy` file**, stated by its definition `Lemmas.l` against the textbook
  attacker, refines its model's table too (`InductionExample.alwaysStarts`).
* **Where the command refuses** a theorem: one about another model than the others, one whose
  statement refines no table (a lemma ready to be seeded in place of the theorem), and one over the
  traces the criteria keep in a table over every trace; and a second line for the model under the
  default name.

**`nonce_secrecy`** (Tamarin: 54 steps).  With `types` seeded into the search instead
(`certify with_nonredundant [typesLemma]`), the search instantiates it at every receiving step and
gives no verdict.  With the refined table, and the frontend's table of premise goals
behind it, `certify` finds a plan of 344 nodes and 142 leaves, 117 of them closed by the closer for
a fresh name taken twice, under the default `maxHeartbeats` of 200,000.  The kernel checks that plan in pieces
of at most 200 nodes (`tamalean.kernelPieceNodes`), each in a declaration of its own: in one
declaration the Lean process needed far more memory.  It is stated at the end of this file, with
`Elab.async false`: the kernel then checks the piece's theorem on the tactic's thread, and its
heartbeats are not charged to the goal's (`Leaf.mkAuxTheoremOwnBudget`); when they were, the
command stopped at the default `maxHeartbeats`.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search
open Tamalean.Spec

namespace Tamalean.Test.Sources.RefinedEntryNonRedundant

open Tamalean.Test.Tactics.TraceInduction Tamalean.Test.Tactics.TraceInduction.NSLPK3

abbrev S := protocolSig
abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria
abbrev D : CriteriaData S := criteria.checkerData

def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩

/-- The goals: a fresh name `~?0`, `aenc(?0, ?1)` and `pk(?0)`, those of the model's table. -/
def goals : List S.GTermPattern := [mv 0, .func Fun.aenc [mv 0, mv 1], .func Fun.pk [mv 0]]

/-- Print an emitted table: per entry its goal and one line per case in the comparison form
(`Search.caseView`), with the name Tamarin gives the case (`CaseView.tamarinName`). -/
private meta def printTable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] (registry : GRuleRegistry Sig)
    [RegistryCarrier registry]
    (table : List (SourceEntry Sig)) : IO Unit := do
  for e in table do
    IO.println s!"{goalText registry e.goal}: {plural e.cases.length "case" "cases"}"
    for c in e.cases do
      let v := caseView registry c
      IO.println s!"  [{v.tamarinName}] {v.render}"

/-- The names Tamarin gives an entry's cases, sorted. -/
def tamarinNames (e : SourceEntry S) : List String :=
  (e.cases.map fun c => (caseView registry c).tamarinName).mergeSort (· ≤ ·)

/-! ## The raw entries -/

source_table raw for registry goals goals

/--
info: KU(~?0): 6 cases
  [Reveal_ltk] KU(~?0) by coerce | Reveal_ltk sends Out(~?0) | premises from Register_pk | open KU: —
  [I_1] KU(~?0) by coerce | I_1 sends Out(aenc(pair($1, pair(~?0, $?5)), pk(~?6))) | premises from Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: ~?6
  [R_1] KU(~?0) by coerce | R_1 sends Out(aenc(pair($2, pair(?4, pair(~?7, $?2))), pk(~?8))) | premises from Register_pk, Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: aenc(pair($1, pair(?4, $?5)), pk(~?3)), ~?8 | chain left: (#19, 0) ~~> (#0, 0) waits at ?4
  [R_1] KU(~?0) by coerce | R_1 sends Out(aenc(pair($2, pair(?4, pair(~?0, $?2))), pk(~?8))) | premises from Register_pk, Register_pk | chain kd_adec, kd_snd, kd_snd, kd_fst | open KU: aenc(pair($1, pair(?4, $?5)), pk(~?3)), ~?8
  [I_2] KU(~?0) by coerce | I_2 sends Out(aenc(pair($3, ?6), pk(~?12))) | premises from I_1, Register_pk, Register_pk, Register_pk | chain kd_adec, kd_snd | open KU: aenc(pair($2, pair(~?4, pair(?6, $?3))), pk(~?5)), ~?12 | chain left: (#21, 0) ~~> (#0, 0) waits at ?6
  [fresh] KU(~?0) by gen_fresh | open KU: —
KU(aenc(?0, ?1)): 6 cases
  [I_1] KU(aenc(pair($1, pair(~?3, $?6)), pk(~?7))) by coerce | I_1 sends Out(aenc(pair($1, pair(~?3, $?6)), pk(~?7))) | premises from Register_pk | open KU: —
  [R_1] KU(aenc(pair($2, pair(?5, pair(~?8, $?3))), pk(~?9))) by coerce | R_1 sends Out(aenc(pair($2, pair(?5, pair(~?8, $?3))), pk(~?9))) | premises from Register_pk, Register_pk | open KU: aenc(pair($1, pair(?5, $?6)), pk(~?4))
  [R_1] KU(aenc(?0, ?1)) by coerce | R_1 sends Out(aenc(pair($2, pair(?5, pair(~?8, $?3))), pk(~?9))) | premises from Register_pk, Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: aenc(pair($1, pair(?5, $?6)), pk(~?4)), ~?9 | chain left: (#19, 0) ~~> (#0, 0) waits at ?5
  [I_2] KU(aenc(pair($3, ?7), pk(~?13))) by coerce | I_2 sends Out(aenc(pair($3, ?7), pk(~?13))) | premises from I_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($2, pair(~?5, pair(?7, $?4))), pk(~?6))
  [I_2] KU(aenc(?0, ?1)) by coerce | I_2 sends Out(aenc(pair($3, ?7), pk(~?13))) | premises from I_1, Register_pk, Register_pk, Register_pk | chain kd_adec, kd_snd | open KU: aenc(pair($2, pair(~?5, pair(?7, $?4))), pk(~?6)), ~?13 | chain left: (#21, 0) ~~> (#0, 0) waits at ?7
  [c_aenc] KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 4 cases
  [Register_pk] KU(pk(~?2)) by coerce | Register_pk sends Out(pk(~?2)) | open KU: —
  [R_1] KU(pk(?0)) by coerce | R_1 sends Out(aenc(pair($2, pair(?4, pair(~?7, $?2))), pk(~?8))) | premises from Register_pk, Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: aenc(pair($1, pair(?4, $?5)), pk(~?3)), ~?8 | chain left: (#19, 0) ~~> (#0, 0) waits at ?4
  [I_2] KU(pk(?0)) by coerce | I_2 sends Out(aenc(pair($3, ?6), pk(~?12))) | premises from I_1, Register_pk, Register_pk, Register_pk | chain kd_adec, kd_snd | open KU: aenc(pair($2, pair(~?4, pair(?6, $?3))), pk(~?5)), ~?12 | chain left: (#21, 0) ~~> (#0, 0) waits at ?6
  [c_pk] KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
-/
#guard_msgs in
#eval printTable registry raw

-- The raw entries are the model's table's: the frontend computes it from the same goals.
#guard raw.map (fun e => (e.goal, e.leaves)) ==
  (registry_sourceTable.map fun e => (e.goal, e.leaves)).rotateRight 1

/-! ## The entries refined by `types` -/

-- The model's table refined by `typesNR`, the theorem itself, and registered as the model's
-- sources for its criteria: `registry_refinedTable`.
source_table with [typesNR]

/--
info: KU(aenc(?0, ?1)): 4 cases
  [I_1] KU(aenc(pair($1, pair(~?5, $?8)), pk(~?9))) by coerce | I_1 sends Out(aenc(pair($1, pair(~?5, $?8)), pk(~?9))) | premises from Register_pk | open KU: —
  [R_1] KU(aenc(pair($2, pair(?7, pair(~?10, $?5))), pk(~?11))) by coerce | R_1 sends Out(aenc(pair($2, pair(?7, pair(~?10, $?5))), pk(~?11))) | premises from Register_pk, Register_pk | open KU: aenc(pair($1, pair(?7, $?8)), pk(~?6))
  [I_2] KU(aenc(pair($3, ?9), pk(~?15))) by coerce | I_2 sends Out(aenc(pair($3, ?9), pk(~?15))) | premises from I_1, Register_pk, Register_pk, Register_pk | open KU: aenc(pair($2, pair(~?7, pair(?9, $?6))), pk(~?8))
  [c_aenc] KU(aenc(?0, ?1)) by ku_aenc | open KU: — | KU that is no goal: ?1, ?0
KU(pk(?0)): 2 cases
  [Register_pk] KU(pk(~?4)) by coerce | Register_pk sends Out(pk(~?4)) | open KU: —
  [c_pk] KU(pk(?0)) by ku_pk | open KU: — | KU that is no goal: ?0
KU(~?0): 6 cases
  [Reveal_ltk] KU(~?0) by coerce | Reveal_ltk sends Out(~?0) | premises from Register_pk | open KU: —
  [I_1] KU(~?0) by coerce | I_1 sends Out(aenc(pair($1, pair(~?0, $?7)), pk(~?8))) | premises from Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: ~?8
  [R_1] KU(~?0) by coerce | R_1 sends Out(aenc(pair($2, pair(~?0, pair(~?9, $?4))), pk(~?10))) | premises from Register_pk, Register_pk, I_1, Register_pk | chain kd_adec, kd_snd, kd_fst | open KU: aenc(pair($1, pair(~?0, $?7)), pk(~?5)), ~?10
  [R_1] KU(~?0) by coerce | R_1 sends Out(aenc(pair($2, pair(?6, pair(~?0, $?4))), pk(~?10))) | premises from Register_pk, Register_pk | chain kd_adec, kd_snd, kd_snd, kd_fst | open KU: aenc(pair($1, pair(?6, $?7)), pk(~?5)), ~?10
  [I_2] KU(~?0) by coerce | I_2 sends Out(aenc(pair($3, ~?0), pk(~?14))) | premises from I_1, Register_pk, Register_pk, Register_pk, R_1, Register_pk, Register_pk | chain kd_adec, kd_snd | open KU: aenc(pair($2, pair(~?6, pair(~?0, $?5))), pk(~?7)), ~?14, aenc(pair($1, pair(~?6, $?18)), pk(~?16))
  [fresh] KU(~?0) by gen_fresh | open KU: —
-/
#guard_msgs in
#eval printTable registry registry_refinedTable

-- **Tamarin's refined sources**: the names of their cases, entry by entry.
#guard registry_refinedTable.map tamarinNames ==
  [["I_1", "I_2", "R_1", "c_aenc"],
   ["Register_pk", "c_pk"],
   ["I_1", "I_2", "R_1", "R_1", "Reveal_ltk", "fresh"]]

-- No partial deconstruction is left: no case has a chain left.
#guard registry_refinedTable.all fun e => e.cases.all fun c =>
  (caseView registry c).chains.isEmpty
#guard !raw.all fun e => e.cases.all fun c => (caseView registry c).chains.isEmpty

-- The steps that solve an action of `types`' instance feed no step (`I_1` in a case `R_1` of
-- `KU(~?0)`, `R_1` in the case `I_2`); a raw entry has none.  Their premises are solved: no case
-- leaves a premise open.
#guard (registry_refinedTable.flatMap (·.cases)).any fun c => !(unfedSteps c).isEmpty
#guard raw.all fun e => e.leafCtxs.all fun c => (unfedSteps c).isEmpty
#guard registry_refinedTable.all fun e => e.cases.all fun c =>
  (caseView registry c).premises.isEmpty

-- Each entry starts from `types` seeded in front of its goal, and its cases leave the seed out.
#guard registry_refinedTable.all fun e =>
  e.seeds.length == 1 && e.start.length == e.goal.length + 1
#guard registry_refinedTable.all fun e => e.cases.all fun c =>
  e.seeds.all fun φ => !c.contains (.formula φ)

/-! ## The certificate -/

/-- **An entry's certificate** over the traces the criteria keep: the kernel's plan check from the
seed and the goal, and the seed by `types`' theorem over those traces
(`ReusableLemma.seeded_holdsOn`). -/
example : registry_refinedTable.entry0.CheckedOn registry D criteria.NonRedundant :=
  registry_refinedTable.entry0_checked

/--
info: 'Tamalean.Test.Tactics.TraceInduction.NSLPK3.registry_refinedTable.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms registry_refinedTable.checked

/-! ## The refined table as the model's sources

The line registers the table as the model's graph sources over the traces the criteria keep, in
place of the model's table and followed by the frontend's table of premise goals, with its
certificate: `certify` and the step tactics read it. -/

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

example : CertifiedGraphSourcesOn registry criteria.NonRedundant
    (SourceEntry.graphSourcesD false registry_refinedTable registry_refinedTable_cases
        registry_refinedTable_data registry_refinedTable_data_eq ++
      SourceEntry.graphSourcesD true registry_premiseTable
        (List.map SourceEntry.cases registry_premiseTable)
        registry_premiseTable_data registry_premiseTable_data_eq) :=
  inferInstance

/-! ## The refined table in the completeness statements' scope

NSLPK3's carrier has the certificate (`CarrierCertificate.of_structural`: it is structural), and
its table refined by `types` is in the scope: every entry passes the
test of the scope on its start, `types` seeded in front of its goal (`SourceEntry.scopeB`, which
the kernel decides: no seed is an atom, and the start is as a seed is), and the seed holds on the
traces the criteria keep, by `typesNR`, which the table's certificate cites
(`SeedsCertified.ofChecked`); the frontend's table of premise goals, which follows it, is in the
scope too (`PremiseTableScope`).  So the statement about a `.spthy` lemma (`certify_proves_lemma`)
is about `nonce_secrecy` with the sources `certify` reads: before, an entry with seeds was outside
the scope, and so was every lemma proved after the line. -/

/-- The data `certify` runs with on NSLPK3 after the line (`builtinData`): the criteria's own, with
the refined table and the frontend's table of premise goals as graph sources. -/
abbrev refinedD := builtinData registry [registryPairingHead] registry_mergeFacts
  registryDeductionOrder (.ofConstruction registryFreshConstruction) registry_refinedTable
  registry_premiseTable

/-- They are the data of the model's criteria with the sources the line registers. -/
example : refinedD = criteria.checkerData.withGraphSources
    (DefaultGraphSourcesUnderCriteria.sources (registry := registry)) := by
  rw [registeredSources]
  rfl

/-- **Every entry of the refined table is in the scope**, by the kernel's verdict, and none has a
leaf closed in Lean's context. -/
example : registry_refinedTable.map (·.scopeB registry.theory) = [true, true, true] ∧
    registry_refinedTable.all (·.closed.isEmpty) = true := by
  decide +kernel

private theorem evidence_eq : registryEvidence = RegistryEvidence.ofChecks registry :=
  registryEvidence_eq

/-- **NSLPK3's refined table is in the scope** (`TableScope.of_scopeB`): each entry's plan check
from its start, the seed in front of its goal, is the certificate's first part. -/
private theorem refinedScope :
    TableScope registry (refinedD.withGraphSources []) registry_refinedTable :=
  TableScope.of_scopeB evidence_eq rfl
    (fun e he => (registry_refinedTable.checked e he).checks) registry_facts.kuLogged
    (by decide +kernel) (by decide +kernel)

/-- **NSLPK3's carrier has the certificate** (`CarrierCertificate.of_structural`). -/
private theorem carrierCertificate : CarrierCertificate registry :=
  .of_structural (by decide +kernel) (GTermSignature.forall_of_funSymbols (by decide +kernel))

/-- **NSLPK3's table of premise goals is in the scope** (`PremiseTableScope`): the kernel decides
that each of its ten entries passes the test of a premise entry (`SourceEntry.premiseScopeB`). -/
theorem premiseTableScope : PremiseTableScope registry D registry_premiseTable :=
  ⟨registry_facts.kuLogged, rfl, by decide +kernel⟩

/-- NSLPK3's rules pass the shape tests of the scope. -/
theorem rulesPass : RulesPass ShapeTest.scope registry :=
  rulesPass_scope registry_facts.rules (by decide +kernel) registry_facts.sides

/-- The entries of the table of premise goals, certified as premise sources over the traces the
criteria keep. -/
private theorem premiseSources :
    ∀ g ∈ SourceEntry.graphSourcesWithPremises registry_premiseTable,
      g.ExtendsOn registry criteria.NonRedundant :=
  evidence_eq ▸ SourceEntry.graphSourcesWithPremisesExtendOn registry _
    registry_premiseTable.checked

/-- **NSLPK3's model, with its refined table and its table of premise goals as its graph
sources, is in the scope.** -/
private theorem refinedModelScope : ModelScope registry refinedD :=
  { registry_facts with
    graphSources := ⟨registry_refinedTable, refinedScope, .ofTables rfl premiseTableScope
      carrierCertificate.invariant rulesPass registry_facts.attacker registry_facts.sides⟩
    tables := ⟨fun s => by cases s <;> decide +kernel, fun a => by cases a <;> decide +kernel⟩
    names := by decide +kernel
    frTakesAtom := by decide +kernel
    bound := by decide +kernel }

/-- `nonce_secrecy` as a formula, `not (Ex A B s #i. Secret(A, B, s) @ i & (Ex #j. K(s) @ j) &
not (Ex #r. RevLtk(A) @ r) & not (Ex #r. RevLtk(B) @ r))`, grouped as the file's reader groups it
(`&` to the left). -/
abbrev nonceSecrecyFormula : TraceFormula protocolSig :=
  let v (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩
  let revealed (n : Nat) : TraceFormula protocolSig :=
    .neg (.exT ⟨1⟩ (.action (.ProtoAction .RevLtk [v n]) ⟨1⟩))
  .neg (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩
    (.and (.and (.and (.action (.ProtoAction .Secret [v 0, v 1, v 2]) ⟨0⟩)
      (.exT ⟨1⟩ (.action (.K (v 2)) ⟨1⟩))) (revealed 0)) (revealed 1))))))

/-- The file's statement of `nonce_secrecy` is this formula renamed back to the model's symbols,
over every trace of the model, against the textbook attacker. -/
example : Lemmas.nonce_secrecy =
    model.Holds (SymbolRenaming.formula (SymbolRenaming.ofNumbered symbols) nonceSecrecyFormula) :=
  rfl

/-- **`nonce_secrecy` is a lemma of the scope, with the refined table and the table of premise
goals as its sources** (`LemmaScope`): the model's and the criteria's parts, the lemma's checks,
which the kernel decides, the refined table's entries certified by their plan checks and, for
their seed, by `typesNR` (`SeedsCertified.ofChecked` on the table's certificate), and the premise
entries by their certificates. -/
private theorem nonceSecrecyScope : LemmaScope registry refinedD nonceSecrecyFormula []
    [registryPairingHead] registryDeductionOrder (.ofConstruction registryFreshConstruction) where
  model := refinedModelScope
  carrier := carrierCertificate
  criteria := (CriteriaScope.of_builtin registry_mergeFacts _ _ (by simp)).withSources _
  closed := by decide +kernel
  seed := by decide +kernel
  negationDecided := by decide +kernel
  guarded := by decide +kernel
  sourcesCertified := ⟨registry_refinedTable, refinedScope,
    .ofTables rfl (.ofChecked registry_refinedTable.checked) premiseSources⟩

/-- **`certify` proves `nonce_secrecy` as the `.spthy` file states it, with the refined table,
reports an attack on it, or runs out of fuel**, whatever the fuel and the order of the moves
(`certify_proves_lemma`), with no hypothesis left but the kernel's decisions, the model's
declarations and `typesNR`. -/
example (h : Heuristic protocolSig) (fuel : Nat) :=
  certify_proves_lemma registry_mergeFacts nonceSecrecyScope (by decide +kernel) (by simp)
    (heuristic := h) fuel "" true "attack" []

/-! ## A lemma of the `.spthy` file

`AlwaysStarts` of `induction_example.spthy`, stated by the reader against the textbook attacker
(`InductionExample.Lemmas.AlwaysStarts`, a definition the line unfolds) and proved by `certify
by_induction`, refines its model's table as a lemma over every trace
(`ReusableLemma.ofTextbook`), here under a name of its own. -/

source_table alwaysStartsTable with [InductionExample.alwaysStarts]

#guard alwaysStartsTable.all fun e => e.seeds.length == 1

/-! ## Where the command refuses a theorem -/

-- A theorem about another model than the others.
/--
error: source_table: `InductionExample.alwaysStarts` is about the registry
  InductionExample.registry
and the table about
  registry
-/
#guard_msgs in
source_table mixed with [typesNR, InductionExample.alwaysStarts]

-- A second line for the model: the default name is taken, so it needs a name of its own.
/--
error: source_table: the model's refined table `Tamalean.Test.Tactics.TraceInduction.NSLPK3.registry_refinedTable` exists already, made by an earlier `source_table with` for this model; give this line a name of its own: `source_table T with [...]`
-/
#guard_msgs in
source_table with [typesNR]

-- A lemma ready to be seeded, in place of the theorem it is made of.
/--
error: source_table: `typesLemma` states
  ReusableLemma registry
which refines no table: a table is refined by a lemma over every trace (`ModuloTheory.Holds`, against the registry's attacker, its textbook attacker, as a lemma `Lemmas.l` of a `.spthy` file, or `TraceFormula.Holds`) or over the traces the criteria keep (`ModuloTheory.HoldsNonRedundant`, `TraceFormula.HoldsNonRedundant`), or by one of these under restrictions (`ModuloTheory.HoldsUnder`, as a lemma of a `.spthy` file with restrictions states it, `TraceFormula.HoldsUnder`, `TraceFormula.HoldsNonRedundantUnder`, `ModuloTheory.HoldsNonRedundantUnder`)
-/
#guard_msgs in
source_table wrapped with [typesLemma]

-- A table over every trace: `source_table_all_traces` takes no theorem, and the command's core,
-- asked for one over every trace, refuses one over the traces the criteria keep.
/--
error: source_table: `typesNR` holds on the traces the criteria keep, and this table is over every trace
-/
#guard_msgs in
run_cmd do
  Tamalean.Engine.Refutation.Interactive.sourceTableCore (some `everyTrace) (some (← `(registry)))
    true (goals? := some (← `(goals))) (theorems := #[Lean.mkIdent `typesNR])

/-! ## `nonce_secrecy` -/

set_option Elab.async false in
set_option tamalean.certifyStats true in
/--
info: certify: the kernel checks the plan of 296 nodes in 2 pieces of [172, 125] nodes
---
info: certify: plan of 296 nodes, 118 leaves, all by a reflected closer: clashEquation ×6, freshTwiceClash ×98, openContra ×14, 6 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: substitute 259, substituteSlot 206, freshUnique 109, nodeEq 70, solveAction 43, kuUnique 15, edgeUnique 14, kdBeforeKu 9, kuImplicit 9, decomposeFormula 3, openExistsMsg 3, chainUnique 1, openExistsAction 1, openExistsFormula 1, solvePremise 1; 135 substitute steps right after a source case or table entry; 835 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
/-- **NSLPK3's `nonce_secrecy`** (Tamarin: 54 steps), by `certify` over the refined entries and the
frontend's table of premise goals, under the default `maxHeartbeats` and with `Elab.async false`;
the kernel checks its plan in pieces.  The premise entry of `Secret` brings the role's steps and
set-up with it: the plan solves one premise where the refined table alone leaves it eleven (344
nodes where it had 348, 142 leaves either way, when the search tested each one-case step on its
own; 354 nodes since it settles a chain of them at once, ten one-case steps more where a short
probe missed the failure of a needed step, all in the search's own order, 353 since).  Under
Tamarin's smart ranking, the default, the plan has 444 nodes: it solves the `KU` of a third message
before that of a first one, which it then solves in each of the third's cases. -/
theorem nonce_secrecy : Lemmas.nonce_secrecy := by
  certify

/--
info: 'Tamalean.Test.Sources.RefinedEntryNonRedundant.nonce_secrecy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy

end Tamalean.Test.Sources.RefinedEntryNonRedundant
