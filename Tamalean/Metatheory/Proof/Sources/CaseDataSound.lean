module

public import Tamalean.Metatheory.Proof.Sources.GraphSourcesSound
public import Tamalean.Engine.Proof.Invariants.ExposureData

/-!
# A table's graph sources with the data of their cases given

A registered table reaches the checker as graph sources whose cases come with their data
(`SourceEntry.graphSourcesD`): what each case adds, what the check at a use asks of it, and its
ceilings, written out as literals once, where the table is registered, with the equation that
they are the data of the cases (`CaseData.of`), which the kernel checks there.  The checker reads
the data (`GraphSource.prepared`); the certificate of a source reads its goal and its cases only
(`GraphSource.ExtendsOn`), so a source with the data given has the certificate of the same entry
without (`GraphSource.ExtendsOn.congr`), and a table's sources with their data given are certified
where its sources are (`SourceEntry.graphSourcesD_extendsOn_with`,
`SourceEntry.graphSourcesD_extendsOn_premises`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The certificate of a source reads its goal and its cases only**: a source with the goal
and the cases of a certified one is certified, whatever its premise and its data. -/
theorem GraphSource.ExtendsOn.congr {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop} {g g' : GraphSource Sig}
    (h : g.ExtendsOn registry NR) (hgoal : g'.goal = g.goal) (hcases : g'.cases = g.cases) :
    g'.ExtendsOn registry NR := by
  obtain ⟨goal, premise, cases, p, hp⟩ := g
  obtain ⟨goal', premise', cases', p', hp'⟩ := g'
  simp only at hgoal hcases
  subst hgoal hcases
  exact h

/-- **A table's action sources with their data given are certified** where its action sources
with the same cases are (`SourceEntry.graphSourcesWith`). -/
theorem SourceEntry.graphSourcesD_extendsOn_with {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop}
    {table : List (SourceEntry Sig)} {cases : List (List (Ctx Sig))}
    {datas : List (List (CaseData Sig))} {h : datas = SourceEntry.caseDataOf table cases}
    (hT : ∀ g ∈ SourceEntry.graphSourcesWith table cases, g.ExtendsOn registry NR) :
    ∀ g ∈ SourceEntry.graphSourcesD false table cases datas h, g.ExtendsOn registry NR := by
  intro g hg
  obtain ⟨e, cs, hm, hgoal, -, hcases⟩ := SourceEntry.mem_graphSourcesD hg
  exact GraphSource.ExtendsOn.congr
    (hT (e.toGraphSourceWith cs) (List.mem_map_of_mem (f := fun p => p.1.toGraphSourceWith p.2) hm))
    hgoal hcases

/-- A pair of the zip of a table with the cases of its entries is an entry with its cases. -/
theorem SourceEntry.mem_zip_cases {table : List (SourceEntry Sig)} {e : SourceEntry Sig}
    {cs : List (Ctx Sig)} (h : (e, cs) ∈ table.zip (table.map SourceEntry.cases)) :
    e ∈ table ∧ cs = e.cases := by
  induction table with
  | nil => cases h
  | cons e' es ih =>
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨List.mem_cons_self .., rfl⟩
      · obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- **A table's sources of their goals' kinds with their data given are certified** where its
sources of their goals' kinds are (`SourceEntry.graphSourcesWithPremises`), with the entries' own
cases. -/
theorem SourceEntry.graphSourcesD_extendsOn_premises {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop}
    {table : List (SourceEntry Sig)}
    {datas : List (List (CaseData Sig))}
    {h : datas = SourceEntry.caseDataOf table (table.map SourceEntry.cases)}
    (hT : ∀ g ∈ SourceEntry.graphSourcesWithPremises table, g.ExtendsOn registry NR) :
    ∀ g ∈ SourceEntry.graphSourcesD true table (table.map SourceEntry.cases) datas h,
      g.ExtendsOn registry NR := by
  intro g hg
  obtain ⟨e, cs, hm, hgoal, -, hcases⟩ := SourceEntry.mem_graphSourcesD hg
  obtain ⟨he, rfl⟩ := SourceEntry.mem_zip_cases hm
  exact GraphSource.ExtendsOn.congr (hT (e.toGraphSource e.premise?) (List.mem_map_of_mem he))
    hgoal hcases

/-- **A table's action sources with their data given are certified** where its action sources
are (`SourceEntry.graphSources`), with the entries' own cases. -/
theorem SourceEntry.graphSourcesD_extendsOn_of {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop}
    {table : List (SourceEntry Sig)}
    {datas : List (List (CaseData Sig))}
    {h : datas = SourceEntry.caseDataOf table (table.map SourceEntry.cases)}
    (hT : ∀ g ∈ SourceEntry.graphSources table, g.ExtendsOn registry NR) :
    ∀ g ∈ SourceEntry.graphSourcesD false table (table.map SourceEntry.cases) datas h,
      g.ExtendsOn registry NR :=
  SourceEntry.graphSourcesD_extendsOn_with (by rw [SourceEntry.graphSourcesWith_eq rfl]; exact hT)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The graph source of names with its data given is certified** where the graph source of
names is (`Exposure.graphSource`). -/
theorem Exposure.graphSourceD_extendsOn {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop}
    {collapse : Sig.FunSym → Bool} {table : List (Exposure.ExposureEntry Sig)}
    {datas : List (List (CaseData Sig))}
    {hd : datas = Exposure.tableData registry collapse (fun _ => kuGoal (.metaVar ⟨0⟩)) table}
    (h : (Exposure.graphSource registry collapse table).ExtendsOn registry NR) :
    (Exposure.graphSourceD registry collapse table datas hd).ExtendsOn registry NR :=
  GraphSource.ExtendsOn.congr h rfl rfl

/-- **The graph sources of a table of symbols with their data given are certified** where the
table's sources are (`Exposure.headGraphSource`). -/
theorem Exposure.headSourcesD_extendsOn {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry] {NR : GDetailedTrace Sig → Prop}
    {collapse : Sig.FunSym → Bool} {table : List (Exposure.ExposureEntry Sig)}
    {datas : List (List (CaseData Sig))}
    {hd : datas = Exposure.tableData registry collapse (fun e => kuGoal e.target.goalTerm) table}
    (h : ∀ g ∈ table.map (Exposure.headGraphSource registry collapse), g.ExtendsOn registry NR) :
    ∀ g ∈ Exposure.headSourcesD registry collapse table datas hd, g.ExtendsOn registry NR := by
  intro g hg
  obtain ⟨e, he, h1, h2⟩ := Exposure.mem_headSourcesD hg
  exact GraphSource.ExtendsOn.congr (h _ (List.mem_map_of_mem he)) h1 h2

end Tamalean.Metatheory.Refutation.Checker
