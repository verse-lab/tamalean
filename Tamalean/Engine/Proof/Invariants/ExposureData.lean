module

public import Tamalean.Engine.Proof.Invariants.TheoryExposure

/-!
# The exposure analysis as graph sources, with the data of their cases given

The exposure analysis reaches the checker as graph sources (`graphSource`, `headGraphSource`),
whose cases the kernel computes from the analysis's table (`entryCases`) at every use, and from
each case what it adds, what the check at a use asks and the ceilings (`CaseData.of`), in every
declaration that reads them.  Here they come with those data given (`GraphSource.prepared`):
`graphSourceD` and `headSourcesD` read them off a list aligned with the table, which the frontend
writes out as literals once, with the equation that they are the data of the entries' cases
(`tableData`), which the kernel checks there.  Their goals and cases are the sources' own, so their
certificates are the sources' (`GraphSource.ExtendsOn.congr`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Exposure

open Tamalean.Engine Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The data of the cases of every entry of a table** (`CaseData.of`), each at the goal `goal`
gives the entry: what each case adds, what the check at a use asks of it, and its ceilings. -/
def tableData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (collapse : Sig.FunSym → Bool)
    (goal : ExposureEntry Sig → Ctx Sig) (table : List (ExposureEntry Sig)) :
    List (List (CaseData Sig)) :=
  table.map fun e => (entryCases registry collapse e).map (CaseData.of (goal e))

/-- The pairs of a list and its image, found by their first component, are the found element and
its image. -/
theorem find?_zip_map {α β : Type} (l : List α) (f : α → β) (p : α → Bool) :
    (l.zip (l.map f)).find? (fun q => p q.1) = (l.find? p).map fun a => (a, f a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
      cases p a <;> simp [ih]

/-- **The data of the cases of the graph source of names** (`graphCases`), read off the data
`datas` given for the table's entries in its order: those of the entry the cases would be. -/
def graphCasesD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (table : List (ExposureEntry Sig))
    (datas : List (List (CaseData Sig))) (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    Option (List (CaseData Sig)) :=
  if !E.kuConcluded then none else
  let view := ctx.sourceView
  match AtomicSources.honestFreshSlot? t view with
  | none => none
  | some s =>
    match ruleAtSlot? view s with
    | none => none
    | some Rs =>
      match (table.zip datas).find? (fun p => p.1.target.isName Rs) with
      | none => none
      | some p => some p.2

/-- **With the entries' own data, the data read are those of the cases.** -/
theorem graphCasesD_eq (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (collapse : Sig.FunSym → Bool) (table : List (ExposureEntry Sig))
    {datas : List (List (CaseData Sig))}
    (h : datas = tableData registry collapse (fun _ => kuGoal (.metaVar ⟨0⟩)) table)
    (t : Sig.GTermPattern) (ctx : Ctx Sig) :
    graphCasesD registry table datas t ctx =
      (graphCases registry collapse table t ctx).map
        (List.map (CaseData.of (kuGoal (.metaVar ⟨0⟩)))) := by
  subst h
  unfold graphCasesD graphCases tableData
  by_cases hk : (!RegistryEvidence.kuConcluded registry) = true
  · simp only [hk, ↓reduceIte, Option.map_none]
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    cases AtomicSources.honestFreshSlot? t ctx.sourceView with
    | none => rfl
    | some s =>
        dsimp only
        cases ruleAtSlot? ctx.sourceView s with
        | none => rfl
        | some Rs =>
            dsimp only
            have hz := find?_zip_map table (fun e => (entryCases registry collapse e).map
              (CaseData.of (kuGoal (.metaVar ⟨0⟩)))) (fun e => e.target.isName Rs)

            rw [hz]
            cases List.find? (fun e => e.target.isName Rs) table <;> rfl

/-- **The graph source of names with the data of its cases given** (`graphSource`, reading
`graphCasesD`). -/
def graphSourceD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (collapse : Sig.FunSym → Bool) (table : List (ExposureEntry Sig))
    (datas : List (List (CaseData Sig)))
    (h : datas = tableData registry collapse (fun _ => kuGoal (.metaVar ⟨0⟩)) table) :
    GraphSource Sig :=
  { graphSource registry collapse table with
    prepared := fun u ctx => graphCasesD registry table datas (u.termOf ⟨0⟩) ctx
    prepared_eq := fun u ctx => graphCasesD_eq registry collapse table h (u.termOf ⟨0⟩) ctx }

/-- **The graph source of the terms headed by an entry's symbol with the data of its cases
given** (`headGraphSource`). -/
def headGraphSourceD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] (collapse : Sig.FunSym → Bool) (e : ExposureEntry Sig)
    (ds : List (CaseData Sig))
    (h : ds = (entryCases registry collapse e).map (CaseData.of (kuGoal e.target.goalTerm))) :
    GraphSource Sig :=
  { headGraphSource registry collapse e with
    prepared := fun _ _ => if !E.kuConcluded then none else some ds
    prepared_eq := by
      intro u ctx
      subst h
      show _ = Option.map _ (if !E.kuConcluded then none else some _)
      split <;> rfl }

/-- **The graph sources of a table of symbols with the data of their cases given**
(`headGraphSourceD`, for each entry with its data, in the table's order). -/
def headSourcesD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (collapse : Sig.FunSym → Bool) :
    (table : List (ExposureEntry Sig)) → (datas : List (List (CaseData Sig))) →
    datas = tableData registry collapse (fun e => kuGoal e.target.goalTerm) table →
    List (GraphSource Sig)
  | e :: es, ds :: dss, h =>
      headGraphSourceD registry collapse e ds (List.cons.inj h).1 ::
        headSourcesD registry collapse es dss (List.cons.inj h).2
  | _, _, _ => []

/-- **A source of a table of symbols with its data given is an entry's source**: its goal and its
cases are those of the entry's (`headGraphSource`). -/
theorem mem_headSourcesD {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {collapse : Sig.FunSym → Bool} {table : List (ExposureEntry Sig)}
    {datas : List (List (CaseData Sig))}
    {h : datas = tableData registry collapse (fun e => kuGoal e.target.goalTerm) table}
    {g : GraphSource Sig} (hg : g ∈ headSourcesD registry collapse table datas h) :
    ∃ e ∈ table, g.goal = (headGraphSource registry collapse e).goal ∧
      g.cases = (headGraphSource registry collapse e).cases := by
  induction table generalizing datas with
  | nil => cases hg
  | cons e es ih =>
      match datas, h, hg with
      | ds :: dss, h, hg =>
          rcases List.mem_cons.mp hg with rfl | hg
          · exact ⟨e, List.mem_cons_self .., rfl, rfl⟩
          · obtain ⟨e', he', h1, h2⟩ := ih hg
            exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

/-- **The data of the cases of the source of names over a theory** (`theoryGraphSource`), entry by
entry: what `source_case_data` writes out for it. -/
def theoryNameData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) : List (List (CaseData Sig)) :=
  tableData registry (fun f => !groundArgwise R D registry.theory.argwise f)
    (fun _ => kuGoal (.metaVar ⟨0⟩)) table

/-- **The data of the cases of the sources of protocol symbols over a theory**
(`theoryHeadSources`), entry by entry: what `source_case_data` writes out for them. -/
def theoryHeadData (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) : List (List (CaseData Sig)) :=
  tableData registry (fun f => !groundArgwise R D registry.theory.argwise f)
    (fun e => kuGoal e.target.goalTerm) table

/-- `theoryGraphSource`, with the data of its cases given (`graphSourceD`). -/
def theoryGraphSourceD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) (datas : List (List (CaseData Sig)))
    (h : datas = theoryNameData registry R D table) :
    GraphSource Sig :=
  graphSourceD registry (fun f => !groundArgwise R D registry.theory.argwise f) table datas h

/-- `theoryHeadSources`, with the data of their cases given (`headSourcesD`). -/
def theoryHeadSourcesD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RTheory Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (table : List (ExposureEntry Sig)) (datas : List (List (CaseData Sig)))
    (h : datas = theoryHeadData registry R D table) :
    List (GraphSource Sig) :=
  headSourcesD registry (fun f => !groundArgwise R D registry.theory.argwise f) table datas h

end Tamalean.Engine.Exposure
