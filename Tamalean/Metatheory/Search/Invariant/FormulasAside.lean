module

public import Tamalean.Metatheory.Search.Invariant.Pieces
public import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.Invariant.NodesOfRegistry
public import Tamalean.Metatheory.Search.Invariant.TakersCover
public import Tamalean.Metatheory.Search.Invariant.SidesRecorded
public import Tamalean.Metatheory.Search.Invariant.Unified
public import Tamalean.Metatheory.Search.Invariant.KULogged
public import Tamalean.Metatheory.Search.Invariant.NormalConditions
public import Tamalean.Metatheory.Search.Invariant.ChainStarts
public import Tamalean.Metatheory.Search.Invariant.ChainsAtKD
public import Tamalean.Metatheory.Search.Invariant.GuardedUniversals
public import Tamalean.Metatheory.Search.Invariant.DecidedFormulas
public import Tamalean.Metatheory.Search.Invariant.BindersOccur
public import Tamalean.Metatheory.Search.Invariant.Followed

/-!
# No invariant reads a formula of its context

Every field of the invariant of reached contexts (`Invariant`) reads its context only through its
atoms that are not negated, its sort conditions, its normal-form conditions, its nodes, its edges,
its chains and its last positions: the equations the solutions of a context solve (`Unifies`), the
actions it observes, its orderings, its sort conditions, and its graph.  A formula that is no atom
(of the category `formula`, `Constraint.cat`), a universal say, is read by none, and neither is a
negated atom: a field asks of a formula only that it pass a test of its own
(`LocalInv.ofFormulas`).  So a context that keeps every constraint of another but such formulas
(`KeepsButFormulas`) has every constraint it keeps good where the other has it good
(`LocalInv.ReadsNoFormula`), and a part of a context that keeps the invariant, without some of its
formulas, keeps it too (`Invariant.of_keepsButFormulas`, in `Invariants.lean`).

This is what lets an entry of a source table with seeds keep the invariant: its plan runs from
its seeds in front of its goal, and its cases keep no formula of a leaf but its atoms that are not
negated (`SourceEntry.unseed`, `Constraint.keptInCase`); a seed is a formula that is no atom
(`SourceEntry.seedsNoAtomB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}

/-- **`C'` keeps every constraint of `C` but its formulas other than atoms and its negated
atoms**: every constraint of `C` that a case of an entry with seeds keeps (`Constraint.keptInCase`:
every constraint but a formula, and of the formulas the atoms that are not negated) is one of
`C'`. -/
def KeepsButFormulas (C C' : Ctx Sig) : Prop :=
  ∀ d ∈ C, d.keptInCase = true → d ∈ C'

/-- A context keeps every constraint of a part of it. -/
theorem KeepsButFormulas.of_subset {C C' : Ctx Sig} (h : ∀ d ∈ C, d ∈ C') :
    KeepsButFormulas C C' :=
  fun d hd _ => h d hd

/-- **A formula other than an atom is not kept** (`Constraint.keptInCase`): its category is
`formula`. -/
theorem keptInCase_eq_false_of_cat {d : Constraint Sig} (h : d.cat = .formula) :
    d.keptInCase = false := by
  cases d with
  | formula φ =>
      cases φ with
      | atom b a => cases a <;> cases h
      | _ => rfl
  | _ => cases h

/-! ## The readers of a context -/

/-- **A solution of the equations of a context that keeps every constraint of `C` but its
formulas solves those of `C`**: an equation is an atom. -/
theorem Unifies.of_keepsButFormulas {θ : Sig.TermValuation} {C C' : Ctx Sig}
    (h : Unifies T θ C') (hk : KeepsButFormulas C C') : Unifies T θ C :=
  fun a b hm => h a b (hk _ hm rfl)

theorem FactsUnified.keepsButFormulas {C C' : Ctx Sig} {F G : GFactPattern Sig}
    (h : FactsUnified T C F G) (hk : KeepsButFormulas C C') : FactsUnified T C' F G :=
  fun θ hθ => h θ (hθ.of_keepsButFormulas hk)

theorem ActsUnified.keepsButFormulas {C C' : Ctx Sig} {A B : GActionPattern Sig}
    (h : ActsUnified T C A B) (hk : KeepsButFormulas C C') : ActsUnified T C' A B :=
  fun θ hθ => h θ (hθ.of_keepsButFormulas hk)

theorem EdgeJoins.keepsButFormulas {C C' : Ctx Sig} {s t : TimeMetaId} {k l : Nat}
    (h : EdgeJoins T C s k t l) (hk : KeepsButFormulas C C') : EdgeJoins T C' s k t l := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h
  exact ⟨n, n', F, G, hk _ hn rfl, hk _ hn' rfl, hF, hG, hu.keepsButFormulas hk⟩

theorem ActionsLogged.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ActionsLogged T C s n) (hk : KeepsButFormulas C C') : ActionsLogged T C' s n := by
  intro A hA
  obtain ⟨B, hB, hu⟩ := h A hA
  exact ⟨B, hk _ hB rfl, hu.keepsButFormulas hk⟩

theorem OrderedIn.keepsButFormulas {C C' : Ctx Sig} {j s : TimeMetaId} (h : OrderedIn C j s)
    (hk : KeepsButFormulas C C') : OrderedIn C' j s := by
  rcases h with h | ⟨k, l, h | h⟩
  · exact .inl (hk _ h rfl)
  · exact .inr ⟨k, l, .inl (hk _ h rfl)⟩
  · exact .inr ⟨k, l, .inr (hk _ h rfl)⟩

theorem KULoggedBefore.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : KULoggedBefore T C s n) (hk : KeepsButFormulas C C') : KULoggedBefore T C' s n :=
  fun l t hl => by
    obtain ⟨B, j, hB, hu, ho⟩ := h l t hl
    exact ⟨B, j, hk _ hB rfl, hu.keepsButFormulas hk, ho.keepsButFormulas hk⟩

theorem SideRecorded.keepsButFormulas {C C' : Ctx Sig} {n : Node Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SideRecorded T C n c)
    (hk : KeepsButFormulas C C') : SideRecorded T C' n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h ⊢
  all_goals
    obtain ⟨hm, q, hq, hu⟩ := h
    exact ⟨hm, q, hk _ hq rfl, fun θ hθ => hu θ (hθ.of_keepsButFormulas hk)⟩

theorem NodeSidesIn.keepsButFormulas {C C' : Ctx Sig} {n : Node Sig} (h : NodeSidesIn T C n)
    (hk : KeepsButFormulas C C') : NodeSidesIn T C' n :=
  fun c hc => (h c hc).keepsButFormulas hk

theorem FollowedIn.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : FollowedIn C s n) (hk : KeepsButFormulas C C') : FollowedIn C' s n := fun ha hkd => by
  obtain ⟨k, t, l, h | h⟩ := h ha hkd
  · exact ⟨k, t, l, .inl (hk _ h rfl)⟩
  · exact ⟨k, t, l, .inr (hk _ h rfl)⟩

/-! ## Invariants that read no formula -/

/-- **The invariant reads no formula of its context that is no atom, and no negated atom**: a
constraint good in `C` is good in every context that keeps every constraint of `C` but these. -/
def LocalInv.ReadsNoFormula (I : LocalInv Sig) : Prop :=
  ∀ {C C' : Ctx Sig} {c : Constraint Sig}, I.Good C c → KeepsButFormulas C C' → I.Good C' c

theorem LocalInv.ReadsNoFormula.and {I J : LocalInv Sig} (hI : I.ReadsNoFormula)
    (hJ : J.ReadsNoFormula) : (I.and J).ReadsNoFormula :=
  fun h hk => ⟨hI h.1 hk, hJ h.2 hk⟩

theorem LocalInv.ReadsNoFormula.onlyIf {I : LocalInv Sig} {p : Prop} (hI : I.ReadsNoFormula) :
    (I.onlyIf p).ReadsNoFormula :=
  fun h hk hp => hI (h hp) hk

/-- An invariant of nodes reads no formula where its property of a node reads none. -/
theorem LocalInv.readsNoFormula_ofNodes {P : Ctx Sig → TimeMetaId → Node Sig → Prop}
    {mono : ∀ {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}, P C s n → C ⊆ C' → P C' s n}
    (hP : ∀ {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}, P C s n →
      KeepsButFormulas C C' → P C' s n) :
    (LocalInv.ofNodes P mono).ReadsNoFormula :=
  fun h hk s n hc => hP (h s n hc) hk

/-- An invariant of formulas reads no context. -/
theorem LocalInv.readsNoFormula_ofFormulas {ok : NNFFormula Sig → Bool}
    {hatom : ∀ b a, ok (.atom b a) = true} : (LocalInv.ofFormulas ok hatom).ReadsNoFormula :=
  fun h _ => h

/-- **A part of a context that keeps an invariant that reads no formula keeps it, where it keeps
every constraint but formulas that are no atoms.** -/
theorem LocalInv.holds_of_keepsButFormulas {I : LocalInv Sig} (hI : I.ReadsNoFormula)
    {C C' : Ctx Sig} (h : I.Holds C) (hsub : ∀ c ∈ C', c ∈ C) (hk : KeepsButFormulas C C') :
    I.Holds C' :=
  fun c hc => hI (h c (hsub c hc)) hk

/-! ## Each field of the invariant -/

theorem shapeInv_readsNoFormula (P : ShapeTest Sig) : (shapeInv P).ReadsNoFormula :=
  fun h _ => h

theorem nodesOfRegistryInv_readsNoFormula (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] :
    (nodesOfRegistryInv registry).ReadsNoFormula :=
  LocalInv.readsNoFormula_ofNodes fun h _ => h

theorem takersCoverInv_readsNoFormula : (takersCoverInv (Sig := Sig)).ReadsNoFormula :=
  LocalInv.readsNoFormula_ofNodes fun h _ => h

theorem sidesRecordedInv_readsNoFormula : (sidesRecordedInv T).ReadsNoFormula :=
  fun h hk s n hc => (h s n hc).keepsButFormulas hk

theorem unifiedInv_readsNoFormula : (unifiedInv T).ReadsNoFormula :=
  fun h hk => ⟨fun s n hc => (h.1 s n hc).keepsButFormulas hk,
    fun s k t l hc => (h.2 s k t l hc).keepsButFormulas hk⟩

theorem kuLoggedInv_readsNoFormula : (kuLoggedInv T).ReadsNoFormula :=
  fun h hk s n hc => (h s n hc).keepsButFormulas hk

theorem normalConditionsInv_readsNoFormula : (normalConditionsInv T).ReadsNoFormula :=
  fun h _ => h

theorem chainStartsInv_readsNoFormula : (chainStartsInv (Sig := Sig)).ReadsNoFormula :=
  fun h hk s k t l hc => by
    obtain ⟨n, hn, hr⟩ := h s k t l hc
    exact ⟨n, hk _ hn rfl, hr⟩

theorem chainsAtKDInv_readsNoFormula : (chainsAtKDInv (Sig := Sig)).ReadsNoFormula :=
  fun h hk s k t l hc => by
    obtain ⟨⟨n, hn, hkd⟩, m, hm, hl⟩ := h s k t l hc
    exact ⟨⟨n, hk _ hn rfl, hkd⟩, m, hk _ hm rfl, hl⟩

theorem guardedInv_readsNoFormula : (guardedInv (Sig := Sig)).ReadsNoFormula :=
  fun h _ => h

theorem decidedInv_readsNoFormula (adj : Bool) : (decidedInv T adj).ReadsNoFormula :=
  fun h _ => h

theorem bindersInv_readsNoFormula : (bindersInv (Sig := Sig)).ReadsNoFormula :=
  fun h _ => h

theorem followedInv_readsNoFormula : (followedInv (Sig := Sig)).ReadsNoFormula :=
  fun h hk s n hc => (h s n hc).keepsButFormulas hk

/-! ## What a case of an entry with seeds adds

A case of an entry with seeds adds, in front of what it keeps of its leaf, the atoms of each
existential its leaf has not opened and of each part of a conjunction the leaf lacks
(`leafAtoms`, `SourceEntry.unseed`).  Each is an atom of a formula of the leaf that is not
negated, under a substitution by names, or a sort condition on a new name: it passes the shape
tests the leaf's formula passes, and it is of a category that no field of the invariant but the
shape tests constrains (`Invariant.append_atoms`). -/

/-- **An atom or a sort condition**: an equation, an action, a time atom or a sort condition. -/
abbrev AtomOrSort (d : Constraint Sig) : Prop :=
  d.cat = .equation ∨ d.cat = .action ∨ d.cat = .time ∨ d.cat = .sort

/-- An atom is an equation, an action or a time atom. -/
theorem atomOrSort_atom (b : Bool) (a : FormulaAtom Sig) :
    AtomOrSort (Constraint.formula (.atom b a)) := by
  cases a
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inl rfl))
  · exact .inl rfl

/-- **The atoms of a formula that passes a test pass it**, under a substitution whose patterns pass
it (`openAtoms`): each is an atom of the formula, substituted, or a sort condition on a name. -/
theorem openAtoms_passes {P : ShapeTest Sig} :
    ∀ (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig)
      (next : Supply), SubstPasses P σ → φ.passes P = true →
      ∀ d ∈ (openAtoms σ ρ φ next).2, d.passes P = true ∧ AtomOrSort d
  | σ, ρ, .atom true a, next, hσ, h, d, hd => by
      simp only [openAtoms, List.mem_singleton] at hd
      subst hd
      exact ⟨FormulaAtom.passes_subst hσ ρ a h, atomOrSort_atom true _⟩
  | σ, ρ, .and l r, next, hσ, h, d, hd => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [openAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · exact openAtoms_passes σ ρ l next hσ h.1 d hd
      · exact openAtoms_passes σ ρ r _ hσ h.2 d hd
  | σ, ρ, .exM s x body, next, hσ, h, d, hd => by
      simp only [openAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · cases s <;> simp only [sortConditions, List.mem_singleton, List.not_mem_nil] at hd <;>
          subst hd <;> exact ⟨rfl, .inr (.inr (.inr rfl))⟩
      · refine openAtoms_passes _ ρ body _ (fun y => ?_) h d hd
        split
        · rfl
        · exact hσ y
  | σ, ρ, .exT i body, next, hσ, h, d, hd => openAtoms_passes σ _ body _ hσ h d hd
  | _, _, .tt, _, _, _, d, hd | _, _, .ff, _, _, _, d, hd | _, _, .atom false _, _, _, _, d, hd
  | _, _, .or _ _, _, _, _, d, hd | _, _, .allM _ _ _, _, _, _, d, hd
  | _, _, .allT _ _, _, _, _, d, hd => by simp [openAtoms] at hd

/-- **What a formula that passes a test adds to its leaf's case passes it** (`caseAtoms`). -/
theorem caseAtoms_passes {P : ShapeTest Sig} (has opened : NNFFormula Sig → Bool) :
    ∀ (φ : NNFFormula Sig) (next : Supply), φ.passes P = true →
      ∀ d ∈ (caseAtoms has opened φ next).2, d.passes P = true ∧ AtomOrSort d
  | .atom true a, next, h, d, hd => by
      simp only [caseAtoms, List.mem_singleton] at hd
      subst hd
      exact ⟨h, atomOrSort_atom true a⟩
  | .and l r, next, h, d, hd => by
      simp only [NNFFormula.passes, Bool.and_eq_true] at h
      simp only [caseAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · split at hd
        · simp at hd
        · exact caseAtoms_passes has opened l next h.1 d hd
      · split at hd
        · simp at hd
        · exact caseAtoms_passes has opened r _ h.2 d hd
  | .exM s x body, next, h, d, hd => by
      simp only [caseAtoms] at hd
      split at hd
      · simp at hd
      · exact openAtoms_passes _ id _ next (fun _ => rfl) h d hd
  | .exT i body, next, h, d, hd => by
      simp only [caseAtoms] at hd
      split at hd
      · simp at hd
      · exact openAtoms_passes _ id _ next (fun _ => rfl) h d hd
  | .tt, _, _, d, hd | .ff, _, _, d, hd | .atom false _, _, _, d, hd | .or _ _, _, _, d, hd
  | .allM _ _ _, _, _, d, hd | .allT _ _, _, _, d, hd => by simp [caseAtoms] at hd

/-- **What the formulas of a leaf that passes a test add to its case passes it** (`leafAtoms`). -/
theorem leafAtoms_passes {P : ShapeTest Sig} (has opened : NNFFormula Sig → Bool) :
    ∀ (leaf : Ctx Sig) (next : Supply), Passes P leaf →
      ∀ d ∈ (leafAtoms has opened leaf next).2, d.passes P = true ∧ AtomOrSort d
  | [], _, _, d, hd => by simp [leafAtoms] at hd
  | c :: cs, next, h, d, hd => by
      simp only [leafAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · split at hd
        · simp at hd
        · exact caseAtoms_passes has opened _ next (h _ List.mem_cons_self) d hd
        · simp at hd
      · exact leafAtoms_passes has opened cs _ (fun c hc => h c (List.mem_cons_of_mem _ hc)) d hd

end Tamalean.Metatheory.Refutation.Search
