module

public import Tamalean.Core.Search.Invariant.Pieces
public import Tamalean.Core.Search.Invariant.Shape
public import Tamalean.Core.Search.Invariant.NodesOfRegistry
public import Tamalean.Core.Search.Invariant.TakersCover
public import Tamalean.Core.Search.Invariant.SidesRecorded
public import Tamalean.Core.Search.Invariant.Unified
public import Tamalean.Core.Search.Invariant.KULogged
public import Tamalean.Core.Search.Invariant.NormalConditions
public import Tamalean.Core.Search.Invariant.ChainStarts
public import Tamalean.Core.Search.Invariant.ChainsAtKD
public import Tamalean.Core.Search.Invariant.GuardedUniversals
public import Tamalean.Core.Search.Invariant.DecidedFormulas
public import Tamalean.Core.Search.Invariant.BindersOccur
public import Tamalean.Core.Search.Invariant.Followed

/-!
# No invariant reads a formula of its context

Every field of the invariant of reached contexts (`Invariant`) reads its context only through its
atoms, its sort conditions, its normal-form conditions, its nodes, its edges, its chains and its
last positions: the equations the solutions of a context solve (`Unifies`), the actions it
observes, its orderings, its sort conditions, and its graph.  A formula that is no atom (of the
category `formula`, `Constraint.cat`), a universal say, is read by none: a field asks of a
formula only that it pass a test of its own (`LocalInv.ofFormulas`).  So a context that keeps
every constraint of another but such formulas (`KeepsButFormulas`) has every constraint it keeps
good where the other has it good (`LocalInv.ReadsNoFormula`), and a part of a context that keeps
the invariant, without some of its formulas, keeps it too (`Invariant.of_keepsButFormulas`, in
`Invariants.lean`).

This is what lets an entry of a source table with seeds keep the invariant: its plan runs from
its seeds in front of its goal, and its cases leave the seeds out (`SourceEntry.unseed`), each a
formula that is no atom (`SourceEntry.seedsNoAtomB`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature} {T : GTheory Sig}

/-- **`C'` keeps every constraint of `C` but its formulas that are no atoms**: every constraint of
`C` whose category is not `formula` (`Constraint.cat`) is one of `C'`. -/
def KeepsButFormulas (C C' : Ctx Sig) : Prop :=
  ∀ d ∈ C, d.cat ≠ .formula → d ∈ C'

/-- A context keeps every constraint of a part of it. -/
theorem KeepsButFormulas.of_subset {C C' : Ctx Sig} (h : ∀ d ∈ C, d ∈ C') :
    KeepsButFormulas C C' :=
  fun d hd _ => h d hd

/-! ## The readers of a context -/

/-- **A solution of the equations of a context that keeps every constraint of `C` but its
formulas solves those of `C`**: an equation is an atom. -/
theorem Unifies.of_keepsButFormulas {θ : Sig.TermValuation} {C C' : Ctx Sig}
    (h : Unifies T θ C') (hk : KeepsButFormulas C C') : Unifies T θ C :=
  fun a b hm => h a b (hk _ hm nofun)

theorem FactsUnified.keepsButFormulas {C C' : Ctx Sig} {F G : GFactPattern Sig}
    (h : FactsUnified T C F G) (hk : KeepsButFormulas C C') : FactsUnified T C' F G :=
  fun θ hθ => h θ (hθ.of_keepsButFormulas hk)

theorem ActsUnified.keepsButFormulas {C C' : Ctx Sig} {A B : GActionPattern Sig}
    (h : ActsUnified T C A B) (hk : KeepsButFormulas C C') : ActsUnified T C' A B :=
  fun θ hθ => h θ (hθ.of_keepsButFormulas hk)

theorem EdgeJoins.keepsButFormulas {C C' : Ctx Sig} {s t : TimeMetaId} {k l : Nat}
    (h : EdgeJoins T C s k t l) (hk : KeepsButFormulas C C') : EdgeJoins T C' s k t l := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hu⟩ := h
  exact ⟨n, n', F, G, hk _ hn nofun, hk _ hn' nofun, hF, hG, hu.keepsButFormulas hk⟩

theorem ActionsLogged.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : ActionsLogged T C s n) (hk : KeepsButFormulas C C') : ActionsLogged T C' s n := by
  intro A hA
  obtain ⟨B, hB, hu⟩ := h A hA
  exact ⟨B, hk _ hB nofun, hu.keepsButFormulas hk⟩

theorem OrderedIn.keepsButFormulas {C C' : Ctx Sig} {j s : TimeMetaId} (h : OrderedIn C j s)
    (hk : KeepsButFormulas C C') : OrderedIn C' j s := by
  rcases h with h | ⟨k, l, h | h⟩
  · exact .inl (hk _ h nofun)
  · exact .inr ⟨k, l, .inl (hk _ h nofun)⟩
  · exact .inr ⟨k, l, .inr (hk _ h nofun)⟩

theorem KULoggedBefore.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : KULoggedBefore T C s n) (hk : KeepsButFormulas C C') : KULoggedBefore T C' s n :=
  fun l t hl => by
    obtain ⟨B, j, hB, hu, ho⟩ := h l t hl
    exact ⟨B, j, hk _ hB nofun, hu.keepsButFormulas hk, ho.keepsButFormulas hk⟩

theorem SideRecorded.keepsButFormulas {C C' : Ctx Sig} {n : Node Sig}
    {c : GTermCondition Sig.toGTermSignature} (h : SideRecorded T C n c)
    (hk : KeepsButFormulas C C') : SideRecorded T C' n c := by
  rcases c with (p | p) <;> cases p <;> simp only [SideRecorded] at h ⊢
  all_goals
    obtain ⟨hm, q, hq, hu⟩ := h
    exact ⟨hm, q, hk _ hq nofun, fun θ hθ => hu θ (hθ.of_keepsButFormulas hk)⟩

theorem NodeSidesIn.keepsButFormulas {C C' : Ctx Sig} {n : Node Sig} (h : NodeSidesIn T C n)
    (hk : KeepsButFormulas C C') : NodeSidesIn T C' n :=
  fun c hc => (h c hc).keepsButFormulas hk

theorem FollowedIn.keepsButFormulas {C C' : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : FollowedIn C s n) (hk : KeepsButFormulas C C') : FollowedIn C' s n := fun ha hkd => by
  obtain ⟨k, t, l, h | h⟩ := h ha hkd
  · exact ⟨k, t, l, .inl (hk _ h nofun)⟩
  · exact ⟨k, t, l, .inr (hk _ h nofun)⟩

/-! ## Invariants that read no formula -/

/-- **The invariant reads no formula of its context that is no atom**: a constraint good in `C`
is good in every context that keeps every constraint of `C` but such formulas. -/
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

theorem nodesOfRegistryInv_readsNoFormula (registry : GRuleRegistry Sig) :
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
    exact ⟨n, hk _ hn nofun, hr⟩

theorem chainsAtKDInv_readsNoFormula : (chainsAtKDInv (Sig := Sig)).ReadsNoFormula :=
  fun h hk s k t l hc => by
    obtain ⟨⟨n, hn, hkd⟩, m, hm, hl⟩ := h s k t l hc
    exact ⟨⟨n, hk _ hn nofun, hkd⟩, m, hk _ hm nofun, hl⟩

theorem guardedInv_readsNoFormula : (guardedInv (Sig := Sig)).ReadsNoFormula :=
  fun h _ => h

theorem decidedInv_readsNoFormula (adj : Bool) : (decidedInv T adj).ReadsNoFormula :=
  fun h _ => h

theorem bindersInv_readsNoFormula : (bindersInv (Sig := Sig)).ReadsNoFormula :=
  fun h _ => h

theorem followedInv_readsNoFormula : (followedInv (Sig := Sig)).ReadsNoFormula :=
  fun h hk s n hc => (h s n hc).keepsButFormulas hk

end Tamalean.Core.Refutation.Search
