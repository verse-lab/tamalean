module

public import Tamalean.Metatheory.Search.RenamedNormal
public import Tamalean.Metatheory.Search.SearchUnmarked
public import Tamalean.Metatheory.Search.Invariant.Replacements
import Tamalean.Metatheory.Search.Invariant.NormalConditions
import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound
import Tamalean.Metatheory.Proof.Sources.GraphSourcesSound

/-!
# The normal-form conditions of a leaf the search reaches are at heads where the law holds

The realization of a solved leaf reads, at the head of each of its normal-form conditions, that the
carrier keeps a normal application under renaming (`NormalHeadsKept`,
`Normalization.RenamingKeeps`).  The law holds at the heads of the tables' normal-form patterns over
every carrier the frontend builds (`GTheory.TableHeadsKept`), and fails at Diffie–Hellman's `mult`
with the identity.  This module shows where a leaf's conditions come from.

* **A split by variants** writes `irreducible` at an instance of a normal-form pattern of a case of
  a table: a piece (`NormalFrom.variant`), or a replacement (`ReplaceFits.tabled`).
* **A case of a graph source** brings the conditions of its leaf, renamed, at the heads they have
  there.  What the sources bring is the data's: a source table's entry or another source.  The
  search keeps them where they are at heads where the law holds or at the heads of the source's
  goal's own conditions (`GraphSource.HeadsKept`, defined with the law in `RenamingKeeps.lean`),
  which a use finds in the using context (`GraphSource.normalHead_found`).  The scope asks it of
  every source it admits (`GraphSource.KeepsInvariant.headsKept`), and a table's entry has it by
  its certificate (below).
* **The insertion of a construction node** by `solveAction` or `solvePremise` writes its
  condition, `irreducible`, where its symbol heads a normal-form pattern of a table
  (`MarkedAtTable`, `Checker.withConstructionNormal`), where the law holds.
* **The marking of a construction node** (`Marked`) writes a condition at the symbols the criteria's
  data name (`CriteriaData.constructionNormal`, `CriteriaData.constructionNormalAC`), whatever they
  are.  The search takes it only in a plan that closes the leaf (`tryCloseSuffixMin`): no move it
  takes at a leaf it leaves open marks a node (`SearchUnmarked.unm_of_mem_acceptedMoves`).  The
  plan checker accepts it only where every leaf below it is hinted to a reflected closer
  (`LeafPlan.closesAll`), so no leaf a checked plan returns is below one
  (`checkLeafPlan_reachedUnmarked`).

The substitution of a definition and a renaming keep an application's head, and the normal form
leaves a normal-form condition as it is.  So the invariant that every normal-form condition is on
an application of a symbol where the carrier keeps a normal application under renaming, or at one
of given heads (`normalHeadsInv`), is kept by every piece, the substitution, the replacements and
the condition of an inserted node (`GTheory.TableHeadsKept.renamingKeeps`), but not by the
marking.  It holds at every leaf the search reaches (`SearchReachable.holds`, the
framework's induction along the search's moves alone), from a seed without normal-form conditions,
where the graph sources' cases keep it; and at every leaf of a plan the checker accepts
(`ReachedUnmarked.holds`), with the heads of the start's conditions.  The cases of a source table's
entry are such leaves, so every entry brings its conditions at heads where the law holds or at its
goal's (`SourceEntry.headsKept_of_checks`), by its certificate, for every table at once.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm (NormalHeadsKept)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The invariant**: every normal-form condition is on an application of a symbol where the
carrier keeps a normal application under renaming, or at one of the heads `H`
(`Constraint.HeadKeptOr`).  It constrains normal-form conditions.  Along the search the heads are
none; along the plan of a source table's entry they are the heads of the entry's goal. -/
def normalHeadsInv (T : GTheory Sig) (H : List (Bool × Sig.FunSym)) : LocalInv Sig where
  Good _ c := c.HeadKeptOr T H
  mono h _ := h
  cats k := k == .normal
  off {_ c} h := by
    cases c with
    | irreducible p => simp [Constraint.cat] at h
    | irreducibleAC p => simp [Constraint.cat] at h
    | _ => exact .inl trivial

/-- **A constraint that is no normal-form condition is at a head where the law holds.** -/
theorem Constraint.headKept_of_cat {T : GTheory Sig} {c : Constraint Sig}
    (h : c.cat ≠ .normal) : c.HeadKept T := by
  cases c <;> trivial

/-- **The law at a condition's head reads only its kind and head**: of two conditions with the
same (`Constraint.normalHead?`), one is at a head where it holds where the other is. -/
theorem Constraint.HeadKept.of_normalHead? {T : GTheory Sig} {c d : Constraint Sig}
    {h : Bool × Sig.FunSym} (hc : c.normalHead? = some h) (hd : d.normalHead? = some h)
    (hk : d.HeadKept T) : c.HeadKept T := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          cases d with
          | irreducible q =>
              cases q with
              | func g qs =>
                  simp only [Constraint.normalHead?, Option.some.injEq] at hc hd
                  rw [← hc] at hd
                  cases hd
                  exact hk
              | _ => simp [Constraint.normalHead?] at hd
          | irreducibleAC q =>
              cases q with
              | func g qs =>
                  simp only [Constraint.normalHead?, Option.some.injEq] at hc hd
                  rw [← hc] at hd
                  cases hd
              | _ => simp [Constraint.normalHead?] at hd
          | _ => simp [Constraint.normalHead?] at hd
      | _ => simp [Constraint.normalHead?] at hc
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          cases d with
          | irreducible q =>
              cases q with
              | func g qs =>
                  simp only [Constraint.normalHead?, Option.some.injEq] at hc hd
                  rw [← hc] at hd
                  cases hd
              | _ => simp [Constraint.normalHead?] at hd
          | irreducibleAC q =>
              cases q with
              | func g qs =>
                  simp only [Constraint.normalHead?, Option.some.injEq] at hc hd
                  rw [← hc] at hd
                  cases hd
                  exact hk
              | _ => simp [Constraint.normalHead?] at hd
          | _ => simp [Constraint.normalHead?] at hd
      | _ => simp [Constraint.normalHead?] at hc
  | _ => simp [Constraint.normalHead?] at hc

/-- With no heads, a constraint at a head where the law holds or at one of them is at a head
where the law holds. -/
theorem Constraint.HeadKeptOr.nil {T : GTheory Sig} {c : Constraint Sig}
    (h : c.HeadKeptOr T []) : c.HeadKept T := by
  rcases h with h | ⟨_, h, -⟩
  · exact h
  · cases h

/-- More heads keep a constraint at one of them. -/
theorem Constraint.HeadKeptOr.mono {T : GTheory Sig} {H H' : List (Bool × Sig.FunSym)}
    {c : Constraint Sig} (h : c.HeadKeptOr T H) (hH : H ⊆ H') : c.HeadKeptOr T H' := by
  rcases h with h | ⟨k, hk, hc⟩
  · exact .inl h
  · exact .inr ⟨k, hH hk, hc⟩

/-- **A constraint of a context whose normal-form conditions are written as the checker writes
them is at one of the context's heads** (`Constraint.normalShapedB`): a normal-form condition is on
an application, whose head is among the context's (`Ctx.normalHeads`), and every other
constraint is at a head where the law holds. -/
theorem Constraint.headKeptOr_of_normalShapedB {T : GTheory Sig} {ctx : Ctx Sig}
    {c : Constraint Sig} (hc : c ∈ ctx) (h : c.normalShapedB T = true) :
    c.HeadKeptOr T ctx.normalHeads := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps => exact .inr ⟨_, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, rfl⟩
      | _ => simp [Constraint.normalShapedB, appliedNormalB] at h
  | irreducibleAC p =>
      cases p with
      | func f ps => exact .inr ⟨_, List.mem_filterMap.mpr ⟨_, hc, rfl⟩, rfl⟩
      | _ => simp [Constraint.normalShapedB, appliedNormalB] at h
  | _ => exact .inl trivial

/-- **A context the invariant holds of with no heads has the law at the heads of its normal-form
conditions** (`NormalHeadsKept`). -/
theorem normalHeadsKept_of_holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    (h : (normalHeadsInv registry.theory []).Holds ctx) : NormalHeadsKept registry ctx :=
  ⟨fun _ _ hc => Constraint.HeadKeptOr.nil (h _ hc),
    fun _ _ hc => Constraint.HeadKeptOr.nil (h _ hc)⟩

/-- A substitution keeps the head of a condition up to the arrangement of AC factors. -/
theorem Constraint.headKeptAC_subst {T : GTheory Sig} {p : Sig.GTermPattern}
    (σ : TermMetaId → Sig.GTermPattern) (h : (Constraint.irreducibleAC p).HeadKept T) :
    (Constraint.irreducibleAC (p.subst σ)).HeadKept T := by
  cases p with
  | func f ps => simp only [GTermPattern.subst_func]; exact h
  | _ => exact h.elim

/-- A substitution keeps the head of an application a condition is on. -/
theorem Constraint.headKept_subst {T : GTheory Sig} {p : Sig.GTermPattern}
    (σ : TermMetaId → Sig.GTermPattern) (h : (Constraint.irreducible p).HeadKept T) :
    (Constraint.irreducible (p.subst σ)).HeadKept T := by
  cases p with
  | func f ps => simp only [GTermPattern.subst_func]; exact h
  | _ => exact h.elim

/-- **A renaming keeps the heads.** -/
theorem Constraint.HeadKept.rename {T : GTheory Sig} (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig} (h : c.HeadKept T) :
    (c.rename σ ρ).HeadKept T := by
  cases c with
  | irreducible p => exact Constraint.headKept_subst σ h
  | irreducibleAC p => exact Constraint.headKeptAC_subst σ h
  | _ => trivial

/-- **The substitution of a definition keeps the heads.** -/
theorem Constraint.HeadKept.substitute {T : GTheory Sig} (x : TermMetaId)
    (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.HeadKept T) :
    (c.substitute T x t).HeadKept T := by
  cases c with
  | irreducible p =>
      simp only [Constraint.substitute]
      split
      · exact Constraint.headKept_subst _ h
      · exact h
  | irreducibleAC p =>
      simp only [Constraint.substitute]
      split
      · exact Constraint.headKeptAC_subst _ h
      · exact h
  | _ => trivial

/-- **The normal form leaves the heads as they are.** -/
theorem Constraint.HeadKept.toNormal {T : GTheory Sig} {c : Constraint Sig} (h : c.HeadKept T) :
    (c.toNormal T).HeadKept T := by
  unfold Constraint.toNormal
  split
  · exact h
  · cases c <;> exact h

/-- **A condition a table's case writes is at a head where the law holds**, over a carrier with
the law at the heads of its tables' normal-form patterns. -/
theorem Constraint.FromTable.headKept {T : GTheory Sig} (hT : T.TableHeadsKept)
    {c : Constraint Sig} (h : c.FromTable T) : c.HeadKept T := by
  cases c with
  | irreducible q =>
      obtain ⟨V, hV, c, hc, p, hp, θ, rfl⟩ := h
      obtain ⟨f, ps, rfl, hlaw⟩ := hT V hV c hc p hp
      simp only [GTermPattern.subst_func]
      exact hlaw
  | irreducibleAC q => exact h.elim
  | _ => trivial

/-! ## The heads a renaming, a substitution and the normal form keep -/

/-- **A renaming keeps a condition's kind and head.** -/
theorem Constraint.normalHead?_rename (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig} {h : Bool × Sig.FunSym}
    (hc : c.normalHead? = some h) : (c.rename σ ρ).normalHead? = some h := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps => simpa [Constraint.rename, GTermPattern.subst_func, Constraint.normalHead?] using hc
      | _ => simp [Constraint.normalHead?] at hc
  | irreducibleAC p =>
      cases p with
      | func f ps => simpa [Constraint.rename, GTermPattern.subst_func, Constraint.normalHead?] using hc
      | _ => simp [Constraint.normalHead?] at hc
  | _ => simp [Constraint.normalHead?] at hc

/-- **The substitution of a definition keeps a condition's kind and head.** -/
theorem Constraint.normalHead?_substitute {T : GTheory Sig} (x : TermMetaId)
    (t : Sig.GTermPattern) {c : Constraint Sig} {h : Bool × Sig.FunSym}
    (hc : c.normalHead? = some h) : (c.substitute T x t).normalHead? = some h := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          simp only [Constraint.substitute]
          split <;> simpa [GTermPattern.subst_func, Constraint.normalHead?] using hc
      | _ => simp [Constraint.normalHead?] at hc
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          simp only [Constraint.substitute]
          split <;> simpa [GTermPattern.subst_func, Constraint.normalHead?] using hc
      | _ => simp [Constraint.normalHead?] at hc
  | _ => simp [Constraint.normalHead?] at hc

/-- **The normal form leaves a condition's kind and head as they are.** -/
theorem Constraint.normalHead?_toNormal {T : GTheory Sig} (c : Constraint Sig) :
    (c.toNormal T).normalHead? = c.normalHead? := by
  unfold Constraint.toNormal
  split
  · rfl
  · cases c <;> rfl

/-- **A renaming keeps a constraint at a head where the law holds or at one of the heads.** -/
theorem Constraint.HeadKeptOr.rename {T : GTheory Sig} {H : List (Bool × Sig.FunSym)}
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig}
    (h : c.HeadKeptOr T H) : (c.rename σ ρ).HeadKeptOr T H := by
  rcases h with h | ⟨k, hk, hc⟩
  · exact .inl (Constraint.HeadKept.rename σ ρ h)
  · exact .inr ⟨k, hk, Constraint.normalHead?_rename σ ρ hc⟩

/-- **The substitution of a definition keeps a constraint at a head where the law holds or at one
of the heads.** -/
theorem Constraint.HeadKeptOr.substitute {T : GTheory Sig} {H : List (Bool × Sig.FunSym)}
    (x : TermMetaId) (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.HeadKeptOr T H) :
    (c.substitute T x t).HeadKeptOr T H := by
  rcases h with h | ⟨k, hk, hc⟩
  · exact .inl (Constraint.HeadKept.substitute x t h)
  · exact .inr ⟨k, hk, Constraint.normalHead?_substitute x t hc⟩

/-- **The normal form keeps a constraint at a head where the law holds or at one of the heads.** -/
theorem Constraint.HeadKeptOr.toNormal {T : GTheory Sig} {H : List (Bool × Sig.FunSym)}
    {c : Constraint Sig} (h : c.HeadKeptOr T H) : (c.toNormal T).HeadKeptOr T H := by
  rcases h with h | ⟨k, hk, hc⟩
  · exact .inl (Constraint.HeadKept.toNormal h)
  · exact .inr ⟨k, hk, (Constraint.normalHead?_toNormal c).trans hc⟩

/-! ## The goal's heads at a use -/

/-- **A normal-form condition of a source's goal is found at its head in the using context**,
where the source applies there (`GraphSource.goalAt`): its renaming is in the context's expansion,
whose normal-form conditions are the context's (`Ctx.mem_expand`); or the context has a condition
whose pattern is an instance of the goal's (`Constraint.foundAfterDefs`), an application of the
same symbol. -/
theorem GraphSource.normalHead_found {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {ctx : Ctx Sig} {u : EntryUse Sig} (h : g.goalAt registry ctx u = true)
    {d : Constraint Sig} (hd : d ∈ g.goal) {k : Bool × Sig.FunSym} (hk : d.normalHead? = some k) :
    ∃ d' ∈ ctx, d'.normalHead? = some k := by
  have h' := List.all_eq_true.mp h d hd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
  have expand : ∀ {c : Constraint Sig}, c.cat = .normal → c.foundInCtx ctx = true → c ∈ ctx :=
    fun {c} hn hf => by
      have hnode : c.isNode = false := by
        cases c <;> first | rfl | simp [Constraint.cat] at hn
      simp only [Constraint.foundInCtx, hnode, Bool.false_eq_true, ↓reduceIte,
        Constraint.foundIn] at hf
      rcases Ctx.mem_expand (List.contains_iff_mem.mp hf) with hm | ⟨_, _, _, _, -, rfl⟩
      · exact hm
      · simp [Constraint.ltIdx, Constraint.cat] at hn
  cases d with
  | irreducible p =>
      cases p with
      | func f ps =>
          rcases h' with ⟨-, hf⟩ | hf
          · refine ⟨_, expand rfl hf, ?_⟩
            simpa [Constraint.rename, GTermPattern.subst_func, Constraint.normalHead?] using hk
          · simp only [Constraint.foundAfterDefs, List.any_eq_true] at hf
            obtain ⟨q', hq', hm⟩ := hf
            split at hm
            · rename_i τ hτ
              cases q' with
              | func g qs =>
                  simp only [matchTermPat] at hτ
                  split at hτ
                  · subst_vars
                    obtain ⟨c, hc, hcq⟩ := List.mem_filterMap.mp hq'
                    cases c with
                    | irreducible q =>
                        cases hcq
                        exact ⟨_, hc, by simpa [Constraint.normalHead?] using hk⟩
                    | _ => cases hcq
                  · cases hτ
              | _ => simp [matchTermPat] at hτ
            · cases hm
      | _ => simp [Constraint.normalHead?] at hk
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          rcases h' with ⟨-, hf⟩ | hf
          · refine ⟨_, expand rfl hf, ?_⟩
            simpa [Constraint.rename, GTermPattern.subst_func, Constraint.normalHead?] using hk
          · simp [Constraint.foundAfterDefs] at hf
      | _ => simp [Constraint.normalHead?] at hk
  | _ => simp [Constraint.normalHead?] at hk

/-- **A case's constraint at a head of its source's goal, or where the law holds, is so renamed in
the using context**, where the context keeps the invariant and the source applies there: a
condition at a head of the goal is at the head of a condition of the context
(`GraphSource.normalHead_found`), which is at a head where the law holds or at one of the heads. -/
theorem GraphSource.headKeptOr_at_use {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {H : List (Bool × Sig.FunSym)} {g : GraphSource Sig} {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoal : g.goalAt registry ctx u = true)
    (hctx : (normalHeadsInv registry.theory H).Holds ctx) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig}
    (hc : c.HeadKeptOr registry.theory g.goal.normalHeads) :
    (c.rename σ ρ).HeadKeptOr registry.theory H := by
  rcases hc with hc | ⟨k, hk, hck⟩
  · exact .inl (Constraint.HeadKept.rename σ ρ hc)
  · obtain ⟨d, hd, hdk⟩ := List.mem_filterMap.mp hk
    obtain ⟨d', hd', hd'k⟩ := GraphSource.normalHead_found hgoal hd hdk
    have hrk := Constraint.normalHead?_rename σ ρ hck
    rcases hctx d' hd' with hk' | ⟨k', hk', hd'k'⟩
    · exact .inl (Constraint.HeadKept.of_normalHead? hrk hd'k hk')
    · rw [hd'k] at hd'k'
      cases hd'k'
      exact .inr ⟨k, hk', hrk⟩

/-! ## The obligations -/

/-- **Every piece keeps the invariant**, over a carrier with the law at the heads of its tables'
normal-form patterns, where the graph sources' cases are at heads where it holds or at their
goals' heads: a variant's case writes its condition at a table's normal-form pattern, a case of a
graph source renames a leaf whose conditions are at such heads (`GraphSource.headKeptOr_at_use`),
and no other piece writes a normal-form condition. -/
theorem normalHeads_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (hT : registry.theory.TableHeadsKept) {sources : List (GraphSource Sig)}
    (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory) (H : List (Bool × Sig.FunSym)) :
    ∀ p : Piece Sig, p.Keeps registry sources (normalHeadsInv registry.theory H) := by
  intro p
  cases p
  case normal c =>
    intro _ _ _ hf _ _ _ d hd
    simp only [Piece.denote, List.mem_singleton] at hd
    subst hd
    cases hf with
    | variant hsplit hc hp =>
        exact .inl (Constraint.FromTable.headKept hT
          ⟨_, List.mem_of_find?_eq_some hsplit.2.2.2, _, hc, _, hp, _, rfl⟩)
  case imported g n u leaf =>
    intro next ctx _ hf hctx _ _ d hd
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    obtain ⟨d₀, hd₀, rfl⟩ := GraphSource.exists_of_mem_kept_map hd
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    exact GraphSource.headKeptOr_at_use happ.1.1 hctx _ _ (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀)
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it keeps an application's head, and what it puts in
front is an equation. -/
theorem normalHeads_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (H : List (Bool × Sig.FunSym)) :
    (normalHeadsInv (Sig := Sig) registry.theory H).Rewrites registry where
  substitute hf h := by
    refine (normalHeadsInv _ H).holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact Constraint.HeadKeptOr.substitute _ _ (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        exact .inl trivial
  renameSlot _ h := LocalInv.holds_map_slots
    (LocalInv.keptBySlots_of_normal (fun k hk => by simpa [normalHeadsInv] using hk) id) _ _ h
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-- **Every replacement keeps the invariant**, over a carrier with the law at the heads of its
tables' normal-form patterns: the conditions it adds are a table's case's (`ReplaceFits.tabled`). -/
theorem normalHeads_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hT : registry.theory.TableHeadsKept)
    (H : List (Bool × Sig.FunSym)) :
    (normalHeadsInv (Sig := Sig) registry.theory H).Replaces registry :=
  ⟨fun hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl (Constraint.FromTable.headKept hT (hf.tabled c hc))
    · exact h c (List.mem_filter.mp hc).1⟩

/-- **Respelled, the invariant holds**: the normal form leaves a normal-form condition as it is. -/
theorem normalHeads_respells (T : GTheory Sig) (H : List (Bool × Sig.FunSym)) :
    (normalHeadsInv (Sig := Sig) T H).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    rcases he with he | he <;> rw [he]
    · exact h c hc
    · exact Constraint.HeadKeptOr.toNormal (h c hc)⟩

/-- **A case of a premise source keeps the invariant**, where the graph sources' cases are at heads
where the law holds or at their goals' heads: it renames a leaf of the source in front of the
context (`GraphSource.caseAt`), and the renaming and the normal form keep the heads. -/
theorem PremiseImported.normalHeads {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory)
    {H : List (Bool × Sig.FunSym)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c)
    (hctx : (normalHeadsInv registry.theory H).Holds ctx) :
    (normalHeadsInv registry.theory H).Holds c.2 := by
  obtain ⟨g, hg, n, t, l, u, cs, leaf, -, -, hcs, hleaf, happ, rfl⟩ := h
  simp only [GraphSource.caseAt]
  refine (normalHeads_respells registry.theory H).respell (Respelled.case _ next _ ctx)
    ((normalHeadsInv _ H).holds_append hctx fun d hd => ?_)
  obtain ⟨d₀, hd₀, rfl⟩ := GraphSource.exists_of_mem_kept_map hd
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  exact GraphSource.headKeptOr_at_use happ.1.1 hctx _ _ (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀)

/-! ## Along the search's moves -/

/-- **The carrier keeps a normal application under renaming at a symbol that heads a normal-form
pattern of one of its tables**, where it does at the head of each (`GTheory.TableHeadsKept`). -/
theorem GTheory.TableHeadsKept.renamingKeeps {T : GTheory Sig} (hT : T.TableHeadsKept)
    {g : Sig.FunSym} (hg : T.tableNormalHeadB g = true) :
    Normalization.RenamingKeeps T.normTerm id g := by
  unfold GTheory.tableNormalHeadB at hg
  simp only [List.any_eq_true] at hg
  obtain ⟨V, hV, c, hc, p, hp, hpg⟩ := hg
  obtain ⟨f, ps, rfl, hf⟩ := hT V hV c hc p hp
  simp only [decide_eq_true_eq] at hpg
  exact hpg ▸ hf

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm (NormalHeadsKept)
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **An invariant that every piece, the substitution and the replacements keep, that is kept
respelled, that every case of a premise source keeps, and that the normal-form condition of a
construction node at a table's head keeps, holds at every leaf the search reaches from a seed it
holds of**, where the tables of variants have their laws and the search's moves supply no name
with a prime (`SearchNamesUnprimed`): each move the search takes is one the checker accepts
(`mem_acceptedMoves_pruned`), and none marks a construction node
(`SearchUnmarked.unm_of_mem_acceptedMoves`), so each of its cases is one of the framework's, with
the condition that `solveAction` and `solvePremise` add at a table's head in front or not
(`CaseOf.of_unmarked`, `TableCase`), or a case of a premise source
(`checkReductionFromG_decompositionP`).  The marking of a construction node need not keep the
invariant: the search takes it only in a plan that closes the leaf. -/
theorem SearchReachable.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    {I : LocalInv Sig} (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I)
    (hr : I.Rewrites registry) (hp : I.Replaces registry) (hn : I.Respells registry.theory)
    (hmark : I.MarksAtTables registry.theory)
    (hprem : ∀ {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig},
      PremiseImported registry D.graphSources next ctx c → I.Holds ctx → I.Holds c.2)
    (hs : SearchNamesUnprimed registry D ctx₀) (hseed : I.Holds ctx₀) {l : OpenLeaf Sig}
    (hl : SearchReachable registry D ctx₀ l) : I.Holds l.ctx := by
  induction hl with
  | root => exact hseed
  | step hl' hhead hk' ih =>
      have hm := mem_acceptedMoves_pruned hhead
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hd := dataChecked_of_mem_acceptedMoves hhead
      have hds := Reduction.dataPasses_scope hd.1 (hs _ _ _ _ (hl'.reached hs) hhead) hd.2
      have hc := (List.mem_filter.mp (List.mem_of_getElem? hk')).1
      rcases checkReductionFromG_decompositionP registry ht hds hcs _ hc with h | h
      · exact (h.of_unmarked (SearchUnmarked.unm_of_mem_acceptedMoves hhead)).holds hk hr hp hmark hn
          ih
      · exact hprem h ih
  | substitute _ hrm hk' ih =>
      have hm := hrm.pruned (D := D)
      obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.mp hm
      have hc := (List.mem_filter.mp (List.mem_of_getElem? hk')).1
      rcases checkReductionFromG_decompositionP registry ht (hrm.dataPasses _) hcs _ hc with h | h
      · exact (h.of_unmarked (SearchUnmarked.unm_of_roundMove hrm)).holds hk hr hp hmark hn ih
      · exact hprem h ih

/-- **The normal-form conditions of a leaf the search reaches are at heads where the carrier keeps
a normal application under renaming** (`NormalHeadsKept`), from a seed without normal-form
conditions, over a carrier with the law at the heads of its tables' normal-form patterns
(`GTheory.TableHeadsKept`), where the graph sources' cases are at such heads or at their goals'
(`GraphSource.HeadsKept`; a case of a premise source renames such a leaf,
`PremiseImported.normalHeads`), the tables have their laws and the search's moves supply no name
with a prime. -/
theorem SearchReachable.normalHeadsKept {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept)
    (hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory)
    (hs : SearchNamesUnprimed registry D ctx₀) (h₀ : NoNormalFormCondition ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) : NormalHeadsKept registry l.ctx :=
  normalHeadsKept_of_holds (SearchReachable.holds ht (normalHeads_keeps registry hT hsrc [])
    (normalHeads_rewrites registry []) (normalHeads_replaces registry hT [])
    (normalHeads_respells registry.theory [])
    (fun hg _ => .inl (GTheory.TableHeadsKept.renamingKeeps hT hg))
    (fun h hc => h.normalHeads hsrc hc) hs
    (fun c hc => by
      cases c with
      | irreducible p => exact absurd hc (h₀ p).1
      | irreducibleAC p => exact absurd hc (h₀ p).2
      | _ => exact .inl trivial) hl)

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.SolvedForm (NormalHeadsKept)
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Along a plan the checker accepts

A reduction that marks a construction node is accepted only where every leaf below it is hinted
to a reflected closer (`LeafPlan.closesAll`), so every leaf the checker returns is reached along
reductions that mark none (`checkLeafPlan_reachedUnmarked`), as every leaf the search reaches is.
An invariant that holds along the search's moves holds there by the same induction
(`ReachedUnmarked.holds`), and the cases of a source table's entry, leaves of its plan, have their
normal-form conditions at heads where the law holds or at their goal's
(`SourceEntry.headsKept_of_checks`): one proof for every entry of every table, from its
certificate. -/

/-- **The contexts the checker reaches from `ctx₀` without marking a construction node**, with
the registry's evidence and the criteria's data `D`: the seed, and every case of a reduction the
checker accepts at such a context, whose data pass the shape tests of the scope and which marks
no construction node (`Reduction.marksConstruction`). -/
inductive ReachedUnmarked (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (D : CriteriaData Sig) (ctx₀ : Ctx Sig) : Ctx Sig → Prop where
  /-- The seed. -/
  | seed : ReachedUnmarked registry D ctx₀ ctx₀
  /-- A case of a reduction that marks no construction node, which the checker accepts at a
  context reached, whose data pass the shape tests of the scope. -/
  | step {ctx : Ctx Sig} {next : Supply} {r : Reduction Sig} {cases : List (Supply × Ctx Sig)}
      {c : Supply × Ctx Sig} :
      ReachedUnmarked registry D ctx₀ ctx → r.dataPasses ShapeTest.scope = true →
      r.marksConstruction = false → checkReductionFromG registry D next ctx r = some cases →
      c ∈ cases → ReachedUnmarked registry D ctx₀ c.2

mutual
/-- **A plan whose every leaf is hinted to a reflected closer returns no leaf.** -/
theorem checkLeafPlanFrom_nil_of_closesAll {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} :
    ∀ (p : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      p.closesAll = true → checkLeafPlanFrom registry D next ctx p = some leaves → leaves = []
  | .leaf .lean, _, _, _, hc, _ => by cases hc
  | .leaf (.closer _ _), _, _, _, _, h => by
      simp only [checkLeafPlanFrom_closer] at h
      split at h
      · cases h
        rfl
      · cases h
  | .reduce r ps, next, ctx, leaves, hc, h => by
      simp only [checkLeafPlanFrom_reduce] at h
      split at h
      · cases h
      · exact checkLeafPlanListFrom_nil_of_closesAll _ ps leaves hc (LeafPlan.unguard h)
/-- Companion of `checkLeafPlanFrom_nil_of_closesAll`. -/
theorem checkLeafPlanListFrom_nil_of_closesAll {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      LeafPlan.closesAllList ps = true → checkLeafPlanListFrom registry D cs ps = some leaves →
      leaves = []
  | [], [], _, _, h => by
      simp only [checkLeafPlanListFrom_nil, Option.some.injEq] at h
      exact h.symm
  | [], _ :: _, _, _, h => by simp [checkLeafPlanListFrom_nil_cons] at h
  | _ :: _, [], _, _, h => by simp [checkLeafPlanListFrom_cons_nil] at h
  | c :: cs, p :: ps, _, hc, h => by
      simp only [LeafPlan.closesAllList, Bool.and_eq_true] at hc
      simp only [checkLeafPlanListFrom_cons] at h
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        rw [checkLeafPlanFrom_nil_of_closesAll p c.1 c.2 l₁ hc.1 h₁,
          checkLeafPlanListFrom_nil_of_closesAll cs ps l₂ hc.2 h₂]
        rfl
      · cases h
end

mutual
/-- **The leaves of a plan the checker accepts are reached without marking a construction
node**, from a context so reached, where the data of its reductions pass the shape tests of the
scope: a reduction that marks one has every leaf below it hinted to a reflected closer, so it
returns none (`checkLeafPlanFrom_nil_of_closesAll`). -/
theorem checkLeafPlanFrom_reachedUnmarked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (p : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig)),
      p.dataPasses ShapeTest.scope = true → checkLeafPlanFrom registry D next ctx p = some leaves →
      ReachedUnmarked registry D ctx₀ ctx → ∀ c ∈ leaves, ReachedUnmarked registry D ctx₀ c
  | .leaf .lean, _, _, _, _, h, hctx => by
      simp only [checkLeafPlanFrom_lean, Option.some.injEq] at h
      subst h
      intro c hc
      rw [List.mem_singleton.mp hc]
      exact hctx
  | .leaf (.closer _ _), _, _, _, _, h, _ => by
      simp only [checkLeafPlanFrom_closer] at h
      split at h
      · cases h
        intro _ hc
        cases hc
      · cases h
  | .reduce r ps, next, ctx, leaves, hd, h, hctx => by
      simp only [LeafPlan.dataPasses, Bool.and_eq_true] at hd
      simp only [checkLeafPlanFrom_reduce] at h
      split at h
      · cases h
      · rename_i cs hcs
        cases hm : r.marksConstruction
        · exact checkLeafPlanListFrom_reachedUnmarked cs ps _ hd.2 (LeafPlan.unguard h)
            fun c hc => .step hctx hd.1 hm hcs hc
        · have hca : LeafPlan.closesAllList ps = true := by
            cases hca : LeafPlan.closesAllList ps
            · simp [hm, hca] at h
            · rfl
          rw [checkLeafPlanListFrom_nil_of_closesAll cs ps leaves hca (LeafPlan.unguard h)]
          intro _ hc
          cases hc
/-- Companion of `checkLeafPlanFrom_reachedUnmarked`: each case, with its sub-plan. -/
theorem checkLeafPlanListFrom_reachedUnmarked {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {ctx₀ : Ctx Sig} :
    ∀ (cs : List (Supply × Ctx Sig)) (ps : List (LeafPlan Sig)) (leaves : List (Ctx Sig)),
      LeafPlan.dataPassesList ShapeTest.scope ps = true →
      checkLeafPlanListFrom registry D cs ps = some leaves →
      (∀ c ∈ cs, ReachedUnmarked registry D ctx₀ c.2) →
      ∀ c ∈ leaves, ReachedUnmarked registry D ctx₀ c
  | [], [], _, _, h, _ => by
      simp only [checkLeafPlanListFrom_nil, Option.some.injEq] at h
      subst h
      intro _ hc
      cases hc
  | [], _ :: _, _, _, h, _ => by simp [checkLeafPlanListFrom_nil_cons] at h
  | _ :: _, [], _, _, h, _ => by simp [checkLeafPlanListFrom_cons_nil] at h
  | c :: cs, p :: ps, _, hd, h, hcs => by
      simp only [LeafPlan.dataPassesList, Bool.and_eq_true] at hd
      simp only [checkLeafPlanListFrom_cons] at h
      split at h
      · rename_i l₁ l₂ h₁ h₂
        cases h
        intro d hd'
        rcases List.mem_append.mp hd' with hd' | hd'
        · exact checkLeafPlanFrom_reachedUnmarked p c.1 c.2 l₁ hd.1 h₁
            (hcs c List.mem_cons_self) d hd'
        · exact checkLeafPlanListFrom_reachedUnmarked cs ps l₂ hd.2 h₂
            (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) d hd'
      · cases h
end

/-- **The leaves of a plan the checker accepts at the seed are reached without marking a
construction node** (`checkLeafPlan`, from the seed's ceilings), where the data of its reductions
pass the shape tests of the scope. -/
theorem checkLeafPlan_reachedUnmarked {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ : Ctx Sig} {p : LeafPlan Sig} {leaves : List (Ctx Sig)}
    (hd : p.dataPasses ShapeTest.scope = true) (h : checkLeafPlan registry D ctx₀ p = some leaves) :
    ∀ c ∈ leaves, ReachedUnmarked registry D ctx₀ c :=
  checkLeafPlanFrom_reachedUnmarked p _ ctx₀ leaves hd h .seed

/-- **An invariant that every piece, the substitution and the replacements keep, that is kept
respelled, and that every case of a premise source keeps, holds at every context the checker
reaches without marking a construction node from a seed it holds of**, where the tables of
variants have their laws: each case is one of the framework's (`CaseOf.of_unmarked`) or a case of
a premise source (`checkReductionFromG_decompositionP`), as along the search's moves
(`SearchReachable.holds`). -/
theorem ReachedUnmarked.holds {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} {ctx₀ ctx : Ctx Sig} (ht : TableLaws registry) {I : LocalInv Sig}
    (hk : ∀ p : Piece Sig, p.Keeps registry D.graphSources I) (hr : I.Rewrites registry)
    (hp : I.Replaces registry) (hn : I.Respells registry.theory)
    (hmark : I.MarksAtTables registry.theory)
    (hprem : ∀ {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig},
      PremiseImported registry D.graphSources next ctx c → I.Holds ctx → I.Holds c.2)
    (hseed : I.Holds ctx₀) (h : ReachedUnmarked registry D ctx₀ ctx) : I.Holds ctx := by
  induction h with
  | seed => exact hseed
  | step _ hd hu hcs hc ih =>
      rcases checkReductionFromG_decompositionP registry ht hd hcs _ hc with h | h
      · exact (h.of_unmarked hu).holds hk hr hp hmark hn ih
      · exact hprem h ih

/-- **The leaves of a plan the checker accepts have their normal-form conditions at heads where
the law holds or at the heads `H`**, where the seed has, over a carrier whose tables have their
laws and the law at the heads of their normal-form patterns, where the data's graph sources bring
conditions at such heads or at their goals' (`GraphSource.HeadsKept`), and where the data of the
plan's reductions pass the shape tests of the scope (`checkLeafPlan_reachedUnmarked`,
`ReachedUnmarked.holds`). -/
theorem checkLeafPlan_normalHeads {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept)
    (hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory) {H : List (Bool × Sig.FunSym)}
    {ctx₀ : Ctx Sig} {p : LeafPlan Sig} {leaves : List (Ctx Sig)}
    (hd : p.dataPasses ShapeTest.scope = true) (h : checkLeafPlan registry D ctx₀ p = some leaves)
    (h₀ : (normalHeadsInv registry.theory H).Holds ctx₀) :
    ∀ l ∈ leaves, (normalHeadsInv registry.theory H).Holds l := fun l hl =>
  (checkLeafPlan_reachedUnmarked hd h l hl).holds ht (normalHeads_keeps registry hT hsrc H)
    (normalHeads_rewrites registry H) (normalHeads_replaces registry hT H)
    (normalHeads_respells registry.theory H)
    (fun hg _ => .inl (GTheory.TableHeadsKept.renamingKeeps hT hg))
    (fun h hc => h.normalHeads hsrc hc) h₀

/-! ## The entries of a source table -/

/-- **A formula is no normal-form condition.** -/
theorem cat_formula_ne_normal (φ : NNFFormula Sig) : (Constraint.formula φ).cat ≠ .normal := by
  intro h
  rcases cat_formula φ with h' | h' | h' | h' <;> rw [h'] at h <;> cases h

/-- **What a formula adds to a case is no normal-form condition** (`openAtoms`): atoms and sort
conditions. -/
theorem openAtoms_cat :
    ∀ (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) (φ : NNFFormula Sig)
      (next : Supply), ∀ d ∈ (openAtoms σ ρ φ next).2, d.cat ≠ .normal
  | σ, ρ, .atom true a, next, d, hd => by
      simp only [openAtoms, List.mem_singleton] at hd
      subst hd
      exact cat_formula_ne_normal _
  | σ, ρ, .and l r, next, d, hd => by
      simp only [openAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · exact openAtoms_cat σ ρ l next d hd
      · exact openAtoms_cat σ ρ r _ d hd
  | σ, ρ, .exM s x body, next, d, hd => by
      simp only [openAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · cases s <;> simp only [sortConditions, List.mem_singleton, List.not_mem_nil] at hd <;>
          subst hd <;> simp [Constraint.cat]
      · exact openAtoms_cat _ ρ body _ d hd
  | σ, ρ, .exT i body, next, d, hd => openAtoms_cat σ _ body _ d hd
  | _, _, .tt, _, d, hd | _, _, .ff, _, d, hd | _, _, .atom false _, _, d, hd
  | _, _, .or _ _, _, d, hd | _, _, .allM _ _ _, _, d, hd
  | _, _, .allT _ _, _, d, hd => by simp [openAtoms] at hd

/-- **What a formula of a leaf adds to its case is no normal-form condition** (`caseAtoms`). -/
theorem caseAtoms_cat (has opened : NNFFormula Sig → Bool) :
    ∀ (φ : NNFFormula Sig) (next : Supply), ∀ d ∈ (caseAtoms has opened φ next).2,
      d.cat ≠ .normal
  | .atom true a, next, d, hd => by
      simp only [caseAtoms, List.mem_singleton] at hd
      subst hd
      exact cat_formula_ne_normal _
  | .and l r, next, d, hd => by
      simp only [caseAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · split at hd
        · simp at hd
        · exact caseAtoms_cat has opened l next d hd
      · split at hd
        · simp at hd
        · exact caseAtoms_cat has opened r _ d hd
  | .exM s x body, next, d, hd => by
      simp only [caseAtoms] at hd
      split at hd
      · simp at hd
      · exact openAtoms_cat _ id _ next d hd
  | .exT i body, next, d, hd => by
      simp only [caseAtoms] at hd
      split at hd
      · simp at hd
      · exact openAtoms_cat _ id _ next d hd
  | .tt, _, d, hd | .ff, _, d, hd | .atom false _, _, d, hd | .or _ _, _, d, hd
  | .allM _ _ _, _, d, hd | .allT _ _, _, d, hd => by simp [caseAtoms] at hd

/-- **What the formulas of a leaf add to its case is no normal-form condition** (`leafAtoms`). -/
theorem leafAtoms_cat (has opened : NNFFormula Sig → Bool) :
    ∀ (leaf : Ctx Sig) (next : Supply), ∀ d ∈ (leafAtoms has opened leaf next).2,
      d.cat ≠ .normal
  | [], _, d, hd => by simp [leafAtoms] at hd
  | c :: cs, next, d, hd => by
      simp only [leafAtoms, List.mem_append] at hd
      rcases hd with hd | hd
      · split at hd
        · simp at hd
        · exact caseAtoms_cat has opened _ next d hd
        · simp at hd
      · exact leafAtoms_cat has opened cs _ d hd

/-- **What the formulas of a leaf add to its case is at a head where the law holds**
(`leafAtoms`): no normal-form condition (`leafAtoms_cat`). -/
theorem leafAtoms_headKept (T : GTheory Sig) (has opened : NNFFormula Sig → Bool)
    (leaf : Ctx Sig) (next : Supply) : ∀ d ∈ (leafAtoms has opened leaf next).2, d.HeadKept T :=
  fun d hd => Constraint.headKept_of_cat (leafAtoms_cat has opened leaf next d hd)

/-- **A case of an entry is at heads where the law holds or at the heads `H` where its leaf is**:
without seeds the case is the leaf; with seeds it keeps some of the leaf's constraints, and adds
atoms and sort conditions in front (`SourceEntry.unseed`, `leafAtoms_headKept`). -/
theorem SourceEntry.unseed_headKeptOr {T : GTheory Sig} {H : List (Bool × Sig.FunSym)}
    {e : SourceEntry Sig} {leaf : Ctx Sig} (h : ∀ c ∈ leaf, c.HeadKeptOr T H) :
    ∀ c ∈ e.unseed leaf, c.HeadKeptOr T H := by
  unfold SourceEntry.unseed
  split
  · exact h
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact .inl (leafAtoms_headKept T _ _ leaf _ c hc)
    · exact h c (List.mem_filter.mp hc).1

/-- **A case of an entry is one of the leaves the plan checker returns for it, without the
seeds** (`SourceEntry.unseed`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.SourceEntry.exists_leafCtxs_of_mem_cases
    {e : SourceEntry Sig} {leaf : Ctx Sig} (h : leaf ∈ e.cases) :
    ∃ raw ∈ e.leafCtxs, leaf = e.unseed raw := by
  obtain ⟨⟨l, b⟩, hl, hlb⟩ := List.mem_filterMap.mp h
  cases b
  · cases hlb
    exact ⟨l, List.mem_map.mpr ⟨_, hl, rfl⟩, rfl⟩
  · cases hlb

/-- **An entry whose leaves are at heads where the law holds or at its goal's heads brings
conditions at such heads only**, as a graph source (`SourceEntry.toGraphSource`), an action
source or a premise source (`SourceEntry.unseed_headKeptOr`). -/
theorem SourceEntry.headsKept_of_leaves {T : GTheory Sig} {e : SourceEntry Sig}
    (h : ∀ l ∈ e.leafCtxs, ∀ c ∈ l, c.HeadKeptOr T e.goal.normalHeads) (premise : Option Nat) :
    (e.toGraphSource premise).HeadsKept T := by
  intro u ctx cs hcs leaf hleaf c hc
  simp only [SourceEntry.toGraphSource] at hcs
  split at hcs
  · cases hcs
    obtain ⟨raw, hraw, rfl⟩ := SourceEntry.exists_leafCtxs_of_mem_cases hleaf
    exact SourceEntry.unseed_headKeptOr (h raw hraw) c hc
  · cases hcs

/-- **The cases of an entry of a source table are at heads where the carrier keeps a normal
application under renaming, or at the heads of its goal's normal-form conditions**, as a graph
source (`GraphSource.HeadsKept`), from its certificate: the plan checker returns its leaves for its
plan from its start (`SourceEntry.CheckedOn.checks`), whose reductions' data pass the shape tests
of the scope, and whose normal-form conditions are written as the checker writes them
(`Constraint.normalShapedB`), with data whose graph sources keep the law so (none, for a table the
frontend computes).  Its leaves are reached without marking a construction node
(`checkLeafPlan_reachedUnmarked`), and every other reduction keeps the conditions at such heads,
over a carrier whose tables have their laws and the law at the heads of their normal-form
patterns (`checkLeafPlan_normalHeads`).  One proof for every entry of every table, decided of no
table. -/
theorem SourceEntry.headsKept_of_checks {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} (ht : TableLaws registry) (hT : registry.theory.TableHeadsKept)
    (hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory) {e : SourceEntry Sig}
    (hchk : checkLeafPlan registry D e.start e.plan = some e.leafCtxs)
    (hd : e.plan.dataPasses ShapeTest.scope = true)
    (hstart : ∀ c ∈ e.start, c.normalShapedB registry.theory = true) (premise : Option Nat) :
    (e.toGraphSource premise).HeadsKept registry.theory := by
  refine SourceEntry.headsKept_of_leaves (fun l hl => checkLeafPlan_normalHeads ht hT hsrc hd
    hchk (fun c hc => ?_) l hl) premise
  rcases List.mem_append.mp hc with hc' | hc'
  · obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hc'
    exact .inl trivial
  · exact Constraint.headKeptOr_of_normalShapedB hc' (hstart c hc)

end Tamalean.Metatheory.Refutation.Search
