module

public import Tamalean.Metatheory.Search.NormalHeads
public import Tamalean.Metatheory.Search.PremiseSources

/-!
# Where the normal-form conditions of a leaf the search reaches come from, by head

A normal-form condition (`Constraint.irreducible`, `Constraint.irreducibleAC`) of a leaf the
search reaches has one of four origins (`NormalHeads.lean`): a split by variants, which writes
`irreducible` at an instance of a normal-form pattern of a case of one of the carrier's tables; the
insertion of a construction node by `solveAction` or `solvePremise`, which writes it at the node's
conclusion where its symbol heads such a pattern; a case of a graph source, which brings the
conditions of its leaf, renamed; and the marking of a construction node, which the search takes
only in a plan that closes the leaf.  This module keeps track of the kind and the head of every
such condition (`Constraint.normalHead?`) along the search's moves.

* **A split** and **the insertion of a construction node** write `irreducible` at the head of a
  table's normal-form pattern (`TableKindHead`): Diffie–Hellman's `exp`, a ground equation's
  `verify`.  Never a condition up to the arrangement of AC factors.
* **A graph source** brings a condition at a head of its goal's own conditions, which the using
  context has already (`GraphSource.normalHead_found`), at a head a split writes, or at a head of
  its own (`GraphSource.BringsHead`).

So every normal-form condition of a leaf the search reaches is at a head a split writes, or at one
a graph source of the data brings of its own (`SearchReachable.normalOrigins`, the invariant
`normalOriginInv`).  The entries of a source table and of a table of premise goals bring none of
their own (`SourceEntry.not_bringsHead_of_checks`, `PremiseTableScope.not_bringsHead`): their
leaves are the plan checker's, without graph sources, from a start whose conditions are at the
goal's heads, along reductions that mark no construction node.  So where the data's graph sources
are such entries, as the frontend registers a model's tables, every normal-form condition of a
leaf is `irreducible` at the head of a table's normal-form pattern: no condition up to the
arrangement of AC factors, and none at a symbol without a table where every such head has one.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Heads and origins -/

/-- **The symbol is the head of a normal-form pattern of a case of one of the carrier's tables**:
Diffie–Hellman's `exp`, whose cases say that `exp(?0, ?1)` is irreducible, and a ground equation's
head, whose table has the bare application for its normal-form pattern. -/
def _root_.Tamalean.Engine.GTheory.TableNormalHead (T : GTheory Sig) (f : Sig.FunSym) : Prop :=
  ∃ V ∈ T.variants, ∃ c ∈ V.cases, ∃ qs, GTermPattern.func f qs ∈ c.normal

/-- **A symbol the search's test finds at the head of a normal-form pattern of a table is one**
(`GTheory.tableNormalHeadB`). -/
theorem tableNormalHead_of_B {T : GTheory Sig} {f : Sig.FunSym} (h : T.tableNormalHeadB f = true) :
    T.TableNormalHead f := by
  unfold GTheory.tableNormalHeadB at h
  simp only [List.any_eq_true] at h
  obtain ⟨V, hV, c, hc, p, hp, hpf⟩ := h
  cases p with
  | func g qs =>
      simp only [decide_eq_true_eq] at hpf
      subst hpf
      exact ⟨V, hV, c, hc, qs, hp⟩
  | _ => simp at hpf

/-- **A kind and a head at which a split by variants writes a normal-form condition**:
`irreducible`, never up to the arrangement of AC factors, at the head of a normal-form pattern of a
table (`GTheory.TableNormalHead`). -/
def TableKindHead (T : GTheory Sig) (h : Bool × Sig.FunSym) : Prop :=
  h.1 = false ∧ T.TableNormalHead h.2

/-- **A graph source brings a normal-form condition of its own at the kind and head `h`**: a
constraint of a leaf of one of its cases is at `h` (`Constraint.normalHead?`), which is neither the
head of one of its goal's own conditions, which a use finds in the using context
(`GraphSource.normalHead_found`), nor one at which a split by variants writes a condition
(`TableKindHead`). -/
def _root_.Tamalean.Engine.Refutation.Checker.GraphSource.BringsHead (T : GTheory Sig)
    (g : GraphSource Sig) (h : Bool × Sig.FunSym) : Prop :=
  ∃ u ctx cs, g.cases u ctx = some cs ∧ ∃ leaf ∈ cs, ∃ c ∈ leaf, c.normalHead? = some h ∧
    h ∉ g.goal.normalHeads ∧ ¬ TableKindHead T h

/-- **Where a normal-form condition at the kind and head `h` comes from**: a split by variants
(`TableKindHead`), a graph source of `sources` that brings it of its own
(`GraphSource.BringsHead`), or one of the heads `H` of the start. -/
def NormalOrigin (T : GTheory Sig) (sources : List (GraphSource Sig))
    (H : List (Bool × Sig.FunSym)) (h : Bool × Sig.FunSym) : Prop :=
  TableKindHead T h ∨ (∃ g ∈ sources, g.BringsHead T h) ∨ h ∈ H

/-- **A normal-form condition on an application whose kind and head satisfy `A`**: with `false`
for `irreducible`, with `true` for `irreducibleAC`.  A normal-form condition on a name or a
metavariable is none; every other constraint is one. -/
def _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn
    (A : Bool × Sig.FunSym → Prop) : Constraint Sig → Prop
  | .irreducible (.func f _) => A (false, f)
  | .irreducibleAC (.func f _) => A (true, f)
  | .irreducible _ | .irreducibleAC _ => False
  | _ => True

/-- A constraint that is no normal-form condition is one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.of_cat
    {A : Bool × Sig.FunSym → Prop} {c : Constraint Sig}
    (h : c.cat ≠ .normal) : c.OriginIn A := by
  cases c with
  | irreducible p => exact absurd rfl h
  | irreducibleAC p => exact absurd rfl h
  | _ => trivial

/-- A constraint at a kind and head that satisfies `A` is one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.of_normalHead?
    {A : Bool × Sig.FunSym → Prop} {c : Constraint Sig}
    {h : Bool × Sig.FunSym} (hc : c.normalHead? = some h) (hA : A h) : c.OriginIn A := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          simp only [Constraint.normalHead?, Option.some.injEq] at hc
          subst hc
          exact hA
      | _ => simp [Constraint.normalHead?] at hc
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          simp only [Constraint.normalHead?, Option.some.injEq] at hc
          subst hc
          exact hA
      | _ => simp [Constraint.normalHead?] at hc
  | _ => simp [Constraint.normalHead?] at hc

/-- **The kind and head of such a constraint satisfy `A`.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.normalHead
    {A : Bool × Sig.FunSym → Prop} {c : Constraint Sig}
    (hc : c.OriginIn A) {h : Bool × Sig.FunSym} (hh : c.normalHead? = some h) : A h := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          simp only [Constraint.normalHead?, Option.some.injEq] at hh
          subst hh
          exact hc
      | _ => simp [Constraint.normalHead?] at hh
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          simp only [Constraint.normalHead?, Option.some.injEq] at hh
          subst hh
          exact hc
      | _ => simp [Constraint.normalHead?] at hh
  | _ => simp [Constraint.normalHead?] at hh

/-- **A normal-form condition among such constraints is on an application.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.applied
    {A : Bool × Sig.FunSym → Prop} {c : Constraint Sig}
    (hc : c.OriginIn A) (hn : c.cat = .normal) : ∃ h, c.normalHead? = some h ∧ A h := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps => exact ⟨_, rfl, hc⟩
      | _ => exact hc.elim
  | irreducibleAC p =>
      cases p with
      | func f ps => exact ⟨_, rfl, hc⟩
      | _ => exact hc.elim
  | formula φ => exact absurd hn (cat_formula_ne_normal φ)
  | _ => simp [Constraint.cat] at hn

/-- A weaker test keeps a constraint one. -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.mono
    {A B : Bool × Sig.FunSym → Prop} {c : Constraint Sig}
    (hc : c.OriginIn A) (hAB : ∀ h, A h → B h) : c.OriginIn B := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps => exact hAB _ hc
      | _ => exact hc.elim
  | irreducibleAC p =>
      cases p with
      | func f ps => exact hAB _ hc
      | _ => exact hc.elim
  | _ => trivial

/-- **A constraint at a head where the law holds, or at one of the heads `H`, is no normal-form
condition or one on an application** (`Constraint.HeadKeptOr`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.HeadKeptOr.cat_or_head
    {T : GTheory Sig} {H : List (Bool × Sig.FunSym)}
    {c : Constraint Sig} (hc : c.HeadKeptOr T H) :
    c.cat ≠ .normal ∨ ∃ h, c.normalHead? = some h := by
  rcases hc with hc | ⟨h, -, hh⟩
  · cases c with
    | irreducible p =>
        cases p with
        | func f ps => exact .inr ⟨_, rfl⟩
        | _ => exact hc.elim
    | irreducibleAC p =>
        cases p with
        | func f ps => exact .inr ⟨_, rfl⟩
        | _ => exact hc.elim
    | formula φ => exact .inl (cat_formula_ne_normal φ)
    | _ => exact .inl (by simp [Constraint.cat])
  · exact .inr ⟨h, hh⟩

/-- **A renaming keeps the kind and head of a normal-form condition on an application.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.rename
    {A : Bool × Sig.FunSym → Prop}
    (σ : TermMetaId → Sig.GTermPattern) (ρ : TimeMetaId → TimeMetaId) {c : Constraint Sig}
    (h : c.OriginIn A) : (c.rename σ ρ).OriginIn A := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          simp only [Constraint.rename, GTermPattern.subst_func]
          exact h
      | _ => exact h.elim
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          simp only [Constraint.rename, GTermPattern.subst_func]
          exact h
      | _ => exact h.elim
  | _ => trivial

/-- **The substitution of a definition keeps the kind and head of a normal-form condition on an
application.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.substitute
    {A : Bool × Sig.FunSym → Prop} {T : GTheory Sig}
    (x : TermMetaId) (t : Sig.GTermPattern) {c : Constraint Sig} (h : c.OriginIn A) :
    (c.substitute T x t).OriginIn A := by
  cases c with
  | irreducible p =>
      cases p with
      | func f ps =>
          simp only [Constraint.substitute]
          split
          · simp only [GTermPattern.subst_func]
            exact h
          · exact h
      | _ => exact h.elim
  | irreducibleAC p =>
      cases p with
      | func f ps =>
          simp only [Constraint.substitute]
          split
          · simp only [GTermPattern.subst_func]
            exact h
          · exact h
      | _ => exact h.elim
  | _ => trivial

/-- **The normal form leaves a normal-form condition as it is.** -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.OriginIn.toNormal
    {A : Bool × Sig.FunSym → Prop} {T : GTheory Sig}
    {c : Constraint Sig} (h : c.OriginIn A) : (c.toNormal T).OriginIn A := by
  unfold Constraint.toNormal
  split
  · exact h
  · cases c <;> exact h

/-- **A condition a table's case writes is at the head of the table's normal-form pattern**, over
a carrier whose tables' normal-form patterns are applications (`TablesNormalApplied`). -/
theorem _root_.Tamalean.Engine.Refutation.Checker.Constraint.FromTable.originIn
    {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (hn : TablesNormalApplied registry) {A : Bool × Sig.FunSym → Prop}
    (hA : ∀ h, TableKindHead registry.theory h → A h) {c : Constraint Sig}
    (h : c.FromTable registry.theory) : c.OriginIn A := by
  cases c with
  | irreducible q =>
      obtain ⟨V, hV, c, hc, p, hp, θ, rfl⟩ := h
      have happ := hn V hV c hc p hp
      cases p with
      | func f ps =>
          simp only [GTermPattern.subst_func]
          exact hA _ ⟨rfl, V, hV, c, hc, ps, hp⟩
      | _ => simp [appliedNormalB] at happ
  | irreducibleAC q => exact h.elim
  | _ => trivial

/-! ## The invariant -/

/-- **The invariant**: every normal-form condition is on an application, at a kind and head that a
split by variants writes, that a graph source of `sources` brings of its own, or that is one of the
heads `H` (`NormalOrigin`).  Along the search the heads are none; along the plan of a source
table's entry they are the heads of the entry's goal. -/
def normalOriginInv (T : GTheory Sig) (sources : List (GraphSource Sig))
    (H : List (Bool × Sig.FunSym)) : LocalInv Sig where
  Good _ c := c.OriginIn (NormalOrigin T sources H)
  mono h _ := h
  cats k := k == .normal
  off {_ c} h := Constraint.OriginIn.of_cat (by intro hc; simp [hc] at h)

/-- **A case's constraint, renamed into the using context, is at an origin**, where the source is
one of the data's, applies there, and brings its conditions at heads where the law holds or at its
goal's (`GraphSource.HeadsKept`), and where the using context keeps the invariant: a condition at a
head of the goal is at the head of a condition of the context (`GraphSource.normalHead_found`); one
at a head a split writes is at an origin; any other the source brings of its own. -/
theorem GraphSource.originIn_at_use {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} {H : List (Bool × Sig.FunSym)} {g : GraphSource Sig}
    (hg : g ∈ sources) {ctx : Ctx Sig} {u : EntryUse Sig}
    (hgoal : g.goalAt registry ctx u = true)
    (hctx : (normalOriginInv registry.theory sources H).Holds ctx) {u' : EntryUse Sig}
    {ctx' : Ctx Sig} {cs : List (Ctx Sig)} (hcs : g.cases u' ctx' = some cs) {leaf : Ctx Sig}
    (hleaf : leaf ∈ cs) {d : Constraint Sig} (hd : d ∈ leaf)
    (hk : d.HeadKeptOr registry.theory g.goal.normalHeads) (σ : TermMetaId → Sig.GTermPattern)
    (ρ : TimeMetaId → TimeMetaId) :
    (d.rename σ ρ).OriginIn (NormalOrigin registry.theory sources H) := by
  refine Constraint.OriginIn.rename σ ρ ?_
  rcases Constraint.HeadKeptOr.cat_or_head hk with hn | ⟨h, hh⟩
  · exact .of_cat hn
  refine .of_normalHead? hh ?_
  by_cases hgh : h ∈ g.goal.normalHeads
  · obtain ⟨d₀, hd₀, hd₀h⟩ := List.mem_filterMap.mp hgh
    obtain ⟨d', hd', hd'h⟩ := GraphSource.normalHead_found hgoal hd₀ hd₀h
    exact (hctx d' hd').normalHead hd'h
  by_cases ht : TableKindHead registry.theory h
  · exact .inl ht
  · exact .inr (.inl ⟨g, hg, u', ctx', cs, hcs, leaf, hleaf, d, hd, hh, hgh, ht⟩)

/-- **Every piece keeps the invariant**, over a carrier whose tables' normal-form patterns are
applications, where the graph sources bring their conditions at heads where the law holds or at
their goals' heads: a variant's case writes its condition at a table's normal-form pattern, a case
of a graph source renames a leaf (`GraphSource.originIn_at_use`), and no other piece writes a
normal-form condition. -/
theorem normalOrigins_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (hn : TablesNormalApplied registry) {sources : List (GraphSource Sig)}
    (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory) (H : List (Bool × Sig.FunSym)) :
    ∀ p : Piece Sig, p.Keeps registry sources (normalOriginInv registry.theory sources H) := by
  intro p
  cases p
  case normal c =>
    intro _ _ _ hf _ _ _ d hd
    simp only [Piece.denote, List.mem_singleton] at hd
    subst hd
    cases hf with
    | variant hsplit hc hp =>
        exact Constraint.FromTable.originIn hn (fun _ h => .inl h)
          ⟨_, List.mem_of_find?_eq_some hsplit.2.2.2, _, hc, _, hp, _, rfl⟩
  case imported g n u leaf =>
    intro next ctx _ hf hctx _ _ d hd
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    exact GraphSource.originIn_at_use hg happ.1.1 hctx hcs hleaf hd₀
      (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀) _ _
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-- **The substitution keeps the invariant**: it keeps an application's head, and what it puts in
front is an equation. -/
theorem normalOrigins_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (sources : List (GraphSource Sig))
    (H : List (Bool × Sig.FunSym)) :
    (normalOriginInv (Sig := Sig) registry.theory sources H).Rewrites registry where
  substitute hf h := by
    refine (normalOriginInv _ sources H).holds_append (fun c hc => ?_) fun d hd => ?_
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      exact Constraint.OriginIn.substitute _ _ (h c₀ hc₀)
    · rcases hf.2 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hd
      · rw [List.mem_singleton.mp hd]
        exact trivial
  renameSlot _ h := LocalInv.holds_map_slots
    (LocalInv.keptBySlots_of_normal (fun k hk => by simpa [normalOriginInv] using hk) id) _ _ h
  drop _ h := LocalInv.drop_of_const (fun h => h) h
  dropSlot _ h := LocalInv.dropSlot_of_const (fun h => h) h

/-- **Every replacement keeps the invariant**: the conditions it adds are a table's case's
(`ReplaceFits.tabled`). -/
theorem normalOrigins_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (hn : TablesNormalApplied registry)
    (sources : List (GraphSource Sig)) (H : List (Bool × Sig.FunSym)) :
    (normalOriginInv (Sig := Sig) registry.theory sources H).Replaces registry :=
  ⟨fun hf h c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact Constraint.FromTable.originIn hn (fun _ h => .inl h) (hf.tabled c hc)
    · exact h c (List.mem_filter.mp hc).1⟩

/-- **Respelled, the invariant holds**: the normal form leaves a normal-form condition as it is. -/
theorem normalOrigins_respells (T : GTheory Sig) (sources : List (GraphSource Sig))
    (H : List (Bool × Sig.FunSym)) :
    (normalOriginInv (Sig := Sig) T sources H).Respells T :=
  ⟨fun hC h c' hc' => by
    obtain ⟨c, hc, he⟩ := hC.bwd c' hc'
    rcases he with he | he <;> rw [he]
    · exact h c hc
    · exact Constraint.OriginIn.toNormal (h c hc)⟩

/-- **A case of a premise source keeps the invariant**: it renames a leaf of the source in front of
the context (`GraphSource.caseAt`), and the renaming and the normal form keep the heads. -/
theorem PremiseImported.normalOrigins {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hsrc : ∀ g ∈ sources, g.HeadsKept registry.theory)
    {H : List (Bool × Sig.FunSym)} {next : Supply} {ctx : Ctx Sig} {c : Supply × Ctx Sig}
    (h : PremiseImported registry sources next ctx c)
    (hctx : (normalOriginInv registry.theory sources H).Holds ctx) :
    (normalOriginInv registry.theory sources H).Holds c.2 := by
  obtain ⟨g, hg, n, t, l, u, cs, leaf, -, -, hcs, hleaf, happ, rfl⟩ := h
  simp only [GraphSource.caseAt]
  refine (normalOrigins_respells registry.theory sources H).respell
    (Respelled.case _ next _ ctx) ((normalOriginInv _ sources H).holds_append hctx fun d hd => ?_)
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hd).1
  simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
  exact GraphSource.originIn_at_use hg happ.1.1 hctx hcs hleaf hd₀
    (hsrc g hg _ _ cs hcs leaf hleaf d₀ hd₀) _ _

/-- A seed without normal-form conditions keeps the invariant. -/
theorem normalOriginInv_of_noNormalForm {T : GTheory Sig} {sources : List (GraphSource Sig)}
    {H : List (Bool × Sig.FunSym)} {ctx : Ctx Sig} (h : NoNormalFormCondition ctx) :
    (normalOriginInv T sources H).Holds ctx := fun c hc => by
  cases c with
  | irreducible p => exact absurd hc (h p).1
  | irreducibleAC p => exact absurd hc (h p).2
  | _ => trivial

/-! ## Along the search's moves -/

end Tamalean.Metatheory.Refutation.Search

namespace Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **Every normal-form condition of a leaf the search reaches is at a head a split by variants
writes, or at one a graph source of the data brings of its own** (`NormalOrigin`), from a seed
without normal-form conditions, over a carrier whose tables have their laws, where the graph
sources bring their conditions at heads where the law holds or at their goals' heads
(`GraphSource.HeadsKept`, which the scope asks of every source) and the search's moves supply no
name with a prime. -/
theorem SearchReachable.normalOrigins {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx₀ : Ctx Sig} (ht : TableLaws registry)
    (hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory)
    (hs : SearchNamesUnprimed registry D ctx₀) (h₀ : NoNormalFormCondition ctx₀)
    {l : OpenLeaf Sig} (hl : SearchReachable registry D ctx₀ l) :
    (normalOriginInv registry.theory D.graphSources []).Holds l.ctx :=
  SearchReachable.holds ht (normalOrigins_keeps registry ht.normalApplied hsrc [])
    (normalOrigins_rewrites registry _ []) (normalOrigins_replaces registry ht.normalApplied _ [])
    (normalOrigins_respells registry.theory _ []) (fun hg _ => .inl ⟨rfl, tableNormalHead_of_B hg⟩)
    (fun h hc => h.normalOrigins hsrc hc) hs
    (normalOriginInv_of_noNormalForm h₀) hl

end Tamalean.Engine.Refutation.Search

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The entries of a source table and of a table of premise goals -/

/-- **The leaves of a plan the checker accepts without graph sources have their normal-form
conditions at heads a split writes, or at the heads `H`**, where the seed has them there and the
data of the plan's reductions pass the shape tests of the scope: the leaves are reached without
marking a construction node (`checkLeafPlan_reachedUnmarked`), and every other reduction keeps the
invariant (`ReachedUnmarked.holds`). -/
theorem checkLeafPlan_normalOrigins {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry]
    {D : CriteriaData Sig} (ht : TableLaws registry) (hS : D.graphSources = [])
    {H : List (Bool × Sig.FunSym)} {ctx₀ : Ctx Sig} {p : LeafPlan Sig} {leaves : List (Ctx Sig)}
    (hd : p.dataPasses ShapeTest.scope = true) (h : checkLeafPlan registry D ctx₀ p = some leaves)
    (h₀ : ∀ c ∈ ctx₀, c.OriginIn fun k => TableKindHead registry.theory k ∨ k ∈ H) :
    ∀ l ∈ leaves, ∀ c ∈ l, c.OriginIn fun k => TableKindHead registry.theory k ∨ k ∈ H := by
  intro l hl c hc
  have hsrc : ∀ g ∈ D.graphSources, g.HeadsKept registry.theory := fun g hg => by
    rw [hS] at hg
    nomatch hg
  have hholds := (checkLeafPlan_reachedUnmarked hd h l hl).holds ht
    (normalOrigins_keeps registry ht.normalApplied hsrc H)
    (normalOrigins_rewrites registry _ H) (normalOrigins_replaces registry ht.normalApplied _ H)
    (normalOrigins_respells registry.theory _ H) (fun hg _ => .inl ⟨rfl, tableNormalHead_of_B hg⟩)
    (fun h hc => h.normalOrigins hsrc hc)
    (fun c hc => (h₀ c hc).mono fun k hk => hk.elim .inl fun hk => .inr (.inr hk))
  refine (hholds c hc).mono fun k hk => ?_
  rcases hk with hk | ⟨g, hg, -⟩ | hk
  · exact .inl hk
  · rw [hS] at hg
    nomatch hg
  · exact .inr hk

/-- **An entry whose leaves have their conditions at heads a split writes, or at its goal's,
brings none of its own**, as a graph source (`SourceEntry.toGraphSource`): a case is a leaf without
the seeds, with atoms and sort conditions in front (`SourceEntry.unseed`). -/
theorem SourceEntry.not_bringsHead_of_leaves {T : GTheory Sig} {e : SourceEntry Sig}
    (h : ∀ l ∈ e.leafCtxs, ∀ c ∈ l, c.OriginIn fun k => TableKindHead T k ∨ k ∈ e.goal.normalHeads)
    (premise : Option Nat) (k : Bool × Sig.FunSym)
    : ¬ (e.toGraphSource premise).BringsHead T k := by
  rintro ⟨u, ctx, cs, hcs, leaf, hleaf, c, hc, hck, hgoal, htab⟩
  simp only [SourceEntry.toGraphSource] at hcs hgoal
  split at hcs
  · cases hcs
    obtain ⟨raw, hraw, rfl⟩ := SourceEntry.exists_leafCtxs_of_mem_cases hleaf
    have hraw' : c ∈ raw := by
      unfold SourceEntry.unseed at hc
      split at hc
      · exact hc
      · rcases List.mem_append.mp hc with hc | hc
        · have := leafAtoms_cat _ _ raw _ c hc
          cases c with
          | irreducible p => exact absurd rfl this
          | irreducibleAC p => exact absurd rfl this
          | _ => simp [Constraint.normalHead?] at hck
        · exact (List.mem_filter.mp hc).1
    rcases (h raw hraw c hraw').normalHead hck with hk | hk
    · exact htab hk
    · exact hgoal hk
  · cases hcs

/-- **The entries of a source table checked without graph sources bring no normal-form condition
of their own** (`GraphSource.BringsHead`), from their certificate: the plan checker returns the
entry's leaves for its plan from its start, the seeds' formulas in front of the goal, whose
normal-form conditions are written as the checker writes them (`Constraint.normalShapedB`), so at
the goal's heads (`checkLeafPlan_normalOrigins`). -/
theorem SourceEntry.not_bringsHead_of_checks {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} (ht : TableLaws registry)
    (hS : D.graphSources = []) {e : SourceEntry Sig}
    (hchk : checkLeafPlan registry D e.start e.plan = some e.leafCtxs)
    (hd : e.plan.dataPasses ShapeTest.scope = true)
    (hstart : ∀ c ∈ e.start, c.normalShapedB registry.theory = true) (premise : Option Nat)
    (k : Bool × Sig.FunSym) : ¬ (e.toGraphSource premise).BringsHead registry.theory k := by
  refine SourceEntry.not_bringsHead_of_leaves
    (checkLeafPlan_normalOrigins ht hS hd hchk fun c hc => ?_) premise k
  rcases List.mem_append.mp hc with hc' | hc'
  · obtain ⟨φ, -, rfl⟩ := List.mem_map.mp hc'
    exact .of_cat (cat_formula_ne_normal _)
  · rcases (Constraint.headKeptOr_of_normalShapedB (T := registry.theory) hc'
      (hstart c hc)).cat_or_head with hn | ⟨k', hk'⟩
    · exact .of_cat hn
    · exact .of_normalHead? hk' (.inr (List.mem_filterMap.mpr ⟨c, hc', hk'⟩))

/-- **The entries of a table of premise goals of the scope bring no normal-form condition of
their own** (`GraphSource.BringsHead`): each entry's leaves, with the goal's body behind them, are
the plan checker's from the goal with its body, without graph sources, a start without
normal-form conditions (`checkLeafPlan_normalOrigins`). -/
theorem PremiseTableScope.not_bringsHead {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {table : List (SourceEntry Sig)} (hp : PremiseTableScope registry D table)
    (ht : TableLaws registry) {e : SourceEntry Sig} (he : e ∈ table) (premise : Option Nat)
    (k : Bool × Sig.FunSym) : ¬ (e.toGraphSource premise).BringsHead registry.theory k := by
  obtain ⟨-, -, -, hd, -, hchk, s, lr, hgoal, -, -, -⟩ :=
    SourceEntry.premiseScopeB_spec (hp.entries e he)
  have hrest : e.premiseBody = premiseRest (Node.ofSubst lr .metaVar) s := by
    simp [SourceEntry.premiseBody, hgoal]
  refine SourceEntry.not_bringsHead_of_leaves (fun l hl c hc => ?_) premise k
  refine checkLeafPlan_normalOrigins (H := e.goal.normalHeads) ht hp.noSources hd hchk
    (fun c hc => ?_) (l ++ e.premiseBody) (List.mem_map_of_mem hl) c (List.mem_append_left _ hc)
  refine .of_cat ?_
  rw [hrest, hgoal] at hc
  simp only [premiseRest, List.mem_append, List.mem_singleton, List.mem_map] at hc
  rcases hc with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
    first | exact cat_formula_ne_normal _ | simp [Constraint.cat]

end Tamalean.Metatheory.Refutation.Search
