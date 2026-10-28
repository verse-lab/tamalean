import Tamalean.Core.Search.LooseOfStep
import Tamalean.Core.Search.OpeningMoves
import Tamalean.Core.Search.ProgressMoves

/-!
# The slots the search's instances bind

The search instantiates a universal in its saturation alone (`saturationMove?`), at the slots of
observations of the context and the free slots of the universal; the checker instantiates a
universal at any slot.  This module proves that every instance the search takes binds its
binders so (`InstanceBinds`, `SearchInstances.instanceOK_of_mem_rankedMoves`), and the lemmas on
the guards' matcher that proof needs, which `UniversalsHold.lean` and `SearchConcrete.lean`
read too.  `CoveredSlots.lean` reads it: the search keeps the slots of a seed's formulas
covered.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.SolvedForm

variable {Sig : GProtocolSignature}

/-- An equality of slots of a context's expansion is the context's: the expansion adds a node's
record, which has no formula, and the orderings of edges and chains. -/
theorem tEq_mem_of_mem_readCtx {ctx : Ctx Sig} {a b : TimeMetaId}
    (h : Constraint.formula (.atom true (.tEq a b)) ∈ readCtx ctx) :
    Constraint.formula (.atom true (.tEq a b)) ∈ ctx :=
  mem_of_mem_expand_atom (fun _ _ => nofun) h

namespace SearchInstances

/-- A binder of the bindings is bound to one of their slots. -/
theorem lookupSlot_of_key {ρ : List (TimeMetaId × TimeMetaId)} {i : TimeMetaId}
    (h : ∃ c ∈ ρ, c.1 = i) : ∃ c ∈ ρ, lookupSlot ρ i = c.2 := by
  unfold lookupSlot
  cases hf : ρ.find? (fun p => p.1 == i) with
  | some p => exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
  | none =>
      obtain ⟨c, hc, hci⟩ := h
      exact absurd (List.find?_eq_none.mp hf c hc) (by simp [hci])

/-- A guarded universal's slot binders are the time binders of its prefix. -/
theorem guardedOf_is {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    g.is = φ.peelAll.2.1 := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  rfl

theorem mem_freeTimeMetas_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TimeMetaId}, y ∈ d.freeTimeMetas → y ∈ φ.freeTimeMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      simp only [NNFFormula.freeTimeMetas, List.mem_append]
      exact hd.imp (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
        (fun hd => mem_freeTimeMetas_of_mem_disjuncts hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

/-- The prefix the check peels keeps the binders it is given. -/
theorem mem_peelAllAux_is : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId) (is : List TimeMetaId)
    {y : TimeMetaId}, y ∈ is → y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux]; exact mem_peelAllAux_is b _ _ (List.mem_cons_of_mem _ h)
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by simpa [NNFFormula.peelAllAux] using h

/-- **A free slot of the body the check peels is a free slot of the formula, or one of the time
binders it peels.** -/
theorem mem_freeTimeMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TimeMetaId}, y ∈ (φ.peelAllAux xs is).2.2.freeTimeMetas →
    y ∈ φ.freeTimeMetas ∨ y ∈ (φ.peelAllAux xs is).2.1
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      simpa [NNFFormula.freeTimeMetas] using mem_freeTimeMetas_peelAllAux b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      rcases mem_freeTimeMetas_peelAllAux b _ _ h with h | h
      · by_cases hyi : y = i
        · subst hyi
          exact .inr (mem_peelAllAux_is b _ _ List.mem_cons_self)
        · exact .inl (by simp [NNFFormula.freeTimeMetas, h, hyi])
      · exact .inr h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simp only [NNFFormula.peelAllAux] at h ⊢
      exact .inl h

end SearchInstances

theorem timeMetas_or (l r : NNFFormula Sig) :
    (NNFFormula.or l r).timeMetas = l.timeMetas ++ r.timeMetas := by
  simp [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas]


theorem mem_timeMetas_of_mem_disjuncts : ∀ {φ d : NNFFormula Sig}, d ∈ φ.disjuncts →
    ∀ {y : TimeMetaId}, y ∈ d.timeMetas → y ∈ φ.timeMetas
  | .or l r, d, hd, y, hy => by
      simp only [NNFFormula.disjuncts, List.mem_append] at hd
      rw [timeMetas_or, List.mem_append]
      exact hd.imp (fun hd => mem_timeMetas_of_mem_disjuncts hd hy)
        (fun hd => mem_timeMetas_of_mem_disjuncts hd hy)
  | .tt, d, hd, _, hy | .ff, d, hd, _, hy | .atom _ _, d, hd, _, hy | .and _ _, d, hd, _, hy
  | .allM _ _ _, d, hd, _, hy | .exM _ _ _, d, hd, _, hy | .allT _ _, d, hd, _, hy
  | .exT _ _, d, hd, _, hy => by
      simp only [NNFFormula.disjuncts, List.mem_singleton] at hd
      subst hd; exact hy

theorem mem_timeMetas_peelAllAux : ∀ (φ : NNFFormula Sig) (xs : List TermMetaId)
    (is : List TimeMetaId) {y : TimeMetaId}, y ∈ (φ.peelAllAux xs is).2.2.timeMetas →
    y ∈ φ.timeMetas
  | .allM .msg x b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h
      simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
        mem_timeMetas_peelAllAux b _ _ h
  | .allT i b, xs, is, y, h => by
      simp only [NNFFormula.peelAllAux] at h
      simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas] using
        mem_timeMetas_peelAllAux b _ _ h
  | .allM .fresh _ _, _, _, _, h | .allM .pub _ _, _, _, _, h | .tt, _, _, _, h
  | .ff, _, _, _, h | .atom _ _, _, _, _, h | .and _ _, _, _, _, h | .or _ _, _, _, _, h
  | .exM _ _ _, _, _, _, h | .exT _ _, _, _, _, h => by
      simpa [NNFFormula.peelAllAux] using h

theorem mem_freeTimeMetas_orList : ∀ {L : List (NNFFormula Sig)} {y : TimeMetaId},
    y ∈ (orList L).freeTimeMetas → ∃ d ∈ L, y ∈ d.freeTimeMetas
  | [], _, h => by simp [orList, NNFFormula.freeTimeMetas] at h
  | [d], _, h => ⟨d, List.mem_singleton_self _, h⟩
  | d :: e :: ds, y, h => by
      simp only [orList, NNFFormula.freeTimeMetas, List.mem_append] at h
      rcases h with h | h
      · exact ⟨d, List.mem_cons_self, h⟩
      · obtain ⟨d', hd', h⟩ := mem_freeTimeMetas_orList h
        exact ⟨d', List.mem_cons_of_mem _ hd', h⟩

/-- **A free slot of an instance is a free slot of the formula, or the slot it binds a time binder
of the formula to.** -/
theorem mem_freeTimeMetas_instantiateE (registry : GRuleRegistry Sig)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    {c : Ctx Sig} {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n c φ σb ρb = some ψ) {y : TimeMetaId}
    (hy : y ∈ ψ.freeTimeMetas) :
    y ∈ φ.freeTimeMetas ∨ ∃ i ∈ φ.peelAll.2.1, y = lookupSlot ρb i := by
  unfold instantiateE at h
  cases h
  obtain ⟨d', hd', hy⟩ := mem_freeTimeMetas_orList hy
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
  obtain ⟨a, ha, hay⟩ := NNFFormula.mem_freeTimeMetas_substApart _ _ d
    (mem_freeTimeMetas_canonTEqAll hy)
  have hab := SearchInstances.mem_freeTimeMetas_of_mem_disjuncts (List.mem_filter.mp hd).1 ha
  rcases SearchInstances.mem_freeTimeMetas_peelAllAux φ [] [] hab with ha' | ha'
  · by_cases his : a ∈ φ.peelAll.2.1
    · exact .inr ⟨a, his, by rw [← hay]; simp [instSlots, his]⟩
    · rw [← hay]
      simp only [instSlots, his, ite_false]
      exact .inl ha'
  · exact .inr ⟨a, ha', by rw [← hay]; simp [instSlots, NNFFormula.peelAll, ha']⟩

/-- **The binders an instance the search takes binds, and where**: every slot it binds a
binder to is a slot of an observation of the context, or a free slot of the formula; and the
formula has no time binder, or is a guarded universal (`guardedOf`) whose every action guard is at
a bound binder and every equation guard of two slots has its binders bound.  Every binder of a
guarded universal is in a guard (`SolvedForm.binders_of_guardedOf`), so the instance binds every
time binder (`instanceObs_of_binds`). -/
def InstanceBinds (ctx : Ctx Sig) (φ : NNFFormula Sig) (ρ : List (TimeMetaId × TimeMetaId)) :
    Prop :=
  (∀ e ∈ ρ, (∃ A, Constraint.observed A e.2 ∈ readCtx ctx) ∨ e.2 ∈ φ.freeTimeMetas) ∧
    (φ.peelAll.2.1 = [] ∨ ∃ g, guardedOf φ = some g ∧ (∀ q ∈ g.guards, ∃ e ∈ ρ, e.1 = q.2) ∧
      ∀ a ∈ g.eqs, ∀ u v, a = .tEq u v →
        (u ∉ g.is ∨ ∃ e ∈ ρ, e.1 = u) ∧ (v ∉ g.is ∨ ∃ e ∈ ρ, e.1 = v))

/-- **What the search reads of a move**: for an instance, the binders it binds, and where
(`InstanceBinds`); nothing for any other move. -/
def InstanceOK (ctx : Ctx Sig) : Reduction Sig → Prop
  | .instantiate φ _ ρ => InstanceBinds ctx φ ρ
  | _ => True

/-- **The search's instance binds every time binder of the universal**, to a slot of an
observation of the context or a free slot of the universal: every binder of a guarded universal
is in a guard (`SolvedForm.binders_of_guardedOf`), and the instance binds every guard's
(`InstanceBinds`). -/
theorem instanceObs_of_binds {ctx : Ctx Sig} {φ : NNFFormula Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} (h : InstanceBinds ctx φ ρ) :
    ∀ i ∈ φ.peelAll.2.1, (∃ A, Constraint.observed A (lookupSlot ρ i) ∈ readCtx ctx) ∨
      lookupSlot ρ i ∈ φ.freeTimeMetas := by
  intro i hi
  rcases h.2 with hnil | ⟨g, hg, hq, he⟩
  · rw [hnil] at hi; cases hi
  have hkey : ∃ c ∈ ρ, c.1 = i := by
    rw [← SearchInstances.guardedOf_is hg] at hi
    rcases (SolvedForm.binders_of_guardedOf hg).2.1 i hi with hgi | hei
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hgi
      exact hq q hq'
    · obtain ⟨a, ha, hia⟩ := List.mem_flatMap.mp hei
      cases a with
      | tEq u v =>
          simp only [SolvedForm.eqSlots, List.mem_cons, List.not_mem_nil, or_false] at hia
          obtain ⟨hu, hv⟩ := he _ ha u v rfl
          rcases hia with rfl | rfl
          · exact hu.resolve_left (not_not.mpr hi)
          · exact hv.resolve_left (not_not.mpr hi)
      | _ => simp [SolvedForm.eqSlots] at hia
  obtain ⟨c, hc, hci⟩ := SearchInstances.lookupSlot_of_key hkey
  rw [hci]
  exact h.1 c hc

/-! ## The instances the search takes

The search instantiates a universal in its saturation alone (`saturationMove?`): a guarded
universal of the context, whose guards it matches against the observations of the context, and
then its equation guards, which bind a time binder to a slot already bound or to a slot of the
formula (`matchEqGuards`).  Where a match needs an observation still to be added (a logging), the
move is the logging, not the instance.  So every slot an instance binds is a slot of an
observation of the context, or a free slot of the formula.  Every other generator of the search
proposes no instance but `⊥`'s, which binds nothing (`instanceOK_of_mem_rankedMoves`).
-/

namespace SearchInstances

open FormulaMoves (mem_of_mem_dedupFirstAux searchAccept searchAccept_fst)
open AttackerMoves (mem_of_mem_dedupFirst mem_of_mem_kuDiscipline mem_of_partition
  mem_of_mem_filterMap_searchAccept)
open OpeningMoves (groupSolveMove?_eq_none variantEquationMoves_eq_nil evaluationMove?_eq_none)

/-- Splits a hypothesis `h : (match … with …) = some r` down to its cases, and closes each:
`none = some r` is absurd, and `some r' = some r` names a reduction that is no instance. -/
macro "ia_cases " h:ident : tactic =>
  `(tactic| (repeat' (first
    | (cases $h:ident; done)
    | (cases $h:ident; ((repeat' split) <;> trivial))
    | (obtain ⟨-, $h:ident⟩ := $h:ident)
    | (simp only [Option.ite_none_right_eq_some, Option.ite_none_left_eq_some] at $h:ident)
    | ((try dsimp only at $h:ident); split at $h:ident))))

/-- A move of a `filterMap` whose function yields only moves that `InstanceOK` accepts. -/
theorem ia_of_mem_filterMap {α : Type} {ctx : Ctx Sig} {f : α → Option (Reduction Sig)}
    {l : List α} {r : Reduction Sig} (hf : ∀ a r, f a = some r → InstanceOK ctx r)
    (h : r ∈ l.filterMap f) : InstanceOK ctx r := by
  obtain ⟨a, -, ha⟩ := List.mem_filterMap.mp h
  exact hf a r ha

theorem ia_of_mem_collisionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {next : Supply} {b : Bool} {r : Reduction Sig} (h : r ∈ collisionMoves registry ctx next b) :
    InstanceOK ctx r := by
  unfold collisionMoves at h
  dsimp only at h
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · obtain ⟨⟨_, members⟩, -, h⟩ := List.mem_flatMap.mp h
    split at h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial
      · rw [List.mem_singleton.mp h]; trivial
    · split at h
      · rw [List.mem_singleton.mp h]; trivial
      · cases h
  · unfold chainUniqueMoves at h
    exact ia_of_mem_filterMap (fun _ _ h => by
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; trivial) h
  · unfold consumerCollideMoves at h
    split at h
    · cases h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨F, s⟩, -, hx⟩ := List.mem_filterMap.mp (FormulaMoves.mem_of_mem_dedupFirstAux hx)
      dsimp only at hx
      obtain ⟨-, hx⟩ := Option.ite_none_right_eq_some.mp hx
      obtain ⟨⟨_, _⟩, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      trivial
  · unfold nodeEqMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        unfold nodeEqMove? at h
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · unfold edgeUniqueMoves at h
    dsimp only at h
    split at h
    · cases h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_eagerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (h : r ∈ eagerMoves registry D ctx) :
    InstanceOK ctx r := by
  unfold eagerMoves at h
  dsimp only at h
  split at h
  · cases h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · unfold mergeMoves at h
    simp only [List.mem_append] at h
    rcases h with h | h <;> (split at h <;> [skip; cases h]) <;>
      (obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial)
  · unfold kdBeforeKuMoves at h
    dsimp only at h
    split at h
    · cases h
    split at h
    · cases h
    obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    split at h <;> exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' split at h
        all_goals (try cases h)
        all_goals trivial) h
  · unfold eagerSplitMoves at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        repeat' (first | split at h | dsimp only at h)
        all_goals (try cases h)
        all_goals trivial) h

theorem ia_of_mem_equationMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ equationMoves registry ctx) : InstanceOK ctx r := by
  unfold equationMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases List.mem_append.mp h with h | h
  · unfold decomposeTermEqMoves at h
    exact ia_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals trivial) h
  · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
    exact ia_of_mem_filterMap (fun _ _ h => by
      repeat' split at h
      all_goals (try cases h)
      all_goals trivial) h

/-- A negated equality a disjunct is, as an atom, is the disjunct. -/
theorem negEqAtom?_some {d : NNFFormula Sig} {a : FormulaAtom Sig} (h : negEqAtom? d = some a) :
    d = .atom false a := by
  unfold negEqAtom? at h
  split at h <;> cases h <;> rfl

/-- The equalities that guard a binder are among those read. -/
theorem mem_bindingEqs : ∀ {ugM : List TermMetaId} {ugT : List TimeMetaId}
    {es : List (FormulaAtom Sig)} {e : FormulaAtom Sig}, e ∈ (bindingEqs ugM ugT es).1 → e ∈ es
  | _, _, [], e, h => by simp [bindingEqs] at h
  | ugM, ugT, e' :: es, e, h => by
      simp only [bindingEqs] at h
      split at h
      · rcases List.mem_cons.mp h with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (mem_bindingEqs h)
      · exact List.mem_cons_of_mem _ (mem_bindingEqs h)

theorem mem_disjuncts_of_split {body d : NNFFormula Sig}
    (h : d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).1 ∨ d ∈ (match body with
      | .or l r => (l.disjuncts, r.disjuncts)
      | d => ([d], [])).2) : d ∈ body.disjuncts := by
  cases body with
  | or l r => simp only [NNFFormula.disjuncts, List.mem_append]; exact h
  | _ => simp_all [NNFFormula.disjuncts]

/-- **The slots of the equation guards of a guarded universal are slots of the formula.** -/
theorem guardedOf_eqs {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ a ∈ g.eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ φ.timeMetas := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : ∀ t ∈ body.timeMetas, t ∈ φ.timeMetas := fun t ht => by
    have : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [this] at ht
    exact mem_timeMetas_peelAllAux φ [] [] ht
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  intro a ha t ht
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    rw [← negEqAtom?_some hda] at ht
    exact hbody t (mem_timeMetas_of_mem_disjuncts (mem_disjuncts_of_split (.inl hd)) ht)
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    rw [← negEqAtom?_some hda] at ht
    exact hbody t (mem_timeMetas_of_mem_disjuncts (mem_disjuncts_of_split (.inr hd)) ht)

/-- The slot a binder is bound to: itself, or one of the bindings'. -/
theorem lookupSlot_cases (ρ : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) :
    lookupSlot ρ i = i ∨ ∃ e ∈ ρ, lookupSlot ρ i = e.2 := by
  unfold lookupSlot
  split
  · rename_i p hp
    exact .inr ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
  · exact .inl rfl

/-- **What the matcher keeps at each equation guard, its passes keep** (`matchEqGuardsPass`): a
property `I` of the bindings that every extension to a guard of `E` keeps (`matchEqGuard`) holds at
the end of every pass over guards of `E` from bindings that have it, and the guards a pass leaves
are among the ones it reads. -/
theorem matchEqGuardsPass_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ, I r.2.1 r.2.2 ∧ r.1.Sublist es
  | [], σ, ρ, _, hI, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨hI, .slnil⟩
  | e :: es, σ, ρ, hE, hI, r, hr => by
      have hE' : ∀ e ∈ es, E e := fun e he => hE e (List.mem_cons_of_mem _ he)
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE' hI r' hr'
          exact ⟨h1, .cons_cons e h2⟩
      | some bs =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es b.1 b.2 hE'
            (hstep e σ ρ bs (hE e List.mem_cons_self) hI hm b hb) r hr
          exact ⟨h1, .cons e h2⟩

/-- **What the matcher keeps at each equation guard, its passes to a fixpoint keep**
(`matchEqGuardsFrom`, `matchEqGuardsPass_inv`): each pass reads guards among the ones it is
given. -/
theorem matchEqGuardsFrom_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2) :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ e ∈ es, E e) → I σ ρ →
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ, I r.1 r.2
  | 0, _, _, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, hE, hI, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨h1, h2⟩ := matchEqGuardsPass_inv hstep es σ ρ hE hI p hp
      split at hr
      · rw [List.mem_singleton.mp hr]
        exact h1
      · split at hr
        · exact matchEqGuardsFrom_inv hstep fuel p.1 p.2.1 p.2.2
            (fun e he => hE e (h2.subset he)) h1 r hr
        · cases hr

/-- **What the matcher keeps at each equation guard, it keeps over the guards, whatever their
order** (`matchEqGuards`, `matchEqGuardsFrom_inv`). -/
theorem matchEqGuards_inv {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {E : FormulaAtom Sig → Prop}
    {I : Bindings Sig → List (TimeMetaId × TimeMetaId) → Prop}
    (hstep : ∀ e σ ρ bs, E e → I σ ρ →
      matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs → ∀ b ∈ bs, I b.1 b.2)
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hE : ∀ e ∈ es, E e) (hI : I σ ρ) :
    ∀ r ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ, I r.1 r.2 :=
  matchEqGuardsFrom_inv hstep _ es σ ρ hE hI

/-- **The slots the matcher binds at an equation guard**: slots it was given, or the guard's. -/
theorem matchEqGuard_slots {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : ∀ t ∈ (NNFFormula.atom false e).timeMetas, P t) (hρ : ∀ c ∈ ρ, P c.2)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, ∀ c ∈ b.2, P c.2 := by
  have hlook : ∀ k, P k → P (lookupSlot ρ k) := fun k hk => by
    rcases lookupSlot_cases ρ k with h | ⟨c, hc, h⟩
    · rw [h]; exact hk
    · rw [h]; exact hρ c hc
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact hρ
  | tEq i j =>
      have hi : P i := he i (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hj : P j := he j (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
          intro b hb c hc
          rw [List.mem_singleton.mp hb] at hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hlook i hi
          · exact hρ c hc
        · split at h
          · cases h
            intro b hb c hc
            rw [List.mem_singleton.mp hb] at hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact hlook j hj
            · exact hρ c hc
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hρ

/-- **The slots the matching of equation guards binds**: slots it was given, or slots of the
guards (`matchEqGuard_slots`, `matchEqGuards_inv`). -/
theorem matchEqGuards_slots {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop}
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hρ : ∀ e ∈ ρ, P e.2) (hes : ∀ a ∈ es, ∀ t ∈ (NNFFormula.atom false a).timeMetas, P t)
    (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId))
    (h : (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ) : ∀ e ∈ ρ', P e.2 :=
  matchEqGuards_inv (E := fun a => ∀ t ∈ (NNFFormula.atom false a).timeMetas, P t)
    (I := fun _ ρ => ∀ c ∈ ρ, P c.2) (fun _ _ _ _ he hρ hm => matchEqGuard_slots he hρ hm)
    es σ ρ hes hρ (σ', ρ') h

/-- **The slots the matching of action guards binds**: slots it was given, or slots of the
observations it matches; where it matches only observations of the context, those of the
context. -/
theorem findGuardMatch_slots {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α} {a : α}
    {P : TimeMetaId → Prop} (hobs : ∀ o ∈ obs, P o.2.1) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ e ∈ ρ, P e.2) →
      findGuardMatch obs modE same p gs σ ρ = some a →
      ∃ σ' ρ', p σ' ρ' = some a ∧ ∀ e ∈ ρ', P e.2
  | [], σ, ρ, hρ, h => ⟨σ, ρ, by simpa [findGuardMatch] using h, hρ⟩
  | (G, i) :: gs, σ, ρ, hρ, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      -- what the next level is given
      have hρ' : ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), P e.2 := by
        intro e he
        have hs : P s := hobs _ hmem
        split at he
        · exact hρ e he
        · rcases List.mem_cons.mp he with rfl | he
          · exact hs
          · exact hρ e he
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact findGuardMatch_slots hobs gs _ _ hρ' hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact findGuardMatch_slots hobs gs _ _ hρ' h

/-- **The slots the matching of action guards binds, and the binders it binds**: as
`findGuardMatch_slots`, and every binder of the bindings is one `K` admits, every binder the
bindings had stays bound, and every guard's slot is bound. -/
theorem findGuardMatch_spec {α : Type}
    {obs : List (GActionPattern Sig × TimeMetaId × Option (Thunk (GActionPattern Sig)))}
    {modE : GActionPattern Sig → GActionPattern Sig → Bindings Sig → List (Bindings Sig)}
    {same : Bindings Sig → Bindings Sig → Bool}
    {p : Bindings Sig → List (TimeMetaId × TimeMetaId) → Option α} {a : α}
    {P K : TimeMetaId → Prop} (hobs : ∀ o ∈ obs, P o.2.1) :
    ∀ (gs : List (GActionPattern Sig × TimeMetaId)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)), (∀ e ∈ ρ, P e.2) → (∀ e ∈ ρ, K e.1) →
      (∀ q ∈ gs, K q.2) → findGuardMatch obs modE same p gs σ ρ = some a →
      ∃ σ' ρ', p σ' ρ' = some a ∧ (∀ e ∈ ρ', P e.2) ∧ (∀ e ∈ ρ', K e.1) ∧
        (∀ k, (∃ e ∈ ρ, e.1 = k) → ∃ e ∈ ρ', e.1 = k) ∧ (∀ q ∈ gs, ∃ e ∈ ρ', e.1 = q.2)
  | [], σ, ρ, hρ, hK, _, h =>
      ⟨σ, ρ, by simpa [findGuardMatch] using h, hρ, hK, fun _ hk => hk, nofun⟩
  | (G, i) :: gs, σ, ρ, hρ, hK, hgs, h => by
      simp only [findGuardMatch] at h
      obtain ⟨⟨A, s, An⟩, hmem, h⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at h
      have hρ' : ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), P e.2 := by
        intro e he
        have hs : P s := hobs _ hmem
        split at he
        · exact hρ e he
        · rcases List.mem_cons.mp he with rfl | he
          · exact hs
          · exact hρ e he
      have hi : K i := hgs (G, i) List.mem_cons_self
      have hK' : ∀ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), K e.1 := by
        intro e he
        split at he
        · exact hK e he
        · rcases List.mem_cons.mp he with rfl | he
          · exact hi
          · exact hK e he
      have hsub : ∀ k, (∃ e ∈ ρ, e.1 = k) →
          ∃ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), e.1 = k := by
        intro k ⟨e, he, hek⟩
        refine ⟨e, ?_, hek⟩
        split
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hikey : ∃ e ∈ (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ), e.1 = i := by
        split
        · rename_i hany
          obtain ⟨e, he, hei⟩ := List.any_eq_true.mp hany
          exact ⟨e, he, beq_iff_eq.mp hei⟩
        · exact ⟨(i, s), List.mem_cons_self, rfl⟩
      have hgs' : ∀ q ∈ gs, K q.2 := fun q hq => hgs q (List.mem_cons_of_mem _ hq)
      have finish : ∀ σ₁, findGuardMatch obs modE same p gs σ₁
          (if ρ.any (·.1 == i) then ρ else (i, s) :: ρ) = some a →
          ∃ σ' ρ', p σ' ρ' = some a ∧ (∀ e ∈ ρ', P e.2) ∧ (∀ e ∈ ρ', K e.1) ∧
            (∀ k, (∃ e ∈ ρ, e.1 = k) → ∃ e ∈ ρ', e.1 = k) ∧
            (∀ q ∈ (G, i) :: gs, ∃ e ∈ ρ', e.1 = q.2) := by
        intro σ₁ hσ₁
        obtain ⟨σ', ρ', hp, hPP, hKK, hkk, hqq⟩ :=
          findGuardMatch_spec hobs gs σ₁ _ hρ' hK' hgs' hσ₁
        refine ⟨σ', ρ', hp, hPP, hKK, fun k hk => hkk k (hsub k hk), fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hkk i hikey
        · exact hqq q hq
      split at h
      · cases h
      · split at h
        · rename_i b hb
          cases h
          obtain ⟨σ', -, hσ'⟩ := Option.bind_eq_some_iff.mp hb
          exact finish _ hσ'
        · obtain ⟨An', -, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨σ', -, h⟩ := List.exists_of_findSome?_eq_some h
          exact finish _ h

/-- The matcher's test that a side of an equation guard is fixed: no slot binder, or bound. -/
theorem fixed_iff {is : List TimeMetaId} {ρ : List (TimeMetaId × TimeMetaId)} {k : TimeMetaId} :
    (!is.contains k || ρ.any (·.1 == k)) = true ↔ k ∉ is ∨ ∃ c ∈ ρ, c.1 = k := by
  have hc : is.contains k = false ↔ k ∉ is := by
    constructor
    · intro h hm; rw [List.contains_iff_mem.mpr hm] at h; cases h
    · intro h
      cases hcont : is.contains k
      · rfl
      · exact absurd (List.contains_iff_mem.mp hcont) h
  rw [Bool.or_eq_true, Bool.not_eq_true', hc, List.any_eq_true]
  exact or_congr_right ⟨fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mp hck⟩,
    fun ⟨c, hc, hck⟩ => ⟨c, hc, beq_iff_eq.mpr hck⟩⟩

/-- **The matcher at an equation guard keeps every binder bound, and binds both sides of an
equation of slots**: each that is a slot binder. -/
theorem matchEqGuard_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {e : FormulaAtom Sig} {σ : Bindings Sig}
    {ρ : List (TimeMetaId × TimeMetaId)} {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ b.2, c.1 = k) ∧
      ∀ u v, e = .tEq u v → (u ∉ is ∨ ∃ c ∈ b.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ b.2, c.1 = v) := by
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        intro b hb
        rw [List.mem_singleton.mp hb]
        exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩
  | tEq i j =>
      simp only [matchEqGuard] at h
      split at h
      · rename_i hij
        cases h
        intro b hb
        rw [List.mem_singleton.mp hb]
        simp only [Bool.and_eq_true] at hij
        refine ⟨fun _ hk => hk, ?_⟩
        suffices (i ∉ is ∨ ∃ c ∈ ρ, c.1 = i) ∧ (j ∉ is ∨ ∃ c ∈ ρ, c.1 = j) by
          intro u v he; cases he; exact this
        exact ⟨fixed_iff.mp hij.1, fixed_iff.mp hij.2⟩
      · split at h
        · rename_i hij hi
          cases h
          intro b hb
          rw [List.mem_singleton.mp hb]
          refine ⟨fun k ⟨c, hc, hck⟩ => ⟨c, List.mem_cons_of_mem _ hc, hck⟩, ?_⟩
          suffices (i ∉ is ∨ ∃ c ∈ (j, lookupSlot ρ i) :: ρ, c.1 = i) ∧
              (j ∉ is ∨ ∃ c ∈ (j, lookupSlot ρ i) :: ρ, c.1 = j) by
            intro u v he; cases he; exact this
          refine ⟨?_, .inr ⟨_, List.mem_cons_self, rfl⟩⟩
          rcases fixed_iff.mp hi with h | ⟨c, hc, hcu⟩
          · exact .inl h
          · exact .inr ⟨c, List.mem_cons_of_mem _ hc, hcu⟩
        · split at h
          · rename_i hij hi hj
            cases h
            intro b hb
            rw [List.mem_singleton.mp hb]
            refine ⟨fun k ⟨c, hc, hck⟩ => ⟨c, List.mem_cons_of_mem _ hc, hck⟩, ?_⟩
            suffices (i ∉ is ∨ ∃ c ∈ (i, lookupSlot ρ j) :: ρ, c.1 = i) ∧
                (j ∉ is ∨ ∃ c ∈ (i, lookupSlot ρ j) :: ρ, c.1 = j) by
              intro u v he; cases he; exact this
            refine ⟨.inr ⟨_, List.mem_cons_self, rfl⟩, ?_⟩
            rcases fixed_iff.mp hj with h | ⟨c, hc, hcv⟩
            · exact .inl h
            · exact .inr ⟨c, List.mem_cons_of_mem _ hc, hcv⟩
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      intro b hb
      rw [List.mem_singleton.mp hb]
      exact ⟨fun _ hk => hk, fun _ _ he => nomatch he⟩

/-- A binder bound stays bound where the bindings grow. -/
theorem bound_mono {is : List TimeMetaId} {ρ ρ' : List (TimeMetaId × TimeMetaId)}
    (h : ∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ ρ', c.1 = k) {u : TimeMetaId}
    (hu : u ∉ is ∨ ∃ c ∈ ρ, c.1 = u) : u ∉ is ∨ ∃ c ∈ ρ', c.1 = u :=
  hu.imp_right (h u)

/-- **A pass of the matcher keeps every binder bound, and binds both sides of every equation of
slots it reads.** -/
theorem matchEqGuardsPass_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsPass T acs modE defs n xs is capped es σ ρ,
        (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ r.2.2, c.1 = k) ∧
        ∀ e ∈ es, e ∈ r.1 ∨ ∀ u v, e = .tEq u v →
          (u ∉ is ∨ ∃ c ∈ r.2.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ r.2.2, c.1 = v)
  | [], σ, ρ, r, hr => by
      simp only [matchEqGuardsPass, List.mem_singleton] at hr
      subst hr
      exact ⟨fun _ hk => hk, nofun⟩
  | e :: es, σ, ρ, r, hr => by
      cases hm : matchEqGuard T acs modE defs n xs is capped σ ρ e with
      | none =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
          obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es σ ρ r' hr'
          refine ⟨hk, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact .inl List.mem_cons_self
          · rcases he e' he' with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · exact .inr h
      | some bs =>
          simp only [matchEqGuardsPass, hm] at hr
          obtain ⟨b, hb, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨hkb, heb⟩ := matchEqGuard_keys hm b hb
          obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es b.1 b.2 r hr
          refine ⟨fun k hk' => hk k (hkb k hk'), fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · refine .inr fun u v huv => ?_
            obtain ⟨hu, hv⟩ := heb u v huv
            exact ⟨bound_mono hk hu, bound_mono hk hv⟩
          · exact he e' he'

/-- **The matcher's passes to a fixpoint keep every binder bound, and bind both sides of every
equation of slots among the guards**: a result has read every guard. -/
theorem matchEqGuardsFrom_keys {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} :
    ∀ (fuel : Nat) (es : List (FormulaAtom Sig)) (σ : Bindings Sig)
      (ρ : List (TimeMetaId × TimeMetaId)),
      ∀ r ∈ matchEqGuardsFrom T acs modE defs n xs is capped fuel es σ ρ,
        (∀ k, (∃ c ∈ ρ, c.1 = k) → ∃ c ∈ r.2, c.1 = k) ∧
        ∀ e ∈ es, ∀ u v, e = .tEq u v →
          (u ∉ is ∨ ∃ c ∈ r.2, c.1 = u) ∧ (v ∉ is ∨ ∃ c ∈ r.2, c.1 = v)
  | 0, _, _, _, r, hr => by simp [matchEqGuardsFrom] at hr
  | fuel + 1, es, σ, ρ, r, hr => by
      simp only [matchEqGuardsFrom] at hr
      obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      obtain ⟨hk, he⟩ := matchEqGuardsPass_keys es σ ρ p hp
      split at hr
      · rename_i hnil
        rw [List.mem_singleton.mp hr]
        refine ⟨hk, fun e he' => ?_⟩
        rcases he e he' with h | h
        · rw [List.isEmpty_iff.mp hnil] at h
          cases h
        · exact h
      · split at hr
        · obtain ⟨hk', he''⟩ := matchEqGuardsFrom_keys fuel p.1 p.2.1 p.2.2 r hr
          refine ⟨fun k hk₀ => hk' k (hk k hk₀), fun e he' u v huv => ?_⟩
          rcases he e he' with h | h
          · exact he'' e h u v huv
          · obtain ⟨hu, hv⟩ := h u v huv
            exact ⟨bound_mono hk' hu, bound_mono hk' hv⟩
        · cases hr

/-- **The slots the matcher binds at an equation guard**, where its binders are slot binders:
slots it was given, or slots of the guard other than slot binders. -/
theorem matchEqGuard_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop} {e : FormulaAtom Sig}
    {σ : Bindings Sig} {ρ : List (TimeMetaId × TimeMetaId)}
    {bs : List (Bindings Sig × List (TimeMetaId × TimeMetaId))}
    (he : ∀ t ∈ (NNFFormula.atom false e).timeMetas, t ∈ is ∨ P t)
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (h : matchEqGuard T acs modE defs n xs is capped σ ρ e = some bs) :
    ∀ b ∈ bs, (∀ c ∈ b.2, P c.2) ∧ ∀ c ∈ b.2, c.1 ∈ is := by
  -- a fixed side is bound to a slot `P` admits
  have hlook : ∀ k, (k ∈ is ∨ P k) → (!is.contains k || ρ.any (·.1 == k)) = true →
      P (lookupSlot ρ k) := by
    intro k hk hfix
    by_cases hkey : ∃ c ∈ ρ, c.1 = k
    · obtain ⟨c, hc, hck⟩ := lookupSlot_of_key hkey
      rw [hck]; exact hρ.1 c hc
    · have hk' : k ∉ is := (fixed_iff.mp hfix).resolve_right hkey
      have hP : P k := hk.resolve_left hk'
      rcases lookupSlot_cases ρ k with h | ⟨c, hc, h⟩
      · rw [h]; exact hP
      · rw [h]; exact hρ.1 c hc
  have hunfixed : ∀ k, ¬(!is.contains k || ρ.any (·.1 == k)) = true → k ∈ is := by
    intro k hk
    by_contra hk'
    exact hk (fixed_iff.mpr (.inl hk'))
  cases e with
  | mEq s t =>
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · cases h
        · cases h
          intro b hb
          obtain ⟨σ', -, rfl⟩ := List.mem_map.mp hb
          exact hρ
  | tEq i j =>
      have hi : i ∈ is ∨ P i := he i (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      have hj : j ∈ is ∨ P j := he j (by
        simp [NNFFormula.timeMetas, NNFFormula.toTrace, FormulaAtom.toTrace, TraceFormula.timeMetas])
      simp only [matchEqGuard] at h
      split at h
      · cases h
        simpa using hρ
      · split at h
        · rename_i hij hfi
          cases h
          intro b hb
          rw [List.mem_singleton.mp hb]
          have hjs : j ∈ is := hunfixed j fun hfj => hij (by rw [hfi, hfj]; rfl)
          refine ⟨fun c hc => ?_, fun c hc => ?_⟩
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hlook i hi hfi
            · exact hρ.1 c hc
          · rcases List.mem_cons.mp hc with rfl | hc
            · exact hjs
            · exact hρ.2 c hc
        · split at h
          · rename_i hij hfi hfj
            cases h
            intro b hb
            rw [List.mem_singleton.mp hb]
            have his : i ∈ is := hunfixed i hfi
            refine ⟨fun c hc => ?_, fun c hc => ?_⟩
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact hlook j hj hfj
              · exact hρ.1 c hc
            · rcases List.mem_cons.mp hc with rfl | hc
              · exact his
              · exact hρ.2 c hc
          · cases h
  | action _ _ | tLt _ _ =>
      simp only [matchEqGuard, Option.some.injEq] at h
      subst h
      simpa using hρ

/-- **The slots the matching of equation guards binds**, where its binders are slot binders: slots
it was given, or slots of the guards other than slot binders (`matchEqGuard_vals`). -/
theorem matchEqGuards_vals {T : GTheory Sig} {acs : Thunk (List Sig.FunSym)} {modE : Bool}
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {xs : List TermMetaId}
    {is : List TimeMetaId} {capped : Bool} {P : TimeMetaId → Prop}
    (es : List (FormulaAtom Sig)) (σ : Bindings Sig) (ρ : List (TimeMetaId × TimeMetaId))
    (hρ : (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (hes : ∀ a ∈ es, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (σ' : Bindings Sig) (ρ' : List (TimeMetaId × TimeMetaId))
    (h : (σ', ρ') ∈ matchEqGuards T acs modE defs n xs is capped es σ ρ) :
    (∀ c ∈ ρ', P c.2) ∧ ∀ c ∈ ρ', c.1 ∈ is :=
  matchEqGuards_inv (E := fun a => ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ is ∨ P t)
    (I := fun _ ρ => (∀ c ∈ ρ, P c.2) ∧ ∀ c ∈ ρ, c.1 ∈ is)
    (fun _ _ _ _ he hρ hm => matchEqGuard_vals he hρ hm) es σ ρ hes hρ (σ', ρ') h

/-- A guarded universal's action guards are at its slot binders. -/
theorem guardedOf_guards_is {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ q ∈ g.guards, q.2 ∈ g.is := by
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  intro q hq
  obtain ⟨d, -, hdp⟩ := List.mem_filterMap.mp hq
  split at hdp
  · split at hdp
    · cases hdp
      simpa using ‹is.contains _ = true›
    · cases hdp
  · cases hdp

/-- **The slots of a guarded universal's equation guards are its slot binders, or free slots of
the formula.** -/
theorem guardedOf_eqs_free {φ : NNFFormula Sig} {g : Guarded Sig} (h : guardedOf φ = some g) :
    ∀ a ∈ g.eqs, ∀ t ∈ (NNFFormula.atom false a).timeMetas, t ∈ g.is ∨ t ∈ φ.freeTimeMetas := by
  have his := guardedOf_is h
  unfold guardedOf at h
  generalize hp : φ.peelAll = pa at h
  obtain ⟨xs, is, body⟩ := pa
  dsimp only at h
  have hbody : ∀ t ∈ body.freeTimeMetas, t ∈ φ.freeTimeMetas ∨ t ∈ is := fun t ht => by
    have hb : body = (φ.peelAllAux [] []).2.2 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    have hi : is = (φ.peelAllAux [] []).2.1 := by
      simp only [NNFFormula.peelAll] at hp; rw [hp]
    rw [hb] at ht
    rw [hi]
    exact mem_freeTimeMetas_peelAllAux φ [] [] ht
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at h
  obtain ⟨-, -, -, h⟩ := h
  have hg := (Option.some.inj h).symm
  subst hg
  have hfree : ∀ (a : FormulaAtom Sig) t, t ∈ (NNFFormula.atom false a).timeMetas →
      t ∈ (NNFFormula.atom false a).freeTimeMetas := fun a t ht => by
    simpa [NNFFormula.timeMetas, NNFFormula.toTrace, TraceFormula.timeMetas,
      NNFFormula.freeTimeMetas] using ht
  intro a ha t ht
  have ht := hfree a t ht
  have key : ∀ d ∈ body.disjuncts, negEqAtom? d = some a → t ∈ φ.freeTimeMetas ∨ t ∈ is :=
    fun d hd hda => by
      rw [← negEqAtom?_some hda] at ht
      exact hbody t (mem_freeTimeMetas_of_mem_disjuncts hd ht)
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp ha
    exact (key d (mem_disjuncts_of_split (.inl hd)) hda).symm
  · obtain ⟨d, hd, hda⟩ := List.mem_filterMap.mp (mem_bindingEqs ha)
    exact (key d (mem_disjuncts_of_split (.inr hd)) hda).symm

/-- An observation of the saturation is an observation of the context, at its slot. -/
theorem observed_of_mem_reuseObs {rc : Ctx Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {o : GActionPattern Sig × TimeMetaId × Bool}
    (h : o ∈ reuseObs rc defs n) :
    ∃ A, Constraint.observed A o.2.1 ∈ readCtx rc := by
  unfold reuseObs at h
  dsimp only at h
  obtain ⟨⟨A, s⟩, hAs, ho⟩ := List.mem_flatMap.mp h
  have hobs : Constraint.observed A s ∈ readCtx rc := by
    obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp hAs
    split at hcs
    · cases hcs; exact hc
    · cases hcs
  dsimp only at ho
  split at ho
  · rw [List.mem_singleton.mp ho]; exact ⟨A, hobs⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact ⟨A, hobs⟩

/-- **The instance the saturation proposes binds slots of observations of the context, or free
slots of the formula**: the guards match observations of the context (`findGuardMatch_spec`); the
equation guards bind slots already bound or free slots of the guards (`matchEqGuards_vals`,
`guardedOf_eqs_free`).  Every action guard's
slot is bound by the match, and both sides of every equation guard of two slots by the passes,
which read every guard (`matchEqGuardsFrom_keys`). -/
theorem ia_of_saturationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {chainBound : Bool} {next : Supply} {capped : Bool} {r : Reduction Sig}
    (h : saturationMove? registry ctx memo chainBound next capped = some r) :
    InstanceOK ctx r := by
  unfold saturationMove? at h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨⟨φ, g⟩, hcl, h⟩ := List.exists_of_findSome?_eq_some h
  have hg : guardedOf φ = some g := by
    obtain ⟨φ', -, hφg⟩ := List.mem_filterMap.mp (List.mem_filter.mp hcl).1
    obtain ⟨g', hg', heq⟩ := Option.map_eq_some_iff.mp hφg
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    exact hg'
  dsimp only at h
  obtain ⟨σ', ρ', hp, hρ', hK, -, hgk⟩ := findGuardMatch_spec
    (P := fun t => (∃ A, Constraint.observed A t ∈ readCtx ctx) ∨ t ∈ φ.freeTimeMetas)
    (K := (· ∈ g.is)) (fun o ho => by
      obtain ⟨⟨A₀, s, e⟩, ho', rfl⟩ := List.mem_map.mp ho
      obtain ⟨A, hA⟩ := observed_of_mem_reuseObs (List.mem_filter.mp ho').1
      rw [SolvedForm.readCtx_idem] at hA
      exact .inl ⟨A, hA⟩) _ _ [] nofun nofun
    (guardedOf_guards_is hg) h
  obtain ⟨⟨σ'', ρ''⟩, hm, hr⟩ := List.exists_of_findSome?_eq_some hp
  simp only [Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at hr
  obtain ⟨-, -, -, -, hr⟩ := hr
  cases hr
  obtain ⟨hk, hfix⟩ := matchEqGuardsFrom_keys _ g.eqs σ' ρ' (σ'', ρ'') hm
  exact ⟨(matchEqGuards_vals (P := fun t => (∃ A, Constraint.observed A t ∈ readCtx ctx) ∨
        t ∈ φ.freeTimeMetas) g.eqs σ' ρ' ⟨fun e he => hρ' e he, hK⟩
      (fun a ha t ht => (guardedOf_eqs_free hg a ha t ht).imp_right Or.inr) σ'' ρ'' hm).1,
    .inr ⟨g, hg, fun q hq => hk q.2 (hgk q hq), fun a ha u v hav => hfix a ha u v hav⟩⟩

theorem ia_of_saturationStep? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {chainBound : Bool} {r : Reduction Sig}
    (h : saturationStep? registry ctx memo next chainBound = some r) : InstanceOK ctx r := by
  unfold saturationStep? at h
  cases h1 : saturationMove? registry ctx memo chainBound next chainBound with
  | some r' =>
      rw [h1] at h
      cases h
      exact ia_of_saturationMove? h1
  | none =>
      rw [h1] at h
      exact ia_of_saturationMove? h

theorem ia_of_mem_splitAtomsMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitAtomsMoves registry ctx) : InstanceOK ctx r := by
  unfold splitAtomsMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_splitEqMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r : Reduction Sig} (h : r ∈ splitEqMoves registry ctx) : InstanceOK ctx r := by
  unfold splitEqMoves at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp h; trivial

theorem ia_of_mem_falsumMoves {ctx : Ctx Sig} {r : Reduction Sig}
    (h : r ∈ falsumMoves ctx) : InstanceOK ctx r := by
  unfold falsumMoves at h
  split at h
  · rw [List.mem_singleton.mp h]; exact ⟨nofun, .inl rfl⟩
  · cases h

theorem ia_of_mem_chainMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {backstops : Bool}
    {r : Reduction Sig} (h : r ∈ chainMoves registry ctx backstops) : InstanceOK ctx r := by
  unfold chainMoves at h
  exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h

theorem ia_of_mem_formulaMoves {ctx : Ctx Sig} {memo : Memo Sig} {r : Reduction Sig}
    (h : r ∈ formulaMoves ctx memo) : InstanceOK ctx r := by
  unfold formulaMoves at h
  refine ia_of_mem_filterMap (fun φ r h => ?_) h
  have ho := Option.join_eq_some_iff.mp h
  unfold formulaMove? at ho
  dsimp only at ho
  ia_cases ho

theorem ia_of_mem_actionOriginMoves {settled : Sig.GTermPattern → TimeMetaId → Bool}
    {ctx : Ctx Sig} {kdF : Sig.GTermPattern → Bool}
    {tab : Sig.GTermPattern → TimeMetaId → Bool} {r : Reduction Sig}
    (h : r ∈ actionOriginMoves settled ctx kdF tab) : InstanceOK ctx r := by
  unfold actionOriginMoves at h
  dsimp only at h
  have ho : ∀ A s r, originMove? settled (readCtx ctx) A s (.solveAction s A) kdF tab =
      some r → InstanceOK ctx r := by
    intro A s r h
    unfold originMove? at h
    ia_cases h
  rcases List.mem_append.mp h with h | h
  · exact ia_of_mem_filterMap (fun _ _ h => ho _ _ _ h) h
  · exact ia_of_mem_filterMap (fun _ _ h => by
      split at h
      · cases h
      · exact ho _ _ _ h) h

theorem ia_premiseMove {ctx : Ctx Sig} {F : GFactPattern Sig} {s : TimeMetaId}
    {r : Reduction Sig} (h : premiseMove ctx F s = some r) : InstanceOK ctx r := by
  unfold premiseMove at h
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
  trivial

theorem ia_of_mem_producerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {memo : Memo Sig} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ producerMoves registry D ctx memo bounded backstops) :
    InstanceOK ctx r := by
  unfold producerMoves at h
  dsimp only at h
  exact ia_of_mem_filterMap (fun _ _ h => ia_premiseMove h) h

theorem ia_of_mem_chaseMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {r : Reduction Sig}
    (h : r ∈ chaseMoves registry D ctx memo next) : InstanceOK ctx r := by
  unfold chaseMoves at h
  generalize hkd : kuDiscipline registry ctx _ = kd at h
  obtain ⟨origins, freshKU, kuOrigins⟩ := kd
  generalize hfe : List.partition _ (formulaMoves ctx memo) = fe at h
  obtain ⟨late, early⟩ := fe
  dsimp only at h
  generalize hdg : List.partition (memo.derivedTarget ctx) _ = dg at h
  obtain ⟨derivedMoves, goalMoves⟩ := dg
  dsimp only at h
  have hf : ∀ x, x ∈ late ∨ x ∈ early → InstanceOK ctx x :=
    fun _ hx => ia_of_mem_formulaMoves (mem_of_partition hfe hx)
  have hk : ∀ x, x ∈ origins ∨ x ∈ freshKU ∨ x ∈ kuOrigins → InstanceOK ctx x :=
    fun _ hx => ia_of_mem_actionOriginMoves (mem_of_mem_kuDiscipline (by rw [hkd]; exact hx))
  have hm : ∀ x, x ∈ derivedMoves ∨ x ∈ goalMoves → InstanceOK ctx x := by
    intro x hx
    have hx := mem_of_partition hdg hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hk x (.inl hx)
    · exact hk x (.inr (.inl hx))
    · exact ia_of_mem_producerMoves hx
  simp only [List.mem_append] at h
  rcases h with (((((h | h) | h) | h) | h) | h) | h
  · exact ia_of_mem_falsumMoves h
  · exact ia_of_mem_chainMoves h
  · exact hf r (.inr h)
  · exact hm r (.inr h)
  · exact hk r (.inr (.inr h))
  · exact hm r (.inl h)
  · exact hf r (.inl h)

theorem ia_of_mem_completionMoves {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {memo : Memo Sig}
    {r : Reduction Sig} (h : r ∈ completionMoves registry ctx memo) :
    InstanceOK ctx r := by
  unfold completionMoves at h
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · unfold resolvedEquationMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold notBeforeMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold stepActionMoves at h
    dsimp only at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by ia_cases h) h
  · unfold producerAtMoves at h
    split at h
    · cases h
    · exact ia_of_mem_filterMap (fun _ _ h => by
        split at h
        · split at h
          · cases h; trivial
          · cases h
        · cases h) h

/-- A split on variants is no instance. -/
theorem ia_of_kuSplit? {registry : GRuleRegistry Sig} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {t : Sig.GTermPattern} {r : Reduction Sig}
    (h : kuSplit? registry D ctx memo t = some r) : InstanceOK ctx r := by
  unfold kuSplit? at h
  dsimp only at h
  repeat' split at h
  all_goals (try cases h)
  all_goals trivial

theorem ia_of_mem_rawAttackerMoves {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {bounded backstops : Bool} {r : Reduction Sig}
    (h : r ∈ rawAttackerMoves registry D ctx memo next bounded backstops) :
    InstanceOK ctx r := by
  unfold rawAttackerMoves at h
  rcases List.mem_append.mp h with h | h
  swap
  · exact AttackerMoves.of_mem_rawLogged (P := InstanceOK ctx) (fun _ _ => trivial)
      (fun _ _ h => ia_of_kuSplit? h) h
  refine ia_of_mem_filterMap (fun ⟨F, s⟩ r h => ?_) h
  have hraw : ∀ F s r, rawAttackerMove? registry D ctx F s = some r →
      InstanceOK ctx r := by
    intro F s r h
    unfold rawAttackerMove? at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h; trivial
    · cases h
  have hsplit : ∀ t r, kuSplit? registry D ctx memo t = some r → InstanceOK ctx r :=
    fun _ _ h => ia_of_kuSplit? h
  dsimp only at h
  simp only [Option.ite_none_left_eq_some] at h
  obtain ⟨-, -, h⟩ := h
  cases hr : rawAttackerMove? registry D ctx F s with
  | none => rw [hr] at h; cases F <;> cases h
  | some r' =>
      rw [hr] at h
      cases F with
      | KU t =>
          dsimp only at h
          cases hk : kuSplit? registry D ctx memo t with
          | some r₀ => rw [hk] at h; cases h; exact hsplit _ _ hk
          | none =>
              rw [hk] at h
              dsimp only at h
              split at h
              · cases h
              · cases h; exact hraw _ _ _ hr
      | _ => cases h; exact hraw _ _ _ hr

theorem ia_of_mem_backstopMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ backstopMoves registry D ctx memo next accept) :
    InstanceOK ctx m.1 := by
  unfold backstopMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap accept → InstanceOK ctx m.1 := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · rename_i m' hm'
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hm'
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_saturationStep? hr
  split at h
  · split at h
    · split at h
      · split at h
        · split at h
          · split at h
            · refine key _ (fun _ hr => ?_) h
              obtain ⟨_, _, _, -, rfl⟩ := AttackerMoves.mem_provenanceMoves hr
              trivial
            · refine key _ (fun _ hr => ?_) h
              rcases AttackerMoves.mem_explainMoves hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
          · refine key _ (fun _ hr => ?_) h
            obtain ⟨_, _, rfl⟩ := AttackerMoves.mem_actionMoves hr
            trivial
        · refine key _ (fun _ hr => ?_) h
          obtain ⟨_, _, rfl⟩ := AttackerMoves.mem_supplyMoves hr
          trivial
      · exact key _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
    · exact key _ (fun _ hr => ia_of_mem_producerMoves hr) h
  · exact key _ (fun _ hr => ia_of_mem_chainMoves hr) h

theorem ia_of_mem_deferredMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    {accept : Reduction Sig → Option (Reduction Sig × List (Supply × Ctx Sig))}
    (ha : ∀ r m, accept r = some m → m.1 = r)
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ deferredMoves registry D ctx memo next accept) :
    InstanceOK ctx m.1 := by
  unfold deferredMoves at h
  have key : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap accept → InstanceOK ctx m.1 := by
    intro rs hrs hm
    obtain ⟨r, hr, hm⟩ := List.mem_filterMap.mp hm
    rw [ha r m hm]
    exact hrs r hr
  split at h
  · split at h
    · exact ia_of_mem_backstopMoves ha h
    · exact key _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
  · exact key _ (fun _ hr => ia_of_mem_producerMoves hr) h

/-- The substitution the search takes is no instance. -/
theorem ia_of_substitutionMove? {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : substitutionMove? registry D ctx next = some m) : InstanceOK ctx m.1 := by
  unfold substitutionMove? at h
  split at h
  · cases h
  split at h
  · cases h
  simp only at h
  split at h
  · cases h
  obtain ⟨⟨x, t⟩, -, hx⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hx
  split at hx
  · cases hx
  split at hx
  · split at hx
    · cases hx
    · cases hx; trivial
  · cases hx

/-- The rewriting the search takes is no instance. -/
theorem ia_of_normalizationMove? {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : normalizationMove? registry ctx memo next = some m) : InstanceOK ctx m.1 := by
  unfold normalizationMove? at h
  simp only at h
  split at h
  · cases h
  obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
  split at hp
  · cases hp
  split at hp
  · split at hp
    · cases hp
    · cases hp; trivial
  · cases hp

/-- **Every instance that `rankedMoves` offers binds slots of observations of the context or
of the formula** (`InstanceOK`), over a carrier without a group or a table of variants: the
tiers that rewrite the context offer a substitution or a rewriting, no instance, the saturation
binds such slots (`ia_of_saturationStep?`), the instance of `⊥` binds none, and every other
generator proposes no instance. -/
theorem instanceOK_of_mem_rankedMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {memo : Memo Sig} {next : Supply}
    (hg : registry.theory.groups = []) (hv : registry.theory.variants = [])
    {m : Reduction Sig × List (Supply × Ctx Sig)}
    (h : m ∈ rankedMoves registry D ctx memo next) : InstanceOK ctx m.1 := by
  have hacc : ∀ (rs : List (Reduction Sig)), (∀ r ∈ rs, InstanceOK ctx r) →
      m ∈ rs.filterMap (searchAccept registry D next ctx) →
      InstanceOK ctx m.1 :=
    fun rs hrs hm => hrs _ (mem_of_mem_filterMap_searchAccept hm)
  unfold rankedMoves at h
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact ia_of_substitutionMove? hm'
  split at h
  · rename_i m' hm'
    rw [List.mem_singleton.mp h]
    exact ia_of_normalizationMove? hm'
  dsimp only at h
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_mem_collisionMoves hr
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact ia_of_mem_eagerMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact ia_of_mem_eagerMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := List.exists_of_findSome?_eq_some hms
    split at hr'
    · cases hr'
      rw [List.mem_singleton.mp h]
      exact ia_of_mem_equationMoves hr
    · split at hr'
      · cases hr'
        rw [List.mem_singleton.mp h]
        exact ia_of_mem_equationMoves hr
      · cases hr'
    · cases hr'
  split at h
  · rename_i ms hms
    obtain ⟨r, hr, hr'⟩ := Option.bind_eq_some_iff.mp hms
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.mp hr'
    rw [List.mem_singleton.mp h]
    exact ia_of_saturationStep? hr
  have hchase := hacc (chaseMoves registry D ctx memo next)
    fun _ hr => ia_of_mem_chaseMoves hr
  split at h
  · rcases List.mem_append.mp h with h | h
    · exact hchase (List.mem_filter.mp h).1
    · exact hchase (List.mem_filter.mp h).1
  split at h
  · split at h
    · rename_i m' hm'
      rw [groupSolveMove?_eq_none hg] at hm'
      cases hm'
    split at h
    · split at h
      · rename_i m' hm'
        rw [evaluationMove?_eq_none hv] at hm'
        cases hm'
      split at h
      · split at h
        · exact ia_of_mem_deferredMoves (fun _ _ h => searchAccept_fst h) h
        · exact hacc _ (fun _ hr => ia_of_mem_rawAttackerMoves hr) h
      · exact hacc _ (fun _ hr => ia_of_mem_completionMoves hr) h
    · exact hacc _ (fun _ hr => by rw [variantEquationMoves_eq_nil hv] at hr; cases hr) h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · exact hacc _ (fun _ hr => ia_of_mem_splitEqMoves hr) h
      · exact hacc _ (fun _ hr => ia_of_mem_splitAtomsMoves hr) h
    · exact hchase h


end SearchInstances

end Tamalean.Core.Refutation.Search
