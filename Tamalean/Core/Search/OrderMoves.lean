import Tamalean.Core.Search.EagerMoves

/-!
# The ordering moves the search has at a leaf that is not solved

The solved check fails a leaf with a pending ordering (`Failure.unordered`) when the eager moves
of deconstruction before construction, read after its definitions, are not done: the order of a
`KD` before a logging of its `KU` (`kdBeforeKuMoves`), and the logging a `KU` or a received
message needs for that order (`orderLogMoves`).  The check calls these generators on the leaf's
expansion as the search does (`eagerMoves`); this file shows that the search accepts every move
they propose, with progress (`accept_of_kdBeforeKuMoves`, `accept_of_orderLogMoves`).

* **An ordering** (`kdBeforeKu`) adds the order of a recorded conclusion `KD` before the slot of
  the `KU`, or the `KD` in the state there, and the `coerce` there of a term of one, whose
  premise that `KD` is (the checker adds a `KD` in a state only with it); the generator
  proposes it only where the leaf lacks one of them, and under a pattern that the checker reads
  as the generator means it (`checkKdBeforeKu_eq`): the checker reads the facts as recorded
  before it reads them after the definitions, and the generator takes the conclusion's own
  pattern where the recorded ones would mislead it (`OrderMisread`).
* **A logging** (`kuLog`, `inLog`) adds the `KU` logged, or the message sent, at a new slot
  before the reachable one, where the registry's evidence allows it; the leaf has no such
  logging or sending before the slot, so it lacks one of the two.

Where neither is pending, a leaf that orders a `KU` of a message variable before a step it
records concluding the variable's `KD`, or with it, is closed: its orderings have a cycle
(`cyclicOrder_of_kuBeforeKD`), which the leaf test finds (`cyclicOrder_of_cycle`).  This is
Tamarin's forbidden chain from a message variable, the part of the solved check's failure
`kdOfVariable` that is proved.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

variable {Sig : GProtocolSignature}

/-- The ordering moves and the loggings they need are eager moves, where the criteria merge
logged `KU`. -/
theorem mem_eagerMoves_of_order {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (hD : D.kuUnique = true)
    (h : r ∈ kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) ∨
      r ∈ orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    r ∈ eagerMoves registry D ctx := by
  unfold eagerMoves
  simp only [hD, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  rcases h with h | h
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

/-! ## What a node of the context records -/

/-- The `coerce` of `u` records its rule and its premise `KD u` at its slot. -/
theorem coerce_record (u : Sig.GTermPattern) (j : TimeMetaId) :
    Constraint.ruleAt (AttackerRules.coerce Sig) j ∈
        (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).record j ∧
      Constraint.factInState (.KD u) j ∈
        (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).record j := by
  refine ⟨by simp [Node.record, Node.ofSubst], ?_⟩
  simp [Node.record, Node.ofSubst, Node.premises, AttackerRules.coerce, Node.paramCeil,
    Node.σ, Node.recordPremise, GFactPattern.subst]

/-! ## The checker's case of an ordering -/

/-- **The case the checker gives an ordering** of a `KU u` at `#j` after a `KD` at `#i`, both
read after the definitions: the order of the two slots, or, for a term of a `coerce`, the `KD`
in the state at `#j`; with the `coerce` of a term of one.  It is the order where the context
records a conclusion `KD` at `#i` after the definitions, unless the context has, as recorded,
the `KU u` at `#j` and the `KD u` in the state at `#i` but not the conclusion `KD u` there: the
checker reads the facts as recorded first. -/
theorem checkKdBeforeKu_eq {registry : GRuleRegistry Sig} {heads : List (Sig.FunSym × Nat)}
    {next : Supply} {ctx : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId}
    (hlog : logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) u) j = true)
    (hkd : concludesKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
        (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true ∨
      holdsKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
        (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true ∧
        nonTransparentHead registry heads u = true) :
    ∃ X, checkKdBeforeKuReduction registry true heads next ctx u i j =
        some [next.case (X :: coerceAtSlot registry heads u j) ctx] ∧
      (X = Constraint.ltIdx i j ∨
        (concludesKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
            (resolveN (ctxDefs registry.theory ctx.expand)
              ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true →
          Constraint.observed (.KU u) j ∈ ctx.expand ∧
            Constraint.conclusionAt (.KD u) i ∉ ctx.expand ∧
            Constraint.factInState (.KD u) i ∈ ctx.expand)) := by
  have after : ∃ X, kdBeforeKuAfter registry heads next ctx u i j =
      some [next.case (X :: coerceAtSlot registry heads u j) ctx] ∧
      (X = Constraint.ltIdx i j ∨
        concludesKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) u) i = false) := by
    unfold kdBeforeKuAfter
    simp only [hlog, ↓reduceIte]
    split
    · exact ⟨_, rfl, .inl rfl⟩
    · rename_i hc
      simp only [Bool.not_eq_true] at hc
      rcases hkd with hkd | ⟨hkd, hnt⟩
      · rw [hkd] at hc; cases hc
      · simp only [hkd, hnt, Bool.and_self, ↓reduceIte]
        exact ⟨_, rfl, .inr hc⟩
  unfold checkKdBeforeKuReduction
  simp only [↓reduceIte]
  split
  · rename_i hku
    split
    · exact ⟨_, rfl, .inl rfl⟩
    · rename_i hc
      split
      · rename_i hs
        refine ⟨_, rfl, .inr fun _ => ⟨List.contains_iff_mem.mp hku, ?_,
          List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hs).2⟩⟩
        exact fun h => hc (List.contains_iff_mem.mpr h)
      · obtain ⟨X, hX, hXo⟩ := after
        refine ⟨X, hX, ?_⟩
        rcases hXo with hXo | hXo
        · exact .inl hXo
        · exact .inr fun h => by rw [hXo] at h; cases h
  · obtain ⟨X, hX, hXo⟩ := after
    refine ⟨X, hX, ?_⟩
    rcases hXo with hXo | hXo
    · exact .inl hXo
    · exact .inr fun h => by rw [hXo] at h; cases h

/-! ## Every ordering the search proposes -/

/-- The `KD` the ordering moves read: one in a state, or a recorded conclusion, of the
expansion, with what its pattern resolves to. -/
theorem mem_kds {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {ρ t : Sig.GTermPattern}
    {i : TimeMetaId} {st : Bool}
    (h : (ρ, t, i, st) ∈ (readCtx ctx).filterMap fun c => match c with
      | .factInState (.KD t) i => some ((Resolved.of registry (readCtx ctx)).res t, t, i, true)
      | .conclusionAt (.KD t) i => some ((Resolved.of registry (readCtx ctx)).res t, t, i, false)
      | _ => none) :
    ρ = (Resolved.of registry (readCtx ctx)).res t ∧
      (st = true → Constraint.factInState (.KD t) i ∈ readCtx ctx) ∧
      (st = false → Constraint.conclusionAt (.KD t) i ∈ readCtx ctx) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_filterMap.mp h
  split at hcs
  · simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
    exact ⟨rfl, fun _ => hc, nofun⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at hcs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcs
    exact ⟨rfl, nofun, fun _ => hc⟩
  · cases hcs

/-- The context has at `#i`, in a state, the `KD` of a pattern its definitions resolve as
`a`. -/
theorem holdsKDAfter_of_mem {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId}
    (h : Constraint.factInState (.KD a) i ∈ readCtx ctx)
    (hab : (Resolved.of registry (readCtx ctx)).res a =
      (Resolved.of registry (readCtx ctx)).res b) :
    holdsKDAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) b) i = true := by
  rw [Resolved.of_res] at hab
  refine List.any_eq_true.mpr ⟨_, h, ?_⟩
  simp only [decide_true, Bool.true_and, decide_eq_true_eq]
  exact hab

/-- **The checker's case of an ordering** under a pattern `u` that resolves to that of a `KU`
logged at `#j` and to that of a `KD` at `#i`, a recorded conclusion, or in a state where `u` is a
term of a `coerce`: the order of the two slots, or, where the context has, as recorded, the
`KU u` at `#j` and the `KD u` in the state at `#i` but not the conclusion `KD u` there, the `KD`
in the state at `#j`; with the `coerce` of a term of one. -/
theorem kdBeforeKu_case {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).res u =
      (Resolved.of registry (readCtx ctx)).res t')
    (hkd : Constraint.conclusionAt (.KD t') i ∈ readCtx ctx ∨
      Constraint.factInState (.KD t') i ∈ readCtx ctx ∧
        nonTransparentHead registry D.transparent u = true) :
    ∃ X, checkReductionFromR registry refs D next ctx (.kdBeforeKu u i j) =
        some [next.case (X :: coerceAtSlot registry D.transparent u j) ctx] ∧
      (X = Constraint.ltIdx i j ∨
        (Constraint.conclusionAt (.KD t') i ∈ readCtx ctx →
          Constraint.observed (.KU u) j ∈ readCtx ctx ∧
            Constraint.conclusionAt (.KD u) i ∉ readCtx ctx ∧
            Constraint.factInState (.KD u) i ∈ readCtx ctx)) := by
  have hlog := logsKUAfter_of_mem (registry := registry) hoj (b := u) hu.symm
  have hconc := fun (hc : Constraint.conclusionAt (.KD t') i ∈ readCtx ctx) =>
    concludesKDAfter_of_mem (registry := registry) hc (b := u) hut.symm
  have hholds := fun (hc : Constraint.factInState (.KD t') i ∈ readCtx ctx) =>
    holdsKDAfter_of_mem (registry := registry) hc (b := u) hut.symm
  simp only [checkReductionFromR, hen]
  obtain ⟨X, hX, hXo⟩ := checkKdBeforeKu_eq (heads := D.transparent) (next := next) hlog
    (hkd.imp hconc fun h => ⟨hholds h.1, h.2⟩)
  exact ⟨X, hX, hXo.imp_right fun h hc => h (hconc hc)⟩

/-- **An ordering whose case is the order is accepted, with progress**, where the leaf lacks
the order: a recorded conclusion at `#i`, which the checker reads as the conclusion. -/
theorem accept_kdBeforeKu_order {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).res u =
      (Resolved.of registry (readCtx ctx)).res t')
    (hc : Constraint.conclusionAt (.KD t') i ∈ readCtx ctx)
    (hmis : ¬(Constraint.observed (.KU u) j ∈ readCtx ctx ∧
      Constraint.conclusionAt (.KD u) i ∉ readCtx ctx ∧
      Constraint.factInState (.KD u) i ∈ readCtx ctx))
    (hlt : Constraint.ltIdx i j ∉ readCtx ctx) :
    ∃ m', searchAccept registry refs D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨X, hX, hXo⟩ := kdBeforeKu_case (refs := refs) (next := next) hen hoj hu hut (.inl hc)
  obtain rfl : X = Constraint.ltIdx i j := hXo.resolve_right fun h => hmis (h hc)
  exact accept_of_progress hX
    (List.forall_mem_singleton.mpr (progresses_case List.mem_cons_self rfl hlt))

/-- **An ordering of a term of a `coerce` is accepted, with progress**, where the leaf lacks the
`coerce` at `#j` of the move's pattern. -/
theorem accept_kdBeforeKu_coerce {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).res u =
      (Resolved.of registry (readCtx ctx)).res t')
    (hkd : Constraint.conclusionAt (.KD t') i ∈ readCtx ctx ∨
      Constraint.factInState (.KD t') i ∈ readCtx ctx)
    (hnt : nonTransparentHead registry D.transparent u = true)
    (hnew : Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u) ∉ ctx) :
    ∃ m', searchAccept registry refs D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨X, hX, -⟩ := kdBeforeKu_case (refs := refs) (next := next) hen hoj hu hut
    (hkd.imp_right fun h => ⟨h, hnt⟩)
  have hcoerce : coerceAtSlot registry D.transparent u j =
      [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)] := by
    simp [coerceAtSlot, hnt]
  rw [hcoerce] at hX
  exact accept_of_progress hX (List.forall_mem_singleton.mpr
    (progresses_of_mem_node (List.mem_cons_of_mem _ List.mem_cons_self) rfl hnew))

/-- **The checker reads an ordering otherwise than the generator would mean it**: the leaf's
expansion has, under the move's pattern `u`, the `KU u` at `#j` and the `KD u` in the state at
`#i`, but not the conclusion `KD u` at `#i`, so that the checker would add, for a term of a
`coerce`, the `KD` in the state at `#j` where the move means the order after a conclusion at
`#i` (`checkKdBeforeKu_eq`).  The generator tests it (`misread`) and proposes the ordering under
the conclusion's pattern there. -/
def OrderMisread (rc : Ctx Sig) (u : Sig.GTermPattern) (i j : TimeMetaId) : Prop :=
  Constraint.observed (.KU u) j ∈ rc ∧ Constraint.conclusionAt (.KD u) i ∉ rc ∧
    Constraint.factInState (.KD u) i ∈ rc

/-- The Boolean the generator tests, that the checker would read a `KD` in the state at `#i`,
is `OrderMisread`. -/
theorem misread_iff {rc : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId} :
    (rc.contains (Constraint.observed (.KU u) j) && !rc.contains (.conclusionAt (.KD u) i) &&
        rc.contains (.factInState (.KD u) i)) = true ↔ OrderMisread rc u i j := by
  simp only [OrderMisread, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, by simpa using h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, by simpa using h₂⟩, h₃⟩

/-- **Every ordering the search proposes is accepted, with progress**: the checker reads the
`KU` and the `KD` as the generator means them (`kdBeforeKu_case`), and adds the order of the two
slots, which the leaf lacks (`accept_kdBeforeKu_order`), or the `coerce` at the slot of the
`KU`, which it lacks too (`accept_kdBeforeKu_coerce`): the generator proposes the move only
where one of them is missing, under the conclusion's own pattern where the recorded facts would
lead the checker to the `KD` in the state instead of the order (`OrderMisread`). -/
theorem accept_of_kdBeforeKuMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig}
    (h : m ∈ kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    ∃ m', searchAccept registry refs D next ctx m = some m' := by
  -- the resolution the moves read leaves a resolved pattern alone
  have hidem : ∀ p, (Resolved.of registry (readCtx ctx)).res
      ((Resolved.of registry (readCtx ctx)).res p) = (Resolved.of registry (readCtx ctx)).res p :=
    fun p => by rw [Resolved.of_res]; exact resolveN_ctxDefs_resolveN _ _ p
  unfold kdBeforeKuMoves at h
  simp only [SolvedForm.readCtx_idem] at h
  split at h
  · cases h
  rename_i hen
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hen
  split at h
  · cases h
  obtain ⟨⟨r, t, j⟩, hl, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨hoj, hρ⟩ := mem_logged hl
  -- the `coerce` at `#j` of `u`, if the context has it, is a `coerce` there with `KD u`
  have hnode : ∀ u, Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u) ∈ ctx →
      Constraint.ruleAt (AttackerRules.coerce Sig) j ∈ readCtx ctx ∧
        Constraint.factInState (.KD u) j ∈ readCtx ctx := fun u hn =>
    ⟨mem_readCtx_of_record hn (coerce_record u j).1,
      mem_readCtx_of_record hn (coerce_record u j).2⟩
  split at hm
  · -- a term no `coerce` is of: the order after a recorded conclusion
    obtain ⟨⟨r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨hk, hst⟩ := List.mem_filter.mp hk
    simp only [Bool.not_eq_true'] at hst
    obtain ⟨hρ', -, hc⟩ := mem_kds hk
    have hc := hc hst
    simp only [Option.ite_none_left_eq_some, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq, not_or, Decidable.not_not] at hm
    obtain ⟨⟨⟨rfl, hij⟩, hlt⟩, rfl⟩ := hm
    have hlt' : Constraint.ltIdx i j ∉ readCtx ctx := fun h' => hlt (List.contains_iff_mem.mpr h')
    split
    · -- under the conclusion's pattern: the checker reads the conclusion
      exact accept_kdBeforeKu_order hen hoj (hρ'.symm.trans hρ) rfl hc
        (fun h' => h'.2.1 hc) hlt'
    · rename_i hmis
      exact accept_kdBeforeKu_order hen hoj (by rw [hρ', hidem, ← hρ', hρ])
        (by rw [hρ', hidem]) hc (fun h' => hmis (misread_iff.mpr h')) hlt'
  · -- a term of a `coerce`
    rename_i hnt
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnt
    obtain ⟨⟨r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨hρ', hsk, hck⟩ := mem_kds hk
    -- the pattern before the switch, `t` or `r`: a term of a `coerce` that resolves to `r`
    have hpat : ∀ (c : Bool), (c = true → nonTransparentHead registry D.transparent t = true) →
        (Resolved.of registry (readCtx ctx)).res (if c = true then t else r) =
            (Resolved.of registry (readCtx ctx)).res t ∧
          nonTransparentHead registry D.transparent (if c = true then t else r) = true := by
      intro c hc
      split
      · exact ⟨rfl, hc ‹_›⟩
      · exact ⟨by rw [hρ, hidem], hnt⟩
    cases st with
    | true =>
        -- a `KD` in the state at `#i`: the case adds the `coerce`, which the leaf lacks
        have hF := hsk rfl
        simp only [Option.ite_none_left_eq_some, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
          ne_eq, beq_iff_eq, not_or, Decidable.not_not, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨⟨rfl, hij⟩, hdone, rfl⟩ := hm
        obtain ⟨hpu, hpnt⟩ := hpat (t' == t && nonTransparentHead registry D.transparent t)
          fun hc => by simp only [Bool.and_eq_true] at hc; exact hc.2
        refine accept_kdBeforeKu_coerce hen hoj hpu (by rw [hpu, ← hρ, hρ']) (.inr hF) hpnt
          fun hn => hdone ?_
        obtain ⟨hR, hF'⟩ := hnode _ hn
        simp only [List.contains_iff_mem.mpr hR, Bool.true_and]
        refine List.any_eq_true.mpr ⟨_, List.mem_filterMap.mpr ⟨_, hF', rfl⟩, ?_⟩
        dsimp only
        rw [hpu, ← hρ]
        simp
    | false =>
        have hC := hck rfl
        simp only [Option.ite_none_left_eq_some, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
          ne_eq, beq_iff_eq, not_or, Decidable.not_not, Bool.not_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨⟨rfl, hij⟩, hdone, rfl⟩ := hm
        obtain ⟨hpu, hpnt⟩ := hpat (t' == t && nonTransparentHead registry D.transparent t)
          fun hc => by simp only [Bool.and_eq_true] at hc; exact hc.2
        generalize (if (t' == t && nonTransparentHead registry D.transparent t) = true then t
          else r') = u₀ at hpu hpnt ⊢
        have hut : (Resolved.of registry (readCtx ctx)).res u₀ =
            (Resolved.of registry (readCtx ctx)).res t' := by rw [hpu, ← hρ, hρ']
        -- the leaf lacks the order where it has the `coerce` at `#j`
        have hlt : Constraint.ruleAt (AttackerRules.coerce Sig) j ∈ readCtx ctx →
            Constraint.ltIdx i j ∉ readCtx ctx := fun hR hl => hdone (by
          rw [List.contains_iff_mem.mpr hR, List.contains_iff_mem.mpr hl]; rfl)
        split
        · -- under the conclusion's pattern, where the step at `#j` is a `coerce`: the order
          rename_i hsw
          have hR := List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hsw).1
          exact accept_kdBeforeKu_order hen hoj (hρ'.symm.trans hρ) rfl hC (fun h' => h'.2.1 hC)
            (hlt hR)
        · -- under `u₀`: the `coerce`, where the leaf lacks it, else the order
          rename_i hsw
          by_cases hn : Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u₀) ∈
              ctx
          · obtain ⟨hR, -⟩ := hnode _ hn
            refine accept_kdBeforeKu_order hen hoj hpu hut hC (fun h' => hsw ?_) (hlt hR)
            rw [Bool.and_eq_true]
            exact ⟨List.contains_iff_mem.mpr hR, misread_iff.mpr h'⟩
          · exact accept_kdBeforeKu_coerce hen hoj hpu hut (.inl hC) hpnt hn

/-! ## Every logging the ordering needs -/

/-- **A sending of a received message that the ordering proposes is accepted, with progress**,
where every rule that concludes `In` is `isend`: the checker adds the message sent at a new slot
before, and the leaf has no sending of the term before the slot. -/
theorem accept_inLog {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hin : registry.inOnlyFromSendB = true)
    (hF : Constraint.factInState (.In t) s ∈ readCtx ctx)
    (hnot : sentBefore (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
      ((Resolved.of registry (readCtx ctx)).res t) s = false) :
    ∃ m', searchAccept registry refs D next ctx (.inLog t s) = some m' := by
  have hc : checkReductionFromR registry refs D next ctx (.inLog t s) =
      some [next.case [Constraint.observed (.K t) ⟨next.slot⟩,
        Constraint.factInState (.KU t) ⟨next.slot⟩, Constraint.ltIdx ⟨next.slot⟩ s] ctx] := by
    simp only [checkReductionFromR, checkReductionFrom, checkInLogReduction]
    have : ((RegistryEvidence.ofChecks registry).inOnlyFromSend &&
        ctx.expand.contains (.factInState (.In t) s)) = true := by
      simp only [Bool.and_eq_true]
      exact ⟨hin, by simpa [readCtx] using hF⟩
    rw [this]
    rfl
  refine accept_of_progress hc (List.forall_mem_singleton.mpr ?_)
  by_cases ho : Constraint.observed (.K t) ⟨next.slot⟩ ∈ readCtx ctx
  · refine progresses_case (k := Constraint.ltIdx ⟨next.slot⟩ s) (by simp) rfl fun hl => ?_
    have := List.any_eq_false.mp hnot (.K t, ⟨next.slot⟩)
      (List.mem_filterMap.mpr ⟨_, ho, rfl⟩)
    simp only [beq_self_eq_true, Bool.true_and, List.contains_iff_mem] at this
    exact this hl
  · exact progresses_case (by simp) rfl ho

/-- **Every logging the ordering proposes is accepted, with progress**, where every rule that
concludes `KU` logs it (`accept_kuLog`) and every rule that concludes `In` is `isend`
(`accept_inLog`). -/
theorem accept_of_orderLogMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig} (hku : registry.kuLoggedB = true)
    (hin : registry.inOnlyFromSendB = true)
    (h : m ∈ orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    ∃ m', searchAccept registry refs D next ctx m = some m' := by
  unfold orderLogMoves at h
  simp only [SolvedForm.readCtx_idem] at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨⟨F, s⟩, hF, hm⟩ := List.mem_filterMap.mp h
  dsimp only at hm
  split at hm
  · split at hm
    · rename_i hc
      cases hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact accept_kuLog hku (factInState_of_mem_factInStateList hF) hc.2
    · cases hm
  · split at hm
    · rename_i hc
      cases hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact accept_inLog hin (factInState_of_mem_factInStateList hF) hc.2
    · cases hm
  · cases hm

/-! ## A cycle of orderings

The leaf test closes a context whose orderings, read between the classes of its slots, have a
cycle (`cyclicOrder`), and it finds every one: an ordering on a cycle has one on the cycle before
it, so no round drops it (`cycleStep`), and within as many rounds as there are orderings the
rounds stop at a list each of whose orderings has one before it in the list. -/

/-- An ordering of `es` on a cycle: `es` leads from its later class back to its earlier one, in
zero or more orderings. -/
def OnCycle (es : List (Nat × Nat)) (e : Nat × Nat) : Prop :=
  e ∈ es ∧ Relation.ReflTransGen (fun a b => (a, b) ∈ es) e.2 e.1

/-- An ordering on a cycle has one on the cycle before it. -/
theorem OnCycle.pred {es : List (Nat × Nat)} {e : Nat × Nat} (h : OnCycle es e) :
    ∃ d, OnCycle es d ∧ d.2 = e.1 := by
  obtain ⟨he, hp⟩ := h
  rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨c, hc, hce⟩
  · exact ⟨e, ⟨he, hp⟩, heq.symm⟩
  · exact ⟨(c, e.1), ⟨hce, Relation.ReflTransGen.head he hc⟩, rfl⟩

/-- The rounds keep every ordering of a set each of whose orderings has one of the set before
it. -/
theorem mem_cycleCore {P : Nat × Nat → Prop} (hP : ∀ e, P e → ∃ d, P d ∧ d.2 = e.1) :
    ∀ (n : Nat) (es : List (Nat × Nat)), (∀ e, P e → e ∈ es) → ∀ e, P e → e ∈ cycleCore n es
  | 0, _, h => h
  | n + 1, es, h => by
      have hstep : ∀ e, P e → e ∈ cycleStep es := fun e he => by
        obtain ⟨d, hd, hde⟩ := hP e he
        exact List.mem_filter.mpr ⟨h e he, List.any_eq_true.mpr ⟨d, h d hd, by simp [hde]⟩⟩
      simp only [cycleCore]
      split
      · exact h
      · exact mem_cycleCore hP n _ hstep

/-- Within as many rounds as there are orderings, the rounds stop at a list each of whose
orderings has one before it in the list. -/
theorem cycleCore_closed :
    ∀ (n : Nat) (es : List (Nat × Nat)), es.length ≤ n →
      ∀ e ∈ cycleCore n es, ∃ d ∈ cycleCore n es, d.2 = e.1
  | 0, es, h => by
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
      simp [cycleCore]
  | n + 1, es, h => by
      simp only [cycleCore]
      split
      · rename_i heq
        have hall := List.length_filter_eq_length_iff.mp (beq_iff_eq.mp heq)
        intro e he
        obtain ⟨d, hd, hde⟩ := List.any_eq_true.mp (hall e he)
        exact ⟨d, hd, beq_iff_eq.mp hde⟩
      · rename_i hne
        have hlt : (cycleStep es).length < es.length :=
          Nat.lt_of_le_of_ne (List.length_filter_le _ _) fun h' => hne (beq_iff_eq.mpr h')
        exact cycleCore_closed n _ (by omega)

/-- **The leaf test finds a cycle of orderings**: where the context orders the class `a` before
the class `b`, and leads back from `b` to `a` in zero or more of its orderings, `cyclicOrder`
closes it. -/
theorem cyclicOrder_of_cycle {ctx : Ctx Sig} {a b : Nat} (hab : (a, b) ∈ classOrderings ctx)
    (hba : Relation.ReflTransGen (fun x y => (x, y) ∈ classOrderings ctx) b a) :
    cyclicOrder ctx = true := by
  have hmem := mem_cycleCore (P := OnCycle (classOrderings ctx)) (fun _ h => h.pred)
    (classOrderings ctx).length (classOrderings ctx) (fun _ h => h.1) (a, b) ⟨hab, hba⟩
  have hcl := cycleCore_closed _ (classOrderings ctx) (Nat.le_refl _)
  unfold cyclicOrder
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq]
  exact ⟨List.ne_nil_of_mem hmem, hcl⟩

/-- An ordering of two slots is one of the context's orderings between their classes. -/
theorem mem_classOrderings {ctx : Ctx Sig} {s t : TimeMetaId} (h : Constraint.ltIdx s t ∈ ctx) :
    (classRep (slotClasses ctx) s.val, classRep (slotClasses ctx) t.val) ∈ classOrderings ctx :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- **The context orders `#j` before `#i`, or with it**: from the class of `#j` it leads to the
class of `#i` in zero or more of its orderings between classes (`classOrderings`). -/
def OrderedBefore (ctx : Ctx Sig) (j i : TimeMetaId) : Prop :=
  Relation.ReflTransGen (fun a b => (a, b) ∈ classOrderings ctx)
    (classRep (slotClasses ctx) j.val) (classRep (slotClasses ctx) i.val)

/-! ## A `KD` concluded after a `KU` of its term

Where no ordering move is pending, a recorded conclusion `KD` of a term that is no application
the criteria's evidence calls non-transparent, a message variable say, comes before every
logging of its `KU` at another slot (`ltIdx_of_kdBeforeKuMoves_nil`), and every `KU` of it in a
state has a logging before it (`kuLoggedBefore_of_orderLogMoves_nil`).  So a leaf that orders such
a `KU` before the conclusion, or with it, has a cycle of orderings, which the leaf test closes
(`cyclicOrder_of_kuBeforeKD`).  This is Tamarin's forbidden chain from a message variable, a
`KD(x)` concluded after a `KU(x)` (`hasForbiddenChain`, `Contradictions.hs`), which its
simplifier's ordering (N6) and `Cyclic` close as well. -/

/-- **Where no ordering is pending, a recorded conclusion comes before every logging of the
`KU` of its term at another slot**, for a term that is no non-transparent application: the
context orders the two slots. -/
theorem ltIdx_of_kdBeforeKuMoves_nil {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : Constraint.conclusionAt (.KD u) i ∈ readCtx ctx)
    (hj : Constraint.observed (.KU a) j ∈ readCtx ctx)
    (hua : (Resolved.of registry (readCtx ctx)).res a = (Resolved.of registry (readCtx ctx)).res u)
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx ctx)).res u) = false)
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx ctx := by
  have hk : ((Resolved.of registry (readCtx ctx)).res u, u, i, false) ∈
      (readCtx ctx).filterMap fun c => match c with
        | .factInState (.KD t) i => some ((Resolved.of registry (readCtx ctx)).res t, t, i, true)
        | .conclusionAt (.KD t) i =>
            some ((Resolved.of registry (readCtx ctx)).res t, t, i, false)
        | _ => none :=
    List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  unfold kdBeforeKuMoves at h
  simp only [SolvedForm.readCtx_idem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
  simp only [hua, hnt, Bool.not_false, ↓reduceIte] at hl
  have hn := List.filterMap_eq_nil_iff.mp hl _ (List.mem_filter.mpr ⟨hk, rfl⟩)
  simp only at hn
  split at hn
  · rename_i hcond
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false,
      false_or] at hcond
    rcases hcond with heq | hcont
    · exact absurd heq hij
    · exact List.contains_iff_mem.mp hcont
  · cases hn

/-- **Where no logging the ordering needs is pending, a `KU` in a state of a term whose `KD` a
step concludes has a logging before it**: the context logs the `KU` of a pattern that resolves
alike at a slot it orders before. -/
theorem kuLoggedBefore_of_orderLogMoves_nil {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} (hen : D.kdBeforeKu = true)
    (h : orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [])
    {u a : Sig.GTermPattern} {i s : TimeMetaId}
    (hc : Constraint.conclusionAt (.KD u) i ∈ readCtx ctx)
    (hF : Constraint.factInState (.KU a) s ∈ readCtx ctx)
    (hua : (Resolved.of registry (readCtx ctx)).res a =
      (Resolved.of registry (readCtx ctx)).res u) :
    ∃ b p, Constraint.observed (.KU b) p ∈ readCtx ctx ∧
      (Resolved.of registry (readCtx ctx)).res b = (Resolved.of registry (readCtx ctx)).res u ∧
      Constraint.ltIdx p s ∈ readCtx ctx := by
  have hk : (Resolved.of registry (readCtx ctx)).res u ∈
      (readCtx ctx).filterMap fun c => match c with
        | .conclusionAt (.KD t) _ => some ((Resolved.of registry (readCtx ctx)).res t)
        | _ => none :=
    List.mem_filterMap.mpr ⟨_, hc, rfl⟩
  unfold orderLogMoves at h
  simp only [SolvedForm.readCtx_idem, hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hn := List.filterMap_eq_nil_iff.mp h _ (List.mem_filterMap.mpr ⟨_, hF, rfl⟩)
  dsimp only at hn
  split at hn
  · cases hn
  rename_i hcond
  simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, Bool.not_eq_false] at hcond
  have hlog := hcond (List.contains_iff_mem.mpr (by rw [hua]; exact hk))
  obtain ⟨⟨r, b, p⟩, hl, hcond⟩ := List.any_eq_true.mp hlog
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hob, hrb⟩ := mem_logged hl
  exact ⟨b, p, hob, hrb ▸ hcond.1.trans hua, List.contains_iff_mem.mp hcond.2⟩

/-- **A `KU` of a term that the leaf orders before a step concluding its `KD`** (Tamarin's
forbidden chain, for a message variable): the leaf records the conclusion `KD u` at `#i`, and
logs the `KU` of a pattern that resolves alike at a slot `#j` other than `#i`, or has it in a
state at `#j`, and orders `#j` before `#i`, or with it (`OrderedBefore`). -/
def KUBeforeKD (registry : GRuleRegistry Sig) (rc : Ctx Sig) (t : Sig.GTermPattern) : Prop :=
  ∃ u i a j, Constraint.conclusionAt (.KD u) i ∈ rc ∧
    (Resolved.of registry rc).res u = (Resolved.of registry rc).res t ∧
    (Resolved.of registry rc).res a = (Resolved.of registry rc).res t ∧
    (Constraint.observed (.KU a) j ∈ rc ∧ j ≠ i ∨ Constraint.factInState (.KU a) j ∈ rc) ∧
    OrderedBefore rc j i

/-- **A `KD` concluded after a `KU` of its term closes the leaf**, where no ordering move is
pending and the term is no non-transparent application: the ordering of the conclusion before
the logging of the `KU` (`ltIdx_of_kdBeforeKuMoves_nil`), or before the logging that comes before
the `KU` in a state (`kuLoggedBefore_of_orderLogMoves_nil`), closes a cycle with the orderings
that lead from the `KU` back to the conclusion. -/
theorem cyclicOrder_of_kuBeforeKD {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [])
    (hlogs : orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx)) = [])
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx ctx)).res t) = false)
    (h : KUBeforeKD registry (readCtx ctx) t) :
    cyclicOrder (readCtx ctx) = true := by
  obtain ⟨u, i, a, j, hc, hut, hat, hku, hb⟩ := h
  rw [← hut] at hnt hat
  -- a logging at another slot than `#i` that the leaf orders before `#i`: the order of `#i`
  -- before it closes a cycle
  have logged : ∀ b p, Constraint.observed (.KU b) p ∈ readCtx ctx →
      (Resolved.of registry (readCtx ctx)).res b = (Resolved.of registry (readCtx ctx)).res u →
      p ≠ i → OrderedBefore (readCtx ctx) p i → cyclicOrder (readCtx ctx) = true :=
    fun _ _ hp hbu hpi hpb => cyclicOrder_of_cycle
      (mem_classOrderings (ltIdx_of_kdBeforeKuMoves_nil hen hmoves hc hp hbu hnt (Ne.symm hpi)))
      hpb
  rcases hku with ⟨hj, hji⟩ | hF
  · exact logged a j hj hat hji hb
  · obtain ⟨b, p, hp, hbu, hlt⟩ := kuLoggedBefore_of_orderLogMoves_nil hen hlogs hc hF hat
    by_cases hpi : p = i
    · subst hpi
      exact cyclicOrder_of_cycle (mem_classOrderings hlt) hb
    · exact logged b p hp hbu hpi (Relation.ReflTransGen.head (mem_classOrderings hlt) hb)

end Tamalean.Core.Refutation.Search
