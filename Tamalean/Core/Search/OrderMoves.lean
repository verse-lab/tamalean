import Tamalean.Core.Search.EagerMoves

/-!
# The ordering moves the search has at a leaf that is not solved

The solved check fails a leaf with a pending ordering (`Failure.unordered`) when the eager moves
of deconstruction before construction, read after its definitions, are not done: the order of a
`KD` before a logging of its `KU` (`kdBeforeKuMoves`), and the logging a `KU` or a received
message needs for that order (`orderLogMoves`).  Where the search has no move the check reads
the leaf as it is, so it calls these generators as the search does (`eagerMoves`); this file
shows that the search accepts every move they propose, with progress
(`acceptR_of_kdBeforeKuMoves`, `acceptR_of_orderLogMoves`).

* **An ordering** (`kdBeforeKu`) adds the order of a recorded conclusion `KD` before the slot of
  the `KU`, or the `KD` in the state there, with the `coerce` of a term of one; the generator
  proposes it only where the leaf lacks one of them, and under a pattern that the checker reads
  as the generator means it (`checkKdBeforeKu_eq`): the checker reads the facts as recorded
  before it reads them after the definitions, and the generator takes the conclusion's own
  pattern where the recorded ones would mislead it.
* **A logging** (`kuLog`, `inLog`) adds the `KU` logged, or the message sent, at a new slot
  before the reachable one, where the registry's evidence allows it; the leaf has no such
  logging or sending before the slot, so it lacks one of the two.
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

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

/-- What a node of a context records is in the context's expansion. -/
theorem mem_readCtx_of_record {ctx : Ctx Sig} {s : TimeMetaId} {n : Checker.Node Sig}
    {c : Constraint Sig} (h : Constraint.node s n ∈ ctx) (hc : c ∈ n.record s) :
    c ∈ readCtx ctx := by
  simp only [readCtx, Ctx.expand]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨_, h, rfl⟩)]
  exact List.mem_flatMap.mpr ⟨_, h, hc⟩

/-- The `coerce` of `u` records its rule and its premise `KD u` at its slot. -/
theorem coerce_record (u : Sig.GTermPattern) (j : TimeMetaId) :
    Constraint.ruleAt (AttackerRules.coerce Sig) j ∈
        (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).record j ∧
      Constraint.factInState (.KD u) j ∈
        (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).record j := by
  refine ⟨by simp [Node.record, Node.ofSubst], ?_⟩
  simp [Node.record, Node.ofSubst, Node.premises, AttackerRules.coerce, Node.paramCeil,
    Node.σ, Node.recordPremise, GFactPattern.subst]

/-- A case whose new constraints include a node the context lacks progresses. -/
theorem progresses_of_node {ctx rc new : Ctx Sig} {next : Supply} {k : Constraint Sig}
    (hk : k ∈ new) (hn : k.isNode = true) (hr : k ∉ ctx) :
    progresses ctx [next.case new ctx] rc = true := by
  simp only [progresses, Supply.case, List.length_append, Nat.add_sub_cancel, List.take_left',
    List.any_cons, List.any_nil, Bool.or_false, List.any_eq_true]
  exact ⟨k, hk, by simp [hn, hr]⟩

/-! ## The checker's case of an ordering -/

/-- **The case the checker gives an ordering** of a `KU u` at `#j` after a `KD` at `#i`, both
read after the definitions: the order of the two slots, or the `KD` in the state at `#j`, with
the `coerce` of a term of one.  It is the order where the context records a conclusion `KD` at
`#i` after the definitions, unless the context has, as recorded, the `KU u` at `#j` and the
`KD u` in the state at `#i` but not the conclusion `KD u` there: the checker reads the facts as
recorded first. -/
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
          ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true) :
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
      rcases hkd with hkd | hkd
      · rw [hkd] at hc; cases hc
      · simp only [hkd, ↓reduceIte]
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
          List.contains_iff_mem.mp hs⟩⟩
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
logged at `#j` and to that of a `KD` at `#i`, a recorded conclusion or in a state: the order of
the two slots, or, where the context has, as recorded, the `KU u` at `#j` and the `KD u` in the
state at `#i` but not the conclusion `KD u` there, the `KD` in the state at `#j`; with the
`coerce` of a term of one. -/
theorem kdBeforeKu_case {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).res u =
      (Resolved.of registry (readCtx ctx)).res t')
    (hkd : Constraint.conclusionAt (.KD t') i ∈ readCtx ctx ∨
      Constraint.factInState (.KD t') i ∈ readCtx ctx) :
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
    (hkd.imp hconc hholds)
  exact ⟨X, hX, hXo.imp_right fun h hc => h (hconc hc)⟩

/-- **An ordering whose case is the order is accepted, with progress**, where the leaf lacks
the order: a recorded conclusion at `#i`, which the checker reads as the conclusion. -/
theorem acceptR_kdBeforeKu_order {registry : GRuleRegistry Sig}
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
    (acceptR registry refs D next ctx (readCtx ctx) (.kdBeforeKu u i j)).isSome = true := by
  obtain ⟨X, hX, hXo⟩ := kdBeforeKu_case (refs := refs) (next := next) hen hoj hu hut (.inl hc)
  obtain rfl : X = Constraint.ltIdx i j := hXo.resolve_right fun h => hmis (h hc)
  exact acceptR_of_single hX (progresses_of_mem List.mem_cons_self rfl hlt)

/-- **An ordering of a term of a `coerce` is accepted, with progress**, where the leaf lacks the
`coerce` at `#j` of the move's pattern. -/
theorem acceptR_kdBeforeKu_coerce {registry : GRuleRegistry Sig}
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
    (acceptR registry refs D next ctx (readCtx ctx) (.kdBeforeKu u i j)).isSome = true := by
  obtain ⟨X, hX, -⟩ := kdBeforeKu_case (refs := refs) (next := next) hen hoj hu hut hkd
  have hcoerce : coerceAtSlot registry D.transparent u j =
      [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)] := by
    simp [coerceAtSlot, hnt]
  rw [hcoerce] at hX
  exact acceptR_of_single hX
    (progresses_of_node (List.mem_cons_of_mem _ List.mem_cons_self) rfl hnew)

/-- The Boolean the generator tests, that the checker would read a `KD` in the state at `#i`,
is the condition `kdBeforeKu_case` names. -/
theorem misread_iff {rc : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId} :
    (rc.contains (Constraint.observed (.KU u) j) && !rc.contains (.conclusionAt (.KD u) i) &&
        rc.contains (.factInState (.KD u) i)) = true ↔
      (Constraint.observed (.KU u) j ∈ rc ∧ Constraint.conclusionAt (.KD u) i ∉ rc ∧
        Constraint.factInState (.KD u) i ∈ rc) := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨h₁, by simpa using h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, by simpa using h₂⟩, h₃⟩

/-- **Every ordering the search proposes is accepted, with progress**: the checker reads the
`KU` and the `KD` as the generator means them (`kdBeforeKu_case`), and adds the order of the two
slots, which the leaf lacks (`acceptR_kdBeforeKu_order`), or the `coerce` at the slot of the
`KU`, which it lacks too (`acceptR_kdBeforeKu_coerce`): the generator proposes the move only
where one of them is missing, under the conclusion's own pattern where the recorded facts would
lead the checker to the `KD` in the state instead of the order. -/
theorem acceptR_of_kdBeforeKuMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig}
    (h : m ∈ kdBeforeKuMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  -- the resolution the moves read leaves a resolved pattern alone
  have hidem : ∀ p, (Resolved.of registry (readCtx ctx)).res
      ((Resolved.of registry (readCtx ctx)).res p) = (Resolved.of registry (readCtx ctx)).res p :=
    fun p => by rw [Resolved.of_res]; exact resolveN_ctxDefs_resolveN _ _ p
  unfold kdBeforeKuMoves at h
  simp only [readCtx_idem] at h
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
    · exact acceptR_kdBeforeKu_order hen hoj (hρ'.symm.trans hρ) rfl hc
        (fun h' => h'.2.1 hc) hlt'
    · rename_i hmis
      exact acceptR_kdBeforeKu_order hen hoj (by rw [hρ', hidem, ← hρ', hρ])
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
        refine acceptR_kdBeforeKu_coerce hen hoj hpu (by rw [hpu, ← hρ, hρ']) (.inr hF) hpnt
          fun hn => hdone ?_
        obtain ⟨hR, hF'⟩ := hnode _ hn
        rw [List.contains_iff_mem.mpr hR, Bool.true_and]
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
          exact acceptR_kdBeforeKu_order hen hoj (hρ'.symm.trans hρ) rfl hC (fun h' => h'.2.1 hC)
            (hlt hR)
        · -- under `u₀`: the `coerce`, where the leaf lacks it, else the order
          rename_i hsw
          by_cases hn : Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u₀) ∈
              ctx
          · obtain ⟨hR, -⟩ := hnode _ hn
            refine acceptR_kdBeforeKu_order hen hoj hpu hut hC (fun h' => hsw ?_) (hlt hR)
            rw [Bool.and_eq_true]
            exact ⟨List.contains_iff_mem.mpr hR, misread_iff.mpr h'⟩
          · exact acceptR_kdBeforeKu_coerce hen hoj hpu hut (.inl hC) hpnt hn

/-! ## Every logging the ordering needs -/

/-- **A sending of a received message that the ordering proposes is accepted, with progress**,
where every rule that concludes `In` is `isend`: the checker adds the message sent at a new slot
before, and the leaf has no sending of the term before the slot. -/
theorem acceptR_inLog {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t : Sig.GTermPattern} {s : TimeMetaId}
    (hin : registry.inOnlyFromSendB = true)
    (hF : Constraint.factInState (.In t) s ∈ readCtx ctx)
    (hnot : sentBefore (Resolved.of registry (readCtx ctx)).res (readCtx ctx)
      ((Resolved.of registry (readCtx ctx)).res t) s = false) :
    (acceptR registry refs D next ctx (readCtx ctx) (.inLog t s)).isSome = true := by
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
  refine acceptR_of_single hc ?_
  by_cases ho : Constraint.observed (.K t) ⟨next.slot⟩ ∈ readCtx ctx
  · refine progresses_of_mem (k := Constraint.ltIdx ⟨next.slot⟩ s) (by simp) rfl fun hl => ?_
    have := List.any_eq_false.mp hnot (.K t, ⟨next.slot⟩)
      (List.mem_filterMap.mpr ⟨_, ho, rfl⟩)
    simp only [beq_self_eq_true, Bool.true_and, List.contains_iff_mem] at this
    exact this hl
  · exact progresses_of_mem (by simp) rfl ho

/-- **Every logging the ordering proposes is accepted, with progress**, where every rule that
concludes `KU` logs it (`acceptR_kuLog`) and every rule that concludes `In` is `isend`
(`acceptR_inLog`). -/
theorem acceptR_of_orderLogMoves {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {m : Reduction Sig} (hku : registry.kuLoggedB = true)
    (hin : registry.inOnlyFromSendB = true)
    (h : m ∈ orderLogMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    (acceptR registry refs D next ctx (readCtx ctx) m).isSome = true := by
  unfold orderLogMoves at h
  simp only [readCtx_idem] at h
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
      exact acceptR_kuLog hku (factInState_of_mem_factInStateList hF) hc.2
    · cases hm
  · split at hm
    · rename_i hc
      cases hm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact acceptR_inLog hin (factInState_of_mem_factInStateList hF) hc.2
    · cases hm
  · cases hm

end Tamalean.Core.Refutation.Search
