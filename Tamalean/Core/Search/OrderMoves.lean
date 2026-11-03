module

import Tamalean.Core.Search.EagerMoves
public import Tamalean.Core.Search.FormulaMoves
import Tamalean.Core.Proof.Checker.RedundancyCheckerSound
import Tamalean.Core.Search.AttackerMoves
import Tamalean.Core.Search.Resolution
import Tamalean.Core.Search.GraphProgress
import Tamalean.Core.Proof.Constraints.OpenEqualitySound
import Tamalean.Core.Search.Invariant.Shape

/-!
# The ordering moves the search has at a leaf that is not solved

The solved check fails a leaf with a pending ordering (`Failure.unordered`) when the eager moves
of deconstruction before construction, read after its definitions, are not done: the order of a
`KD` before a logging of its `KU` (`kdBeforeKuMoves`).  The check calls this generator on the
leaf's expansion as the search does (`eagerMoves`); this file shows that the search accepts every
move it proposes, with progress (`accept_of_kdBeforeKuMoves`).

An ordering (`kdBeforeKu`) adds the order of a node's conclusion `KD` before the slot of the `KU`,
or, for a `KD` in a state (a premise of a node), the `coerce` at the slot of the `KU` of a term of
one, whose premise is a `KD` there; the generator proposes it only where the leaf lacks it, and
under a pattern that the checker reads as the generator means it (`checkKdBeforeKu_eq`): the checker
reads the facts as recorded before it reads them after the definitions, and the generator takes the
conclusion's own pattern where the recorded ones would mislead it (`OrderMisread`).

Where none is pending, a leaf that orders a `KU` of a message variable before a step it
records concluding the variable's `KD`, or with it, is closed: its orderings have a cycle
(`cyclicOrder_of_kuBeforeKD`), which the leaf test finds (`cyclicOrder_of_cycle`).  This is
Tamarin's forbidden chain from a message variable, the cycle the walk of the solved check's
failure `kdOfVariable` ends in (`VariableWalk.lean`).
-/

public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open AttackerMoves FormulaMoves

variable {Sig : GProtocolSignature}

/-- The ordering moves are eager moves, where the criteria merge logged `KU`. -/
theorem mem_eagerMoves_of_order {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (hD : D.kuUnique = true)
    (h : r ∈ kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx)))
    (hck : r.dataChecked = true) :
    r ∈ eagerMoves registry D ctx := by
  unfold eagerMoves
  simp only [hD, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine List.mem_filter.mpr ⟨?_, hck⟩
  rw [List.mem_append, List.mem_append]
  exact .inl (.inr h)

/-! ## What a node of the context records -/

/-- The `coerce` of `u` has the premise `KD u`. -/
theorem coerce_premise (u : Sig.GTermPattern) :
    GFactPattern.KD u ∈ (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).premises := by
  simp [Node.ofSubst, Node.premises, AttackerRules.coerce, Node.paramCeil, Node.σ,
    GFactPattern.subst]

/-! ## The checker's case of an ordering -/

/-- **The case the checker gives an ordering** of a `KU u` at `#j` after a `KD` at `#i`, both
read after the definitions: the order of the two slots, or, for a term of a `coerce`, nothing
more; with the `coerce` of a term of one.  It is the order where the context
records a conclusion `KD` at `#i` after the definitions, unless the context has, as recorded,
the `KU u` at `#j` and a node with the premise `KD u` at `#i` but not the conclusion `KD u`
there: the checker reads the facts as recorded first. -/
theorem checkKdBeforeKu_eq {registry : GRuleRegistry Sig} {heads : List (Sig.FunSym × Nat)}
    {next : Supply} {ctx : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId}
    (hlog : logsKUModulo registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) u) j = true)
    (hkd : concludesKDAfter registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1)) ctx
        (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true ∨
      holdsKDAfter registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1)) ctx
        (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true ∧
        nonTransparentHead registry heads u = true) :
    ∃ pre : Ctx Sig, checkKdBeforeKuReduction registry true heads next ctx u i j =
        some [next.case (pre ++ coerceAtSlot registry heads u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        (concludesKDAfter registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1)) ctx
            (resolveN (ctxDefs registry.theory ctx.expand)
              ((ctxDefs registry.theory ctx.expand).length + 1) u) i = true →
          Constraint.observed (.KU u) j ∈ ctx.expand ∧
            ctx.hasConclusion (.KD u) i = false ∧
            ctx.hasPremise (.KD u) i = true ∧ nonTransparentHead registry heads u = true)) := by
  have after : ∃ pre : Ctx Sig, kdBeforeKuAfter registry heads next ctx u i j =
      some [next.case (pre ++ coerceAtSlot registry heads u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        concludesKDAfter registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
          ((ctxDefs registry.theory ctx.expand).length + 1)) ctx
          (resolveN (ctxDefs registry.theory ctx.expand)
            ((ctxDefs registry.theory ctx.expand).length + 1) u) i = false) := by
    unfold kdBeforeKuAfter
    simp only [hlog, ↓reduceIte]
    split
    · exact ⟨[Constraint.ltIdx i j], rfl, .inl rfl⟩
    · rename_i hc
      simp only [Bool.not_eq_true] at hc
      rcases hkd with hkd | ⟨hkd, hnt⟩
      · rw [hkd] at hc; cases hc
      · simp only [hkd, hnt, Bool.and_self, ↓reduceIte]
        exact ⟨[], rfl, .inr hc⟩
  unfold checkKdBeforeKuReduction
  simp only [↓reduceIte]
  split
  · rename_i hku
    split
    · exact ⟨[Constraint.ltIdx i j], rfl, .inl rfl⟩
    · rename_i hc
      split
      · rename_i hs
        exact ⟨[], rfl, .inr fun _ => ⟨List.contains_iff_mem.mp hku, Bool.eq_false_iff.mpr hc,
          ((Bool.and_eq_true _ _).mp hs).2, ((Bool.and_eq_true _ _).mp hs).1⟩⟩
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

/-- **A `KD` the ordering moves read** (`kdRecords`) is in a state, a premise of a node, or a
conclusion of a node, with what its pattern resolves to. -/
theorem mem_kdRecords {v : Resolved Sig} {ctx : Ctx Sig} {ρ t : Sig.GTermPattern}
    {i : TimeMetaId} {st : Bool} (h : (ρ, t, i, st) ∈ kdRecords v ctx) :
    ρ = v.res t ∧ (st = true → ctx.hasPremise (.KD t) i = true) ∧
      (st = false → ctx.hasConclusion (.KD t) i = true) := by
  obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.mp h
  cases c with
  | node s n =>
      rcases List.mem_append.mp hcs with hcs | hcs
      · obtain ⟨F, hF, hFs⟩ := List.mem_filterMap.mp hcs
        cases F <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hFs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hFs
        exact ⟨rfl, fun _ => hasPremise_of_mem hc hF, nofun⟩
      · obtain ⟨F, hF, hFs⟩ := List.mem_filterMap.mp hcs
        cases F <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hFs
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hFs
        exact ⟨rfl, nofun, fun _ => hasConclusion_of_mem hc hF⟩
  | _ => cases hcs

/-- A premise `KD` of a node is one the ordering moves read, in a state. -/
theorem kdRecords_of_premise {v : Resolved Sig} {ctx : Ctx Sig} {s : TimeMetaId}
    {n : Node Sig} {u : Sig.GTermPattern} (hn : Constraint.node s n ∈ ctx)
    (hu : GFactPattern.KD u ∈ n.premises) : (v.res u, u, s, true) ∈ kdRecords v ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hu, rfl⟩)⟩

/-- A conclusion `KD` of a node is one the ordering moves read. -/
theorem kdRecords_of_conclusion {v : Resolved Sig} {ctx : Ctx Sig} {u : Sig.GTermPattern}
    {i : TimeMetaId} (h : ctx.hasConclusion (.KD u) i = true) :
    (v.res u, u, i, false) ∈ kdRecords v ctx := by
  obtain ⟨n, hn, hF⟩ := exists_of_hasConclusion h
  exact List.mem_flatMap.mpr ⟨_, hn, List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, hF, rfl⟩)⟩

/-- The context has at `#i`, in a state, the `KD` of a pattern its definitions resolve as
`a`: a node there has it as a premise. -/
theorem holdsKDAfter_of_mem {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId}
    (h : ctx.hasPremise (.KD a) i = true)
    (hab : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res a)
      ((Resolved.of registry (readCtx ctx)).res b) = true) :
    holdsKDAfter registry.theory (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) b) i = true := by
  rw [Resolved.of_res] at hab
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      refine List.any_eq_true.mpr ⟨_, hc, ?_⟩
      simp only [decide_true, Bool.true_and]
      exact List.any_eq_true.mpr ⟨_, hF, hab⟩
  | _ => simp at hb

/-- **The checker reads an ordering otherwise than the generator would mean it**: the leaf's
expansion has, under the move's pattern `u`, the `KU u` at `#j`, and a node of the leaf the
premise `KD u` at `#i`, but no node there the conclusion `KD u`, so that the checker
would add, for a term of a `coerce`, the `coerce` alone where the move means the order after a
conclusion at `#i` (`checkKdBeforeKu_eq`).  The generator tests it (`misread`) and proposes the
ordering under the conclusion's pattern there. -/
def OrderMisread (ctx : Ctx Sig) (u : Sig.GTermPattern) (i j : TimeMetaId) : Prop :=
  Constraint.observed (.KU u) j ∈ readCtx ctx ∧ ctx.hasConclusion (.KD u) i = false ∧
    ctx.hasPremise (.KD u) i = true

/-- The Boolean the generator tests, that the checker would read a `KD` in the state at `#i`,
is `OrderMisread`. -/
theorem misread_iff {ctx : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId} :
    ((readCtx ctx).contains (Constraint.observed (.KU u) j) &&
        !ctx.hasConclusion (.KD u) i && ctx.hasPremise (.KD u) i) = true ↔
      OrderMisread ctx u i j := by
  simp only [OrderMisread, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    and_assoc]

/-- **The checker's case of an ordering** under a pattern `u` that resolves, modulo the theory,
to that of a `KU` logged at `#j` and to that of a `KD` at `#i`, a conclusion of a node, or a
premise of a node where `u` is a term of a `coerce`: the order of the two slots, or, where the
context has, as recorded, the `KU u` at `#j` and a node with the premise `KD u` at `#i` but not
the conclusion `KD u` there, and `u` is a term of a `coerce`, nothing more; with the `coerce` of
a term of one. -/
theorem kdBeforeKu_case {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t)
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hut : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t')
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hkd : ctx.hasConclusion (.KD t') i = true ∨
      ctx.hasPremise (.KD t') i = true ∧
        nonTransparentHead registry D.transparent u = true) :
    ∃ pre : Ctx Sig, checkReductionFromR registry D next ctx (.kdBeforeKu u i j) =
        some [next.case (pre ++ coerceAtSlot registry D.transparent u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        (ctx.hasConclusion (.KD t') i = true →
          OrderMisread ctx u i j ∧ nonTransparentHead registry D.transparent u = true)) := by
  have hlog := logsKUModulo_of_mem (registry := registry) hoj (b := u) hu
  have hconc := fun (hc : ctx.hasConclusion (.KD t') i = true) =>
    concludesKDAfter_of_mem (registry := registry) hc (b := u) hut
  have hholds := fun (hc : ctx.hasPremise (.KD t') i = true) =>
    holdsKDAfter_of_mem (registry := registry) hc (b := u) hut
  simp only [checkReductionFromR, hen]
  obtain ⟨X, hX, hXo⟩ := checkKdBeforeKu_eq (heads := D.transparent) (next := next) hlog
    (hkd.imp hconc fun h => ⟨hholds h.1, h.2⟩)
  exact ⟨X, hX, hXo.imp_right fun h hc => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h (hconc hc)
    exact ⟨⟨h₁, h₂, h₃⟩, h₄⟩⟩

/-- **An ordering whose case is the order is accepted, with progress**, where the leaf lacks
the order: a conclusion of a node at `#i`, which the checker reads as the conclusion. -/
theorem accept_kdBeforeKu_order {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t)
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hut : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t')
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hc : ctx.hasConclusion (.KD t') i = true)
    (hmis : OrderMisread ctx u i j → nonTransparentHead registry D.transparent u = false)
    (hlt : Constraint.ltIdx i j ∉ readCtx ctx) :
    ∃ m', searchAccept registry D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨pre, hX, hXo⟩ := kdBeforeKu_case (next := next) hen hoj hu hut (.inl hc)
  obtain rfl : pre = [Constraint.ltIdx i j] := hXo.resolve_right fun h => by
    obtain ⟨h₁, h₂⟩ := h hc
    rw [hmis h₁] at h₂
    cases h₂
  exact accept_of_progress hX (List.forall_mem_singleton.mpr
    (progresses_case (List.mem_append_left _ (List.mem_singleton_self _)) rfl hlt))

/-- **An ordering of a term of a `coerce` is accepted, with progress**, where the leaf lacks the
`coerce` at `#j` of the move's pattern. -/
theorem accept_kdBeforeKu_coerce {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t)
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hut : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t')
      ((Resolved.of registry (readCtx ctx)).res u) = true)
    (hkd : ctx.hasConclusion (.KD t') i = true ∨
      ctx.hasPremise (.KD t') i = true)
    (hnt : nonTransparentHead registry D.transparent u = true)
    (hnew : Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u) ∉ ctx) :
    ∃ m', searchAccept registry D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨pre, hX, -⟩ := kdBeforeKu_case (next := next) hen hoj hu hut
    (hkd.imp_right fun h => ⟨h, hnt⟩)
  have hcoerce : coerceAtSlot registry D.transparent u j =
      [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)] := by
    simp [coerceAtSlot, hnt]
  rw [hcoerce] at hX
  exact accept_of_progress hX (List.forall_mem_singleton.mpr
    (progresses_of_mem_node (List.mem_append_right _ (List.mem_singleton_self _)) rfl hnew))

/-- **The keys of the ordering moves**: a `KU` the moves read and a `KD` they read have one key
at the moves' offset only where their terms are equal as open terms, so one modulo the theory
(`keyAt_eq_iff`). -/
theorem sameModulo_of_kdKey {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {r r' t t' : Sig.GTermPattern} {j i : TimeMetaId} {st : Bool}
    (hl : (r, t, j) ∈ (Resolved.of registry (readCtx ctx)).logged)
    (hk : (r', t', i, st) ∈ kdRecords (Resolved.of registry (readCtx ctx)) ctx)
    (hkey : keyAt registry.theory (freshOffset
        ((Resolved.of registry (readCtx ctx)).logged.map (·.1) ++
          (kdRecords (Resolved.of registry (readCtx ctx)) ctx).map (·.1))) r' =
      keyAt registry.theory (freshOffset
        ((Resolved.of registry (readCtx ctx)).logged.map (·.1) ++
          (kdRecords (Resolved.of registry (readCtx ctx)) ctx).map (·.1))) r) :
    sameModulo registry.theory r' r = true :=
  sameModulo_of_openEq ((keyAt_eq_iff _
    (freshCeil_le_freshOffset (List.mem_append_right _ (List.mem_map.mpr ⟨_, hk, rfl⟩)))
    (freshCeil_le_freshOffset (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))).mp
      hkey)

/-- **Every ordering the search proposes is accepted, with progress**: the checker reads the
`KU` and the `KD` as the generator means them (`kdBeforeKu_case`), both modulo the theory, and
adds the order of the two slots, which the leaf lacks (`accept_kdBeforeKu_order`), or the
`coerce` at the slot of the `KU`, which it lacks too (`accept_kdBeforeKu_coerce`): the generator
proposes the move only where one of them is missing, under the conclusion's own pattern where the
recorded facts would lead the checker to the `coerce` alone instead of the order
(`OrderMisread`). -/
theorem accept_of_kdBeforeKuMoves {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {m : Reduction Sig}
    (h : m ∈ kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx))) :
    ∃ m', searchAccept registry D next ctx m = some m' := by
  -- the resolution the moves read leaves a resolved pattern alone
  have hidem : ∀ p, (Resolved.of registry (readCtx ctx)).res
      ((Resolved.of registry (readCtx ctx)).res p) = (Resolved.of registry (readCtx ctx)).res p :=
    fun p => by rw [Resolved.of_res]; exact resolveN_ctxDefs_resolveN _ _ p
  unfold kdBeforeKuMoves at h
  dsimp only at h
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
      (nodesAt ctx j).any (·.rule == AttackerRules.coerce Sig) = true ∧
        ((Resolved.of registry (readCtx ctx)).res u, u, j, true) ∈
          kdRecords (Resolved.of registry (readCtx ctx)) ctx := fun u hn =>
    ⟨List.any_eq_true.mpr ⟨Node.ofSubst (AttackerRules.coerce Sig) fun _ => u,
      List.mem_filterMap.mpr ⟨_, hn, by simp⟩, by simp [Node.ofSubst]⟩,
      kdRecords_of_premise hn (coerce_premise u)⟩
  -- the term of the `KU` resolves to itself
  have hrr : (Resolved.of registry (readCtx ctx)).res r = r := by rw [hρ, hidem]
  split at hm
  · -- a term no `coerce` is of: the order after a node's conclusion
    rename_i hnt0
    simp only [Bool.not_eq_true'] at hnt0
    obtain ⟨⟨k', r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨hk, hst⟩ := List.mem_filter.mp hk
    simp only [Bool.not_eq_true'] at hst
    obtain ⟨e, hkd, he⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hρ', -, hc⟩ := mem_kdRecords hkd
    have hc := hc hst
    simp only [Option.ite_none_left_eq_some, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq, not_or, Decidable.not_not] at hm
    obtain ⟨⟨⟨hkey, hij⟩, hlt⟩, rfl⟩ := hm
    have hlt' : Constraint.ltIdx i j ∉ readCtx ctx := fun h' => hlt (List.contains_iff_mem.mpr h')
    have hsm := sameModulo_of_kdKey hl hkd hkey
    split
    · -- under the conclusion's pattern, which the checker reads as the `KU`'s modulo the theory
      exact accept_kdBeforeKu_order hen hoj (by rw [← hρ', ← hρ, sameModulo_comm]; exact hsm)
        (sameModulo_of_eq _ rfl) hc (fun h' => absurd hc (by simp [h'.2.1])) hlt'
    · exact accept_kdBeforeKu_order hen hoj (sameModulo_of_eq _ (by rw [hrr, hρ]))
        (by rw [← hρ', hrr]; exact hsm) hc (fun _ => hnt0) hlt'
  · -- a term of a `coerce`
    rename_i hnt
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnt
    obtain ⟨⟨k', r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨e, hkd, he⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hρ', hsk, hck⟩ := mem_kdRecords hkd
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
        obtain ⟨⟨hkey, hij⟩, hdone, rfl⟩ := hm
        have hsm := sameModulo_of_kdKey hl hkd hkey
        obtain ⟨hpu, hpnt⟩ := hpat (t' == t && nonTransparentHead registry D.transparent t)
          fun hc => by simp only [Bool.and_eq_true] at hc; exact hc.2
        refine accept_kdBeforeKu_coerce hen hoj (sameModulo_of_eq _ hpu.symm)
          (by rw [hpu, ← hρ, ← hρ']; exact hsm) (.inr hF) hpnt fun hn => hdone ?_
        obtain ⟨hR, hF'⟩ := hnode _ hn
        simp only [hR, Bool.true_and]
        refine List.any_eq_true.mpr ⟨_, hF', ?_⟩
        dsimp only
        rw [hpu, ← hρ]
        simp
    | false =>
        have hC := hck rfl
        simp only [Option.ite_none_left_eq_some, Option.some.injEq, Bool.or_eq_true, bne_iff_ne,
          ne_eq, beq_iff_eq, not_or, Decidable.not_not, Bool.not_false, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte] at hm
        obtain ⟨⟨hkey, hij⟩, hdone, rfl⟩ := hm
        have hsm := sameModulo_of_kdKey hl hkd hkey
        obtain ⟨hpu, hpnt⟩ := hpat (t' == t && nonTransparentHead registry D.transparent t)
          fun hc => by simp only [Bool.and_eq_true] at hc; exact hc.2
        generalize (if (t' == t && nonTransparentHead registry D.transparent t) = true then t
          else r) = u₀ at hpu hpnt ⊢
        have hut : sameModulo registry.theory ((Resolved.of registry (readCtx ctx)).res t')
            ((Resolved.of registry (readCtx ctx)).res u₀) = true := by
          rw [hpu, ← hρ, ← hρ']; exact hsm
        -- the leaf lacks the order where it has the `coerce` at `#j`
        have hlt : (nodesAt ctx j).any (·.rule == AttackerRules.coerce Sig) = true →
            Constraint.ltIdx i j ∉ readCtx ctx := fun hR hl => hdone (by
          rw [hR, List.contains_iff_mem.mpr hl]; rfl)
        split
        · -- under the conclusion's pattern, where the step at `#j` is a `coerce`: the order,
          -- with the `KU` read modulo the theory
          rename_i hsw
          have hR := ((Bool.and_eq_true _ _).mp hsw).1
          exact accept_kdBeforeKu_order hen hoj (by rw [← hρ', ← hρ, sameModulo_comm]; exact hsm)
            (sameModulo_of_eq _ rfl) hC (fun h' => absurd hC (by simp [h'.2.1])) (hlt hR)
        · -- under `u₀`: the `coerce`, where the leaf lacks it, else the order
          rename_i hsw
          by_cases hn : Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u₀) ∈
              ctx
          · obtain ⟨hR, -⟩ := hnode _ hn
            refine accept_kdBeforeKu_order hen hoj (sameModulo_of_eq _ hpu.symm) hut hC
              (fun h' => absurd ?_ hsw) (hlt hR)
            rw [Bool.and_eq_true]
            exact ⟨hR, misread_iff.mpr h'⟩
          · exact accept_kdBeforeKu_coerce hen hoj (sameModulo_of_eq _ hpu.symm) hut (.inl hC)
              hpnt hn

/-! ## The data of the splits and the orderings

A split and an ordering build their cases from their pattern (`Reduction.dataPasses`), and the
search proposes one only where it passes the search's tests (`eagerMoves`).  Their patterns are a
logged `KU` of the context, as recorded or after its definitions, or a `KD` a node of it has, so
they pass every test the context passes. -/

/-- **A logged `KU` the eager moves read passes every test the context passes**, as recorded and
after the definitions. -/
theorem passes_of_mem_logged {P : ShapeTest Sig} {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    (hP : Passes P ctx) {ρ t : Sig.GTermPattern} {s : TimeMetaId}
    (h : (ρ, t, s) ∈ (Resolved.of registry (readCtx ctx)).logged) :
    t.passes P = true ∧ ρ.passes P = true := by
  obtain ⟨ho, hρ⟩ := mem_logged h
  have ht : (GActionPattern.KU t).passes P = true := hP.expand _ ho
  simp only [GActionPattern.passes_KU] at ht
  refine ⟨ht, ?_⟩
  rw [hρ, Resolved.of_res]
  exact hP.expand.resolveN _ _ ht

/-- **A `KD` the ordering moves read passes every test the context passes**: it is a premise or a
conclusion of a node of the context. -/
theorem passes_of_mem_kdRecords {P : ShapeTest Sig} {v : Resolved Sig} {ctx : Ctx Sig}
    (hP : Passes P ctx) {ρ t : Sig.GTermPattern} {i : TimeMetaId} {st : Bool}
    (h : (ρ, t, i, st) ∈ kdRecords v ctx) : t.passes P = true := by
  obtain ⟨c, hc, hcs⟩ := List.mem_flatMap.mp h
  cases c with
  | node s n =>
      have hn : n.passes P = true := hP _ hc
      rcases List.mem_append.mp hcs with hcs | hcs
      · obtain ⟨F, hF, hFs⟩ := List.mem_filterMap.mp hcs
        cases F <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hFs
        obtain ⟨-, rfl, -, -⟩ := hFs
        simpa using Node.premise_passes hn hF
      · obtain ⟨F, hF, hFs⟩ := List.mem_filterMap.mp hcs
        cases F <;> simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hFs
        obtain ⟨-, rfl, -, -⟩ := hFs
        simpa using Node.conclusion_passes hn hF
  | _ => cases hcs

/-- **An ordering the search proposes passes every test the context passes**: its pattern is the
term of the `KU`, as recorded or after the definitions, or the pattern of the `KD`. -/
theorem dataPasses_of_mem_kdBeforeKuMoves {P : ShapeTest Sig} {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {m : Reduction Sig} (hP : Passes P ctx)
    (h : m ∈ kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx))) :
    m.dataPasses P = true := by
  unfold kdBeforeKuMoves at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  obtain ⟨⟨r, t, j⟩, hl, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨ht, hr⟩ := passes_of_mem_logged hP hl
  -- the `KD` the moves pair it with
  have hkd : ∀ {k' r' t' : Sig.GTermPattern} {i : TimeMetaId} {st : Bool},
      (k', r', t', i, st) ∈ (kdRecords (Resolved.of registry (readCtx ctx)) ctx).map
        (fun e => (keyAt registry.theory (freshOffset
          ((Resolved.of registry (readCtx ctx)).logged.map (·.1) ++
            (kdRecords (Resolved.of registry (readCtx ctx)) ctx).map (·.1))) e.1, e)) →
      t'.passes P = true := fun hk => by
    obtain ⟨e, he, hee⟩ := List.mem_map.mp hk
    simp only [Prod.mk.injEq] at hee
    obtain ⟨-, rfl⟩ := hee
    exact passes_of_mem_kdRecords hP he
  split at hm
  · obtain ⟨⟨k', r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    have ht' := hkd (List.mem_filter.mp hk).1
    repeat' split at hm
    all_goals (try cases hm)
    all_goals first | exact hr | exact ht'
  · obtain ⟨⟨k', r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    have ht' := hkd hk
    repeat' split at hm
    all_goals (try cases hm)
    all_goals first | exact ht | exact hr | exact ht'

/-- **A split the search proposes passes every test the context passes**: its pattern is the
logged term, as recorded or after the definitions. -/
theorem dataPasses_of_mem_eagerSplitMoves {P : ShapeTest Sig} {registry : GRuleRegistry Sig}
    {D : CriteriaData Sig} {ctx : Ctx Sig} {m : Reduction Sig} (hP : Passes P ctx)
    (h : m ∈ eagerSplitMoves registry D (readCtx ctx) (Resolved.of registry (readCtx ctx))) :
    m.dataPasses P = true := by
  unfold eagerSplitMoves at h
  split at h
  · cases h
  obtain ⟨⟨r, t, j⟩, hl, hm⟩ := List.mem_filterMap.mp h
  obtain ⟨ht, hr⟩ := passes_of_mem_logged hP hl
  dsimp only [unionSplitPattern] at hm
  repeat' split at hm
  all_goals (try cases hm)
  all_goals first | exact ht | exact hr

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

Where no ordering move is pending, a conclusion `KD` of a node, of a term that is no application
the criteria's evidence calls non-transparent, a message variable say, comes before every
logging of its `KU` at another slot (`ltIdx_of_kdBeforeKuMoves_nil`).  So a leaf that orders such
a logging before the conclusion, or with it, has a cycle of orderings, which the leaf test closes
(`cyclicOrder_of_kuBeforeKD`).  This is Tamarin's forbidden chain from a message variable, a
`KD(x)` concluded after a `KU(x)` (`hasForbiddenChain`, `Contradictions.hs`), which its
simplifier's ordering (N6) and `Cyclic` close as well. -/

/-- **Where no ordering is pending, a conclusion of a node comes before every logging of the
`KU` of its term at another slot**, for a term that is no non-transparent application: the
context orders the two slots. -/
theorem ltIdx_of_kdBeforeKuMoves_nil {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} (hen : D.kdBeforeKu = true)
    (h : kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx)) = [])
    {u a : Sig.GTermPattern} {i j : TimeMetaId}
    (hc : ctx.hasConclusion (.KD u) i = true)
    (hj : Constraint.observed (.KU a) j ∈ readCtx ctx)
    (hua : (Resolved.of registry (readCtx ctx)).res a = (Resolved.of registry (readCtx ctx)).res u)
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx ctx)).res u) = false)
    (hij : i ≠ j) :
    Constraint.ltIdx i j ∈ readCtx ctx := by
  have hk : ((Resolved.of registry (readCtx ctx)).res u, u, i, false) ∈
      kdRecords (Resolved.of registry (readCtx ctx)) ctx := kdRecords_of_conclusion hc
  unfold kdBeforeKuMoves at h
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hemp
    exact absurd (List.isEmpty_iff.mp hemp ▸ hk) List.not_mem_nil
  have hl := List.flatMap_eq_nil_iff.mp h _ (mem_logged_of hj)
  simp only [hua, hnt, Bool.not_false, ↓reduceIte] at hl
  have hn := List.filterMap_eq_nil_iff.mp hl _
    (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hk, rfl⟩, rfl⟩)
  simp only at hn
  split at hn
  · rename_i hcond
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_true_eq_false,
      false_or] at hcond
    rcases hcond with heq | hcont
    · exact absurd heq hij
    · exact List.contains_iff_mem.mp hcont
  · cases hn

/-- **A `KU` of a term that the leaf orders before a step concluding its `KD`** (Tamarin's
forbidden chain, for a message variable): a node of the leaf concludes `KD u` at `#i`, and its
expansion `rc` logs the `KU` of a pattern that resolves alike at a slot `#j` other than `#i`, and
orders `#j` before `#i`, or with it (`OrderedBefore`). -/
@[expose] def KUBeforeKD (registry : GRuleRegistry Sig) (ctx : Ctx Sig) (t : Sig.GTermPattern) : Prop :=
  let rc := readCtx ctx
  ∃ u i a j, ctx.hasConclusion (.KD u) i = true ∧
    (Resolved.of registry rc).res u = (Resolved.of registry rc).res t ∧
    (Resolved.of registry rc).res a = (Resolved.of registry rc).res t ∧
    Constraint.observed (.KU a) j ∈ rc ∧ j ≠ i ∧ OrderedBefore rc j i

/-- **A `KD` concluded after a `KU` of its term closes the leaf**, where no ordering move is
pending and the term is no non-transparent application: the ordering of the conclusion before
the logging of the `KU` (`ltIdx_of_kdBeforeKuMoves_nil`) closes a cycle with the orderings that
lead from the `KU` back to the conclusion. -/
theorem cyclicOrder_of_kuBeforeKD {registry : GRuleRegistry Sig} {D : CriteriaData Sig}
    {ctx : Ctx Sig} {t : Sig.GTermPattern} (hen : D.kdBeforeKu = true)
    (hmoves : kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx)) = [])
    (hnt : nonTransparentHead registry D.transparent
      ((Resolved.of registry (readCtx ctx)).res t) = false)
    (h : KUBeforeKD registry ctx t) :
    cyclicOrder (readCtx ctx) = true := by
  obtain ⟨u, i, a, j, hc, hut, hat, hj, hji, hb⟩ := h
  rw [← hut] at hnt hat
  exact cyclicOrder_of_cycle
    (mem_classOrderings (ltIdx_of_kdBeforeKuMoves_nil hen hmoves hc hj hat hnt (Ne.symm hji))) hb

end Tamalean.Core.Refutation.Search
