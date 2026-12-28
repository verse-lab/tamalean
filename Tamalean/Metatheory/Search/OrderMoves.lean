module

public import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Search.EagerMoves
public import Tamalean.Metatheory.Search.FormulaMoves
import Tamalean.Metatheory.Proof.Checker.RedundancyCheckerSound
import Tamalean.Metatheory.Search.AttackerMoves
import Tamalean.Metatheory.Search.Resolution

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

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The ordering moves are eager moves, where the criteria merge logged `KU`. -/
theorem mem_eagerMoves_of_order {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
    {ctx : Ctx Sig} {r : Reduction Sig} (hD : D.kuUnique = true)
    (h : r ∈ kdBeforeKuMoves registry D ctx (Resolved.of registry (readCtx ctx))) :
    r ∈ eagerMoves registry D ctx := by
  unfold eagerMoves
  simp only [hD, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.mem_append]
  exact .inl (.inl (.inr h))

/-! ## What a node of the context records -/

/-- The `coerce` of `u` has the premise `KD u`. -/
theorem coerce_premise (u : Sig.GTermPattern) :
    GFactPattern.KD u ∈ (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u).premises := by
  simp [Node.ofSubst, Node.premises, AttackerRules.coerce, Node.paramCeil, Node.σ,
    GFact.subst]

/-! ## The checker's case of an ordering -/

/-- **The case the checker gives an ordering** of a `KU u` at `#j` after a `KD` at `#i`, both
read after the definitions: the order of the two slots, or, for a term of a `coerce`, nothing
more; with the `coerce` of a term of one.  It is the order where the context
records a conclusion `KD` at `#i` after the definitions, unless the context has, as recorded,
the `KU u` at `#j` and a node with the premise `KD u` at `#i` but not the conclusion `KD u`
there: the checker reads the facts as recorded first. -/
theorem checkKdBeforeKu_eq {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {heads : List (Sig.FunSym × Nat)}
    {next : Supply} {ctx : Ctx Sig} {u : Sig.GTermPattern} {i j : TimeMetaId}
    (hlog : logsKUAfter (resolveN (ctxDefs registry.theory ctx.expand)
      ((ctxDefs registry.theory ctx.expand).length + 1)) ctx.expand
      (resolveN (ctxDefs registry.theory ctx.expand)
        ((ctxDefs registry.theory ctx.expand).length + 1) u) j = true)
    (hkd : concludesKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
        (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) u) i = true ∨
      holdsKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
        (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) u) i = true ∧
        nonTransparentHead registry heads u = true) :
    ∃ pre : Ctx Sig, checkKdBeforeKuReduction registry true heads next ctx u i j =
        some [next.case registry.theory (pre ++ coerceAtSlot registry heads u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        (concludesKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
            (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) u) i = true →
          Constraint.observed (.KU u) j ∈ ctx.expand ∧
            ctx.hasConclusion (.KD u) i = false ∧
            ctx.hasPremise (.KD u) i = true)) := by
  have after : ∃ pre : Ctx Sig, kdBeforeKuAfter registry heads next ctx u i j =
      some [next.case registry.theory (pre ++ coerceAtSlot registry heads u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        concludesKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
          (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) u) i = false) := by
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
          ((Bool.and_eq_true _ _).mp hs).2⟩⟩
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
    ρ = v.norm (v.res t) ∧ (st = true → ctx.hasPremise (.KD t) i = true) ∧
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
    (hu : GFactPattern.KD u ∈ n.premises) : (v.norm (v.res u), u, s, true) ∈ kdRecords v ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_append_left _ (List.mem_filterMap.mpr ⟨_, hu, rfl⟩)⟩

/-- A conclusion `KD` of a node is one the ordering moves read. -/
theorem kdRecords_of_conclusion {v : Resolved Sig} {ctx : Ctx Sig} {u : Sig.GTermPattern}
    {i : TimeMetaId} (h : ctx.hasConclusion (.KD u) i = true) :
    (v.norm (v.res u), u, i, false) ∈ kdRecords v ctx := by
  obtain ⟨n, hn, hF⟩ := exists_of_hasConclusion h
  exact List.mem_flatMap.mpr ⟨_, hn, List.mem_append_right _
    (List.mem_filterMap.mpr ⟨_, hF, rfl⟩)⟩

/-- The context has at `#i`, in a state, the `KD` of a pattern its definitions resolve as
`a`, read in normal form: a node there has it as a premise. -/
theorem holdsKDAfter_of_mem {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {a b : Sig.GTermPattern} {i : TimeMetaId}
    (h : ctx.hasPremise (.KD a) i = true)
    (hab : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res a) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res b)) :
    holdsKDAfter (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand)) ctx
      (resolveNorm registry.theory (ctxDefs registry.theory ctx.expand) b) i = true := by
  rw [Resolved.of_norm_res, Resolved.of_norm_res] at hab
  obtain ⟨c, hc, hb⟩ := List.any_eq_true.mp h
  cases c with
  | node s n =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hb
      obtain ⟨rfl, hF⟩ := hb
      refine List.any_eq_true.mpr ⟨_, hc, ?_⟩
      simp only [decide_true, Bool.true_and]
      exact List.any_eq_true.mpr ⟨_, hF, decide_eq_true hab⟩
  | _ => simp at hb

/-- **The checker's case of an ordering** under a pattern `u` that resolves to that of a `KU`
logged at `#j` and to that of a `KD` at `#i`, a conclusion of a node, or a premise of a node where
`u` is a term of a `coerce`: the order of the two slots, or, where the context has, as recorded,
the `KU u` at `#j` and a node with the premise `KD u` at `#i` but not the conclusion `KD u`
there, nothing more; with the `coerce` of a term of one. -/
theorem kdBeforeKu_case {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res t'))
    (hkd : ctx.hasConclusion (.KD t') i = true ∨
      ctx.hasPremise (.KD t') i = true ∧
        nonTransparentHead registry D.transparent u = true) :
    ∃ pre : Ctx Sig, checkReductionFromR registry D next ctx (.kdBeforeKu u i j) =
        some [next.case registry.theory (pre ++ coerceAtSlot registry D.transparent u j) ctx] ∧
      (pre = [Constraint.ltIdx i j] ∨
        (ctx.hasConclusion (.KD t') i = true →
          Constraint.observed (.KU u) j ∈ readCtx ctx ∧
            ctx.hasConclusion (.KD u) i = false ∧
            ctx.hasPremise (.KD u) i = true)) := by
  have hlog := logsKUAfter_of_mem (registry := registry) hoj (b := u) hu.symm
  have hconc := fun (hc : ctx.hasConclusion (.KD t') i = true) =>
    concludesKDAfter_of_mem (registry := registry) hc (b := u) hut.symm
  have hholds := fun (hc : ctx.hasPremise (.KD t') i = true) =>
    holdsKDAfter_of_mem (registry := registry) hc (b := u) hut.symm
  simp only [checkReductionFromR, hen]
  obtain ⟨X, hX, hXo⟩ := checkKdBeforeKu_eq (heads := D.transparent) (next := next) hlog
    (hkd.imp hconc fun h => ⟨hholds h.1, h.2⟩)
  exact ⟨X, hX, hXo.imp_right fun h hc => h (hconc hc)⟩

/-- **An ordering whose case is the order is accepted, with progress**, where the leaf lacks
the order: a conclusion of a node at `#i`, which the checker reads as the conclusion. -/
theorem accept_kdBeforeKu_order {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId} (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res t'))
    (hc : ctx.hasConclusion (.KD t') i = true)
    (hmis : ¬(Constraint.observed (.KU u) j ∈ readCtx ctx ∧
      ctx.hasConclusion (.KD u) i = false ∧
      ctx.hasPremise (.KD u) i = true))
    (hlt : Constraint.ltIdx i j ∉ readCtx ctx) :
    ∃ m', searchAccept registry D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨pre, hX, hXo⟩ := kdBeforeKu_case (next := next) hen hoj hu hut (.inl hc)
  obtain rfl : pre = [Constraint.ltIdx i j] := hXo.resolve_right fun h => hmis (h hc)
  exact accept_of_progress hX (List.forall_mem_singleton.mpr
    (progresses_case (List.mem_append_left _ (List.mem_singleton_self _)) rfl
      (by rw [Constraint.toNormal_ltIdx]; exact hlt)))

/-- **An ordering of a term of a `coerce` is accepted, with progress**, where the leaf lacks the
`coerce` at `#j` of the move's pattern as the checker writes it, in normal form
(`Constraint.toNormal`). -/
theorem accept_kdBeforeKu_coerce {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {next : Supply} {t u t' : Sig.GTermPattern} {i j : TimeMetaId}
    (hen : D.kdBeforeKu = true)
    (hoj : Constraint.observed (.KU t) j ∈ readCtx ctx)
    (hu : (Resolved.of registry (readCtx ctx)).res u = (Resolved.of registry (readCtx ctx)).res t)
    (hut : (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u) =
      (Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res t'))
    (hkd : ctx.hasConclusion (.KD t') i = true ∨
      ctx.hasPremise (.KD t') i = true)
    (hnt : nonTransparentHead registry D.transparent u = true)
    (hnew : (Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)).toNormal
      registry.theory ∉ ctx) :
    ∃ m', searchAccept registry D next ctx (.kdBeforeKu u i j) = some m' := by
  obtain ⟨pre, hX, -⟩ := kdBeforeKu_case (next := next) hen hoj hu hut
    (hkd.imp_right fun h => ⟨h, hnt⟩)
  have hcoerce : coerceAtSlot registry D.transparent u j =
      [.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)] := by
    simp [coerceAtSlot, hnt]
  rw [hcoerce] at hX
  exact accept_of_progress hX (List.forall_mem_singleton.mpr
    (progresses_of_mem_node (List.mem_append_right _ (List.mem_singleton_self _)) rfl hnew))

/-- **The `coerce` of `u` as the checker writes it** is the `coerce` of `u`, or of `u`'s normal form
(`normNodeTerm`): the checker writes a node's instance in normal form (`Constraint.toNormal`). -/
theorem coerce_toNormal (T : GTheory Sig) (j : TimeMetaId) (u : Sig.GTermPattern) :
    (Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)).toNormal T =
        .node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u) ∨
      (Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)).toNormal T =
        .node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => normNodeTerm T u) := by
  rw [Constraint.toNormal_node]
  split
  · exact .inl rfl
  · exact .inr (by simp only [Node.toNormal, Node.ofSubst, List.map_map, Function.comp_def])

/-- **The normal form of a pattern the definitions leave alone is left alone too**: it names no
metavariable the pattern does not (`mem_metas_normNodeTerm`), and none of those has a
definition. -/
theorem res_normNodeTerm_of_res {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {p : Sig.GTermPattern} (h : (Resolved.of registry (readCtx ctx)).res p = p) :
    (Resolved.of registry (readCtx ctx)).res (normNodeTerm registry.theory p) =
      normNodeTerm registry.theory p := by
  rw [Resolved.of_res] at h ⊢
  have hfix := resolveN_fixed (ctxDefs_acyclic registry.theory (readCtx ctx)) p
  rw [h] at hfix
  exact resolveN_of_fixed (GTermPattern.subst_eq_self_of _ fun m hm =>
    GTermPattern.metaVar_of_subst_eq_self p hfix m (mem_metas_normNodeTerm _ hm)) _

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

/-- **Every ordering the search proposes is accepted, with progress**: the checker reads the
`KU` and the `KD` as the generator means them (`kdBeforeKu_case`), and adds the order of the two
slots, which the leaf lacks (`accept_kdBeforeKu_order`), or the `coerce` at the slot of the
`KU`, which it lacks too (`accept_kdBeforeKu_coerce`): the generator proposes the move only
where one of them is missing, under the conclusion's own pattern where the recorded facts would
lead the checker to the `coerce` alone instead of the order (`OrderMisread`).

The checker writes the `coerce` in normal form, which over a carrier with equations at its
constructors can be the `coerce` of the pattern's normal form (`coerce_toNormal`).  Where the leaf
has that one, the generator finds what the move adds there too, on every carrier: a `coerce` at
`#j`, so the order where the move means it, and for a `KD` in a state, a `KD` in the state at
`#j` whose term reads as the move's.  The latter reads the pattern after the definitions, and
the move's pattern is one they leave alone where the logged `KU` are (`hlog`): its normal form is
then left alone too (`res_normNodeTerm_of_res`). -/
theorem accept_of_kdBeforeKuMoves {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply}
    (hlog : ∀ t j, Constraint.observed (.KU t) j ∈ readCtx ctx →
      (Resolved.of registry (readCtx ctx)).res t = t)
    {m : Reduction Sig}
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
  have hrr : (Resolved.of registry (readCtx ctx)).res r =
      (Resolved.of registry (readCtx ctx)).res t := by rw [hρ, hidem]
  -- the `coerce` at `#j` of `u`, if the context has it, is a `coerce` there with `KD u`
  have hnode : ∀ u, Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u) ∈ ctx →
      (nodesAt ctx j).any (·.rule == AttackerRules.coerce Sig) = true ∧
        ((Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u), u,
          j, true) ∈ kdRecords (Resolved.of registry (readCtx ctx)) ctx := fun u hn =>
    ⟨List.any_eq_true.mpr ⟨Node.ofSubst (AttackerRules.coerce Sig) fun _ => u,
      List.mem_filterMap.mpr ⟨_, hn, by simp⟩, by simp [Node.ofSubst]⟩,
      kdRecords_of_premise hn (coerce_premise u)⟩
  -- the `coerce` as the checker writes it is a `coerce` at `#j`, of `u` or of its normal form
  have hnodeN : ∀ u,
      (Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u)).toNormal
        registry.theory ∈ ctx → ∃ w, (w = u ∨ w = normNodeTerm registry.theory u) ∧
        Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => w) ∈ ctx :=
    fun u hn => by
      rcases coerce_toNormal registry.theory j u with he | he <;> rw [he] at hn
      · exact ⟨u, .inl rfl, hn⟩
      · exact ⟨_, .inr rfl, hn⟩
  split at hm
  · -- a term no `coerce` is of: the order after a node's conclusion
    obtain ⟨⟨r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨hk, hst⟩ := List.mem_filter.mp hk
    simp only [Bool.not_eq_true'] at hst
    obtain ⟨hρ', -, hc⟩ := mem_kdRecords hk
    have hc := hc hst
    split at hm
    · cases hm
    rename_i hcond
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, Decidable.not_not] at hcond
    obtain ⟨⟨hrr', hij⟩, hlt⟩ := hcond
    have hlt' : Constraint.ltIdx i j ∉ readCtx ctx := fun h' => hlt (List.contains_iff_mem.mpr h')
    split at hm
    · -- under the conclusion's pattern: the checker reads the conclusion
      split at hm
      · rename_i hres
        cases hm
        exact accept_kdBeforeKu_order hen hoj ((beq_iff_eq.mp hres).trans hρ) rfl hc
          (fun h' => absurd hc (by simp [h'.2.1])) hlt'
      · cases hm
    · rename_i hmis
      cases hm
      exact accept_kdBeforeKu_order hen hoj hrr (by rw [hrr, ← hρ, ← hrr', hρ']) hc
        (fun h' => hmis (misread_iff.mpr h')) hlt'
  · -- a term of a `coerce`
    rename_i hnt
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hnt
    obtain ⟨⟨r', t', i, st⟩, hk, hm⟩ := List.mem_filterMap.mp hm
    obtain ⟨hρ', hsk, hck⟩ := mem_kdRecords hk
    -- the pattern before the switch, `t` or `r`: a term of a `coerce` that resolves to `r`
    have hpat : ∀ (c : Bool), (c = true → nonTransparentHead registry D.transparent t = true) →
        (Resolved.of registry (readCtx ctx)).res (if c = true then t else r) =
            (Resolved.of registry (readCtx ctx)).res t ∧
          nonTransparentHead registry D.transparent (if c = true then t else r) = true := by
      intro c hc
      split
      · exact ⟨rfl, hc ‹_›⟩
      · exact ⟨hrr, hnt⟩
    split at hm
    · cases hm
    rename_i hcond
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, Decidable.not_not] at hcond
    obtain ⟨hrr', hij⟩ := hcond
    obtain ⟨hpu, hpnt⟩ := hpat (t' == t && nonTransparentHead registry D.transparent t)
      fun hc => by simp only [Bool.and_eq_true] at hc; exact hc.2
    -- the move's pattern is one the definitions leave alone: the logged one, or what it resolves to
    have hres₀ : (Resolved.of registry (readCtx ctx)).res
        (if (t' == t && nonTransparentHead registry D.transparent t) = true then t else r) =
          (if (t' == t && nonTransparentHead registry D.transparent t) = true then t else r) := by
      split
      · exact hlog t j hoj
      · rw [hρ, hidem]
    generalize (if (t' == t && nonTransparentHead registry D.transparent t) = true then t
      else r) = u₀ at hpu hpnt hm hres₀
    have hut : (Resolved.of registry (readCtx ctx)).norm
          ((Resolved.of registry (readCtx ctx)).res u₀) =
        (Resolved.of registry (readCtx ctx)).norm
          ((Resolved.of registry (readCtx ctx)).res t') := by
      rw [hpu, ← hρ, ← hrr', hρ']
    cases st with
    | true =>
        -- a `KD` in the state at `#i`: the case adds the `coerce`, which the leaf lacks
        have hF := hsk rfl
        simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_eq_true] at hm
        split at hm
        · cases hm
        rename_i hdone
        cases hm
        refine accept_kdBeforeKu_coerce hen hoj hpu hut (.inr hF) hpnt fun hn => hdone ?_
        obtain ⟨w, hw, hn⟩ := hnodeN _ hn
        obtain ⟨hR, hF'⟩ := hnode _ hn
        simp only [hR, Bool.true_and]
        refine List.any_eq_true.mpr ⟨_, hF', ?_⟩
        dsimp only
        -- the `KD` in the state at `#j` reads as the move's pattern
        have hww : (Resolved.of registry (readCtx ctx)).norm
            ((Resolved.of registry (readCtx ctx)).res w) =
              (Resolved.of registry (readCtx ctx)).norm
                ((Resolved.of registry (readCtx ctx)).res u₀) := by
          rcases hw with rfl | rfl
          · rfl
          · rw [res_normNodeTerm_of_res hres₀, hres₀]
            exact normNodeTerm_idem _ _
        rw [hww, hpu, ← hρ]
        simp
    | false =>
        have hC := hck rfl
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hm
        split at hm
        · cases hm
        rename_i hdone
        -- the leaf lacks the order where it has the `coerce` at `#j`
        have hlt : (nodesAt ctx j).any (·.rule == AttackerRules.coerce Sig) = true →
            Constraint.ltIdx i j ∉ readCtx ctx := fun hR hl => hdone (by
          rw [hR, List.contains_iff_mem.mpr hl]; rfl)
        split at hm
        · -- under the conclusion's pattern, where the step at `#j` is a `coerce`: the order
          rename_i hsw
          split at hm
          · rename_i hres
            cases hm
            have hR := ((Bool.and_eq_true _ _).mp hsw).1
            exact accept_kdBeforeKu_order hen hoj ((beq_iff_eq.mp hres).trans hρ) rfl hC
              (fun h' => absurd hC (by simp [h'.2.1])) (hlt hR)
          · cases hm
        · -- under `u₀`: the `coerce`, where the leaf lacks it, else the order
          rename_i hsw
          cases hm
          by_cases hn :
              (Constraint.node j (Node.ofSubst (AttackerRules.coerce Sig) fun _ => u₀)).toNormal
                registry.theory ∈ ctx
          · obtain ⟨w, -, hn⟩ := hnodeN _ hn
            obtain ⟨hR, -⟩ := hnode _ hn
            refine accept_kdBeforeKu_order hen hoj hpu hut hC (fun h' => hsw ?_) (hlt hR)
            rw [Bool.and_eq_true]
            exact ⟨hR, misread_iff.mpr h'⟩
          · exact accept_kdBeforeKu_coerce hen hoj hpu hut (.inl hC) hpnt hn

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
theorem ltIdx_of_kdBeforeKuMoves_nil {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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
  have hk : ((Resolved.of registry (readCtx ctx)).norm ((Resolved.of registry (readCtx ctx)).res u),
      u, i, false) ∈ kdRecords (Resolved.of registry (readCtx ctx)) ctx :=
    kdRecords_of_conclusion hc
  unfold kdBeforeKuMoves at h
  simp only [hen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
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
  · split at hn
    · simp at hn
    · cases hn

/-- **A `KU` of a term that the leaf orders before a step concluding its `KD`** (Tamarin's
forbidden chain, for a message variable): a node of the leaf concludes `KD u` at `#i`, and its
expansion `rc` logs the `KU` of a pattern that resolves alike at a slot `#j` other than `#i`, and
orders `#j` before `#i`, or with it (`OrderedBefore`). -/
@[expose] def KUBeforeKD (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (t : Sig.GTermPattern) : Prop :=
  let rc := readCtx ctx
  ∃ u i a j, ctx.hasConclusion (.KD u) i = true ∧
    (Resolved.of registry rc).res u = (Resolved.of registry rc).res t ∧
    (Resolved.of registry rc).res a = (Resolved.of registry rc).res t ∧
    Constraint.observed (.KU a) j ∈ rc ∧ j ≠ i ∧ OrderedBefore rc j i

/-- **A `KD` concluded after a `KU` of its term closes the leaf**, where no ordering move is
pending and the term is no non-transparent application: the ordering of the conclusion before
the logging of the `KU` (`ltIdx_of_kdBeforeKuMoves_nil`) closes a cycle with the orderings that
lead from the `KU` back to the conclusion. -/
theorem cyclicOrder_of_kuBeforeKD {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig}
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

end Tamalean.Metatheory.Refutation.Search
