module

import Tamalean.Metatheory.Normalized.ConstraintNormalSound
import Tamalean.Metatheory.Search.OrderMoves
public import Tamalean.Metatheory.Proof.Checker.RefutationCheckerSound
public import Tamalean.Engine.Search.Driver
public import Tamalean.Metatheory.Search.Resolution
import Tamalean.Metatheory.Search.EagerMoves
import Tamalean.Metatheory.Search.GraphProgress
import Tamalean.Metatheory.Search.ReachedSound
import Tamalean.Metatheory.Search.AttackerMoves

/-!
# The collision of a fresh name two steps take, or generate

The solved check fails a leaf where steps of two classes take one fresh name
(`PremiseFailure.freshTwice n s t`, `s ≠ t`).  The search identifies the two steps by
`freshUnique` (`collisionMoves`, from `pendingFresh`), which the checker reads off the fresh names
the nodes take (`Node.freshTaken`) whose pattern names the same nonce (`sameNonce`: as it
stands under a structural carrier, after the definitions under any other).  So where the leaf
takes the name at both slots, `freshUnique` would add their equality, which it lacks
(`collisionCases_freshUnique_of_same`).  Under a structural carrier the search takes it on the
name as it resolves, which the two nodes take as it stands unless a node takes it under another
pattern (`UnrestatedFresh`), which eager substitution leaves no leaf without a move with
(`Completeness.not_unrestatedFresh_of_eager`); under any other carrier it takes it on the name as
the first node of the collision takes it (`mem_collisionMoves_of_pendingFresh_modulo`).

The check fails a leaf too where two steps of `fr` of two classes generate one fresh name.  The
same `freshUnique` on the name equates them: the checker reads the names the nodes of the context
generate after its definitions (`generatingSlots`), and the search proposes it where two of them
are at slots of two classes (`pendingGenerated`).  So such a leaf has a move
(`acceptedMoves_ne_nil_of_generated`), under every carrier.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search.AttackerMoves
  Tamalean.Metatheory.Refutation.Search.FormulaMoves

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Resolution is the substitution applied as often as there are definitions, where they have no
cycle. -/
theorem resolveN_eq_substIter_length {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (q : Sig.GTermPattern) :
    resolveN defs (defs.length + 1) q = substIter (defsSubst defs) defs.length q := by
  obtain ⟨j, he, hk⟩ := resolveN_eq_substIter_fixed hac q
  have hL := substIter_of_fixed (substIter_fixed hac q)
  rw [he, ← hk (max j defs.length) (Nat.le_max_left _ _),
    hL (max j defs.length) (Nat.le_max_right _ _)]

/-- **Resolving a metavariable resolves its definition**, where the definitions have no
cycle. -/
theorem resolveN_metaVar_step {defs : List (TermMetaId × Sig.GTermPattern)}
    (hac : DefsAcyclic defs) (a : TermMetaId) :
    resolveN defs (defs.length + 1) (.metaVar a) =
      resolveN defs (defs.length + 1) (defsSubst defs a) := by
  rw [resolveN_eq_substIter_length hac, resolveN_eq_substIter_length hac,
    ← substIter_of_fixed (substIter_fixed hac (.metaVar a)) (defs.length + 1) (Nat.le_succ _)]
  rfl

/-- Two members of a list, that are two, are a pair of `slotPairs`, in one order or the other. -/
theorem mem_slotPairs_of_ne {x y : TimeMetaId} :
    ∀ {L : List TimeMetaId}, x ∈ L → y ∈ L → x ≠ y → (x, y) ∈ slotPairs L ∨ (y, x) ∈ slotPairs L
  | [], hx, _, _ => by cases hx
  | z :: L, hx, hy, hne => by
      rw [slotPairs, List.mem_append, List.mem_append]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact .inl (.inl (List.mem_map.mpr ⟨y,
          (List.mem_cons.mp hy).resolve_left fun h => hne h.symm, rfl⟩))
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact .inr (.inl (List.mem_map.mpr ⟨x, hx', rfl⟩))
      rcases mem_slotPairs_of_ne hx' hy' hne with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- **Two slots of two classes that `freshUnique` equates give a move**: its one case adds the
equality of the two, which the leaf lacks. -/
theorem collisionCases_freshUnique_of_pair {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {r : Sig.GTermPattern} {x y : TimeMetaId}
    (hmem : (x, y) ∈ freshPairs registry ctx r)
    (hcls : classRep (slotClasses (readCtx ctx)) x.val ≠
      classRep (slotClasses (readCtx ctx)) y.val) :
    ∃ cases, collisionCases registry D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  -- the one case, which adds the equality of the two
  have hc : checkReductionFromR registry D next ctx (.freshUnique r) =
      some [next.case registry.theory
        ((freshPairs registry ctx r).map fun p => Constraint.eqIdx p.1 p.2) ctx] := by
    show checkFreshUniqueReduction registry next ctx r = _
    unfold checkFreshUniqueReduction
    split
    · rename_i h
      rw [h] at hmem
      cases hmem
    · rfl
  have hk : (Constraint.eqIdx x y : Constraint Sig) ∈ (freshPairs registry ctx r).map
      fun p => (Constraint.eqIdx p.1 p.2 : Constraint Sig) := List.mem_map.mpr ⟨(x, y), hmem, rfl⟩
  generalize (freshPairs registry ctx r).map (fun p => (Constraint.eqIdx p.1 p.2 : Constraint Sig))
    = X at hc hk
  have hprog :
      ∀ c ∈ [next.case registry.theory X ctx], progresses ctx [c] (readCtx ctx) = true := by
    intro c hcm
    rw [List.mem_singleton.mp hcm]
    exact progresses_case hk (isNode_eqIdx x y) fun hin =>
      hcls (classRep_eq_of_eqIdx (by rwa [Constraint.toNormal_eqIdx] at hin))
  unfold collisionCases
  simp only [prunedCasesR, checkReductionFromG, hc, Option.map_some, 
    ]
  rcases progresses_filter hprog (fun br => !prunedCase registry br.2) with h | h
  · simp [h]
  · generalize List.filter _ _ = F at h ⊢
    cases F with
    | nil => simp
    | cons c cs => simp [h]

/-- **Two slots of two classes whose nodes take a fresh name the checker reads as `r` give a
move**: the checker's `freshUnique r` adds the equality of every two of the slots whose nodes take
a pattern that names the same nonce as `r` (`sameNonce`: as it stands, or, under a carrier that
is not structural, after the definitions), which the leaf lacks for these two. -/
theorem collisionCases_freshUnique_of_same {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {r p₁ p₂ : Sig.GTermPattern}
    {s t : TimeMetaId} (hfr : registry.frFromFreshB = true)
    (h₁ : (p₁, s) ∈ freshTakenList ctx) (h₂ : (p₂, t) ∈ freshTakenList ctx)
    (hs₁ : sameNonce registry ctx r p₁ = true) (hs₂ : sameNonce registry ctx r p₂ = true)
    (hst : s ≠ t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  have hE : (RegistryEvidence.ofChecks registry).frFromFresh = true := hfr
  have hslot : ∀ p u, (p, u) ∈ freshTakenList ctx → sameNonce registry ctx r p = true →
      u ∈ takingSlots registry ctx r := by
    intro p u hu hsame
    rw [takingSlots_eq]
    obtain ⟨c, hc, hcu⟩ := List.mem_flatMap.mp hu
    cases c with
    | node u' n =>
        obtain ⟨r', hr', he⟩ := List.mem_map.mp hcu
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact List.mem_flatMap.mpr ⟨_, hc, List.mem_filterMap.mpr ⟨_, hr', by simp [hsame]⟩⟩
    | _ => cases hcu
  have hsL := hslot _ _ h₁ hs₁
  have htL := hslot _ _ h₂ hs₂
  -- the pair of the two slots, in one order or the other
  have hpair : ∀ x y, (x, y) ∈ slotPairs (takingSlots registry ctx r) → x ≠ y →
      (x, y) ∈ freshPairs registry ctx r := fun x y hxy hne =>
    List.mem_filter.mpr ⟨List.mem_append_left _ (by simpa [hE] using hxy), by simpa using hne⟩
  rcases mem_slotPairs_of_ne hsL htL hst with h | h
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h hst) hcls
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h fun h => hst h.symm) fun h => hcls h.symm

/-- **Two slots of two classes whose nodes take one fresh name, as recorded, give a move**
(`collisionCases_freshUnique_of_same`, the name naming itself). -/
theorem collisionCases_freshUnique {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {r : Sig.GTermPattern} {s t : TimeMetaId}
    (hfr : registry.frFromFreshB = true)
    (h₁ : (r, s) ∈ freshTakenList ctx) (h₂ : (r, t) ∈ freshTakenList ctx)
    (hst : s ≠ t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry D next ctx (.freshUnique r) (readCtx ctx) =
      some cases :=
  collisionCases_freshUnique_of_same hfr h₁ h₂ (by simp [sameNonce]) (by simp [sameNonce]) hst
    hcls

/-- **Two slots of two classes that generate one fresh name, after the definitions, give a
move**: the checker's `freshUnique` on the name adds the equality of every two of the slots that
generate it, which the leaf lacks for these two. -/
theorem collisionCases_freshUnique_generated {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig} {next : Supply} {r : Sig.GTermPattern} {s t : TimeMetaId}
    (h₁ : s ∈ generatingSlots registry ctx r) (h₂ : t ∈ generatingSlots registry ctx r)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    ∃ cases, collisionCases registry D next ctx (.freshUnique r) (readCtx ctx) =
      some cases := by
  have hst : s ≠ t := fun h => hcls (by rw [h])
  have hpair : ∀ x y, (x, y) ∈ slotPairs (generatingSlots registry ctx r) → x ≠ y →
      (x, y) ∈ freshPairs registry ctx r := fun x y hxy hne =>
    List.mem_filter.mpr ⟨List.mem_append_right _ hxy, by simpa using hne⟩
  rcases mem_slotPairs_of_ne h₁ h₂ hst with h | h
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h hst) hcls
  · exact collisionCases_freshUnique_of_pair (hpair _ _ h fun h => hst h.symm) fun h => hcls h.symm

/-- **The group of a fresh name the search finds pending**: two nodes that take one name, after
the definitions, at two slots the leaf does not equate as recorded. -/
theorem mem_pendingFresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {p₁ p₂ : Sig.GTermPattern}
    {s t : TimeMetaId} (h₁ : (p₁, s) ∈ freshTakenList ctx) (h₂ : (p₂, t) ∈ freshTakenList ctx)
    (hr : resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁ =
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₂) (hst : s ≠ t)
    (hts : Constraint.formula (.atom true (.tEq s t)) ∉ readCtx ctx)
    (hts' : Constraint.formula (.atom true (.tEq t s)) ∉ readCtx ctx) :
    ∃ members, (resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) p₁, members) ∈
        pendingFresh registry ctx := by
  have hlen : ¬(freshTakenList ctx).length < 2 := by
    intro hl
    match hL : freshTakenList ctx, hl with
    | [], _ => rw [hL] at h₁; cases h₁
    | [x], _ =>
        rw [hL, List.mem_singleton] at h₁ h₂
        exact hst (Prod.mk.inj (h₁.trans h₂.symm)).2
  unfold pendingFresh
  simp only [hlen, ↓reduceIte]
  refine ⟨?members, List.mem_filterMap.mpr ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr
    ⟨_, List.mem_map.mpr ⟨_, h₁, rfl⟩, rfl⟩), ?hm⟩⟩
  case hm =>
  split
  · rfl
  · rename_i hc
    refine (hc (List.any_eq_true.mpr ⟨(p₁, s), List.mem_map.mpr ⟨(_, p₁, s),
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, h₁, rfl⟩, beq_iff_eq.mpr rfl⟩, rfl⟩,
      List.any_eq_true.mpr ⟨(p₂, t), List.mem_map.mpr ⟨(_, p₂, t),
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, h₂, rfl⟩, beq_iff_eq.mpr hr.symm⟩, rfl⟩,
        ?_⟩⟩)).elim
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ne_eq]
    refine ⟨⟨hst, Bool.eq_false_iff.mpr fun h => ?_⟩, Bool.eq_false_iff.mpr fun h => ?_⟩
    · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hts hx
      · cases h
    · obtain ⟨x, hx, h⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp h)
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hts' hx
      · cases h

/-- **The collision move of a pending fresh name**, under a structural carrier: its
`freshUnique`. -/
theorem mem_collisionMoves_of_pendingFresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {next : Supply} {sub tam : Bool} (hs : registry.theory.constructorStructural = true)
    {r : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (r, members) ∈ pendingFresh registry ctx) :
    Reduction.freshUnique r ∈ collisionMoves registry ctx next sub tam := by
  unfold collisionMoves
  simp only [List.mem_append]
  refine .inl (.inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩))))))
  simp [hs]

/-- **The members of a pending fresh name**: fresh names the context's nodes take, each
resolving to the name, and at least one. -/
theorem members_of_pendingFresh {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {r : Sig.GTermPattern} {members : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (r, members) ∈ pendingFresh registry ctx) :
    members ≠ [] ∧ ∀ m ∈ members, m ∈ freshTakenList ctx ∧
      resolveN (ctxDefs registry.theory (readCtx ctx))
        ((ctxDefs registry.theory (readCtx ctx)).length + 1) m.1 = r := by
  unfold pendingFresh at hp
  dsimp only at hp
  split at hp
  · cases hp
  obtain ⟨r', -, hr'⟩ := List.mem_filterMap.mp hp
  split at hr'
  · rename_i hany
    simp only [Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    refine ⟨fun h => ?_, fun m hm => ?_⟩
    · rw [h] at hany
      simp at hany
    · obtain ⟨⟨r'', n, u⟩, hx, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hx, hr⟩ := List.mem_filter.mp hx
      obtain ⟨⟨n', u'⟩, hm', he⟩ := List.mem_map.mp hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨hm', beq_iff_eq.mp hr⟩
  · cases hr'

/-- **The collision move of a pending fresh name**, under a carrier that is not structural: its
`freshUnique` on the name as its first member takes it, which the checker reads after the
definitions. -/
theorem mem_collisionMoves_of_pendingFresh_modulo {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {ctx : Ctx Sig} {next : Supply} {sub tam : Bool}
    (hs : registry.theory.constructorStructural = false)
    {r p : Sig.GTermPattern} {u : TimeMetaId} {rest : List (Sig.GTermPattern × TimeMetaId)}
    (hp : (r, (p, u) :: rest) ∈ pendingFresh registry ctx) :
    Reduction.freshUnique p ∈ collisionMoves registry ctx next sub tam := by
  unfold collisionMoves
  simp only [List.mem_append]
  refine .inl (.inl (.inl (.inl (.inl (.inl (List.mem_flatMap.mpr ⟨_, hp, ?_⟩))))))
  simp [hs]

/-- **A node that takes the fresh name `n` under another pattern**: a fresh name `p` a node of the
leaf takes (`freshTakenList`), `p` resolving to `n`, where `p` is not `n`.  The checker's
`freshUnique` compares the patterns as they stand under a structural carrier, so it does not see
such a node take `n`. -/
def UnrestatedFresh (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (n : Sig.GTermPattern) :
    Prop :=
  ∃ p u, (p, u) ∈ freshTakenList ctx ∧
    resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1) p = n ∧ p ≠ n

/-- **A node that takes the fresh name `n` at `#s`**, after the leaf's definitions. -/
def TakesAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (n : Sig.GTermPattern)
    (s : TimeMetaId) : Prop :=
  ∃ ns, Constraint.node s ns ∈ ctx ∧
    n ∈ ns.freshTaken.map (resolveN (ctxDefs registry.theory (readCtx ctx))
      ((ctxDefs registry.theory (readCtx ctx)).length + 1))

/-! ## A fresh name two steps generate -/

/-- **A node that generates the fresh name `n` at `#s`**, after the leaf's definitions: it logs
the built-in `Fresh` of a pattern that resolves to `n` (`Checker.Node.freshGenerated`), as a
step of `fr` does.  Read on the context itself, as the checker reads its nodes. -/
def GeneratesAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (ctx : Ctx Sig) (n : Sig.GTermPattern)
    (s : TimeMetaId) : Prop :=
  ∃ ns, Constraint.node s ns ∈ ctx ∧
    n ∈ ns.freshGenerated.map (resolveN (ctxDefs registry.theory ctx)
      ((ctxDefs registry.theory ctx).length + 1))

/-- A node that generates a name is a generation the context records. -/
theorem mem_freshGenerations_of_node {ctx : Ctx Sig} {s : TimeMetaId} {ns : Checker.Node Sig}
    {p : Sig.GTermPattern} (hn : Constraint.node s ns ∈ ctx) (hp : p ∈ ns.freshGenerated) :
    (p, s) ∈ freshGenerations ctx :=
  List.mem_flatMap.mpr ⟨_, hn, List.mem_map.mpr ⟨p, hp, rfl⟩⟩

/-- **The name two nodes of two classes generate is pending**: `pendingGenerated` lists it, as
it resolves. -/
theorem mem_pendingGenerated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : GeneratesAt registry ctx n s) (ht : GeneratesAt registry ctx n t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    n ∈ pendingGenerated registry ctx := by
  obtain ⟨ns, hns, hn⟩ := hs
  obtain ⟨nt, hnt, hn'⟩ := ht
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hn'
  have hps := mem_freshGenerations_of_node hns hp
  have hqt := mem_freshGenerations_of_node hnt hq
  have hlen : ¬(freshGenerations ctx).length < 2 := by
    intro hl
    match hL : freshGenerations ctx, hl with
    | [], _ => rw [hL] at hps; cases hps
    | [x], _ =>
        rw [hL, List.mem_singleton] at hps hqt
        exact hcls (by rw [(Prod.mk.inj (hps.trans hqt.symm)).2])
  rw [slotClasses_readCtx] at hcls
  unfold pendingGenerated
  simp only [hlen, ↓reduceIte]
  refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,
    List.mem_map.mpr ⟨_, hps, rfl⟩, rfl⟩), ?_⟩
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  refine ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, hps, rfl⟩,
    beq_iff_eq.mpr rfl⟩, rfl⟩, _, List.mem_map.mpr ⟨_, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨_, hqt, rfl⟩, beq_iff_eq.mpr hpq⟩, rfl⟩, hcls⟩

/-- **The collision move of a name two steps generate**: `freshUnique` on it, among the eager
collision moves. -/
theorem mem_collisionMoves_of_pendingGenerated {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {ctx : Ctx Sig}
    {next : Supply} {sub tam : Bool} {r : Sig.GTermPattern}
    (hp : r ∈ pendingGenerated registry ctx) :
    Reduction.freshUnique r ∈ collisionMoves registry ctx next sub tam := by
  unfold collisionMoves
  simp only [List.mem_append]
  exact .inl (.inr (List.mem_map.mpr ⟨r, hp, rfl⟩))

/-- **A node that generates a name, as it resolves, is at a slot of `generatingSlots`** of that
name: the checker compares the names after the same definitions, which leave a resolved name as
it is (`resolveN_ctxDefs_resolveN`). -/
theorem mem_generatingSlots_of_generatesAt {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {n : Sig.GTermPattern} {s : TimeMetaId} (hs : GeneratesAt registry ctx n s)
    (hlen : ¬(freshGenerations ctx).length < 2) :
    s ∈ generatingSlots registry ctx n := by
  obtain ⟨ns, hns, hn⟩ := hs
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
  unfold generatingSlots
  simp only [hlen, ↓reduceIte]
  refine List.mem_filterMap.mpr ⟨_, mem_freshGenerations_of_node hns hp, ?_⟩
  simp only [resolveN_ctxDefs_resolveN, ↓reduceIte]

/-- **Two nodes of two classes that generate one fresh name give a move**: the search's eager
collision tier proposes `freshUnique` on the name (`pendingGenerated`), whose case adds the
equality of the two slots, which the leaf lacks. -/
theorem acceptedMoves_ne_nil_of_generated {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {D : CriteriaData Sig} {ctx : Ctx Sig}
    {memo : Memo Sig} {next : Supply} {n : Sig.GTermPattern} {s t : TimeMetaId}
    (hs : GeneratesAt registry ctx n s) (ht : GeneratesAt registry ctx n t)
    (hcls : classRep (slotClasses (readCtx ctx)) s.val ≠
      classRep (slotClasses (readCtx ctx)) t.val) :
    acceptedMoves registry D ctx memo next ≠ [] := by
  have hp := mem_pendingGenerated hs ht hcls
  have hlen : ¬(freshGenerations ctx).length < 2 := by
    intro hl
    have : pendingGenerated registry ctx = [] := by
      unfold pendingGenerated
      simp [hl]
    rw [this] at hp
    cases hp
  obtain ⟨cs, hc⟩ := collisionCases_freshUnique_generated (registry := registry)
    (D := D) (next := next)
    (mem_generatingSlots_of_generatesAt hs hlen) (mem_generatingSlots_of_generatesAt ht hlen) hcls
  exact SolvedForm.acceptedMoves_ne_nil_of_collision
    (mem_collisionMoves_of_pendingGenerated (next := next) (sub := D.eagerSubstitution) hp) hc

end Tamalean.Metatheory.Refutation.Search
