module

public import Tamalean.Metatheory.Search.CertifyData
public import Tamalean.Metatheory.Proof.Checker.FramedSound
public import Tamalean.Engine.Search.FramedGuard
public import Tamalean.Engine.Search.SliceSettle

/-!
# The framed answer is accepted

Under `tamalean.settle "slice"` the tactic hands the kernel, for each piece of a plan, the
equation `Supply.Bounds next start ∧ checkFramedFrom registry D next start frame sub = some leaves`
(`framedPieceTheorem`, `Tactics/FramedCheck.lean`): `sub` the plan's sub-plan at the piece's
position, `start` the goal's context at the root and the piece's own start elsewhere, `leaves` the
starts of the pieces cut out of it, each closed by its own piece's theorem through
`checkFramedPiece_sound` and its forms.  The frames come from untrusted compiled code, of which
nothing is proved; the tactic takes them through a guard (`FramedGuard.lean`), which evaluates
those equations once, in compiled code, and returns the framed answer only where they hold.

This module proves what that gives, about the guard alone:

* **The guard establishes the equations** (`framedGuardWhy_eq_none`, `PiecesAccepted`): where it
  passes, a piece is at the root, no two pieces are at one position, and every piece's equation
  holds, each piece cut out of a piece being deeper than it.  So the pieces compose
  (`PiecesAccepted.refutes`): from the soundness of one piece, by induction from the deepest, the
  goal's context is refuted; for the plan checker's own soundness theorems
  `PiecesAccepted.not_realized_graphOn` and its forms.
* **The framed answer is accepted** (`framedAnswer_accepted`, `FramedAccepted`): the answer the
  guard lets through encodes a plan and pieces with those properties, and hands no leaf to Lean's
  context.  So is the tactic's own framing of a settled plan (`framePiecesGuarded_accepted`).
* **The guarded settling** (`guardedSettling_cases`) returns either the search's own settling's
  answer, with no pieces, or a framed answer that is accepted.  So the stages of `certifyData` and
  `allTracesData` with it (`certifyGuarded_cases`, `allTracesGuarded_cases`) give either the
  answer `certifyData` (`allTracesData`) gives, about which `CertifyData.lean` and
  `Completeness.lean` prove what they prove, or a framed plan that is accepted, where the search
  found a plan.

What is claimed is that the answer is accepted, not that the framed answer is the one taken: where
the guard fails the answer is the search's own settling's, with nothing lost but speed.  As on the
old path, the rebuilding of the data as the terms the kernel checks is the tactic's, and the
kernel's resources are outside the statements.  The kernel form of `checkFramedFrom`
(`tamalean.kernelPrecompute`) is equal to it by a proved equation, and a registry written as a
literal is equal to the registry by `rfl` (`checkFramedFrom_along`), so the equations transfer to
what the kernel evaluates.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
/-! ## The guard establishes the equations -/

/-- **The pieces of a framed answer the kernel accepts**, for the plan `plan` of the goal's context
`ctx`: a piece is at the root; no two pieces are at one position (the tactic finds a piece by its
position); and for every piece, its supply bounds the context it starts from (`FramePiece.startIn`:
the goal's context at the root), each piece cut out of it is deeper than it, and the framed
checker accepts the sub-plan at its position, with its frame, with the starts of the pieces cut
out of it as the leaves: the equations the tactic hands the kernel. -/
structure PiecesAccepted (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (plan : LeafPlan Sig)
    (ps : List (FramePiece Sig)) : Prop where
  root : ∃ p ∈ ps, p.path = []
  nodup : (ps.map (·.path)).Nodup
  piece : ∀ p ∈ ps, p.next.Bounds (p.startIn ctx) ∧ (∀ q ∈ p.subs, p.path.length < q.length) ∧
    ∃ leaves sub, pieceLeaves? ctx ps p = some leaves ∧ leafPlanAt plan p.path = some sub ∧
      checkFramedFrom registry D p.next (p.startIn ctx) p.frame sub = some leaves

section Guard

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [RegistryEvidence registry]
  {D : CriteriaData Sig} {ctx : Ctx Sig} {plan : LeafPlan Sig} {ps : List (FramePiece Sig)}

/-- **A piece the guard accepts is one whose equation holds** (`pieceAccepted`). -/
theorem pieceAccepted_eq_true {p : FramePiece Sig} :
    pieceAccepted registry D ctx plan ps p = true ↔
      p.next.Bounds (p.startIn ctx) ∧ (∀ q ∈ p.subs, p.path.length < q.length) ∧
      ∃ leaves sub, pieceLeaves? ctx ps p = some leaves ∧ leafPlanAt plan p.path = some sub ∧
        checkFramedFrom registry D p.next (p.startIn ctx) p.frame sub = some leaves := by
  unfold pieceAccepted
  cases hl : pieceLeaves? ctx ps p with
  | none => simp
  | some leaves =>
      cases hs : leafPlanAt plan p.path with
      | none => simp
      | some sub => simp [and_assoc]

/-- **The guard passes only on pieces the kernel accepts** (`framedGuardWhy`, `PiecesAccepted`). -/
theorem framedGuardWhy_eq_none (h : framedGuardWhy registry D ctx plan ps = none) :
    PiecesAccepted registry D ctx plan ps := by
  unfold framedGuardWhy at h
  split at h
  · cases h
  rename_i hroot
  split at h
  · cases h
  rename_i hnd
  split at h
  · cases h
  rename_i hfind
  simp only [Bool.not_eq_true', Bool.not_eq_false, decide_eq_true_eq] at hroot hnd
  refine ⟨?_, by simpa using hnd, fun p hp => ?_⟩
  · obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hroot
    exact ⟨p, hp, by simpa using he⟩
  · have := List.find?_eq_none.mp hfind p hp
    exact pieceAccepted_eq_true.mp (by simpa using this)

/-- **The guard passes on every answer whose pieces the kernel accepts**: it rejects nothing it
need not, so the fallback is taken only where the framed answer would not be accepted. -/
theorem framedGuardWhy_eq_none_of_accepted (h : PiecesAccepted registry D ctx plan ps) :
    framedGuardWhy registry D ctx plan ps = none := by
  obtain ⟨⟨r, hr, hrp⟩, hnd, hpiece⟩ := h
  have hany : ps.any (·.path.isEmpty) = true :=
    List.any_eq_true.mpr ⟨r, hr, by simp [hrp]⟩
  have hfind : ps.find? (!pieceAccepted registry D ctx plan ps ·) = none :=
    List.find?_eq_none.mpr fun p hp => by
      simp [pieceAccepted_eq_true.mpr (hpiece p hp)]
  unfold framedGuardWhy
  simp [hany, hnd, hfind]

/-- **The guard is the acceptance of the pieces**: it passes exactly where the kernel accepts them
(`PiecesAccepted`). -/
theorem framedGuardWhy_eq_none_iff :
    framedGuardWhy registry D ctx plan ps = none ↔ PiecesAccepted registry D ctx plan ps :=
  ⟨framedGuardWhy_eq_none, framedGuardWhy_eq_none_of_accepted⟩

/-- **Pieces the guard lets through are accepted, and encode as the tactic reads them.** -/
theorem framedPieces?_ok {out : List FramePieceD}
    (h : framedPieces? registry D ctx plan ps = .ok out) :
    ps.mapM (encodePiece registry) = some out ∧ PiecesAccepted registry D ctx plan ps := by
  unfold framedPieces? at h
  split at h
  · cases h
  · rename_i hg
    split at h
    · rename_i out' he
      cases h
      exact ⟨he, framedGuardWhy_eq_none hg⟩
    · cases h

end Guard

/-! ## The pieces compose -/

/-- The elements of a list `mapM` gives are values of the function on elements of the list. -/
theorem mem_of_mapM_eq_some {α β : Type _} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, h, y, hy => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      simp at hy
  | x :: l, ys, h, y, hy => by
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind] at h
      cases hx : f x with
      | none => simp [hx] at h
      | some b =>
          cases hl : l.mapM f with
          | none => simp [hx, hl] at h
          | some bs =>
              simp only [hx, hl, Option.bind_some, Option.some.injEq] at h
              subst h
              rcases List.mem_cons.mp hy with rfl | hy
              · exact ⟨x, List.mem_cons_self .., hx⟩
              · obtain ⟨x', hx', hf⟩ := mem_of_mapM_eq_some hl y hy
                exact ⟨x', List.mem_cons_of_mem _ hx', hf⟩

/-- **The pieces compose**: where every piece's equation holds, a property of contexts that the
soundness of one piece carries from its leaves to its start (`checkFramedPiece_sound` and its
forms, for "no valuation realizes the context") holds of the goal's context.  By induction from
the deepest piece: the leaves of a piece are the starts of the pieces cut out of it, which are
deeper. -/
theorem PiecesAccepted.refutes {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {ctx : Ctx Sig} {plan : LeafPlan Sig}
    {ps : List (FramePiece Sig)} {P : Ctx Sig → Prop}
    (hsound : ∀ (f : Frame) (sub : LeafPlan Sig) (next : Supply) (c : Ctx Sig)
      (leaves : List (Ctx Sig)),
      next.Bounds c ∧ checkFramedFrom registry D next c f sub = some leaves →
      (∀ l ∈ leaves, P l) → P c)
    (h : PiecesAccepted registry D ctx plan ps) : P ctx := by
  let M := (ps.map (·.path.length)).sum
  have hsum : ∀ (l : List Nat), ∀ a ∈ l, a ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · have := ih a ha
          simp only [List.sum_cons]
          omega
  have hM : ∀ p ∈ ps, p.path.length ≤ M := fun p hp =>
    hsum _ _ (List.mem_map_of_mem hp)
  have hall : ∀ k, ∀ p ∈ ps, M - p.path.length = k → P (p.startIn ctx) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hp hk
      obtain ⟨hb, hdeep, leaves, sub, hl, -, hchk⟩ := h.piece p hp
      refine hsound p.frame sub p.next _ leaves ⟨hb, hchk⟩ fun l hlm => ?_
      obtain ⟨q, hq, hql⟩ := mem_of_mapM_eq_some hl l hlm
      obtain ⟨p', hp'eq, rfl⟩ := Option.map_eq_some_iff.mp hql
      have hp'mem : p' ∈ ps := List.mem_of_find?_eq_some hp'eq
      have hp'path : p'.path = q := by simpa using List.find?_some hp'eq
      have hlt : p.path.length < p'.path.length := hp'path ▸ hdeep q hq
      have hle := hM p' hp'mem
      exact ih (M - p'.path.length) (by omega) p' hp'mem rfl
  obtain ⟨r, hr, hrp⟩ := h.root
  have := hall _ r hr rfl
  unfold FramePiece.startIn at this
  rw [hrp] at this
  exact this

mutual
/-- **The framed checker reads neither the search's heuristic nor its induction hypotheses.** -/
theorem checkFramedFrom_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {h : Heuristic Sig}
    {H : List (NNFFormula Sig)} :
    ∀ (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig),
      checkFramedFrom registry ((D.withHeuristic h).withHypotheses H) next ctx f plan =
        checkFramedFrom registry D next ctx f plan
  | .lean, _, _, _ => rfl
  | .close gaps perm, plan, _, ctx => by
      cases plan with
      | reduce r ps => rfl
      | leaf h =>
          cases h with
          | lean => rfl
          | closer c keep => simp only [checkFramedFrom, NamedCloser.check_withSearch]
  | .trim gaps f, plan, next, ctx => by
      simp only [checkFramedFrom]
      exact checkFramedFrom_withSearch f plan next _
  | .bump term slot f, plan, next, ctx => by
      simp only [checkFramedFrom]
      exact checkFramedFrom_withSearch f plan _ ctx
  | .reduce gaps perm whole fs, plan, next, ctx => by
      cases plan with
      | leaf h => rfl
      | reduce r ps =>
          simp only [checkFramedFrom, checkReductionFromG_withSearch]
          cases checkReductionFromG registry D next (ctx.reads gaps perm) r with
          | none => rfl
          | some cs => exact checkFramedListFrom_withSearch fs cs ps ctx _ whole
/-- Companion of `checkFramedFrom_withSearch`. -/
theorem checkFramedListFrom_withSearch {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {h : Heuristic Sig}
    {H : List (NNFFormula Sig)} :
    ∀ (fs : List Frame) (cases : List (Supply × Ctx Sig)) (plans : List (LeafPlan Sig))
      (ctx : Ctx Sig) (n : Nat) (whole : Bool),
      checkFramedListFrom registry ((D.withHeuristic h).withHypotheses H) ctx n whole cases fs
          plans =
        checkFramedListFrom registry D ctx n whole cases fs plans
  | [], [], [], _, _, _ => rfl
  | f :: fs, c :: cs, p :: ps, ctx, n, whole => by
      simp only [checkFramedListFrom, checkFramedFrom_withSearch f p c.1,
        checkFramedListFrom_withSearch fs cs ps ctx n whole]
  | [], _ :: _, _, _, _, _ => rfl
  | [], [], _ :: _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | _ :: _, _ :: _, [], _, _, _ => rfl
end

/-- **The pieces the guard lets through refute the goal's context**, with graph sources certified
over the traces `NR` keeps, on a valid trace the criteria keep that `NR` keeps, the search's
heuristic and induction hypotheses in the data or not: `PiecesAccepted.refutes` with
`checkFramedPiece_sound_graphOn`. -/
theorem PiecesAccepted.not_realized_graphOn {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
    (hsources : ∀ g ∈ S, g.ExtendsOn registry NR)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    {ctx : Ctx Sig} {plan : LeafPlan Sig} {ps : List (FramePiece Sig)}
    (h : PiecesAccepted registry
      (((R.checkerData.withGraphSources S).withHeuristic heuristic).withHypotheses hypotheses)
      ctx plan ps)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (hnr : NR dt) : ¬ CtxRealized registry dt ctx :=
  h.refutes (P := fun c => CtxRealized registry dt c → False)
    fun f sub next c leaves hchk hleaves =>
      checkFramedPiece_sound_graphOn registry R S hsources hv hn hnr f sub next c leaves
        ⟨hchk.1, by rw [← checkFramedFrom_withSearch]; exact hchk.2⟩ hleaves

/-- **The pieces the guard lets through refute the goal's context**, with graph sources certified
over the traces the criteria keep (`checkFramedPiece_sound_graph`). -/
theorem PiecesAccepted.not_realized_graph {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)
    {heuristic : Heuristic Sig} {hypotheses : List (NNFFormula Sig)}
    {ctx : Ctx Sig} {plan : LeafPlan Sig} {ps : List (FramePiece Sig)}
    (h : PiecesAccepted registry
      (((R.checkerData.withGraphSources S).withHeuristic heuristic).withHypotheses hypotheses)
      ctx plan ps)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt) :
    ¬ CtxRealized registry dt ctx :=
  h.not_realized_graphOn R S hsources hv hn hn

/-! ## The framed answer is accepted -/

/-- **A framed answer the kernel accepts**: the data `d` encode a plan and hand no leaf to Lean's
context, the pieces `hd` encode pieces of that plan the kernel accepts (`PiecesAccepted`), as the
tactic reads them (`encodePiece`), and they are about a plan of `d`'s nodes (which the tactic
matches the pieces to the plan by). -/
@[expose] def FramedAccepted (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig) (d : LeafPlanData)
    (hd : SliceHanded) : Prop :=
  ∃ (plan : LeafPlan Sig) (ps : List (FramePiece Sig)),
    encodeLeafPlan registry plan = some d.plan ∧ d.leaves = [] ∧ hd.2.2.2 = d.nodes ∧
      ps.mapM (encodePiece registry) = some hd.1 ∧ PiecesAccepted registry D ctx plan ps

/-- **The framed answer the guard lets through is accepted** (`framedAnswer`). -/
theorem framedAnswer_accepted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {ctx : Ctx Sig}
    {c : FramedCandidate Sig} {d : LeafPlanData} {hd : SliceHanded}
    (h : framedAnswer registry D ctx c = .ok (d, hd)) : FramedAccepted registry D ctx d hd := by
  unfold framedAnswer at h
  split at h
  · cases h
  · rename_i out hp
    split at h
    · cases h
    · rename_i lpD he
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨henc, hacc⟩ := framedPieces?_ok hp
      exact ⟨c.plan, c.pieces, he, rfl, rfl, henc, hacc⟩

/-- **The tactic's own framing of a plan, guarded, is accepted** (`framePiecesGuarded`): the
framed check of a plan the search settled, where its settling gave no pieces. -/
theorem framePiecesGuarded_accepted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {bound : Nat} {ctx : Ctx Sig}
    {plan : LeafPlan Sig} {out : List FramePieceD} {stats : Array FrameStat}
    (h : framePiecesGuarded registry D bound ctx plan = some (out, stats)) :
    ∃ ps : List (FramePiece Sig), ps.mapM (encodePiece registry) = some out ∧
      PiecesAccepted registry D ctx plan ps := by
  unfold framePiecesGuarded at h
  simp only [Option.bind_eq_bind] at h
  cases hf : framePieces registry D bound (Supply.ofCtx ctx) ctx plan with
  | none => simp [hf] at h
  | some r =>
      obtain ⟨pieces, stats'⟩ := r
      simp only [hf, Option.bind_some] at h
      split at h
      · rename_i out' hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨henc, hacc⟩ := framedPieces?_ok hp
        exact ⟨pieces, henc, hacc⟩
      · cases h

/-! ## The guarded settling -/

/-- **The guarded settling returns the search's own settling's answer with no pieces, or a framed
answer that is accepted** (`guardedSettling`), whatever proposed it. -/
theorem guardedSettling_cases (propose : Framer Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig) (ctx : Ctx Sig)
    (p : Thunk (FoundPlan Sig)) :
    ((guardedSettling propose registry D ctx p).encode () = (settledPlan registry D ctx p).encode () ∧
        (guardedSettling propose registry D ctx p).framed () = none) ∨
      ∃ d hd, (guardedSettling propose registry D ctx p).encode () = .plan d ∧
        (guardedSettling propose registry D ctx p).framed () = some hd ∧
        FramedAccepted registry D ctx d hd := by
  simp only [guardedSettling, Thunk.get]
  cases hp : propose ctx p with
  | none => exact .inl ⟨rfl, rfl⟩
  | some c =>
      dsimp only
      cases ha : framedAnswer registry D ctx c with
      | error e => exact .inl ⟨rfl, rfl⟩
      | ok r =>
          obtain ⟨d, hd⟩ := r
          exact .inr ⟨d, hd, rfl, rfl, framedAnswer_accepted ha⟩

/-! ## The stages with the guarded settling -/

/-- **The stages of `certifyData` with any settling** (`certifyStagedWith`) answer as
`certifyData` where the search answers at once, and else have found the plan `certifyData` settles
and encodes (`settledPlan`), which `synthPlanE` returns settled. -/
theorem certifyStagedWith_cases (S : Settling Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry))
    (fuel : Nat) (ctx : Ctx Sig) (raise : String) (want : Option (Wanted Sig))
    (probablyFalse : List String) :
    (∃ a, certifyStagedWith S registry D lemmas fuel ctx raise want probablyFalse =
        .answered a ∧ certifyData registry D lemmas fuel ctx raise want probablyFalse = a) ∨
      ∃ p : Thunk (FoundPlan Sig),
        certifyStagedWith S registry D lemmas fuel ctx raise want probablyFalse =
          .found (fun _ => S ctx p) ∧
        synthPlanE registry D fuel ctx =
          .ok (settleChain registry D (Supply.ofCtx ctx) ctx p.get) ∧
        certifyData registry D lemmas fuel ctx raise want probablyFalse =
          (settledPlan registry D ctx p).encode () := by
  rw [← certifyStaged_finish]
  have hu := fun p => synthPlanE_of_until (registry := registry) (D := D)
    (take := leafTake registry D want) (fuel := fuel) (ctx := ctx) (p := p)
  unfold certifyStagedWith certifyStaged at *
  unfold synthPlanUntil at hu
  dsimp only at *
  generalize goUntil (registry := registry) _ _ _ _ _ _ = g at *
  rcases g with ⟨_, w⟩ | ⟨_ | p, _⟩
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨p, rfl, hu _ rfl, rfl⟩

/-- **The stages of `allTracesData` with any settling** (`allTracesStagedWith`), as
`certifyStagedWith_cases`. -/
theorem allTracesStagedWith_cases (S : Settling Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] (D : CriteriaData Sig) (lemmas : List (ReusableLemma registry))
    (fuel : Nat) (ctx : Ctx Sig) (raise : String) (probablyFalse : List String) :
    (∃ a, allTracesStagedWith S registry D lemmas fuel ctx raise probablyFalse =
        .answered a ∧ allTracesData registry D lemmas fuel ctx raise probablyFalse = a) ∨
      ∃ p : Thunk (FoundPlan Sig),
        allTracesStagedWith S registry D lemmas fuel ctx raise probablyFalse =
          .found (fun _ => S ctx p) ∧
        synthPlanE registry D fuel ctx =
          .ok (settleChain registry D (Supply.ofCtx ctx) ctx p.get) ∧
        allTracesData registry D lemmas fuel ctx raise probablyFalse =
          (settledPlan registry D ctx p).encode () := by
  rw [← allTracesStaged_finish]
  have hu := fun p => synthPlanE_of_until (registry := registry) (D := D)
    (take := firstLeafStop) (fuel := fuel) (ctx := ctx) (p := p)
  unfold allTracesStagedWith allTracesStaged at *
  unfold synthPlanUntil at hu
  dsimp only at *
  generalize goUntil (registry := registry) _ _ _ _ _ _ = g at *
  rcases g with ⟨_, ⟨⟩⟩ | ⟨_ | p, _⟩
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨p, rfl, hu _ rfl, rfl⟩

/-- **What `certify` gets with the guarded settling is `certifyData`'s answer, or a framed plan
that is accepted**: the stages with `guardedSettling` (as `tamalean.settle "slice"` runs them,
`sliceSettled`), run through with the pieces they give (`CertifyStaged.finishFramed`), give
`certifyData`'s answer with no pieces, about which `CertifyData.lean` and `Completeness.lean`
prove what they prove; or, where the search found a plan, a plan with pieces that is accepted
(`FramedAccepted`).  Whatever proposed the framed answer. -/
theorem certifyGuarded_cases (propose : Framer Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig) (raise : String)
    (want : Option (Wanted Sig)) (probablyFalse : List String) :
    (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx raise want
        probablyFalse).finishFramed =
        (certifyData registry D lemmas fuel ctx raise want probablyFalse, none) ∨
      ∃ d hd p, (certifyStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx
          raise want probablyFalse).finishFramed = (.plan d, some hd) ∧
        FramedAccepted registry D ctx d hd ∧ synthPlanE registry D fuel ctx = .ok p := by
  rcases certifyStagedWith_cases (guardedSettling propose registry D) registry D lemmas fuel ctx
      raise want probablyFalse with ⟨a, hs, hc⟩ | ⟨p, hs, hsyn, hc⟩
  · exact .inl (by rw [hs, hc]; rfl)
  · rw [hs]
    rcases guardedSettling_cases propose registry D ctx p with ⟨he, hf⟩ | ⟨d, hd, he, hf, hacc⟩
    · exact .inl (by simp only [CertifyStaged.finishFramed, he, hf, hc])
    · exact .inr ⟨d, hd, _, by simp only [CertifyStaged.finishFramed, he, hf], hacc, hsyn⟩

/-- **What `certify_all_traces` (and `certify` asking no attack) gets with the guarded settling is
`allTracesData`'s answer, or a framed plan that is accepted**, as `certifyGuarded_cases`. -/
theorem allTracesGuarded_cases (propose : Framer Sig) (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry] (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig) (raise : String)
    (probablyFalse : List String) :
    (allTracesStagedWith (guardedSettling propose registry D) registry D lemmas fuel ctx raise
        probablyFalse).finishFramed =
        (allTracesData registry D lemmas fuel ctx raise probablyFalse, none) ∨
      ∃ d hd p, (allTracesStagedWith (guardedSettling propose registry D) registry D lemmas fuel
          ctx raise probablyFalse).finishFramed = (.plan d, some hd) ∧
        FramedAccepted registry D ctx d hd ∧ synthPlanE registry D fuel ctx = .ok p := by
  rcases allTracesStagedWith_cases (guardedSettling propose registry D) registry D lemmas fuel ctx
      raise probablyFalse with ⟨a, hs, hc⟩ | ⟨p, hs, hsyn, hc⟩
  · exact .inl (by rw [hs, hc]; rfl)
  · rw [hs]
    rcases guardedSettling_cases propose registry D ctx p with ⟨he, hf⟩ | ⟨d, hd, he, hf, hacc⟩
    · exact .inl (by simp only [CertifyStaged.finishFramed, he, hf, hc])
    · exact .inr ⟨d, hd, _, by simp only [CertifyStaged.finishFramed, he, hf], hacc, hsyn⟩

/-! ## The settling by the read trace -/

/-- **The settling by the read trace is the guarded settling** of the framed answer it proposes
(`sliceFramer`): what `tamalean.settle "slice"` runs. -/
theorem sliceSettled_eq_guarded (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig) :
    sliceSettled registry D =
      guardedSettling (sliceFramer 4 sliceSettledBound registry D) registry D := rfl

/-- **The read trace's framing of a plan, guarded, is accepted** (`slicePiecesDataIn`): the sliced
plan it gives, encoded, with pieces the kernel accepts. -/
theorem slicePiecesDataIn_accepted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {bound drop : Nat} {ctx : Ctx Sig}
    {plan : SliceIn Sig} {lpD : LeafPlanD} {out : List FramePieceD} {stats : Array FrameStat}
    {line : String} {nodes : Nat} {acc : SliceAcc}
    (h : slicePiecesDataIn registry D bound drop ctx plan =
      some (lpD, out, stats, line, nodes, acc)) :
    ∃ (sliced : LeafPlan Sig) (ps : List (FramePiece Sig)),
      encodeLeafPlan registry sliced = some lpD ∧ ps.mapM (encodePiece registry) = some out ∧
        PiecesAccepted registry D ctx sliced ps := by
  unfold slicePiecesDataIn at h
  simp only [Option.bind_eq_bind] at h
  cases hc : sliceCandidateIn registry D bound drop ctx plan with
  | none => simp [hc] at h
  | some r =>
      obtain ⟨sliced, pieces, stats', line', acc'⟩ := r
      simp only [hc, Option.bind_some] at h
      split at h
      · rename_i d hd' ha
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, -⟩ := h
        obtain ⟨plan', ps, henc, -, -, hmap, hacc⟩ := framedAnswer_accepted ha
        exact ⟨plan', ps, henc, hmap, hacc⟩
      · cases h

/-- **The read trace's framing of a hinted plan, guarded, is accepted** (`slicePiecesData`; no
tactic runs it: the framed check takes its pieces from the settling). -/
theorem slicePiecesData_accepted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    [RegistryEvidence registry] {D : CriteriaData Sig} {bound drop : Nat} {ctx : Ctx Sig}
    {plan : LeafPlan Sig} {lpD : LeafPlanD} {out : List FramePieceD} {stats : Array FrameStat}
    {line : String} {nodes : Nat}
    (h : slicePiecesData registry D bound drop ctx plan = some (lpD, out, stats, line, nodes)) :
    ∃ (sliced : LeafPlan Sig) (ps : List (FramePiece Sig)),
      encodeLeafPlan registry sliced = some lpD ∧ ps.mapM (encodePiece registry) = some out ∧
        PiecesAccepted registry D ctx sliced ps := by
  unfold slicePiecesData at h
  obtain ⟨⟨lpD', out', stats', line', nodes', acc⟩, hin, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, -⟩ := he
  exact slicePiecesDataIn_accepted hin

/-- **What `certify` gets under `tamalean.settle "slice"` is `certifyData`'s answer, or a framed
plan that is accepted** (`certifyGuarded_cases` for `sliceSettled`). -/
theorem certifySliced_cases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig) (raise : String)
    (want : Option (Wanted Sig)) (probablyFalse : List String) :
    (certifyStagedWith (sliceSettled registry D) registry D lemmas fuel ctx raise want
        probablyFalse).finishFramed =
        (certifyData registry D lemmas fuel ctx raise want probablyFalse, none) ∨
      ∃ d hd p, (certifyStagedWith (sliceSettled registry D) registry D lemmas fuel ctx
          raise want probablyFalse).finishFramed = (.plan d, some hd) ∧
        FramedAccepted registry D ctx d hd ∧ synthPlanE registry D fuel ctx = .ok p :=
  certifyGuarded_cases _ registry D lemmas fuel ctx raise want probablyFalse

/-- **What `certify_all_traces` gets under `tamalean.settle "slice"` is `allTracesData`'s answer,
or a framed plan that is accepted** (`allTracesGuarded_cases` for `sliceSettled`). -/
theorem allTracesSliced_cases (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry] (D : CriteriaData Sig)
    (lemmas : List (ReusableLemma registry)) (fuel : Nat) (ctx : Ctx Sig) (raise : String)
    (probablyFalse : List String) :
    (allTracesStagedWith (sliceSettled registry D) registry D lemmas fuel ctx raise
        probablyFalse).finishFramed =
        (allTracesData registry D lemmas fuel ctx raise probablyFalse, none) ∨
      ∃ d hd p, (allTracesStagedWith (sliceSettled registry D) registry D lemmas fuel
          ctx raise probablyFalse).finishFramed = (.plan d, some hd) ∧
        FramedAccepted registry D ctx d hd ∧ synthPlanE registry D fuel ctx = .ok p :=
  allTracesGuarded_cases _ registry D lemmas fuel ctx raise probablyFalse

end Tamalean.Metatheory.Refutation.Search
