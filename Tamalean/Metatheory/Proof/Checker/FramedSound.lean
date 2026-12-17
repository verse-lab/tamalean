module

public import Tamalean.Engine.Proof.Checker.Framed
public import Tamalean.Metatheory.Proof.Checker.LeafPlanCheckerSound

/-!
# The plan checker with a frame: the proofs

`checkFramedFrom` runs each reduction of a plan on the constraints of the context a frame names
(`Ctx.reads`), and puts what the case adds in front of the whole context (`frameCase`).  It is
sound whatever the frame says, because every reduction is sound in the extending form
(`checkReductionFromG_caseExtendsOn`): the constraints read are constraints of the context
(`Ctx.mem_of_mem_reads`), so the valuation that realizes the context realizes them, and the
context's supply bounds them; the reduction then has a case that holds under valuations that
agree with the context's below the supply, and under those the constraints of the context that
were not read still hold (`holds_of_agree`).  So the case in front of the context is realized,
and bounded by the case's supply (`framedCase_sound`).  A closer runs on constraints of the
context too.

`checkFramedFrom_soundOn` is the induction over the frame, as `checkLeafPlanFrom_soundOn` is over
the plan; `checkFramedPiece_sound_graphOn` and its forms are what the tactics close a goal or a
piece of a plan with, as `checkLeafPlanPiece_sound_graphOn` and its forms.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- Every constraint `Ctx.pick` gives is a constraint of the context. -/
theorem Ctx.mem_of_mem_pick : ∀ (gaps : List Nat) (ctx : Ctx Sig) {c : Constraint Sig},
    c ∈ Ctx.pick gaps ctx → c ∈ ctx
  | [], _, _, h => by simp [Ctx.pick] at h
  | g :: gs, ctx, c, h => by
      unfold Ctx.pick at h
      split at h
      · simp at h
      · rename_i x rest heq
        have hsub : ∀ y ∈ x :: rest, y ∈ ctx := fun y hy => List.mem_of_mem_drop (heq ▸ hy)
        rcases List.mem_cons.mp h with rfl | h
        · exact hsub _ List.mem_cons_self
        · exact hsub _ (List.mem_cons_of_mem _ (Ctx.mem_of_mem_pick gs rest h))

/-- Every constraint a node of a frame names is a constraint of the context. -/
theorem Ctx.mem_of_mem_reads {ctx : Ctx Sig} {gaps perm : List Nat} {c : Constraint Sig}
    (h : c ∈ ctx.reads gaps perm) : c ∈ ctx := by
  unfold Ctx.reads at h
  split at h
  · exact Ctx.mem_of_mem_pick gaps ctx h
  · exact Ctx.mem_of_mem_pick gaps ctx (Ctx.mem_of_mem_atPositions h)

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- A constraint of a framed case is one of the case or one of the context. -/
theorem mem_frameCase {whole : Bool} {n : Nat} {ctx c : Ctx Sig} {x : Constraint Sig}
    (h : x ∈ frameCase whole n ctx c) : x ∈ c ∨ x ∈ ctx := by
  unfold frameCase at h
  rcases List.mem_append.mp h with h | h
  · cases whole
    · exact .inl (List.mem_of_mem_take h)
    · exact .inl h
  · exact .inr h

/-- A part of a realized context is realized. -/
theorem CtxRealized.of_subset {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx ctx' : Ctx Sig} (h : ∀ c ∈ ctx', c ∈ ctx) :
    CtxRealized registry dt ctx → CtxRealized registry dt ctx' :=
  fun ⟨tv, iv, π, hπ, hc⟩ => ⟨tv, iv, π, hπ, fun c hc' => hc c (h c hc')⟩

section SoundGraphOn

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry] [RegistryEvidence registry]
  (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
  (S : List (GraphSource Sig)) {NR : GDetailedTrace Sig → Prop}
  (hsources : ∀ g ∈ S, g.ExtendsOn registry NR)

include hsources

/-- **A reduction run on a part of a realized context has a case that, in front of the context,
is realized and bounded by its supply**: the part is realized by the context's valuations and
bounded by its supply, the reduction has a case in the extending form
(`checkReductionFromG_caseExtendsOn`), and the context's constraints hold under the case's
valuations, which agree with the context's below its supply (`holds_of_agree`). -/
theorem framedCase_sound {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) {next : Supply} {ctx part : Ctx Sig}
    (hpart : ∀ c ∈ part, c ∈ ctx)
    {r : Reduction Sig} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkReductionFromG registry (R.checkerData.withGraphSources S) next part r =
      some cases)
    (whole : Bool) (n : Nat) (hreal : CtxRealized registry dt ctx) :
    ∃ c ∈ cases, c.1.Bounds (frameCase whole n ctx c.2) ∧
      CtxRealized registry dt (frameCase whole n ctx c.2) := by
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨c, hmem, hT, hS, hb, tv', iv', htv, hiv, hholds⟩ :=
    checkReductionFromG_caseExtendsOn registry R S hsources hv hn hnr hπ
      (hnext.of_subset hpart) hred fun x hx => henv x (hpart x hx)
  refine ⟨c, hmem, .of_lt (fun x hx m hm => ?_) (fun x hx s hs => ?_), tv', iv', π, hπ,
    fun x hx => ?_⟩
  · rcases mem_frameCase hx with hx | hx
    · exact hb.term_lt hx hm
    · exact Nat.lt_of_lt_of_le (hnext.term_lt hx hm) hT
  · rcases mem_frameCase hx with hx | hx
    · exact hb.slot_lt hx hs
    · exact Nat.lt_of_lt_of_le (hnext.slot_lt hx hs) hS
  · rcases mem_frameCase hx with hx | hx
    · exact hholds x hx
    · exact holds_of_agree hnext htv hiv hx (henv x hx)

-- the companion theorem uses `hsources` only through the mutual call
set_option linter.unusedSectionVars false in
mutual
/-- **The checker of plans with a frame is sound from a supply** that bounds the context, over
non-redundant traces, with graph sources certified over the traces `NR` keeps, on a trace the
criteria keep that `NR` keeps: if `checkFramedFrom` accepts a plan with a frame in a context, with
the obligations `leaves`, and no valuation realizes an obligation on that trace, then none
realizes the context.  Whatever the frame. -/
theorem checkFramedFrom_soundOn {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) :
    ∀ (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig)
      (leaves : List (Ctx Sig)),
      checkFramedFrom registry (R.checkerData.withGraphSources S) next ctx f plan =
        some leaves →
      next.Bounds ctx →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      CtxRealized registry dt ctx → False
  | .lean, _, _, ctx, leaves, hchk, _, hleaves, hreal => by
      simp only [checkFramedFrom, Option.some.injEq] at hchk
      subst hchk
      exact hleaves ctx (List.mem_singleton.mpr rfl) hreal
  | .close gaps perm, plan, _, ctx, leaves, hchk, _, _, hreal => by
      cases plan with
      | reduce r ps => simp [checkFramedFrom] at hchk
      | leaf h =>
          cases h with
          | lean => simp [checkFramedFrom] at hchk
          | closer c keep =>
              simp only [checkFramedFrom] at hchk
              split at hchk
              · rename_i hc
                exact NamedCloser.check_sound hv hn
                  (by rwa [NamedCloser.check_withGraphSources] at hc)
                  (CtxRealized.of_subset (fun _ h => Ctx.mem_of_mem_reads h) hreal)
              · exact absurd hchk (by simp)
  | .trim gaps f, plan, next, ctx, leaves, hchk, hnext, hleaves, hreal => by
      simp only [checkFramedFrom] at hchk
      exact checkFramedFrom_soundOn hv hn hnr f plan next (Ctx.pick gaps ctx) leaves hchk
        (hnext.of_subset fun _ h => Ctx.mem_of_mem_pick gaps ctx h) hleaves
        (CtxRealized.of_subset (fun _ h => Ctx.mem_of_mem_pick gaps ctx h) hreal)
  | .bump term slot f, plan, next, ctx, leaves, hchk, hnext, hleaves, hreal => by
      simp only [checkFramedFrom] at hchk
      exact checkFramedFrom_soundOn hv hn hnr f plan _ ctx leaves hchk
        ⟨Nat.le_trans hnext.1 (Nat.le_max_left _ _), Nat.le_trans hnext.2 (Nat.le_max_left _ _)⟩
        hleaves hreal
  | .reduce gaps perm whole fs, plan, next, ctx, leaves, hchk, hnext, hleaves, hreal => by
      cases plan with
      | leaf h => simp [checkFramedFrom] at hchk
      | reduce r ps =>
          simp only [checkFramedFrom] at hchk
          cases hred : checkReductionFromG registry (R.checkerData.withGraphSources S) next
              (ctx.reads gaps perm) r with
          | none => rw [hred] at hchk; exact absurd hchk (by simp)
          | some cases =>
              rw [hred] at hchk
              exact checkFramedListFrom_soundOn hv hn hnr fs cases ps ctx
                (readsLength gaps perm) whole leaves hchk hleaves
                (framedCase_sound registry R S hsources hv hn hnr
                  (fun _ h => Ctx.mem_of_mem_reads h) hnext hred whole _ hreal)
/-- Companion induction for `checkFramedFrom_soundOn`: the obligations of the realized case,
which its supply bounds, are among the collected ones. -/
theorem checkFramedListFrom_soundOn {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt) :
    ∀ (fs : List Frame) (cases : List (Supply × Ctx Sig)) (plans : List (LeafPlan Sig))
      (ctx : Ctx Sig) (n : Nat) (whole : Bool) (leaves : List (Ctx Sig)),
      checkFramedListFrom registry (R.checkerData.withGraphSources S) ctx n whole cases fs
        plans = some leaves →
      (∀ l ∈ leaves, CtxRealized registry dt l → False) →
      (∃ c ∈ cases, c.1.Bounds (frameCase whole n ctx c.2) ∧
        CtxRealized registry dt (frameCase whole n ctx c.2)) → False
  | f :: fs, c₀ :: rest, plan :: plans, ctx, n, whole, leaves, hchk, hleaves, hex => by
      simp only [checkFramedListFrom] at hchk
      cases h₁ : checkFramedFrom registry (R.checkerData.withGraphSources S)
          c₀.1 (frameCase whole n ctx c₀.2) f plan with
      | none => rw [h₁] at hchk; exact absurd hchk (by simp)
      | some l₁ =>
        cases h₂ : checkFramedListFrom registry
            (R.checkerData.withGraphSources S) ctx n whole rest fs plans with
        | none => rw [h₁, h₂] at hchk; exact absurd hchk (by simp)
        | some l₂ =>
          rw [h₁, h₂] at hchk
          simp only [Option.some.injEq] at hchk
          subst hchk
          obtain ⟨c, hmem, hbounds, hreal'⟩ := hex
          rcases List.mem_cons.mp hmem with h | h
          · exact checkFramedFrom_soundOn hv hn hnr f plan c₀.1 _ l₁ h₁ (h ▸ hbounds)
              (fun l hl => hleaves l (List.mem_append.mpr (.inl hl))) (h ▸ hreal')
          · exact checkFramedListFrom_soundOn hv hn hnr fs rest plans ctx n whole l₂ h₂
              (fun l hl => hleaves l (List.mem_append.mpr (.inr hl))) ⟨c, h, hbounds, hreal'⟩
  | _, [], _, _, _, _, _, _, _, hex => by
      obtain ⟨_, hmem, _⟩ := hex
      exact absurd hmem (by simp)
  | [], _ :: _, _, _, _, _, _, hchk, _, _ => by simp [checkFramedListFrom] at hchk
  | _ :: _, _ :: _, [], _, _, _, _, hchk, _, _ => by simp [checkFramedListFrom] at hchk
end

/-- **A plan with a frame, or a piece of one, with graph sources** certified over the traces `NR`
keeps: if a supply bounds a context and `checkFramedFrom` accepts a plan with a frame from them
with the obligations `leaves`, and no valuation realizes an obligation on a valid trace the
criteria keep that `NR` keeps, then none realizes the context.  What the tactics close a goal
with under `tamalean.check "framed"`, as `checkLeafPlanPiece_sound_graphOn` under `"kernel"`. -/
theorem checkFramedPiece_sound_graphOn {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hn : R.NonRedundant dt) (hnr : NR dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧
      checkFramedFrom registry (R.checkerData.withGraphSources S) next ctx f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkFramedFrom_soundOn registry R S hsources hv hn hnr f plan next ctx leaves hchk.2 hchk.1
    hleaves

end SoundGraphOn

/-- **A plan with a frame, with graph sources** certified over the traces the criteria keep. -/
theorem checkFramedPiece_sound_graph (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry R.NonRedundant)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧
      checkFramedFrom registry (R.checkerData.withGraphSources S) next ctx f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkFramedPiece_sound_graphOn registry R S hsources hv hn hn f plan next ctx leaves hchk
    hleaves

/-- **A plan with a frame**, with the criteria's own data, which has no graph source. -/
theorem checkFramedPiece_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    (R : RedundancyCriteria registry) [ReductionEvidence R] [ReductionEvidenceSound R]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) (hn : R.NonRedundant dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧
      checkFramedFrom registry R.checkerData next ctx f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkFramedPiece_sound_graph registry R [] (fun _ h => nomatch h) hv hn f plan next ctx leaves
    hchk hleaves

/-- **A plan with a frame over every trace**: with the data of no criteria. -/
theorem checkFramedPiece_sound_all (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧ checkFramedFrom registry
      (RedundancyCriteria.none (registry := registry)).checkerData next ctx f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkFramedPiece_sound registry RedundancyCriteria.none hv trivial f plan next ctx leaves hchk
    hleaves

/-- **A plan with a frame over every trace with graph sources**, each certified over every
trace. -/
theorem checkFramedPiece_sound_all_graph (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] [RegistryEvidence registry]
    (S : List (GraphSource Sig)) (hsources : ∀ g ∈ S, g.ExtendsOn registry fun _ => True)
    {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (f : Frame) (plan : LeafPlan Sig) (next : Supply) (ctx : Ctx Sig) (leaves : List (Ctx Sig))
    (hchk : next.Bounds ctx ∧ checkFramedFrom registry
      ((RedundancyCriteria.none (registry := registry)).checkerData.withGraphSources S) next ctx
        f plan = some leaves)
    (hleaves : ∀ l ∈ leaves, CtxRealized registry dt l → False) :
    CtxRealized registry dt ctx → False :=
  checkFramedPiece_sound_graph registry RedundancyCriteria.none S hsources hv trivial f plan next
    ctx leaves hchk hleaves

end Tamalean.Metatheory.Refutation.Checker
