module

public import Tamalean.Engine.Proof.Constraints.TimeGuardWitness
public import Tamalean.Metatheory.Proof.Constraints.TimeGuardSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound

/-!
# The time-guard closer, checked from a witness: the proofs

The witness checker (`timeGuardW`) is sound (`timeGuardW_sound`) by the lemmas the closer's own
soundness is proved from, each on the constraints the witness names for it, which a realization
of the context realizes: the guard (`timeGuards_sound`), the ordering (`before_sound`, on the
expansion, `Ctx.expand_holds`), the definitions (`ctxDefs_sound`) and the comparison of the two
actions after them (`actOpenEq_sound`).  The code it is about is in `TimeGuardWitness.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- Every constraint at a position of `ctx` is a constraint of `ctx`. -/
theorem Ctx.mem_of_mem_pickAt {ctx : Ctx Sig} {ps : List Nat} {c : Constraint Sig}
    (h : c ∈ ctx.pickAt ps) : c ∈ ctx := by
  obtain ⟨i, -, hi⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hi

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}

/-- **The witness checker of the time-guard closer is sound**: no valuation realizes a context in
which the witness names an observed action and a guard of that action whose bound the context
orders after it. -/
theorem timeGuardW_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {w : TimeGuardWitness}
    (h : timeGuardW registry ctx w = true) (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold timeGuardW at h
  split at h
  · rename_i g B s hg ho
    split at h
    · rename_i A i rest hgs
      simp only [Bool.and_eq_true] at h
      obtain ⟨hbefore, hact⟩ := h
      have hsub : ∀ ps, ∀ c ∈ ctx.pickAt ps, c.holds registry dt tv iv π :=
        fun ps c hc => henv c (Ctx.mem_of_mem_pickAt hc)
      have hlt := before_sound registry (Ctx.expand_holds (hsub w.order)) hbefore
      have hdefs := ctxDefs_sound registry (hsub w.eqs)
      have hobs : dt.actionAtIdx (B.evalT registry.theory tv) (iv s) :=
        henv _ (List.mem_of_getElem? ho)
      rw [actOpenEq_sound registry.theory tv hdefs hact] at hobs
      have hg1 : ∀ c ∈ [g], c.holds registry dt tv iv π := by
        intro c hc
        rw [List.mem_singleton.mp hc]
        exact henv _ (List.mem_of_getElem? hg)
      exact timeGuards_sound registry hg1 (by rw [hgs]; exact List.mem_cons_self) (iv s) hlt hobs
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## The definitions named too -/

/-- A definition a witness names holds under a realization of the context: it is one of the
context's equations split along argument-wise symbols (`ctxEqPairs_sound`). -/
theorem defAt?_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {d : DefAt}
    {mt : TermMetaId × Sig.GTermPattern} (h : defAt? registry.theory ctx d = some mt) :
    registry.theory.normTerm (tv mt.1) = registry.theory.normTerm (mt.2.eval tv) := by
  unfold defAt? at h
  split at h
  · rename_i a b hc
    split at h
    · rename_i e he
      have hmem : e ∈ ctxEqPairs registry.theory ctx := by
        unfold ctxEqPairs
        exact List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? hc, List.mem_of_getElem? he⟩
      have hval := ctxEqPairs_sound registry henv e hmem
      split at h
      · split at h
        · rename_i m hm
          obtain rfl := Option.some.inj h
          rw [hm] at hval
          exact hval.symm
        · exact absurd h (by simp)
      · split at h
        · rename_i m hm
          obtain rfl := Option.some.inj h
          rw [hm] at hval
          exact hval
        · exact absurd h (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- One substitution of definitions that hold keeps a term's value up to the normalizer
(`resolveN_sound`, at one round). -/
theorem subst_defsSubst_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv))
    (p : Sig.GTermPattern) :
    T.normTerm ((p.subst (defsSubst defs)).eval tv) = T.normTerm (p.eval tv) := by
  have h := resolveN_sound T tv hdefs 1 p
  simp only [resolveN] at h
  split at h
  · rename_i heq
    rw [heq]
  · exact h

/-- The definitions `defsAt` returns hold under a realization of the context, where those it
starts from do. -/
theorem defsAt_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ (ds : List DefAt) {acc σ : List (TermMetaId × Sig.GTermPattern)},
      (∀ d ∈ acc, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv)) →
      defsAt registry.theory ctx ds acc = some σ →
      ∀ d ∈ σ, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv)
  | [], acc, σ, hacc, h => by
      obtain rfl : acc = σ := by simpa [defsAt] using h
      exact hacc
  | d :: ds, acc, σ, hacc, h => by
      unfold defsAt at h
      split at h
      · rename_i mt hmt
        refine defsAt_sound registry henv ds (fun e he => ?_) h
        rcases List.mem_cons.mp he with rfl | he
        · rw [subst_defsSubst_sound registry.theory tv hacc]
          exact defAt?_sound registry henv hmt
        · exact hacc e he
      · exact absurd h (by simp)

private theorem map_eq_of_zip' {α β : Type _} (f g : α → β) : ∀ {as bs : List α},
    as.length = bs.length → (∀ ab ∈ as.zip bs, f ab.1 = g ab.2) → as.map f = bs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) (by simp), map_eq_of_zip' f g (by simpa using hl)
        (fun ab hab => h ab (by simp [hab]))⟩

/-- `actOpenEqBy` through a reading that keeps every term's value up to the normalizer: the two
actions have one value (`actOpenEq_sound`, for any such reading). -/
theorem actOpenEqBy_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {r : Sig.GTermPattern → Sig.GTermPattern}
    (hr : ∀ p, T.normTerm ((r p).eval tv) = T.normTerm (p.eval tv))
    {A B : GActionPattern Sig} (h : actOpenEqBy T r A B = true) :
    A.evalT T tv = B.evalT T tv := by
  have harg : ∀ {a b : Sig.GTermPattern}, openEq T (r a) (r b) = true →
      T.normTerm (a.eval tv) = T.normTerm (b.eval tv) := by
    intro a b hab
    have := openEq_sound T hab tv
    rwa [hr, hr] at this
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> cases B <;> simp only [actOpenEqBy, reduceCtorEq] at h
  case Fresh.Fresh a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case K.K a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case KU.KU a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case ProtoAction.ProtoAction x as y bs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
    simp only [GAction.eval, GAction.mapTerms, List.map_map, GAction.ProtoAction.injEq,
      true_and]
    exact map_eq_of_zip' _ _ hlen (fun ab hab => harg (hall ab hab))

/-- **The witness checker that names the definitions is sound.** -/
theorem timeGuardWD_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {w : TimeGuardWitnessD}
    (h : timeGuardWD registry ctx w = true) (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold timeGuardWD at h
  split at h
  · rename_i g B s hg ho
    split at h
    · rename_i A i rest hgs
      simp only [Bool.and_eq_true] at h
      obtain ⟨hbefore, hact⟩ := h
      split at hact
      · rename_i σ hσ
        have hsub : ∀ ps, ∀ c ∈ ctx.pickAt ps, c.holds registry dt tv iv π :=
          fun ps c hc => henv c (Ctx.mem_of_mem_pickAt hc)
        have hlt := before_sound registry (Ctx.expand_holds (hsub w.order)) hbefore
        have hdefs := defsAt_sound registry henv w.defs (acc := []) (by simp) hσ
        have hobs : dt.actionAtIdx (B.evalT registry.theory tv) (iv s) :=
          henv _ (List.mem_of_getElem? ho)
        rw [actOpenEqBy_sound registry.theory tv
          (subst_defsSubst_sound registry.theory tv hdefs) hact] at hobs
        have hg1 : ∀ c ∈ [g], c.holds registry dt tv iv π := by
          intro c hc
          rw [List.mem_singleton.mp hc]
          exact henv _ (List.mem_of_getElem? hg)
        exact timeGuards_sound registry hg1 (by rw [hgs]; exact List.mem_cons_self) (iv s) hlt
          hobs
      · exact absurd hact (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

end Tamalean.Metatheory.Refutation.Checker
