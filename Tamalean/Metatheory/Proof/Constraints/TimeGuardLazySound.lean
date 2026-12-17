module

public import Tamalean.Engine.Proof.Constraints.TimeGuardLazy
public import Tamalean.Metatheory.Proof.Constraints.TimeGuardWitnessSound
import Tamalean.Metatheory.Proof.Constraints.OpenEqualitySound
import Tamalean.Metatheory.Proof.Constraints.ExpandSound
import Tamalean.Metatheory.Proof.Constraints.SlotClassesSound

/-!
# Two open terms compared lazily, and the time-guard closer by it: the proofs

`lazyEq` is sound wherever the definitions it reads hold (`lazyEq_sound`): a metavariable has the
value of its definition (`lookupDef_sound`), two terms with one symbol and arguments of equal
values have one value (`GTheory.normFunc_congr`), and the fallback is `openEq` after `resolveN`,
sound by their own lemmas.  The time-guard closer by it (`timeGuardWL_sound`) is then proved as
`timeGuardWD_sound` is.  The code is in `TimeGuardLazy.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
variable {π : Nat → Nat → Option (Nat × Nat)}
/-- The definition `lookupDef` finds holds, where all the definitions do. -/
theorem lookupDef_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv))
    {x : TermMetaId} {t : Sig.GTermPattern} (h : lookupDef defs x = some t) :
    T.normTerm (tv x) = T.normTerm (t.eval tv) := by
  unfold lookupDef at h
  cases hf : defs.find? (fun d => d.1 == x) with
  | none => simp [hf] at h
  | some d =>
    rw [hf] at h
    obtain rfl : d.2 = t := by simpa using h
    have hmem := List.mem_of_find?_eq_some hf
    have hx : d.1 = x := by simpa using List.find?_some hf
    rw [← hx]
    exact hdefs d hmem

private theorem map_eq_of_zip {α β : Type _} (f g : α → β) : ∀ {as bs : List α},
    as.length = bs.length → (∀ ab ∈ as.zip bs, f ab.1 = g ab.2) → as.map f = bs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) (by simp), map_eq_of_zip f g (by simpa using hl)
        (fun ab hab => h ab (by simp [hab]))⟩

/-- Two terms with one symbol whose arguments have pairwise one value have one value. -/
theorem normTerm_func_of_zip (T : GTheory Sig) (tv : Sig.TermValuation) (f : Sig.FunSym)
    {as bs : List Sig.GTermPattern} (hl : as.length = bs.length)
    (h : ∀ ab ∈ as.zip bs, T.normTerm (ab.1.eval tv) = T.normTerm (ab.2.eval tv)) :
    T.normTerm ((GTerm.func f as).eval tv) = T.normTerm ((GTerm.func f bs).eval tv) := by
  simp only [GTermPattern.eval_func]
  apply T.normFunc_congr
  simp only [List.map_map]
  exact map_eq_of_zip _ _ hl (fun ab hab => h ab hab)

/-- **`lazyEq` is sound**: where the definitions hold, the two terms it accepts have one value
up to the normalizer. -/
theorem lazyEq_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) :
    ∀ (n : Nat) (fb : Bool) (p q : Sig.GTermPattern), lazyEq T defs fb n p q = true →
      T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  intro n
  induction n with
  | zero => intro fb p q h; simp [lazyEq] at h
  | succ n ih =>
    intro fb p q h
    have hfunc : ∀ (fb' : Bool) (f : Sig.FunSym) (as bs : List Sig.GTermPattern),
        (decide (f = f) && as.length == bs.length &&
          (as.zip bs).all fun ab => lazyEq T defs fb' n ab.1 ab.2) = true →
        T.normTerm ((GTerm.func f as).eval tv) = T.normTerm ((GTerm.func f bs).eval tv) := by
      intro fb' f as bs h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      exact normTerm_func_of_zip T tv f h.1.2 (fun ab hab => ih fb' _ _ (h.2 ab hab))
    have hopen : ∀ (p q : Sig.GTermPattern),
        openEq T (resolveN defs (defs.length + 1) p) (resolveN defs (defs.length + 1) q) = true →
        T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
      intro p q h
      have := openEq_sound T h tv
      rwa [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at this
    cases p with
    | metaVar x =>
      cases q with
      | metaVar y =>
        simp only [lazyEq, Bool.or_eq_true, decide_eq_true_eq] at h
        rcases h with rfl | h
        · rfl
        · split at h
          · rename_i t ht
            rw [GTermPattern.eval_metaVar, lookupDef_sound T tv hdefs ht]
            exact ih fb _ _ h
          · split at h
            · rename_i t ht
              rw [GTermPattern.eval_metaVar (id := y), lookupDef_sound T tv hdefs ht]
              exact ih fb _ _ h
            · exact absurd h (by simp)
      | fresh k | const s | func g bs =>
        simp only [lazyEq] at h
        split at h
        · rename_i t ht
          rw [GTermPattern.eval_metaVar, lookupDef_sound T tv hdefs ht]
          exact ih fb _ _ h
        · exact absurd h (by simp)
    | fresh k | const s =>
      cases q with
      | metaVar y =>
        simp only [lazyEq] at h
        split at h
        · rename_i t ht
          rw [GTermPattern.eval_metaVar (id := y), lookupDef_sound T tv hdefs ht]
          exact ih fb _ _ h
        · exact absurd h (by simp)
      | fresh _ | const _ | func _ _ =>
        simp only [lazyEq, decide_eq_true_eq] at h
        rw [h]
    | func f as =>
      cases q with
      | metaVar y =>
        simp only [lazyEq] at h
        split at h
        · rename_i t ht
          rw [GTermPattern.eval_metaVar (id := y), lookupDef_sound T tv hdefs ht]
          exact ih fb _ _ h
        · exact absurd h (by simp)
      | fresh _ | const _ =>
        simp only [lazyEq, decide_eq_true_eq] at h
        rw [h]
      | func g bs =>
        simp only [lazyEq] at h
        split at h
        · by_cases hfg : f = g
          · subst hfg
            exact hfunc fb f as bs h
          · simp [hfg] at h
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at h
          rcases h with h | ⟨-, h⟩
          · by_cases hfg : f = g
            · subst hfg
              exact hfunc false f as bs (by simpa using h)
            · simp [hfg] at h
          · exact hopen _ _ h

/-- `actLazyEq` is sound: the two actions have one value. -/
theorem actLazyEq_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) {n : Nat}
    {A B : GActionPattern Sig} (h : actLazyEq T defs n A B = true) :
    A.evalT T tv = B.evalT T tv := by
  have harg : ∀ {a b : Sig.GTermPattern}, lazyEq T defs true n a b = true →
      T.normTerm (a.eval tv) = T.normTerm (b.eval tv) :=
    fun hab => lazyEq_sound T tv hdefs n true _ _ hab
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> cases B <;> simp only [actLazyEq, reduceCtorEq] at h
  case Fresh.Fresh a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case K.K a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case KU.KU a b => simp [GAction.eval, GAction.mapTerms, harg h]
  case ProtoAction.ProtoAction x as y bs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
    simp only [GAction.eval, GAction.mapTerms, List.map_map, GAction.ProtoAction.injEq,
      true_and]
    exact map_eq_of_zip _ _ hlen (fun ab hab => harg (hall ab hab))

/-- The definitions `defsRaw` reads hold under a realization of the context. -/
theorem defsRaw_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∀ (ds : List DefAt) {σ : List (TermMetaId × Sig.GTermPattern)},
      defsRaw registry.theory ctx ds = some σ →
      ∀ d ∈ σ, registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv)
  | [], σ, h => by
      obtain rfl : σ = [] := by simpa [defsRaw] using h.symm
      simp
  | d :: ds, σ, h => by
      unfold defsRaw at h
      split at h
      · rename_i mt r hmt hr
        obtain rfl := Option.some.inj h
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact defAt?_sound registry henv hmt
        · exact defsRaw_sound registry henv ds hr e he
      · exact absurd h (by simp)

/-- **The time-guard closer by a witness, the actions compared lazily, is sound.** -/
theorem timeGuardWL_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {w : TimeGuardWitnessD}
    (h : timeGuardWL registry ctx w = true) (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold timeGuardWL at h
  split at h
  · rename_i g B s hg ho
    split at h
    · rename_i A i rest hgs
      simp only [Bool.and_eq_true] at h
      obtain ⟨hbefore, hact⟩ := h
      split at hact
      · rename_i defs hdefs
        have hsub : ∀ ps, ∀ c ∈ ctx.pickAt ps, c.holds registry dt tv iv π :=
          fun ps c hc => henv c (Ctx.mem_of_mem_pickAt hc)
        have hlt := before_sound registry (Ctx.expand_holds (hsub w.order)) hbefore
        have hd := defsRaw_sound registry henv w.defs hdefs
        have hobs : dt.actionAtIdx (B.evalT registry.theory tv) (iv s) :=
          henv _ (List.mem_of_getElem? ho)
        rw [actLazyEq_sound registry.theory tv hd hact] at hobs
        have hg1 : ∀ c ∈ [g], c.holds registry dt tv iv π := by
          intro c hc
          rw [List.mem_singleton.mp hc]
          exact henv _ (List.mem_of_getElem? hg)
        exact timeGuards_sound registry hg1 (by rw [hgs]; exact List.mem_cons_self) (iv s) hlt
          hobs
      · exact absurd hact (by simp)
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **The open-equality closer by named definitions, compared lazily, is sound.** -/
theorem openContraWL_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig} {ctx : Ctx Sig} {ds : List DefAt}
    (hchk : openContraWL registry ctx ds = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, π, -, henv⟩ := hreal
  unfold openContraWL at hchk
  split at hchk
  · exact absurd hchk (by simp)
  · rename_i defs hdefs
    have hd := defsRaw_sound registry henv ds hdefs
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with
      (⟨o, ho, Aneg, hAneg, -, hact⟩ | ⟨o, ho, ng, hng, ⟨-, hslot⟩, hact⟩) | ⟨ab, hab, heq⟩
    · simp only [obsActions, List.mem_filterMap] at ho
      obtain ⟨c, hc, hco⟩ := ho
      simp only [univNegActions, List.mem_filterMap] at hAneg
      obtain ⟨d, hd', hdA⟩ := hAneg
      split at hco
      · rename_i A s
        cases hco
        split at hdA
        · rename_i bound B slot
          split_ifs at hdA with hslot
          cases hdA
          subst hslot
          have hobs := henv _ hc
          have hneg := henv _ hd'
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hobs hneg
          apply hneg (iv s)
          rw [← actLazyEq_sound registry.theory tv hd hact]
          simpa [TimeValuation.set] using hobs
        · simp at hdA
      · simp at hco
    · simp only [obsActions, List.mem_filterMap] at ho
      obtain ⟨c, hc, hco⟩ := ho
      simp only [negActions, List.mem_filterMap] at hng
      obtain ⟨d, hd', hdB⟩ := hng
      split at hco
      · rename_i A s
        cases hco
        split at hdB
        · rename_i B s'
          cases hdB
          have hst := sameSlot_sound registry henv hslot
          have hpos := henv _ hc
          have hneg := henv _ hd'
          simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hpos hneg
          rw [← actLazyEq_sound registry.theory tv hd hact, ← hst] at hneg
          exact hneg hpos
        · simp at hdB
      · simp at hco
    · simp only [negEqs, List.mem_filterMap] at hab
      obtain ⟨c, hc, hcab⟩ := hab
      split at hcab
      · rename_i a b
        cases hcab
        have hneq := henv _ hc
        simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] at hneq
        exact hneq (lazyEq_sound registry.theory tv hd _ _ _ _ heq)
      · simp at hcab

end Tamalean.Metatheory.Refutation.Checker
