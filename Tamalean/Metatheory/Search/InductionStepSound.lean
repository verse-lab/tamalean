module

public import Tamalean.Engine.Search.InductionStep
public import Tamalean.Metatheory.Search.SeedSound
public import Tamalean.Metatheory.NonRedundant.Prefixes
public import Tamalean.Metatheory.NonRedundant.Restrictions
public import Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
import Tamalean.Metatheory.Normalized.FormulaInstSound
import Tamalean.Metatheory.Proof.Constraints.ConstraintSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Proof.Checker.InstantiateSound

/-!
# Tamarin's induction: the proofs

A trace that violates a lemma `φ` under restrictions `Rs` has a shortest prefix that violates it
(`shortest_violating`), non-empty because `φ` holds on the empty trace where the restrictions that
are not safe do (`evalT_nil_of_holdsOnEmpty`, the base case).  What the prefix keeps is in `NonRedundant/Prefixes.lean`: it is
a valid trace, generates each fresh name once, meets the safe restrictions, and is kept by
criteria that keep prefixes.  It meets the other restrictions by the choice of the prefix.  It
violates a conjunct `ψ` of `φ`, so it realizes `ψ`'s seed (`Seed.seedOf_spec`); its last position is
the step case's last slot; and the prefix one position shorter satisfies every conjunct under the
restrictions that are not safe, so each hypothesis holds on it (`evalT_relativize`: a formula whose
existentials are guarded, true on a prefix, has its relativization to the positions before the
prefix's end true on the trace).  So the prefix realizes the step case of `ψ`
(`realized_stepCase`), and a refutation of every step case proves the lemma, over the traces
criteria keep that keep prefixes (`holdsNonRedundant_of_stepCases`), over every trace with no
criteria.

The definitions are in `Tamalean/Engine/Search/InductionStep.lean`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Induction
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Induction

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
  Tamalean.Metatheory.Refutation.Seed Tamalean.Engine.Refutation.Seed

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The relativization -/

/-- `φ` binds the time point `L`. -/
def bindsT (L : TimeMetaId) : NNFFormula Sig → Bool
  | .allT i b | .exT i b => i == L || bindsT L b
  | .and a b | .or a b => bindsT L a || bindsT L b
  | .allM _ _ b | .exM _ _ b => bindsT L b
  | _ => false

/-- A formula whose time points are moved above `L` binds no `L`. -/
theorem bindsT_mapVars_shiftT {L : TimeMetaId} {off : Nat} (hL : L.val < off)
    (f : TermMetaId → TermMetaId) :
    ∀ φ : NNFFormula Sig, bindsT L (φ.mapVars f (shiftT off)) = false
  | .tt | .ff | .atom _ _ => rfl
  | .and a b | .or a b => by
      simp only [NNFFormula.mapVars, bindsT, bindsT_mapVars_shiftT hL f a,
        bindsT_mapVars_shiftT hL f b, Bool.or_self]
  | .allM _ _ b | .exM _ _ b => by
      simp only [NNFFormula.mapVars, bindsT, bindsT_mapVars_shiftT hL f b]
  | .allT i b | .exT i b => by
      simp only [NNFFormula.mapVars, bindsT, bindsT_mapVars_shiftT hL f b, Bool.or_false,
        beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg TimeMetaId.val h
      simp only [shiftT] at this
      omega

section Relativize

variable (T : GTheory Sig) (dt : GDetailedTrace Sig)

/-- The guard atoms of a universal block: one of its time points is not before `L`, or the
matrix holds. -/
theorem guardBlock_true (L : TimeMetaId) (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ (ts : List TimeMetaId) (φ : NNFFormula Sig),
      (guardBlock L true ts φ).evalT T dt tv iv ↔
        (∃ t ∈ ts, ¬ iv t < iv L) ∨ φ.evalT T dt tv iv
  | [], φ => by simp [guardBlock]
  | t :: ts, φ => by
      simp only [guardBlock, NNFFormula.evalT, FormulaAtom.evalT, guardBlock_true L tv iv ts φ,
        List.mem_cons, exists_eq_or_imp, or_assoc]

/-- The guard atoms of an existential block: each of its time points is before `L`, and the
matrix holds. -/
theorem guardBlock_false (L : TimeMetaId) (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ (ts : List TimeMetaId) (φ : NNFFormula Sig),
      (guardBlock L false ts φ).evalT T dt tv iv ↔
        (∀ t ∈ ts, iv t < iv L) ∧ φ.evalT T dt tv iv
  | [], φ => by simp [guardBlock]
  | t :: ts, φ => by
      simp only [guardBlock, NNFFormula.evalT, FormulaAtom.evalT, guardBlock_false L tv iv ts φ,
        List.mem_cons, forall_eq_or_imp, and_assoc]

/-- **A block's guard atoms hold over a matrix that holds where the block's time points are
before `m`**, `L` being at `m`: in a universal block, a time point at or after `m` makes its
disjunct true; in an existential block, every time point is before `m`. -/
theorem guardBlock_of {L : TimeMetaId} {m : Nat} {tv : Sig.TermValuation} {iv : TimeValuation}
    (hL : iv L = m) (pol : Bool) (ts : List TimeMetaId) {φ : NNFFormula Sig}
    (hpol : pol = false → ∀ t ∈ ts, iv t < m)
    (h : (∀ t ∈ ts, iv t < m) → φ.evalT T dt tv iv) :
    (guardBlock L pol ts φ).evalT T dt tv iv := by
  cases pol with
  | true =>
      rw [guardBlock_true]
      by_cases hts : ∀ t ∈ ts, iv t < m
      · exact .inr (h hts)
      · simp only [not_forall] at hts
        obtain ⟨t, ht, hlt⟩ := hts
        exact .inl ⟨t, ht, by rw [hL]; exact hlt⟩
  | false =>
      rw [guardBlock_false]
      have hts := hpol rfl
      exact ⟨fun t ht => hL ▸ hts t ht, h hts⟩

/-- **The relativization lemma, inside a block**: a formula whose existentials are guarded,
true on the prefix of length `m`, has its relativization to the positions before `L` true on the
trace, where `L` is at `m`, binds no `L`, and every free time point outside the block is before
`m`, as is every time point of an existential block. -/
theorem evalT_relAux {m : Nat} {L : TimeMetaId} :
    ∀ (φ : NNFFormula Sig) (pol : Bool) (ts : List TimeMetaId) {tv : Sig.TermValuation}
      {iv : TimeValuation},
      φ.exGuardedIn (if pol then [] else ts) = true → bindsT L φ = false → L ∉ ts → iv L = m →
      (∀ x ∈ φ.freeTimeMetas, x ∉ ts → iv x < m) → (pol = false → ∀ t ∈ ts, iv t < m) →
      φ.evalT T (dt.take m) tv iv → (relAux L pol ts φ).evalT T dt tv iv := by
  intro φ
  induction φ with
  | tt =>
      intro pol ts tv iv _ _ _ hL _ hpol _
      cases pol <;> exact guardBlock_of T dt hL _ ts hpol (φ := .tt) fun _ => trivial
  | ff => intro pol ts tv iv _ _ _ _ _ _ h; exact absurd h id
  | atom b a =>
      intro pol ts tv iv _ _ _ hL hfree hpol h
      have key : (∀ t ∈ ts, iv t < m) → (NNFFormula.atom b a).evalT T dt tv iv := fun hts => by
        have hall : ∀ x ∈ (NNFFormula.atom b a).freeTimeMetas, iv x < m := fun x hx =>
          if hxt : x ∈ ts then hts x hxt else hfree x hx hxt
        cases b with
        | true =>
            cases a with
            | action A j => exact (GDetailedTrace.actionAtIdx_take.mp h).2
            | tLt _ _ | tEq _ _ | mEq _ _ => exact h
        | false =>
            cases a with
            | action A j =>
                have hj : iv j < m := hall j (by simp [NNFFormula.freeTimeMetas,
                  FormulaAtom.toTrace, TraceFormula.timeMetas])
                exact fun h' => h (GDetailedTrace.actionAtIdx_take.mpr ⟨hj, h'⟩)
            | tLt _ _ | tEq _ _ | mEq _ _ => exact h
      cases pol <;> exact guardBlock_of T dt hL _ ts hpol key
  | and a b iha ihb =>
      intro pol ts tv iv hg hb _ hL hfree hpol h
      simp only [NNFFormula.exGuardedIn, Bool.and_eq_true] at hg
      simp only [bindsT, Bool.or_eq_false_iff] at hb
      have key : (∀ t ∈ ts, iv t < m) →
          (NNFFormula.and (relAux L true [] a) (relAux L true [] b)).evalT T dt tv iv := by
        intro hts
        have hall : ∀ x ∈ (NNFFormula.and a b).freeTimeMetas, iv x < m := fun x hx =>
          if hxt : x ∈ ts then hts x hxt else hfree x hx hxt
        exact ⟨iha true [] hg.1 hb.1 (by simp) hL
            (fun x hx _ => hall x (by simp [NNFFormula.freeTimeMetas, hx])) (by simp) h.1,
          ihb true [] hg.2 hb.2 (by simp) hL
            (fun x hx _ => hall x (by simp [NNFFormula.freeTimeMetas, hx])) (by simp) h.2⟩
      cases pol <;> exact guardBlock_of T dt hL _ ts hpol key
  | or a b iha ihb =>
      intro pol ts tv iv hg hb _ hL hfree hpol h
      simp only [NNFFormula.exGuardedIn, Bool.and_eq_true] at hg
      simp only [bindsT, Bool.or_eq_false_iff] at hb
      have key : (∀ t ∈ ts, iv t < m) →
          (NNFFormula.or (relAux L true [] a) (relAux L true [] b)).evalT T dt tv iv := by
        intro hts
        have hall : ∀ x ∈ (NNFFormula.or a b).freeTimeMetas, iv x < m := fun x hx =>
          if hxt : x ∈ ts then hts x hxt else hfree x hx hxt
        rcases h with h | h
        · exact .inl (iha true [] hg.1 hb.1 (by simp) hL
            (fun x hx _ => hall x (by simp [NNFFormula.freeTimeMetas, hx])) (by simp) h)
        · exact .inr (ihb true [] hg.2 hb.2 (by simp) hL
            (fun x hx _ => hall x (by simp [NNFFormula.freeTimeMetas, hx])) (by simp) h)
      cases pol <;> exact guardBlock_of T dt hL _ ts hpol key
  | allM s x b ih =>
      intro pol ts tv iv hg hb hLt hL hfree hpol h
      cases pol with
      | true =>
          intro t ht
          exact ih true ts hg hb hLt hL hfree (by simp) (h t ht)
      | false =>
          refine guardBlock_of T dt hL false ts hpol fun hts => ?_
          intro t ht
          exact ih true [] hg hb (by simp) hL
            (fun y hy _ => if hyt : y ∈ ts then hts y hyt else hfree y hy hyt) (by simp) (h t ht)
  | exM s x b ih =>
      intro pol ts tv iv hg hb hLt hL hfree hpol h
      obtain ⟨t, ht, h⟩ := h
      cases pol with
      | false => exact ⟨t, ht, ih false ts hg hb hLt hL hfree hpol h⟩
      | true =>
          refine guardBlock_of T dt hL true ts hpol fun hts => ?_
          exact ⟨t, ht, ih false [] hg hb (by simp) hL
            (fun y hy _ => if hyt : y ∈ ts then hts y hyt else hfree y hy hyt) (by simp) h⟩
  | allT i b ih =>
      intro pol ts tv iv hg hb hLt hL hfree hpol h
      simp only [bindsT, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
      cases pol with
      | true =>
          intro k
          refine ih true (ts ++ [i]) hg hb.2 (by simp [hLt, Ne.symm hb.1]) (by simp [TimeValuation.set, Ne.symm hb.1, hL])
            (fun y hy hyt => ?_) (by simp) (h k)
          have hyi : y ≠ i := fun e => hyt (by simp [e])
          simpa [TimeValuation.set, hyi] using hfree y (by simp [NNFFormula.freeTimeMetas, hy, hyi])
            (fun hm => hyt (List.mem_append_left _ hm))
      | false =>
          refine guardBlock_of T dt hL false ts hpol fun hts => ?_
          intro k
          refine ih true [i] hg hb.2 (by simp [Ne.symm hb.1]) (by simp [TimeValuation.set, Ne.symm hb.1, hL])
            (fun y hy hyt => ?_) (by simp) (h k)
          have hyi : y ≠ i := fun e => hyt (by simp [e])
          have hyf : y ∈ (NNFFormula.allT i b).freeTimeMetas := by
            simp [NNFFormula.freeTimeMetas, hy, hyi]
          simpa [TimeValuation.set, hyi] using
            (if hyts : y ∈ ts then hts y hyts else hfree y hyf hyts)
  | exT i b ih =>
      intro pol ts tv iv hg hb hLt hL hfree hpol h
      simp only [bindsT, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
      obtain ⟨k, hk⟩ := h
      cases pol with
      | true =>
          simp only [NNFFormula.exGuardedIn, ite_true, List.nil_append, Bool.and_eq_true,
            Bool.or_eq_true] at hg
          refine guardBlock_of T dt hL true ts hpol fun hts => ?_
          have hall : ∀ x ∈ (NNFFormula.exT i b).freeTimeMetas, iv x < m := fun x hx =>
            if hxt : x ∈ ts then hts x hxt else hfree x hx hxt
          have hkm : k < m := NNFFormula.marked_of_exT_guarded (blockE := [])
            (NNFFormula.take_marks T dt m) (NNFFormula.actionsOk_true b) (by simpa using hg.1) hall hk
          refine ⟨k, ih false [i] (by simpa using hg.2) hb.2 (by simp [Ne.symm hb.1])
            (by simp [TimeValuation.set, Ne.symm hb.1, hL]) (fun y hy hyt => ?_) ?_ hk⟩
          · have hyi : y ≠ i := fun e => hyt (by simp [e])
            simpa [TimeValuation.set, hyi] using hall y (by simp [NNFFormula.freeTimeMetas, hy, hyi])
          · intro _ t ht
            simp only [List.mem_singleton] at ht
            subst ht
            simpa [TimeValuation.set] using hkm
      | false =>
          simp only [NNFFormula.exGuardedIn, Bool.false_eq_true, ite_false, Bool.and_eq_true,
            Bool.or_eq_true] at hg
          have hts := hpol rfl
          have hall : ∀ x ∈ (NNFFormula.exT i b).freeTimeMetas, iv x < m := fun x hx =>
            if hxt : x ∈ ts then hts x hxt else hfree x hx hxt
          have hkm : k < m := NNFFormula.marked_of_exT_guarded (blockE := ts)
            (NNFFormula.take_marks T dt m) (NNFFormula.actionsOk_true b) hg.1 hall hk
          refine ⟨k, ih false (ts ++ [i]) hg.2 hb.2 (by simp [hLt, Ne.symm hb.1])
            (by simp [TimeValuation.set, Ne.symm hb.1, hL]) (fun y hy hyt => ?_) ?_ hk⟩
          · have hyi : y ≠ i := fun e => hyt (by simp [e])
            simpa [TimeValuation.set, hyi] using hfree y (by simp [NNFFormula.freeTimeMetas, hy, hyi])
              (fun hm => hyt (List.mem_append_left _ hm))
          · intro _ t ht
            by_cases hti : t = i
            · subst hti; simpa [TimeValuation.set] using hkm
            · have : t ∈ ts := by simpa [hti] using ht
              simpa [TimeValuation.set, hti] using hts t this

/-- **The relativization lemma**: a formula whose existentials are guarded, true on the prefix of
length `m`, has its relativization to the positions before `L` true on the trace, where `L` is at
`m`, the formula binds no `L` and its free time points are before `m`. -/
theorem evalT_relativize {m : Nat} {L : TimeMetaId} {φ : NNFFormula Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} (hg : φ.exGuardedIn [] = true)
    (hb : bindsT L φ = false) (hL : iv L = m) (hfree : ∀ x ∈ φ.freeTimeMetas, iv x < m)
    (h : φ.evalT T (dt.take m) tv iv) : (relativize L φ).evalT T dt tv iv :=
  evalT_relAux T dt φ true [] (by simpa using hg) hb (by simp) hL (fun x hx _ => hfree x hx)
    (by simp) h

end Relativize

/-! ## The lemma on the empty trace, and under restrictions -/

/-- **The base case**: a formula that passes `holdsOnEmpty` holds on the empty trace at every
valuation: no action occurs there, and the orderings and equations it reads are true at every
valuation; a time existential takes the first position, as any. -/
theorem evalT_nil_of_holdsOnEmpty (T : GTheory Sig) :
    ∀ {φ : NNFFormula Sig}, holdsOnEmpty φ = true →
      ∀ (tv : Sig.TermValuation) (iv : TimeValuation), φ.evalT T [] tv iv
  | .tt, _, _, _ => trivial
  | .ff, h, _, _ => by simp [holdsOnEmpty] at h
  | .atom b a, h, tv, iv => by
      cases b <;> cases a <;> simp [holdsOnEmpty] at h
      · rename_i A i
        simp [NNFFormula.evalT, FormulaAtom.evalT, GDetailedTrace.actionAtIdx]
      · subst h; simp [NNFFormula.evalT, FormulaAtom.evalT]
      · subst h; simp [NNFFormula.evalT, FormulaAtom.evalT]
      · subst h; simp [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq]
  | .and a b, h, tv, iv => by
      simp only [holdsOnEmpty, Bool.and_eq_true] at h
      exact ⟨evalT_nil_of_holdsOnEmpty T h.1 tv iv, evalT_nil_of_holdsOnEmpty T h.2 tv iv⟩
  | .or a b, h, tv, iv => by
      simp only [holdsOnEmpty, Bool.or_eq_true] at h
      exact h.elim (fun h => .inl (evalT_nil_of_holdsOnEmpty T h tv iv))
        (fun h => .inr (evalT_nil_of_holdsOnEmpty T h tv iv))
  | .allM _ _ b, h, tv, iv => fun _ _ => evalT_nil_of_holdsOnEmpty T (φ := b) h _ _
  | .allT _ b, h, tv, iv => fun _ => evalT_nil_of_holdsOnEmpty T (φ := b) h _ _
  | .exT _ b, h, tv, iv => ⟨0, evalT_nil_of_holdsOnEmpty T (φ := b) h _ _⟩
  | .exM _ _ _, h, _, _ => by simp [holdsOnEmpty] at h

/-- The implications of the restrictions: each holds, or the formula does. -/
theorem impAll_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) :
    ∀ (rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig),
      (impAll rs ψ).evalT T dt tv iv ↔ ((∀ r ∈ rs, r.evalT T dt tv iv) → ψ.evalT T dt tv iv)
  | [], ψ => by simp [impAll]
  | r :: rs, ψ => by
      simp only [impAll, TraceFormula.evalT, impAll_evalT T dt tv iv rs ψ, List.mem_cons,
        forall_eq_or_imp]
      tauto

/-- The free message variables of the implications are the restrictions' and the formula's. -/
theorem freeMetas_impAll {x : TermMetaId} :
    ∀ (rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig), x ∈ freeMetas (impAll rs ψ) →
      (∃ r ∈ rs, x ∈ freeMetas r) ∨ x ∈ freeMetas ψ
  | [], ψ, h => .inr h
  | r :: rs, ψ, h => by
      rw [← freeTermMetas_toNNF _ true] at h
      simp only [impAll, TraceFormula.toNNF] at h
      rcases List.mem_append.mp h with h | h
      · rw [freeTermMetas_toNNF] at h
        exact .inl ⟨r, List.mem_cons_self, h⟩
      · rw [freeTermMetas_toNNF] at h
        rcases freeMetas_impAll rs ψ h with ⟨r', hr', h⟩ | h
        · exact .inl ⟨r', List.mem_cons_of_mem _ hr', h⟩
        · exact .inr h

/-- The free time points of the implications are the restrictions' and the formula's. -/
theorem freeTimes_impAll {i : TimeMetaId} :
    ∀ (rs : List (TraceFormula Sig)) (ψ : TraceFormula Sig), i ∈ freeTimes (impAll rs ψ) →
      (∃ r ∈ rs, i ∈ freeTimes r) ∨ i ∈ freeTimes ψ
  | [], ψ, h => .inr h
  | r :: rs, ψ, h => by
      rw [← freeTimeMetas_toNNF _ true] at h
      simp only [impAll, TraceFormula.toNNF] at h
      rcases List.mem_append.mp h with h | h
      · rw [freeTimeMetas_toNNF] at h
        exact .inl ⟨r, List.mem_cons_self, h⟩
      · rw [freeTimeMetas_toNNF] at h
        rcases freeTimes_impAll rs ψ h with ⟨r', hr', h⟩ | h
        · exact .inl ⟨r', List.mem_cons_of_mem _ hr', h⟩
        · exact .inr h

/-! ## The step case -/

/-- **The formulas a step case relies on are closed**: the lemma's conjuncts, the restrictions, and
so a conjunct under the restrictions that are not safe. -/
theorem underOthers_closed {Rs : List (TraceFormula Sig)} {φ χ : TraceFormula Sig}
    (hφ : (φ.toNNF true).closed = true) (hRs : ∀ r ∈ Rs, (r.toNNF true).closed = true)
    (hχ : χ ∈ conjuncts φ) :
    freeMetas (underOthers Rs χ) = [] ∧ freeTimes (underOthers Rs χ) = [] := by
  obtain ⟨hφM, hφT⟩ := free_nil_of_closed hφ
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_,
    List.eq_nil_iff_forall_not_mem.mpr fun i hi => ?_⟩
  · rcases freeMetas_impAll _ _ hx with ⟨r, hr, h⟩ | h
    · have := (free_nil_of_closed (hRs r (List.mem_filter.mp hr).1)).1
      simp [this] at h
    · simpa [hφM] using freeMetas_of_mem_conjuncts hχ h
  · rcases freeTimes_impAll _ _ hi with ⟨r, hr, h⟩ | h
    · have := (free_nil_of_closed (hRs r (List.mem_filter.mp hr).1)).2
      simp [this] at h
    · simpa [hφT] using freeTimes_of_mem_conjuncts hχ h

/-- A closed formula has one value, whatever the valuations. -/
theorem evalT_closed_iff {ψ : TraceFormula Sig} (hM : freeMetas ψ = []) (hT : freeTimes ψ = [])
    (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv₁ tv₂ : Sig.TermValuation)
    (iv₁ iv₂ : TimeValuation) : ψ.evalT T dt tv₁ iv₁ ↔ ψ.evalT T dt tv₂ iv₂ := by
  rw [← toNNF_true_evalT, ← toNNF_true_evalT]
  exact NNFFormula.evalT_congr_free T dt _ (fun x hx => by simp [freeTermMetas_toNNF, hM] at hx)
    (fun i hi => by simp [freeTimeMetas_toNNF, hT] at hi)

/-- **The truncated trace realizes the step case of a conjunct it violates**: on a trace whose
last position is `n`, that meets the restrictions `Rs`, violates the conjunct `ψ` of `φ`, and
whose prefix without the last position satisfies every conjunct of `φ` under the restrictions
that are not safe. -/
theorem realized_stepCase {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (hready : casesReady Rs φ = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {n : Nat} (hlen : n + 1 = dt.length)
    (hRs : ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV)
    (hprev : ∀ χ ∈ conjuncts φ, (underOthers Rs χ).evalT registry.theory (dt.take n)
      (TraceFormula.dummyTV Sig) TraceFormula.dummyIV)
    {ψ : TraceFormula Sig} (hψ : ψ ∈ conjuncts φ)
    (hviol : ¬ ψ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    CtxRealized registry dt (stepCase Rs (conjuncts φ) ψ) := by
  simp only [casesReady, Bool.and_eq_true, List.all_eq_true] at hready
  obtain ⟨⟨hφc, hRsc⟩, hconj⟩ := hready
  -- the conjunct is closed, so its seed means its negation
  obtain ⟨hφM, hφT⟩ := free_nil_of_closed hφc
  have hψc : (ψ.toNNF true).closed = true := by
    simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff, freeTermMetas_toNNF,
      freeTimeMetas_toNNF]
    exact ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
        simpa [hφM] using freeMetas_of_mem_conjuncts hψ hx,
      List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
        simpa [hφT] using freeTimes_of_mem_conjuncts hψ hi⟩
  obtain ⟨tv, iv, π, hπ, hseed⟩ := (seedOf_spec hψc htr).mp hviol
  refine ⟨tv, iv.set (lastSlot Rs ψ) n, π, hπ, fun c hc => ?_⟩
  simp only [stepCase, List.mem_append, List.mem_map, List.mem_singleton] at hc
  rcases hc with (hc | ⟨χ, hχ, rfl⟩) | rfl
  · -- the seed and the restrictions: none mentions the last slot
    have hc' := hc
    have hL : ∀ s ∈ c.timeMetas, (iv.set (lastSlot Rs ψ) n) s = iv s := fun s hs => by
      have := slot_lt_ctxSlotCeil hc hs
      have hsL : s ≠ lastSlot Rs ψ := fun e => by rw [e] at this; simp [lastSlot] at this
      simp [TimeValuation.set, hsL]
    rw [Constraint.holds_congr_iv registry dt tv c hL]
    simp only [caseSeed, List.mem_append, List.mem_map] at hc'
    rcases hc' with hc' | ⟨r, hr, rfl⟩
    · exact hseed c hc'
    · simp only [Constraint.holds]
      rw [toNNF_true_evalT]
      obtain ⟨hrM, hrT⟩ := free_nil_of_closed (hRsc r hr)
      exact (evalT_closed_iff hrM hrT _ _ _ _ _ _).mp (hRs r hr)
  · -- a hypothesis: the prefix without the last position satisfies the conjunct
    simp only [Constraint.holds, hypothesisIn]
    obtain ⟨hoM, hoT⟩ := underOthers_closed hφc hRsc hχ
    have hg := (hconj ψ hψ).2 χ hχ
    refine evalT_relativize registry.theory dt (m := n) hg (bindsT_mapVars_shiftT (by omega) _ _)
      (by simp [TimeValuation.set]) (fun x hx => ?_) ?_
    · obtain ⟨y, hy, -⟩ := mem_freeTimeMetas_mapVars _ _ _ x hx
      simp [freeTimeMetas_toNNF, hoT] at hy
    · simp only [hypothesisBody]
      rw [NNFFormula.evalT_mapVars registry.theory _ (shiftM_injective _) (shiftT_injective _),
        toNNF_true_evalT]
      exact (evalT_closed_iff hoM hoT _ _ _ _ _ _).mp (hprev χ hχ)
  · -- the last position
    simp only [Constraint.holds, TimeValuation.set, ↓reduceIte]
    exact hlen

/-! ## The entries -/

/-- **The shortest violating prefix realizes a step case.**  On a valid trace that meets the
restrictions `Rs` and violates `φ`, some prefix of it realizes a step case of `φ`. -/
theorem exists_stepCase_realized {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (hready : casesReady Rs φ = true) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt)
    (hRs : ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV)
    (hviol : ¬ φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    ∃ n, ∃ ctx ∈ stepCases Rs φ, CtxRealized registry (dt.take n) ctx := by
  have hready' := hready
  simp only [casesReady, Bool.and_eq_true, List.all_eq_true] at hready'
  obtain ⟨⟨_, hRsc⟩, hconj⟩ := hready'
  let others := Rs.filter (!safeRestriction ·)
  let P : Nat → Prop := fun k =>
    (∀ r ∈ others, r.evalT registry.theory (dt.take k) (TraceFormula.dummyTV Sig)
      TraceFormula.dummyIV) →
    φ.evalT registry.theory (dt.take k) (TraceFormula.dummyTV Sig) TraceFormula.dummyIV
  have h0 : P 0 := fun hothers => (conjuncts_evalT _ _ φ _ _).mpr fun ψ hψ => by
    have h := evalT_nil_of_holdsOnEmpty registry.theory (hconj ψ hψ).1
      (TraceFormula.dummyTV Sig) TraceFormula.dummyIV
    rw [toNNF_true_evalT, underOthers, impAll_evalT] at h
    simpa using h fun r hr => by simpa using hothers r hr
  have hN : ¬ P dt.length := fun hP => hviol (by
    have := hP fun r hr => by
      simpa [List.take_of_length_le (Nat.le_refl _)] using hRs r (List.mem_filter.mp hr).1
    simpa [List.take_of_length_le (Nat.le_refl _)] using this)
  obtain ⟨n, hn, hPn, hPn1⟩ := shortest_violating h0 hN
  simp only [P, not_imp] at hPn1
  obtain ⟨hothers, hφn⟩ := hPn1
  obtain ⟨ψ, hψ, hψn⟩ : ∃ ψ ∈ conjuncts φ, ¬ ψ.evalT registry.theory (dt.take (n + 1))
      (TraceFormula.dummyTV Sig) TraceFormula.dummyIV := by
    refine Classical.byContradiction fun hall => hφn ((conjuncts_evalT _ _ φ _ _).mpr
      fun ψ hψ => Classical.byContradiction fun hn => hall ⟨ψ, hψ, hn⟩)
  refine ⟨n + 1, _, List.mem_map_of_mem hψ, realized_stepCase (n := n) hready
    (GRuleRegistry.detailedTraces_take htr _) (by simp; omega) (fun r hr => ?_) (fun χ hχ => ?_) hψ hψn⟩
  · -- a restriction on the prefix: a safe one from the trace, another by the prefix's choice
    by_cases hs : safeRestriction r = true
    · have hrc := free_nil_of_closed (hRsc r hr)
      have := NNFFormula.evalT_take_of_safeIn registry.theory dt (m := n + 1) (r.toNNF true) [] hs
        (fun x hx => by simp [freeTimeMetas_toNNF, hrc.2] at hx)
        ((toNNF_true_evalT _ dt r _ _).mpr (hRs r hr))
      exact (toNNF_true_evalT _ _ r _ _).mp this
    · exact hothers r (List.mem_filter.mpr ⟨hr, by simpa using hs⟩)
  · -- the prefix one shorter satisfies each conjunct under the restrictions that are not safe
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ n), underOthers, impAll_evalT]
    intro hr
    exact (conjuncts_evalT _ _ φ _ _).mp (hPn hr) χ hχ

/-- **A refutation of every step case proves the lemma over the traces criteria keep that keep
prefixes**, under the restrictions `Rs`: Tamarin's induction over its normal dependency graphs. -/
theorem holdsNonRedundant_of_stepCases {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} [hR : R.PrefixClosed] {Rs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (hready : casesReady Rs φ = true)
    (h : ∀ ctx ∈ stepCases Rs φ, ∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
      R.NonRedundant dt → CtxRealized registry dt ctx → False) :
    (φ.restricted Rs).HoldsNonRedundant registry R := by
  intro dt hv hn
  rw [TraceFormula.evalT_restricted]
  intro hRs
  refine Classical.byContradiction fun hviol => ?_
  obtain ⟨k, ctx, hctx, hreal⟩ := exists_stepCase_realized hready hv.1 hRs hviol
  exact h ctx hctx (dt.take k) (GRuleRegistry.detailedTraces_take hv.1 k)
    (GDetailedTrace.freshUnique_take hv.2 k)
    (hR.take dt hv hn k) hreal

/-- **The safe restrictions hold on every prefix of a trace they hold on**: a safe restriction
(`safeRestriction`) is closed under taking prefixes (`NNFFormula.evalT_take_of_safeIn`), given it
is closed, which `casesReady` asks. -/
theorem safeRestrictions_take {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (hready : casesReady Rs φ = true)
    {dt : GDetailedTrace Sig}
    (hRs : ∀ r ∈ Rs, r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV)
    (k : Nat) :
    ∀ r ∈ Rs.filter (safeRestriction ·),
      r.evalT registry.theory (dt.take k) (TraceFormula.dummyTV Sig) TraceFormula.dummyIV := by
  have hready' := hready
  simp only [casesReady, Bool.and_eq_true, List.all_eq_true] at hready'
  obtain ⟨⟨_, hRsc⟩, _⟩ := hready'
  intro r hr
  obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
  have hrc := free_nil_of_closed (hRsc r hr)
  have := NNFFormula.evalT_take_of_safeIn registry.theory dt (m := k) (r.toNNF true) [] hs
    (fun x hx => by simp [freeTimeMetas_toNNF, hrc.2] at hx)
    ((toNNF_true_evalT _ dt r _ _).mpr (hRs r hr))
  exact (toNNF_true_evalT _ _ r _ _).mp this

/-- **A refutation of every step case, with the safe restrictions on its trace, proves the lemma**
over the traces criteria keep that keep prefixes, under the restrictions `Rs`:
`holdsNonRedundant_of_stepCases`, where each step case also has the hypothesis that the safe
restrictions among `Rs` hold on its trace, a prefix of a trace they hold on
(`safeRestrictions_take`).  `certify by_induction` enters a lemma so where a source table refined
under restrictions is registered: the hypothesis is what that table's certificate asks of a trace,
for restrictions among the safe ones. -/
theorem holdsNonRedundant_of_stepCasesUnder {registry : GRuleRegistry Sig}
    [RegistryCarrier registry]
    {R : RedundancyCriteria registry} [hR : R.PrefixClosed] {Rs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (hready : casesReady Rs φ = true)
    (h : ∀ ctx ∈ stepCases Rs φ, ∀ dt, registry.DetailedTraces dt → dt.FreshUnique →
      R.NonRedundant dt →
      (∀ r ∈ Rs.filter (safeRestriction ·),
        r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) →
      CtxRealized registry dt ctx → False) :
    (φ.restricted Rs).HoldsNonRedundant registry R := by
  intro dt hv hn
  rw [TraceFormula.evalT_restricted]
  intro hRs
  refine Classical.byContradiction fun hviol => ?_
  obtain ⟨k, ctx, hctx, hreal⟩ := exists_stepCase_realized hready hv.1 hRs hviol
  exact h ctx hctx (dt.take k) (GRuleRegistry.detailedTraces_take hv.1 k)
    (GDetailedTrace.freshUnique_take hv.2 k)
    (hR.take dt hv hn k) (safeRestrictions_take hready hRs k) hreal

/-- **Step case `k` of the lemma `φ` under the restrictions `Rs` is refuted**, the step cases
numbered from 1 in the order of `stepCases`: no trace the criteria `R` keep, with the safe
restrictions on it, realizes it.  The type of a theorem that proves one step case
(`step_case k of L`). -/
@[expose] def StepCaseRefuted {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (Rs : List (TraceFormula Sig)) (φ : TraceFormula Sig)
    (k : Nat) : Prop :=
  ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → R.NonRedundant dt →
    (∀ r ∈ Rs.filter (safeRestriction ·),
      r.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) →
    CtxRealized registry dt ((stepCases Rs φ).getD (k - 1) []) → False

/-- **A refutation of each step case, one statement each, proves the lemma**
(`holdsNonRedundant_of_stepCasesUnder`). -/
theorem holdsNonRedundant_of_stepCaseRefuted {registry : GRuleRegistry Sig}
    [RegistryCarrier registry] {R : RedundancyCriteria registry} [R.PrefixClosed]
    {Rs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (hready : casesReady Rs φ = true)
    (h : ∀ k ∈ List.range' 1 (stepCases Rs φ).length, StepCaseRefuted R Rs φ k) :
    (φ.restricted Rs).HoldsNonRedundant registry R :=
  holdsNonRedundant_of_stepCasesUnder hready fun ctx hctx dt htr hfu hn hRs hreal => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hctx
    exact h (i + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩) dt htr hfu hn hRs
      (by simpa [hi] using hreal)

end Tamalean.Metatheory.Refutation.Induction
