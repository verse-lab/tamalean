module

public import Tamalean.Engine.Search.TraceInduction
public import Tamalean.Core.Search.SeedSound
public import Tamalean.Core.NonRedundant.Restrictions
public import Tamalean.Core.Normalized.ModuloTheorySound
import Tamalean.Core.Normalized.FormulaInstSound
import Tamalean.Core.Proof.Checker.InstantiateSound

/-!
# Trace induction: the proofs

The step lemmas of a lemma `φ` (`Induction.steps`, `Tamalean/Engine/Search/TraceInduction.lean`)
imply `φ` on every trace, under every theory (`evalT_of_steps`): on one trace, by strong induction
on the latest time point of an instance of a conjunct, every instance whose antecedent holds has
its consequent, since its step lemma's hypotheses hold of the instances before it.  Nothing about
prefixes of the trace, the redundancy criteria or the guardedness of `φ` is used, so the theorem
transfers to every statement of an all-traces lemma (`Implies`, and the statements'
`…_of_implies`): over every trace or over non-redundant traces, with or without restrictions,
against any registry, the full attacker's included.  Conversely, each step lemma holds wherever
`φ` does (`evalT_of_mem_steps`), so a trace that violates a step lemma violates `φ`.
-/

public section

namespace Tamalean.Core.Refutation.Induction

open Tamalean.Core Refutation.Checker Refutation.Seed

variable {Sig : GProtocolSignature}

/-! ## The pieces of a step lemma -/

section Pieces

variable (T : GTheory Sig) (dt : GDetailedTrace Sig)

theorem conjL_evalT (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ l : List (TraceFormula Sig), (conjL l).evalT T dt tv iv ↔ ∀ a ∈ l, a.evalT T dt tv iv
  | [] => by simp [conjL, TraceFormula.evalT]
  | [a] => by simp [conjL]
  | a :: b :: as => by simp [conjL, TraceFormula.evalT, conjL_evalT tv iv (b :: as)]

theorem disjL_evalT (tv : Sig.TermValuation) (iv : TimeValuation) :
    ∀ l : List (TraceFormula Sig), (disjL l).evalT T dt tv iv ↔ ∃ a ∈ l, a.evalT T dt tv iv
  | [] => by simp [disjL, TraceFormula.evalT]
  | [a] => by simp [disjL]
  | a :: b :: as => by simp [disjL, TraceFormula.evalT, disjL_evalT tv iv (b :: as)]

/-- A formula with its variables moved up means the formula under the valuations moved down. -/
theorem shiftFormula_evalT (offM offT : Nat) (ψ : TraceFormula Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) :
    (shiftFormula offM offT ψ).evalT T dt tv iv ↔
      ψ.evalT T dt (tv ∘ shiftM offM) (iv ∘ shiftT offT) := by
  unfold shiftFormula
  rw [← NNFFormula.evalT_toTrace,
    NNFFormula.evalT_mapVars T dt (shiftM_injective offM) (shiftT_injective offT),
    TraceFormula.toNNF_evalT]
  simp

theorem tvAfter_shift (offM offT : Nat) :
    ∀ (bs : List Binder) (vm : Nat → Sig.GTerm) (tv : Sig.TermValuation),
      tvAfter T (bs.map (shiftBinder offM offT)) vm tv ∘ shiftM offM =
        tvAfter T bs vm (tv ∘ shiftM offM)
  | [], _, _ => rfl
  | .msg x :: bs, vm, tv => by
      simp only [List.map_cons, shiftBinder, tvAfter]
      rw [tvAfter_shift offM offT bs, TermValuation.set_comp (shiftM_injective offM)]
  | .time i :: bs, vm, tv => by
      simp only [List.map_cons, shiftBinder, tvAfter]
      exact tvAfter_shift offM offT bs vm tv

theorem ivAfter_shift (offM offT : Nat) :
    ∀ (bs : List Binder) (vt : Nat → Nat) (iv : TimeValuation),
      ivAfter (bs.map (shiftBinder offM offT)) vt iv ∘ shiftT offT =
        ivAfter bs vt (iv ∘ shiftT offT)
  | [], _, _ => rfl
  | .msg x :: bs, vt, iv => by
      simp only [List.map_cons, shiftBinder, ivAfter]
      exact ivAfter_shift offM offT bs vt iv
  | .time i :: bs, vt, iv => by
      simp only [List.map_cons, shiftBinder, ivAfter]
      rw [ivAfter_shift offM offT bs, TimeValuation.set_comp (shiftT_injective offT)]

theorem timeBinders_shift (offM offT : Nat) :
    ∀ bs : List Binder,
      timeBinders (bs.map (shiftBinder offM offT)) = (timeBinders bs).map (shiftT offT)
  | [] => rfl
  | .msg _ :: bs => by simp [shiftBinder, timeBinders, timeBinders_shift offM offT bs]
  | .time _ :: bs => by simp [shiftBinder, timeBinders, timeBinders_shift offM offT bs]

/-- **A formula whose free variables are the prefix's reads the valuations after the prefix only
at the prefix's variables.** -/
theorem evalT_after_congr (bs : List Binder) (ψ : TraceFormula Sig)
    (hM : ∀ x ∈ freeMetas ψ, x ∈ msgBinders bs) (hT : ∀ i ∈ freeTimes ψ, i ∈ timeBinders bs)
    (vm : Nat → Sig.GTerm) (vt : Nat → Nat) (tv₁ tv₂ : Sig.TermValuation)
    (iv₁ iv₂ : TimeValuation) :
    ψ.evalT T dt (tvAfter T bs vm tv₁) (ivAfter bs vt iv₁) ↔
      ψ.evalT T dt (tvAfter T bs vm tv₂) (ivAfter bs vt iv₂) := by
  have e : ∀ tv iv, (ψ.toNNF true).evalT T dt tv iv ↔ ψ.evalT T dt tv iv := fun tv iv => by
    simpa using TraceFormula.toNNF_evalT T ψ true dt tv iv
  rw [← e, ← e]
  refine NNFFormula.evalT_congr_free T dt _ (fun x hx => ?_) (fun i hi => ?_)
  · rw [freeTermMetas_toNNF] at hx
    rw [tvAfter_mem T x bs vm tv₁ (hM x hx), tvAfter_mem T x bs vm tv₂ (hM x hx)]
  · rw [freeTimeMetas_toNNF] at hi
    rw [ivAfter_mem i bs vt iv₁ (hT i hi), ivAfter_mem i bs vt iv₂ (hT i hi)]

end Pieces

theorem lastPos_map {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (x : α) :
    ∀ xs : List α, lastPos (xs.map f) (f x) = lastPos xs x
  | [] => rfl
  | y :: ys => by
      simp only [List.map_cons, lastPos, List.mem_map, hf.eq_iff, exists_eq_right,
        List.length_map, lastPos_map hf x ys]

theorem lt_ceilOf {n : Nat} : ∀ {ns : List Nat}, n ∈ ns → n < ceilOf ns
  | m :: ms, h => by
      simp only [ceilOf, List.foldr_cons] at h ⊢
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := lt_ceilOf h
        simp only [ceilOf] at this
        omega

/-! ## The measure: the latest of an instance's time points -/

/-- The latest value of the time points `ts` under `vt`, each read at its position. -/
def latest (ts : List TimeMetaId) (vt : Nat → Nat) : Nat :=
  ts.foldr (fun t m => max (vt (lastPos ts t)) m) 0

theorem le_latest_aux (ts : List TimeMetaId) (vt : Nat → Nat) :
    ∀ (us : List TimeMetaId), ∀ t ∈ us,
      vt (lastPos ts t) ≤ us.foldr (fun t m => max (vt (lastPos ts t)) m) 0
  | [], _, h => absurd h List.not_mem_nil
  | u :: us, t, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (le_latest_aux ts vt us t h) (Nat.le_max_right _ _)

theorem latest_attained_aux (ts : List TimeMetaId) (vt : Nat → Nat) :
    ∀ (us : List TimeMetaId), us ≠ [] →
      ∃ t ∈ us, vt (lastPos ts t) = us.foldr (fun t m => max (vt (lastPos ts t)) m) 0
  | [], h => absurd rfl h
  | [u], _ => ⟨u, by simp, by simp⟩
  | u :: v :: us, _ => by
      obtain ⟨t, ht, he⟩ := latest_attained_aux ts vt (v :: us) (by simp)
      simp only [List.foldr_cons] at he ⊢
      by_cases hle : vt (lastPos ts u) ≤ vt (lastPos ts v) ⊔
          List.foldr (fun t m => max (vt (lastPos ts t)) m) 0 us
      · exact ⟨t, List.mem_cons_of_mem _ ht, by rw [Nat.max_eq_right hle, he]⟩
      · exact ⟨u, List.mem_cons_self, by rw [Nat.max_eq_left (Nat.le_of_not_le hle)]⟩

/-- **An instance before the counterexample has an earlier latest time point**: where each time
point `ts'` of the instance is before one of the counterexample's `ts`, the instance's latest is
before the counterexample's latest. -/
theorem latest_lt {ts' ts : List TimeMetaId} (hne : ts' ≠ []) {vt' vt : Nat → Nat}
    (h : ∀ t ∈ ts', ∃ u ∈ ts, vt' (lastPos ts' t) < vt (lastPos ts u)) :
    latest ts' vt' < latest ts vt := by
  obtain ⟨t, ht, he⟩ := latest_attained_aux ts' vt' ts' hne
  obtain ⟨u, hu, hlt⟩ := h t ht
  unfold latest
  rw [← he]
  exact Nat.lt_of_lt_of_le hlt (le_latest_aux ts vt ts u hu)

/-! ## Soundness of the step lemmas -/

/-- **The variables of the antecedent and of the consequent of a closed conjunct are its
prefix's**: so are those of a formula whose variables are theirs. -/
theorem frees_of_closed {ψ hyp conseq : TraceFormula Sig} (hcM : freeMetas ψ = [])
    (hcT : freeTimes ψ = []) (hant : antecedent? (peelPrefix ψ).2 = some (hyp, conseq))
    {χ : TraceFormula Sig} (hm : ∀ x ∈ freeMetas χ, x ∈ freeMetas hyp ∨ x ∈ freeMetas conseq)
    (ht : ∀ i ∈ freeTimes χ, i ∈ freeTimes hyp ∨ i ∈ freeTimes conseq) :
    (∀ x ∈ freeMetas χ, x ∈ msgBinders (peelPrefix ψ).1) ∧
      ∀ i ∈ freeTimes χ, i ∈ timeBinders (peelPrefix ψ).1 := by
  obtain ⟨-, hfm, hft⟩ := antecedent?_spec hant
  have hψ := peelPrefix_spec ψ
  refine ⟨fun x hx => ?_, fun i hi => ?_⟩
  · by_contra hn
    have : x ∈ freeMetas ψ := hψ ▸ (freeMetas_closeAll _ x _).mpr ⟨hfm x (hm x hx), hn⟩
    simp [hcM] at this
  · by_contra hn
    have : i ∈ freeTimes ψ := hψ ▸ (freeTimes_closeAll _ i _).mpr ⟨hft i (ht i hi), hn⟩
    simp [hcT] at this

/-- **The step lemmas imply the lemma, on every trace.**  For a lemma the induction takes
(`ready`), wherever every step lemma of it holds, the lemma holds: by strong induction on `n`,
every instance of a conjunct whose latest time point is at `n` and whose antecedent holds has its
consequent, since its step lemma's hypotheses hold of the instances before it, all of whose latest
time points are before `n` (`latest_lt`).  The theory, the trace and the valuations are any. -/
theorem evalT_of_steps {φ : TraceFormula Sig} (hφ : ready φ = true) (T : GTheory Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (hs : ∀ ψ ∈ steps φ, ψ.evalT T dt tv iv) : φ.evalT T dt tv iv := by
  simp only [ready, Bool.and_eq_true, List.all_eq_true] at hφ
  obtain ⟨hc, hshape⟩ := hφ
  set φs := conjuncts φ with hφs
  set offM := (offsets φs).1
  set offT := (offsets φs).2
  -- each conjunct is closed
  have hcl : (φ.toNNF true).freeTermMetas = [] ∧ (φ.toNNF true).freeTimeMetas = [] := by
    simpa [NNFFormula.closed] using hc
  rw [freeTermMetas_toNNF, freeTimeMetas_toNNF] at hcl
  have hcM : ∀ ψ ∈ φs, freeMetas ψ = [] := fun ψ hψ => List.eq_nil_iff_forall_not_mem.mpr
    fun x hx => by simpa [hcl.1] using freeMetas_of_mem_conjuncts hψ hx
  have hcT : ∀ ψ ∈ φs, freeTimes ψ = [] := fun ψ hψ => List.eq_nil_iff_forall_not_mem.mpr
    fun i hi => by simpa [hcl.2] using freeTimes_of_mem_conjuncts hψ hi
  -- the time points of every conjunct's prefix are below the hypotheses' offset
  have hoff : ∀ ψ ∈ φs, ∀ u ∈ timeBinders (peelPrefix ψ).1, u.val < offT := fun ψ hψ u hu =>
    lt_ceilOf (List.mem_flatMap.mpr ⟨ψ, hψ, List.mem_map_of_mem hu⟩)
  -- the claim, by strong induction on the latest time point of an instance
  have key : ∀ n, ∀ ψ ∈ φs, ∀ hyp conseq, antecedent? (peelPrefix ψ).2 = some (hyp, conseq) →
      ∀ vm vt, latest (timeBinders (peelPrefix ψ).1) vt = n →
        hyp.evalT T dt (tvAfter T (peelPrefix ψ).1 vm tv) (ivAfter (peelPrefix ψ).1 vt iv) →
        conseq.evalT T dt (tvAfter T (peelPrefix ψ).1 vm tv) (ivAfter (peelPrefix ψ).1 vt iv) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro ψ hψ hyp conseq hant vm vt hn ha
      set bs := (peelPrefix ψ).1 with hbs
      set ts := timeBinders bs with hts
      have hstep := hs _ (List.mem_map_of_mem (f := stepLemma offM offT φs) hψ)
      simp only [stepLemma, hant] at hstep
      have hstep := (closeAll_evalT T dt _ bs tv iv).mp hstep vm vt
      simp only [TraceFormula.evalT] at hstep
      refine hstep ⟨ha, (conjL_evalT T dt _ _ _).mpr fun a ha' => ?_⟩
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp ha'
      -- the hypothesis of the conjunct `χ`: its instances before this one have their consequent
      have hχshape := hshape χ hχ
      simp only [hasAntecedent, hasTimePoint, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        Option.isSome_iff_exists] at hχshape
      obtain ⟨⟨⟨hyp', conseq'⟩, hant'⟩, hne'⟩ := hχshape
      simp only [hypothesis, hant']
      set bs' := (peelPrefix χ).1 with hbs'
      set ts' := timeBinders bs' with hts'
      rw [closeAll_evalT]
      intro vm' vt' hin
      simp only [TraceFormula.evalT] at hin ⊢
      obtain ⟨ha', hearl⟩ := hin
      obtain ⟨hhM, hhT⟩ := frees_of_closed (hcM χ hχ) (hcT χ hχ) hant' (χ := hyp')
        (fun _ hx => .inl hx) (fun _ hi => .inl hi)
      obtain ⟨hcM', hcT'⟩ := frees_of_closed (hcM χ hχ) (hcT χ hχ) hant' (χ := conseq')
        (fun _ hx => .inr hx) (fun _ hi => .inr hi)
      -- the inner instance, read at the base valuations
      have htv := tvAfter_shift T offM offT bs' vm' (tvAfter T bs vm tv)
      have hiv := ivAfter_shift offM offT bs' vt' (ivAfter bs vt iv)
      rw [shiftFormula_evalT, htv, hiv,
        evalT_after_congr T dt bs' hyp' hhM hhT vm' vt' _ tv _ iv] at ha'
      rw [shiftFormula_evalT, htv, hiv,
        evalT_after_congr T dt bs' conseq' hcM' hcT' vm' vt' _ tv _ iv]
      -- its latest time point is before this instance's
      have hlt : latest ts' vt' < latest ts vt := by
        refine latest_lt hne' fun t ht => ?_
        have := (conjL_evalT T dt _ _ _).mp hearl _ (List.mem_map_of_mem ht)
        obtain ⟨a, ha, hav⟩ := (disjL_evalT T dt _ _ _).mp this
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
        refine ⟨u, hu, ?_⟩
        simp only [TraceFormula.evalT] at hav
        have h1 : ivAfter (bs'.map (shiftBinder offM offT)) vt' (ivAfter bs vt iv) (shiftT offT t) =
            vt' (lastPos ts' t) := by
          rw [ivAfter_mem _ _ _ _ (by rw [timeBinders_shift]; exact List.mem_map_of_mem ht),
            timeBinders_shift, lastPos_map (shiftT_injective offT)]
        have h2 : ivAfter (bs'.map (shiftBinder offM offT)) vt' (ivAfter bs vt iv) u =
            vt (lastPos ts u) := by
          rw [ivAfter_not_mem _ _ _ _ (by
              rw [timeBinders_shift]
              intro hm
              obtain ⟨w, -, hwu⟩ := List.mem_map.mp hm
              have := hoff ψ hψ u hu
              have := congrArg TimeMetaId.val hwu
              simp only [shiftT] at this
              omega),
            ivAfter_mem _ _ _ _ hu]
        rw [h1, h2] at hav
        exact hav
      exact ihn _ (hn ▸ hlt) χ hχ hyp' conseq' hant' vm' vt' rfl ha'
  -- the lemma: each conjunct, at every instance of its prefix
  refine (conjuncts_evalT T dt φ tv iv).mpr fun ψ hψ => ?_
  have hψshape := hshape ψ hψ
  simp only [hasAntecedent, Option.isSome_iff_exists] at hψshape
  obtain ⟨⟨⟨hyp, conseq⟩, hant⟩, -⟩ := hψshape
  rw [← peelPrefix_spec ψ, closeAll_evalT]
  intro vm vt
  exact ((antecedent?_spec hant).1 T dt _ _).mpr (key _ ψ hψ hyp conseq hant vm vt rfl)

/-- **Each step lemma holds wherever the lemma holds**: its antecedent only adds the hypotheses to
the conjunct's.  So a trace that violates a step lemma violates the lemma. -/
theorem evalT_of_mem_steps {φ ψ : TraceFormula Sig} (hψ : ψ ∈ steps φ) (T : GTheory Sig)
    (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation)
    (h : φ.evalT T dt tv iv) : ψ.evalT T dt tv iv := by
  obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hψ
  have hχe := (conjuncts_evalT T dt φ tv iv).mp h χ hχ
  unfold stepLemma
  split
  · rename_i hyp conseq hant
    rw [← peelPrefix_spec χ, closeAll_evalT] at hχe
    rw [closeAll_evalT]
    intro vm vt ⟨ha, _⟩
    exact ((antecedent?_spec hant).1 T dt _ _).mp (hχe vm vt) ha
  · exact hχe

/-! ## The statements of an all-traces lemma -/

/-- **The formulas `ψs` imply `φ` on every trace**: under every theory, on every trace and at
every valuation where all of them hold, `φ` holds.  Every statement of an all-traces lemma reads
its formula on each trace of a set, so it transfers along this. -/
def Implies (ψs : List (TraceFormula Sig)) (φ : TraceFormula Sig) : Prop :=
  ∀ (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
    (∀ ψ ∈ ψs, ψ.evalT T dt tv iv) → φ.evalT T dt tv iv

/-- The step lemmas imply the lemma (`evalT_of_steps`). -/
theorem implies_steps {φ : TraceFormula Sig} (hφ : ready φ = true) : Implies (steps φ) φ :=
  fun T dt tv iv => evalT_of_steps hφ T dt tv iv

/-- The conjuncts imply the lemma. -/
theorem implies_conjuncts (φ : TraceFormula Sig) : Implies (conjuncts φ) φ :=
  fun T dt tv iv h => (conjuncts_evalT T dt φ tv iv).mpr h

theorem holds_of_implies {registry : GRuleRegistry Sig} {ψs : List (TraceFormula Sig)}
    {φ : TraceFormula Sig} (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ψ.Holds registry) :
    φ.Holds registry :=
  fun dt htr hfu => h _ dt _ _ fun ψ hψ => hs ψ hψ dt htr hfu

theorem holdsNonRedundant_of_implies {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ψ.HoldsNonRedundant registry R) :
    φ.HoldsNonRedundant registry R :=
  fun dt hv hn => h _ dt _ _ fun ψ hψ => hs ψ hψ dt hv hn

theorem holdsUnder_of_implies {registry : GRuleRegistry Sig} {Rs : List (TraceFormula Sig)}
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ψ.HoldsUnder registry Rs) : φ.HoldsUnder registry Rs :=
  fun dt ha => h _ dt _ _ fun ψ hψ => hs ψ hψ dt ha

theorem holdsNonRedundantUnder_of_implies {registry : GRuleRegistry Sig}
    {R : RedundancyCriteria registry} {Rs : List (TraceFormula Sig)}
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ψ.HoldsNonRedundantUnder registry R Rs) :
    φ.HoldsNonRedundantUnder registry R Rs :=
  fun dt ha hn => h _ dt _ _ fun ψ hψ => hs ψ hψ dt ha hn

/-- Modulo the registry's equations, through the checker's statement (`ModuloTheory.holds_iff`). -/
theorem moduloHolds_of_implies {registry : GRuleRegistry Sig} [ModuloTheory registry]
    {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig} (h : Implies ψs φ)
    (hs : ∀ ψ ∈ ψs, ModuloTheory.Holds registry ψ) : ModuloTheory.Holds registry φ :=
  (ModuloTheory.holds_iff registry φ).mpr
    (holds_of_implies h fun ψ hψ => (ModuloTheory.holds_iff registry ψ).mp (hs ψ hψ))

/-- Under restrictions modulo the registry's equations, through the statement of one formula
(`ModuloTheory.holdsUnder_iff`) and the checker's. -/
theorem moduloHoldsUnder_of_implies {registry : GRuleRegistry Sig} [ModuloTheory registry]
    {Rs : List (TraceFormula Sig)} {ψs : List (TraceFormula Sig)} {φ : TraceFormula Sig}
    (h : Implies ψs φ) (hs : ∀ ψ ∈ ψs, ModuloTheory.HoldsUnder registry Rs ψ) :
    ModuloTheory.HoldsUnder registry Rs φ := by
  have hu : ∀ χ, ModuloTheory.HoldsUnder registry Rs χ ↔ χ.HoldsUnder registry Rs := fun χ =>
    (ModuloTheory.holdsUnder_iff Rs χ).trans
      ((ModuloTheory.holds_iff registry _).trans (TraceFormula.holdsUnder_iff Rs χ).symm)
  exact (hu φ).mpr (holdsUnder_of_implies h fun ψ hψ => (hu ψ).mp (hs ψ hψ))

end Tamalean.Core.Refutation.Induction
