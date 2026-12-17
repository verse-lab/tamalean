module

public import Tamalean.Engine.Proof.Checker.RefutationChecker
public import Tamalean.Metatheory.Proof.Constraints.Extending
public import Tamalean.Metatheory.Normalized.FreshnessSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound

/-!
# Facts with injective instances: the proofs

A fact `f` that passes Tamarin's check (`injectiveFactB`) has, at every point of a valid trace, at
most one instance with a given first argument `t` in the state, and that one descends from the
step that consumed `Fr t`.  It is stated on positions, with the trace's provider assignment `π`:
a linear conclusion is *alive* at `n` (`AliveAt`) when its step is before `n` and `π` gives it to
no premise of a step before `n`.  Two alive conclusions `f(t, …)` are one (`injective_alive`).
The induction on `n` reads the rule of the step at `n`: a new conclusion `f(u, …)` takes `Fr(u)`,
which no older one can have taken (a fresh name is consumed once), or a premise `f(u, …)`, whose
provider was alive and is no more; two new ones have different first-argument patterns, so
different premises.

So an edge that carries `f(t, …)` from the step at `i` to the step at `k` leaves no step strictly
between them with a premise or a conclusion `f(t, …)` (`injective_edge_excl`): a premise would
have a provider alive beside the edge's conclusion, a conclusion would be alive beside it.  This
is what Tamarin's contradiction to injective fact instances and its orderings read
(`Contradictions.hs:185-210`, `Simplify.hs:643-692`).  It needs no lineage: a loop that keeps the
first argument is covered as one that renews it from `Fr`.  The step at the edge's premise end
takes no second instance with the edge's first argument and not its fresh name
(`injective_edge_end`), so a node with one of those is not that step: the case of Tamarin's
contradiction where the edge ends at the last position.  The reduction `injectiveEdge` is sound
by the two (`injectiveEdge_extends`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The check, read on instances -/

theorem GFactPattern.firstArgOf_evalT (T : GTheory Sig) (f : Sig.FactSym)
    (P : GFactPattern Sig) (ρ : Sig.TermValuation) :
    (P.evalT T ρ).firstArgOf f = (P.firstArgOf f).map fun u => T.normTerm (u.eval ρ) := by
  cases P with
  | ProtoFact g args =>
      cases args with
      | nil => simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
          GFact.firstArgOf]
      | cons u rest =>
          by_cases h : g = f <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval,
            GFact.mapTerms, GFact.firstArgOf, h]
  | _ => simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
      GFact.firstArgOf]

theorem GFactPattern.isFactOf_of_firstArgOf {f : Sig.FactSym} {P : GFactPattern Sig}
    {u : Sig.GTermPattern} (h : P.firstArgOf f = some u) : P.isFactOf f = true := by
  match P, h with
  | .ProtoFact g (_ :: _), h =>
      simp only [GFact.firstArgOf] at h
      split at h
      · simp [GFactPattern.isFactOf, *]
      · cases h

theorem GFact.isPersistent_of_firstArgOf {f : Sig.FactSym} {F : GFact Sig} {t : Sig.GTerm}
    (h : F.firstArgOf f = some t) (hf : Sig.persistent f = false) : F.isPersistent = false := by
  match F, h with
  | .ProtoFact g (_ :: _), h =>
      simp only [GFact.firstArgOf] at h
      split at h
      · subst_vars; simpa [GFact.isPersistent] using hf
      · cases h

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem evalT_Fr' (T : GTheory Sig) (u : Sig.GTermPattern) (ρ : Sig.TermValuation) :
    (GFactPattern.Fr u).evalT T ρ = GFact.Fr (T.normTerm (u.eval ρ)) := by
  simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms]

/-- **What the check says of one conclusion of `f`**: it has a first argument `u`, no other
conclusion of `f` has it, and `Fr(u)` or a premise `f(u, …)` is a premise. -/
theorem injectiveConclusionsB_spec {f : Sig.FactSym} {prems concs : List (GFactPattern Sig)}
    (h : injectiveConclusionsB f prems concs = true) {a : Nat} {C : GFactPattern Sig}
    (hC : concs[a]? = some C) (hf : C.isFactOf f = true) :
    ∃ u, C.firstArgOf f = some u ∧
      (∀ b, b ≠ a → (concs[b]?).bind (·.firstArgOf f) ≠ some u) ∧
      (GFactPattern.Fr u ∈ prems ∨ ∃ P ∈ prems, P.firstArgOf f = some u) := by
  have ha : a < concs.length := (List.getElem?_eq_some_iff.mp hC).1
  have hall := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  rw [hC] at hall
  simp only [hf, ite_true] at hall
  cases hu : C.firstArgOf f with
  | none => rw [hu] at hall; cases hall
  | some u =>
      rw [hu] at hall
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
        beq_iff_eq] at hall
      obtain ⟨hb, hp⟩ := hall
      refine ⟨u, rfl, fun b hba => ?_, hp⟩
      by_cases hbl : b < concs.length
      · have := List.all_eq_true.mp hb b (List.mem_range.mpr hbl)
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
        exact this.resolve_left hba
      · rw [List.getElem?_eq_none (by omega)]; simp

/-! ## Positions of a step -/

namespace InjectiveFacts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {dt : GDetailedTrace Sig}
  {π : Nat → Nat → Option (Nat × Nat)} {f : Sig.FactSym} {t : Sig.GTerm}

theorem premise?_lt {n : Nat} (hn : n < dt.length) (l : Nat) :
    dt.premise? n l = ((dt[n]'hn).lawfulRule.rule.premises[l]?).map
      (·.evalT (dt[n]'hn).theory (dt[n]'hn).valuation) := by
  simp [GDetailedTrace.premise?, List.getElem?_eq_getElem hn, GStep.premise?]

theorem conclusion?_lt {n : Nat} (hn : n < dt.length) (c : Nat) :
    dt.conclusion? n c = ((dt[n]'hn).lawfulRule.rule.conclusions[c]?).map
      (·.evalT (dt[n]'hn).theory (dt[n]'hn).valuation) := by
  simp [GDetailedTrace.conclusion?, List.getElem?_eq_getElem hn, GStep.conclusion?]

/-- Conclusion `c` of the step at `i` is **alive at `n`**: the step is before `n`, and `π` gives
the conclusion to no premise of a step before `n`. -/
@[expose] def AliveAt (dt : GDetailedTrace Sig) (π : Nat → Nat → Option (Nat × Nat)) (n i c : Nat) :
    Prop :=
  i < n ∧ ∀ j l G, j < n → dt.premise? j l = some G → π j l ≠ some (i, c)

/-- Conclusion `c` of the step at `i` is an instance of `f` with first argument `t`. -/
@[expose] def ConclOf (dt : GDetailedTrace Sig) (f : Sig.FactSym) (t : Sig.GTerm) (i c : Nat) : Prop :=
  ∃ F, dt.conclusion? i c = some F ∧ F.firstArgOf f = some t

/-- The step at `j` takes `Fr t`. -/
@[expose] def FrAt (dt : GDetailedTrace Sig) (t : Sig.GTerm) (j : Nat) : Prop :=
  ∃ l, dt.premise? j l = some (GFact.Fr t)

theorem AliveAt.mono {n i c : Nat} (h : AliveAt dt π (n + 1) i c) (hi : i < n) :
    AliveAt dt π n i c :=
  ⟨hi, fun j l G hj hp => h.2 j l G (by omega) hp⟩

/-- **A premise's provider is alive at its step**: `π` gives a linear conclusion to one premise. -/
theorem provider_alive (hπ : Providers dt π) {n l : Nat} {G : GFact Sig}
    (hp : dt.premise? n l = some G) (hlin : G.isPersistent = false) :
    ∃ i c, π n l = some (i, c) ∧ dt.conclusion? i c = some G ∧ AliveAt dt π n i c := by
  obtain ⟨i, c, hπnl, hi, hc⟩ := hπ.supplies hp
  refine ⟨i, c, hπnl, hc, hi, fun j l' G' hj hp' heq => ?_⟩
  have hG' : G' = G := by
    have h' := (hπ.supplied hp' heq).2
    rw [hc] at h'
    cases h'
    rfl
  subst hG'
  obtain ⟨rfl, -⟩ := hπ.injective hp' hlin hp hlin (heq.trans hπnl.symm)
  omega

theorem frAt_mem {j : Nat} (h : FrAt dt t j) :
    ∃ hj : j < dt.length, GFact.Fr t ∈ filterLinear (dt[j]'hj).premise := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨hj, hl'⟩ := GDetailedTrace.premise?_eq_some.mp hl
  exact ⟨hj, Multiset.mem_filter.mpr ⟨GStep.mem_premise_iff.mpr ⟨l, hl'⟩, rfl⟩⟩

/-- Two positions of one list with one value: the value occurs twice. -/
private theorem two_le_count {α : Type _} [BEq α] [LawfulBEq α] :
    ∀ {L : List α} {a b : Nat} {x : α}, a ≠ b → L[a]? = some x → L[b]? = some x →
      2 ≤ L.count x
  | [], _, _, _, _, ha, _ => by simp at ha
  | _ :: _, 0, 0, _, hab, _, _ => absurd rfl hab
  | y :: L, 0, b + 1, x, _, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at ha hb
      subst ha
      have := List.count_pos_iff.mpr (List.mem_of_getElem? hb)
      simp only [List.count_cons, beq_self_eq_true, ite_true]; omega
  | y :: L, a + 1, 0, x, _, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at ha hb
      subst hb
      have := List.count_pos_iff.mpr (List.mem_of_getElem? ha)
      simp only [List.count_cons, beq_self_eq_true, ite_true]; omega
  | y :: L, a + 1, b + 1, x, hab, ha, hb => by
      simp only [List.getElem?_cons_succ] at ha hb
      have := two_le_count (L := L) (by omega) ha hb
      simp only [List.count_cons]; split <;> omega

/-- **A step takes a fresh name at one premise at most.** -/
theorem fr_positions_eq (hwf : registry.frFromFresh) (htr : registry.DetailedTraces dt)
    (hfu : dt.FreshUnique) {n l l' : Nat} (h : dt.premise? n l = some (GFact.Fr t))
    (h' : dt.premise? n l' = some (GFact.Fr t)) : l = l' := by
  by_contra hne
  obtain ⟨hn, hl⟩ := GDetailedTrace.premise?_eq_some.mp h
  obtain ⟨_, hl'⟩ := GDetailedTrace.premise?_eq_some.mp h'
  have hone := fresh_consumed_once hwf htr hfu t hn
  rw [GStep.premise?_eq] at hl hl'
  have htwo := two_le_count hne hl hl'
  have hcount : (dt[n]'hn).linConsumes (GFact.Fr t) =
      ((dt[n]'hn).lawfulRule.rule.premises.map
        (·.evalT (dt[n]'hn).theory (dt[n]'hn).valuation)).count (GFact.Fr t) := by
    rw [GStep.linConsumes, filterLinear, Multiset.count_filter_of_pos (by rfl), GStep.premise,
      Multiset.coe_count]
  omega

/-- **A conclusion `f(t, …)` of the step at `n`, read on its rule**: its pattern has a first
argument `u`, which no other conclusion of `f` of the rule has, and the step takes `Fr t` at a
premise `Fr(u)`, or a premise `f(t, …)` at a premise `f(u, …)`. -/
theorem concl_source (hinj : injectiveFactB registry f = true)
    (htr : registry.DetailedTraces dt) {n c : Nat} (hc : ConclOf dt f t n c) :
    ∃ hn : n < dt.length, ∃ u : Sig.GTermPattern,
      ((dt[n]'hn).lawfulRule.rule.conclusions[c]?).bind (·.firstArgOf f) = some u ∧
      (∀ b, b ≠ c → ((dt[n]'hn).lawfulRule.rule.conclusions[b]?).bind (·.firstArgOf f) ≠
        some u) ∧
      ((∃ l, (dt[n]'hn).lawfulRule.rule.premises[l]? = some (.Fr u) ∧
          dt.premise? n l = some (GFact.Fr t)) ∨
        (∃ l P G, (dt[n]'hn).lawfulRule.rule.premises[l]? = some P ∧ P.firstArgOf f = some u ∧
          dt.premise? n l = some G ∧ G.firstArgOf f = some t)) := by
  obtain ⟨F, hcF, hF⟩ := hc
  obtain ⟨hn, -⟩ := GDetailedTrace.conclusion?_eq_some.mp hcF
  refine ⟨hn, ?_⟩
  have hth := registry.step_theory htr hn
  set st := dt[n]'hn
  have hrule : injectiveConclusionsB f st.lawfulRule.rule.premises
      st.lawfulRule.rule.conclusions = true := by
    simp only [injectiveFactB, Bool.and_eq_true] at hinj
    exact List.all_eq_true.mp hinj.2 _ (registry.rule_mem_of_traces htr hn)
  rw [conclusion?_lt hn] at hcF
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hcF
  rw [GFactPattern.firstArgOf_evalT] at hF
  obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hF
  rw [hth] at hut
  obtain ⟨u', hu', hother, hsrc⟩ :=
    injectiveConclusionsB_spec hrule hC (GFactPattern.isFactOf_of_firstArgOf hu)
  rw [hu] at hu'
  cases hu'
  refine ⟨u, by rw [hC]; exact hu, hother, ?_⟩
  rcases hsrc with hfr | ⟨P, hP, hPu⟩
  · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hfr
    refine .inl ⟨l, hl, ?_⟩
    rw [premise?_lt hn, hl, Option.map_some, evalT_Fr', hth, hut]
  · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hP
    refine .inr ⟨l, P, P.evalT st.theory st.valuation, hl, hPu, ?_, ?_⟩
    · rw [premise?_lt hn, hl, Option.map_some]
    · rw [GFactPattern.firstArgOf_evalT, hPu, Option.map_some, hth, hut]

/-- What a new conclusion `f(t, …)` of the step at `n` comes from: `Fr t`, taken at `n`, or a
premise whose provider is alive at `n` with an `f(t, …)`. -/
theorem concl_origin (hinj : injectiveFactB registry f = true)
    (htr : registry.DetailedTraces dt) (hπ : Providers dt π) {n c : Nat}
    (hc : ConclOf dt f t n c) :
    FrAt dt t n ∨ ∃ l G i₀ c₀, dt.premise? n l = some G ∧ π n l = some (i₀, c₀) ∧
      AliveAt dt π n i₀ c₀ ∧ ConclOf dt f t i₀ c₀ := by
  have hpers : Sig.persistent f = false := by
    simp only [injectiveFactB, Bool.and_eq_true, Bool.not_eq_true'] at hinj
    exact hinj.1
  obtain ⟨_, u, _, _, hsrc⟩ := concl_source hinj htr hc
  rcases hsrc with ⟨l, -, hl⟩ | ⟨l, P, G, -, -, hl, hG⟩
  · exact .inl ⟨l, hl⟩
  · obtain ⟨i₀, c₀, hπ₀, hc₀, ha₀⟩ :=
      provider_alive hπ hl (GFact.isPersistent_of_firstArgOf hG hpers)
    exact .inr ⟨l, G, i₀, c₀, hl, hπ₀, ha₀, G, hc₀, hG⟩

/-! ## The invariant -/

/-- **Two alive conclusions `f(t, …)` are one**, and an alive one comes after a step that took
`Fr t`: on a valid trace whose fresh names are unique, with a provider assignment, for a fact
that passes `injectiveFactB`. -/
theorem injective_alive (hinj : injectiveFactB registry f = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    (t : Sig.GTerm) : ∀ n, n ≤ dt.length →
      (∀ i c i' c', AliveAt dt π n i c → ConclOf dt f t i c → AliveAt dt π n i' c' →
        ConclOf dt f t i' c' → i = i' ∧ c = c') ∧
      (∀ i c, AliveAt dt π n i c → ConclOf dt f t i c → ∃ j, j < n ∧ FrAt dt t j) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨fun _ _ _ _ h => absurd h.1 (Nat.not_lt_zero _),
      fun _ _ h => absurd h.1 (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hpers : Sig.persistent f = false := by
      simp only [injectiveFactB, Bool.and_eq_true, Bool.not_eq_true'] at hinj
      exact hinj.1
    -- two steps that take `Fr t` are one
    have frs : ∀ {j}, j < n → FrAt dt t j → FrAt dt t n → False := by
      intro j hj hfj hfn
      obtain ⟨hjl, hjm⟩ := frAt_mem hfj
      obtain ⟨hnl, hnm⟩ := frAt_mem hfn
      have := fresh_consumed_unique hwf htr hfu hjl hnl hjm hnm
      omega
    -- an older alive conclusion and a new one
    have mixed : ∀ i c c', AliveAt dt π (n + 1) i c → i < n → ConclOf dt f t i c →
        ConclOf dt f t n c' → False := by
      intro i c c' ha hi hc hc'
      rcases concl_origin hinj htr hπ hc' with hfr | ⟨l, G, i₀, c₀, hl, hπ₀, ha₀, hc₀⟩
      · obtain ⟨j, hj, hfj⟩ := ih2 i c (ha.mono hi) hc
        exact frs hj hfj hfr
      · obtain ⟨rfl, rfl⟩ := ih1 i₀ c₀ i c ha₀ hc₀ (ha.mono hi) hc
        exact ha.2 n l G (by omega) hl hπ₀
    -- two new conclusions
    have same : ∀ c c', c ≠ c' → ConclOf dt f t n c → ConclOf dt f t n c' → False := by
      intro c c' hne hc hc'
      obtain ⟨hnl, u, hu, hoth, hsrc⟩ := concl_source hinj htr hc
      obtain ⟨_, u', hu', _, hsrc'⟩ := concl_source hinj htr hc'
      have huu : u' ≠ u := fun h => hoth c' (Ne.symm hne) (h ▸ hu')
      rcases hsrc with ⟨l, hlr, hl⟩ | ⟨l, P, G, hlr, hPu, hl, hG⟩ <;>
        rcases hsrc' with ⟨l', hlr', hl'⟩ | ⟨l', P', G', hlr', hPu', hl', hG'⟩
      · have := fr_positions_eq hwf htr hfu hl hl'
        subst this
        rw [hlr] at hlr'
        cases hlr'
        exact huu rfl
      · obtain ⟨i₀, c₀, -, hc₀, ha₀⟩ :=
          provider_alive hπ hl' (GFact.isPersistent_of_firstArgOf hG' hpers)
        obtain ⟨j, hj, hfj⟩ := ih2 i₀ c₀ ha₀ ⟨G', hc₀, hG'⟩
        exact frs hj hfj ⟨l, hl⟩
      · obtain ⟨i₀, c₀, -, hc₀, ha₀⟩ :=
          provider_alive hπ hl (GFact.isPersistent_of_firstArgOf hG hpers)
        obtain ⟨j, hj, hfj⟩ := ih2 i₀ c₀ ha₀ ⟨G, hc₀, hG⟩
        exact frs hj hfj ⟨l', hl'⟩
      · obtain ⟨i₀, c₀, hπ₀, hc₀, ha₀⟩ :=
          provider_alive hπ hl (GFact.isPersistent_of_firstArgOf hG hpers)
        obtain ⟨i₁, c₁, hπ₁, hc₁, ha₁⟩ :=
          provider_alive hπ hl' (GFact.isPersistent_of_firstArgOf hG' hpers)
        obtain ⟨rfl, rfl⟩ := ih1 i₀ c₀ i₁ c₁ ha₀ ⟨G, hc₀, hG⟩ ha₁ ⟨G', hc₁, hG'⟩
        obtain ⟨-, rfl⟩ := hπ.injective hl (GFact.isPersistent_of_firstArgOf hG hpers) hl'
          (GFact.isPersistent_of_firstArgOf hG' hpers) (hπ₀.trans hπ₁.symm)
        rw [hlr] at hlr'
        cases hlr'
        rw [hPu] at hPu'
        cases hPu'
        exact huu rfl
    refine ⟨fun i c i' c' ha hc ha' hc' => ?_, fun i c ha hc => ?_⟩
    · rcases Nat.lt_or_ge i n with hi | hi <;> rcases Nat.lt_or_ge i' n with hi' | hi'
      · exact ih1 i c i' c' (ha.mono hi) hc (ha'.mono hi') hc'
      · have : i' = n := by have := ha'.1; omega
        subst this
        exact (mixed i c c' ha hi hc hc').elim
      · have : i = n := by have := ha.1; omega
        subst this
        exact (mixed i' c' c ha' hi' hc' hc).elim
      · have h1 : i = n := by have := ha.1; omega
        have h2 : i' = n := by have := ha'.1; omega
        subst h1 h2
        by_cases hcc : c = c'
        · exact ⟨rfl, hcc⟩
        · exact (same c c' hcc hc hc').elim
    · rcases Nat.lt_or_ge i n with hi | hi
      · obtain ⟨j, hj, hfj⟩ := ih2 i c (ha.mono hi) hc
        exact ⟨j, by omega, hfj⟩
      · have : i = n := by have := ha.1; omega
        subst this
        rcases concl_origin hinj htr hπ hc with hfr | ⟨_, _, i₀, c₀, -, -, ha₀, hc₀⟩
        · exact ⟨i, by omega, hfr⟩
        · obtain ⟨j, hj, hfj⟩ := ih2 i₀ c₀ ha₀ hc₀
          exact ⟨j, by omega, hfj⟩

/-- **An edge's conclusion is alive up to the step of its premise**: `π` gives it to that premise
alone. -/
theorem edge_alive (hπ : Providers dt π) {i c k w : Nat} {F : GFact Sig}
    (hc : dt.conclusion? i c = some F) (hp : dt.premise? k w = some F)
    (hlin : F.isPersistent = false) (hπkw : π k w = some (i, c)) {n : Nat} (hn : n ≤ k)
    (hin : i < n) : AliveAt dt π n i c :=
  ⟨hin, fun j' l' G' hj' hp' heq => by
    have hG' : G' = F := by
      have h' := (hπ.supplied hp' heq).2
      rw [hc] at h'
      cases h'
      rfl
    subst hG'
    obtain ⟨rfl, -⟩ := hπ.injective hp' hlin hp hlin (heq.trans hπkw.symm)
    omega⟩

end InjectiveFacts

open Tamalean.Metatheory.InjectiveFacts in
/-- **No instance of an injective fact between the two ends of its edge**: on a valid trace whose
fresh names are unique, with a provider assignment `π`, if conclusion `c` of the step at `i`
supplies premise `w` of the step at `k` with `f(t, …)`, for a fact that passes `injectiveFactB`,
then a step `j` with a premise or a conclusion `f(t, …)` is not strictly between them. -/
theorem injective_edge_excl {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {π : Nat → Nat → Option (Nat × Nat)} {f : Sig.FactSym} {t : Sig.GTerm}
    (hinj : injectiveFactB registry f = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    {i c k w : Nat} {F : GFact Sig} (hc : dt.conclusion? i c = some F)
    (hp : dt.premise? k w = some F) (hπkw : π k w = some (i, c)) (hF : F.firstArgOf f = some t)
    {j : Nat}
    (hj : (∃ l G, dt.premise? j l = some G ∧ G.firstArgOf f = some t) ∨
      (∃ c' G, dt.conclusion? j c' = some G ∧ G.firstArgOf f = some t)) :
    j ≤ i ∨ k ≤ j := by
  have hpers : Sig.persistent f = false := by
    simp only [injectiveFactB, Bool.and_eq_true, Bool.not_eq_true'] at hinj
    exact hinj.1
  have hlin := GFact.isPersistent_of_firstArgOf hF hpers
  by_contra hcon
  simp only [not_or, Nat.not_le] at hcon
  obtain ⟨hij, hjk⟩ := hcon
  -- the edge's conclusion is alive up to its premise's step
  have hedge : ∀ n, n ≤ k → i < n → AliveAt dt π n i c := fun _ hn hin =>
    edge_alive hπ hc hp hlin hπkw hn hin
  have hk := GDetailedTrace.lt_length_of_premise? hp
  rcases hj with ⟨l, G, hl, hG⟩ | ⟨c', G, hc', hG⟩
  · obtain ⟨i₀, c₀, hπ₀, hc₀, ha₀⟩ :=
      provider_alive hπ hl (GFact.isPersistent_of_firstArgOf hG hpers)
    obtain ⟨rfl, rfl⟩ := (injective_alive hinj hwf htr hfu hπ t j (by omega)).1 i₀ c₀ i c ha₀
      ⟨G, hc₀, hG⟩ (hedge j (by omega) hij) ⟨F, hc, hF⟩
    obtain ⟨rfl, -⟩ := hπ.injective hl (GFact.isPersistent_of_firstArgOf hG hpers) hp hlin
      (hπ₀.trans hπkw.symm)
    omega
  · have hjl := GDetailedTrace.lt_length_of_conclusion? hc'
    have hnew : AliveAt dt π (j + 1) j c' := ⟨by omega, fun j' l' G' hj' hp' heq => by
      have := (hπ.supplied hp' heq).1
      omega⟩
    obtain ⟨rfl, -⟩ := (injective_alive hinj hwf htr hfu hπ t (j + 1) (by omega)).1 j c' i c
      hnew ⟨G, hc', hG⟩ (hedge (j + 1) (by omega) (by omega)) ⟨F, hc, hF⟩
    omega

open Tamalean.Metatheory.InjectiveFacts in
/-- **The step at an injective edge's premise end has no other instance of its first argument**:
on a valid trace whose fresh names are unique, with a provider assignment `π`, if conclusion `c`
of the step at `i` supplies premise `w` of the step at `k` with `f(t, …)`, for a fact that passes
`injectiveFactB`, then no other premise of the step at `k` is an `f(t, …)`, and the step at `k`
does not take `Fr t`.  The edge's instance is alive at `k`: a second premise's provider would be
alive beside it, and `Fr t` was taken before it.  The step at `k` may still conclude an
`f(t, …)`: the loop step that takes the edge's instance and renews it. -/
theorem injective_edge_end {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    {π : Nat → Nat → Option (Nat × Nat)} {f : Sig.FactSym} {t : Sig.GTerm}
    (hinj : injectiveFactB registry f = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    {i c k w : Nat} {F : GFact Sig} (hc : dt.conclusion? i c = some F)
    (hp : dt.premise? k w = some F) (hπkw : π k w = some (i, c)) (hF : F.firstArgOf f = some t) :
    (∀ l G, dt.premise? k l = some G → G.firstArgOf f = some t → l = w) ∧
      ∀ l, dt.premise? k l ≠ some (GFact.Fr t) := by
  have hpers : Sig.persistent f = false := by
    simp only [injectiveFactB, Bool.and_eq_true, Bool.not_eq_true'] at hinj
    exact hinj.1
  have hlin := GFact.isPersistent_of_firstArgOf hF hpers
  have halive : AliveAt dt π k i c :=
    edge_alive hπ hc hp hlin hπkw (Nat.le_refl k) (hπ.supplied hp hπkw).1
  have hinv := injective_alive hinj hwf htr hfu hπ t k
    (GDetailedTrace.lt_length_of_premise? hp).le
  refine ⟨fun l G hl hG => ?_, fun l hl => ?_⟩
  · have hGlin := GFact.isPersistent_of_firstArgOf hG hpers
    obtain ⟨i₀, c₀, hπ₀, hc₀, ha₀⟩ := provider_alive hπ hl hGlin
    obtain ⟨rfl, rfl⟩ := hinv.1 i₀ c₀ i c ha₀ ⟨G, hc₀, hG⟩ halive ⟨F, hc, hF⟩
    exact (hπ.injective hl hGlin hp hlin (hπ₀.trans hπkw.symm)).2
  · obtain ⟨j₀, hj₀, hfj⟩ := hinv.2 i c halive ⟨F, hc, hF⟩
    obtain ⟨hj₀l, hj₀m⟩ := frAt_mem hfj
    obtain ⟨hkl, hkm⟩ := frAt_mem (t := t) ⟨l, hl⟩
    have := fresh_consumed_unique hwf htr hfu hj₀l hkl hj₀m hkm
    omega

end Tamalean.Metatheory

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory Tamalean.Metatheory.InjectiveFacts

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What `injectiveEdgeB` finds: an edge fact `f(u, …)` of an injective `f`, and a node at `j` with
a premise or a conclusion of `f` with the first argument `u`. -/
theorem injectiveEdgeB_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : injectiveEdgeB registry ctx s k t l j = true) :
    ∃ f u rest, GFactPattern.ProtoFact f (u :: rest) ∈ edgeFacts ctx s k t l ∧
      injectiveFactB registry f = true ∧
      ∃ n ∈ nodesAt ctx j, ∃ Q ∈ n.premises ++ n.conclusions, Q.firstArgOf f = some u := by
  obtain ⟨P, hP, hm⟩ := List.any_eq_true.mp h
  match P, hP, hm with
  | .ProtoFact f (u :: rest), hP, hm =>
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hm
      exact ⟨f, u, rest, hP, hm.1, hm.2⟩
  | .ProtoFact _ [], _, hm => simp at hm
  | .In _, _, hm | .Out _, _, hm | .Fr _, _, hm | .KD _, _, hm | .KU _, _, hm | .K _, _, hm =>
      simp at hm

end Tamalean.Metatheory.Refutation.Checker

namespace Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.InjectiveFacts
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem Node.conclusion?_eq_getElem? (n : Node Sig) (k : Nat) :
    n.conclusion? k = n.conclusions[k]? := by
  simp [Node.conclusion?, Node.conclusions, List.getElem?_map]

end Tamalean.Engine.Refutation.Checker

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory Tamalean.Metatheory.InjectiveFacts
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The first argument of an edge's fact**, on the trace: the fact the edge carries has the value
of the first argument of each pattern the nodes at its two ends record for it (`edgeFacts`). -/
theorem edgeFacts_firstArgOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {π : Nat → Nat → Option (Nat × Nat)} {ctx : Ctx Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {F : GFact Sig} (hcF : dt.conclusion? (iv s) k = some F)
    (hpF : dt.premise? (iv t) l = some F) {f : Sig.FactSym} {u : Sig.GTermPattern}
    {rest : List Sig.GTermPattern}
    (hP : GFactPattern.ProtoFact f (u :: rest) ∈ edgeFacts ctx s k t l) :
    F.firstArgOf f = some (registry.theory.normTerm (u.eval tv)) := by
  have hPe : (GFactPattern.ProtoFact f (u :: rest)).firstArgOf f = some u := by
    simp [GFact.firstArgOf]
  simp only [edgeFacts, List.mem_append, List.mem_filterMap] at hP
  rcases hP with ⟨n₁, hn₁, hc₁⟩ | ⟨n₂, hn₂, hc₂⟩
  · obtain ⟨h, -, hall⟩ := node_conclusion? (henv _ (mem_nodesAt hn₁))
    have h' := hcF
    rw [conclusion?_lt h, registry.step_theory htr h, hall k, hc₁, Option.map_some,
      Option.some.injEq] at h'
    rw [← h', GFactPattern.firstArgOf_evalT, hPe]; rfl
  · obtain ⟨h, -, hall⟩ := node_premise? (henv _ (mem_nodesAt hn₂))
    have h' := hpF
    rw [premise?_lt h, registry.step_theory htr h, hall l, hc₂, Option.map_some,
      Option.some.injEq] at h'
    rw [← h', GFactPattern.firstArgOf_evalT, hPe]; rfl

/-- What `injectiveEndApartB` finds: an edge fact `f(u, …)` of an injective `f`, and a node at `j`
with the premise `Fr(u)`, or a premise of `f` with the first argument `u` at another position
than `l`. -/
theorem injectiveEndApartB_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {s : TimeMetaId}
    {k : Nat} {t : TimeMetaId} {l : Nat} {j : TimeMetaId}
    (h : injectiveEndApartB registry ctx s k t l j = true) :
    ∃ f u rest, GFactPattern.ProtoFact f (u :: rest) ∈ edgeFacts ctx s k t l ∧
      injectiveFactB registry f = true ∧ ∃ n ∈ nodesAt ctx j,
        GFactPattern.Fr u ∈ n.premises ∨
          ∃ l' Q, l' ≠ l ∧ n.premises[l']? = some Q ∧ Q.firstArgOf f = some u := by
  obtain ⟨P, hP, hm⟩ := List.any_eq_true.mp h
  match P, hP, hm with
  | .ProtoFact f (u :: rest), hP, hm =>
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, List.contains_iff_mem,
        List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, Option.bind_eq_some_iff] at hm
      obtain ⟨hinj, n, hn, hfr | ⟨l', -, hl', Q, hQ, hQu⟩⟩ := hm
      · exact ⟨f, u, rest, hP, hinj, n, hn, .inl hfr⟩
      · exact ⟨f, u, rest, hP, hinj, n, hn, .inr ⟨l', Q, hl', hQ, hQu⟩⟩
  | .ProtoFact _ [], _, hm => simp at hm
  | .In _, _, hm | .Out _, _, hm | .Fr _, _, hm | .KD _, _, hm | .KU _, _, hm | .K _, _, hm =>
      simp at hm

/-- **The node at `j` is not the step at the edge's premise end** where `injectiveEndApartB`
holds: that step takes no second instance of the edge's first argument and not its fresh name
(`injective_edge_end`). -/
theorem injectiveEndApartB_sound (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hwf : registry.frFromFresh)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π) {ctx : Ctx Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {s : TimeMetaId} {k : Nat}
    {t : TimeMetaId} {l : Nat} {j : TimeMetaId} {F : GFact Sig}
    (hcF : dt.conclusion? (iv s) k = some F) (hpF : dt.premise? (iv t) l = some F)
    (hπF : π (iv t) l = some (iv s, k))
    (h : injectiveEndApartB registry ctx s k t l j = true) : iv j ≠ iv t := by
  intro hjt
  obtain ⟨f, u, rest, hP, hinj, n, hn, hsrc⟩ := injectiveEndApartB_spec h
  have hFu := edgeFacts_firstArgOf registry htr henv hcF hpF hP
  obtain ⟨hother, hfr⟩ := injective_edge_end hinj hwf htr hfu hπ hcF hpF hπF hFu
  obtain ⟨hj, -, hall⟩ := node_premise? (henv _ (mem_nodesAt hn))
  have hprem : ∀ l' Q, n.premises[l']? = some Q →
      dt.premise? (iv t) l' = some (Q.evalT registry.theory tv) := by
    intro l' Q hQ
    rw [← hjt, premise?_lt hj, registry.step_theory htr hj, hall l', Node.premise?_eq_getElem?,
      hQ, Option.map_some]
  rcases hsrc with hQ | ⟨l', Q, hl', hQ, hQu⟩
  · obtain ⟨l', hl'⟩ := List.mem_iff_getElem?.mp hQ
    exact hfr l' (by rw [hprem l' _ hl', evalT_Fr'])
  · exact hl' (hother l' _ (hprem l' Q hQ) (by rw [GFactPattern.firstArgOf_evalT, hQu]; rfl))

/-- **`injectiveEdge`, extending the valuation**: the edge and the node at `#j` hold, so the step at
`#j` is not strictly between the edge's ends (`injective_edge_excl`): one of the cases holds, and
not an equality the nodes at its two slots tell apart (`nodesApart_sound`), nor `#j = #t` where
the node at `#j` is not the step at the edge's end (`injectiveEndApartB_sound`). -/
theorem injectiveEdge_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId} {l : Nat}
    {j : TimeMetaId} {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkInjectiveEdgeReduction registry next ctx s k t l j = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  simp only [checkInjectiveEdgeReduction] at hred
  split at hred
  swap
  · cases hred
  rename_i hgate
  simp only [Option.some.injEq] at hred
  subst hred
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hgate
  obtain ⟨⟨hfrB, hedge⟩, hB⟩ := hgate
  have hwf := RegistryEvidence.frFromFresh_sound hfrB
  obtain ⟨f, u, rest, hP, hinj, n, hn, Q, hQ, hQu⟩ := injectiveEdgeB_spec hB
  obtain ⟨F, hst, hcF, hpF, hπF⟩ := henv _ hedge
  -- the edge's fact is `f` with the first argument `u`'s value
  have hFu := edgeFacts_firstArgOf registry htr henv hcF hpF hP
  -- the node at `#j` has an instance with that first argument
  have hjfact : (∃ l' G, dt.premise? (iv j) l' = some G ∧
        G.firstArgOf f = some (registry.theory.normTerm (u.eval tv))) ∨
      (∃ c' G, dt.conclusion? (iv j) c' = some G ∧
        G.firstArgOf f = some (registry.theory.normTerm (u.eval tv))) := by
    have hQe : (Q.evalT registry.theory tv).firstArgOf f = some (registry.theory.normTerm (u.eval tv)) := by
      rw [GFactPattern.firstArgOf_evalT, hQu]; rfl
    rcases List.mem_append.mp hQ with hQ | hQ
    · obtain ⟨l', hl'⟩ := List.mem_iff_getElem?.mp hQ
      obtain ⟨h, -, hall⟩ := node_premise? (henv _ (mem_nodesAt hn))
      have : dt.premise? (iv j) l' = some (Q.evalT registry.theory tv) := by
        rw [premise?_lt h, registry.step_theory htr h, hall l', Node.premise?_eq_getElem?, hl',
          Option.map_some]
      exact .inl ⟨l', _, this, hQe⟩
    · obtain ⟨c', hc'⟩ := List.mem_iff_getElem?.mp hQ
      obtain ⟨h, -, hall⟩ := node_conclusion? (henv _ (mem_nodesAt hn))
      have : dt.conclusion? (iv j) c' = some (Q.evalT registry.theory tv) := by
        rw [conclusion?_lt h, registry.step_theory htr h, hall c', Node.conclusion?_eq_getElem?,
          hc', Option.map_some]
      exact .inr ⟨c', _, this, hQe⟩
  have hex := injective_edge_excl hinj hwf htr hfu hπ hcF hpF hπF hFu hjfact
  -- the case that holds
  have heqCase : ∀ a b : TimeMetaId, iv a = iv b →
      (Constraint.eqIdx a b : Constraint Sig).holds registry dt tv iv π := by
    intro a b hab
    by_cases hle : a.val ≤ b.val
    · simpa [Constraint.eqIdx, hle, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT] using hab
    · simpa [Constraint.eqIdx, hle, Constraint.holds, NNFFormula.evalT,
        FormulaAtom.evalT] using hab.symm
  have hltCase : ∀ a b : TimeMetaId, iv a < iv b →
      (Constraint.ltIdx a b : Constraint Sig).holds registry dt tv iv π := by
    intro a b hab
    simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hab
  rcases hex with hle | hle
  · rcases Nat.lt_or_ge (iv j) (iv s) with hlt | hge
    · exact ⟨_, by simp, .cons hnext henv (hltCase j s hlt)⟩
    · have hjs : iv j = iv s := by omega
      by_cases hap : nodesApart ctx j s = true
      · exact absurd hjs (nodesApart_sound registry hap henv)
      · exact ⟨_, by simp [hap], .cons hnext henv (heqCase j s hjs)⟩
  · rcases Nat.lt_or_ge (iv t) (iv j) with hlt | hge
    · exact ⟨_, by simp, .cons hnext henv (hltCase t j hlt)⟩
    · have hjt : iv j = iv t := by omega
      have hap : nodesApart ctx j t = false := by
        cases hap : nodesApart ctx j t
        · rfl
        · exact absurd hjt (nodesApart_sound registry hap henv)
      have hend : injectiveEndApartB registry ctx s k t l j = false := by
        cases hend : injectiveEndApartB registry ctx s k t l j
        · rfl
        · exact absurd hjt
            (injectiveEndApartB_sound registry htr hfu hwf hπ henv hcF hpF hπF hend)
      exact ⟨_, by simp [hap, hend], .cons hnext henv (heqCase j t hjt)⟩

end Tamalean.Metatheory.Refutation.Checker
