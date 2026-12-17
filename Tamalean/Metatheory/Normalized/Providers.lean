module

import Tamalean.Metatheory.Normalized.Origination
public import Tamalean.Metatheory.Normalized.Semantics

/-!
# The provider assignment of a trace

Tamarin's dependency graphs have edges: conclusion `k` of the step at `i` supplies premise `l` of
the step at `j`.  A trace of the semantics has none: a step consumes its linear premises from the
state's multiset and checks its persistent ones in the state's set, and does not say which earlier
conclusion each came from.  A *provider assignment* `π` says it: `π j l = some (i, k)` when
conclusion `k` of the step at `i` supplies premise `l` of the step at `j`.  Positions are read off
the rule's own lists (`GStep.premise?`, `GStep.conclusion?`).

`Providers dt π` asks of `π` what Tamarin asks of a dependency graph's edges:
* every premise, linear or persistent, has a provider: a conclusion of an earlier step, with the
  same fact (Tamarin's DG1 and DG2);
* a linear conclusion supplies at most one premise (DG3): `π` is injective on linear premises.  A
  persistent conclusion may supply any number of premises.

**Every trace has one** (`providers_exist`).  The proof goes by induction on the steps, with the
linear conclusions that no premise has taken yet, whose facts make up the linear part of the
state.  The linear premises of a step are a sub-multiset of those facts, and are paired with them
one to one (`exists_pairing`).  A persistent premise takes an earlier step that concluded its fact,
which exists by fact origination (`GSteps.mem_origin`).

Edges will use two corollaries: a linear conclusion supplies at most one premise
(`Providers.linear_supplies_one`), and a premise has one provider (`Providers.provider_unique`).
`providersB` decides `Providers` on a concrete trace (`providers_of_providersB`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

-- ============================================================================
-- Positions
-- ============================================================================

namespace GStep

/-- The fact at premise position `l` of a step: the rule's `l`-th premise, as the step evaluates
it. -/
def premise? (st : GStep Sig) (l : Nat) : Option (GFact Sig) :=
  (st.lawfulRule.rule.premises[l]?).map (·.evalT st.theory st.valuation)

/-- The fact at conclusion position `k` of a step: the rule's `k`-th conclusion, as the step
evaluates it. -/
def conclusion? (st : GStep Sig) (k : Nat) : Option (GFact Sig) :=
  (st.lawfulRule.rule.conclusions[k]?).map (·.evalT st.theory st.valuation)

theorem premise?_eq (st : GStep Sig) (l : Nat) :
    st.premise? l = (st.lawfulRule.rule.premises.map (·.evalT st.theory st.valuation))[l]? := by
  simp [premise?]

theorem conclusion?_eq (st : GStep Sig) (k : Nat) :
    st.conclusion? k =
      (st.lawfulRule.rule.conclusions.map (·.evalT st.theory st.valuation))[k]? := by
  simp [conclusion?]

/-- A fact is a premise of a step exactly when it sits at one of the step's premise positions. -/
theorem mem_premise_iff {st : GStep Sig} {f : GFact Sig} :
    f ∈ st.premise ↔ ∃ l, st.premise? l = some f := by
  simp only [premise, Multiset.mem_coe, List.mem_iff_getElem?, premise?_eq]

/-- A fact is a conclusion of a step exactly when it sits at one of the step's conclusion
positions. -/
theorem mem_conclusion_iff {st : GStep Sig} {f : GFact Sig} :
    f ∈ st.conclusion ↔ ∃ k, st.conclusion? k = some f := by
  simp only [conclusion, Multiset.mem_coe, List.mem_iff_getElem?, conclusion?_eq]

end GStep

namespace GDetailedTrace

/-- The fact at premise position `l` of the step at `j`, if the trace has that step and the step
that position. -/
def premise? (dt : GDetailedTrace Sig) (j l : Nat) : Option (GFact Sig) :=
  dt[j]?.bind (·.premise? l)

/-- The fact at conclusion position `k` of the step at `i`, if the trace has that step and the
step that position. -/
def conclusion? (dt : GDetailedTrace Sig) (i k : Nat) : Option (GFact Sig) :=
  dt[i]?.bind (·.conclusion? k)

theorem premise?_eq_some {dt : GDetailedTrace Sig} {j l : Nat} {f : GFact Sig} :
    dt.premise? j l = some f ↔ ∃ h : j < dt.length, (dt[j]'h).premise? l = some f := by
  unfold premise?
  constructor
  · intro h
    obtain ⟨st, hst, hf⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hst
    exact ⟨hj, hf⟩
  · rintro ⟨hj, hf⟩
    simp [List.getElem?_eq_getElem hj, hf]

theorem conclusion?_eq_some {dt : GDetailedTrace Sig} {i k : Nat} {f : GFact Sig} :
    dt.conclusion? i k = some f ↔ ∃ h : i < dt.length, (dt[i]'h).conclusion? k = some f := by
  unfold conclusion?
  constructor
  · intro h
    obtain ⟨st, hst, hf⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hst
    exact ⟨hi, hf⟩
  · rintro ⟨hi, hf⟩
    simp [List.getElem?_eq_getElem hi, hf]

theorem lt_length_of_premise? {dt : GDetailedTrace Sig} {j l : Nat} {f : GFact Sig}
    (h : dt.premise? j l = some f) : j < dt.length :=
  (premise?_eq_some.mp h).1

theorem lt_length_of_conclusion? {dt : GDetailedTrace Sig} {i k : Nat} {f : GFact Sig}
    (h : dt.conclusion? i k = some f) : i < dt.length :=
  (conclusion?_eq_some.mp h).1

/-- The premise positions of a trace extended by a step: those of the trace, and those of the
new step. -/
theorem premise?_append_singleton {dt : GDetailedTrace Sig} {st : GStep Sig} {j l : Nat}
    {f : GFact Sig} :
    (dt ++ [st]).premise? j l = some f ↔
      dt.premise? j l = some f ∨ (j = dt.length ∧ st.premise? l = some f) := by
  unfold premise?
  rcases Nat.lt_trichotomy j dt.length with hj | rfl | hj
  · simp [List.getElem?_append_left hj, Nat.ne_of_lt hj]
  · simp
  · have h1 : dt[j]? = none := List.getElem?_eq_none (by omega)
    have h2 : (dt ++ [st])[j]? = none := List.getElem?_eq_none (by simp; omega)
    simp [h1, h2, Nat.ne_of_gt hj]

/-- The conclusion positions of a trace extended by a step: those of the trace, and those of the
new step. -/
theorem conclusion?_append_singleton {dt : GDetailedTrace Sig} {st : GStep Sig} {i k : Nat}
    {f : GFact Sig} :
    (dt ++ [st]).conclusion? i k = some f ↔
      dt.conclusion? i k = some f ∨ (i = dt.length ∧ st.conclusion? k = some f) := by
  unfold conclusion?
  rcases Nat.lt_trichotomy i dt.length with hi | rfl | hi
  · simp [List.getElem?_append_left hi, Nat.ne_of_lt hi]
  · simp
  · have h1 : dt[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : (dt ++ [st])[i]? = none := List.getElem?_eq_none (by simp; omega)
    simp [h1, h2, Nat.ne_of_gt hi]

end GDetailedTrace

-- ============================================================================
-- Provider assignments
-- ============================================================================

/-- **A provider assignment** of the trace `dt`: `π j l = some (i, k)` says that conclusion `k`
of the step at `i` supplies premise `l` of the step at `j`.  Every premise has a provider, a
conclusion of an earlier step with the same fact; a linear conclusion supplies at most one premise
(Tamarin's DG3), a persistent one any number.  Outside the premise positions `π` is arbitrary. -/
structure Providers (dt : GDetailedTrace Sig) (π : Nat → Nat → Option (Nat × Nat)) : Prop where
  /-- Every premise, linear or persistent, has a provider: a conclusion of an earlier step, with
  the same fact. -/
  supplies : ∀ {j l f}, dt.premise? j l = some f →
    ∃ i k, π j l = some (i, k) ∧ i < j ∧ dt.conclusion? i k = some f
  /-- Two linear premises with one provider are one premise. -/
  injective : ∀ {j l f j' l' f'}, dt.premise? j l = some f → f.isPersistent = false →
    dt.premise? j' l' = some f' → f'.isPersistent = false → π j l = π j' l' → j = j' ∧ l = l'

namespace Providers

variable {dt : GDetailedTrace Sig} {π : Nat → Nat → Option (Nat × Nat)}

/-- What a provider supplies: the premise's fact, from an earlier step. -/
theorem supplied (hπ : Providers dt π) {i k j l : Nat} {f : GFact Sig}
    (hp : dt.premise? j l = some f) (h : π j l = some (i, k)) :
    i < j ∧ dt.conclusion? i k = some f := by
  obtain ⟨i', k', h', hlt, hc⟩ := hπ.supplies hp
  rw [h] at h'
  cases h'
  exact ⟨hlt, hc⟩

/-- **A premise has one provider** (Tamarin's DG2₁, for every premise): two conclusions that
supply one premise are one conclusion of one step, since `π` is a function. -/
theorem provider_unique {i k i' k' j l : Nat} (h : π j l = some (i, k))
    (h' : π j l = some (i', k')) : i = i' ∧ k = k' := by
  rw [h] at h'
  cases h'
  exact ⟨rfl, rfl⟩

/-- **A linear conclusion supplies at most one premise** (Tamarin's DG3): two premises that
conclusion `k` of the step at `i` supplies, where that conclusion is a linear fact, are one
premise of one step. -/
theorem linear_supplies_one (hπ : Providers dt π) {i k j l j' l' : Nat} {f g g' : GFact Sig}
    (hc : dt.conclusion? i k = some f) (hlin : f.isPersistent = false)
    (hp : dt.premise? j l = some g) (hp' : dt.premise? j' l' = some g')
    (h : π j l = some (i, k)) (h' : π j' l' = some (i, k)) : j = j' ∧ l = l' := by
  have hg : g = f := by
    have := (hπ.supplied hp h).2
    rw [hc] at this
    cases this
    rfl
  have hg' : g' = f := by
    have := (hπ.supplied hp' h').2
    rw [hc] at this
    cases this
    rfl
  subst hg hg'
  exact hπ.injective hp hlin hp' hlin (h.trans h'.symm)

end Providers

-- ============================================================================
-- Pairing a sub-multiset with the list it is drawn from
-- ============================================================================

/-- **Pairing.**  If the elements of `ps` that satisfy `p` form a sub-multiset of the images of
`avail` under `fact`, each of them can be paired with an element of `avail` of that image, no
element twice.  `g l` is the partner of `ps[l]`, and `rest` what is left of `avail`. -/
theorem exists_pairing {α β : Type*} [DecidableEq α] (fact : α → β) (p : β → Prop)
    [DecidablePred p] :
    ∀ (ps : List β) (avail : List α), avail.Nodup →
      Multiset.filter p (ps : Multiset β) ≤ ((avail.map fact : List β) : Multiset β) →
      ∃ (g : Nat → Option α) (rest : List α),
        (∀ l x, ps[l]? = some x → p x → (g l).isSome) ∧
        (∀ l a, g l = some a → ps[l]? = some (fact a) ∧ p (fact a) ∧ a ∈ avail ∧ a ∉ rest) ∧
        (∀ l l' a, g l = some a → g l' = some a → l = l') ∧
        rest.Nodup ∧ (∀ a ∈ rest, a ∈ avail) ∧
        ((rest.map fact : List β) : Multiset β) + Multiset.filter p (ps : Multiset β) =
          ((avail.map fact : List β) : Multiset β)
  | [], avail, hnd, _ =>
      ⟨fun _ => none, avail, by simp, by simp, by simp, hnd, fun _ h => h, by simp⟩
  | x :: ps, avail, hnd, hle => by
      by_cases hx : p x
      · -- `x` takes an element `a` of `avail` with `fact a = x`; the rest pair up in what is left
        have hxm : x ∈ avail.map fact := by
          have hmem : x ∈ Multiset.filter p ((x :: ps : List β) : Multiset β) := by
            simp [hx]
          exact Multiset.mem_coe.mp (Multiset.mem_of_le hle hmem)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hxm
        have hna : a ∉ avail.erase a := hnd.not_mem_erase
        have hle' : Multiset.filter p (ps : Multiset β) ≤
            (((avail.erase a).map fact : List β) : Multiset β) := by
          have h1 : (((avail.map fact) : List β) : Multiset β) =
              fact a ::ₘ (((avail.erase a).map fact : List β) : Multiset β) := by
            rw [Multiset.coe_eq_coe.mpr ((List.perm_cons_erase ha).map fact)]
            simp
          have h2 : Multiset.filter p ((fact a :: ps : List β) : Multiset β) =
              fact a ::ₘ Multiset.filter p (ps : Multiset β) := by
            rw [← Multiset.cons_coe, Multiset.filter_cons_of_pos _ hx]
          rw [h1, h2] at hle
          exact (Multiset.cons_le_cons_iff _).mp hle
        obtain ⟨g, rest, h1, h2, h3, h4, h5, h6⟩ :=
          exists_pairing fact p ps (avail.erase a) (hnd.erase a) hle'
        refine ⟨fun l => match l with | 0 => some a | l + 1 => g l, rest, ?_, ?_, ?_, h4,
          fun b hb => List.mem_of_mem_erase (h5 b hb), ?_⟩
        · rintro (_ | l) y hy hpy
          · rfl
          · exact h1 l y hy hpy
        · rintro (_ | l) b hb
          · cases hb
            exact ⟨rfl, hx, ha, fun hr => hna (h5 _ hr)⟩
          · obtain ⟨hps, hpb, hbm, hbr⟩ := h2 l b hb
            exact ⟨hps, hpb, List.mem_of_mem_erase hbm, hbr⟩
        · rintro (_ | l) (_ | l') b hb hb'
          · rfl
          · cases hb
            exact absurd (h2 l' _ hb').2.2.1 hna
          · cases hb'
            exact absurd (h2 l _ hb).2.2.1 hna
          · rw [h3 l l' b hb hb']
        · have h7 : (((avail.map fact) : List β) : Multiset β) =
              fact a ::ₘ (((avail.erase a).map fact : List β) : Multiset β) := by
            rw [Multiset.coe_eq_coe.mpr ((List.perm_cons_erase ha).map fact)]
            simp
          rw [h7, ← h6, ← Multiset.cons_coe, Multiset.filter_cons_of_pos _ hx,
            Multiset.add_cons]
      · -- `x` takes nothing
        have hle' : Multiset.filter p (ps : Multiset β) ≤
            ((avail.map fact : List β) : Multiset β) := by
          rwa [← Multiset.cons_coe, Multiset.filter_cons_of_neg _ hx] at hle
        obtain ⟨g, rest, h1, h2, h3, h4, h5, h6⟩ := exists_pairing fact p ps avail hnd hle'
        refine ⟨fun l => match l with | 0 => none | l + 1 => g l, rest, ?_, ?_, ?_, h4, h5, ?_⟩
        · rintro (_ | l) y hy hpy
          · cases hy
            exact absurd hpy hx
          · exact h1 l y hy hpy
        · rintro (_ | l) b hb
          · cases hb
          · exact h2 l b hb
        · rintro (_ | l) (_ | l') b hb hb'
          · rfl
          · cases hb
          · cases hb'
          · rw [h3 l l' b hb hb']
        · rwa [← Multiset.cons_coe, Multiset.filter_cons_of_neg _ hx]

-- ============================================================================
-- Every trace has a provider assignment
-- ============================================================================

/-- The linear facts of the list `cs`, each with its position `(j, k)`: the linear conclusions of
the step at `j`, when `cs` are its conclusions. -/
private def linearPositions (j : Nat) (cs : List (GFact Sig)) :
    List ((Nat × Nat) × GFact Sig) :=
  (cs.zipIdx.filter fun x => x.1.isPersistent = false).map fun x => ((j, x.2), x.1)

private theorem mem_linearPositions {j : Nat} {cs : List (GFact Sig)}
    {e : (Nat × Nat) × GFact Sig} :
    e ∈ linearPositions j cs → e.1.1 = j ∧ cs[e.1.2]? = some e.2 ∧ e.2.isPersistent = false := by
  intro he
  simp only [linearPositions, List.mem_map, List.mem_filter] at he
  obtain ⟨x, ⟨hx, hlin⟩, rfl⟩ := he
  exact ⟨rfl, List.mem_zipIdx_iff_getElem?.mp hx, by simpa using hlin⟩

private theorem nodup_linearPositions (j : Nat) (cs : List (GFact Sig)) :
    (linearPositions j cs).Nodup := by
  have hz : cs.zipIdx.Nodup := by
    apply List.Nodup.of_map Prod.snd
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  apply List.Nodup.map _ (hz.filter _)
  rintro ⟨f, k⟩ ⟨f', k'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨-, rfl⟩, rfl⟩ := h
  rfl

private theorem linearPositions_facts (j : Nat) (cs : List (GFact Sig)) :
    (((linearPositions j cs).map Prod.snd : List (GFact Sig)) : Multiset (GFact Sig)) =
      filterLinear (cs : Multiset (GFact Sig)) := by
  rw [filterLinear, Multiset.filter_coe]
  congr 1
  rw [linearPositions, List.map_map]
  have : (Prod.snd ∘ fun x : GFact Sig × Nat => ((j, x.2), x.1)) = Prod.fst := rfl
  rw [this]
  conv_rhs => rw [← List.zipIdx_map_fst 0 cs]
  rw [List.filter_map]
  rfl

/-- The invariant of the construction, after the steps `dt` that reach the state `s`: `π` is a
provider assignment of `dt`, and `avail` lists the linear conclusions that no premise has taken,
each with its fact.  Their facts are the linear part of `s`. -/
private structure ProvidersInv (dt : GDetailedTrace Sig) (s : GState Sig)
    (π : Nat → Nat → Option (Nat × Nat)) (avail : List ((Nat × Nat) × GFact Sig)) : Prop where
  providers : Providers dt π
  conc : ∀ e ∈ avail, dt.conclusion? e.1.1 e.1.2 = some e.2
  nodup : avail.Nodup
  linear : (((avail.map Prod.snd : List (GFact Sig))) : Multiset (GFact Sig)) = s.linear
  free : ∀ e ∈ avail, ∀ {j l f}, dt.premise? j l = some f → f.isPersistent = false →
    π j l ≠ some e.1

/-- Two entries of `avail` at one position are one entry: the position determines the fact. -/
private theorem ProvidersInv.eq_of_pos {dt : GDetailedTrace Sig} {s : GState Sig}
    {π : Nat → Nat → Option (Nat × Nat)} {avail : List ((Nat × Nat) × GFact Sig)}
    (hinv : ProvidersInv dt s π avail) {e e' : (Nat × Nat) × GFact Sig} (he : e ∈ avail)
    (he' : e' ∈ avail) (hpos : e.1 = e'.1) : e = e' := by
  have h := hinv.conc e he
  rw [hpos, hinv.conc e' he'] at h
  exact Prod.ext hpos (Option.some.inj h).symm

private theorem exists_providersInv {registry : GRuleRegistry Sig} [RegistryCarrier registry] :
    ∀ (dt : GDetailedTrace Sig) {s : GState Sig}, GSteps registry initialState dt s →
      ∃ π avail, ProvidersInv dt s π avail := by
  intro dt
  induction dt using List.reverseRecOn with
  | nil =>
      intro s h
      rw [h.nil_inv]
      refine ⟨fun _ _ => none, [], ⟨?_, ?_⟩, by simp, List.nodup_nil, by simp, by simp⟩
      · intro j l f hp
        simp [GDetailedTrace.premise?] at hp
      · intro j l f _ l' f' hp
        simp [GDetailedTrace.premise?] at hp
  | append_singleton tr ra ih =>
      intro s h
      obtain ⟨s', h1, h2⟩ := h.snoc_inv
      obtain ⟨π, avail, hinv⟩ := ih h1
      cases h2 with
      | mk _ frame hmem htheory hside hpers =>
      -- the step's premises and conclusions, in the rule's order
      let ps := ra.lawfulRule.rule.premises.map (·.evalT ra.theory ra.valuation)
      let cs := ra.lawfulRule.rule.conclusions.map (·.evalT ra.theory ra.valuation)
      have hps : ∀ l, ra.premise? l = ps[l]? := ra.premise?_eq
      have hcs : ∀ k, ra.conclusion? k = cs[k]? := ra.conclusion?_eq
      -- the linear premises take available linear conclusions, one each
      have hle : Multiset.filter (fun f : GFact Sig => f.isPersistent = false) (ps : Multiset _) ≤
          (((avail.map Prod.snd : List (GFact Sig))) : Multiset (GFact Sig)) := by
        rw [hinv.linear]
        exact Multiset.le_add_left _ _
      obtain ⟨g, rest, hg1, hg2, hg3, hrnd, hrsub, hrfacts⟩ :=
        exists_pairing Prod.snd (fun f : GFact Sig => f.isPersistent = false) ps avail
          hinv.nodup hle
      -- a persistent premise takes an earlier step that concluded its fact
      have hpp : ∀ l, ∃ x : Option (Nat × Nat), ∀ f, ra.premise? l = some f →
          f.isPersistent = true → ∃ i k, x = some (i, k) ∧ GDetailedTrace.conclusion? tr i k = some f := by
        intro l
        by_cases hex : ∃ f, ra.premise? l = some f ∧ f.isPersistent = true
        · obtain ⟨f, hf, hfp⟩ := hex
          have hfin : f ∈ (⟨frame.linear + filterLinear ra.premise, frame.persistent⟩ :
              GState Sig) := by
            refine Or.inr (hpers ?_)
            rw [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter]
            exact ⟨GStep.mem_premise_iff.mpr ⟨l, hf⟩, hfp⟩
          rcases h1.mem_origin hfin with h0 | ⟨i, hi, hc⟩
          · exact absurd h0 (not_mem_initialState f)
          · obtain ⟨k, hk⟩ := GStep.mem_conclusion_iff.mp hc
            refine ⟨some (i, k), fun f' hf' _ => ⟨i, k, rfl, ?_⟩⟩
            rw [hf] at hf'
            cases hf'
            exact GDetailedTrace.conclusion?_eq_some.mpr ⟨hi, hk⟩
        · exact ⟨none, fun f hf hfp => absurd ⟨f, hf, hfp⟩ hex⟩
      choose pp hpp using hpp
      -- the new assignment, and what it is at old and new premises
      let π' : Nat → Nat → Option (Nat × Nat) := fun j l =>
        if j = tr.length then ((g l).map (·.1)).or (pp l) else π j l
      have hπold : ∀ {j l}, j < tr.length → π' j l = π j l :=
        fun hj => by simp [π', Nat.ne_of_lt hj]
      have hπnew : ∀ l, π' tr.length l = ((g l).map (·.1)).or (pp l) := fun _ => by simp [π']
      clear_value π'
      -- a linear premise of the new step takes an available conclusion with its fact
      have hlinnew : ∀ {l f}, ra.premise? l = some f → f.isPersistent = false →
          ∃ a, g l = some a ∧ a.2 = f ∧ a ∈ avail ∧ a ∉ rest ∧ π' tr.length l = some a.1 := by
        intro l f hf hlin
        rw [hps] at hf
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hg1 l f hf hlin)
        obtain ⟨hpa, -, hma, hra⟩ := hg2 l a ha
        rw [hf] at hpa
        cases hpa
        exact ⟨a, ha, rfl, hma, hra, by rw [hπnew, ha]; rfl⟩
      -- what `g` assigns is a linear premise of the new step
      have hgval : ∀ {l a}, g l = some a →
          ra.premise? l = some a.2 ∧ a.2.isPersistent = false ∧ a ∈ avail ∧ a ∉ rest := by
        intro l a ha
        obtain ⟨hpa, hlin, hma, hra⟩ := hg2 l a ha
        exact ⟨(hps l).trans hpa, hlin, hma, hra⟩
      -- an available conclusion is an earlier step's
      have havail_lt : ∀ e ∈ avail, e.1.1 < tr.length :=
        fun e he => GDetailedTrace.lt_length_of_conclusion? (hinv.conc e he)
      -- a premise of the extended trace is an old premise, or one of the new step
      have hprem : ∀ {j l f}, GDetailedTrace.premise? (tr ++ [ra]) j l = some f →
          (GDetailedTrace.premise? tr j l = some f ∧ j < tr.length) ∨
            (j = tr.length ∧ ra.premise? l = some f) := by
        intro j l f hp
        rcases GDetailedTrace.premise?_append_singleton.mp hp with hp | hp
        · exact .inl ⟨hp, GDetailedTrace.lt_length_of_premise? hp⟩
        · exact .inr hp
      have hconc_lift : ∀ {i k f}, GDetailedTrace.conclusion? tr i k = some f →
          GDetailedTrace.conclusion? (tr ++ [ra]) i k = some f :=
        fun hc => GDetailedTrace.conclusion?_append_singleton.mpr (.inl hc)
      refine ⟨π', rest ++ linearPositions tr.length cs, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · -- supplies
        intro j l f hp
        rcases hprem hp with ⟨hp, hj⟩ | ⟨rfl, hq⟩
        · obtain ⟨i, k, hπ, hij, hc⟩ := hinv.providers.supplies hp
          exact ⟨i, k, (hπold hj).trans hπ, hij, hconc_lift hc⟩
        · cases hf : f.isPersistent
          · obtain ⟨a, -, rfl, hma, -, hπa⟩ := hlinnew hq hf
            exact ⟨a.1.1, a.1.2, hπa, havail_lt a hma, hconc_lift (hinv.conc a hma)⟩
          · obtain ⟨i, k, hx, hc⟩ := hpp l f hq hf
            have hgl : g l = none := by
              cases hgl : g l with
              | none => rfl
              | some a =>
                  obtain ⟨hpa, hlin, -⟩ := hgval hgl
                  rw [hq] at hpa
                  cases hpa
                  rw [hf] at hlin
                  cases hlin
            refine ⟨i, k, ?_, GDetailedTrace.lt_length_of_conclusion? hc, hconc_lift hc⟩
            rw [hπnew, hgl, hx]
            rfl
      · -- injective on linear premises
        intro j l f j' l' f' hp hlin hp' hlin' heq
        rcases hprem hp with ⟨hp, hj⟩ | ⟨rfl, hq⟩ <;>
          rcases hprem hp' with ⟨hp', hj'⟩ | ⟨rfl, hq'⟩
        · rw [hπold hj, hπold hj'] at heq
          exact hinv.providers.injective hp hlin hp' hlin' heq
        · obtain ⟨a, -, -, hma, -, hπa⟩ := hlinnew hq' hlin'
          rw [hπold hj, hπa] at heq
          exact absurd heq (hinv.free a hma hp hlin)
        · obtain ⟨a, -, -, hma, -, hπa⟩ := hlinnew hq hlin
          rw [hπold hj', hπa] at heq
          exact absurd heq.symm (hinv.free a hma hp' hlin')
        · obtain ⟨a, ha, -, hma, -, hπa⟩ := hlinnew hq hlin
          obtain ⟨a', ha', -, hma', -, hπa'⟩ := hlinnew hq' hlin'
          rw [hπa, hπa'] at heq
          have hpos : a.1 = a'.1 := Option.some.inj heq
          have haa : a = a' := hinv.eq_of_pos hma hma' hpos
          subst haa
          exact ⟨rfl, hg3 l l' a ha ha'⟩
      · -- the available conclusions are conclusions
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hconc_lift (hinv.conc e (hrsub e he))
        · obtain ⟨hj, hk, -⟩ := mem_linearPositions he
          refine GDetailedTrace.conclusion?_append_singleton.mpr (.inr ⟨hj, ?_⟩)
          rw [hcs]
          exact hk
      · -- no conclusion is available twice
        refine List.nodup_append.mpr ⟨hrnd, nodup_linearPositions _ _, ?_⟩
        intro e he e' he' hee
        subst hee
        have := havail_lt e (hrsub e he)
        rw [(mem_linearPositions he').1] at this
        exact Nat.lt_irrefl _ this
      · -- their facts are the linear part of the state
        have hframe : (((rest.map Prod.snd : List (GFact Sig))) : Multiset (GFact Sig)) =
            frame.linear := by
          have h := hrfacts.trans hinv.linear
          have hfl : filterLinear ra.premise =
              Multiset.filter (fun f : GFact Sig => f.isPersistent = false) (ps : Multiset _) :=
            rfl
          rw [← hfl] at h
          exact Multiset.add_left_inj.mp h
        rw [List.map_append, ← Multiset.coe_add, hframe, linearPositions_facts]
        rfl
      · -- an available conclusion supplies no linear premise yet
        intro e he j l f hp hlin heq
        rcases List.mem_append.mp he with he | he
        · rcases hprem hp with ⟨hp, hj⟩ | ⟨rfl, hq⟩
          · rw [hπold hj] at heq
            exact hinv.free e (hrsub e he) hp hlin heq
          · obtain ⟨a, -, -, hma, hra, hπa⟩ := hlinnew hq hlin
            rw [hπa] at heq
            have hae : a = e := hinv.eq_of_pos hma (hrsub e he) (Option.some.inj heq)
            subst hae
            exact hra he
        · have hej := (mem_linearPositions he).1
          rcases hprem hp with ⟨hp, hj⟩ | ⟨rfl, hq⟩
          · rw [hπold hj] at heq
            obtain ⟨i, k, hπ, hij, -⟩ := hinv.providers.supplies hp
            rw [hπ] at heq
            have hi : i = e.1.1 := congrArg Prod.fst (Option.some.inj heq)
            omega
          · obtain ⟨a, -, -, hma, -, hπa⟩ := hlinnew hq hlin
            rw [hπa] at heq
            have := havail_lt a hma
            rw [Option.some.inj heq, hej] at this
            exact Nat.lt_irrefl _ this

/-- **Every trace has a provider assignment**: each premise of each step can be given an earlier
conclusion with its fact, so that no linear conclusion supplies two premises. -/
theorem providers_exist {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) : ∃ π, Providers dt π := by
  obtain ⟨s, hs⟩ := htr
  obtain ⟨π, _avail, hinv⟩ := exists_providersInv dt hs
  exact ⟨π, hinv.providers⟩

-- ============================================================================
-- Deciding a provider assignment on a concrete trace
-- ============================================================================

namespace GDetailedTrace

/-- The premise positions of a trace, each with its fact: `(j, l, f)` when premise `l` of the
step at `j` is `f`. -/
def premisePositions (dt : GDetailedTrace Sig) : List (Nat × Nat × GFact Sig) :=
  dt.zipIdx.flatMap fun x =>
    (x.1.lawfulRule.rule.premises.map (·.evalT x.1.theory x.1.valuation)).zipIdx.map
      fun y => (x.2, y.2, y.1)

theorem mem_premisePositions {dt : GDetailedTrace Sig} {x : Nat × Nat × GFact Sig} :
    x ∈ dt.premisePositions ↔ dt.premise? x.1 x.2.1 = some x.2.2 := by
  obtain ⟨j, l, f⟩ := x
  simp only [premisePositions, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    premise?, Option.bind_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨st, j'⟩, hst, ⟨f', l'⟩, hf, rfl, rfl, rfl⟩
    exact ⟨st, hst, by rw [GStep.premise?_eq]; exact hf⟩
  · rintro ⟨st, hst, hf⟩
    exact ⟨⟨st, j⟩, hst, ⟨f, l⟩, by rw [GStep.premise?_eq] at hf; exact hf, rfl, rfl, rfl⟩

end GDetailedTrace

/-- Decides `Providers dt π`: every premise position has a provider at an earlier step with its
fact, and no two linear premise positions have one provider. -/
def providersB (dt : GDetailedTrace Sig) (π : Nat → Nat → Option (Nat × Nat)) : Bool :=
  dt.premisePositions.all (fun x => (π x.1 x.2.1).any fun ik =>
      decide (ik.1 < x.1) && dt.conclusion? ik.1 ik.2 == some x.2.2) &&
    decide (((dt.premisePositions.filter fun x => x.2.2.isPersistent = false).map
      fun x => π x.1 x.2.1).Nodup)

theorem providers_of_providersB {dt : GDetailedTrace Sig} {π : Nat → Nat → Option (Nat × Nat)}
    (h : providersB dt π = true) : Providers dt π := by
  simp only [providersB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hall, hnd⟩ := h
  refine ⟨?_, ?_⟩
  · intro j l f hp
    have hx := hall (j, l, f) (GDetailedTrace.mem_premisePositions.mpr hp)
    cases hπ : π j l with
    | none => simp [hπ] at hx
    | some ik =>
        simp only [hπ, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
        exact ⟨ik.1, ik.2, rfl, hx.1, hx.2⟩
  · intro j l f j' l' f' hp hlin hp' hlin' heq
    have hm : (j, l, f) ∈ dt.premisePositions.filter fun x => x.2.2.isPersistent = false :=
      List.mem_filter.mpr ⟨GDetailedTrace.mem_premisePositions.mpr hp, by simpa using hlin⟩
    have hm' : (j', l', f') ∈ dt.premisePositions.filter fun x => x.2.2.isPersistent = false :=
      List.mem_filter.mpr ⟨GDetailedTrace.mem_premisePositions.mpr hp', by simpa using hlin'⟩
    have := List.inj_on_of_nodup_map hnd hm hm' heq
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1⟩

end Tamalean.Metatheory
