module

public import Tamalean.Metatheory.Normalized.Providers
public import Tamalean.Metatheory.Normalized.WitnessSound

/-!
# A witness with a provider assignment replays

Every trace has a provider assignment (`providers_exist`, `Providers.lean`).  This file proves a
converse on witnesses: a witness whose steps are all of rules of the registry, whose side
conditions hold, and whose trace has a provider assignment, replays over list states
(`replayD_isSome_of_providers`).  So a construction that names, for every premise of every step,
an earlier conclusion of its fact, one linear conclusion for each linear premise, gets a trace
that the witness check's replay accepts.

The proof counts, fact by fact.  After the first `n` steps, a linear fact is in the state as often
as the steps before `n` conclude it, less as often as they take it (`Replayed`): every step fires
in a state that has its linear premises, since its linear premises and those of the steps before
it are, one to one, conclusions of the steps before it (`count_premises_le`); and a persistent
premise is a conclusion of an earlier step, which the state keeps.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Witness
open Tamalean.Engine Tamalean.Engine.Witness

open Tamalean.Metatheory

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Positions in a list -/

/-- The positions at which the list `L` has `a`. -/
def positionsOf {α : Type} [BEq α] (L : List α) (a : α) : List Nat :=
  (L.zipIdx.filter fun x => x.1 == a).map (·.2)

theorem mem_positionsOf {α : Type} [BEq α] [LawfulBEq α] {L : List α} {a : α} {l : Nat} :
    l ∈ positionsOf L a ↔ L[l]? = some a := by
  simp only [positionsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x, l'⟩, ⟨hx, rfl⟩, rfl⟩
    exact List.mem_zipIdx_iff_getElem?.mp hx
  · intro h
    exact ⟨(a, l), ⟨List.mem_zipIdx_iff_getElem?.mpr h, rfl⟩, rfl⟩

theorem nodup_positionsOf {α : Type} [BEq α] (L : List α) (a : α) :
    (positionsOf L a).Nodup := by
  have hz : (L.zipIdx.map (·.2)).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  refine List.Nodup.map_on ?_ ((List.Nodup.of_map _ hz).filter _)
  rintro ⟨x, l⟩ hx ⟨y, l'⟩ hy (rfl : l = l')
  rw [List.mem_filter, List.mem_zipIdx_iff_getElem?] at hx hy
  rw [hx.1] at hy
  cases hy.1
  rfl

theorem length_positionsOf {α : Type} [BEq α] (L : List α) (a : α) :
    (positionsOf L a).length = L.count a := by
  rw [positionsOf, List.length_map, List.count_eq_length_filter]
  conv_rhs => rw [← List.zipIdx_map_fst 0 L]
  rw [List.filter_map, List.length_map]
  rfl

/-- The positions `(j, l)`, for the indices `j` of `js`, at which the list `f j` has `a`. -/
def pairPositions {α : Type} [BEq α] (js : List Nat) (f : Nat → List α) (a : α) :
    List (Nat × Nat) :=
  js.flatMap fun j => (positionsOf (f j) a).map (j, ·)

theorem mem_pairPositions {α : Type} [BEq α] [LawfulBEq α] {js : List Nat} {f : Nat → List α}
    {a : α} {j l : Nat} : (j, l) ∈ pairPositions js f a ↔ j ∈ js ∧ (f j)[l]? = some a := by
  simp only [pairPositions, List.mem_flatMap, List.mem_map, mem_positionsOf, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', l', hl', rfl, rfl⟩
    exact ⟨hj', hl'⟩
  · rintro ⟨hj, hl⟩
    exact ⟨j, hj, l, hl, rfl, rfl⟩

theorem nodup_pairPositions {α : Type} [BEq α] {js : List Nat} (hjs : js.Nodup)
    (f : Nat → List α) (a : α) : (pairPositions js f a).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => ?_, ?_⟩
  · exact (nodup_positionsOf (f j) a).map fun _ _ h => (Prod.mk.inj h).2
  · refine hjs.imp fun {j j'} hne => ?_
    intro x hx hx'
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, h⟩ := List.mem_map.mp hx'
    exact hne (Prod.mk.inj h).1.symm

theorem length_pairPositions {α : Type} [BEq α] (js : List Nat) (f : Nat → List α) (a : α) :
    (pairPositions js f a).length = (js.flatMap f).count a := by
  rw [pairPositions, List.length_flatMap, List.count_flatMap]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp [length_positionsOf]

/-! ## The premises and conclusions of a list of rule instances -/

/-- The premises of the `j`-th of the rule instances `I`, normalized by `T`: none past the end. -/
@[expose] def premsAt (T : GTheory Sig) (I : List (GLawfulProtocolRule Sig × Sig.TermValuation))
    (j : Nat) : List (GFact Sig) :=
  match I[j]? with
  | some p => premisesOf T p.1 p.2
  | none => []

/-- The conclusions of the `j`-th of the rule instances `I`, normalized by `T`. -/
@[expose] def concsAt (T : GTheory Sig) (I : List (GLawfulProtocolRule Sig × Sig.TermValuation))
    (j : Nat) : List (GFact Sig) :=
  match I[j]? with
  | some p => conclusionsOf T p.1 p.2
  | none => []

theorem premise?_traceOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (I : List (GLawfulProtocolRule Sig × Sig.TermValuation)) (j l : Nat) :
    (registry.traceOf I).premise? j l = (premsAt registry.theory I j)[l]? := by
  simp only [GDetailedTrace.premise?, GRuleRegistry.traceOf, List.getElem?_map, premsAt]
  cases I[j]? <;> simp [GStep.premise?, GRuleRegistry.stepOf, premisesOf]

theorem conclusion?_traceOf (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (I : List (GLawfulProtocolRule Sig × Sig.TermValuation)) (i k : Nat) :
    (registry.traceOf I).conclusion? i k = (concsAt registry.theory I i)[k]? := by
  simp only [GDetailedTrace.conclusion?, GRuleRegistry.traceOf, List.getElem?_map, concsAt]
  cases I[i]? <;> simp [GStep.conclusion?, GRuleRegistry.stepOf, conclusionsOf]

/-- **The linear premises of the first `n + 1` steps take, one to one, linear conclusions of the
first `n`**: under a provider assignment, a linear fact is a premise of the first `n + 1` steps at
most as often as the first `n` conclude it. -/
theorem count_premises_le {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {I : List (GLawfulProtocolRule Sig × Sig.TermValuation)} {π : Nat → Nat → Option (Nat × Nat)}
    (hπ : Providers (registry.traceOf I) π) {a : GFact Sig} (ha : a.isPersistent = false)
    (n : Nat) :
    ((List.range (n + 1)).flatMap (premsAt registry.theory I)).count a ≤
      ((List.range n).flatMap (concsAt registry.theory I)).count a := by
  rw [← length_pairPositions, ← length_pairPositions]
  let g : Nat × Nat → Nat × Nat := fun p => (π p.1 p.2).getD (0, 0)
  -- the provider of a premise at such a position, which is a conclusion before `n` with its fact
  have hg : ∀ p ∈ pairPositions (List.range (n + 1)) (premsAt registry.theory I) a,
      π p.1 p.2 = some (g p) ∧
        g p ∈ pairPositions (List.range n) (concsAt registry.theory I) a := by
    rintro ⟨j, l⟩ hp
    obtain ⟨hj, hl⟩ := mem_pairPositions.mp hp
    rw [← premise?_traceOf] at hl
    obtain ⟨i, k, hπjl, hij, hc⟩ := hπ.supplies hl
    have hgp : g (j, l) = (i, k) := by simp [g, hπjl]
    rw [hgp]
    refine ⟨hπjl, mem_pairPositions.mpr ⟨?_, ?_⟩⟩
    · rw [List.mem_range] at hj ⊢
      omega
    · rwa [← conclusion?_traceOf]
  rw [← List.length_map (f := g)]
  refine List.Nodup.length_le_of_subset ?_ ?_
  · refine List.Nodup.map_on ?_ (nodup_pairPositions List.nodup_range _ _)
    rintro ⟨j, l⟩ hp ⟨j', l'⟩ hp' hgg
    have h1 := (hg _ hp).1
    have h2 := (hg _ hp').1
    rw [← hgg] at h2
    have hl := (mem_pairPositions.mp hp).2
    have hl' := (mem_pairPositions.mp hp').2
    rw [← premise?_traceOf] at hl hl'
    obtain ⟨rfl, rfl⟩ := hπ.injective hl ha hl' ha (h1.trans h2.symm)
    rfl
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact (hg p hp).2

/-! ## The replay -/

/-- The linear facts of the lists `f i` for `i < n`, in order. -/
def linearBefore (f : Nat → List (GFact Sig)) (n : Nat) : List (GFact Sig) :=
  (List.range n).flatMap fun i => linearOf (f i)

/-- **What a state reached by the first `n` steps holds**: every linear fact as often as those
steps conclude it less as often as they take it, and every persistent conclusion of theirs. -/
structure Replayed (T : GTheory Sig) (I : List (GLawfulProtocolRule Sig × Sig.TermValuation))
    (n : Nat) (s : StateD Sig) : Prop where
  linear : ∀ a : GFact Sig, a.isPersistent = false →
    s.linear.count a + (linearBefore (premsAt T I) n).count a =
      (linearBefore (concsAt T I) n).count a
  persistent : ∀ i < n, ∀ a ∈ concsAt T I i, a.isPersistent = true → a ∈ s.persistent

theorem count_linearOf {l : List (GFact Sig)} {a : GFact Sig} (ha : a.isPersistent = false) :
    (linearOf l).count a = l.count a :=
  List.count_filter (by simp [ha])

theorem count_linearBefore (f : Nat → List (GFact Sig)) (n : Nat) {a : GFact Sig}
    (ha : a.isPersistent = false) :
    (linearBefore f n).count a = ((List.range n).flatMap f).count a := by
  simp only [linearBefore, List.count_flatMap, Function.comp_def, count_linearOf ha]

theorem linearBefore_succ (f : Nat → List (GFact Sig)) (n : Nat) :
    linearBefore f (n + 1) = linearBefore f n ++ linearOf (f n) := by
  simp [linearBefore, List.range_succ, List.flatMap_append]

theorem count_eraseAll {α : Type} [DecidableEq α] (a : α) :
    ∀ (m l : List α), (eraseAll m l).count a = m.count a - l.count a
  | m, [] => by simp [eraseAll]
  | m, b :: l => by
      rw [eraseAll, count_eraseAll a (m.erase b) l, List.count_erase, List.count_cons]
      by_cases h : b = a
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · simp [h]

/-- The rule instances of a witness all of whose steps are of rules of the registry, position by
position. -/
theorem getElem?_instances_of_rules {registry : GRuleRegistry Sig} [RegistryCarrier registry] :
    ∀ {w : List (StepD Sig)}, (∀ st ∈ w, (registry.rules[st.rule]?).isSome = true) →
      ∀ n : Nat, (instances registry w)[n]? =
        w[n]?.bind fun (st : StepD Sig) => registry.rules[st.rule]?.map (·, st.valuation)
  | [], _, n => by simp [instances]
  | st :: w, h, n => by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h st List.mem_cons_self)
      have ih := getElem?_instances_of_rules (w := w) fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hcons : instances registry (st :: w) = (r, st.valuation) :: instances registry w := by
        simp [instances, hr]
      cases n with
      | zero => simp [hcons, hr]
      | succ n => rw [hcons, List.getElem?_cons_succ, ih n]; rfl

/-- **A witness with a provider assignment replays**: every step is of a rule of the registry, its
side conditions hold, and its trace has a provider assignment (`Providers`). -/
theorem replayD_isSome_of_providers {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {w : List (StepD Sig)}
    (hrules : ∀ st ∈ w, (registry.rules[st.rule]?).isSome = true)
    (hside : ∀ p ∈ instances registry w,
      p.1.rule.sideConditions.all (condB registry.theory p.2) = true)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers (traceOfD registry w) π) :
    (replayD registry w).isSome = true := by
  have hI := getElem?_instances_of_rules hrules
  -- from `n` steps on, the replay goes through, from a state the first `n` reach
  suffices H : ∀ m n s, n + m = w.length → Replayed registry.theory (instances registry w) n s →
      (replayFromD registry s (w.drop n)).isSome = true by
    exact H w.length 0 ⟨[], []⟩ (by omega) ⟨fun a _ => by simp [linearBefore],
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  intro m
  induction m with
  | zero =>
      intro n s hn _
      rw [List.drop_of_length_le (by omega)]
      rfl
  | succ m ih =>
      intro n s hn hs
      have hlt : n < w.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hrules _ (List.getElem_mem hlt))
      have hIn : (instances registry w)[n]? = some (r, w[n].valuation) := by
        simp only [hI n, List.getElem?_eq_getElem hlt, Option.bind_some, hr, Option.map_some]
      have hprem : premsAt registry.theory (instances registry w) n =
          premisesOf registry.theory r w[n].valuation := by
        simp [premsAt, hIn]
      have hconc : concsAt registry.theory (instances registry w) n =
          conclusionsOf registry.theory r w[n].valuation := by
        simp [concsAt, hIn]
      -- the step fires
      have hfires : firesB registry.theory s r w[n].valuation = true := by
        simp only [firesB, Bool.and_eq_true, List.all_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact List.all_eq_true.mp (hside _ (List.mem_of_getElem? hIn))
        · intro a ha
          obtain ⟨ha, hpers⟩ := List.mem_filter.mp ha
          obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp ha
          rw [← hprem, ← premise?_traceOf] at hl
          obtain ⟨i, k, -, hin, hc⟩ := hπ.supplies hl
          change (registry.traceOf (instances registry w)).conclusion? i k = some a at hc
          rw [conclusion?_traceOf] at hc
          exact List.contains_iff_mem.mpr (hs.persistent i hin a (List.mem_of_getElem? hc) hpers)
        · simp only [subMultisetB, List.all_eq_true, decide_eq_true_eq]
          intro a ha
          have hlin : a.isPersistent = false := by
            have := (List.mem_filter.mp ha).2
            simpa using this
          have hle := count_premises_le hπ hlin n
          have hs' := hs.linear a hlin
          rw [count_linearBefore _ _ hlin, count_linearBefore _ _ hlin] at hs'
          rw [List.range_succ, List.flatMap_append, List.count_append] at hle
          simp only [List.flatMap_singleton, hprem] at hle
          rw [count_linearOf hlin]
          omega
      have hfire : fireD registry.theory s r w[n].valuation = some
          ⟨eraseAll s.linear (linearOf (premisesOf registry.theory r w[n].valuation)) ++
            linearOf (conclusionsOf registry.theory r w[n].valuation),
           s.persistent ++ persistentOf (conclusionsOf registry.theory r w[n].valuation)⟩ := by
        simp [fireD, hfires]
      simp only [replayFromD, hr, hfire]
      refine ih (n + 1) _ (by omega) ⟨fun a hlin => ?_, fun i hi a ha hpers => ?_⟩
      · have hs' := hs.linear a hlin
        have hsub : (linearOf (premisesOf registry.theory r w[n].valuation)).count a ≤
            s.linear.count a := by
          simp only [firesB, Bool.and_eq_true, subMultisetB, List.all_eq_true,
            decide_eq_true_eq] at hfires
          by_cases hm : a ∈ linearOf (premisesOf registry.theory r w[n].valuation)
          · exact hfires.2 a hm
          · rw [List.count_eq_zero_of_not_mem hm]
            exact Nat.zero_le _
        rw [linearBefore_succ, linearBefore_succ, List.count_append, List.count_append,
          List.count_append, count_eraseAll, hprem, hconc]
        omega
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact List.mem_append_left _ (hs.persistent i hi a ha hpers)
        · rw [hconc] at ha
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha, by simpa using hpers⟩)

end Tamalean.Metatheory.Witness
