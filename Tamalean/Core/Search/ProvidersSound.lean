import Tamalean.Engine.Search.SolvedForm
import Tamalean.Core.Normalized.WitnessSound
import Tamalean.Core.Normalized.Providers

/-!
# The construction's providers: the greedy choice succeeds where an assignment does

The construction names a provider for each premise of the trace it builds
(`SolvedForm.providersD`): the leaf's edges for the premises they go into (`fixed`), and for
every other premise, in the order of the trace, the first earlier conclusion with its fact that
no premise has taken and no edge names, or, for a persistent premise, the first one with its fact.
The kernel decides whether that is a provider assignment of the trace (`providersB`).

**It is, wherever some provider assignment of the trace names the edges' providers**
(`providersB_providersD`).  The premises of a step come after the conclusions they may take, and
a later premise may take whatever an earlier one may, so the greedy choice keeps an assignment
it can be completed to: given one, `π'`, that agrees with the choices so far, the next premise's
choice `c` is a conclusion `π'` gives a later premise at most, and the two can swap, `π'` giving
that one what it gave this one, which is earlier still than it (`Completes`, `completes_step`).
That the next premise has a choice at all is `π'` too: what `π'` gives it is free, since `π'`
gives it no premise before it, and no edge, a linear conclusion supplying one premise.

Where no assignment names the edges' providers the greedy choice may fail: an edge into a later
premise may take the only linear conclusion an earlier premise has.  That the leaf's edges are
so named is the construction's gap `ConstructionGaps.edgeProviders`.
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## The greedy choice, premise by premise -/

/-- **The greedy choice at the premise position `(j, l)` of fact `f`** (`providersD`), with the
conclusions of the trace `concs` and the leaf's edges `fixed`, from the conclusions taken so far
and the providers chosen so far. -/
def providerStep (concs : List ((Nat × Nat) × GFact Sig))
    (fixed : List ((Nat × Nat) × (Nat × Nat))) :
    List (Nat × Nat) × List ((Nat × Nat) × (Nat × Nat)) → Nat × Nat × GFact Sig →
      List (Nat × Nat) × List ((Nat × Nat) × (Nat × Nat))
  | (taken, out), (j, l, f) =>
      match fixed.find? (·.1 == (j, l)) with
      | some e => (e.2 :: taken, e :: out)
      | none =>
          match concs.find? fun ((i, k), g) => i < j && g == f &&
              (f.isPersistent || (!taken.contains (i, k) &&
                !(fixed.map (·.2)).contains (i, k))) with
          | some (p, _) => (if f.isPersistent then taken else p :: taken, ((j, l), p) :: out)
          | none => (taken, out)

/-- The conclusion positions of a witness's rule instances, each with its fact. -/
def concsD (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    List ((Nat × Nat) × GFact Sig) :=
  (instances registry w).zipIdx.flatMap fun ((r, ρ), i) =>
    (conclusionsOf registry.theory r ρ).zipIdx.map fun (f, k) => ((i, k), f)

/-- The premise positions of a witness's rule instances, each with its fact, in the order of the
trace. -/
def premsD (registry : GRuleRegistry Sig) (w : List (StepD Sig)) : List (Nat × Nat × GFact Sig) :=
  (instances registry w).zipIdx.flatMap fun ((r, ρ), j) =>
    (premisesOf registry.theory r ρ).zipIdx.map fun (f, l) => (j, l, f)

/-- **The greedy choice is a fold over the premise positions**, one `providerStep` each. -/
theorem providersD_eq (registry : GRuleRegistry Sig) (w : List (StepD Sig))
    (fixed : List ((Nat × Nat) × (Nat × Nat))) :
    providersD registry w fixed =
      ((premsD registry w).foldl (providerStep (concsD registry w) fixed) ([], [])).2 := by
  unfold providersD premsD
  simp only [List.foldl_flatMap, List.foldl_map]
  rfl

/-! ## The positions of a witness's trace -/

theorem premsD_eq (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    premsD registry w = (traceOfD registry w).premisePositions := by
  simp [premsD, GDetailedTrace.premisePositions, traceOfD, GRuleRegistry.traceOf,
    GRuleRegistry.stepOf, List.zipIdx_map, List.flatMap_map, premisesOf]

theorem mem_premsD {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {x : Nat × Nat × GFact Sig} :
    x ∈ premsD registry w ↔ (traceOfD registry w).premise? x.1 x.2.1 = some x.2.2 := by
  rw [premsD_eq]
  exact GDetailedTrace.mem_premisePositions

theorem concsD_eq (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    concsD registry w = (traceOfD registry w).zipIdx.flatMap fun x =>
      (x.1.lawfulRule.rule.conclusions.map (·.evalT x.1.theory x.1.valuation)).zipIdx.map
        fun y => ((x.2, y.2), y.1) := by
  simp [concsD, traceOfD, GRuleRegistry.traceOf, GRuleRegistry.stepOf, List.zipIdx_map,
    List.flatMap_map, conclusionsOf]

theorem mem_concsD {registry : GRuleRegistry Sig} {w : List (StepD Sig)} {i k : Nat}
    {f : GFact Sig} :
    ((i, k), f) ∈ concsD registry w ↔ (traceOfD registry w).conclusion? i k = some f := by
  rw [concsD_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?,
    GDetailedTrace.conclusion?, Option.bind_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨st, i'⟩, hst, ⟨f', k'⟩, hf, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨st, hst, by rw [GStep.conclusion?_eq]; exact hf⟩
  · rintro ⟨st, hst, hf⟩
    refine ⟨⟨st, i⟩, hst, ⟨f, k⟩, ?_, ⟨rfl, rfl⟩, rfl⟩
    rw [GStep.conclusion?_eq] at hf
    exact hf

theorem pairwise_snd_lt_zipIdx {α : Type} :
    ∀ (l : List α) (n : Nat), (l.zipIdx n).Pairwise fun a b => a.2 < b.2
  | [], _ => List.Pairwise.nil
  | a :: l, n => by
      rw [List.zipIdx_cons]
      refine List.Pairwise.cons (fun b hb => ?_) (pairwise_snd_lt_zipIdx l (n + 1))
      have := List.le_snd_of_mem_zipIdx hb
      simp only at this ⊢
      omega

/-- **The premise positions come in the order of the trace, each once.** -/
theorem pairwise_premsD (registry : GRuleRegistry Sig) (w : List (StepD Sig)) :
    (premsD registry w).Pairwise fun a b => a.1 ≤ b.1 ∧ (a.1, a.2.1) ≠ (b.1, b.2.1) := by
  unfold premsD
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (pairwise_snd_lt_zipIdx _ 0).imp fun h => ⟨Nat.le_refl _, ?_⟩
    simp only [ne_eq, Prod.mk.injEq, true_and]
    omega
  · refine (pairwise_snd_lt_zipIdx _ 0).imp fun h a ha b hb => ?_
    simp only [List.mem_map] at ha hb
    obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, rfl⟩ := hb
    simp only [ne_eq, Prod.mk.injEq, not_and]
    exact ⟨Nat.le_of_lt h, fun e => absurd e (Nat.ne_of_lt h)⟩

/-! ## The exchange argument -/

section Exchange

variable (prems : List (Nat × Nat × GFact Sig)) (concs : List ((Nat × Nat) × GFact Sig))
  (fixed : List ((Nat × Nat) × (Nat × Nat)))

/-- **A provider assignment of the positions**, as the trace's: every premise has an earlier
conclusion with its fact, two linear premises with one provider are one, and every edge of
`fixed` names its premise's provider. -/
structure Assigns (π : Nat → Nat → Option (Nat × Nat)) : Prop where
  supplies : ∀ q ∈ prems,
    ∃ i k, π q.1 q.2.1 = some (i, k) ∧ i < q.1 ∧ ((i, k), q.2.2) ∈ concs
  injective : ∀ q ∈ prems, ∀ q' ∈ prems, q.2.2.isPersistent = false →
    q'.2.2.isPersistent = false → π q.1 q.2.1 = π q'.1 q'.2.1 → (q.1, q.2.1) = (q'.1, q'.2.1)
  fixed : ∀ e ∈ fixed, π e.1.1 e.1.2 = some e.2

/-- The provider the choices `out` name for premise `l` of the step at `j`. -/
def lookup (out : List ((Nat × Nat) × (Nat × Nat))) (j l : Nat) : Option (Nat × Nat) :=
  (out.find? (·.1 == (j, l))).map (·.2)

/-- **The greedy choice, after the positions `pre`, can be completed**: to an assignment `π'`
that agrees with every choice made, and gives every conclusion taken to a premise of `pre`, and
every linear premise of `pre` a conclusion taken. -/
def Completes (pre : List (Nat × Nat × GFact Sig))
    (st : List (Nat × Nat) × List ((Nat × Nat) × (Nat × Nat))) : Prop :=
  ∃ π', Assigns prems concs fixed π' ∧
    (∀ q ∈ pre, lookup st.2 q.1 q.2.1 = π' q.1 q.2.1) ∧
    (∀ c ∈ st.1, ∃ q ∈ pre, π' q.1 q.2.1 = some c) ∧
    (∀ q ∈ pre, q.2.2.isPersistent = false → ∃ c ∈ st.1, π' q.1 q.2.1 = some c)

variable {prems concs fixed}

theorem lookup_cons_of_ne {e : (Nat × Nat) × (Nat × Nat)}
    {out : List ((Nat × Nat) × (Nat × Nat))} {j l : Nat} (h : e.1 ≠ (j, l)) :
    lookup (e :: out) j l = lookup out j l := by
  simp [lookup, h]

theorem lookup_cons_self {e : (Nat × Nat) × (Nat × Nat)}
    {out : List ((Nat × Nat) × (Nat × Nat))} :
    lookup (e :: out) e.1.1 e.1.2 = some e.2 := by
  simp [lookup]

/-- The transposition of `a` and `b`. -/
def swapPair (a b : Nat × Nat) (x : Nat × Nat) : Nat × Nat :=
  if x = a then b else if x = b then a else x

theorem swapPair_injective (a b : Nat × Nat) : Function.Injective (swapPair a b) := by
  intro x y h
  unfold swapPair at h
  split_ifs at h <;> subst_vars <;> first | rfl | contradiction

theorem swapPair_left (a b : Nat × Nat) : swapPair a b a = b := by simp [swapPair]

theorem swapPair_right (a b : Nat × Nat) : swapPair a b b = a := by
  unfold swapPair; split_ifs with h <;> simp_all

theorem swapPair_of_ne {a b x : Nat × Nat} (ha : x ≠ a) (hb : x ≠ b) : swapPair a b x = x := by
  simp [swapPair, ha, hb]

/-- **One more choice keeps the greedy choice completable**, at the next premise position `p`,
with `pre` before it and `rest` after it: a position after `p` is at its step or later, and no two
positions are one. -/
theorem completes_step
    (hconc : ∀ {c f f'}, (c, f) ∈ concs → (c, f') ∈ concs → f = f')
    (hkey : ∀ q ∈ prems, ∀ q' ∈ prems, (q.1, q.2.1) = (q'.1, q'.2.1) → q = q')
    (hfixed : ∀ e ∈ fixed, ∃ q ∈ prems, (q.1, q.2.1) = e.1)
    {pre rest : List (Nat × Nat × GFact Sig)} {p : Nat × Nat × GFact Sig}
    (hsplit : prems = pre ++ p :: rest)
    (hpre : ∀ q ∈ pre, (q.1, q.2.1) ≠ (p.1, p.2.1))
    (hrest : ∀ q ∈ rest, p.1 ≤ q.1)
    {st : List (Nat × Nat) × List ((Nat × Nat) × (Nat × Nat))}
    (h : Completes prems concs fixed pre st) :
    Completes prems concs fixed (pre ++ [p]) (providerStep concs fixed st p) := by
  obtain ⟨π', hA, hlook, htaken, hlin⟩ := h
  obtain ⟨taken, out⟩ := st
  obtain ⟨j, l, f⟩ := p
  simp only at hpre hrest hlook htaken hlin
  have hp : (j, l, f) ∈ prems := by rw [hsplit]; simp
  have hmem_pre : ∀ q ∈ pre, q ∈ prems := fun q hq => by rw [hsplit]; simp [hq]
  -- the conclusion `π'` gives a premise has its fact
  have hfact : ∀ q ∈ prems, ∀ c, π' q.1 q.2.1 = some c → (c, q.2.2) ∈ concs := by
    intro q hq c hc
    obtain ⟨i, k, hik, -, hm⟩ := hA.supplies q hq
    rw [hc] at hik
    cases hik
    exact hm
  -- a premise at `p`'s position is `p`
  have hatp : ∀ q ∈ prems, (q.1, q.2.1) = (j, l) → q = (j, l, f) := fun q hq hqp =>
    hkey q hq _ hp hqp
  dsimp only [providerStep]
  cases hfx : fixed.find? (·.1 == (j, l)) with
  | some e =>
      -- an edge into `p`: its provider, which `π'` names
      have he := List.mem_of_find?_eq_some hfx
      have hek : e.1 = (j, l) := by simpa using List.find?_some hfx
      have hπe : π' j l = some e.2 := by
        have := hA.fixed e he
        rw [hek] at this
        exact this
      refine ⟨π', hA, fun q hq => ?_, fun c hc => ?_, fun q hq hql => ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · rw [lookup_cons_of_ne (by rw [hek]; exact (hpre q hq).symm)]
          exact hlook q hq
        · simp only [List.mem_singleton] at hq
          subst hq
          have := lookup_cons_self (e := e) (out := out)
          rw [hek] at this
          rw [this, hπe]
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨(j, l, f), by simp, hπe⟩
        · obtain ⟨q, hq, hqc⟩ := htaken c hc
          exact ⟨q, List.mem_append_left _ hq, hqc⟩
      · rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨c, hc, hqc⟩ := hlin q hq hql
          exact ⟨c, List.mem_cons_of_mem _ hc, hqc⟩
        · simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨e.2, List.mem_cons_self, hπe⟩
  | none =>
      have hnofix : ∀ e ∈ fixed, e.1 ≠ (j, l) := by
        intro e he hek
        have := List.find?_eq_none.mp hfx e he
        simp [hek] at this
      obtain ⟨i₀, k₀, hπp, hi₀, hc₀⟩ := hA.supplies _ hp
      simp only at hπp hi₀ hc₀
      -- a linear premise `π'` gives a conclusion of `p`'s fact
      have hlinq : f.isPersistent = false → ∀ q ∈ prems, ∀ c, π' q.1 q.2.1 = some c →
          (c, f) ∈ concs → q.2.2 = f := fun _ q hq c hqc hcf => hconc (hfact q hq c hqc) hcf
      -- `π'` gives `(i₀, k₀)` to `p` alone among the premises, where `p` is linear
      have honly : f.isPersistent = false → ∀ q ∈ prems, π' q.1 q.2.1 = some (i₀, k₀) →
          (q.1, q.2.1) = (j, l) := by
        intro hfl q hq hqc
        have hqf := hlinq hfl q hq _ hqc hc₀
        exact hA.injective q hq _ hp (by rw [hqf]; exact hfl) hfl (by rw [hqc, hπp])
      -- what `π'` gives `p` is free: no premise of `pre` has it, nor an edge
      have hfree : f.isPersistent = false →
          (i₀, k₀) ∉ taken ∧ (i₀, k₀) ∉ fixed.map (·.2) := by
        intro hfl
        refine ⟨fun ht => ?_, fun hr => ?_⟩
        · obtain ⟨q, hq, hqc⟩ := htaken _ ht
          exact hpre q hq (honly hfl q (hmem_pre q hq) hqc)
        · obtain ⟨e, he, hee⟩ := List.mem_map.mp hr
          obtain ⟨q, hq, hqe⟩ := hfixed e he
          have hπq : π' q.1 q.2.1 = some (i₀, k₀) := by
            have := hA.fixed e he
            rw [← hqe, hee] at this
            exact this
          exact hnofix e he (by rw [← hqe, honly hfl q hq hπq])
      cases hfd : concs.find? (fun ((i, k), g) => i < j && g == f &&
          (f.isPersistent || (!taken.contains (i, k) &&
            !(fixed.map (·.2)).contains (i, k)))) with
      | none =>
          -- impossible: what `π'` gives `p` is a candidate
          exfalso
          refine List.find?_eq_none.mp hfd _ hc₀ ?_
          cases hfl : f.isPersistent
          · obtain ⟨h1, h2⟩ := hfree hfl
            simp [hi₀, h1, h2]
          · simp [hi₀]
      | some x =>
          obtain ⟨c, g⟩ := x
          have hcm : (c, g) ∈ concs := List.mem_of_find?_eq_some hfd
          have hcp := List.find?_some hfd
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
            Bool.not_eq_true'] at hcp
          obtain ⟨⟨hci, hgf⟩, hcfree⟩ := hcp
          subst hgf
          simp only
          cases hfl : g.isPersistent
          · -- a linear premise: `π'` with `c` and `(i₀, k₀)` swapped
            have hcf : c ∉ taken ∧ c ∉ fixed.map (·.2) := by
              rcases hcfree with h | ⟨h1, h2⟩
              · simp [hfl] at h
              · exact ⟨by simpa using h1, by simpa using h2⟩
            obtain ⟨hft, hfr⟩ := hfree hfl
            let τ := swapPair (i₀, k₀) c
            have hτ : ∀ x, x ≠ (i₀, k₀) → x ≠ c → τ x = x :=
              fun x h1 h2 => swapPair_of_ne h1 h2
            -- a premise of `pre` keeps what `π'` gives it
            have hkeep : ∀ q ∈ pre, (π' q.1 q.2.1).map τ = π' q.1 q.2.1 := by
              intro q hq
              cases hqc : π' q.1 q.2.1 with
              | none => rfl
              | some x =>
                  simp only [Option.map_some, Option.some.injEq]
                  refine hτ x (fun hx => ?_) (fun hx => ?_)
                  · subst hx
                    exact hpre q hq (honly hfl q (hmem_pre q hq) hqc)
                  · rw [hx] at hqc
                    have hqf := hlinq hfl q (hmem_pre q hq) c hqc hcm
                    obtain ⟨c', hc', hqc'⟩ := hlin q hq (by rw [hqf]; exact hfl)
                    rw [hqc] at hqc'
                    cases hqc'
                    exact hcf.1 hc'
            refine ⟨fun a b => (π' a b).map τ,
              ⟨fun q hq => ?_, fun q hq q' hq' hql hql' hqq => ?_, fun e he => ?_⟩,
              fun q hq => ?_, fun c' hc' => ?_, fun q hq hql => ?_⟩
            · -- every premise has a provider
              obtain ⟨i, k, hik, hlt, hm⟩ := hA.supplies q hq
              simp only [hik, Option.map_some, Option.some.injEq]
              by_cases h1 : (i, k) = (i₀, k₀)
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
                have hqp := hatp q hq (honly hfl q hq hik)
                subst hqp
                exact ⟨c.1, c.2, by simp [τ, swapPair_left], hci, hcm⟩
              · by_cases h2 : (i, k) = c
                · subst h2
                  refine ⟨i₀, k₀, by simp [τ, swapPair_right], ?_, ?_⟩
                  · -- the premise is after `p`
                    have hqf := hlinq hfl q hq _ hik hcm
                    rw [hsplit] at hq
                    rcases List.mem_append.mp hq with hq | hq
                    · exfalso
                      obtain ⟨c', hc', hqc'⟩ := hlin q hq (by rw [hqf]; exact hfl)
                      rw [hik] at hqc'
                      cases hqc'
                      exact hcf.1 hc'
                    · rcases List.mem_cons.mp hq with rfl | hq
                      · exact hi₀
                      · exact Nat.lt_of_lt_of_le hi₀ (hrest q hq)
                  · rw [hlinq hfl q hq _ hik hcm]
                    exact hc₀
                · exact ⟨i, k, by rw [hτ _ h1 h2], hlt, hm⟩
            · -- two linear premises with one provider are one
              exact hA.injective q hq q' hq' hql hql'
                (Option.map_injective (swapPair_injective _ _) hqq)
            · -- the edges keep their providers: neither conclusion swapped is an edge's
              rw [hA.fixed e he]
              simp only [Option.map_some, Option.some.injEq]
              refine hτ _ (fun hx => hfr (List.mem_map.mpr ⟨e, he, hx⟩))
                (fun hx => hcf.2 (List.mem_map.mpr ⟨e, he, hx⟩))
            · beta_reduce
              rcases List.mem_append.mp hq with hq | hq
              · rw [lookup_cons_of_ne (Ne.symm (hpre q hq)), hlook q hq, hkeep q hq]
              · simp only [List.mem_singleton] at hq
                subst hq
                rw [lookup_cons_self, hπp]
                simp [τ, swapPair_left]
            · beta_reduce
              rcases List.mem_cons.mp hc' with rfl | hc'
              · exact ⟨(j, l, g), by simp, by rw [hπp]; simp [τ, swapPair_left]⟩
              · obtain ⟨q, hq, hqc⟩ := htaken c' hc'
                exact ⟨q, List.mem_append_left _ hq, by rw [hkeep q hq, hqc]⟩
            · beta_reduce
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨c', hc', hqc'⟩ := hlin q hq hql
                exact ⟨c', List.mem_cons_of_mem _ hc', by rw [hkeep q hq, hqc']⟩
              · simp only [List.mem_singleton] at hq
                subst hq
                exact ⟨c, List.mem_cons_self, by rw [hπp]; simp [τ, swapPair_left]⟩
          · -- a persistent premise: `π'` with `c` for `p`
            refine ⟨fun a b => if (a, b) = (j, l) then some c else π' a b,
              ⟨fun q hq => ?_, fun q hq q' hq' hql hql' hqq => ?_, fun e he => ?_⟩,
              fun q hq => ?_, fun c' hc' => ?_, fun q hq hql => ?_⟩
            · by_cases hqp : (q.1, q.2.1) = (j, l)
              · have := hatp q hq hqp
                subst this
                exact ⟨c.1, c.2, by simp, hci, hcm⟩
              · simp only [hqp, ite_false]
                exact hA.supplies q hq
            · have h1 : (q.1, q.2.1) ≠ (j, l) := fun h => by
                rw [hatp q hq h] at hql; simp [hfl] at hql
              have h2 : (q'.1, q'.2.1) ≠ (j, l) := fun h => by
                rw [hatp q' hq' h] at hql'; simp [hfl] at hql'
              simp only [h1, h2, ite_false] at hqq
              exact hA.injective q hq q' hq' hql hql' hqq
            · simp only [show (e.1.1, e.1.2) ≠ (j, l) from hnofix e he, ite_false]
              exact hA.fixed e he
            · beta_reduce
              rcases List.mem_append.mp hq with hq | hq
              · rw [lookup_cons_of_ne (Ne.symm (hpre q hq)), hlook q hq]
                simp [hpre q hq]
              · simp only [List.mem_singleton] at hq
                subst hq
                rw [lookup_cons_self]
                simp
            · beta_reduce
              obtain ⟨q, hq, hqc⟩ := htaken c' hc'
              exact ⟨q, List.mem_append_left _ hq, by simp [hpre q hq, hqc]⟩
            · beta_reduce
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨c', hc', hqc'⟩ := hlin q hq hql
                exact ⟨c', hc', by simp [hpre q hq, hqc']⟩
              · simp only [List.mem_singleton] at hq
                subst hq
                simp [hfl] at hql

/-- **The greedy choice can be completed after every prefix of the positions**, from an
assignment `π₀`: the positions in the order of the trace, each once. -/
theorem completes_foldl
    (hconc : ∀ {c f f'}, (c, f) ∈ concs → (c, f') ∈ concs → f = f')
    (hkey : ∀ q ∈ prems, ∀ q' ∈ prems, (q.1, q.2.1) = (q'.1, q'.2.1) → q = q')
    (hfixed : ∀ e ∈ fixed, ∃ q ∈ prems, (q.1, q.2.1) = e.1)
    (hpw : prems.Pairwise fun a b => a.1 ≤ b.1 ∧ (a.1, a.2.1) ≠ (b.1, b.2.1))
    {π₀ : Nat → Nat → Option (Nat × Nat)} (h₀ : Assigns prems concs fixed π₀) :
    ∀ pre rest, prems = pre ++ rest →
      Completes prems concs fixed pre (pre.foldl (providerStep concs fixed) ([], [])) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => intro _ _; exact ⟨π₀, h₀, by simp, by simp, by simp⟩
  | append_singleton pre p ih =>
      intro rest hsplit
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hs : prems = pre ++ p :: rest := by rw [hsplit]; simp
      have hpw' := hs ▸ hpw
      rw [List.pairwise_append] at hpw'
      obtain ⟨-, hpw2, hcross⟩ := hpw'
      rw [List.pairwise_cons] at hpw2
      exact completes_step hconc hkey hfixed hs
        (fun q hq => (hcross q hq p List.mem_cons_self).2)
        (fun q hq => (hpw2.1 q hq).1) (ih (p :: rest) hs)

end Exchange

/-! ## The construction's providers -/

/-- **The construction's providers are a provider assignment of the witness's trace**
(`providersB`), and name the provider of every edge of `fixed`, where some provider assignment
`π₀` names them, each into a premise of the trace: the greedy choice can be completed after
every premise (`completes_foldl`), so at the end it agrees with an assignment that names them. -/
theorem providersD_sound {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {fixed : List ((Nat × Nat) × (Nat × Nat))} {π₀ : Nat → Nat → Option (Nat × Nat)}
    (hπ₀ : Providers (traceOfD registry w) π₀)
    (hfix : ∀ e ∈ fixed, π₀ e.1.1 e.1.2 = some e.2 ∧
      ∃ f, (traceOfD registry w).premise? e.1.1 e.1.2 = some f) :
    providersB (traceOfD registry w) (lookup (providersD registry w fixed)) = true ∧
      ∀ e ∈ fixed, lookup (providersD registry w fixed) e.1.1 e.1.2 = some e.2 := by
  have hconc :
      ∀ {c f f'}, (c, f) ∈ concsD registry w → (c, f') ∈ concsD registry w → f = f' := by
    intro c f f' h h'
    obtain ⟨i, k⟩ := c
    have := (mem_concsD.mp h).symm.trans (mem_concsD.mp h')
    exact Option.some.inj this
  have hkey : ∀ q ∈ premsD registry w, ∀ q' ∈ premsD registry w,
      (q.1, q.2.1) = (q'.1, q'.2.1) → q = q' := by
    intro q hq q' hq' hk
    obtain ⟨j, l, f⟩ := q
    obtain ⟨j', l', f'⟩ := q'
    simp only [Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have h1 := mem_premsD.mp hq
    have h2 := mem_premsD.mp hq'
    simp only at h1 h2
    rw [h1, Option.some.injEq] at h2
    rw [h2]
  have hA : Assigns (premsD registry w) (concsD registry w) fixed π₀ := by
    refine ⟨fun q hq => ?_, fun q hq q' hq' hql hql' hqq => ?_, fun e he => (hfix e he).1⟩
    · obtain ⟨i, k, hik, hlt, hc⟩ := hπ₀.supplies (mem_premsD.mp hq)
      exact ⟨i, k, hik, hlt, mem_concsD.mpr hc⟩
    · obtain ⟨h1, h2⟩ := hπ₀.injective (mem_premsD.mp hq) hql (mem_premsD.mp hq') hql' hqq
      rw [h1, h2]
  have hfixed : ∀ e ∈ fixed, ∃ q ∈ premsD registry w, (q.1, q.2.1) = e.1 := by
    intro e he
    obtain ⟨f, hf⟩ := (hfix e he).2
    exact ⟨(e.1.1, e.1.2, f), mem_premsD.mpr hf, rfl⟩
  obtain ⟨π', hA', hlook, -, -⟩ :=
    completes_foldl hconc hkey hfixed (pairwise_premsD registry w) hA (premsD registry w) []
      (by simp)
  rw [← providersD_eq] at hlook
  have hnodup : (premsD registry w).Nodup :=
    (pairwise_premsD registry w).imp fun h e => h.2 (by rw [e])
  refine ⟨?_, fun e he => ?_⟩
  swap
  · obtain ⟨q, hq, hqe⟩ := hfixed e he
    rw [← hA'.fixed e he, ← hqe]
    exact hlook q hq
  simp only [providersB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  rw [← premsD_eq]
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨i, k, hik, hlt, hc⟩ := hA'.supplies q hq
    rw [hlook q hq, hik]
    simp [hlt, (mem_concsD.mp hc)]
  · refine List.Nodup.map_on (fun q hq q' hq' hqq => ?_) (hnodup.filter _)
    simp only [List.mem_filter, decide_eq_true_eq] at hq hq'
    rw [hlook q hq.1, hlook q' hq'.1] at hqq
    exact hkey q hq.1 q' hq'.1 (hA'.injective q hq.1 q' hq'.1 hq.2 hq'.2 hqq)

/-- **The construction's providers are a provider assignment of the witness's trace**
(`providersB`), where some provider assignment `π₀` names the provider of every edge of `fixed`,
each into a premise of the trace (`providersD_sound`). -/
theorem providersB_providersD {registry : GRuleRegistry Sig} {w : List (StepD Sig)}
    {fixed : List ((Nat × Nat) × (Nat × Nat))} {π₀ : Nat → Nat → Option (Nat × Nat)}
    (hπ₀ : Providers (traceOfD registry w) π₀)
    (hfix : ∀ e ∈ fixed, π₀ e.1.1 e.1.2 = some e.2 ∧
      ∃ f, (traceOfD registry w).premise? e.1.1 e.1.2 = some f) :
    providersB (traceOfD registry w) (lookup (providersD registry w fixed)) = true :=
  (providersD_sound hπ₀ hfix).1

end Tamalean.Core.Refutation.SolvedForm
