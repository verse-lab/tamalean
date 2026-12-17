module

public import Tamalean.Metatheory.Proof.Uniqueness.InjectiveSound
import Tamalean.Metatheory.Normalized.Origination
import Tamalean.Metatheory.Normalized.NodeSound
import Tamalean.Metatheory.Proof.Checker.NodeEqSound

/-!
# The monotonic positions of facts with injective instances: the proofs

The conclusions `f(t, …)` of an injective fact with one first argument are one chain in the order of
their steps: an alive one is the latest so far (`alive_latest`), and each new one either takes
`Fr t`, so that none came before, or takes the alive one as its premise.  So where every rule moves
an argument as `injectiveMonotoneB` says, the values of that argument along the chain do
(`injective_chain_mono`): equal, equal or a strict subterm, or a strict subterm of the next one, the
subterm read through argument-wise symbols, which keep it in the normal forms
(`argwiseSub_sound`).  For two premises `f(t, …)` this gives Tamarin's equations and orderings
(`injective_mono_premises`, `Simplify.hs:539-628`), and the reduction `injectiveMono` is sound by it
(`injectiveMono_extends`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Strict subterms -/

/-- **`a` is a strict subterm of `b`**: an argument of it, or a strict subterm of one. -/
inductive GTerm.StrictSub {TSig : GTermSignature} : GTerm TSig → GTerm TSig → Prop
  | child {a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} :
      a ∈ args → GTerm.StrictSub a (.func f args)
  | inner {a b : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} :
      GTerm.StrictSub a b → b ∈ args → GTerm.StrictSub a (.func f args)

namespace GTerm.StrictSub

variable {TSig : GTermSignature} [Destructors TSig]

theorem size_lt {a b : GTerm TSig} (h : GTerm.StrictSub a b) : sizeOf a < sizeOf b := by
  induction h with
  | child hm => have := List.sizeOf_lt_of_mem hm; simp; omega
  | inner _ hm ih => have := List.sizeOf_lt_of_mem hm; simp; omega

theorem irrefl {a : GTerm TSig} (h : GTerm.StrictSub a a) : False :=
  Nat.lt_irrefl _ h.size_lt

theorem trans {a b c : GTerm TSig} (h₁ : GTerm.StrictSub a b) (h₂ : GTerm.StrictSub b c) :
    GTerm.StrictSub a c := by
  induction h₂ with
  | child hm => exact .inner h₁ hm
  | inner _ hm ih => exact .inner ih hm

theorem asymm {a b : GTerm TSig} (h₁ : GTerm.StrictSub a b) (h₂ : GTerm.StrictSub b a) : False :=
  irrefl (trans h₁ h₂)

end GTerm.StrictSub

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- What a kind says of two values along the chain. -/
def MonoKind.Rel : MonoKind → Sig.GTerm → Sig.GTerm → Prop
  | .constant, a, b => a = b
  | .increasing, a, b => a = b ∨ GTerm.StrictSub a b
  | .strict, a, b => GTerm.StrictSub a b

theorem MonoKind.Rel.trans {k : MonoKind} {a b c : Sig.GTerm} (h₁ : k.Rel a b) (h₂ : k.Rel b c) :
    k.Rel a c := by
  cases k with
  | constant => exact Eq.trans (h₁ : a = b) (h₂ : b = c)
  | increasing =>
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact .inl rfl
      · exact .inr h₂
      · exact .inr h₁
      · exact .inr (h₁.trans h₂)
  | strict => exact GTerm.StrictSub.trans h₁ h₂

/-- A kind other than `constant` relates two values by equality or a strict subterm. -/
theorem MonoKind.Rel.eq_or_sub {k : MonoKind} (hk : k ≠ .constant) {a b : Sig.GTerm}
    (h : k.Rel a b) : a = b ∨ GTerm.StrictSub a b := by
  cases k with
  | constant => exact absurd rfl hk
  | increasing => exact h
  | strict => exact .inr h

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem GTermPattern.argwiseSubList_eq (T : GTheory Sig) (a : Sig.GTermPattern) :
    ∀ xs : List Sig.GTermPattern, GTermPattern.argwiseSubList T a xs =
      xs.any fun x => x == a || GTermPattern.argwiseSub T a x
  | [] => rfl
  | x :: xs => by
      simp only [GTermPattern.argwiseSubList, List.any_cons, GTermPattern.argwiseSubList_eq T a xs]

/-- **A strict subterm through argument-wise symbols stays one in the normal forms.** -/
theorem GTermPattern.argwiseSub_sound (T : GTheory Sig) (ρ : Sig.TermValuation)
    (a : Sig.GTermPattern) : ∀ b : Sig.GTermPattern, GTermPattern.argwiseSub T a b = true →
      GTerm.StrictSub (T.normTerm (a.eval ρ)) (T.normTerm (b.eval ρ))
  | .func g args, h => by
      simp only [GTermPattern.argwiseSub, Bool.and_eq_true] at h
      obtain ⟨hg, hl⟩ := h
      rw [GTermPattern.argwiseSubList_eq] at hl
      obtain ⟨x, hx, hxa⟩ := List.any_eq_true.mp hl
      rw [GTerm.eval, GTermPattern.evalList_eq, T.argwise_sound g hg]
      have hmem : T.normTerm (x.eval ρ) ∈ (args.map (GTerm.eval · ρ)).map T.normTerm :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hxa
      rcases hxa with rfl | hsub
      · exact .child hmem
      · exact .inner (GTermPattern.argwiseSub_sound T ρ a x hsub) hmem
  | .metaVar _, h | .fresh _, h | .const _, h => by simp [GTermPattern.argwiseSub] at h
termination_by b => sizeOf b
decreasing_by
  have := List.sizeOf_lt_of_mem hx
  simp_wf
  omega

end Tamalean.Spec

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The relation a kind asks of two patterns holds of their normal forms. -/
theorem MonoKind.rel_sound (T : GTheory Sig) (ρ : Sig.TermValuation) {k : MonoKind}
    {x y : Sig.GTermPattern} (h : k.rel T x y = true) :
    k.Rel (T.normTerm (x.eval ρ)) (T.normTerm (y.eval ρ)) := by
  cases k with
  | constant =>
      simp only [MonoKind.rel, beq_iff_eq] at h
      subst h; rfl
  | increasing =>
      simp only [MonoKind.rel, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with rfl | h
      · exact .inl rfl
      · exact .inr (GTermPattern.argwiseSub_sound T ρ x y h)
  | strict => exact GTermPattern.argwiseSub_sound T ρ x y h

end Tamalean.Engine

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

theorem GFactPattern.argAt_evalT (T : GTheory Sig) (p : Nat) (P : GFactPattern Sig)
    (ρ : Sig.TermValuation) :
    (P.evalT T ρ).argAt p = (P.argAt p).map fun x => T.normTerm (x.eval ρ) := by
  cases P <;> simp [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.argAt, List.getElem?_map, Function.comp_def]

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace InjectiveFacts

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {dt : GDetailedTrace Sig}
  {π : Nat → Nat → Option (Nat × Nat)} {f : Sig.FactSym} {t : Sig.GTerm}

theorem AliveAt.mono_le {n m i c : Nat} (h : AliveAt dt π n i c) (hi : i < m) (hm : m ≤ n) :
    AliveAt dt π m i c :=
  ⟨hi, fun j l G hj hp => h.2 j l G (by omega) hp⟩

/-- A conclusion is alive right after its step: its consumers come after it. -/
theorem alive_after (hπ : Providers dt π) {i c : Nat} : AliveAt dt π (i + 1) i c :=
  ⟨by omega, fun j l G hj hp heq => by have := (hπ.supplied hp heq).1; omega⟩

theorem persistent_false (hinj : injectiveFactB registry f = true) : Sig.persistent f = false := by
  simp only [injectiveFactB, Bool.and_eq_true, Bool.not_eq_true'] at hinj
  exact hinj.1

/-- Two conclusions `f(t, …)` of one step are one. -/
theorem same_step (hinj : injectiveFactB registry f = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    {i c c' : Nat} (hc : ConclOf dt f t i c) (hc' : ConclOf dt f t i c') : c = c' := by
  obtain ⟨F, hF, hFt⟩ := hc
  have hi := GDetailedTrace.lt_length_of_conclusion? hF
  exact ((injective_alive hinj hwf htr hfu hπ t (i + 1) (by omega)).1 i c i c'
    (alive_after hπ) ⟨F, hF, hFt⟩ (alive_after hπ) hc').2

/-- **The alive conclusion is the latest so far**: a conclusion `f(t, …)` of a step before `n`
other than the one alive at `n` comes from an earlier step. -/
theorem alive_latest (hinj : injectiveFactB registry f = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    {n iz cz i c : Nat} (hn : n ≤ dt.length) (hz : AliveAt dt π n iz cz)
    (hzc : ConclOf dt f t iz cz) (hc : ConclOf dt f t i c) (hi : i < n) (hne : (i, c) ≠ (iz, cz)) :
    i < iz := by
  rcases Nat.lt_trichotomy i iz with h | rfl | h
  · exact h
  · exact absurd (by rw [same_step hinj hwf htr hfu hπ hc hzc]) hne
  · exfalso
    rcases concl_origin hinj htr hπ hc with hfr | ⟨l, G, i₀, c₀, hl, hπ₀, ha₀, hc₀⟩
    · obtain ⟨j, hj, hfj⟩ := (injective_alive hinj hwf htr hfu hπ t i (by omega)).2 iz cz
        (hz.mono_le h (by omega)) hzc
      obtain ⟨hjl, hjm⟩ := frAt_mem hfj
      obtain ⟨hil, him⟩ := frAt_mem hfr
      have := fresh_consumed_unique hwf htr hfu hjl hil hjm him
      omega
    · obtain ⟨rfl, rfl⟩ := (injective_alive hinj hwf htr hfu hπ t i (by omega)).1 i₀ c₀ iz cz ha₀
        hc₀ (hz.mono_le h (by omega)) hzc
      exact hz.2 i l G hi hl hπ₀

/-- **A conclusion `f(t, …)`, read on its rule and the monotonic check**: it takes `Fr t`, or a
premise whose provider is alive at its step, with an argument at `p` that the kind relates to the
conclusion's. -/
theorem mono_source {p : Nat} {k : MonoKind} (hmono : injectiveMonotoneB registry f p k = true)
    (htr : registry.DetailedTraces dt) (hπ : Providers dt π) {n c : Nat} {F : GFact Sig}
    (hcF : dt.conclusion? n c = some F) (hF : F.firstArgOf f = some t) :
    FrAt dt t n ∨ ∃ l G iz cz, dt.premise? n l = some G ∧ π n l = some (iz, cz) ∧
      AliveAt dt π n iz cz ∧ dt.conclusion? iz cz = some G ∧ G.firstArgOf f = some t ∧
      ∀ v', F.argAt p = some v' → ∃ v, G.argAt p = some v ∧ k.Rel v v' := by
  have hinj : injectiveFactB registry f = true := by
    simp only [injectiveMonotoneB, Bool.and_eq_true] at hmono; exact hmono.1
  have hpers := persistent_false hinj
  obtain ⟨hn, -⟩ := GDetailedTrace.conclusion?_eq_some.mp hcF
  have hth := registry.step_theory htr hn
  have hrule : (dt[n]'hn).lawfulRule.rule.conclusions.all (fun C => match C.firstArgOf f with
      | none => true
      | some u => (dt[n]'hn).lawfulRule.rule.premises.contains (.Fr u) ||
          (dt[n]'hn).lawfulRule.rule.premises.any fun P =>
          P.firstArgOf f == some u && match P.argAt p, C.argAt p with
            | some x, some y => k.rel registry.theory x y
            | _, _ => false) = true := by
    simp only [injectiveMonotoneB, Bool.and_eq_true] at hmono
    exact List.all_eq_true.mp hmono.2 _ (registry.rule_mem_of_traces htr hn)
  rw [conclusion?_lt hn] at hcF
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hcF
  rw [GFactPattern.firstArgOf_evalT] at hF
  obtain ⟨u, hu, hut⟩ := Option.map_eq_some_iff.mp hF
  rw [hth] at hut
  have hCr := List.all_eq_true.mp hrule C (List.mem_of_getElem? hC)
  rw [hu] at hCr
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq] at hCr
  rcases hCr with hfr | ⟨P, hP, hPu, hrel⟩
  · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hfr
    refine .inl ⟨l, ?_⟩
    rw [premise?_lt hn, hl, Option.map_some, evalT_Fr', hth, hut]
  · obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp hP
    have hpl : dt.premise? n l = some (P.evalT (dt[n]'hn).theory (dt[n]'hn).valuation) := by
      rw [premise?_lt hn, hl, Option.map_some]
    have hG : (P.evalT (dt[n]'hn).theory (dt[n]'hn).valuation).firstArgOf f = some t := by
      rw [GFactPattern.firstArgOf_evalT, hPu, Option.map_some, hth, hut]
    obtain ⟨iz, cz, hπz, hcz, haz⟩ :=
      provider_alive hπ hpl (GFact.isPersistent_of_firstArgOf hG hpers)
    refine .inr ⟨l, _, iz, cz, hpl, hπz, haz, hcz, hG, fun v' hv' => ?_⟩
    rw [GFactPattern.argAt_evalT] at hv' ⊢
    cases hx : P.argAt p with
    | none => rw [hx] at hrel; simp at hrel
    | some x =>
      cases hy : C.argAt p with
      | none => rw [hx, hy] at hrel; simp at hrel
      | some y =>
        rw [hx, hy] at hrel
        rw [hy, Option.map_some, Option.some.injEq] at hv'
        subst hv'
        refine ⟨_, rfl, ?_⟩
        rw [hth]
        exact MonoKind.rel_sound registry.theory _ hrel

/-- **The values of a monotonic position along the chain**: two conclusions `f(t, …)` at steps
`i < i'` have arguments at `p` that the kind relates. -/
theorem injective_chain_mono {p : Nat} {k : MonoKind}
    (hmono : injectiveMonotoneB registry f p k = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π) :
    ∀ n, n ≤ dt.length → ∀ {i c i' c' : Nat} {F F' : GFact Sig} {v v' : Sig.GTerm},
      i < i' → i' < n → dt.conclusion? i c = some F → F.firstArgOf f = some t →
      dt.conclusion? i' c' = some F' → F'.firstArgOf f = some t →
      F.argAt p = some v → F'.argAt p = some v' → k.Rel v v' := by
  have hinj : injectiveFactB registry f = true := by
    simp only [injectiveMonotoneB, Bool.and_eq_true] at hmono; exact hmono.1
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro hn i c i' c' F F' v v' hii' hi' hcF hF hcF' hF' hv hv'
    rcases Nat.lt_or_ge i' n with hlt | hge
    · exact ih (by omega) hii' hlt hcF hF hcF' hF' hv hv'
    have hi'n : i' = n := by omega
    subst hi'n
    rcases mono_source hmono htr hπ hcF' hF' with hfr | ⟨l, G, iz, cz, hl, hπz, haz, hcz, hG, hrel⟩
    · -- the first of its chain: the earlier conclusion took `Fr t` before
      obtain ⟨j, hj, hfj⟩ := (injective_alive hinj hwf htr hfu hπ t (i + 1)
        (by have := GDetailedTrace.lt_length_of_conclusion? hcF; omega)).2 i c
        (alive_after hπ) ⟨F, hcF, hF⟩
      obtain ⟨hjl, hjm⟩ := frAt_mem hfj
      obtain ⟨hil, him⟩ := frAt_mem hfr
      have := fresh_consumed_unique hwf htr hfu hjl hil hjm him
      omega
    · obtain ⟨vz, hvz, hrz⟩ := hrel v' hv'
      by_cases heq : (i, c) = (iz, cz)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [hcF] at hcz
        cases hcz
        rw [hv] at hvz
        cases hvz
        exact hrz
      · have hiz := alive_latest hinj hwf htr hfu hπ (by omega) haz ⟨G, hcz, hG⟩ ⟨F, hcF, hF⟩
          hii' heq
        exact (ih (by omega) hiz haz.1 hcF hF hcz hG hv hvz).trans hrz

/-- **Two premises `f(t, …)` at a monotonic position**: at a constant one their arguments are equal;
at a strictly increasing one, equal arguments are one step's; at an increasing or strictly increasing
one, a strict subterm is the earlier step's.  Tamarin's (1), (2), (3) of `simpInjectiveFactEqMon`. -/
theorem injective_mono_premises {p : Nat} {k : MonoKind}
    (hmono : injectiveMonotoneB registry f p k = true) (hwf : registry.frFromFresh)
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (hπ : Providers dt π)
    {i l j l' : Nat} {G G' : GFact Sig} {v v' : Sig.GTerm}
    (hp : dt.premise? i l = some G) (hG : G.firstArgOf f = some t)
    (hp' : dt.premise? j l' = some G') (hG' : G'.firstArgOf f = some t)
    (hv : G.argAt p = some v) (hv' : G'.argAt p = some v') :
    (k = .constant → v = v') ∧ (k = .strict → v = v' → i = j) ∧
      (k ≠ .constant → GTerm.StrictSub v v' → i < j) := by
  have hinj : injectiveFactB registry f = true := by
    simp only [injectiveMonotoneB, Bool.and_eq_true] at hmono; exact hmono.1
  have hpers := persistent_false hinj
  have hlin := GFact.isPersistent_of_firstArgOf hG hpers
  have hlin' := GFact.isPersistent_of_firstArgOf hG' hpers
  obtain ⟨ix, cx, hπx, hcx, hax⟩ := provider_alive hπ hp hlin
  obtain ⟨iy, cy, hπy, hcy, hay⟩ := provider_alive hπ hp' hlin'
  have hlen := GDetailedTrace.lt_length_of_premise? hp
  have hlen' := GDetailedTrace.lt_length_of_premise? hp'
  -- the two providers are one, or in one order of their steps
  have order : (ix, cx) = (iy, cy) ∨ (ix < iy ∧ k.Rel v v') ∨ (iy < ix ∧ k.Rel v' v) := by
    by_cases heq : (ix, cx) = (iy, cy)
    · exact .inl heq
    rcases Nat.lt_trichotomy ix iy with h | rfl | h
    · exact .inr (.inl ⟨h, injective_chain_mono hmono hwf htr hfu hπ dt.length le_rfl h
      (GDetailedTrace.lt_length_of_conclusion? hcy) hcx hG hcy hG' hv hv'⟩)
    · exact absurd (by rw [same_step hinj hwf htr hfu hπ ⟨G, hcx, hG⟩ ⟨G', hcy, hG'⟩]) heq
    · exact .inr (.inr ⟨h, injective_chain_mono hmono hwf htr hfu hπ dt.length le_rfl h
      (GDetailedTrace.lt_length_of_conclusion? hcx) hcy hG' hcx hG hv' hv⟩)
  have same_vals : (ix, cx) = (iy, cy) → v = v' := by
    intro heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [hcx] at hcy; cases hcy; rw [hv] at hv'; cases hv'; rfl
  refine ⟨fun hk => ?_, fun hk hvv => ?_, fun hk hsub => ?_⟩
  · subst hk
    rcases order with h | ⟨-, h⟩ | ⟨-, h⟩
    · exact same_vals h
    · exact h
    · exact (h : v' = v).symm
  · subst hk
    rcases order with h | ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (hπ.injective hp hlin hp' hlin' (hπx.trans hπy.symm)).1
    · exact absurd (hvv ▸ (h : GTerm.StrictSub v v')) GTerm.StrictSub.irrefl
    · exact absurd (hvv ▸ (h : GTerm.StrictSub v' v)) GTerm.StrictSub.irrefl
  · rcases order with h | ⟨hxy, -⟩ | ⟨-, h⟩
    · exact absurd (same_vals h ▸ hsub) GTerm.StrictSub.irrefl
    · -- the provider at `i` is earlier: it is consumed no later than the next one is concluded
      have hjy : iy < j := (hπ.supplied hp' hπy).1
      by_contra hij
      have hcons : iy ≤ i := by omega
      rcases concl_origin hinj htr hπ (n := iy) (c := cy) ⟨G', hcy, hG'⟩ with
        hfr | ⟨l₀, G₀, i₀, c₀, hl₀, hπ₀, ha₀, hc₀⟩
      · obtain ⟨j₀, hj₀, hfj⟩ := (injective_alive hinj hwf htr hfu hπ t (ix + 1) (by omega)).2
          ix cx (alive_after hπ) ⟨G, hcx, hG⟩
        obtain ⟨hjl, hjm⟩ := frAt_mem hfj
        obtain ⟨hil, him⟩ := frAt_mem hfr
        have := fresh_consumed_unique hwf htr hfu hjl hil hjm him
        omega
      · have hxa : AliveAt dt π iy ix cx := ⟨hxy, fun j₁ l₁ G₁ hj₁ hp₁ heq => by
          have hG₁ : G₁ = G := by
            have h' := (hπ.supplied hp₁ heq).2
            rw [hcx] at h'; cases h'; rfl
          subst hG₁
          obtain ⟨rfl, -⟩ := hπ.injective hp₁ hlin hp hlin (heq.trans hπx.symm)
          omega⟩
        obtain ⟨rfl, rfl⟩ := (injective_alive hinj hwf htr hfu hπ t iy (by omega)).1 i₀ c₀ ix cx
          ha₀ hc₀ hxa ⟨G, hcx, hG⟩
        obtain ⟨rfl, -⟩ := hπ.injective hl₀ (GFact.isPersistent_of_firstArgOf
          (by have h' := (hπ.supplied hl₀ hπ₀).2; rw [hcx] at h'; cases h'; exact hG) hpers)
          hp hlin (hπ₀.trans hπx.symm)
        omega
    · rcases MonoKind.Rel.eq_or_sub hk h with h | h
      · exact absurd (h ▸ hsub) GTerm.StrictSub.irrefl
      · exact (GTerm.StrictSub.asymm hsub h).elim

end InjectiveFacts

end Tamalean.Metatheory

namespace Tamalean.Metatheory.Refutation.Checker
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Checker

open Tamalean.Metatheory Tamalean.Metatheory.InjectiveFacts

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What `injectiveMonoCase` finds**: premises `f(u, as…)` at `l` of a node at `#i` and
`f(u, bs…)` at `l'` of a node at `#j`, their arguments `s`, `t` at `p`, and the constraint the
analysis of the position gives. -/
theorem injectiveMonoCase_spec {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {ctx : Ctx Sig} {i : TimeMetaId}
    {l : Nat} {j : TimeMetaId} {l' p : Nat} {c : Constraint Sig}
    (h : injectiveMonoCase registry ctx i l j l' p = some c) :
    ∃ n ∈ nodesAt ctx i, ∃ m ∈ nodesAt ctx j, ∃ (f : Sig.FactSym) (u : Sig.GTermPattern)
      (as bs : List Sig.GTermPattern) (s t : Sig.GTermPattern),
      n.premise? l = some (.ProtoFact f (u :: as)) ∧ m.premise? l' = some (.ProtoFact f (u :: bs)) ∧
      (u :: as)[p]? = some s ∧ (u :: bs)[p]? = some t ∧
      ((injectiveMonotoneB registry f p .constant = true ∧ c = Constraint.eqTerm s t) ∨
        (injectiveMonotoneB registry f p .strict = true ∧ s = t ∧ c = Constraint.eqIdx i j) ∨
        (∃ k, k ≠ .constant ∧ injectiveMonotoneB registry f p k = true ∧
          GTermPattern.argwiseSub registry.theory s t = true ∧ c = Constraint.ltIdx i j)) := by
  unfold injectiveMonoCase at h
  obtain ⟨P, hP, hPQ⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨Q, hQ, hc⟩ := List.exists_of_findSome?_eq_some hPQ
  obtain ⟨n, hn, hnP⟩ := List.mem_filterMap.mp hP
  obtain ⟨m, hm, hmQ⟩ := List.mem_filterMap.mp hQ
  match P, Q, hc, hnP, hmQ with
  | .ProtoFact f (u :: as), .ProtoFact g (v :: bs), hc, hnP, hmQ =>
      simp only at hc
      split at hc
      · rename_i hgv
        obtain ⟨rfl, rfl⟩ := hgv
        split at hc
        · rename_i s t hs ht
          refine ⟨n, hn, m, hm, g, v, as, bs, s, t, hnP, hmQ, hs, ht, ?_⟩
          split at hc
          · cases hc; exact .inl ⟨by assumption, rfl⟩
          split at hc
          · rename_i hst
            simp only [Bool.and_eq_true, beq_iff_eq] at hst
            cases hc; exact .inr (.inl ⟨hst.1, hst.2, rfl⟩)
          split at hc
          · rename_i hinc
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hinc
            cases hc
            rcases hinc.1 with hk | hk
            · exact .inr (.inr ⟨.increasing, by decide, hk, hinc.2, rfl⟩)
            · exact .inr (.inr ⟨.strict, by decide, hk, hinc.2, rfl⟩)
          · cases hc
        · cases hc
      · cases hc
  | .ProtoFact _ [], _, hc, _, _ => simp at hc
  | .ProtoFact _ (_ :: _), .ProtoFact _ [], hc, _, _ => simp at hc
  | .In _, _, hc, _, _ | .Out _, _, hc, _, _ | .Fr _, _, hc, _, _ | .KD _, _, hc, _, _
  | .KU _, _, hc, _, _ | .K _, _, hc, _, _ => simp at hc
  | .ProtoFact _ (_ :: _), .In _, hc, _, _ | .ProtoFact _ (_ :: _), .Out _, hc, _, _
  | .ProtoFact _ (_ :: _), .Fr _, hc, _, _ | .ProtoFact _ (_ :: _), .KD _, hc, _, _
  | .ProtoFact _ (_ :: _), .KU _, hc, _, _ | .ProtoFact _ (_ :: _), .K _, hc, _, _ => simp at hc

/-- **`injectiveMono`, extending the valuation**: the two premises are instances of the injective
fact with one first argument on the trace, so what the position's analysis gives holds of their
arguments' values (`injective_mono_premises`). -/
theorem injectiveMono_extends (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {π : Nat → Nat → Option (Nat × Nat)} (hπ : Providers dt π)
    {next : Supply} {ctx : Ctx Sig} {i : TimeMetaId} {l : Nat} {j : TimeMetaId} {l' p : Nat}
    {cases : List (Supply × Ctx Sig)} (hnext : next.Bounds ctx)
    (hred : checkInjectiveMonoReduction registry next ctx i l j l' p = some cases)
    {tv : Sig.TermValuation} {iv : TimeValuation}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) :
    ∃ c ∈ cases, CaseExtends registry dt π next tv iv c := by
  unfold checkInjectiveMonoReduction at hred
  split at hred
  swap
  · cases hred
  rename_i hfrB
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hred
  obtain ⟨n, hn, m, hm, f, u, as, bs, s, t, hP, hQ, hs, ht, hcase⟩ := injectiveMonoCase_spec hc
  have hwf := RegistryEvidence.frFromFresh_sound hfrB
  obtain ⟨h₁, -, hall₁⟩ := node_premise? (henv _ (mem_nodesAt hn))
  obtain ⟨h₂, -, hall₂⟩ := node_premise? (henv _ (mem_nodesAt hm))
  have hp₁ : dt.premise? (iv i) l =
      some ((GFactPattern.ProtoFact f (u :: as)).evalT registry.theory tv) := by
    rw [premise?_lt h₁, registry.step_theory htr h₁, hall₁ l, hP, Option.map_some]
  have hp₂ : dt.premise? (iv j) l' =
      some ((GFactPattern.ProtoFact f (u :: bs)).evalT registry.theory tv) := by
    rw [premise?_lt h₂, registry.step_theory htr h₂, hall₂ l', hQ, Option.map_some]
  have hfirst : ∀ xs : List Sig.GTermPattern,
      ((GFactPattern.ProtoFact f (u :: xs)).evalT registry.theory tv).firstArgOf f =
        some (registry.theory.normTerm (u.eval tv)) := fun xs => by
    rw [GFactPattern.firstArgOf_evalT]; simp [GFact.firstArgOf]
  have harg : ∀ (xs : List Sig.GTermPattern) (y : Sig.GTermPattern), (u :: xs)[p]? = some y →
      ((GFactPattern.ProtoFact f (u :: xs)).evalT registry.theory tv).argAt p =
        some (registry.theory.normTerm (y.eval tv)) := fun xs y hy => by
    rw [GFactPattern.argAt_evalT]; simp [GFact.argAt, hy]
  refine ⟨_, List.mem_singleton_self _, .cons hnext henv ?_⟩
  rcases hcase with ⟨hk, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨k, hk0, hk, hsub, rfl⟩
  · have := (injective_mono_premises hk hwf htr hfu hπ hp₁ (hfirst as) hp₂ (hfirst bs)
      (harg as s hs) (harg bs t ht)).1 rfl
    simpa [Constraint.eqTerm, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT,
      GTheory.TermEq] using this
  · have heq := (injective_mono_premises hk hwf htr hfu hπ hp₁ (hfirst as) hp₂ (hfirst bs)
      (harg as s hs) (harg bs s ht)).2.1 rfl rfl
    by_cases hle : i.val ≤ j.val
    · simpa [Constraint.eqIdx, hle, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        using heq
    · simpa [Constraint.eqIdx, hle, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT]
        using heq.symm
  · have hlt := (injective_mono_premises hk hwf htr hfu hπ hp₁ (hfirst as) hp₂ (hfirst bs)
      (harg as s hs) (harg bs t ht)).2.2 hk0
      (GTermPattern.argwiseSub_sound registry.theory tv s t hsub)
    simpa [Constraint.ltIdx, Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using hlt

end Tamalean.Metatheory.Refutation.Checker

