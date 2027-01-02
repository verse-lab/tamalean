module

public import Tamalean.Metatheory.Theories.NormalForm.Mode
public import Tamalean.Metatheory.Theories.NormalForm.Group
import Tamalean.Metatheory.Proof.Sources.Deduction

/-!
# The closure's core at `neg` and `zero`

Under Tamarin's normal-form tests, at an abelian group where no pair that does not follow ends at
its inverse or unit (`GroupSyms`, `GroupNormal`), the core of the closure of normal deduction without the swapped case
(`ClosureCoreSwap`) holds at `neg` and `zero` once it holds at the other symbols
(`Requirements.closureCoreSwap_of_at`):

* at `zero` there is no core: `zero` is its own normal form, so a normal application;
* at `neg`, an argument `a` in the core is on the layer (the negation of an atom of the sum is
  normal) and known only by construction (one the run has as `KD` may be deconstructed), so the
  run's first construction of it (`first_construction`) is an application of some symbol whose
  canonical arrangement `a` is (N1).  At `neg`, `-a` is the argument of that construction, which
  the run knows; at `zero`, `-a` is `zero`, a normal application; at `add`, `-(b₁ + b₂)` is
  `-b₁ + -b₂`, the negations of two terms the run knew earlier (`negCloses`, by induction on
  when the run first knew the argument) combined by the closure at `add`; at any other symbol
  `a` is an atom of the sum, whose negation is normal.

The blocks of the negations are filtered by `appendNew` (`Mode.filter`), so that the closure
at `add` runs after a run that derives nothing twice.  `negCloses`, like the closure at `add`,
holds under any `Mode`: normal deduction for `ClosureGap`, and what the first pass keeps for `OrderGap`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Theories.NormalForm
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kd_mem_iff)
open Tamalean.Metatheory.Theories.DHGroup (IsGAtom)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Runs -/

section Runs

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] {D : TheoryDeduction Sig}

/-- **The first construction of a term known only by construction**, on the layer: the run is a
prefix, a construction at a theory symbol that concludes the term, and the rest; the prefix runs
to a state without `KU` of the term, in which the construction's arguments are known. -/
theorem first_construction (hsplit : ∃ axioms ps thys, ProtocolSplit registry axioms ps thys)
    (hpay : registry.freshPayloadCheck = true) {D₀ : TheoryDeduction Sig}
    (hL : D.LandsOff registry.theory D₀)
    {acc : GDetailedTrace Sig} {t : GState Sig} (hacc : GSteps registry initialState acc t)
    (hnd : normalDeduction D acc)
    {u : Sig.GTerm} (hku : GFact.KU u ∈ t.persistent) (hkd : GFact.KD u ∉ t.persistent)
    (hl : onLayer D₀.inT u = true) :
    ∃ pre st suf s, acc = pre ++ st :: suf ∧ GSteps registry initialState pre s ∧
      GFact.KU u ∉ s.persistent ∧ ∃ g, D₀.inT g = true ∧
        st.lawfulRule.rule = AttackerRules.kuApplyRule Sig g ∧ st.theory = registry.theory ∧
        u = registry.theory.normTerm (.func g (constructionArgs st.valuation g)) ∧
        ∀ k < Sig.funArity g,
          GFact.KU (registry.theory.normTerm (st.valuation ⟨k⟩)) ∈ s.persistent := by
  obtain ⟨axioms, ps, thys, hs⟩ := hsplit
  induction acc using List.reverseRecOn generalizing t with
  | nil => rw [hacc.nil_inv] at hku; simp at hku
  | append_singleton dt ra ih =>
      obtain ⟨s₁, hdt, hra⟩ := hacc.snoc_inv
      have hth : ra.theory = registry.theory := hra.theory_eq
      by_cases hku₁ : GFact.KU u ∈ s₁.persistent
      · obtain ⟨pre, st, suf, s, heq, hpre, hnot, g, hgT, hr, hT, hu, hprem⟩ :=
          ih hdt (hnd.sublist (List.sublist_append_left dt [ra])) hku₁
            (fun h => hkd (hra.persistent_subset h))
        exact ⟨pre, st, suf ++ [ra], s, by rw [heq]; simp, hpre, hnot, g, hgT, hr, hT, hu, hprem⟩
      · have hc : GFact.KU u ∈ ra.conclusion := by
          rcases hra.persistent_origin hku with h | h
          · exact absurd h hku₁
          · exact h
        rcases ku_producer hs hra.rule_mem hc with hco | hp | hgf | ⟨g, hgd, hr⟩
        · exfalso
          rw [coerce_mem_conclusion hco, GFact.KU.injEq] at hc
          subst hc
          exact hkd (hra.persistent_subset (hra.persistent_premise (coerce_mem_premise hco) rfl))
        · exfalso
          have := AttackerRules.pub_concludes_const (dt := [ra]) (p := 0) (by simp) hp hc hra.side
          rcases u with e | _ | c | ⟨_, _⟩
          · exact e.elim
          · simp [GTerm.IsConst] at this
          · simp [onLayer] at hl
          · simp [GTerm.IsConst] at this
        · exfalso
          have hFr := AttackerRules.genFresh_consumes_fresh (dt := [ra]) (p := 0) (by simp) hgf hc
          have hFrs : GFact.Fr u ∈ s₁ := hra.premise_avail _ (Multiset.mem_of_mem_filter hFr)
          have := reachable_Fr_isFresh registry hpay (dt := dt) (i := dt.length)
            (by rwa [List.take_length]) hFrs
          rcases u with e | n | _ | ⟨_, _⟩
          · exact e.elim
          · simp [onLayer] at hl
          · simp [GTerm.IsFresh] at this
          · simp [GTerm.IsFresh] at this
        · have hu : u = registry.theory.normTerm (.func g (constructionArgs ra.valuation g)) := by
            rw [construction_mem_conclusion hr, hth, GFact.KU.injEq] at hc
            exact hc
          cases hgT : D₀.inT g with
          | false =>
              rw [hu, offLayer_of_landsOff hL hacc hnd (by simp) hgd hgT hr] at hl
              cases hl
          | true =>
              refine ⟨dt, ra, [], s₁, by simp, hdt, hku₁, g, hgT, hr, hth, hu, fun k hk => ?_⟩
              have := construction_mem_premise hr hk
              rw [hth] at this
              exact hra.persistent_premise this rfl

end Runs

/-! ## The closure at `neg` -/

namespace Local

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : GroupSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Local registry nf) {D : TheoryDeduction Sig}
  (hmod : GroupNormal registry.theory S)
  (hsyms : C.inT S.add = true ∧ C.inT S.neg = true ∧ C.inT S.zero = true)
  (hns : ∀ p ∈ nf, (p.2 = S.add → p.1 = S.add) ∧
    (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero)

/-- The arities of `add`, `neg` and `zero`. -/
theorem arities (S : GroupSyms Sig.toGTermSignature) :
    Sig.funArity S.add = 2 ∧ Sig.funArity S.neg = 1 ∧ Sig.funArity S.zero = 0 := by
  have h := S.arities
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- The three symbols are distinct. -/
theorem symbols_ne (S : GroupSyms Sig.toGTermSignature) :
    S.add ≠ S.neg ∧ S.add ≠ S.zero ∧ S.neg ≠ S.zero := by
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> (have h := S.distinct; rw [e] at h; simp at h)

include hmod in
/-- **An atom of the sum, its negation normal**: an application of `neg` to it is normal. -/
theorem normalApp_neg_atom {a : Sig.GTerm} (ha : registry.theory.normTerm a = a)
    (hat : IsGAtom S.add S.neg S.zero a) : C.tests.normalApp S.neg [a] = true :=
  normalApp_of_normal (hmod.normTerm_neg_atom ha hat)

include hmod hsyms hns in
/-- **The negation of a known term closes**, given the closure at `add`: by induction on when
the run first knew the term.  Where the run has `KD` of it from `d_add_0` or `d_neg_0`, which
`neg` may not follow, `-(y + k)` is `-y + -k` and `-(-y)` is `y`. -/
theorem negCloses (M : Mode registry D C.tests) (hadd : M.ClosesAt S.add) :
    ∀ (n : Nat) {acc : GDetailedTrace Sig} {t : GState Sig} {a : Sig.GTerm},
      knownIn (acc.take n) a = true → GSteps registry initialState acc t →
      M.Inv acc → DerivedOnce acc → registry.theory.normTerm a = a →
      Known t a → M.Closes acc t S.neg [a] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro acc t a hkn hacc hnd honce ha hka
  obtain ⟨har, hneg, hzer⟩ := arities S
  have hidem := registry.theory.normTerm_idempotent
  have hg : C.tests.inT S.neg = true := hsyms.2.1
  have hlen : [a].length = Sig.funArity S.neg := by simp [hneg]
  have hargs : ∀ x ∈ [a], registry.theory.normTerm x = x ∧ Known t x := by simpa using ⟨ha, hka⟩
  by_cases hk : Known t (registry.theory.normTerm (.func S.neg [a]))
  · exact Mode.closes_of_known hnd hk
  by_cases hN : C.tests.normalApp S.neg [a] = true
  · exact Mode.closes_of_normal hacc hnd hg hlen hargs hN
  -- `a` is on the layer: an atom of the sum has a normal negation
  have hon : onLayer C.inT a = true := by
    cases hl : onLayer C.inT a
    · exfalso
      refine hN (C.normalApp_neg_atom hmod ha ?_)
      match a, hl with
      | .fresh _, _ => exact DHGroup.isGAtom_fresh _
      | .const _, _ => exact DHGroup.isGAtom_const _
      | .metaVar e, _ => exact e.elim
      | .func f bs, hl =>
          simp only [onLayer] at hl
          refine DHGroup.isGAtom_func ?_ ?_ ?_ <;> rintro ⟨rfl, -⟩
          · rw [hsyms.1] at hl; cases hl
          · rw [hsyms.2.1] at hl; cases hl
          · rw [hsyms.2.2] at hl; cases hl
    · rfl
  -- the run's first `n` steps, which know `a`
  obtain ⟨sn, hsn, hsnt⟩ := steps_split (acc.take n)
    (by rw [List.take_append_drop]; exact hacc)
  have hsubn : sn.persistent ⊆ t.persistent := hsnt.persistent_subset
  have hlenn : (acc.take n).length ≤ n := List.length_take_le n acc
  -- a prefix of the first `n` steps is the run's prefix of its length
  have hprefix : ∀ {pre rest : GDetailedTrace Sig}, acc.take n = pre ++ rest →
      acc.take pre.length = pre ∧ pre.length < n ∨ rest = [] := by
    intro pre rest h
    rcases rest with _ | ⟨x, rest⟩
    · exact .inr rfl
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons] at hl
    refine .inl ⟨?_, by omega⟩
    have : (acc.take n).take pre.length = pre := by rw [h]; simp
    rwa [List.take_take, Nat.min_eq_left (by omega)] at this
  by_cases hKDn : GFact.KD a ∈ sn.persistent
  · -- the step that concluded `KD a`, one of the first `n`
    obtain ⟨st, hstn, hKDst⟩ := DeconstructionFirst.kdConcludedIn_iff.mp ((kd_mem_iff hsn).mp hKDn)
    have hst : st ∈ acc := List.mem_of_mem_take hstn
    obtain ⟨pre, suf, hsplit⟩ := List.append_of_mem hstn
    have hsplit' : acc.take n = (pre ++ [st]) ++ suf := by rw [hsplit]; simp
    obtain ⟨hpre_take, hpn⟩ := ((hprefix (rest := st :: suf) hsplit).resolve_right
      (List.cons_ne_nil _ _))
    obtain ⟨s₂, hps, -⟩ := steps_split (pre ++ [st]) (hsplit' ▸ hsn)
    obtain ⟨s₁, hpre, htr⟩ := hps.snoc_inv
    have hth : st.theory = registry.theory := htr.theory_eq
    obtain ⟨sp, hsp, hspt⟩ := steps_split pre
      (by rw [← List.take_append_drop pre.length acc, hpre_take] at hacc; exact hacc)
    obtain rfl := steps_functional hpre hsp
    have hsub₁ : s₁.persistent ⊆ t.persistent := hspt.persistent_subset
    -- a premise of the step, known before it
    have hknownPre : ∀ {f : GFact Sig}, f ∈ st.premise → f.isPersistent = true →
        f ∈ s₁.persistent := fun hf hp => htr.persistent_premise hf hp
    by_cases hra : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.add 0
    · -- `a` is `y + k`, and `-a` is `-y + -k`
      have hi0 : 0 < Sig.funArity S.add := by rw [har]; omega
      have hi1 : 1 < Sig.funArity S.add := by rw [har]; omega
      set y := registry.theory.normTerm (st.valuation ⟨0⟩) with hy
      set k := registry.theory.normTerm (st.valuation ⟨1⟩) with hk'
      have hKDy : GFact.KD y ∈ s₁.persistent := by
        have := deconstruction_mem_premise hra hi0
        rw [ite_eq_left rfl, hth] at this
        exact hknownPre this rfl
      have hKUk : GFact.KU k ∈ s₁.persistent := by
        have := deconstruction_mem_premise hra hi1
        rw [ite_eq_right (by omega), hth] at this
        exact hknownPre this rfl
      have hua : a = registry.theory.normTerm (.func S.add [y, k]) := by
        have := (deconstruction_mem_conclusion hra).mp hKDst
        rw [hth, GFact.KD.injEq] at this
        rw [this]
        refine registry.theory.normFunc_congr S.add _ _ ?_
        simp [constructionArgs, har, List.range_succ, hy, hk', hidem]
      have hyn : registry.theory.normTerm y = y := hidem _
      have hkn' : registry.theory.normTerm k = k := hidem _
      have hky : Known t y := .inr (hsub₁ hKDy)
      have hkk : Known t k := .inl (hsub₁ hKUk)
      have hkp₁ : knownIn (acc.take pre.length) y = true := by
        rw [hpre_take]; exact (known_iff hpre).mp (.inr hKDy)
      have hkp₂ : knownIn (acc.take pre.length) k = true := by
        rw [hpre_take]; exact (known_iff hpre).mp (.inl hKUk)
      have hlenacc : pre.length ≤ acc.length := by
        have := congrArg List.length hpre_take
        simp at this
        omega
      -- `-y`
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih pre.length hpn hkp₁ hacc hnd honce hyn hky
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
      have hacc₁ := he₁'.steps hacc
      -- `-k`
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih pre.length hpn
        (by rw [List.take_append_of_le_length hlenacc]; exact hkp₂) hacc₁
        he₁'.criterion honce₁ hkn' (hkk.mono he₁'.le.2)
      obtain ⟨blk₂', t₂', he₂', hle₂, honce₂⟩ := M.filter hacc₁ honce₁ he₂
      -- `-y + -k`
      obtain ⟨blk₃, t₃, he₃, hk₃⟩ := hadd (args := [registry.theory.normTerm (.func S.neg [y]),
          registry.theory.normTerm (.func S.neg [k])]) (he₂'.steps hacc₁) he₂'.criterion honce₂
        (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hidem _, (hk₁.mono hle₁.2).mono he₂'.le.2⟩
          · exact ⟨hidem _, hk₂.mono hle₂.2⟩)
      refine ⟨blk₁' ++ (blk₂' ++ blk₃), t₃, he₁'.trans (he₂'.trans he₃), ?_⟩
      rwa [hua, hmod.normTerm_neg_add hyn hkn']
    by_cases hrn : st.lawfulRule.rule = AttackerRules.kdTheoryRule Sig S.neg 0
    · -- `a` is `-y`, and `-a` is `y`, which the run knows
      exfalso
      have hi0 : 0 < Sig.funArity S.neg := by rw [hneg]; omega
      set y := registry.theory.normTerm (st.valuation ⟨0⟩) with hy
      have hKDy : GFact.KD y ∈ s₁.persistent := by
        have := deconstruction_mem_premise hrn hi0
        rw [ite_eq_left rfl, hth] at this
        exact hknownPre this rfl
      have hua : a = registry.theory.normTerm (.func S.neg [y]) := by
        have := (deconstruction_mem_conclusion hrn).mp hKDst
        rw [hth, GFact.KD.injEq] at this
        rw [this]
        refine registry.theory.normFunc_congr S.neg _ _ ?_
        simp [constructionArgs, hneg, hy, hidem]
      refine hk ?_
      rw [hua, hmod.normTerm_neg_neg (hidem _)]
      exact .inr (hsub₁ hKDy)
    -- any other step: the deconstruction at `neg` reads `KD a`
    refine Mode.closes_of_usable hacc hnd hg hlen hargs
      ⟨by rw [hneg]; exact Nat.one_pos, (kd_mem_iff hacc).mp (hsubn hKDn), ?_,
        fun _ p hp hpg x hx hrx hKDx => ?_⟩
    · simpa [argVal, hneg, ha] using
        C.admits_of_onLayer (g := S.neg) hon (Bool.eq_false_iff.mpr hN)
    · simp only [argVal, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        ha] at hKDx
      obtain rfl := kd_unique C.split hacc honce hx hst hKDx hKDst
      rcases (hns p hp).2.1 hpg with h | h <;> rw [h] at hrx
      · exact hra hrx
      · exact hrn hrx
  · -- the first `n` steps know `a` only as `KU`: its first construction
    have hKU : GFact.KU a ∈ sn.persistent := ((known_iff hsn).mpr hkn).resolve_right hKDn
    obtain ⟨pre, st, suf, s, heq, hpre, -, g, hgT, hr, hth, hu, hprem⟩ :=
      first_construction C.split C.payload M.landsOff hsn
        ((M.deduction hnd).sublist (List.take_sublist n acc)) hKU hKDn hon
    have hst : st ∈ acc := List.mem_of_mem_take (by rw [heq]; simp)
    obtain ⟨hpre_take, hpn⟩ := ((hprefix (rest := st :: suf) heq).resolve_right
      (List.cons_ne_nil _ _))
    -- the state the prefix reaches is a part of `t`
    have hsub : s.persistent ⊆ t.persistent := by
      obtain ⟨m, hm, hmt⟩ := steps_split pre (heq ▸ hsn)
      obtain rfl := steps_functional hpre hm
      exact fun _ h => hsubn (hmt.persistent_subset h)
    -- `a` is the canonical arrangement of the construction (N1)
    set args' := (constructionArgs st.valuation g).map registry.theory.normTerm with hargs'
    have hua : a = registry.theory.normTerm (.func g args') := by
      rw [hu]
      exact registry.theory.normFunc_congr g _ _
        (by simp [hargs', List.map_map, Function.comp_def, hidem])
    have hN1 :
        registry.theory.normTerm (.func g args') = registry.theory.acCanon (.func g args') := by
      simpa [deduction, normalApp, hargs'] using Mode.normalApp_of_construction hacc hnd hst hgT hr
    have hlen' : args'.length = Sig.funArity g := by simp [hargs', constructionArgs]
    have hknown' : ∀ k (hk : k < args'.length), Known t args'[k] := fun k hk => by
      have := hprem k (hlen' ▸ hk)
      exact .inl (hsub (by simpa [hargs', constructionArgs] using this))
    have hknownPre : ∀ k (hk : k < args'.length), knownIn pre args'[k] = true := fun k hk => by
      have := hprem k (hlen' ▸ hk)
      exact (known_iff hpre).mp (.inl (by simpa [hargs', constructionArgs] using this))
    have hnorm' : ∀ x ∈ args', registry.theory.normTerm x = x := fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact hidem y
    obtain ⟨bs, hbs⟩ := registry.theory.acCanon_law.head g args'
    by_cases hgn : g = S.neg
    · -- `-(-b)` is `b`, which the run knows
      subst hgn
      obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (hlen'.trans hneg)
      have hbn := hnorm' b (by rw [hb]; simp)
      have hkb : Known t b := by simpa [hb] using hknown' 0 (by simp [hb])
      exact absurd (show Known t (registry.theory.normTerm (.func S.neg [a])) by
        rw [hua, hb, hmod.normTerm_neg_neg hbn]; exact hkb) hk
    by_cases hgz : g = S.zero
    · -- `-zero` is `zero`, a normal application
      subst hgz
      have hnil : args' = [] := List.length_eq_zero_iff.mp (hlen'.trans hzer)
      obtain ⟨blk, t', he, hk'⟩ := Mode.closes_of_normal (args := []) hacc
        hnd hgT (by simp [hzer]) (by simp) (normalApp_of_normal hmod.normTerm_zero)
      refine ⟨blk, t', he, ?_⟩
      rw [hmod.normTerm_zero] at hk'
      rwa [hua, hnil, hmod.normTerm_zero, hmod.normTerm_neg_zero]
    by_cases hga : g = S.add
    · -- `-(b₁ + b₂)` is `-b₁ + -b₂`: the negations, then the closure at `add`
      subst hga
      obtain ⟨b₁, b₂, hb⟩ := List.length_eq_two.mp (hlen'.trans har)
      have hb₁n := hnorm' b₁ (by rw [hb]; simp)
      have hb₂n := hnorm' b₂ (by rw [hb]; simp)
      have hkb₁ : Known t b₁ := by simpa [hb] using hknown' 0 (by simp [hb])
      have hkb₂ : Known t b₂ := by simpa [hb] using hknown' 1 (by simp [hb])
      have hkp₁ : knownIn pre b₁ = true := by simpa [hb] using hknownPre 0 (by simp [hb])
      have hkp₂ : knownIn pre b₂ = true := by simpa [hb] using hknownPre 1 (by simp [hb])
      have hlenacc : pre.length ≤ acc.length := by
        have := congrArg List.length hpre_take
        simp at this
        omega
      -- `-b₁`
      obtain ⟨blk₁, t₁, he₁, hk₁⟩ := ih pre.length hpn (by rw [hpre_take]; exact hkp₁) hacc hnd
        honce hb₁n hkb₁
      obtain ⟨blk₁', t₁', he₁', hle₁, honce₁⟩ := M.filter hacc honce he₁
      have hacc₁ := he₁'.steps hacc
      -- `-b₂`
      obtain ⟨blk₂, t₂, he₂, hk₂⟩ := ih pre.length hpn
        (by rw [List.take_append_of_le_length hlenacc, hpre_take]; exact hkp₂) hacc₁
        he₁'.criterion honce₁ hb₂n (hkb₂.mono he₁'.le.2)
      obtain ⟨blk₂', t₂', he₂', hle₂, honce₂⟩ := M.filter hacc₁ honce₁ he₂
      -- `-b₁ + -b₂`
      obtain ⟨blk₃, t₃, he₃, hk₃⟩ := hadd (args := [registry.theory.normTerm (.func S.neg [b₁]),
          registry.theory.normTerm (.func S.neg [b₂])]) (he₂'.steps hacc₁) he₂'.criterion honce₂
        (by simp [har])
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hidem _, (hk₁.mono hle₁.2).mono he₂'.le.2⟩
          · exact ⟨hidem _, hk₂.mono hle₂.2⟩)
      refine ⟨blk₁' ++ (blk₂' ++ blk₃), t₃, he₁'.trans (he₂'.trans he₃), ?_⟩
      rwa [hua, hb, hmod.normTerm_neg_add hb₁n hb₂n]
    -- any other symbol: `a` is an atom of the sum, whose negation is normal
    exfalso
    refine hN (C.normalApp_neg_atom hmod ha ?_)
    rw [hua, hN1, hbs]
    exact DHGroup.isGAtom_func (fun h => hga h.1) (fun h => hgn h.1) (fun h => hgz h.1)

include hmod hsyms hns in
/-- **The closure at `neg`**, given the closure at `add`. -/
theorem negClosesAt {M : Mode registry D C.tests} (hadd : M.ClosesAt S.add) : M.ClosesAt S.neg := by
  intro acc t args hacc hnd honce hlen hargs
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans (arities S).2.1)
  have ha := hargs a (by simp)
  exact C.negCloses hmod hsyms hns M hadd acc.length
    (by rw [List.take_length]; exact (known_iff hacc).mp ha.2) hacc hnd honce ha.1 ha.2

end Local

namespace Requirements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
  {S : GroupSyms Sig.toGTermSignature} {nf : List (Sig.FunSym × Sig.FunSym)}
  (C : Requirements registry nf)
  (hmod : GroupNormal registry.theory S)
  (hsyms : C.normal.inT S.add = true ∧ C.normal.inT S.neg = true ∧ C.normal.inT S.zero = true)
  (hns : ∀ p ∈ nf, (p.2 = S.add → p.1 = S.add) ∧
    (p.2 = S.neg → p.1 = S.add ∨ p.1 = S.neg) ∧ p.2 ≠ S.zero)

include hmod hsyms hns in
/-- **The core at `neg` and `zero` from the core at the other symbols.** -/
theorem closureCoreSwap_of_at
    (hcore : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.neg ∧ g ≠ S.zero) :
    ClosureCoreSwap registry C.tests := by
  obtain ⟨har, -, hzer⟩ := Local.arities S
  obtain ⟨hne₁, hne₂, hne₃⟩ := Local.symbols_ne S
  have hadd : C.plain.ClosesAt S.add :=
    fun hacc hnd honce hlen hargs =>
      closes_of_coreSwapAt C.normal rfl hacc hnd hsyms.1 hlen hargs honce hcore ⟨hne₁, hne₂⟩
  intro acc g args _
  by_cases hP : g ≠ S.neg ∧ g ≠ S.zero
  · exact hcore acc g args hP
  obtain ⟨blk, hb⟩ := exists_block_of (registry := registry) (D := C.tests) (acc := acc) (g := g)
    (args := args) (H := fun t => normalDeduction C.tests acc ∧ DerivedOnce acc ∧
      C.tests.inT g = true ∧ args.length = Sig.funArity g ∧
      (∀ a ∈ args, registry.theory.normTerm a = a ∧ Known t a) ∧
      C.tests.normalApp g args = false)
    (fun t hacc ⟨hnd, honce, _, hlen, hargs, hN⟩ => by
      rcases not_and_or.mp hP with h | h
      · obtain rfl : g = S.neg := not_not.mp h
        exact C.toLocal.negClosesAt hmod hsyms hns hadd hacc hnd honce hlen hargs
      · obtain rfl : g = S.zero := not_not.mp h
        obtain rfl := List.length_eq_zero_iff.mp (hlen.trans hzer)
        exact absurd hN (by simp [deduction, normalApp_of_normal hmod.normTerm_zero]))
  exact ⟨blk, fun hacc hnd honce hg hlen hargs _ hN _ _ =>
    hb _ hacc ⟨hnd, honce, hg, hlen, hargs, hN⟩⟩

include hmod hsyms hns in
/-- **The criteria are a sound optimization, modulo the cores of the two gaps**, `ClosureGap`'s at the
symbols other than `neg` and `zero`. -/
theorem holds_iff_cores_at (heads : List (TransparentHead registry))
    (h₁ : ClosureCoreSwapAt registry C.tests fun g => g ≠ S.neg ∧ g ≠ S.zero)
    (h₂ : OrderCore registry C.tests heads) (h₃ : FreshNames.Construction registry)
    {φ : TraceFormula Sig} (hb : φ.bridgeableB = true) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry
      (C.criteria (closureGap_of_core C.normal rfl
          (closureCore_of_swap C.normal rfl (C.closureCoreSwap_of_at hmod hsyms hns h₁)))
        (orderGap_of_core C.normal rfl
          C.notFollowsOk
          (fun _ hg _ t keys => admits_one_comm hg t keys) h₂) h₃) :=
  C.holds_iff _ _ h₃ hb

end Requirements

end Tamalean.Metatheory.Theories.NormalForm
