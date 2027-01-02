module

public import Tamalean.Metatheory.Theories.NormalizedEquationalTheory
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Shapes
public import Tamalean.Metatheory.Theory.JoinLaws

/-!
# Theories whose normalizers are tables, united

**A symbol's laws hold in every larger table** (`symbolLaws_mono`): in a table `Q` with every entry
of a lawful table `P` (`HasEntries`), for equations that include `P`'s.  At a symbol of `P`, `Q`
normalizes as `P` does (`top_mono`), since normalization looks up only `P`'s symbols there: a merge
builds its results from them (`merge_mono`).  A term is normal for `Q` when it is for `P` and its
layer atoms are for `Q` (`canon_iff_layerAtoms`).

The union of two tables with no symbol in common (`union`) is larger than both, so it is lawful for
the equations of both (`union_laws`).  So any two theories side by side are a theory
(`NormalizedEquationalTheory.Union`), which unites with a third in turn, and nothing is proved or
checked per pair.

For tables of primitives, the union's normalizer is the join of the two theories' rewrite theories
(`top_union`), whose equations and laws are `join_equations` and `join_laws`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Engine Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization

variable {TSig : GTermSignature}

/-! ## Laws in a larger theory -/

/-- **A merge's laws hold in a larger theory**: for more equations `F`, a larger layer `inT'`, and
the atoms `Q'` that satisfy `Q` and whose layer atoms satisfy `A`. -/
theorem mergeLaws_mono {M : Merge TSig} {E F : Equations TSig} {op u : TSig.FunSym}
    {inT inT' : TSig.FunSym → Bool} {Q Q' A : GTerm TSig → Prop} (hM : MergeLaws M E op u inT Q)
    (hE : E ⊆ F) (hT : ∀ f, inT f = true → inT' f = true)
    (hQ : ∀ t, Q' t ↔ Q t ∧ ∀ v ∈ layerAtoms inT t, A v) : MergeLaws M F op u inT' Q' where
  equal g f h := (hM.equal g f h).mono hE
  closed g f h hg hf hm hc := (hQ h).mpr ⟨hM.closed g f h ((hQ g).mp hg).1 ((hQ f).mp hf).1 hm hc,
    fun v hv => (hM.layer g f h hm hc v hv).elim (((hQ g).mp hg).2 v) (((hQ f).mp hf).2 v)⟩
  key_combine g f h k hg hf := hM.key_combine g f h k ((hQ g).mp hg).1 ((hQ f).mp hf).1
  comm g f hg hf := hM.comm g f ((hQ g).mp hg).1 ((hQ f).mp hf).1
  assoc a b c k ha hb hc := hM.assoc a b c k ((hQ a).mp ha).1 ((hQ b).mp hb).1 ((hQ c).mp hc).1
  atom g f h hg hf := hM.atom g f h ((hQ g).mp hg).1 ((hQ f).mp hf).1
  layer g f h hm hc v hv := by
    obtain ⟨w, hw, hvw⟩ := (mem_layerAtoms_split hT h).mp hv
    exact (hM.layer g f h hm hc w hw).imp (fun hw => (mem_layerAtoms_split hT g).mpr ⟨w, hw, hvw⟩)
      fun hw => (mem_layerAtoms_split hT f).mpr ⟨w, hw, hvw⟩

/-- …and so do those of its negation. -/
theorem negLaws_mono {M : Merge TSig} {neg : GTerm TSig → Option (GTerm TSig)}
    {E F : Equations TSig} {mult inv one : TSig.FunSym} {inT inT' : TSig.FunSym → Bool}
    {Q Q' A : GTerm TSig → Prop} (hN : NegLaws M neg E mult inv one inT Q) (hE : E ⊆ F)
    (hT : ∀ f, inT f = true → inT' f = true)
    (hQ : ∀ t, Q' t ↔ Q t ∧ ∀ v ∈ layerAtoms inT t, A v) :
    NegLaws M neg F mult inv one inT' Q' where
  equal g hg := (hN.equal g hg).mono hE
  cancel g hg hk :=
    let ⟨h, hh, hQh, hkh, hc⟩ := hN.cancel g ((hQ g).mp hg).1 hk
    ⟨h, hh, (hQ h).mpr ⟨hQh, fun v hv => ((hQ g).mp hg).2 v (hN.layer g h hh v hv)⟩, hkh, hc⟩
  layer g h hh _ hv :=
    let ⟨w, hw, hvw⟩ := (mem_layerAtoms_split hT h).mp hv
    (mem_layerAtoms_split hT g).mpr ⟨w, hN.layer g h hh w hw, hvw⟩

/-- …and those of a rule at the root, for the normal terms. -/
theorem rootLaws_mono {P Q : SymbolNormalizer TSig} {E F : Equations TSig} {f : TSig.FunSym}
    {r : List (GTerm TSig) → Option (GTerm TSig)} (hr : RootLaws P E f r) (hE : E ⊆ F)
    (hT : ∀ f, layer P f = true → layer Q f = true)
    (hQ : ∀ t, Canon Q.top t ↔ Canon P.top t ∧ ∀ v ∈ layerAtoms (layer P) t, Canon Q.top v) :
    RootLaws Q F f r where
  equal args t ht := (hr.equal args t ht).mono hE
  normal args t ha ht := (hQ t).mpr ⟨hr.normal args t (fun a hm => ((hQ a).mp (ha a hm)).1) ht,
    fun v hv => let ⟨a, hm, hva⟩ := hr.layer args t ht v hv; ((hQ a).mp (ha a hm)).2 v hva⟩
  layer args t ht _ hv :=
    let ⟨w, hw, hvw⟩ := (mem_layerAtoms_split hT t).mp hv
    let ⟨a, hm, hwa⟩ := hr.layer args t ht w hw
    ⟨a, hm, (mem_layerAtoms_split hT a).mpr ⟨w, hwa, hvw⟩⟩

/-! ## A table in a larger one -/

/-- `Q` has every entry of `P`. -/
def HasEntries (P Q : SymbolNormalizer TSig) : Prop :=
  ∀ f k, P.lookup f = some k → Q.lookup f = some k

section HasEntries

variable {P Q : SymbolNormalizer TSig} {E F rules : Equations TSig}
  (h : LawfulSymbolNormalizer P E rules) (hQ : HasEntries P Q)
include hQ

theorem layer_mono {f : TSig.FunSym} (hf : layer P f = true) : layer Q f = true :=
  let ⟨k, hl⟩ := lookup_of_layer hf
  layer_of_lookup (hQ f k hl)

theorem inTheory_mono {p : GTermPattern TSig} (hp : patInTheory P.isOpaque p = true) :
    patInTheory Q.isOpaque p = true :=
  patInTheory_mono (fun _ hf => by simpa using layer_mono hQ (by simpa using hf)) p hp

theorem baseTop_mono {f : TSig.FunSym} (hf : layer P f = true) : Q.baseTop f = P.baseTop f := by
  obtain ⟨k, hl⟩ := lookup_of_layer hf
  funext args
  rw [baseTop_of_lookup (hQ f k hl), baseTop_of_lookup hl]

theorem evalWith_mono (b : Binding TSig) (p : GTermPattern TSig) :
    patInTheory P.isOpaque p = true → evalWith Q.baseTop b p = evalWith P.baseTop b p := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => intro _; rfl
  | func f ps ih =>
      intro hp
      simp only [patInTheory, Bool.and_eq_true] at hp
      rw [Engine.evalWith, Engine.evalWith, evalWithList_eq, evalWithList_eq, baseTop_mono hQ hp.1,
        List.map_congr_left fun q hq => ih q hq (patInTheoryList_iff.mp hp.2 q hq)]

include h

/-- **A merge that builds its results from the table's symbols** merges and negates alike in the
larger table. -/
theorem merge_mono {f u : TSig.FunSym} {m : Option (MergeForm TSig)} (hm : MergeInTheory P f u m) :
    acMerge Q u m = acMerge P u m ∧ groupNeg Q u m = groupNeg P u m := by
  match m with
  | none | some .cancel | some (.fn _) => exact ⟨rfl, rfl⟩
  | some (.rule R) =>
      have hR := hm _ rfl
      refine ⟨?_, rfl⟩
      simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, MergeRule.toMerge]
      congr 1
      funext a b
      simp only [MergeRule.combine, evalWith_mono hQ _ _ hR]
  | some (.linear g n i s one) =>
      have hg := hm _ rfl
      simp only [patInTheory, Bool.and_eq_true] at hg
      have hs := patInTheoryList_iff.mp hg.2 _ (mem_argPut.mpr (.inl rfl))
      simp only [patInTheory, Bool.and_eq_true] at hs
      obtain ⟨k, hl⟩ := lookup_of_layer hs.1
      refine ⟨by simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge,
        Merge.linear, linBuild, baseTop_mono hQ hg.1, baseTop_mono hQ hs.1], funext fun t => ?_⟩
      simp only [groupNeg, Option.map_some, Option.getD_some, MergeForm.neg, linBuild,
        baseTop_mono hQ hg.1, SymbolNorm.invOf, hl, hQ s k hl]
      cases linSplit g n i one t <;> cases k <;> try rfl
      simp only [baseTop_mono hQ (layer_of_lookup (h.symbols s _ hl).1)]

/-- **A lawful table's symbols are normalized alike in every larger table.** -/
theorem top_mono {f : TSig.FunSym} (hf : layer P f = true) : Q.top f = P.top f := by
  funext args
  obtain ⟨k, hl⟩ := lookup_of_layer hf
  have hl' := hQ f k hl
  cases k with
  | ac u m =>
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ =>
            rw [top_ac hl', top_ac hl, (merge_mono h hQ (h.symbols f _ hl).2.1.2).1]
      · rw [top_ac_of_length hl' hlen, top_ac_of_length hl hlen]
  | group i u m =>
      have hm := merge_mono h hQ (h.symbols f _ hl).2.2.1.2
      by_cases hlen : args.length = 2
      · match args, hlen with
        | [a, b], _ => rw [top_groupM hl', top_groupM hl, hm.1, hm.2]
      · rw [top_group_of_length hl' hlen, top_group_of_length hl hlen]
  | inverse g u =>
      obtain ⟨m, hg⟩ := h.symbols f _ hl
      have hm := merge_mono h hQ (h.symbols g _ hg).2.2.1.2
      by_cases hlen : args.length = 1
      · match args, hlen with
        | [a], _ => rw [top_inverseM hl' (hQ _ _ hg), top_inverseM hl hg, hm.1, hm.2]
      · rw [top_inverse_of_length hl' hlen, top_inverse_of_length hl hlen]
  | kept | acOnly | root _ => rw [top_of_lookup hl', top_of_lookup hl]; rfl
  | ring _ _ _ _ =>
      rw [top_of_lookup hl', top_of_lookup hl]
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl

/-- **A term is normal for the larger table** when it is for the table and its layer atoms are for
the larger one. -/
theorem canon_iff_layerAtoms : ∀ t : GTerm TSig, Canon Q.top t ↔
    Canon P.top t ∧ ∀ v ∈ layerAtoms (layer P) t, Canon Q.top v
  | .fresh _ | .const _ => by simp
  | .func f args => by
      have ih := fun a (_ : a ∈ args) => canon_iff_layerAtoms a
      cases hf : layer P f with
      | false =>
          rw [layerAtoms_func_out hf]
          simp only [List.mem_singleton, forall_eq, iff_and_self]
          exact fun hc => canon_func.mpr ⟨fun a ha => ((ih a ha).mp (canon_args hc a ha)).1,
            top_of_isOpaque (by simpa using hf) args⟩
      | true =>
          rw [canon_func, canon_func, top_mono h hQ hf, layerAtoms_func_in hf]
          simp only [List.mem_flatMap]
          exact ⟨fun ⟨ha, hfix⟩ => ⟨⟨fun a hm => ((ih a hm).mp (ha a hm)).1, hfix⟩,
              fun v ⟨a, hm, hv⟩ => ((ih a hm).mp (ha a hm)).2 v hv⟩,
            fun ⟨⟨ha, hfix⟩, hat⟩ => ⟨fun a hm => (ih a hm).mpr ⟨ha a hm,
              fun v hv => hat v ⟨a, hm, hv⟩⟩, hfix⟩⟩

/-- **A symbol's laws hold in every larger table**, for every larger list of equations. -/
theorem symbolLaws_mono (hE : E ⊆ F) {f : TSig.FunSym} {k : SymbolNorm TSig}
    (hl : P.lookup f = some k) : SymbolLaws Q F f k := by
  have hT := fun f => layer_mono hQ (f := f)
  have hc := canon_iff_layerAtoms h hQ
  match k, h.symbols f k hl with
  | .kept, _ | .acOnly, _ => trivial
  | .ac u m, ⟨⟨hu, hun⟩, ⟨heq, hm⟩, hM⟩ =>
      refine ⟨⟨(congrFun (top_mono h hQ hun) []).trans hu, hT u hun⟩,
        ⟨hE heq, fun e he => inTheory_mono hQ (hm e he)⟩, ?_⟩
      rw [(merge_mono h hQ hm).1]
      exact mergeLaws_mono (A := Canon Q.top) hM hE hT fun t => by
        simp only [CanonAtom, hc t, and_right_comm]
  | .group i u m, ⟨hi, hu, ⟨heq, hm⟩, hM, hN⟩ =>
      have hat (t) : GroupAtom Q.top f i u t ↔
          GroupAtom P.top f i u t ∧ ∀ v ∈ layerAtoms (layer P) t, Canon Q.top v := by
        simp only [GroupAtom, hc t, and_right_comm]
      refine ⟨hQ _ _ hi, hQ _ _ hu,
        ⟨fun e he => hE (heq e he), fun e he => inTheory_mono hQ (hm e he)⟩, ?_⟩
      rw [(merge_mono h hQ hm).1, (merge_mono h hQ hm).2]
      exact ⟨mergeLaws_mono hM hE hT hat, negLaws_mono hN hE hT hat⟩
  | .inverse g u, ⟨m, hg⟩ => exact ⟨m, hQ _ _ hg⟩
  | .ring a n z o, ⟨ha, ho, hd, har, heq⟩ =>
      exact ⟨hQ _ _ ha, hQ _ _ ho, hd, har, fun e he => hE (heq e he)⟩
  | .root r, hr => exact rootLaws_mono hr hE hT hc

/-- **A rule's two sides have one normal form in every larger table.** -/
theorem rules_agree_mono {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ rules)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon Q.top (σ x)) :
    norm Q.top (e.1.eval σ) = norm Q.top (e.2.eval σ) := by
  have hP := fun x => ((canon_iff_layerAtoms h hQ _).mp (hσ x)).1
  have hn := norm_eval_congr (isOpaque := P.isOpaque)
    (fun _ hf => top_mono h hQ (by simpa using hf))
    fun x => (canon_norm_eq (hσ x)).trans (canon_norm_eq (hP x)).symm
  obtain ⟨hl, hr⟩ := h.inTheory e ((h.equations e).mpr (List.mem_append_right _ he))
  rw [hn _ hl, hn _ hr]
  exact h.rules_agree e he σ hP

end HasEntries

/-! ## Two tables side by side -/

/-- **The union of two tables** with no symbol in common. -/
def union (P₁ P₂ : SymbolNormalizer TSig) (h : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup) :
    SymbolNormalizer TSig :=
  ⟨P₁.entries ++ P₂.entries, h⟩

section Join

variable {P₁ P₂ : SymbolNormalizer TSig} {E₁ E₂ rules₁ rules₂ : Equations TSig}
  (h₁ : LawfulSymbolNormalizer P₁ E₁ rules₁) (h₂ : LawfulSymbolNormalizer P₂ E₂ rules₂)
  (hn : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup)

theorem mem_of_not_isOpaque {P : SymbolNormalizer TSig} {f : TSig.FunSym}
    (hf : P.isOpaque f = false) :
    ∃ k, (f, k) ∈ P.entries := by
  cases hl : P.lookup f with
  | none => simp [isOpaque_iff.mpr hl] at hf
  | some k => exact ⟨k, mem_of_lookup hl⟩

include hn in
theorem rtheory_disjoint : (rtheory P₁ E₁ rules₁ h₁).Disjoint (rtheory P₂ E₂ rules₂ h₂) := by
  intro f
  show P₁.isOpaque f = true ∨ P₂.isOpaque f = true
  cases hf₁ : P₁.isOpaque f
  · cases hf₂ : P₂.isOpaque f
    · obtain ⟨k₁, hk₁⟩ := mem_of_not_isOpaque hf₁
      obtain ⟨k₂, hk₂⟩ := mem_of_not_isOpaque hf₂
      rw [List.map_append, List.nodup_append] at hn
      exact absurd rfl (hn.2.2 f (List.mem_map_of_mem (f := (·.1)) hk₁) f
        (List.mem_map_of_mem (f := (·.1)) hk₂))
    · exact .inr rfl
  · exact .inl rfl

/-- A table's symbols are normalized alike in the union, without merges. -/
theorem baseTop_union_left {f : TSig.FunSym} {k : SymbolNorm TSig} (hk : (f, k) ∈ P₁.entries) :
    (union P₁ P₂ hn).baseTop f = P₁.baseTop f := by
  funext args
  rw [baseTop_of_lookup (lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ hk)),
    baseTop_of_lookup (lookup_of_mem hk)]

theorem baseTop_union_right {f : TSig.FunSym} {k : SymbolNorm TSig} (hk : (f, k) ∈ P₂.entries) :
    (union P₁ P₂ hn).baseTop f = P₂.baseTop f := by
  funext args
  rw [baseTop_of_lookup (lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ hk)),
    baseTop_of_lookup (lookup_of_mem hk)]

/-- **The union's normalizer is the join's**, for tables of primitives, whose merges normalize by
their own table's symbols. -/
theorem top_union (hr₁ : ∀ e ∈ P₁.entries, Recognized P₁ e.1 e.2)
    (hr₂ : ∀ e ∈ P₂.entries, Recognized P₂ e.1 e.2) :
    (union P₁ P₂ hn).top = joinTop (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂) := by
  funext f args
  show _ = if P₁.isOpaque f = false then P₁.top f args
    else if P₂.isOpaque f = false then P₂.top f args else .func f args
  cases hl₁ : P₁.lookup f with
  | some k =>
      have hm : (f, k) ∈ (union P₁ P₂ hn).entries := List.mem_append_left _ (mem_of_lookup hl₁)
      rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₁)),
        top_of_lookup hl₁, apply_base_congr hr₁ (mem_of_lookup hl₁)
          fun g _ hg => ⟨baseTop_union_left hn hg,
            lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ hg), lookup_of_mem hg⟩]
  | none =>
      rw [ite_eq_right (by simp [isOpaque_iff.mpr hl₁])]
      cases hl₂ : P₂.lookup f with
      | some k =>
          have hm : (f, k) ∈ (union P₁ P₂ hn).entries :=
            List.mem_append_right _ (mem_of_lookup hl₂)
          rw [top_of_lookup (lookup_of_mem hm), ite_eq_left (isOpaque_of_mem (mem_of_lookup hl₂)),
            top_of_lookup hl₂, apply_base_congr hr₂ (mem_of_lookup hl₂)
              fun g _ hg => ⟨baseTop_union_right hn hg,
                lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ hg),
                lookup_of_mem hg⟩]
      | none =>
          rw [ite_eq_right (by simp [isOpaque_iff.mpr hl₂])]
          cases hl : (union P₁ P₂ hn).lookup f with
          | none => exact top_of_isOpaque (isOpaque_iff.mpr hl) args
          | some k =>
              rcases List.mem_append.mp (mem_of_lookup hl) with hm | hm
              · cases (lookup_of_mem hm).symm.trans hl₁
              · cases (lookup_of_mem hm).symm.trans hl₂

/-- **The join's equations** are, up to order, the two theories'. -/
theorem join_equations (e) :
    e ∈ (RTheory.join (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂)
      (rtheory_disjoint h₁ h₂ hn) (composable h₁) (composable h₂)).equations ↔ e ∈ E₁ ++ E₂ := by
  rw [List.mem_append, ← rtheory_equations h₁ e, ← rtheory_equations h₂ e]
  simp only [RTheory.equations, RTheory.join, acJoin, AC.ACSpec.equations, List.flatMap_append,
    List.mem_append]
  tauto

/-- **The join's laws**, from each theory's facts per symbol: composable, the swap law and the
layer-atom law. -/
theorem join_laws :
    let R := RTheory.join (rtheory P₁ E₁ rules₁ h₁) (rtheory P₂ E₂ rules₂ h₂)
      (rtheory_disjoint h₁ h₂ hn) (composable h₁) (composable h₂)
    R.Composable ∧ R.SwapAtEach ∧ LayerAtomsClosed (fun f => !R.isOpaque f) R.top :=
  ⟨Join.join_composable _ _ _, (Join.join_composable _ _ _).swapAtEach,
    Join.layerAtomsClosed (rtheory_disjoint h₁ h₂ hn) (layerAtomsClosed h₁) (layerAtomsClosed h₂)⟩

end Join

section Union

variable {P₁ P₂ : SymbolNormalizer TSig} (hn : ((P₁.entries ++ P₂.entries).map (·.1)).Nodup)

theorem hasEntries_union_left : HasEntries P₁ (union P₁ P₂ hn) := fun _ _ hl =>
  lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_left _ (mem_of_lookup hl))

theorem hasEntries_union_right : HasEntries P₂ (union P₁ P₂ hn) := fun _ _ hl =>
  lookup_of_mem (P := union P₁ P₂ hn) (List.mem_append_right _ (mem_of_lookup hl))

/-- **Two lawful tables side by side are lawful**, for the equations of both. -/
theorem union_laws {E₁ E₂ rules₁ rules₂ : Equations TSig}
    (h₁ : LawfulSymbolNormalizer P₁ E₁ rules₁) (h₂ : LawfulSymbolNormalizer P₂ E₂ rules₂) :
    LawfulSymbolNormalizer (union P₁ P₂ hn) (E₁ ++ E₂) (rules₁ ++ rules₂) where
  equations e := by
    simp only [List.mem_append, h₁.equations, h₂.equations, SymbolNormalizer.acSpec,
      SymbolNormalizer.acDecls, union, AC.ACSpec.equations, List.filterMap_append,
      List.flatMap_append]
    tauto
  rules_freshFree := by
    simpa [Equations.freshFree] using And.intro h₁.rules_freshFree h₂.rules_freshFree
  inTheory e he := (List.mem_append.mp he).elim
    (fun he => (h₁.inTheory e he).imp (inTheory_mono (hasEntries_union_left hn))
      (inTheory_mono (hasEntries_union_left hn)))
    fun he => (h₂.inTheory e he).imp (inTheory_mono (hasEntries_union_right hn))
      (inTheory_mono (hasEntries_union_right hn))
  symbols f k hk := (List.mem_append.mp (mem_of_lookup hk)).elim
    (fun hm => symbolLaws_mono h₁ (hasEntries_union_left hn) (List.subset_append_left _ _)
      (lookup_of_mem hm))
    fun hm => symbolLaws_mono h₂ (hasEntries_union_right hn) (List.subset_append_right _ _)
      (lookup_of_mem hm)
  rules_agree e he := (List.mem_append.mp he).elim
    (rules_agree_mono h₁ (hasEntries_union_left hn))
    (rules_agree_mono h₂ (hasEntries_union_right hn))

end Union

end Tamalean.Metatheory.Theories.SymbolNormalizer

namespace Tamalean.Metatheory.Theories.NormalizedEquationalTheory
open Tamalean.Engine Tamalean.Metatheory.Theories.SymbolNormalizer

variable (S₁ S₂ : GTermSignature → Type) [NormalizedEquationalTheory S₁]
  [NormalizedEquationalTheory S₂]

/-- **Two theories side by side**: their symbols, the tables' symbols distinct.  Only the engine
unites theories: a model's statements read each of its theories on its own.  Nest a union of many
to the right, which Lean elaborates faster. -/
structure Union (TSig : GTermSignature) where
  /-- the first theory's symbols -/
  left : S₁ TSig
  /-- the second theory's symbols -/
  right : S₂ TSig
  /-- the tables' symbols are distinct -/
  nodup : (((table left).entries ++ (table right).entries).map (·.1)).Nodup

namespace Union

variable {S₁ S₂}

/-- The union of the two tables. -/
abbrev unionTable {TSig : GTermSignature} (S : Union S₁ S₂ TSig) : SymbolNormalizer TSig :=
  union (table S.left) (table S.right) S.nodup

/-- **The equations of the two theories side by side**: one theory's after the other's. -/
instance theory : EquationalTheory (Union S₁ S₂) where
  equations S := EquationalTheory.equations S.left ++ EquationalTheory.equations S.right

/-- **The union's normalizer is the union of the tables**, with the laws of each. -/
instance normalized : NormalizedEquationalTheory (Union S₁ S₂) :=
  .ofSymbolNormalizer (Symbols := Union S₁ S₂) (P := unionTable)
    (rules := fun S => rules S.left ++ rules S.right)
    fun S => union_laws S.nodup (laws S.left) (laws S.right)

/-- **The union's equations are those of the theories it unites.** -/
theorem mem_equations {TSig : GTermSignature} (S : Union S₁ S₂ TSig) (e) :
    e ∈ EquationalTheory.equations S ↔
      e ∈ EquationalTheory.equations S.left ∨ e ∈ EquationalTheory.equations S.right :=
  List.mem_append

end Union

end Tamalean.Metatheory.Theories.NormalizedEquationalTheory
