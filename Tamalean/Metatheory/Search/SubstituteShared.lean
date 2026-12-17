module

public import Tamalean.Engine.Search.RefutationSearch
import Tamalean.Metatheory.Proof.Checker.SubstituteSound
import Tamalean.Metatheory.Normalized.NodeNormalSound

/-!
# The substitution in one pass is the checker's

The search computes the case of `substitute x t` in one pass that shares what it leaves alone and
says itself whether anything changed (`substCtxShared?`, `substituteCase?`), where the checker
maps every constraint (`ctx.map (Constraint.substituteNormal T x t)`, `checkSubstituteReduction`)
and the search compared the case with the context.  This module shows that the two agree, so the
search takes the moves it took and the statements about them carry over by rewriting:

* a pattern, read back, is the pattern with `?x` replaced, and the pass changes it exactly where
  `?x` occurs in it (`substShared?_spec`);
* the pass reads `?x` in a formula without building the list of its metavariables, as the
  checker's `Constraint.mentions` reads it (`formulaAnyMeta_beq`);
* a constraint, read back, is the checker's (`Constraint.substituteShared?_getD`), and the pass
  leaves it alone exactly where the checker does, as `?x` does not occur in `t`
  (`Constraint.substituteShared?_eq_none_iff`): a sort condition, a node's instance and a
  normal-form condition that mention `?x` mention it no more afterwards, in normal form too
  (`mem_metas_normNodeTerm`); a formula is compared with itself, since it may bind `?x`;
* the context, read back, is the checker's map (`substCtxShared?_getD`), and the pass gives
  `none` exactly where the map leaves the context as it is (`substCtxShared?_eq_none_iff`);
* so the case the search takes is the checker's one case, where that case is not the context
  (`substituteCase?_eq_some`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Patterns -/

/-- What the pass says of a pattern: read back, the pattern with `?x` replaced; it changes the
pattern exactly where `?x` occurs; and what it gives mentions `?x` no more, where `t` does not. -/
def SharedSpec (x : TermMetaId) (t : Sig.GTermPattern) (p : Sig.GTermPattern) : Prop :=
  (substShared? x t p).getD p = p.subst (substAt x t) ∧
    (substShared? x t p).isSome = p.metas.contains x ∧
    ∀ p', substShared? x t p = some p' → x ∉ t.metas → x ∉ p'.metas

/-- What the pass says of the patterns of a list, as `SharedSpec` of each. -/
def SharedListSpec (x : TermMetaId) (t : Sig.GTermPattern) (ps : List Sig.GTermPattern) : Prop :=
  (substSharedList? x t ps).getD ps = ps.map (·.subst (substAt x t)) ∧
    (substSharedList? x t ps).isSome = (ps.flatMap (·.metas)).contains x ∧
    ∀ ps', substSharedList? x t ps = some ps' → x ∉ t.metas → ∀ q ∈ ps', x ∉ q.metas

/-- `SharedListSpec` of a list, from `SharedSpec` of each of its patterns. -/
theorem substSharedList?_spec {x : TermMetaId} {t : Sig.GTermPattern} :
    ∀ (ps : List Sig.GTermPattern), (∀ q ∈ ps, SharedSpec x t q) → SharedListSpec x t ps
  | [], _ => by simp [SharedListSpec, substSharedList?]
  | p :: ps, h => by
      obtain ⟨hg, hs, hn⟩ := h p List.mem_cons_self
      obtain ⟨ihg, ihs, ihn⟩ :=
        substSharedList?_spec ps fun q hq => h q (List.mem_cons_of_mem _ hq)
      -- an unchanged pattern does not mention `?x`
      have hp0 : substShared? x t p = none → x ∉ p.metas := fun h0 hx => by
        rw [h0] at hs
        simp [hx] at hs
      have hps0 : substSharedList? x t ps = none → ∀ q ∈ ps, x ∉ q.metas := fun h0 q hq hx => by
        have hc : (ps.flatMap (·.metas)).contains x = true := by
          simpa using ⟨q, hq, hx⟩
        rw [← ihs, h0] at hc
        cases hc
      refine ⟨?_, ?_, ?_⟩
      · rw [substSharedList?.eq_2, List.map_cons]
        cases hp : substShared? x t p <;> cases hps : substSharedList? x t ps <;>
          simp only [hp, hps, Option.getD_none, Option.getD_some] at hg ihg ⊢ <;>
          rw [← hg, ← ihg]
      · rw [substSharedList?.eq_2, List.flatMap_cons, List.contains_append, ← hs, ← ihs]
        cases substShared? x t p <;> cases substSharedList? x t ps <;> rfl
      · intro ps' hps' hxt q hq
        rw [substSharedList?.eq_2] at hps'
        cases hp : substShared? x t p <;> cases hps : substSharedList? x t ps <;>
          simp only [hp, hps, Option.some.injEq, reduceCtorEq] at hps' <;> subst hps' <;>
          rcases List.mem_cons.mp hq with rfl | hq
        · exact hp0 hp
        · exact ihn _ hps hxt q hq
        · exact hn _ hp hxt
        · exact hps0 hps q hq
        · exact hn _ hp hxt
        · exact ihn _ hps hxt q hq

/-- **The pass on a pattern**: read back, the pattern with `?x` replaced by `t`
(`GTerm.subst`, `substAt`); it changes the pattern exactly where `?x` occurs in it; and,
where `?x` does not occur in `t`, what it gives does not mention `?x`. -/
theorem substShared?_spec (x : TermMetaId) (t : Sig.GTermPattern) (p : Sig.GTermPattern) :
    SharedSpec x t p := by
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      by_cases hm : m = x
      · subst hm
        refine ⟨by simp [substShared?, substAt], by simp [substShared?], fun p' hp' hxt => ?_⟩
        simp only [substShared?, ite_true, Option.some.injEq] at hp'
        exact hp' ▸ hxt
      · refine ⟨by simp [substShared?, substAt, hm], ?_, fun p' hp' _ => by
          simp [substShared?, hm] at hp'⟩
        simp only [substShared?, hm, ite_false, Option.isSome_none, GTermPattern.metas_metaVar]
        simp [Ne.symm hm]
  | fresh n => exact ⟨by simp [substShared?], by simp [substShared?], by simp [substShared?]⟩
  | const s => exact ⟨by simp [substShared?], by simp [substShared?], by simp [substShared?]⟩
  | func f args ih =>
      obtain ⟨hg, hs, hn⟩ := substSharedList?_spec args ih
      refine ⟨?_, ?_, ?_⟩
      · rw [substShared?.eq_4, GTermPattern.subst_func, ← hg]
        cases substSharedList? x t args <;> rfl
      · rw [substShared?.eq_4, GTermPattern.metas_func, ← hs]
        cases substSharedList? x t args <;> rfl
      · intro p' hp' hxt hx
        rw [substShared?.eq_4] at hp'
        cases hl : substSharedList? x t args with
        | none => simp [hl] at hp'
        | some l =>
            simp only [hl, Option.map_some, Option.some.injEq] at hp'
            subst hp'
            simp only [GTermPattern.metas_func, List.mem_flatMap] at hx
            obtain ⟨q, hq, hxq⟩ := hx
            exact hn l hl hxt q hq hxq

/-- A metavariable of a list's patterns, as `List.contains` and `List.any` read it. -/
theorem flatMap_metas_contains (ps : List Sig.GTermPattern) (x : TermMetaId) :
    (ps.flatMap (·.metas)).contains x = ps.any (·.metas.contains x) := by
  rw [Bool.eq_iff_iff]
  simp

/-! ## Reading a metavariable without building the list -/

/-- `patAnyMeta (· == x)` reads `?x` among the pattern's metavariables. -/
theorem patAnyMeta_beq_iff (x : TermMetaId) (p : Sig.GTermPattern) :
    patAnyMeta (· == x) p = true ↔ x ∈ p.metas := by
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      simp only [patAnyMeta, beq_iff_eq, GTermPattern.metas_metaVar, List.mem_singleton]
      exact eq_comm
  | fresh n => simp [patAnyMeta]
  | const s => simp [patAnyMeta]
  | func f args ih =>
      simp only [patAnyMeta, GTermPattern.metas_func, List.mem_flatMap]
      clear f
      induction args with
      | nil => simp [patAnyMetaList]
      | cons q qs ihl =>
          simp only [patAnyMetaList, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp,
            ih q List.mem_cons_self, ihl fun r hr => ih r (List.mem_cons_of_mem _ hr)]

/-- `patAnyMetaList (· == x)` reads `?x` among the metavariables of the list's patterns. -/
theorem patAnyMetaList_beq_iff (x : TermMetaId) (ps : List Sig.GTermPattern) :
    patAnyMetaList (· == x) ps = true ↔ ∃ q ∈ ps, x ∈ q.metas := by
  induction ps with
  | nil => simp [patAnyMetaList]
  | cons q qs ih =>
      simp only [patAnyMetaList, Bool.or_eq_true, patAnyMeta_beq_iff, ih, List.mem_cons,
        exists_eq_or_imp]

/-- **`formulaAnyMeta (· == x)` is `φ.termMetas.contains x`**: `?x` among the formula's
metavariables, bound ones included, read without building them. -/
theorem formulaAnyMeta_beq (x : TermMetaId) (φ : NNFFormula Sig) :
    formulaAnyMeta (· == x) φ = φ.termMetas.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  induction φ with
  | tt => simp [formulaAnyMeta, NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
  | ff => simp [formulaAnyMeta, NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
  | atom b a =>
      have hneg : ∀ ψ : TraceFormula Sig, (TraceFormula.neg ψ).termMetas = ψ.termMetas :=
        fun _ => rfl
      cases b <;> cases a with
      | action A i =>
          cases A <;>
            simp [formulaAnyMeta, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
              TraceFormula.termMetas, hneg, patAnyMeta_beq_iff, patAnyMetaList_beq_iff]
      | _ =>
          simp [formulaAnyMeta, NNFFormula.termMetas, NNFFormula.toTrace, FormulaAtom.toTrace,
            TraceFormula.termMetas, hneg, patAnyMeta_beq_iff]
  | and l r ihl ihr | or l r ihl ihr =>
      simp only [formulaAnyMeta, Bool.or_eq_true, ihl, ihr]
      simp [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]
  | allM _ _ b ih | exM _ _ b ih | allT _ b ih | exT _ b ih =>
      simp only [formulaAnyMeta, ih]
      simp [NNFFormula.termMetas, NNFFormula.toTrace, TraceFormula.termMetas]

/-! ## Constraints -/

/-- A normal-form condition is in normal form as it is. -/
theorem toNormal_irreducible (T : GTheory Sig) (p : Sig.GTermPattern) :
    (Constraint.irreducible p).toNormal T = .irreducible p := by
  simp [Constraint.toNormal, Constraint.argwiseOnly]

/-- A normal-form condition up to the arrangement of AC factors is in normal form as it is. -/
theorem toNormal_irreducibleAC (T : GTheory Sig) (p : Sig.GTermPattern) :
    (Constraint.irreducibleAC p).toNormal T = .irreducibleAC p := by
  simp [Constraint.toNormal, Constraint.argwiseOnly]

/-- **The pass on a constraint, read back, is the checker's substitution**
(`Constraint.substituteNormal`). -/
theorem Constraint.substituteShared?_getD (T : GTheory Sig) (x : TermMetaId)
    (t : Sig.GTermPattern) (c : Constraint Sig) :
    (c.substituteShared? T x t).getD c = c.substituteNormal T x t := by
  cases c with
  | formula φ =>
      by_cases hm : φ.termMetas.contains x = true
      · cases hf : substFormula? x t φ with
        | none =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
              Constraint.mentions, Constraint.substitute?, hm, hf, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
        | some ψ =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
              Constraint.mentions, Constraint.substitute?, hm, hf, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Option.map_some]
            generalize (if T.constructorStructural = true then Constraint.formula ψ
              else (Constraint.formula ψ).toNormal T) = c'
            by_cases he : (c' == Constraint.formula φ) = true
            · simp only [he, ↓reduceIte, Option.getD_none]
              exact (beq_iff_eq.mp he).symm
            · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      · have hm' : φ.termMetas.contains x = false := by simpa using hm
        simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
          Constraint.mentions, hm', Bool.not_false, ↓reduceIte, Option.getD_none]
  | solved φ =>
      by_cases hm : φ.termMetas.contains x = true
      · cases hf : substFormula? x t φ with
        | none =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
              Constraint.mentions, Constraint.substitute?, hm, hf, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
        | some ψ =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
              Constraint.mentions, Constraint.substitute?, hm, hf, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, Option.map_some]
            generalize (if T.constructorStructural = true then Constraint.solved ψ
              else (Constraint.solved ψ).toNormal T) = c'
            by_cases he : (c' == Constraint.solved φ) = true
            · simp only [he, ↓reduceIte, Option.getD_none]
              exact (beq_iff_eq.mp he).symm
            · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      · have hm' : φ.termMetas.contains x = false := by simpa using hm
        simp only [Constraint.substituteShared?, formulaAnyMeta_beq, Constraint.substituteNormal,
          Constraint.mentions, hm', Bool.not_false, ↓reduceIte, Option.getD_none]
  | termCondition k =>
      cases k with
      | isFresh a =>
          obtain ⟨hg, hs, -⟩ := substShared?_spec x t a
          cases h : substShared? x t a with
          | none =>
              rw [h] at hs
              simp only [Constraint.substituteShared?, Constraint.substituteNormal,
                Constraint.mentions, GTermCondition.metas, h, ← hs, Option.isSome_none,
                Option.map_none, Bool.not_false, ↓reduceIte, Option.getD_none]
          | some a' =>
              rw [h] at hs hg
              simp only [Option.getD_some] at hg
              simp only [Constraint.substituteShared?, Constraint.substituteNormal,
                Constraint.mentions, GTermCondition.metas, h, ← hs, Option.isSome_some,
                Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
                Constraint.substitute?, GTermCondition.subst, hg]
      | isConst a =>
          obtain ⟨hg, hs, -⟩ := substShared?_spec x t a
          cases h : substShared? x t a with
          | none =>
              rw [h] at hs
              simp only [Constraint.substituteShared?, Constraint.substituteNormal,
                Constraint.mentions, GTermCondition.metas, h, ← hs, Option.isSome_none,
                Option.map_none, Bool.not_false, ↓reduceIte, Option.getD_none]
          | some a' =>
              rw [h] at hs hg
              simp only [Option.getD_some] at hg
              simp only [Constraint.substituteShared?, Constraint.substituteNormal,
                Constraint.mentions, GTermCondition.metas, h, ← hs, Option.isSome_some,
                Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
                Constraint.substitute?, GTermCondition.subst, hg]
  | node s n =>
      obtain ⟨hg, hs, -⟩ := substSharedList?_spec n.inst fun q _ => substShared?_spec x t q
      rw [flatMap_metas_contains] at hs
      cases h : substSharedList? x t n.inst with
      | none =>
          rw [h] at hs
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Option.isSome_none,
            Option.map_none, Bool.not_false, ↓reduceIte, Option.getD_none]
      | some l =>
          rw [h] at hs hg
          simp only [Option.getD_some] at hg
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Option.isSome_some,
            Option.map_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
            Constraint.substitute?, Node.subst, hg]
  | edge => simp [Constraint.substituteShared?, Constraint.substituteNormal, Constraint.mentions]
  | chain => simp [Constraint.substituteShared?, Constraint.substituteNormal, Constraint.mentions]
  | last => simp [Constraint.substituteShared?, Constraint.substituteNormal, Constraint.mentions]
  | irreducible p =>
      obtain ⟨hg, hs, -⟩ := substShared?_spec x t p
      cases h : substShared? x t p with
      | none =>
          rw [h] at hs
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Option.isSome_none, Bool.not_false, ↓reduceIte,
            Option.getD_none]
      | some p' =>
          rw [h] at hs hg
          simp only [Option.getD_some] at hg
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Constraint.substitute?, hg]
          cases evalNormal T t <;> simp [toNormal_irreducible]
  | irreducibleAC p =>
      obtain ⟨hg, hs, -⟩ := substShared?_spec x t p
      cases h : substShared? x t p with
      | none =>
          rw [h] at hs
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Option.isSome_none, Bool.not_false, ↓reduceIte,
            Option.getD_none]
      | some p' =>
          rw [h] at hs hg
          simp only [Option.getD_some] at hg
          simp only [Constraint.substituteShared?, Constraint.substituteNormal,
            Constraint.mentions, h, ← hs, Constraint.substitute?, hg]
          cases evalNormal T t <;> simp [toNormal_irreducibleAC]

/-- A sort condition `isFresh`, as the checker writes it after a substitution: in normal form
where that changes it, with a pattern that mentions only metavariables of the one written. -/
theorem norm_isFresh (T : GTheory Sig) (a : Sig.GTermPattern) :
    ∃ q : Sig.GTermPattern,
      (if T.constructorStructural then Constraint.termCondition (.isFresh a)
        else (Constraint.termCondition (.isFresh a)).toNormal T) =
        .termCondition (.isFresh q) ∧ ∀ m ∈ q.metas, m ∈ a.metas := by
  split
  · exact ⟨a, rfl, fun _ h => h⟩
  · simp only [Constraint.toNormal]
    split
    · exact ⟨a, rfl, fun _ h => h⟩
    · exact ⟨normNodeTerm T a, rfl, fun _ h => mem_metas_normNodeTerm T h⟩

/-- `norm_isFresh`, for `isConst`. -/
theorem norm_isConst (T : GTheory Sig) (a : Sig.GTermPattern) :
    ∃ q : Sig.GTermPattern,
      (if T.constructorStructural then Constraint.termCondition (.isConst a)
        else (Constraint.termCondition (.isConst a)).toNormal T) =
        .termCondition (.isConst q) ∧ ∀ m ∈ q.metas, m ∈ a.metas := by
  split
  · exact ⟨a, rfl, fun _ h => h⟩
  · simp only [Constraint.toNormal]
    split
    · exact ⟨a, rfl, fun _ h => h⟩
    · exact ⟨normNodeTerm T a, rfl, fun _ h => mem_metas_normNodeTerm T h⟩

/-- A node, as the checker writes it after a substitution: in normal form where that changes it,
with an instance whose patterns mention only metavariables of the instance written. -/
theorem norm_node (T : GTheory Sig) (s : TimeMetaId) (n : Node Sig)
    (inst : List Sig.GTermPattern) :
    ∃ l : List Sig.GTermPattern,
      (if T.constructorStructural then Constraint.node s { n with inst }
        else (Constraint.node s { n with inst }).toNormal T) =
        .node s { n with inst := l } ∧ ∀ q ∈ l, ∀ m ∈ q.metas, ∃ q' ∈ inst, m ∈ q'.metas := by
  split
  · exact ⟨inst, rfl, fun q hq _ hm => ⟨q, hq, hm⟩⟩
  · simp only [Constraint.toNormal]
    split
    · exact ⟨inst, rfl, fun q hq _ hm => ⟨q, hq, hm⟩⟩
    · refine ⟨inst.map (normNodeTerm T), rfl, fun q hq m hm => ?_⟩
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact ⟨q', hq', mem_metas_normNodeTerm T hm⟩

/-- **Where the pass changes a constraint, the constraint changes**: where `?x` does not occur in
`t`, a sort condition, a node's instance and a normal-form condition that mention `?x` mention it
no more, and a formula is compared with itself. -/
theorem Constraint.substituteShared?_ne {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c c' : Constraint Sig} (hxt : x ∉ t.metas)
    (h : c.substituteShared? T x t = some c') : c' ≠ c := by
  -- a pattern the pass changes mentions `?x`, and what it gives does not
  have hpat : ∀ {a a' : Sig.GTermPattern}, substShared? x t a = some a' →
      x ∈ a.metas ∧ x ∉ a'.metas := fun {a a'} ha => by
    obtain ⟨-, hs, hn⟩ := substShared?_spec x t a
    rw [ha] at hs
    exact ⟨by simpa using hs.symm, hn a' ha hxt⟩
  cases c with
  | formula φ =>
      by_cases hm : φ.termMetas.contains x = true
      · cases hf : substFormula? x t φ with
        | none =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm, hf, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, reduceCtorEq] at h
        | some ψ =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm, hf, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at h
            generalize (if T.constructorStructural = true then Constraint.formula ψ
              else (Constraint.formula ψ).toNormal T) = c'' at h
            by_cases he : (c'' == Constraint.formula φ) = true
            · simp [he] at h
            · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              exact fun heq => he (beq_iff_eq.mpr heq)
      · have hm' : φ.termMetas.contains x = false := by simpa using hm
        simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm', Bool.not_false,
          ↓reduceIte, reduceCtorEq] at h
  | solved φ =>
      by_cases hm : φ.termMetas.contains x = true
      · cases hf : substFormula? x t φ with
        | none =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm, hf, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, reduceCtorEq] at h
        | some ψ =>
            simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm, hf, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at h
            generalize (if T.constructorStructural = true then Constraint.solved ψ
              else (Constraint.solved ψ).toNormal T) = c'' at h
            by_cases he : (c'' == Constraint.solved φ) = true
            · simp [he] at h
            · simp only [he, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
              subst h
              exact fun heq => he (beq_iff_eq.mpr heq)
      · have hm' : φ.termMetas.contains x = false := by simpa using hm
        simp only [Constraint.substituteShared?, formulaAnyMeta_beq, hm', Bool.not_false,
          ↓reduceIte, reduceCtorEq] at h
  | termCondition k =>
      cases k with
      | isFresh a =>
          simp only [Constraint.substituteShared?] at h
          cases ha : substShared? x t a with
          | none => simp [ha] at h
          | some a' =>
              simp only [ha, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨hx, hx'⟩ := hpat ha
              obtain ⟨q, hq, hqm⟩ := norm_isFresh T a'
              rw [hq]
              intro heq
              cases heq
              exact hx' (hqm x hx)
      | isConst a =>
          simp only [Constraint.substituteShared?] at h
          cases ha : substShared? x t a with
          | none => simp [ha] at h
          | some a' =>
              simp only [ha, Option.map_some, Option.some.injEq] at h
              subst h
              obtain ⟨hx, hx'⟩ := hpat ha
              obtain ⟨q, hq, hqm⟩ := norm_isConst T a'
              rw [hq]
              intro heq
              cases heq
              exact hx' (hqm x hx)
  | node s n =>
      obtain ⟨-, hs, hn⟩ := substSharedList?_spec n.inst fun q _ => substShared?_spec x t q
      simp only [Constraint.substituteShared?] at h
      cases hl : substSharedList? x t n.inst with
      | none => simp [hl] at h
      | some inst =>
          simp only [hl, Option.map_some, Option.some.injEq] at h
          subst h
          rw [hl] at hs
          obtain ⟨q, hq, hxq⟩ : ∃ q ∈ n.inst, x ∈ q.metas := by
            have := hs.symm
            simpa using this
          obtain ⟨l, hl', hlm⟩ := norm_node T s n inst
          rw [hl']
          intro heq
          have hle : l = n.inst := congrArg Node.inst (Constraint.node.inj heq).2
          subst hle
          obtain ⟨q', hq', hxq'⟩ := hlm q hq x hxq
          exact hn inst hl hxt q' hq' hxq'
  | edge => simp [Constraint.substituteShared?] at h
  | chain => simp [Constraint.substituteShared?] at h
  | last => simp [Constraint.substituteShared?] at h
  | irreducible p =>
      simp only [Constraint.substituteShared?] at h
      cases hp : substShared? x t p with
      | none => simp [hp] at h
      | some p' =>
          simp only [hp] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hx, hx'⟩ := hpat hp
            intro heq
            cases heq
            exact hx' hx
          · cases h
  | irreducibleAC p =>
      simp only [Constraint.substituteShared?] at h
      cases hp : substShared? x t p with
      | none => simp [hp] at h
      | some p' =>
          simp only [hp] at h
          split at h
          · simp only [Option.some.injEq] at h
            subst h
            obtain ⟨hx, hx'⟩ := hpat hp
            intro heq
            cases heq
            exact hx' hx
          · cases h

/-- **The pass leaves a constraint alone exactly where the checker's substitution does**, where
`?x` does not occur in `t`. -/
theorem Constraint.substituteShared?_eq_none_iff {T : GTheory Sig} {x : TermMetaId}
    {t : Sig.GTermPattern} {c : Constraint Sig} (hxt : x ∉ t.metas) :
    c.substituteShared? T x t = none ↔ c.substituteNormal T x t = c := by
  rw [← Constraint.substituteShared?_getD]
  cases h : c.substituteShared? T x t with
  | none => simp
  | some c' =>
      simp only [Option.getD_some, reduceCtorEq, false_iff]
      exact Constraint.substituteShared?_ne hxt h

/-! ## Contexts -/

/-- **The pass on a context, read back, is the checker's map** (`Constraint.substituteNormal`). -/
theorem substCtxShared?_getD (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    ∀ ctx : Ctx Sig,
      (substCtxShared? T x t ctx).getD ctx = ctx.map (Constraint.substituteNormal T x t)
  | [] => rfl
  | c :: cs => by
      have hc := Constraint.substituteShared?_getD T x t c
      have ih := substCtxShared?_getD T x t cs
      rw [substCtxShared?.eq_2, List.map_cons, ← hc, ← ih]
      cases c.substituteShared? T x t <;> cases substCtxShared? T x t cs <;> rfl

/-- **The pass gives `none` exactly where the checker's map leaves the context as it is**, where
`?x` does not occur in `t`. -/
theorem substCtxShared?_eq_none_iff {T : GTheory Sig} {x : TermMetaId} {t : Sig.GTermPattern}
    (hxt : x ∉ t.metas) :
    ∀ ctx : Ctx Sig,
      substCtxShared? T x t ctx = none ↔ ctx.map (Constraint.substituteNormal T x t) = ctx
  | [] => by simp [substCtxShared?]
  | c :: cs => by
      have hc := Constraint.substituteShared?_eq_none_iff (T := T) (c := c) hxt
      have ih := substCtxShared?_eq_none_iff (T := T) hxt cs
      rw [substCtxShared?.eq_2, List.map_cons, List.cons.injEq, ← hc, ← ih]
      cases c.substituteShared? T x t <;> cases substCtxShared? T x t cs <;> simp

/-! ## The case the search takes -/

/-- **The drop leaves a context as long only where it leaves it as it is.** -/
theorem dropDefinition_eq_of_length {x : TermMetaId} {t : Sig.GTermPattern} {C : Ctx Sig}
    (h : (dropDefinition x t C).length = C.length) : dropDefinition x t C = C := by
  rcases dropDefinition_cases x t C with he | ⟨he, -⟩
  · exact he
  · rw [he] at h ⊢
    exact List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp h)

/-- The drop of a context that differs from `D` and is as long as `D` is not `D`. -/
theorem dropDefinition_ne {x : TermMetaId} {t : Sig.GTermPattern} {C D : Ctx Sig}
    (hne : C ≠ D) (hlen : C.length = D.length) : dropDefinition x t C ≠ D := by
  intro heq
  have hl : (dropDefinition x t C).length = C.length := by rw [heq, hlen]
  exact hne ((dropDefinition_eq_of_length hl).symm.trans heq)

/-- **The case the search takes is the checker's one case, where that case is not the context**:
`substituteCase?` gives `c` exactly where `checkSubstituteReduction` gives the one case `c` and `c`
differs from the context, as the search compared them. -/
theorem substituteCase?_eq_some {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {next : Supply} {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {pos : Nat} {c : Supply × Ctx Sig} :
    substituteCase? registry next ctx x t pos = some c ↔
      checkSubstituteReduction registry next ctx x t pos = some [c] ∧ c.2 ≠ ctx := by
  rw [checkSubstituteReduction_eq]
  unfold substituteCase?
  simp only [any_getElem?_or_any]
  by_cases hocc : t.metas.contains x = true
  · simp only [hocc, ↓reduceIte, reduceCtorEq, false_and]
  · have hxt : x ∉ t.metas := by simpa using hocc
    simp only [hocc, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : ctx.any (isSubstEquation x t) = true
    · simp only [hd, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true]
      have hnone := substCtxShared?_eq_none_iff (T := registry.theory) hxt ctx
      have hget := substCtxShared?_getD registry.theory x t ctx
      cases h : substCtxShared? registry.theory x t ctx with
      | none =>
          rw [h] at hget
          simp only [Option.getD_none] at hget
          rw [← hget]
          dsimp only
          split
          · rename_i hl
            simp only [beq_iff_eq] at hl
            simp only [reduceCtorEq, false_iff, not_and, not_not]
            rintro rfl
            exact dropDefinition_eq_of_length hl
          · rename_i hl
            simp only [beq_iff_eq] at hl
            simp only [Option.some.injEq]
            constructor
            · rintro rfl
              exact ⟨rfl, fun he => hl (by simp only at he; rw [he])⟩
            · rintro ⟨rfl, -⟩
              rfl
      | some c' =>
          rw [h] at hget hnone
          simp only [Option.getD_some] at hget
          simp only [reduceCtorEq, false_iff] at hnone
          simp only [Option.some.injEq]
          have hlen : c'.length = ctx.length := by rw [hget, List.length_map]
          constructor
          · rintro rfl
            refine ⟨by rw [hget], dropDefinition_ne ?_ hlen⟩
            rw [hget]
            exact hnone
          · rintro ⟨rfl, -⟩
            rw [hget]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : ctx.any (hasSubstEquationBelow registry.theory x t) = true
      · simp only [hb, ↓reduceIte, substCtxShared?_getD, Option.some.injEq, List.cons.injEq,
          and_true]
        split
        · rename_i hif
          simp only [Bool.and_eq_true, beq_iff_eq] at hif
          simp only [reduceCtorEq, false_iff, not_and, not_not]
          rintro rfl
          exact hif.2
        · rename_i hif
          simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hif
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨rfl, fun he => by simp only at he; exact hif (by rw [he]) he⟩
          · rintro ⟨rfl, -⟩
            rfl
      · simp [hb]

end Tamalean.Metatheory.Refutation.Search
