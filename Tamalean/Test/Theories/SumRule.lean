module

public import Tamalean.Metatheory.Theories.SymbolNormalizer
public import Tamalean.Metatheory.Theories.SymbolNormalizer.TableParts

/-!
# A sum whose merge is a rule, as a theory a model supplies

Ballots for one candidate add up by adding their weights: `bsum` is associative and commutative
with the unit `bnone`, and two ballots for one candidate merge by the rule

    bsum(ballot(x, z), ballot(y, z)) ⇒ ballot(wadd(x, y), z)

with `ballot` kept and `wadd` associative and commutative with the unit `wzero`.  The table gives
`bsum` the merge as a rule (`MergeForm.rule`), which a model supplies with `with_theories`; the
search splits a sum at `bsum` on the rule's case (`SymbolNormalizer.ruleCase`).

A merge by a rule is no primitive of the builder, so its laws are the theory's to prove.  This rule
merges as the linear merge into `ballot` does, so the laws are those of the table with that merge
(`linearTable`), whose laws are the builder's: the two tables normalize alike and their merges have
one key and merge alike two atoms with one key.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.SumRule

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer
open Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open GTermPattern (x y z)

variable {TSig : GTermSignature}

/-- The five symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  ballot : TSig.FunSym
  bsum : TSig.FunSym
  bnone : TSig.FunSym
  wadd : TSig.FunSym
  wzero : TSig.FunSym
  distinct : [ballot, bsum, bnone, wadd, wzero].Nodup
  arities : [ballot, bsum, bnone, wadd, wzero].map TSig.funArity = [2, 2, 0, 2, 0]

def ballot : Decl := ⟨"ballot", 2⟩
def bsum : Decl := ⟨"bsum", 2⟩
def bnone : Decl := ⟨"bnone", 0⟩
def wadd : Decl := ⟨"wadd", 2⟩
def wzero : Decl := ⟨"wzero", 0⟩

/-- **The theory**: AC for `bsum` and `wadd`, their units, and the merge. -/
def theory : Theory where
  decls := [ballot, bsum, bnone, wadd, wzero]
  equations := Theories.AC.equations bsum.sym ++ Theories.AC.equations wadd.sym ++
    [(.func bsum.sym [x, .func bnone.sym []], x),
      (.func bsum.sym [.func ballot.sym [x, z], .func ballot.sym [y, z]],
        .func ballot.sym [.func wadd.sym [x, y], z]),
      (.func wadd.sym [x, .func wzero.sym []], x)]

/-- The theory over its symbols, for the engine. -/
instance equationalTheory : EquationalTheory Symbols where
  equations S := Theories.AC.equations S.bsum ++ Theories.AC.equations S.wadd ++
    [(.func S.bsum [x, .func S.bnone []], x),
      (.func S.bsum [.func S.ballot [x, z], .func S.ballot [y, z]],
        .func S.ballot [.func S.wadd [x, y], z]),
      (.func S.wadd [x, .func S.wzero []], x)]

/-- In a model with the theory, its five declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ ballot.sym, ρ bsum.sym, ρ bnone.sym, ρ wadd.sym, ρ wzero.sym,
      ι.nodup_map (l := [ballot.sym, bsum.sym, bnone.sym, wadd.sym, wzero.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

variable (S : Symbols TSig)

/-- **The merge, as a rule.** -/
def mergeRule : MergeRule TSig :=
  ⟨.func S.ballot [x, z], .func S.ballot [y, z], .func S.ballot [.func S.wadd [x, y], z]⟩

/-- **The normalizer, per symbol.** -/
def perSymbol : SymbolNormalizer TSig where
  entries := [(S.ballot, .kept), (S.bsum, .ac S.bnone (some (.rule (mergeRule S)))),
    (S.bnone, .kept), (S.wadd, .ac S.wzero none), (S.wzero, .kept)]
  nodup := S.distinct

/-- The table with the merge as a linear one. -/
def linearTable : SymbolNormalizer TSig where
  entries := [(S.ballot, .kept), (S.bsum, .ac S.bnone (some (.linear S.ballot 2 0 S.wadd none))),
    (S.bnone, .kept), (S.wadd, .ac S.wzero none), (S.wzero, .kept)]
  nodup := S.distinct

theorem linearTable_laws :
    LawfulSymbolNormalizer (linearTable S) (EquationalTheory.equations S) := by
  symbol_normalizer_laws [linearTable, GTermPattern.x, GTermPattern.y, GTermPattern.z,
    GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id, linPats, argPut]

/-! ## The two merges agree -/

section Merges

variable {M M' : Merge TSig}

theorem ins_congr (hk : ∀ t, M.key t = M'.key t)
    (hc : ∀ g f, Mergeable M g f → M.combine g f = M'.combine g f) (f : GTerm TSig) :
    ∀ R : List (GTerm TSig), M.ins f R = M'.ins f R
  | [] => rfl
  | g :: gs => by
      have hm : M.mergeable g f = M'.mergeable g f := by simp [Merge.mergeable, hk]
      simp only [Merge.ins, hm]
      split
      · next hg => rw [hc g f (mergeable_iff.mp (hm ▸ hg))]
      · rw [ins_congr hk hc f gs]

theorem sum_congr (hk : ∀ t, M.key t = M'.key t)
    (hc : ∀ g f, Mergeable M g f → M.combine g f = M'.combine g f) (op u : TSig.FunSym)
    (a b : GTerm TSig) : M.sum op u a b = M'.sum op u a b := by
  have hi : M.ins = M'.ins := funext fun f => funext (ins_congr hk hc f)
  simp only [Merge.sum, hi]

/-- **Merges with one key that merge alike two atoms with one key have the same laws.** -/
theorem mergeLaws_congr {E : Equations TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool}
    {Q : GTerm TSig → Prop} (hk : ∀ t, M.key t = M'.key t)
    (hc : ∀ g f, Mergeable M g f → M.combine g f = M'.combine g f)
    (hM : MergeLaws M E op u inT Q) : MergeLaws M' E op u inT Q := by
  have hmg : ∀ {g f}, Mergeable M' g f → Mergeable M g f := fun ⟨k, h₁, h₂⟩ =>
    ⟨k, (hk _).trans h₁, (hk _).trans h₂⟩
  have hc' : ∀ {g f}, Mergeable M' g f → M'.combine g f = M.combine g f := fun h =>
    (hc _ _ (hmg h)).symm
  -- a merge of two atoms of the key `k` has it
  have hop : ∀ {a b k} (o : Option (GTerm TSig)), Q a → M.key a = some k →
      (∀ r, o = some r → M.key r = some k) → M.key b = some k →
      oplus M' o (some b) = oplus M o (some b) ∧ oplus M' (some a) o = oplus M (some a) o := by
    intro a b k o _ ha ho hb
    cases o with
    | none => exact ⟨rfl, rfl⟩
    | some r =>
        have hr := ho r rfl
        exact ⟨(hc r b ⟨k, hr, hb⟩).symm, (hc a r ⟨k, ha, hr⟩).symm⟩
  refine ⟨fun g f h => hc' h ▸ hM.equal g f (hmg h),
    fun g f r qg qf h hr => hM.closed g f r qg qf (hmg h) (hc' h ▸ hr),
    fun g f r k qg qf hg hf hr => ?_, fun g f qg qf h => ?_, fun a b c k qa qb qc ha hb hc₃ => ?_,
    fun g f r qg qf h hr => hM.atom g f r qg qf (hmg h) (hc' h ▸ hr),
    fun g f r h hr => hM.layer g f r (hmg h) (hc' h ▸ hr)⟩
  · rw [← hk] at hg hf ⊢
    rw [← hc g f ⟨k, hg, hf⟩] at hr
    exact hM.key_combine g f r k qg qf hg hf hr
  · rw [hc' h, hc' (mergeable_comm.mp h)]
    exact hM.comm g f qg qf (hmg h)
  · rw [← hk] at ha hb hc₃
    rw [← hc a b ⟨k, ha, hb⟩, ← hc b c ⟨k, hb, hc₃⟩,
      (hop (M.combine a b) qa ha (fun r hr => hM.key_combine a b r k qa qb ha hb hr) hc₃).1,
      (hop (M.combine b c) qa ha (fun r hr => hM.key_combine b c r k qb qc hb hc₃ hr) hc₃).2]
    exact hM.assoc a b c k qa qb qc ha hb hc₃

end Merges

private theorem ids :
    (GTermPattern.x_id == GTermPattern.y_id) = false ∧ (GTermPattern.x_id == GTermPattern.z_id) = false ∧
      (GTermPattern.y_id == GTermPattern.x_id) = false ∧
      (GTermPattern.y_id == GTermPattern.z_id) = false ∧
      (GTermPattern.z_id == GTermPattern.x_id) = false ∧
      (GTermPattern.z_id == GTermPattern.y_id) = false := by decide

/-- The rule's key is the linear merge's: the candidate of a ballot. -/
theorem key_eq (base : NormConstructor TSig) (u : TSig.FunSym) (t : GTerm TSig) :
    ((mergeRule S).toMerge base u).key t = (Merge.linear base u S.ballot 2 0 S.wadd none).key t := by
  simp only [MergeRule.toMerge, Merge.linear, MergeRule.key,
    show (mergeRule S).shared = [GTermPattern.z_id] from rfl]
  match t with
  | .metaVar e => nomatch e
  | .fresh _ => rfl
  | .const _ => rfl
  | .func g args =>
      simp only [mergeRule, linSplit, gSplit, matchPat]
      by_cases hg : S.ballot = g
      · subst hg
        match args with
        | [] => simp [matchPats]
        | [_] => simp [matchPats, matchPat]
        | [c, d] => simp [matchPats, matchPat, argSplit, Binding.val, List.lookup, ids]
        | _ :: _ :: _ :: _ => simp [matchPats, matchPat, List.lookup, ids]
      · simp [hg, Ne.symm hg]

/-- The atoms that have a key under the rule: ballots, keyed by their candidate. -/
theorem key_some {base : NormConstructor TSig} {u : TSig.FunSym} {t : GTerm TSig}
    {k : List (GTerm TSig)} (h : ((mergeRule S).toMerge base u).key t = some k) :
    ∃ c d, t = .func S.ballot [c, d] ∧ k = [d] := by
  rw [key_eq] at h
  simp only [Merge.linear, Option.map_eq_some_iff] at h
  obtain ⟨⟨k', v⟩, hs, rfl⟩ := h
  match t with
  | .metaVar e => nomatch e
  | .fresh _ => simp [linSplit, gSplit] at hs
  | .const _ => simp [linSplit, gSplit] at hs
  | .func g args =>
      by_cases hc : g = S.ballot ∧ args.length = 2
      · obtain ⟨rfl, hlen⟩ := hc
        match args, hlen with
        | [c, d], _ =>
            simp only [linSplit, gSplit, argSplit, and_self, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq, List.length_cons, List.length_nil] at hs
            exact ⟨c, d, rfl, hs.1.symm⟩
      · simp [linSplit, gSplit, hc] at hs

/-- **Two atoms with one key merge alike** under the rule and the linear merge. -/
theorem combine_eq (base : NormConstructor TSig) (u : TSig.FunSym) {g f : GTerm TSig}
    (h : Mergeable ((mergeRule S).toMerge base u) g f) :
    ((mergeRule S).toMerge base u).combine g f =
      (Merge.linear base u S.ballot 2 0 S.wadd none).combine g f := by
  obtain ⟨k, hg, hf⟩ := h
  obtain ⟨c, d, rfl, rfl⟩ := key_some S hg
  obtain ⟨c', d', rfl, hd⟩ := key_some S hf
  obtain rfl := List.singleton_inj.mp hd
  simp [MergeRule.toMerge, MergeRule.combine, mergeRule, matchPat, matchPats, Binding.val,
    List.lookup, ids, evalWith, evalWithList, Merge.linear, linSplit, gSplit, argSplit, linBuild,
    argPut]
  by_cases hr : base S.ballot [base S.wadd [c, c'], d] = .func u [] <;> simp [hr]

/-! ## The two tables normalize alike -/

theorem isOpaque_eq : (perSymbol S).isOpaque = (linearTable S).isOpaque := rfl

/-- The entries of the two tables: the same but `bsum`'s merge. -/
theorem lookup_cases {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (perSymbol S).lookup f = some k) :
    (f = S.bsum ∧ k = .ac S.bnone (some (.rule (mergeRule S))) ∧
      (linearTable S).lookup f = some (.ac S.bnone (some (.linear S.ballot 2 0 S.wadd none)))) ∨
      (linearTable S).lookup f = some k ∧ (k = .kept ∨ k = .ac S.wzero none) := by
  have hm := mem_of_lookup h
  simp only [perSymbol, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inr ⟨lookup_of_mem (by simp [linearTable]), .inl rfl⟩
  · exact .inl ⟨rfl, rfl, lookup_of_mem (by simp [linearTable])⟩
  · exact .inr ⟨lookup_of_mem (by simp [linearTable]), .inl rfl⟩
  · exact .inr ⟨lookup_of_mem (by simp [linearTable]), .inr rfl⟩
  · exact .inr ⟨lookup_of_mem (by simp [linearTable]), .inl rfl⟩

theorem lookup_none {f : TSig.FunSym} (h : (perSymbol S).lookup f = none) :
    (linearTable S).lookup f = none :=
  isOpaque_iff.mp (isOpaque_eq S ▸ isOpaque_iff.mpr h)

theorem baseTop_eq : (perSymbol S).baseTop = (linearTable S).baseTop := by
  funext g args
  cases hl : (perSymbol S).lookup g with
  | none => unfold SymbolNormalizer.baseTop; rw [hl, lookup_none S hl]
  | some k =>
      rw [baseTop_of_lookup hl]
      rcases lookup_cases S hl with ⟨-, rfl, hl'⟩ | ⟨hl', -⟩
      · rw [baseTop_of_lookup hl']; rfl
      · rw [baseTop_of_lookup hl']

theorem top_eq : (perSymbol S).top = (linearTable S).top := by
  funext g args
  cases hl : (perSymbol S).lookup g with
  | none => unfold SymbolNormalizer.top; rw [hl, lookup_none S hl]
  | some k =>
      rcases lookup_cases S hl with ⟨-, rfl, hl'⟩ | ⟨hl', hk⟩
      · match args with
        | [a, b] =>
            rw [top_ac hl, top_ac hl']
            simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, baseTop_eq]
            exact sum_congr (key_eq S _ _) (fun _ _ h => combine_eq S _ _ h) _ _ a b
        | [] | [_] | _ :: _ :: _ :: _ =>
            rw [top_ac_of_length hl (by simp), top_ac_of_length hl' (by simp)]
      · rw [top_of_lookup hl, top_of_lookup hl']
        rcases hk with rfl | rfl <;> rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> rfl

/-- **The normalizer's laws**: those of the table with the linear merge. -/
theorem laws : LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S) := by
  have hL := linearTable_laws S
  have heq : (perSymbol S).equations = (linearTable S).equations := rfl
  have hac : (perSymbol S).acSpec.equations = (linearTable S).acSpec.equations := rfl
  refine ⟨fun e => by rw [hac, heq]; exact hL.equations e, heq ▸ hL.rules_freshFree,
    fun e he => isOpaque_eq S ▸ hL.inTheory e he, fun f k hl => ?_, fun e he σ hσ => ?_⟩
  · rcases lookup_cases S hl with ⟨rfl, rfl, hl'⟩ | ⟨hl', hk⟩
    · have hs := hL.symbols _ _ hl'
      simp only [SymbolLaws, acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge]
        at hs ⊢
      rw [top_eq, baseTop_eq]
      refine ⟨hs.1, hs.2.1, mergeLaws_congr (fun t => (key_eq S _ _ t).symm) (fun g f h => ?_) hs.2.2⟩
      obtain ⟨k, hg, hf⟩ := h
      exact (combine_eq S _ _ ⟨k, (key_eq S _ _ g).trans hg, (key_eq S _ _ f).trans hf⟩).symm
    · have hs := hL.symbols _ _ hl'
      rcases hk with rfl | rfl
      · trivial
      · simp only [SymbolLaws] at hs ⊢
        rw [top_eq]
        exact hs
  · rw [top_eq] at hσ ⊢
    exact hL.rules_agree e (heq ▸ he) σ hσ

instance normalized : NormalizedEquationalTheory Symbols :=
  NormalizedEquationalTheory.ofSymbolNormalizer laws

/-- **The theory's table parts, decided once**: the ballots' sum, which cancels at most to an
argument, and the merge, whose entries are no primitives of it. -/
instance tableParts : TableParts theory where
  parts := [⟨[ballot.sym, wadd.sym, wzero.sym], some .nonCancelling⟩,
    ⟨[bsum.sym, bnone.sym], none⟩]
  keeps := false
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end Tamalean.Test.Theories.SumRule

