module

public import Tamalean.Metatheory.Theories.PerSymbol.Linear
public import Tamalean.Metatheory.Theories.PerSymbol.Match

/-!
# The builder's primitives, proved once

Each primitive of `PerSymbol` stands for equations (`SymbolNorm.equations`), and has its laws from
facts that are memberships in the table (`Recognized`):

* **AC with a unit** (`SymbolNorm.ac u none`): `f` is associative and commutative, and `f(x, u) = x`
  with `u` kept.
* **A linear merge** (`MergeForm.linear g n i h none`, `linear_laws`):
  `f(g(…x…), g(…y…)) = g(…h(x, y)…)`, with `g` kept and `h` AC without a merge or a group.  Two
  `g`-atoms with the same other arguments add up to one, whose `i`-th argument is the sum by `h` of
  theirs.
* **Cancelling equal atoms** (`MergeForm.cancel`, `cancel_laws`): `f(x, x) = u`.  Two equal atoms
  add up to nothing, and so does a term with itself (`sum_self`).
* **Simple rules at the root** (`RootForm.rules`, `rootLaws_of_simple`): `f(p…) = r`, with the
  arguments `p…` and the right side variables under kept symbols, the right side's variables among
  the left side's, and the left sides clashing pairwise (`SimpleRules`).  A rule's result is a part
  of the arguments it matches, rebuilt by kept symbols, and an instance of a left side is rewritten
  by its own rule, since matching is syntactic and the left side's arguments are normal.  Rules
  that hold modulo the equations, their left sides over the theory's symbols, have the same laws
  (`rootLaws_of_rules`), their agreement aside.

Each equation a primitive stands for has one normal form on both sides (`agree_unit`,
`agree_linear`, `agree_cancel`, `agree_root`).  `Laws.ofShapes`: a table made of these primitives
only has its laws when the theory's equations are AC for its AC symbols and the table's own.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open GTermPattern (x y z)

variable {TSig : GTermSignature} {P : PerSymbol TSig} {E : Equations TSig}

/-! ## Cancelling equal atoms -/

section Cancel

variable {f u : TSig.FunSym} {inT : TSig.FunSym → Bool}

theorem cancel_mergeable {a b : GTerm TSig} :
    Mergeable (Merge.cancel (TSig := TSig)) a b ↔ a = b := by
  constructor
  · rintro ⟨k, ha, hb⟩
    simp only [Merge.cancel, Option.some.injEq] at ha hb
    exact List.singleton_inj.mp (ha.trans hb.symm)
  · rintro rfl; exact ⟨[a], rfl, rfl⟩

/-- **Cancelling has the laws of a merge**: two equal atoms equal the unit by `f(x, x) = u`. -/
theorem cancel_laws {Q : GTerm TSig → Prop}
    (he : ((.func f [x, x], .func u []) : GTermPattern TSig × GTermPattern TSig) ∈ E) :
    MergeLaws (Merge.cancel (TSig := TSig)) E f u inT Q where
  equal a b hab := by
    obtain rfl := cancel_mergeable.mp hab
    show EquationalEq E (.func f [a, a]) (.func u [])
    simpa using EquationalEq.equation he (fun _ => a)
  closed _ _ _ _ _ _ h := by cases h
  key_combine _ _ _ _ _ _ _ _ h := by cases h
  comm _ _ _ _ _ := rfl
  assoc a b c k _ _ _ ha hb hc := by
    simp only [Merge.cancel, Option.some.injEq] at ha hc
    obtain rfl := List.singleton_inj.mp (ha.trans hc.symm)
    rfl
  atom _ _ _ _ _ _ h := by cases h
  layer _ _ _ _ h := by cases h

/-- What a list adds up to with itself: nothing. -/
theorem denEq_double (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u inT fun _ => True)
    (L : List (GTerm TSig)) : DenEq Merge.cancel (L ++ L) ([] ++ []) := by
  refine ⟨by simp [aliens, Merge.cancel], fun k => ?_⟩
  rw [encAt_append hM k (fun _ _ => trivial) (fun _ _ => trivial)]
  cases encAt Merge.cancel k L <;> rfl

/-- **A term cancels with itself.** -/
theorem sum_self (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u inT fun _ => True)
    (a : GTerm TSig) : Merge.cancel.sum f u a a = .func u [] := by
  have := sum_eq hM (a := a) (b := a) (c := .func u []) (d := .func u []) (fun _ _ => trivial)
    (fun _ _ => trivial) (by rw [ACU.xflat_unit]; exact denEq_double hM _)
  rw [this, Merge.sum, ACU.xflat_unit]
  rfl

end Cancel

/-! ## Simple rules at the root -/

section Root

variable (P) in
/-- **A simple rule at the root `f`**: `f(p…) = r`, the arguments `p…` and the right side variables
under kept symbols, the right side's variables among the left side's. -/
def SimpleRule (f : TSig.FunSym) (e : GTermPattern TSig × GTermPattern TSig) : Prop :=
  (∃ ps, e.1 = .func f ps ∧ KeptPats P ps) ∧ KeptPat P e.2 ∧ ∀ x ∈ e.2.metas, x ∈ e.1.metas

variable (P) in
/-- Simple rules whose left sides clash pairwise. -/
def SimpleRules (f : TSig.FunSym) (rs : List (GTermPattern TSig × GTermPattern TSig)) : Prop :=
  (∀ e ∈ rs, SimpleRule P f e) ∧ rs.Pairwise fun a b => clash a.1 b.1 = true

variable {f : TSig.FunSym} {rs : List (GTermPattern TSig × GTermPattern TSig)}

theorem simpleRule_inTheory {e : GTermPattern TSig × GTermPattern TSig} (hf : P.isOpaque f = false)
    (he : SimpleRule P f e) :
    patInTheory P.isOpaque e.1 = true ∧ patInTheory P.isOpaque e.2 = true := by
  obtain ⟨⟨ps, hl, hps⟩, hr, -⟩ := he
  refine ⟨?_, patInTheory_of_kept _ hr⟩
  rw [hl]
  simp only [patInTheory, hf, Bool.not_false, Bool.true_and]
  exact patInTheoryList_iff.mpr fun q hq => patInTheory_of_kept q (keptPats_iff.mp hps q hq)

/-- **Rules at the root have the laws of a rule**, when each holds modulo the equations, its left
side is `f` over patterns of the theory's symbols, and its right side is variables of the left
side under kept symbols: a result is a part of the arguments rebuilt by kept symbols, and so
normal on normal arguments, with their layer atoms. -/
theorem rootLaws_of_rules
    (hs : ∀ e ∈ rs, (∃ ps, e.1 = .func f ps ∧ ∀ q ∈ ps, patInTheory P.isOpaque q = true) ∧
      KeptPat P e.2 ∧ ∀ x ∈ e.2.metas, x ∈ e.1.metas)
    (hE : ∀ e ∈ rs, ∀ σ : TermValuation TSig, EquationalEq E (e.1.eval σ) (e.2.eval σ)) :
    RootLaws P E f ((RootForm.rules rs).rewrite f) := by
  have hrule : ∀ {args : List (GTerm TSig)} {t : GTerm TSig},
      (RootForm.rules rs).rewrite f args = some t → ∃ e ∈ rs,
        ∃ (b : Binding TSig) (ps : List (GTermPattern TSig)),
        e.1 = .func f ps ∧ ps.map (GTerm.eval · b.val) = args ∧ t = e.2.eval b.val := by
    intro args t ht
    obtain ⟨e, he, b, hb, rfl⟩ := rewriteBy_some ht
    obtain ⟨⟨ps, hl, -⟩, -, -⟩ := hs e he
    have hev := (matchPat_sound _ _ [] b hb).2.2
    rw [hl, GTermPattern.eval_func, GTerm.func.injEq] at hev
    exact ⟨e, he, b, ps, hl, hev.2, rfl⟩
  refine ⟨fun args t ht => rewriteBy_equal hE ht, fun args t hargs ht => ?_,
    fun args t ht v hv => ?_⟩
  · obtain ⟨e, he, b, ps, hl, rfl, rfl⟩ := hrule ht
    obtain ⟨-, hr, hv⟩ := hs e he
    refine canon_eval_kept _ _ hr fun x hx => ?_
    have hx' := hv x hx
    rw [hl, GTermPattern.metas_func, List.mem_flatMap] at hx'
    obtain ⟨q, hq, hxq⟩ := hx'
    exact canon_of_subterm (isSubterm_eval _ q x hxq) (hargs _ (List.mem_map_of_mem hq))
  · obtain ⟨e, he, b, ps, hl, rfl, rfl⟩ := hrule ht
    obtain ⟨⟨ps', hl', hps⟩, hr, hvars⟩ := hs e he
    rw [hl] at hl'
    cases hl'
    obtain ⟨x, hx, hvx⟩ := layerAtoms_eval_kept _ _ hr v hv
    have hx' := hvars x hx
    rw [hl, GTermPattern.metas_func, List.mem_flatMap] at hx'
    obtain ⟨q, hq, hxq⟩ := hx'
    exact ⟨_, List.mem_map_of_mem hq, layerAtoms_le_eval _ q (hps q hq) x hxq v hvx⟩

/-- **Simple rules have the laws of rules at the root**, by their equations among the theory's. -/
theorem rootLaws_of_simple (hs : SimpleRules P f rs) (hE : ∀ e ∈ rs, e ∈ E) :
    RootLaws P E f ((RootForm.rules rs).rewrite f) := by
  refine rootLaws_of_rules (fun e he => ?_) fun e he σ => EquationalEq.equation (hE e he) σ
  obtain ⟨⟨ps, hl, hps⟩, hr, hv⟩ := hs.1 e he
  exact ⟨⟨ps, hl, fun q hq => patInTheory_of_kept q (keptPats_iff.mp hps q hq)⟩, hr, hv⟩

/-- **Both sides of a simple rule have one normal form**, on normal values. -/
theorem agree_root (hl : P.lookup f = some (.root (.rules rs))) (hs : SimpleRules P f rs)
    {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ rs) (σ : TermValuation TSig)
    (hσ : ∀ x, Canon P.top (σ x)) : norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  obtain ⟨⟨ps, hle, hps⟩, hr, hv⟩ := hs.1 e he
  rw [norm_eval_kept hr fun x _ => hσ x, hle, GTermPattern.eval_func, norm_func, List.map_map]
  have hargs : ps.map (norm P.top ∘ (GTerm.eval · σ)) = ps.map (GTerm.eval · σ) :=
    List.map_congr_left fun q hq => norm_eval_kept (keptPats_iff.mp hps q hq) fun x _ => hσ x
  rw [hargs, top_root hl, RootForm.rewrite, ← GTermPattern.eval_func, ← hle]
  obtain ⟨l, r⟩ := e
  rw [rewriteBy_eval σ hv hs.2 he]
  rfl

end Root

/-! ## Both sides of a primitive's equations have one normal form -/

section Agree

variable {f u : TSig.FunSym}

/-- The unit law, on normal values. -/
theorem agree_unit {m : Option (MergeForm TSig)} (hop : P.lookup f = some (.ac u m))
    (hu : P.top u [] = .func u [])
    (hM : MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u))
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top ((SymbolNorm.unitEquation f u).1.eval σ) =
      norm P.top ((SymbolNorm.unitEquation f u).2.eval σ) := by
  simp only [SymbolNorm.unitEquation, GTermPattern.eval_func, GTermPattern.eval_metaVar,
    List.map_cons, List.map_nil, norm_func, canon_norm_eq (hσ _), hu]
  exact ac_unit_right hop hM (hσ _)

/-- Cancelling, on normal values: a term with itself is the unit. -/
theorem agree_cancel (hop : P.lookup f = some (.ac u (some .cancel)))
    (hu : P.top u [] = .func u [])
    (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u (layer P) fun _ => True)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top ((GTerm.func f [x, x] : GTermPattern TSig).eval σ) =
      norm P.top ((GTerm.func u [] : GTermPattern TSig).eval σ) := by
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
    norm_func, canon_norm_eq (hσ _), hu]
  rw [top_ac hop]
  exact sum_self hM _

end Agree

/-! ## A table of primitives -/

variable (P) in
/-- **What a primitive needs**, as memberships in the table: an AC symbol's unit is kept; a
linear merge's `g` is kept, of an arity past `i`, and its `h` is AC without a merge or a group; a
ring's sum is a group and its unit kept, its symbols distinct at a ring's arities; rules at the
root are simple.
A merge or a root given by a general rule or a function is no primitive: it has laws of its own,
and so has an action (`rootLaws_action`). -/
def Recognized (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u none => (u, .kept) ∈ P.entries
  | .ac u (some (.linear g n i h one)) =>
      (u, .kept) ∈ P.entries ∧ (g, .kept) ∈ P.entries ∧ i < n ∧ one = none ∧
        ∃ e, (h, .ac e none) ∈ P.entries ∨ ∃ i', (h, .group i' e none) ∈ P.entries
  | .ac u (some .cancel) => (u, .kept) ∈ P.entries
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) => False
  | .acOnly => True
  | .group i u none => (i, .inverse f u) ∈ P.entries ∧ (u, .kept) ∈ P.entries
  | .group _ _ (some _) => False
  | .inverse m u => (m, .group f u none) ∈ P.entries
  | .ring a n z o => (a, .group n z none) ∈ P.entries ∧ (o, .kept) ∈ P.entries ∧
      [a, n, z, f, o].Nodup ∧ [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]
  | .root (.rules rs) => SimpleRules P f rs
  | .root (.fn _) => False
  | .root (.action _ _ _) => False

/-- A primitive normalizes its results by the table's symbols only: two normalizers and entries
that agree on them give it the same normal forms. -/
theorem apply_base_congr {f : TSig.FunSym} {k : SymbolNorm TSig} (hr : Recognized P f k)
    {look look' : TSig.FunSym → Option (SymbolNorm TSig)} {base base' : NormConstructor TSig}
    (hb : ∀ g k', (g, k') ∈ P.entries → base g = base' g ∧ look g = some k' ∧ look' g = some k') :
    k.apply look base f = k.apply look' base' f := by
  funext args
  match k, hr with
  | .kept, _ => rfl
  | .ac u none, _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .ac u (some .cancel), _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .acOnly, _ => rfl
  | .group _ _ none, _ | .ring _ _ _ _, _ =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .inverse m u, hm =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        simp only [SymbolNorm.apply, (hb _ _ hm).2.1, (hb _ _ hm).2.2]
  | .ac u (some (.linear g n i h one)), ⟨_, hg, _, _, e, hh⟩ =>
      obtain ⟨_, hh⟩ : ∃ k', (h, k') ∈ P.entries := hh.elim (fun h => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        simp only [SymbolNorm.apply, MergeForm.toMerge, Merge.linear, linBuild, (hb _ _ hg).1,
          (hb _ _ hh).1]
  | .root (.action _ _ _), _ => rfl
  | .root (.rules rs), _ => rfl

theorem mem_equations {e : GTermPattern TSig × GTermPattern TSig} :
    e ∈ P.equations ↔ ∃ f k, (f, k) ∈ P.entries ∧ e ∈ k.equations f := by
  simp [PerSymbol.equations, List.mem_flatMap]

theorem acDecl_of_mem {f : TSig.FunSym} {k : SymbolNorm TSig} (h : (f, k) ∈ P.entries)
    (hk : k.isAC = true) : (⟨f⟩ : AC.SpineDecl TSig) ∈ P.acDecls :=
  List.mem_filterMap.mpr ⟨(f, k), h, by simp [hk]⟩

private theorem freshFreeList_of (qs : List (GTermPattern TSig))
    (h : ∀ q ∈ qs, q.freshFree = true) : GTerm.freshFreeList qs = true := by
  induction qs with
  | nil => rfl
  | cons q qs ihq =>
      simp only [GTerm.freshFreeList, Bool.and_eq_true]
      exact ⟨h q (by simp), ihq fun q' hq' => h q' (by simp [hq'])⟩

private theorem freshFree_of_kept (p : GTermPattern TSig) : KeptPat P p → p.freshFree = true := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh n => intro h; cases h
  | const s => intro h; cases h
  | func g ps ih =>
      intro hk
      simp only [KeptPat] at hk
      exact freshFreeList_of ps fun q hq => ih q hq (keptPats_iff.mp hk.2 q hq)

private theorem inTheory_kept {f : TSig.FunSym} {ps : List (GTermPattern TSig)}
    (hf : P.isOpaque f = false) (hps : ∀ p ∈ ps, patInTheory P.isOpaque p = true) :
    patInTheory P.isOpaque (.func f ps) = true := by
  simp only [patInTheory, hf, Bool.not_false, Bool.true_and]
  exact patInTheoryList_iff.mpr hps

private theorem linPats_freshFree {n i : Nat} {v : GTermPattern TSig} (hv : v.freshFree = true) :
    GTerm.freshFreeList (linPats n i v) = true :=
  freshFreeList_of _ fun q hq => by
    rcases mem_argPut.mp hq with rfl | hq
    · exact hv
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq; rfl

private theorem linPats_inTheory {n i : Nat} {v : GTermPattern TSig}
    (hv : patInTheory P.isOpaque v = true) :
    ∀ q ∈ linPats n i v, patInTheory P.isOpaque q = true := fun q hq => by
  rcases mem_argPut.mp hq with rfl | hq
  · exact hv
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq; rfl

/-- **A table made of primitives only has its laws**, when the theory's equations are, in any
order, AC for its AC symbols and the equations the table stands for. -/
theorem Laws.ofShapes (hE : ∀ e, e ∈ E ↔ e ∈ P.acSpec.equations ++ P.equations)
    (hs' : ∀ e ∈ P.entries, Recognized P e.1 e.2) : Laws P E P.equations := by
  have hs : ∀ f k, (f, k) ∈ P.entries → Recognized P f k := fun f k h => hs' (f, k) h
  have hEq : ∀ f k, (f, k) ∈ P.entries → ∀ e ∈ k.equations f, e ∈ E := fun f k hk e he =>
    (hE e).mpr (List.mem_append_right _ (mem_equations.mpr ⟨f, k, hk, he⟩))
  have hAC : ∀ {f k}, (f, k) ∈ P.entries → k.isAC = true → (AC.acSpec₁ f).equations ⊆ E :=
    fun hk hac e he => (hE e).mpr (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, acDecl_of_mem hk hac, by simpa [AC.ACSpec.equations,
        AC.acSpec₁] using he⟩))
  have hA : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries → ACU.HasACU E f u := fun hk =>
    { ac := hAC hk rfl, unit := hEq _ _ hk _ List.mem_cons_self }
  have hunit : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries → (u, .kept) ∈ P.entries := by
    intro f u m hk
    have hr := hs _ _ hk
    match m, hr with
    | none, hr => exact hr
    | some (.linear _ _ _ _ _), hr => exact hr.1
    | some .cancel, hr => exact hr
  -- a linear merge's sum
  have hsum : ∀ {h e}, ((h, .ac e none) ∈ P.entries ∨ ∃ i', (h, .group i' e none) ∈ P.entries) →
      SumLaws P E (Canon P.top) h e ∧ ∀ a b, P.top h [a, b] = P.baseTop h [a, b] := by
    rintro h e (hh | ⟨i', hh⟩)
    · have hl := lookup_of_mem hh
      refine ⟨sumLaws_ac hl (lookup_of_mem (hunit hh)) (hA hh), fun a b => ?_⟩
      rw [top_mulN hl, baseTop_of_lookup hl]; rfl
    · have hl := lookup_of_mem hh
      have hr := hs _ _ hh
      refine ⟨sumLaws_group hl (lookup_of_mem hr.1) (lookup_of_mem hr.2)
        (hasGroup_of_mem (hAC hh rfl) (hEq _ _ hh)), fun a b => ?_⟩
      rw [top_group hl, baseTop_of_lookup hl]; rfl
  -- each AC entry's merge has its laws
  have hac : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries →
      MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u) := by
    intro f u m hk
    have hr := hs _ _ hk
    match m, hr with
    | none, _ => exact noKeys_laws
    | some (.linear g n i h one), ⟨_, hg, hi, hone, e, hh⟩ =>
        subst hone
        exact linear_laws (linearLaws_kept (lookup_of_mem hk) (lookup_of_mem hg) hi (hsum hh).1
          (linear_of_mem (hEq _ _ hk _ (by simp [SymbolNorm.equations, MergeForm.equation]))))
    | some .cancel, _ =>
        exact cancel_laws (hEq _ _ hk _ (by simp [SymbolNorm.equations, MergeForm.equation]))
  -- each symbol's laws
  have hsym : ∀ f k, P.lookup f = some k → SymbolLaws P E f k := by
    intro f k hl
    have hk := mem_of_lookup hl
    have hr := hs _ _ hk
    match k, hr with
    | .kept, _ => trivial
    | .acOnly, _ => trivial
    | .ac u m, _ => exact ⟨unit_of_kept (lookup_of_mem (hunit hk)), (hA hk).unit, hac hk⟩
    | .group i u none, hr =>
        exact ⟨lookup_of_mem hr.1, lookup_of_mem hr.2,
          fun e he => hEq _ _ hk e (List.mem_append_left _ he), noKeys_laws, negLaws_noKeys⟩
    | .inverse m u, hr => exact ⟨none, lookup_of_mem hr⟩
    | .ring a n z o, hr =>
        exact ⟨lookup_of_mem hr.1, lookup_of_mem hr.2.1, hr.2.2.1, hr.2.2.2, hEq _ _ hk⟩
    | .root (.action _ _ _), hr => exact hr.elim
    | .root (.rules rs), hr =>
        exact rootLaws_of_simple hr fun e he => hEq _ _ hk e (by simpa [SymbolNorm.equations])
  refine ⟨fun e => hE e, ?_, fun e he => ?_, hsym, fun e he σ hσ => ?_⟩
  · -- no rule mentions a fresh name
    refine List.all_eq_true.mpr fun e he => ?_
    obtain ⟨f, k, hk, he⟩ := mem_equations.mp he
    have hr := hs _ _ hk
    match k, hr with
    | .kept, _ => cases he
    | .acOnly, _ => cases he
    | .inverse _ _, _ => cases he
    | .group i u none, _ =>
        simp only [SymbolNorm.equations, SymbolNorm.groupEquations, Option.bind_none,
          Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
    | .ring a n z o, _ =>
        simp only [SymbolNorm.equations, SymbolNorm.ringEquations, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> rfl
    | .ac u m, hr =>
        simp only [SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · match m, hr with
          | none, _ => cases he
          | some (.linear g n i h one), _ =>
              simp [MergeForm.equation] at he; subst he
              simp only [Bool.and_eq_true]
              refine ⟨freshFreeList_of _ fun q hq => ?_, linPats_freshFree rfl⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl <;> exact linPats_freshFree rfl
          | some .cancel, _ => simp [MergeForm.equation] at he; subst he; rfl
    | .root (.action _ _ _), hr => exact hr.elim
    | .root (.rules rs), hr =>
        obtain ⟨⟨ps, hl, hps⟩, hrk, -⟩ := hr.1 e he
        simp only [Bool.and_eq_true]
        refine ⟨?_, freshFree_of_kept _ hrk⟩
        rw [hl]
        exact freshFreeList_of ps fun q hq => freshFree_of_kept q (keptPats_iff.mp hps q hq)
  · -- the equations mention the theory's symbols only
    rcases List.mem_append.mp ((hE e).mp he) with hac' | ht
    · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp hac'
      have ho : P.isOpaque d.head = false := by
        obtain ⟨u, m, hf⟩ | hf | ⟨i, u, m, hf⟩ | ⟨a, n, z, o, hf⟩ := acDecl_entry hd <;>
          exact isOpaque_of_lookup hf
      simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [patInTheory, patInTheoryList, ho]
    · obtain ⟨f, k, hk, he⟩ := mem_equations.mp ht
      have hf := isOpaque_of_mem hk
      have hr := hs _ _ hk
      match k, hr with
      | .kept, _ => cases he
      | .acOnly, _ => cases he
      | .inverse _ _, _ => cases he
      | .group i u none, hr =>
          have hi := isOpaque_of_mem hr.1
          have hu := isOpaque_of_mem hr.2
          simp only [SymbolNorm.equations, SymbolNorm.groupEquations, Option.bind_none,
            Option.toList_none, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;>
            simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hf, hi, hu]
      | .ring a n z o, hr =>
          have ha := isOpaque_of_mem hr.1
          have ho := isOpaque_of_mem hr.2.1
          simp only [SymbolNorm.equations, SymbolNorm.ringEquations, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;>
            simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hf, ha, ho]
      | .ac u m, hr =>
          have hu := isOpaque_of_mem (hunit hk)
          simp only [SymbolNorm.equations, List.mem_cons] at he
          rcases he with rfl | he
          · simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hf, hu]
          · match m, hr with
            | none, _ => cases he
            | some (.linear g n i h one), ⟨_, hg, _, _, e, hh⟩ =>
                obtain ⟨_, hh⟩ : ∃ k', (h, k') ∈ P.entries :=
                  hh.elim (fun h => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩
                have hg' := isOpaque_of_mem hg
                have hxy : ∀ p ∈ [(.metaVar ⟨i⟩ : GTermPattern TSig), .metaVar ⟨i + 1⟩],
                    patInTheory P.isOpaque p = true := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  rintro p (rfl | rfl) <;> rfl
                simp [MergeForm.equation] at he; subst he
                refine ⟨inTheory_kept hf fun p hp => ?_,
                  inTheory_kept hg' (linPats_inTheory (inTheory_kept (isOpaque_of_mem hh) hxy))⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> exact inTheory_kept hg' (linPats_inTheory rfl)
            | some .cancel, _ =>
                simp [MergeForm.equation] at he; subst he
                simp [patInTheory, patInTheoryList, hf, hu]
      | .root (.rules rs), hr => exact simpleRule_inTheory hf (hr.1 e he)
      | .root (.action _ _ _), hr => exact hr.elim
  · -- both sides of each equation have one normal form
    obtain ⟨f, k, hk, he⟩ := mem_equations.mp he
    have hr := hs _ _ hk
    match k, hr with
    | .kept, _ => cases he
    | .acOnly, _ => cases he
    | .inverse _ _, _ => cases he
    | .group i u none, hr =>
        simp only [SymbolNorm.equations, Option.bind_none, Option.toList_none,
          List.append_nil] at he
        exact agree_group (top_group (lookup_of_mem hk))
          (top_inverse (lookup_of_mem hr.1) (lookup_of_mem hk))
          (top_kept (lookup_of_mem hr.2) []) (topCanon_of_symbols hsym)
          (groupEquations_sub_lankford he) σ
    | .ring a n z o, _ =>
        obtain ⟨_, _, hR⟩ := ringOps_of_symbols hsym (lookup_of_mem hk)
        exact agree_ring hR he σ hσ
    | .ac u m, hr =>
        have hop := lookup_of_mem hk
        have hu := top_kept (lookup_of_mem (hunit hk)) []
        simp only [SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · exact agree_unit hop hu (hac hk) σ hσ
        · match m, hr with
          | none, _ => cases he
          | some (.linear g n i h one), ⟨_, hg, hi, hone, e, hh⟩ =>
              subst hone
              have hgl := lookup_of_mem hg
              simp [MergeForm.equation] at he; subst he
              simp only [GTermPattern.eval_func, List.map_cons, List.map_nil]
              exact agree_linear hop (linearLaws_kept hop hgl hi (hsum hh).1
                  (linear_of_mem (hEq _ _ hk _ (by simp [SymbolNorm.equations,
                    MergeForm.equation]))))
                (buildsAtoms_kept hop hgl hi) hi hu
                (fun args => by rw [top_of_lookup hgl, baseTop_of_lookup hgl]; rfl)
                (hsum hh).2 σ hσ
          | some .cancel, _ =>
              simp [MergeForm.equation] at he; subst he
              exact agree_cancel hop hu (cancel_laws (hEq _ _ hk _ (by
                simp [SymbolNorm.equations, MergeForm.equation]))) σ hσ
    | .root (.rules rs), hr => exact agree_root (lookup_of_mem hk) hr he σ hσ
    | .root (.action _ _ _), hr => exact hr.elim

/-- **The laws of a table of primitives**, written out: `Laws.ofShapes`, its two facts by `simp`
unfolding the given definitions (the table, the theory's equations). -/
syntax "per_symbol_laws" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| per_symbol_laws [$defs,*]) => `(tactic|
      exact Laws.ofShapes
        (fun _ => by
          simp only [$defs,*, EquationalTheory.equations, PerSymbol.equations, PerSymbol.acSpec,
            PerSymbol.acDecls, AC.ACSpec.equations, AC.SpineDecl.equations, Spine.swapEq,
            Tamalean.Spec.Theories.AC.equations, SymbolNorm.equations, RootForm.equations,
            SymbolNorm.unitEquation,
            MergeForm.equation, SymbolNorm.isAC, Bool.false_eq_true, reduceIte, List.filterMap_cons,
            List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, Option.map_some,
            Option.map_none, Option.bind_some,
            Option.bind_none, Option.toList_some, Option.toList_none, List.mem_cons,
            List.not_mem_nil, or_false, List.nil_append, List.append_nil, List.cons_append] <;>
          tauto)
        (by simp [$defs,*, Recognized, SimpleRules, SimpleRule, KeptPat, KeptPats]))

end Tamalean.Metatheory.Theories.PerSymbol
