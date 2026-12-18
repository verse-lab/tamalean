module

public import Tamalean.Metatheory.Theories.PerSymbol.Match
public import Tamalean.Metatheory.Theories.PerSymbol.RTheory

/-!
# The builder's primitives, proved once

Each primitive of `PerSymbol` stands for equations (`SymbolNorm.equations`), and has its laws from
facts that are memberships in the table (`Recognized`):

* **AC with a unit** (`SymbolNorm.ac u none`): `f` is associative and commutative, and `f(x, u) = x`
  with `u` kept.
* **The homomorphic merge** (`MergeForm.hom g h`, `hom_laws`):
  `f(g(x, k), g(y, k)) = g(h(x, y), k)`, with `g` kept and `h` AC without a merge.  Two `g`-atoms
  under one key add up to one under that key, whose first argument is the sum by `h` of theirs.
* **Cancelling equal atoms** (`MergeForm.cancel`, `cancel_laws`): `f(x, x) = u`.  Two equal atoms
  add up to nothing, and so does a term with itself (`sum_self`).
* **Simple rules at the root** (`RootForm.rules`, `rootLaws_of_simple`): `f(p…) = r`, with the
  arguments `p…` and the right side variables under kept symbols, the right side's variables among
  the left side's, and the left sides clashing pairwise (`SimpleRules`).  A rule's result is a part
  of the arguments it matches, rebuilt by kept symbols, and an instance of a left side is rewritten
  by its own rule, since matching is syntactic and the left side's arguments are normal.

Each equation a primitive stands for has one normal form on both sides (`agree_unit`,
`agree_hom`, `agree_cancel`, `agree_root`).  `Laws.ofShapes`: a table made of these primitives only
has its laws when the theory's equations are AC for its AC symbols and the table's own.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open GTermPattern (x y z)

variable {TSig : GTermSignature} {P : PerSymbol TSig} {E : Equations TSig}

theorem baseTop_of_lookup {f : TSig.FunSym} {k : SymbolNorm TSig} (hl : P.lookup f = some k)
    (args : List (GTerm TSig)) :
    P.baseTop f args = k.withoutMerge.apply (fun g bs => .func g bs) f args := by
  unfold PerSymbol.baseTop; rw [hl]

/-! ## The homomorphic merge -/

section Hom

variable {f u g h u' : TSig.FunSym}

theorem hom_key {t : GTerm TSig} {kk : List (GTerm TSig)} :
    (Merge.hom P.baseTop u g h).key t = some kk ↔ ∃ m k, t = .func g [m, k] ∧ kk = [k] := by
  constructor
  · intro ht
    match t with
    | .func g' [m, k] =>
        simp only [Merge.hom] at ht
        split at ht
        · next hg => cases ht; exact ⟨m, k, by rw [hg], rfl⟩
        · cases ht
    | .fresh _ | .const _ | .func _ [] | .func _ [_] | .func _ (_ :: _ :: _ :: _) =>
        simp [Merge.hom] at ht
  · rintro ⟨m, k, rfl, rfl⟩; simp [Merge.hom]

theorem hom_mergeable {a b : GTerm TSig} :
    Mergeable (Merge.hom P.baseTop u g h) a b ↔
      ∃ m m' k, a = .func g [m, k] ∧ b = .func g [m', k] := by
  constructor
  · rintro ⟨kk, ha, hb⟩
    obtain ⟨m, k, rfl, rfl⟩ := hom_key.mp ha
    obtain ⟨m', k', rfl, hk⟩ := hom_key.mp hb
    cases hk
    exact ⟨m, m', k, rfl, rfl⟩
  · rintro ⟨m, m', k, rfl, rfl⟩
    exact ⟨[k], hom_key.mpr ⟨m, k, rfl, rfl⟩, hom_key.mpr ⟨m', k, rfl, rfl⟩⟩

variable (hg : P.lookup g = some .kept) (hh : P.lookup h = some (.ac u' none))

include hg hh in
theorem hom_combine (m m' k k' : GTerm TSig) :
    (Merge.hom P.baseTop u g h).combine (.func g [m, k]) (.func g [m', k']) =
      some (.func g [mulN h u' m m', k]) := by
  simp [Merge.hom, baseTop_of_lookup hg, baseTop_of_lookup hh, SymbolNorm.withoutMerge,
    SymbolNorm.apply]

/-- The homomorphic equation, `f(g(x, z), g(y, z)) = g(h(x, y), z)`. -/
abbrev homEq (f g h : TSig.FunSym) : GTermPattern TSig × GTermPattern TSig :=
  (.func f [.func g [x, z], .func g [y, z]], .func g [.func h [x, y], z])

variable {m : Option (MergeForm TSig)} (hop : P.lookup f = some (.ac u m))
  (hu' : P.lookup u' = some .kept)

include hg hh hop hu' in
/-- **The homomorphic merge has the laws of a merge**: two `g`-atoms under one key equal their
merge by the equation and AC of `h`; adding by `h` is commutative and associative, so merging is;
a merge is a `g`-atom, built from the parts of the two it merges. -/
theorem hom_laws (hA : ACU.HasACU E h u') (he : homEq f g h ∈ E) :
    MergeLaws (Merge.hom P.baseTop u g h) E f u (layer P) where
  equal a b hab := by
    obtain ⟨m, m', k, rfl, rfl⟩ := hom_mergeable.mp hab
    rw [hom_combine hg hh]
    have heq := EquationalEq.equation he (fun id => if id.val = 0 then m else if id.val = 1 then m'
      else k)
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
      List.map_nil] at heq
    exact heq.trans (ACU.congr2 g (ACU.eq_encode_insertAll hA m m') (.refl _))
  key_combine a b c kk ha hb hc := by
    obtain ⟨m, k, rfl, rfl⟩ := hom_key.mp ha
    obtain ⟨m', k', rfl, hk⟩ := hom_key.mp hb
    rw [hom_combine hg hh] at hc
    cases hc
    exact hom_key.mpr ⟨_, k, rfl, rfl⟩
  comm a b hab := by
    obtain ⟨m, m', k, rfl, rfl⟩ := hom_mergeable.mp hab
    rw [hom_combine hg hh, hom_combine hg hh, DHMonoid.mulN_comm]
  assoc a b c kk ha hb hc := by
    obtain ⟨ma, ka, rfl, rfl⟩ := hom_key.mp ha
    obtain ⟨mb, kb, rfl, hkb⟩ := hom_key.mp hb
    obtain ⟨mc, kc, rfl, hkc⟩ := hom_key.mp hc
    cases hkb; cases hkc
    simp only [hom_combine hg hh, oplus, DHMonoid.mulN_assoc]
  atom a b c hab hc := by
    obtain ⟨m, m', k, rfl, rfl⟩ := hom_mergeable.mp hab
    rw [hom_combine hg hh] at hc
    cases hc
    exact isAtom_of_lookup hop hg rfl (by simp)
  layer a b c hab hc v hv := by
    obtain ⟨m, m', k, rfl, rfl⟩ := hom_mergeable.mp hab
    rw [hom_combine hg hh] at hc
    cases hc
    have hl := layer_of_lookup hg
    obtain ⟨a, ha, hva⟩ := (mem_layerAtoms_func_in hl).mp hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rcases layerAtoms_mulN (layer_of_lookup hu') hh hva with h' | h'
      · exact Or.inl ((mem_layerAtoms_func_in hl).mpr ⟨m, by simp, h'⟩)
      · exact Or.inr ((mem_layerAtoms_func_in hl).mpr ⟨m', by simp, h'⟩)
    · exact Or.inl ((mem_layerAtoms_func_in hl).mpr ⟨_, by simp, hva⟩)

include hg hh hu' in
/-- A merge of normal `g`-atoms is normal. -/
theorem hom_canon : ∀ a b c, Canon P.top a → Canon P.top b →
    Mergeable (Merge.hom P.baseTop u g h) a b → (Merge.hom P.baseTop u g h).combine a b = some c →
      Canon P.top c := by
  intro a b c ha hb hab hc
  obtain ⟨m, m', k, rfl, rfl⟩ := hom_mergeable.mp hab
  rw [hom_combine hg hh] at hc
  cases hc
  refine canon_kept hg fun a ha' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl
  · exact canon_mulN (top_kept hu' []) hh (canon_args ha _ (by simp)) (canon_args hb _ (by simp))
  · exact canon_args ha _ (by simp)

end Hom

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
theorem cancel_laws
    (he : ((.func f [x, x], .func u []) : GTermPattern TSig × GTermPattern TSig) ∈ E) :
    MergeLaws (Merge.cancel (TSig := TSig)) E f u inT where
  equal a b hab := by
    obtain rfl := cancel_mergeable.mp hab
    show EquationalEq E (.func f [a, a]) (.func u [])
    simpa using EquationalEq.equation he (fun _ => a)
  key_combine _ _ _ _ _ _ h := by cases h
  comm _ _ _ := rfl
  assoc a b c k ha hb hc := by
    simp only [Merge.cancel, Option.some.injEq] at ha hc
    obtain rfl := List.singleton_inj.mp (ha.trans hc.symm)
    rfl
  atom _ _ _ _ h := by cases h
  layer _ _ _ _ h := by cases h

theorem cancel_canon {nm : NormConstructor TSig} : ∀ a b c, Canon nm a → Canon nm b →
    Mergeable (Merge.cancel (TSig := TSig)) a b → Merge.cancel.combine a b = some c →
      Canon nm c :=
  fun _ _ _ _ _ _ h => by cases h

/-- What a list adds up to with itself: nothing. -/
theorem denEq_double (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u inT)
    (L : List (GTerm TSig)) : DenEq Merge.cancel (L ++ L) ([] ++ []) := by
  refine ⟨by simp [aliens, Merge.cancel], fun k => ?_⟩
  rw [encAt_append hM]
  cases encAt Merge.cancel k L <;> rfl

/-- **A term cancels with itself.** -/
theorem sum_self (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u inT) (a : GTerm TSig) :
    Merge.cancel.sum f u a a = .func u [] := by
  have := sum_eq hM (a := a) (b := a) (c := .func u []) (d := .func u [])
    (by rw [ACU.xflat_unit]; exact denEq_double hM _)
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

/-- **Simple rules have the laws of rules at the root**: a result equals the application by the
rule's equation, is a part of the arguments rebuilt by kept symbols, and so normal on normal
arguments, with their layer atoms. -/
theorem rootLaws_of_simple (hs : SimpleRules P f rs) (hE : ∀ e ∈ rs, e ∈ E) :
    RootLaws P E f ((RootForm.rules rs).rewrite f) := by
  have hrule : ∀ {args : List (GTerm TSig)} {t : GTerm TSig},
      (RootForm.rules rs).rewrite f args = some t → ∃ e ∈ rs,
        ∃ (b : Binding TSig) (ps : List (GTermPattern TSig)),
        e.1 = .func f ps ∧ ps.map (GTerm.eval · b.val) = args ∧ t = e.2.eval b.val ∧
          (∀ e' ∈ rs, e' = e → SimpleRule P f e') := by
    intro args t ht
    obtain ⟨e, he, b, hb, rfl⟩ := rewriteBy_some ht
    obtain ⟨⟨ps, hl, -⟩, -, -⟩ := hs.1 e he
    have hev := (matchPat_sound _ _ [] b hb).2.2
    rw [hl, GTermPattern.eval_func, GTerm.func.injEq] at hev
    exact ⟨e, he, b, ps, hl, hev.2, rfl, fun e' he' h' => h' ▸ hs.1 e he⟩
  refine ⟨fun args t ht => ?_, fun args t hargs ht => ?_, fun args t ht v hv => ?_⟩
  · obtain ⟨e, he, b, ps, hl, hargs, rfl, -⟩ := hrule ht
    have := EquationalEq.equation (hE e he) b.val
    rwa [hl, GTermPattern.eval_func, hargs] at this
  · obtain ⟨e, he, b, ps, hl, rfl, rfl, -⟩ := hrule ht
    obtain ⟨-, hr, hv⟩ := hs.1 e he
    refine canon_eval_kept _ _ hr fun x hx => ?_
    have hx' := hv x hx
    rw [hl, GTermPattern.metas_func, List.mem_flatMap] at hx'
    obtain ⟨q, hq, hxq⟩ := hx'
    exact canon_of_subterm (isSubterm_eval _ q x hxq) (hargs _ (List.mem_map_of_mem hq))
  · obtain ⟨e, he, b, ps, hl, rfl, rfl, -⟩ := hrule ht
    obtain ⟨⟨ps', hl', hps⟩, hr, hvars⟩ := hs.1 e he
    rw [hl] at hl'
    cases hl'
    obtain ⟨x, hx, hvx⟩ := layerAtoms_eval_kept _ _ hr v hv
    have hx' := hvars x hx
    rw [hl, GTermPattern.metas_func, List.mem_flatMap] at hx'
    obtain ⟨q, hq, hxq⟩ := hx'
    exact ⟨_, List.mem_map_of_mem hq, layerAtoms_le_eval _ q
      (patInTheory_of_kept q (keptPats_iff.mp hps q hq)) x hxq v hvx⟩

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
    (hu : P.top u [] = .func u []) (hM : MergeLaws (acMerge P u m) E f u (layer P))
    (hcanon : ∀ g g' h, Canon P.top g → Canon P.top g' → Mergeable (acMerge P u m) g g' →
      (acMerge P u m).combine g g' = some h → Canon P.top h)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top ((SymbolNorm.unitEquation f u).1.eval σ) =
      norm P.top ((SymbolNorm.unitEquation f u).2.eval σ) := by
  simp only [SymbolNorm.unitEquation, GTermPattern.eval_func, GTermPattern.eval_metaVar,
    List.map_cons, List.map_nil, norm_func, canon_norm_eq (hσ _), hu]
  exact ac_unit_right hop hM hcanon (hσ _)

/-- The homomorphic equation, on normal values: both sides are one `g`-atom. -/
theorem agree_hom {g h u' : TSig.FunSym} (hop : P.lookup f = some (.ac u (some (.hom g h))))
    (hg : P.lookup g = some .kept) (hh : P.lookup h = some (.ac u' none))
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top ((homEq f g h).1.eval σ) = norm P.top ((homEq f g h).2.eval σ) := by
  have hat : ∀ m k : GTerm TSig, ACU.IsAtom f u (.func g [m, k]) :=
    fun _ _ => isAtom_of_lookup hop hg rfl (by simp)
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
    norm_func, canon_norm_eq (hσ _), top_kept hg, top_mulN hh]
  rw [top_ac hop]
  show (Merge.hom P.baseTop u g h).sum f u _ _ = _
  rw [sum_pair (hat _ _) (hat _ _) (hom_mergeable.mpr ⟨_, _, _, rfl, rfl⟩), hom_combine hg hh,
    DHMonoid.mulN_comm]
  rfl

/-- Cancelling, on normal values: a term with itself is the unit. -/
theorem agree_cancel (hop : P.lookup f = some (.ac u (some .cancel)))
    (hu : P.top u [] = .func u []) (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u (layer P))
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
homomorphic merge's `g` is kept and its `h` is AC without a merge; rules at the root are simple.
A merge or a root given by a general rule or a function is no primitive: it has laws of its own. -/
def Recognized (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u none => (u, .kept) ∈ P.entries
  | .ac u (some (.hom g h)) =>
      (u, .kept) ∈ P.entries ∧ (g, .kept) ∈ P.entries ∧ ∃ u', (h, .ac u' none) ∈ P.entries
  | .ac u (some .cancel) => (u, .kept) ∈ P.entries
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) => False
  | .acOnly => True
  | .group i u => (i, .inverse f u) ∈ P.entries ∧ (u, .kept) ∈ P.entries
  | .inverse m u => (m, .group f u) ∈ P.entries
  | .root (.rules rs) => SimpleRules P f rs
  | .root (.fn _) => False

/-- A primitive normalizes its results by the table's symbols only: two normalizers that agree
on them give it the same normal forms. -/
theorem apply_base_congr {f : TSig.FunSym} {k : SymbolNorm TSig} (hr : Recognized P f k)
    {base base' : NormConstructor TSig} (hb : ∀ g k', (g, k') ∈ P.entries → base g = base' g) :
    k.apply base f = k.apply base' f := by
  funext args
  match k, hr with
  | .kept, _ => rfl
  | .ac u none, _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .ac u (some .cancel), _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .acOnly, _ => rfl
  | .group _ _, _ | .inverse _ _, _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .ac u (some (.hom g h)), ⟨_, hg, u', hh⟩ =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        simp only [SymbolNorm.apply, MergeForm.toMerge, Merge.hom, hb _ _ hg, hb _ _ hh]
  | .root (.rules rs), _ => rfl

theorem mem_equations {e : GTermPattern TSig × GTermPattern TSig} :
    e ∈ P.equations ↔ ∃ f k, (f, k) ∈ P.entries ∧ e ∈ k.equations f := by
  simp [PerSymbol.equations, List.mem_flatMap]

theorem acDecl_of_mem {f u : TSig.FunSym} {m : Option (MergeForm TSig)}
    (h : (f, .ac u m) ∈ P.entries) : (⟨f⟩ : AC.SpineDecl TSig) ∈ P.acDecls :=
  List.mem_filterMap.mpr ⟨(f, .ac u m), h, rfl⟩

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

/-- **A table made of primitives only has its laws**, when the theory's equations are, in any
order, AC for its AC symbols and the equations the table stands for. -/
theorem Laws.ofShapes (hE : ∀ e, e ∈ E ↔ e ∈ P.acSpec.equations ++ P.equations)
    (hs' : ∀ e ∈ P.entries, Recognized P e.1 e.2) : Laws P E P.equations := by
  have hs : ∀ f k, (f, k) ∈ P.entries → Recognized P f k := fun f k h => hs' (f, k) h
  have hEq : ∀ f k, (f, k) ∈ P.entries → ∀ e ∈ k.equations f, e ∈ E := fun f k hk e he =>
    (hE e).mpr (List.mem_append_right _ (mem_equations.mpr ⟨f, k, hk, he⟩))
  have hA : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries → ACU.HasACU E f u := fun hk =>
    { ac := fun e he => (hE e).mpr (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_, acDecl_of_mem hk, he⟩))
      unit := hEq _ _ hk _ List.mem_cons_self }
  have hunit : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries → (u, .kept) ∈ P.entries := by
    intro f u m hk
    have hr := hs _ _ hk
    match m, hr with
    | none, hr => exact hr
    | some (.hom _ _), hr => exact hr.1
    | some .cancel, hr => exact hr
  -- each AC entry's merge has its laws
  have hac : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries →
      MergeLaws (acMerge P u m) E f u (layer P) ∧
        ∀ g g' h, Canon P.top g → Canon P.top g' → Mergeable (acMerge P u m) g g' →
          (acMerge P u m).combine g g' = some h → Canon P.top h := by
    intro f u m hk
    have hr := hs _ _ hk
    match m, hr with
    | none, _ => exact ⟨noKeys_laws, fun g g' _ _ _ hm => absurd hm (not_mergeable_noKeys g g')⟩
    | some (.hom g h), ⟨_, hg, u', hh⟩ =>
        exact ⟨hom_laws (lookup_of_mem hg) (lookup_of_mem hh) (lookup_of_mem hk)
            (lookup_of_mem (hunit hh)) (hA hh) (hEq _ _ hk _ (by simp [SymbolNorm.equations,
              MergeForm.equation])),
          hom_canon (lookup_of_mem hg) (lookup_of_mem hh) (lookup_of_mem (hunit hh))⟩
    | some .cancel, _ =>
        exact ⟨cancel_laws (hEq _ _ hk _ (by simp [SymbolNorm.equations, MergeForm.equation])),
          cancel_canon⟩
  -- each symbol's laws
  have hsym : ∀ f k, P.lookup f = some k → SymbolLaws P E f k := by
    intro f k hl
    have hk := mem_of_lookup hl
    have hr := hs _ _ hk
    match k, hr with
    | .kept, _ => trivial
    | .acOnly, _ => trivial
    | .ac u m, _ =>
        exact ⟨unit_of_kept (lookup_of_mem (hunit hk)), (hA hk).unit, (hac hk).1, (hac hk).2⟩
    | .group i u, hr => exact ⟨lookup_of_mem hr.1, lookup_of_mem hr.2, hEq _ _ hk⟩
    | .inverse m u, hr => exact lookup_of_mem hr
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
    | .group i u, _ =>
        simp only [SymbolNorm.equations, SymbolNorm.groupEquations, List.mem_cons,
          List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    | .ac u m, hr =>
        simp only [SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · match m, hr with
          | none, _ => cases he
          | some (.hom g h), _ => simp [MergeForm.equation] at he; subst he; rfl
          | some .cancel, _ => simp [MergeForm.equation] at he; subst he; rfl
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
        obtain ⟨u, m, hf⟩ | hf | ⟨i, u, hf⟩ := acDecl_entry hd <;> exact isOpaque_of_lookup hf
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
      | .group i u, hr =>
          have hi := isOpaque_of_mem hr.1
          have hu := isOpaque_of_mem hr.2
          simp only [SymbolNorm.equations, SymbolNorm.groupEquations, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [patInTheory, patInTheoryList, hf, hi, hu]
      | .ac u m, hr =>
          have hu := isOpaque_of_mem (hunit hk)
          simp only [SymbolNorm.equations, List.mem_cons] at he
          rcases he with rfl | he
          · simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hf, hu]
          · match m, hr with
            | none, _ => cases he
            | some (.hom g h), ⟨_, hg, u', hh⟩ =>
                simp [MergeForm.equation] at he; subst he
                simp [patInTheory, patInTheoryList, hf, isOpaque_of_mem hg, isOpaque_of_mem hh]
            | some .cancel, _ =>
                simp [MergeForm.equation] at he; subst he
                simp [patInTheory, patInTheoryList, hf, hu]
      | .root (.rules rs), hr => exact simpleRule_inTheory hf (hr.1 e he)
  · -- both sides of each equation have one normal form
    obtain ⟨f, k, hk, he⟩ := mem_equations.mp he
    have hr := hs _ _ hk
    match k, hr with
    | .kept, _ => cases he
    | .acOnly, _ => cases he
    | .inverse _ _, _ => cases he
    | .group i u, hr =>
        exact agree_group (top_group (lookup_of_mem hk)) (top_inverse (lookup_of_mem hr.1))
          (top_kept (lookup_of_mem hr.2) []) (topCanon_of_symbols hsym) he σ
    | .ac u m, hr =>
        have hop := lookup_of_mem hk
        simp only [SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · exact agree_unit hop (top_kept (lookup_of_mem (hunit hk)) []) (hac hk).1 (hac hk).2 σ hσ
        · match m, hr with
          | none, _ => cases he
          | some (.hom g h), ⟨_, hg, u', hh⟩ =>
              simp [MergeForm.equation] at he; subst he
              exact agree_hom hop (lookup_of_mem hg) (lookup_of_mem hh) σ hσ
          | some .cancel, _ =>
              simp [MergeForm.equation] at he; subst he
              exact agree_cancel hop (top_kept (lookup_of_mem (hunit hk)) []) (hac hk).1 σ hσ
    | .root (.rules rs), hr => exact agree_root (lookup_of_mem hk) hr he σ hσ

/-- **The laws of a table of primitives**, written out: `Laws.ofShapes`, its two facts by `simp`
unfolding the given definitions (the table, the theory's equations). -/
syntax "per_symbol_laws" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| per_symbol_laws [$defs,*]) => `(tactic|
      exact Laws.ofShapes
        (fun _ => by
          simp only [$defs,*, EquationalTheory.equations, PerSymbol.equations, PerSymbol.acSpec,
            PerSymbol.acDecls, AC.ACSpec.equations, AC.SpineDecl.equations, Spine.swapEq,
            Tamalean.Spec.Theories.AC.equations, SymbolNorm.equations, SymbolNorm.unitEquation,
            MergeForm.equation, SymbolNorm.isAC, Bool.false_eq_true, reduceIte, List.filterMap_cons,
            List.filterMap_nil, List.flatMap_cons, List.flatMap_nil, Option.map_some,
            Option.map_none, Option.bind_some,
            Option.bind_none, Option.toList_some, Option.toList_none, List.mem_cons,
            List.not_mem_nil, or_false, List.nil_append, List.append_nil, List.cons_append] <;>
          tauto)
        (by simp [$defs,*, Recognized, SimpleRules, SimpleRule, KeptPat, KeptPats]))

end Tamalean.Metatheory.Theories.PerSymbol
