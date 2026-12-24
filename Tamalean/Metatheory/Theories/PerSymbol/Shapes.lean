module

public import Tamalean.Metatheory.Theories.PerSymbol.Action
public import Tamalean.Metatheory.Theories.PerSymbol.Match

/-!
# The builder's primitives, proved once

Each primitive of `PerSymbol` stands for equations (`SymbolNorm.equations`), and has its laws from
facts that are memberships in the table (`Recognized`):

* **AC with a unit** (`SymbolNorm.ac u none`): `f` is associative and commutative, and `f(x, u) = x`
  with `u` kept.  **AC only** and **kept** symbols need nothing.
* **A linear merge** (`MergeForm.linear g n i h one`, `linear_laws`):
  `f(g(…x…), g(…y…)) = g(…h(x, y)…)`, with `g` kept and `h` AC without a merge or a group, or `g`
  an action whose ring's sum is `h` (`linearLaws_action`).
* **Cancelling equal atoms** (`MergeForm.cancel`, `cancel_laws`): `f(x, x) = u`, with `u` kept or
  `f` itself.
* **A group**, its inverse kept in the table, without a merge or with a linear merge at a group's
  sum, `g` with the unit rule (`unitRule`, `linear_groupLaws`, `linear_negLaws`); **an inverse**;
  **a ring's product** over a group.
* **An action** (`RootForm.action`, `rootLaws_action`).
* **Rules at the root** (`RootForm.rules`, `rootLaws_of_rules`): `f(p…) = r`, the arguments `p…`
  of the theory's symbols and the right side variables of the left side under kept symbols
  (`RootRule`), the left sides clashing pairwise.  A rule's arguments are kept (`SimpleRule`), or
  the first is `g(…v…)` at a group's linear merge, and the rules have its unit instance
  `f(u, …) = r[v := e]` (`UnitInstance`).  A rule that is no equation of the theory holds as a
  group's unit rule (`UnitRuleOf`), as a unit instance (`holds_unitInstance`), or by a proof the
  theory gives (`Laws.ofShapes`'s `extra`).

Both sides of each equation an entry agrees on have one normal form (`agreeing`: a group's
Lankford equations, every other entry's own; `agree_unit`, `agree_linear`, `agree_cancel`,
`agree_group`, `agree_linearGroup`, `agree_ring`, `agree_action`, `actionTop_linear`, `agree_root`,
`agree_unitInstance`).  `Laws.ofShapes`: a table of these primitives has its laws when the
theory's equations are AC for its AC symbols and rules the table agrees on, among which are the
equations it stands for, but rules at a root that hold.  `per_symbol_laws` proves its facts by
`simp`.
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

/-! ## Rules at the root -/

section Root

variable (P) in
/-- **A simple rule at the root `f`**: `f(p…) = r`, the arguments `p…` and the right side variables
under kept symbols, the right side's variables among the left side's. -/
def SimpleRule (f : TSig.FunSym) (e : GTermPattern TSig × GTermPattern TSig) : Prop :=
  (∃ ps, e.1 = .func f ps ∧ KeptPats P ps) ∧ KeptPat P e.2 ∧ ∀ x ∈ e.2.metas, x ∈ e.1.metas

variable {f : TSig.FunSym} {rs : List (GTermPattern TSig × GTermPattern TSig)}

/-- `KeptPat`, decided: variables under symbols `kept` accepts. -/
abbrev keptPatB (kept : TSig.FunSym → Bool) : GTermPattern TSig → Bool :=
  patInTheory fun g => !kept g

theorem keptPat_of_check {kept : TSig.FunSym → Bool}
    (hk : ∀ g, kept g = true → (g, .kept) ∈ P.entries) :
    ∀ p : GTermPattern TSig, keptPatB kept p = true → KeptPat P p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; trivial
  | fresh _ => intro h; simp [patInTheory] at h
  | const _ => intro h; simp [patInTheory] at h
  | func g ps ih =>
      intro h
      simp only [keptPatB, patInTheory, Bool.not_not, Bool.and_eq_true] at h
      exact ⟨hk g h.1, keptPats_iff.mpr fun q hq =>
        ih q hq (patInTheoryList_iff.mp h.2 q hq)⟩

/-- `SimpleRule`, decided, with the symbols `kept` accepts as kept. -/
def simpleRuleB (kept : TSig.FunSym → Bool) (f : TSig.FunSym)
    (e : GTermPattern TSig × GTermPattern TSig) : Bool :=
  (match e.1 with
    | .func g ps => decide (g = f) && patInTheoryList (fun g => !kept g) ps
    | _ => false) && keptPatB kept e.2 && e.2.metas.all fun x => decide (x ∈ e.1.metas)

theorem simpleRule_of_check {kept : TSig.FunSym → Bool}
    (hk : ∀ g, kept g = true → (g, .kept) ∈ P.entries)
    {e : GTermPattern TSig × GTermPattern TSig}
    (h : simpleRuleB kept f e = true) : SimpleRule P f e := by
  obtain ⟨l, r⟩ := e
  simp only [simpleRuleB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hr⟩, hm⟩ := h
  refine ⟨?_, keptPat_of_check hk r hr, hm⟩
  match l, hl with
  | .func g ps, hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨rfl, hps⟩ := hl
      exact ⟨ps, rfl, keptPats_iff.mpr fun q hq =>
        keptPat_of_check hk q (patInTheoryList_iff.mp hps q hq)⟩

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

/-- **Both sides of a simple rule have one normal form**, on normal values, at a root that
rewrites by the rules. -/
theorem agree_root {r : RootForm TSig} (hl : P.lookup f = some (.root r))
    (hrw : ∀ args, r.rewrite f args = (RootForm.rules rs).rewrite f args)
    (hc : rs.Pairwise fun a b => clash a.1 b.1 = true)
    {e : GTermPattern TSig × GTermPattern TSig} (hs : SimpleRule P f e) (he : e ∈ rs)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  obtain ⟨⟨ps, hle, hps⟩, hr, hv⟩ := hs
  rw [norm_eval_kept hr fun x _ => hσ x, hle, GTermPattern.eval_func, norm_func, List.map_map]
  have hargs : ps.map (norm P.top ∘ (GTerm.eval · σ)) = ps.map (GTerm.eval · σ) :=
    List.map_congr_left fun q hq => norm_eval_kept (keptPats_iff.mp hps q hq) fun x _ => hσ x
  rw [hargs, top_root hl, hrw, RootForm.rewrite, ← GTermPattern.eval_func, ← hle]
  obtain ⟨l, r⟩ := e
  rw [rewriteBy_eval σ hv hc he]
  rfl

variable (P) in
/-- **A rule at the root `f`**: `f(p…) = r`, the arguments `p…` of the theory's symbols, the right
side variables of the left side under kept symbols. -/
def RootRule (f : TSig.FunSym) (e : GTermPattern TSig × GTermPattern TSig) : Prop :=
  (∃ ps, e.1 = .func f ps ∧ ∀ q ∈ ps, patInTheory P.isOpaque q = true) ∧ KeptPat P e.2 ∧
    ∀ x ∈ e.2.metas, x ∈ e.1.metas

mutual

/-- `p` with the variable `v` replaced by `t`. -/
def replaceVar (v : TermMetaId) (t : GTermPattern TSig) : GTermPattern TSig → GTermPattern TSig
  | .metaVar w => if w = v then t else .metaVar w
  | .fresh n => .fresh n
  | .const c => .const c
  | .func g ps => .func g (replaceVarList v t ps)

/-- `replaceVar`, argument by argument. -/
def replaceVarList (v : TermMetaId) (t : GTermPattern TSig) :
    List (GTermPattern TSig) → List (GTermPattern TSig)
  | [] => []
  | p :: ps => replaceVar v t p :: replaceVarList v t ps

end

theorem replaceVarList_eq (v : TermMetaId) (t : GTermPattern TSig) :
    ∀ ps : List (GTermPattern TSig), replaceVarList v t ps = ps.map (replaceVar v t)
  | [] => rfl
  | p :: ps => by rw [replaceVarList, replaceVarList_eq v t ps]; rfl

theorem eval_replaceVar (v : TermMetaId) (t : GTermPattern TSig) (σ : TermValuation TSig)
    (p : GTermPattern TSig) :
    (replaceVar v t p).eval σ = p.eval fun w => if w = v then t.eval σ else σ w := by
  induction p using GTermPattern.inductionOn with
  | metaVar w => by_cases h : w = v <;> simp [replaceVar, h]
  | fresh n => rfl
  | const c => rfl
  | func g ps ih =>
      rw [replaceVar, replaceVarList_eq, GTermPattern.eval_func, GTermPattern.eval_func,
        List.map_map]
      exact congrArg _ (List.map_congr_left fun q hq => ih q hq)

/-- An element put back at its position. -/
theorem argPut_eraseIdx {α : Type} : ∀ {i : Nat} {l : List α} {a : α}, l[i]? = some a →
    argPut i a (l.eraseIdx i) = l
  | 0, b :: l, a, h => by simp at h; subst h; rfl
  | i + 1, b :: l, a, h => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.eraseIdx_cons_succ, argPut, argPut_eraseIdx h]
  | _, [], _, h => by simp at h

variable (P) in
/-- **The unit rule of a group's linear merge** `op(g(…x…), g(…y…)) = g(…h(x, y)…)`:
`g(…e…) = u`, `e` the unit of `h`'s group and `u` of `op`'s. -/
def UnitRuleOf (e : GTermPattern TSig × GTermPattern TSig) : Prop :=
  ∃ op iv u g n i h ih eu, (op, .group iv u (some (.linear g n i h none))) ∈ P.entries ∧
    (h, .group ih eu none) ∈ P.entries ∧ e = unitRule g n i eu u

variable (P) in
/-- **The unit instance `c` of a rule `e` at `f`**: `e` is `f(g(…v…), …) = r`, `g` the symbol of a
group's linear merge, with `v` at the merge's position, the other arguments kept and `v` not
among them, and `c` is `f(u, …) = r[v := e]`, `u` the group's unit and `e` the unit of the merge's
sum, which `g(…e…)` is. -/
def UnitInstance (f : TSig.FunSym) (e c : GTermPattern TSig × GTermPattern TSig) : Prop :=
  ∃ op iv u g n i h ih eu qs rest v, (op, .group iv u (some (.linear g n i h none))) ∈ P.entries ∧
    (h, .group ih eu none) ∈ P.entries ∧ e.1 = .func f (.func g qs :: rest) ∧
    qs.length = n ∧ qs[i]? = some (.metaVar v) ∧ KeptPats P (qs.eraseIdx i) ∧ KeptPats P rest ∧
    (∀ q ∈ rest, v ∉ q.metas) ∧
    c = (.func f (.func u [] :: rest), replaceVar v (.func eu []) e.2)

/-- **A rule's unit instance holds** when the rule does and `g(…e…) = u` at every key. -/
theorem holds_unitInstance {g u eu : TSig.FunSym} {n i : Nat} {qs rest : List (GTermPattern TSig)}
    {v : TermMetaId} {e : GTermPattern TSig × GTermPattern TSig}
    (he1 : e.1 = .func f (.func g qs :: rest)) (hlen : qs.length = n)
    (hqi : qs[i]? = some (.metaVar v)) (hv : ∀ q ∈ rest, v ∉ q.metas)
    (hunit : ∀ k, k.length + 1 = n →
      EquationalEq E (.func g (argPut i (.func eu []) k)) (.func u []))
    (he : ∀ σ : TermValuation TSig, EquationalEq E (e.1.eval σ) (e.2.eval σ))
    (σ : TermValuation TSig) :
    EquationalEq E ((GTerm.func f (.func u [] :: rest) : GTermPattern TSig).eval σ)
      ((replaceVar v (.func eu []) e.2).eval σ) := by
  let σ' : TermValuation TSig := fun w => if w = v then .func eu [] else σ w
  have hrest : rest.map (GTerm.eval · σ') = rest.map (GTerm.eval · σ) :=
    List.map_congr_left fun q hq => GTermPattern.eval_congr q fun w hw => by
      have : w ≠ v := fun h => hv q hq (h ▸ hw)
      simp [σ', this]
  have hqs : qs.map (GTerm.eval · σ') =
      argPut i (.func eu []) ((qs.eraseIdx i).map (GTerm.eval · σ')) := by
    conv_lhs => rw [← argPut_eraseIdx hqi]
    rw [argPut_map]; simp [σ']
  have hk : ((qs.eraseIdx i).map (GTerm.eval · σ')).length + 1 = n := by
    have hi : i < qs.length := (List.getElem?_eq_some_iff.mp hqi).1
    simp [List.length_eraseIdx, hi]; omega
  have h1 := he σ'
  rw [he1, GTermPattern.eval_func, List.map_cons, GTermPattern.eval_func, hqs, hrest] at h1
  rw [eval_replaceVar]
  simp only [GTermPattern.eval_func, List.map_cons, List.map_nil]
  exact (EquationalEq.congr (.cons (hunit _ hk).symm (eqList_refl _))).trans h1

/-- **Both sides of a rule with a unit instance have one normal form**, on normal values: at a
value that is not the unit, the arguments stay and the rule rewrites them; at the unit, `g(…e…)`
is `u`, and the unit instance rewrites. -/
theorem agree_unitInstance (hl : P.lookup f = some (.root (.rules rs)))
    (hc : rs.Pairwise fun a b => clash a.1 b.1 = true) {g u eu : TSig.FunSym} {n i : Nat}
    (hg : P.lookup g = some (.root (.rules [unitRule g n i eu u]))) (hi : i < n)
    {qs rest : List (GTermPattern TSig)} {v : TermMetaId}
    {e : GTermPattern TSig × GTermPattern TSig}
    (he : e ∈ rs) (hre : RootRule P f e) (hci : (.func f (.func u [] :: rest),
      replaceVar v (.func eu []) e.2) ∈ rs)
    (hrc : ∀ x ∈ (replaceVar v (.func eu []) e.2).metas,
      x ∈ (GTerm.func f (.func u [] :: rest) : GTermPattern TSig).metas)
    (he1 : e.1 = .func f (.func g qs :: rest)) (hlen : qs.length = n)
    (hqi : qs[i]? = some (.metaVar v)) (hqk : KeptPats P (qs.eraseIdx i)) (hrk : KeptPats P rest)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  obtain ⟨-, hr, hvars⟩ := hre
  rw [norm_eval_kept hr fun x _ => hσ x, he1]
  simp only [GTermPattern.eval_func, List.map_cons, norm_func]
  have hkept : ∀ {ps : List (GTermPattern TSig)}, KeptPats P ps →
      ps.map (norm P.top ∘ (GTerm.eval · σ)) = ps.map (GTerm.eval · σ) := fun hps =>
    List.map_congr_left fun q hq => norm_eval_kept (keptPats_iff.mp hps q hq) fun x _ => hσ x
  have hqs : qs.map (GTerm.eval · σ) = argPut i (σ v) ((qs.eraseIdx i).map (GTerm.eval · σ)) := by
    conv_lhs => rw [← argPut_eraseIdx hqi]
    rw [argPut_map]; rfl
  have hqn : qs.map (norm P.top ∘ (GTerm.eval · σ)) = qs.map (GTerm.eval · σ) := by
    conv_lhs => rw [← argPut_eraseIdx hqi]
    conv_rhs => rw [← argPut_eraseIdx hqi]
    rw [argPut_map, argPut_map, hkept hqk]
    simp [canon_norm_eq (hσ v)]
  have hk : ((qs.eraseIdx i).map (GTerm.eval · σ)).length + 1 = n := by
    have hi' : i < qs.length := (List.getElem?_eq_some_iff.mp hqi).1
    simp [List.length_eraseIdx, hi']; omega
  rw [List.map_map, List.map_map, hqn, hkept hrk, top_eq_baseTop_root hg, hqs,
    baseTop_unitRule hg hi hk, top_root hl]
  split_ifs with hu
  · have h := rewriteBy_eval σ hrc hc hci
    simp only [GTermPattern.eval_func, List.map_cons, List.map_nil] at h
    rw [RootForm.rewrite, h, Option.getD_some, eval_replaceVar]
    exact GTermPattern.eval_congr _ fun w _ => by
      by_cases hw : w = v
      · subst hw; simp [hu]
      · simp [hw]
  · have h := rewriteBy_eval σ hvars hc he
    rw [he1, GTermPattern.eval_func, List.map_cons, GTermPattern.eval_func, hqs] at h
    rw [RootForm.rewrite, h]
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
theorem agree_cancel {m : Option (MergeForm TSig)} (hop : P.lookup f = some (.ac u m))
    (hm : acMerge P u m = Merge.cancel) (hu : P.top u [] = .func u [])
    (hM : MergeLaws (Merge.cancel (TSig := TSig)) E f u (layer P) fun _ => True)
    (σ : TermValuation TSig) (hσ : ∀ x, Canon P.top (σ x)) :
    norm P.top ((GTerm.func f [x, x] : GTermPattern TSig).eval σ) =
      norm P.top ((GTerm.func u [] : GTermPattern TSig).eval σ) := by
  simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
    norm_func, canon_norm_eq (hσ _), hu]
  rw [top_ac hop, hm]
  exact sum_self hM _

end Agree

/-! ## A table of primitives -/

variable (P) in
/-- An action's product of exponents: a group's entry, or a ring's. -/
def ExpsEntry : Exponents TSig → Prop
  | .group m i o => (m, .group i o none) ∈ P.entries
  | .ring a ng z m o => (m, .ring a ng z o) ∈ P.entries

variable (P) in
/-- **What a primitive needs**, as memberships in the table: an AC symbol's unit is kept, or with
cancelling is the symbol itself (xor's symbols are read at any arity); a linear
merge's `g` is kept, of an arity past `i`, with `h` AC without a merge or a group, or is an action
over the ring whose sum is `h`, in its exponent; a group's linear merge has a group as `h`, and
`g` with the unit rule (`unitRule`); an inverse's group is in the table; a ring's sum is a group
and its unit kept, its symbols distinct at a ring's arities; a rule at the root is over the
theory's symbols, its right side kept, and its arguments are kept or it has its unit instance
among the rules (`UnitInstance`), the left sides clashing pairwise; an action's product is a
group's or a ring's entry, its absorbing base kept, and the symbol it distributes over AC with
that unit, without a merge or with the merge linear in its exponent over a ring's sum.
A hand-written entry (`SymbolNorm.handWritten`) needs nothing of the table: its laws are its
author's (`HandLaws`). -/
def Recognized (f : TSig.FunSym) : SymbolNorm TSig → Prop
  | .kept => True
  | .ac u none => (u, .kept) ∈ P.entries
  | .ac u (some (.linear g n i h one)) =>
      (u, .kept) ∈ P.entries ∧
        (((g, .kept) ∈ P.entries ∧ i < n ∧ one = none ∧
          ∃ e, (h, .ac e none) ∈ P.entries ∨ ∃ i', (h, .group i' e none) ∈ P.entries) ∨
        ∃ ng z m o, (g, .root (.action (.ring h ng z m o) u (some f))) ∈ P.entries ∧ n = 2 ∧
          i = 1 ∧ one = some o)
  | .ac u (some .cancel) => (u, .kept) ∈ P.entries ∨ u = f
  | .ac _ (some (.rule _)) | .ac _ (some (.fn _)) => True
  | .acOnly => True
  | .group i u none => (i, .inverse f u) ∈ P.entries ∧ (u, .kept) ∈ P.entries
  | .group iv u (some (.linear g n i h one)) =>
      (iv, .inverse f u) ∈ P.entries ∧ (u, .kept) ∈ P.entries ∧ i < n ∧ one = none ∧
        ∃ ih e, (h, .group ih e none) ∈ P.entries ∧
          (g, .root (.rules [unitRule g n i e u])) ∈ P.entries
  | .group _ _ (some _) => True
  | .inverse m u => ∃ mg, (m, .group f u mg) ∈ P.entries
  | .ring a n z o => (a, .group n z none) ∈ P.entries ∧ (o, .kept) ∈ P.entries ∧
      [a, n, z, f, o].Nodup ∧ [a, n, z, f, o].map TSig.funArity = [2, 1, 0, 2, 0]
  | .root (.rules rs) =>
      (∀ e ∈ rs, RootRule P f e ∧ (SimpleRule P f e ∨ ∃ c ∈ rs, UnitInstance P f e c)) ∧
        rs.Pairwise fun a b => clash a.1 b.1 = true
  | .root (.fn _) => True
  | .root (.action X n over) =>
      (n, .kept) ∈ P.entries ∧ ExpsEntry P X ∧
        match over with
        | none => True
        | some g => (g, .ac n none) ∈ P.entries ∨ ∃ a ng z m o, X = .ring a ng z m o ∧
            (g, .ac n (some (.linear f 2 1 a (some o)))) ∈ P.entries

/-- **The equations an entry's normal forms agree on**: a group's without a merge, Lankford's;
any other's, those it stands for. -/
def agreeing (f : TSig.FunSym) : SymbolNorm TSig → Equations TSig
  | .group i u none => lankford f i u
  | k => k.equations f

variable (P) in
/-- The equations the table's normal forms agree on, entry by entry. -/
def tableAgreeing : Equations TSig := P.entries.flatMap fun e => agreeing e.1 e.2

variable (P) in
/-- **A rule at the root that is no equation of the theory holds**: it is one of `extra`, which
the theory proves, a group's unit rule, or the unit instance of a rule among `rules`. -/
def RuleHolds (rules extra : Equations TSig) (f : TSig.FunSym) :
    SymbolNorm TSig → GTermPattern TSig × GTermPattern TSig → Prop
  | .root (.rules rs), r =>
      r ∈ extra ∨ UnitRuleOf P r ∨ ∃ e ∈ rs, e ∈ rules ∧ UnitInstance P f e r
  | _, _ => False

variable (P) in
/-- **An agreed rule**: an equation over the table's symbols whose two sides have one normal form
on normal values. -/
def AgreedRule (e : GTermPattern TSig × GTermPattern TSig) : Prop :=
  (patInTheory P.isOpaque e.1 = true ∧ patInTheory P.isOpaque e.2 = true) ∧
    ∀ σ : TermValuation TSig, (∀ x, Canon P.top (σ x)) →
      norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ)

variable (P E) in
/-- **The laws of a hand-written entry**, its author's: the laws of its kind, and the equations
it agrees on are agreed rules. -/
def HandLaws (f : TSig.FunSym) (k : SymbolNorm TSig) : Prop :=
  SymbolLaws P E f k ∧ ∀ e ∈ agreeing f k, AgreedRule P e

theorem rootRule_of_simple {f : TSig.FunSym} {e : GTermPattern TSig × GTermPattern TSig}
    (h : SimpleRule P f e) : RootRule P f e :=
  let ⟨⟨ps, hps, hk⟩, hr, hm⟩ := h
  ⟨⟨ps, hps, fun q hq => patInTheory_of_kept q (keptPats_iff.mp hk q hq)⟩, hr, hm⟩

/-- Simple rules at the root, their left sides clashing pairwise, are a primitive. -/
theorem recognized_simple {f : TSig.FunSym} {rs : Equations TSig}
    (hs : ∀ e ∈ rs, SimpleRule P f e) (hc : rs.Pairwise fun a b => clash a.1 b.1 = true) :
    Recognized P f (.root (.rules rs)) :=
  ⟨fun e he => ⟨rootRule_of_simple (hs e he), .inl (hs e he)⟩, hc⟩

theorem recognized_of_handWritten {f : TSig.FunSym} :
    ∀ {k : SymbolNorm TSig}, k.handWritten = true → Recognized P f k
  | .root (.fn _), _ | .ac _ (some (.rule _)), _ | .ac _ (some (.fn _)), _
  | .group _ _ (some .cancel), _ | .group _ _ (some (.rule _)), _
  | .group _ _ (some (.fn _)), _ => trivial

/-- `RuleHolds` with more rules. -/
theorem RuleHolds.mono {rules rules' extra : Equations TSig} (h : ∀ r ∈ rules, r ∈ rules')
    {f : TSig.FunSym} : ∀ {k : SymbolNorm TSig} {r}, RuleHolds P rules extra f k r →
      RuleHolds P rules' extra f k r
  | .root (.rules _), _, .inl hr => .inl hr
  | .root (.rules _), _, .inr (.inl hr) => .inr (.inl hr)
  | .root (.rules _), _, .inr (.inr ⟨e, he, her, hc⟩) => .inr (.inr ⟨e, he, h e her, hc⟩)

/-- A primitive normalizes its results by the table's symbols only: two normalizers and entries
that agree on them give it the same normal forms. -/
theorem apply_base_congr (hr : ∀ e ∈ P.entries, Recognized P e.1 e.2)
    (hnh : ∀ e ∈ P.entries, e.2.handWritten = false) {f : TSig.FunSym}
    {k : SymbolNorm TSig} (hk : (f, k) ∈ P.entries)
    {look look' : TSig.FunSym → Option (SymbolNorm TSig)} {base base' : NormConstructor TSig}
    (hb : ∀ g k', (g, k') ∈ P.entries → base g = base' g ∧ look g = some k' ∧ look' g = some k') :
    k.apply look base f = k.apply look' base' f := by
  funext args
  match k, hr _ hk with
  | .kept, _ => rfl
  | .ac u none, _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .ac u (some .cancel), _ => rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .acOnly, _ => rfl
  | .group _ _ none, _ | .ring _ _ _ _, _ =>
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rfl
  | .group _ u (some (.linear g n i h one)), ⟨_, _, _, hone, ih, e, hh, hg⟩ =>
      subst hone
      have hinv : SymbolNorm.invOf look h = SymbolNorm.invOf look' h := by
        simp [SymbolNorm.invOf, (hb _ _ hh).2.1, (hb _ _ hh).2.2]
      have hneg : (MergeForm.linear g n i h none).neg (SymbolNorm.invOf look) base u =
          (MergeForm.linear g n i h none).neg (SymbolNorm.invOf look') base' u := by
        have hih := (hb _ _ (hr _ hh).1).1
        have h1 : SymbolNorm.invOf look h = some ih := by simp [SymbolNorm.invOf, (hb _ _ hh).2.1]
        have h2 : SymbolNorm.invOf look' h = some ih := by simp [SymbolNorm.invOf, (hb _ _ hh).2.2]
        funext t; simp only [MergeForm.neg, linBuild, h1, h2, (hb _ _ hg).1]
        rcases linSplit g n i none t with _ | ⟨k, v⟩ <;> simp [hih]
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        simp only [SymbolNorm.apply, MergeForm.toMerge, Merge.linear, linBuild,
          (hb _ _ hg).1, (hb _ _ hh).1, hneg]
  | .inverse m u, ⟨mg, hm⟩ =>
      have hl := (hb _ _ hm).2
      match mg, hr _ hm with
      | none, _ =>
          rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp only [SymbolNorm.apply, hl.1, hl.2]
      | some .cancel, _ | some (.rule _), _ | some (.fn _), _ => cases hnh _ hm
      | some (.linear g n i h one), ⟨_, _, _, hone, ih, e, hh, hg⟩ =>
          subst hone
          have hinv : SymbolNorm.invOf look h = SymbolNorm.invOf look' h := by
            simp [SymbolNorm.invOf, (hb _ _ hh).2.1, (hb _ _ hh).2.2]
          have hneg : (MergeForm.linear g n i h none).neg (SymbolNorm.invOf look) base u =
              (MergeForm.linear g n i h none).neg (SymbolNorm.invOf look') base' u := by
            have hih := (hb _ _ (hr _ hh).1).1
            have h1 : SymbolNorm.invOf look h = some ih := by
              simp [SymbolNorm.invOf, (hb _ _ hh).2.1]
            have h2 : SymbolNorm.invOf look' h = some ih := by
              simp [SymbolNorm.invOf, (hb _ _ hh).2.2]
            funext t; simp only [MergeForm.neg, linBuild, h1, h2, (hb _ _ hg).1]
            rcases linSplit g n i none t with _ | ⟨k, v⟩ <;> simp [hih]
          rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
            simp only [SymbolNorm.apply, hl.1, hl.2, MergeForm.toMerge,
              Merge.linear, linBuild, (hb _ _ hg).1, (hb _ _ hh).1, hneg]
  | .ac u (some (.linear g n i h one)), ⟨_, hr'⟩ =>
      obtain ⟨hg, hh⟩ : (∃ k', (g, k') ∈ P.entries) ∧ ∃ k', (h, k') ∈ P.entries := by
        rcases hr' with ⟨hg, _, _, e, hh⟩ | ⟨ng, z, m, o, hg, _⟩
        · exact ⟨⟨_, hg⟩, hh.elim (fun h => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩⟩
        · obtain ⟨-, hm, -⟩ := hr _ hg
          obtain ⟨ha, -⟩ := hr _ hm
          exact ⟨⟨_, hg⟩, _, ha⟩
      obtain ⟨_, hg⟩ := hg
      obtain ⟨_, hh⟩ := hh
      rcases args with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        simp only [SymbolNorm.apply, MergeForm.toMerge, Merge.linear, linBuild, (hb _ _ hg).1,
          (hb _ _ hh).1]
  | .root (.rules rs), _ => rfl
  | .root (.action _ _ _), _ => rfl
  | .group _ _ (some .cancel), _ | .group _ _ (some (.rule _)), _
  | .group _ _ (some (.fn _)), _ | .ac _ (some (.rule _)), _ | .ac _ (some (.fn _)), _
  | .root (.fn _), _ => cases hnh _ hk

theorem mem_equations {e : GTermPattern TSig × GTermPattern TSig} :
    e ∈ P.equations ↔ ∃ f k, (f, k) ∈ P.entries ∧ e ∈ k.equations f := by
  simp [PerSymbol.equations, List.mem_flatMap]

theorem mem_tableAgreeing {e : GTermPattern TSig × GTermPattern TSig} :
    e ∈ tableAgreeing P ↔ ∃ f k, (f, k) ∈ P.entries ∧ e ∈ agreeing f k := by
  simp [tableAgreeing, List.mem_flatMap]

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

theorem freshFree_of_inTheory {isOp : TSig.FunSym → Bool} (p : GTermPattern TSig) :
    patInTheory isOp p = true → p.freshFree = true := by
  induction p using GTermPattern.inductionOn with
  | metaVar _ => intro _; rfl
  | fresh n => intro h; cases h
  | const s => intro h; cases h
  | func g ps ih =>
      intro h
      simp only [patInTheory, Bool.and_eq_true] at h
      have hps := patInTheoryList_iff.mp h.2
      exact freshFreeList_of ps fun q hq => ih q hq (hps q hq)

private theorem inTheory_func {f : TSig.FunSym} {ps : List (GTermPattern TSig)}
    (hf : P.isOpaque f = false) (hps : ∀ p ∈ ps, patInTheory P.isOpaque p = true) :
    patInTheory P.isOpaque (.func f ps) = true := by
  simp only [patInTheory, hf, Bool.not_false, Bool.true_and]
  exact patInTheoryList_iff.mpr hps

private theorem linPats_inTheory {n i : Nat} {v : GTermPattern TSig}
    (hv : patInTheory P.isOpaque v = true) :
    ∀ q ∈ linPats n i v, patInTheory P.isOpaque q = true := fun q hq => by
  rcases mem_argPut.mp hq with rfl | hq
  · exact hv
  · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq; rfl

/-- **A table of primitives has its laws**, when the theory's equations are, in any order, AC for
its AC symbols and `rules`, which its normal forms agree on (or which are agreed rules), and the
equations the table stands for are among `rules`, or are rules at a root that hold: in `extra`,
with a proof each, a group's unit rule, or a rule's unit instance.  A hand-written entry comes
with its laws. -/
theorem Laws.ofShapes {rules : Equations TSig} (extra : Equations TSig)
    (hE : ∀ e, e ∈ E ↔ e ∈ P.acSpec.equations ++ rules)
    (hrules : ∀ e ∈ rules, e ∈ tableAgreeing P ∨ AgreedRule P e)
    (heqs : ∀ e ∈ P.entries, ∀ r ∈ e.2.equations e.1, r ∈ rules ∨ RuleHolds P rules extra e.1 e.2 r)
    (hextra : ∀ e ∈ extra, ∀ σ : TermValuation TSig, EquationalEq E (e.1.eval σ) (e.2.eval σ))
    (hs' : ∀ e ∈ P.entries, Recognized P e.1 e.2)
    (hhand : ∀ e ∈ P.entries, e.2.handWritten = true → HandLaws P E e.1 e.2) : Laws P E rules := by
  have hs : ∀ f k, (f, k) ∈ P.entries → Recognized P f k := fun f k h => hs' (f, k) h
  have hw : ∀ {f k}, (f, k) ∈ P.entries → k.handWritten = true → HandLaws P E f k :=
    fun h hk => hhand _ h hk
  have hrE : ∀ {r}, r ∈ rules → r ∈ E := fun h => (hE _).mpr (List.mem_append_right _ h)
  -- the equations of an entry that is no rules at a root are the theory's
  have hEq : ∀ f k, (f, k) ∈ P.entries → (∀ rs, k ≠ .root (.rules rs)) →
      ∀ e ∈ k.equations f, e ∈ E := fun f k hk hnr e he => by
    rcases heqs (f, k) hk e he with h | h
    · exact hrE h
    · match k, h with
      | .root (.rules rs), _ => exact absurd rfl (hnr rs)
  have hAC : ∀ {f k}, (f, k) ∈ P.entries → k.isAC = true → (AC.acSpec₁ f).equations ⊆ E :=
    fun hk hac e he => (hE e).mpr (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, acDecl_of_mem hk hac, by simpa [AC.ACSpec.equations,
        AC.acSpec₁] using he⟩))
  have hA : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries → ACU.HasACU E f u := fun hk =>
    { ac := hAC hk rfl, unit := hEq _ _ hk (by simp) _ List.mem_cons_self }
  have hG : ∀ {f i u m}, (f, SymbolNorm.group i u m) ∈ P.entries → DHGroup.HasGroup E f i u :=
    fun hk => hasGroup_of_mem (hAC hk rfl) fun e he =>
      hEq _ _ hk (by simp) e (List.mem_append_left _ he)
  -- an AC symbol's unit is a constant of the theory, kept or the symbol itself
  have hunit : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries →
      (P.top u [] = .func u [] ∧ layer P u = true) ∧ P.isOpaque u = false := by
    intro f u m hk
    have hkept : (u, .kept) ∈ P.entries →
        (P.top u [] = .func u [] ∧ layer P u = true) ∧ P.isOpaque u = false := fun h =>
      ⟨unit_of_kept (lookup_of_mem h), isOpaque_of_mem h⟩
    match m, hs _ _ hk with
    | none, hr => exact hkept hr
    | some (.linear _ _ _ _ _), hr => exact hkept hr.1
    | some .cancel, hr =>
        rcases hr with hr | rfl
        · exact hkept hr
        · exact ⟨⟨by rw [top_of_lookup (lookup_of_mem hk)]; rfl, layer_of_mem hk⟩,
            isOpaque_of_mem hk⟩
    | some (.rule _), _ | some (.fn _), _ =>
        have hu := (hw hk rfl).1.1
        exact ⟨hu, by simpa [layer] using hu.2⟩
  have hlook : ∀ {f k}, (f, k) ∈ P.entries → P.lookup f = some k := lookup_of_mem
  have hne : ∀ {f g k k'}, (f, k) ∈ P.entries → (g, k') ∈ P.entries → k ≠ k' → f ≠ g :=
    fun hf hg hk hfg => hk (Option.some.inj ((hlook hf).symm.trans (hfg ▸ hlook hg)))
  -- a group's merge's sum, by its unit law
  have hunitLaw : ∀ {h i e m}, (h, SymbolNorm.group i e m) ∈ P.entries →
      ∀ a, EquationalEq E (.func h [a, .func e []]) a := fun hh a => by
    simpa [x] using EquationalEq.equation (hEq _ _ hh (by simp) (SymbolNorm.unitEquation _ _)
      (by simp [SymbolNorm.equations, SymbolNorm.groupEquations])) fun _ => a
  -- a linear merge's equation, at every key
  have hlinA : ∀ {f u g n i h one}, (f, SymbolNorm.ac u (some (.linear g n i h one))) ∈ P.entries →
      ∀ ks a b, ks.length + 1 = n → EquationalEq E
        (.func f [.func g (argPut i a ks), .func g (argPut i b ks)])
        (.func g (argPut i (.func h [a, b]) ks)) := fun hk =>
    linear_of_mem (hEq _ _ hk (by simp) _ (by simp [SymbolNorm.equations, MergeForm.equation]))
  have hlinG : ∀ {f iv u g n i h one},
      (f, SymbolNorm.group iv u (some (.linear g n i h one))) ∈ P.entries →
      ∀ ks a b, ks.length + 1 = n → EquationalEq E
        (.func f [.func g (argPut i a ks), .func g (argPut i b ks)])
        (.func g (argPut i (.func h [a, b]) ks)) := fun hk =>
    linear_of_mem (hEq _ _ hk (by simp) _ (by simp [SymbolNorm.equations, MergeForm.equation]))
  -- a group's linear merge: `g` at the sum's unit is the group's unit
  have hUR : ∀ {f iv u g n i h one ih e},
      (f, SymbolNorm.group iv u (some (.linear g n i h one))) ∈ P.entries →
      (h, SymbolNorm.group ih e none) ∈ P.entries →
      ∀ ks, ks.length + 1 = n → EquationalEq E (.func g (argPut i (.func e []) ks)) (.func u []) :=
    fun hk hh _ hks => linear_unit (hG hk) (hunitLaw hh) (hlinG hk) hks
  -- a linear merge's sum
  have hsum : ∀ {h e}, ((h, .ac e none) ∈ P.entries ∨ ∃ i', (h, .group i' e none) ∈ P.entries) →
      SumLaws P E (Canon P.top) h e ∧ ∀ a b, P.top h [a, b] = P.baseTop h [a, b] := by
    rintro h e (hh | ⟨i', hh⟩)
    · have hl := hlook hh
      refine ⟨sumLaws_ac hl (hlook (hs _ _ hh)) (hA hh), fun a b => ?_⟩
      rw [top_mulN hl, baseTop_of_lookup hl]; rfl
    · have hl := hlook hh
      have hr := hs _ _ hh
      refine ⟨sumLaws_group hl (hlook hr.1) (hlook hr.2) (hG hh), fun a b => ?_⟩
      rw [top_group hl, baseTop_of_lookup hl]; rfl
  -- an action's exponents
  have hexps : ∀ {g X n over}, (g, SymbolNorm.root (.action X n over)) ∈ P.entries →
      ExpsLaws P E X := by
    intro g X n over hk
    obtain ⟨-, hX, -⟩ := hs _ _ hk
    match X, hX with
    | .group m i o, hm =>
        obtain ⟨hi, ho⟩ := hs _ _ hm
        exact expsLaws_group (hlook hm) (hlook hi) (hlook ho) (hG hm)
    | .ring a ng z m o, hm =>
        obtain ⟨ha, ho, hd, har, hE'⟩ : _ ∧ _ ∧ _ ∧ _ ∧ True := ⟨(hs _ _ hm).1, (hs _ _ hm).2.1,
          (hs _ _ hm).2.2.1, (hs _ _ hm).2.2.2, trivial⟩
        obtain ⟨hng, hz⟩ := hs _ _ ha
        refine expsLaws_ring (hd := hd) (har := har) (hlook hm)
          (ringOps (hlook hm) (hlook ha) (hlook hng) (hlook hz) (hlook ho)) ?_ (hlook ha)
          (hlook hng) (hlook hz) (hlook ho)
        rw [Engine.Theories.ExpRing.eqs_eq]
        intro e he
        simp only [List.mem_append] at he
        rcases he with (he | he) | he
        · exact hAC ha rfl he
        · exact hAC hm rfl he
        · simp only [Engine.Theories.ExpRing.eqsWithoutAC, List.mem_cons, List.not_mem_nil,
            or_false] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact hEq _ _ ha (by simp) _ (by simp [SymbolNorm.equations,
              SymbolNorm.groupEquations, SymbolNorm.unitEquation, GTermPattern.x])
          · exact hEq _ _ ha (by simp) _ (by simp [SymbolNorm.equations,
              SymbolNorm.groupEquations])
          · exact hEq _ _ hm (by simp) _ (by simp [SymbolNorm.equations,
              SymbolNorm.ringEquations, SymbolNorm.unitEquation, GTermPattern.x])
          · exact hEq _ _ hm (by simp) _ (by simp [SymbolNorm.equations,
              SymbolNorm.ringEquations, GTermPattern.x, GTermPattern.y, GTermPattern.z])
  have hActEqs : ∀ {g X n over}, (g, SymbolNorm.root (.action X n over)) ∈ P.entries →
      ActionEqs E X n g over := fun hk =>
    actionEqs_of_mem fun e he => hEq _ _ hk (by simp) e
      (by simpa [SymbolNorm.equations, RootForm.equations] using he)
  -- each AC entry's merge has its laws
  have hac : ∀ {f u m}, (f, SymbolNorm.ac u m) ∈ P.entries →
      MergeLaws (acMerge P u m) E f u (layer P) (CanonAtom P.top f u) := by
    intro f u m hk
    have hr := hs _ _ hk
    match m, hr with
    | none, _ => exact noKeys_laws
    | some (.linear g n i h one), ⟨hu, hr'⟩ =>
        rcases hr' with ⟨hg, hi, hone, e, hh⟩ | ⟨ng, z, ml, o, hg, hn, hi, hone⟩
        · subst hone
          exact linear_laws (linearLaws_kept (hlook hk) (hlook hg) hi (hsum hh).1 (hlinA hk))
        · subst hn hi hone
          obtain ⟨-, hml, -⟩ := hs _ _ hg
          obtain ⟨hh, -⟩ := hs _ _ hml
          obtain ⟨hng, hz⟩ := hs _ _ hh
          exact linear_laws (linearLaws_action (hlook hg) (hexps hg) (hlook hu)
            (fun g' hg' => by cases hg'; exact hne hk hg (by simp)) (hlook hk)
            (sumLaws_group (hlook hh) (hlook hng) (hlook hz) (hG hh))
            (fun s _ => by simp [Exponents.isZero]) (hActEqs hg) (hA hk) (hlinA hk))
    | some .cancel, _ =>
        exact cancel_laws (hEq _ _ hk (by simp) _
          (by simp [SymbolNorm.equations, MergeForm.equation]))
    | some (.rule _), _ | some (.fn _), _ => exact (hw hk rfl).1.2.2
  -- each group entry's merge and its negation have their laws
  have hgrp : ∀ {f iv u m}, (f, SymbolNorm.group iv u m) ∈ P.entries →
      MergeLaws (acMerge P u m) E f u (layer P) (GroupAtom P.top f iv u) ∧
        NegLaws (acMerge P u m) (groupNeg P u m) E f iv u (layer P) (GroupAtom P.top f iv u) := by
    intro f iv u m hk
    match m, hs _ _ hk with
    | none, _ => exact ⟨noKeys_laws, negLaws_noKeys⟩
    | some (.linear g n i h one), ⟨hiv, hu, hi, hone, ih, e, hh, hg⟩ =>
        subst hone
        obtain ⟨hih, he⟩ := hs _ _ hh
        have hL := linearLaws_unitRule (hlook hg) (hlook hk) (hlook hu) hi
          (sumLaws_group (hlook hh) (hlook hih) (hlook he) (hG hh)) (hlinG hk) (hUR hk hh)
        have hgf : g ≠ f := hne hg hk (by simp)
        have hgi : g ≠ iv := hne hg hiv (by simp)
        exact ⟨linear_groupLaws hL hgf hgi, linear_negLaws hL (hG hk) (hG hh) (hlook hh)
          (hlook hih) (hlook he) hgf hgi fun ks hks => by
            rw [baseTop_unitRule (hlook hg) hi hks, ite_eq_left rfl]⟩
    | some .cancel, _ | some (.rule _), _ | some (.fn _), _ =>
        obtain ⟨-, -, -, hM, hN⟩ := (hw hk rfl).1
        exact ⟨hM, hN⟩
  -- every rule at a root holds
  have hhold : ∀ {f rs}, (f, SymbolNorm.root (.rules rs)) ∈ P.entries →
      ∀ e ∈ rs, ∀ σ : TermValuation TSig, EquationalEq E (e.1.eval σ) (e.2.eval σ) := by
    intro f rs hk r hr σ
    have hmem : r ∈ (SymbolNorm.root (.rules rs)).equations f := by
      simpa [SymbolNorm.equations, RootForm.equations] using hr
    rcases heqs (f, _) hk r hmem with h | h | h | ⟨e, he, her, hu⟩
    · exact EquationalEq.equation (hrE h) σ
    · exact hextra r h σ
    · obtain ⟨op, iv, u, g, n, i, h', ih, eu, hop, hh, rfl⟩ := h
      exact unitRule_holds (hUR hop hh) (by have := (hs _ _ hop).2.2.1; omega) σ
    · obtain ⟨op, iv, u, g, n, i, h', ih, eu, qs, rest, v, hop, hh, he1, hlen, hqi, -, -, hv,
        rfl⟩ := hu
      exact holds_unitInstance he1 hlen hqi hv (hUR hop hh)
        (EquationalEq.equation (hrE her)) σ
  -- each symbol's laws
  have hsym : ∀ f k, P.lookup f = some k → SymbolLaws P E f k := by
    intro f k hl
    have hk := mem_of_lookup hl
    by_cases hkw : k.handWritten = true
    · exact (hw hk hkw).1
    match k, hs _ _ hk with
    | .kept, _ => trivial
    | .acOnly, _ => trivial
    | .ac u m, _ => exact ⟨(hunit hk).1, (hA hk).unit, hac hk⟩
    | .group iv u m, hr =>
        have hiu : (iv, SymbolNorm.inverse f u) ∈ P.entries ∧ (u, SymbolNorm.kept) ∈ P.entries := by
          match m, hr with
          | none, hr => exact hr
          | some (.linear _ _ _ _ _), hr => exact ⟨hr.1, hr.2.1⟩
          | some .cancel, _ | some (.rule _), _ | some (.fn _), _ => exact absurd rfl hkw
        exact ⟨hlook hiu.1, hlook hiu.2, fun e he => hEq _ _ hk (by simp) e
          (List.mem_append_left _ he), (hgrp hk).1, (hgrp hk).2⟩
    | .inverse m u, ⟨mg, hm⟩ => exact ⟨mg, hlook hm⟩
    | .ring a n z o, hr =>
        exact ⟨hlook hr.1, hlook hr.2.1, hr.2.2.1, hr.2.2.2, hEq _ _ hk (by simp)⟩
    | .root (.rules rs), hr =>
        exact rootLaws_of_rules (fun e he => (hr.1 e he).1) (hhold hk)
    | .root (.action X n over), ⟨hn, _, hov⟩ =>
        refine rootLaws_action hl (hexps hk) (hlook hn) (fun g hg => ?_) (hActEqs hk)
          fun g hg => ?_
        · subst hg
          rcases hov with hg | ⟨a, ng, z, ml, o, rfl, hg⟩
          · exact ⟨none, ⟨hlook hg, .inl rfl⟩, hac hg⟩
          · exact ⟨_, ⟨hlook hg, .inr ⟨a, rfl⟩⟩, hac hg⟩
        · subst hg
          rcases hov with hg | ⟨a, ng, z, ml, o, rfl, hg⟩
          · exact hA hg
          · exact hA hg
    | .root (.fn _), _ => exact absurd rfl hkw
  have hop : ∀ {g k}, (g, k) ∈ P.entries → P.isOpaque g = false := isOpaque_of_mem
  have hlinIn : ∀ {f g h : TSig.FunSym} {n i : Nat}, P.isOpaque f = false →
      P.isOpaque g = false → P.isOpaque h = false →
      patInTheory P.isOpaque (.func f [.func g (linPats n i (.metaVar ⟨i⟩)),
        .func g (linPats n i (.metaVar ⟨i + 1⟩))]) = true ∧
      patInTheory P.isOpaque (.func g (linPats n i (.func h [.metaVar ⟨i⟩,
        .metaVar ⟨i + 1⟩]))) = true := by
    intro f g h n i hf hg hh
    refine ⟨inTheory_func hf fun p hp => ?_, inTheory_func hg (linPats_inTheory
      (inTheory_func hh fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> rfl))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact inTheory_func hg (linPats_inTheory rfl)
  -- the equations the entries agree on are over the theory's symbols
  have hInT : ∀ f k, (f, k) ∈ P.entries → ∀ e ∈ agreeing f k,
      patInTheory P.isOpaque e.1 = true ∧ patInTheory P.isOpaque e.2 = true := by
    intro f k hk e he
    have hf := hop hk
    by_cases hkw : k.handWritten = true
    · exact ((hw hk hkw).2 e he).1
    match k, hs _ _ hk with
    | .kept, _ | .acOnly, _ | .inverse _ _, _ => simp [agreeing, SymbolNorm.equations] at he
    | .group iv u none, hr =>
        have hi := hop hr.1
        have hu := hop hr.2
        simp only [agreeing, lankford, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [patInTheory, patInTheoryList, hf, hi, hu]
    | .group iv u (some (.linear g n i h one)), ⟨hiv, hu, _, _, ih, e', hh, hg⟩ =>
        simp only [agreeing, SymbolNorm.equations, SymbolNorm.groupEquations,
          SymbolNorm.unitEquation, MergeForm.equation, Option.bind_some, Option.toList_some,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp [patInTheory, patInTheoryList, hf, hop hu]
        · simp [patInTheory, patInTheoryList, hf, hop hu, hop hiv]
        · exact hlinIn hf (hop hg) (hop hh)
    | .ring a n z o, hr =>
        have ha := hop hr.1
        have ho := hop hr.2.1
        simp only [agreeing, SymbolNorm.equations, SymbolNorm.ringEquations,
          SymbolNorm.unitEquation, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [patInTheory, patInTheoryList, hf, ha, ho]
    | .ac u m, hr =>
        have hu := (hunit hk).2
        simp only [agreeing, SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · simp [SymbolNorm.unitEquation, patInTheory, patInTheoryList, hf, hu]
        · match m, hr with
          | none, _ => cases he
          | some (.linear g n i h one), ⟨_, hr'⟩ =>
              simp only [MergeForm.equation, Option.bind_some, Option.toList_some,
                List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              rcases hr' with ⟨hg, -, -, e', hh⟩ | ⟨ng, z, ml, o, hg, -, -, -⟩
              · obtain ⟨_, hh⟩ : ∃ k', (h, k') ∈ P.entries :=
                  hh.elim (fun h => ⟨_, h⟩) fun ⟨_, h⟩ => ⟨_, h⟩
                exact hlinIn hf (hop hg) (hop hh)
              · obtain ⟨-, hml, -⟩ := hs _ _ hg
                exact hlinIn hf (hop hg) (hop (hs _ _ hml).1)
          | some .cancel, _ =>
              simp only [MergeForm.equation, Option.bind_some, Option.toList_some,
                List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              simp [patInTheory, patInTheoryList, hf, hu]
          | some (.rule _), _ | some (.fn _), _ => exact absurd rfl hkw
    | .root (.rules rs), hr =>
        obtain ⟨⟨ps, hl, hps⟩, hrk, -⟩ := (hr.1 e (by simpa [agreeing, SymbolNorm.equations,
          RootForm.equations] using he)).1
        rw [hl]
        exact ⟨inTheory_func hf hps, patInTheory_of_kept _ hrk⟩
    | .root (.action X n over), ⟨hn, hX, hov⟩ =>
        have hn' := hop hn
        have hXs : P.isOpaque X.mult = false ∧ P.isOpaque X.one = false ∧
            ∀ zr, X.isZero (.func zr []) = true → P.isOpaque zr = false := by
          match X, hX with
          | .group m iv o, hm => exact ⟨hop hm, hop (hs _ _ hm).2, fun _ h => by cases h⟩
          | .ring a ng z m o, hm =>
              refine ⟨hop hm, hop (hs _ _ hm).2.1, fun zr h => ?_⟩
              obtain rfl : zr = z := by simpa [Exponents.isZero] using h
              exact hop (hs _ _ (hs _ _ hm).1).2
        have hg : ∀ g, over = some g → P.isOpaque g = false := fun g hg => by
          subst hg
          rcases hov with hg | ⟨_, _, _, _, _, _, hg⟩ <;> exact hop hg
        rcases mem_actionEquations (by simpa [agreeing, SymbolNorm.equations,
          RootForm.equations] using he) with rfl | rfl | rfl | ⟨zr, hzr, rfl⟩ | ⟨g, hgo, rfl⟩
        · simp [patInTheory, patInTheoryList, hf, hXs.2.1]
        · simp [patInTheory, patInTheoryList, hf, hn']
        · simp [patInTheory, patInTheoryList, hf, hXs.1]
        · simp [patInTheory, patInTheoryList, hf, hn', hXs.2.2 zr hzr]
        · simp [patInTheory, patInTheoryList, hf, hg g hgo]
    | .root (.fn _), _ | .group _ _ (some .cancel), _ | .group _ _ (some (.rule _)), _
    | .group _ _ (some (.fn _)), _ => exact absurd rfl hkw
  have hinE : ∀ e ∈ E, patInTheory P.isOpaque e.1 = true ∧ patInTheory P.isOpaque e.2 = true := by
    intro e he
    rcases List.mem_append.mp ((hE e).mp he) with hac' | ht
    · obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp hac'
      have ho : P.isOpaque d.head = false := by
        obtain ⟨u, m, hf⟩ | hf | ⟨i, u, m, hf⟩ | ⟨a, n, z, o, hf⟩ := acDecl_entry hd <;>
          exact isOpaque_of_lookup hf
      simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [patInTheory, patInTheoryList, ho]
    · rcases hrules e ht with ht | ht
      · obtain ⟨f, k, hk, he⟩ := mem_tableAgreeing.mp ht
        exact hInT f k hk e he
      · exact ht.1
  -- both sides of each equation an entry agrees on have one normal form
  have hAgree : ∀ f k, (f, k) ∈ P.entries → ∀ e ∈ agreeing f k, ∀ σ : TermValuation TSig,
      (∀ x, Canon P.top (σ x)) → norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
    intro f k hk e he σ hσ
    by_cases hkw : k.handWritten = true
    · exact ((hw hk hkw).2 e he).2 σ hσ
    match k, hs _ _ hk with
    | .kept, _ | .acOnly, _ | .inverse _ _, _ => simp [agreeing, SymbolNorm.equations] at he
    | .group iv u none, hr =>
        exact agree_group (top_group (hlook hk)) (top_inverse (hlook hr.1) (hlook hk))
          (top_kept (hlook hr.2) []) (topCanon_of_symbols hsym) he σ
    | .group iv u (some (.linear g n i h one)), ⟨hiv, hu, hi, hone, ih, e', hh, hg⟩ =>
        subst hone
        simp only [agreeing, SymbolNorm.equations, MergeForm.equation, Option.bind_some,
          Option.toList_some, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at he
        rcases he with he | rfl
        · exact agree_groupEquations hsym (hlook hk) he σ hσ
        · obtain ⟨hih, he⟩ := hs _ _ hh
          have hL := linearLaws_unitRule (hlook hg) (hlook hk) (hlook hu) hi
            (sumLaws_group (hlook hh) (hlook hih) (hlook he) (hG hh)) (hlinG hk) (hUR hk hh)
          obtain ⟨-, -, -, hM, hN⟩ := hsym _ _ (hlook hk)
          simp only [GTermPattern.eval_func, List.map_cons, List.map_nil]
          exact agree_linearGroup (hlook hk) hL (buildsAtoms_unitRule (hlook hg) (hlook hk) hi)
            hi (hlook hiv) (hlook hu) hM hN (hne hg hk (by simp)) (hne hg hiv (by simp))
            (top_eq_baseTop_root (hlook hg)) (hsum (.inr ⟨_, hh⟩)).2 σ hσ
    | .ring a n z o, _ =>
        obtain ⟨_, _, hR⟩ := ringOps_of_symbols hsym (hlook hk)
        exact agree_ring hR he σ hσ
    | .ac u m, hr =>
        have hl := hlook hk
        have hu := (hunit hk).1.1
        simp only [agreeing, SymbolNorm.equations, List.mem_cons] at he
        rcases he with rfl | he
        · exact agree_unit hl hu (hac hk) σ hσ
        · match m, hr with
          | none, _ => cases he
          | some (.linear g n i h one), ⟨_, hr'⟩ =>
              simp only [MergeForm.equation, Option.bind_some, Option.toList_some,
                List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              rcases hr' with ⟨hg, hi, hone, e', hh⟩ | ⟨ng, z, ml, o, hg, hn, hi, hone⟩
              · subst hone
                have hgl := hlook hg
                simp only [GTermPattern.eval_func, List.map_cons, List.map_nil]
                exact agree_linear hl (linearLaws_kept hl hgl hi (hsum hh).1 (hlinA hk))
                  (buildsAtoms_kept hl hgl hi) hi hu
                  (fun args => by rw [top_of_lookup hgl, baseTop_of_lookup hgl]; rfl)
                  (hsum hh).2 σ hσ
              · subst hn hi hone
                obtain ⟨hn', hml, -⟩ := hs _ _ hg
                obtain ⟨hh, -⟩ := hs _ _ hml
                obtain ⟨hng, hz⟩ := hs _ _ hh
                have hfg : ∀ g', some f = some g' → g' ≠ g := fun g' hg' => by
                  cases hg'; exact hne hk hg (by simp)
                have hM := hac hk
                have hlp : ∀ v : GTermPattern TSig, linPats 2 1 v = [.metaVar ⟨0⟩, v] :=
                  fun v => rfl
                simp only [hlp, GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons,
                  List.map_nil, norm_func, canon_norm_eq (hσ _)]
                rw [top_action (hlook hg), top_action (hlook hg), top_action (hlook hg),
                  top_ac hl, (hsum (.inr ⟨_, hh⟩)).2]
                exact actionTop_linear (hlook hg) (hexps hg) (hlook hn') hfg (fun g' hg' => by
                    cases hg'; exact ⟨_, ⟨hl, .inr ⟨h, rfl⟩⟩, hM⟩) hl hM
                  (sumLaws_group (hlook hh) (hlook hng) (hlook hz) (hG hh))
                  (fun s _ => by simp [Exponents.isZero])
                  (fun a b c ha hb hc => by
                    obtain ⟨hd, har, hR⟩ := ringOps_of_symbols hsym (hlook hml)
                    rw [baseTop_of_lookup (hlook hh), baseTop_of_lookup (hlook hh)]
                    exact ring_dist (hd := hd) (har := har) hR ha hb hc)
                  (hσ _) (hσ _) (hσ _)
          | some .cancel, _ =>
              simp only [MergeForm.equation, Option.bind_some, Option.toList_some,
                List.mem_cons, List.not_mem_nil, or_false] at he
              subst he
              exact agree_cancel hl rfl hu (cancel_laws (hEq _ _ hk (by simp) _ (by
                simp [SymbolNorm.equations, MergeForm.equation]))) σ hσ
          | some (.rule _), _ | some (.fn _), _ => exact absurd rfl hkw
    | .root (.rules rs), hr =>
        have he' : e ∈ rs := by simpa [agreeing, SymbolNorm.equations, RootForm.equations] using he
        rcases (hr.1 e he').2 with hsim | ⟨c, hc, hci⟩
        · exact agree_root (hlook hk) (fun _ => rfl) hr.2 hsim he' σ hσ
        · obtain ⟨op, iv, u, g, n, i, h, ih, eu, qs, rest, v, hop', hh, he1, hlen, hqi, hqk, hrk,
            -, rfl⟩ := hci
          obtain ⟨-, -, hi, hone, ih', e', hh', hg⟩ := hs _ _ hop'
          obtain rfl : e' = eu := by
            have := (hlook hh').symm.trans (hlook hh)
            simp only [Option.some.injEq, SymbolNorm.group.injEq] at this
            exact this.2.1
          exact agree_unitInstance (hlook hk) hr.2 (hlook hg) hi he' (hr.1 e he').1 hc
            (hr.1 _ hc).1.2.2 he1 hlen hqi hqk hrk σ hσ
    | .root (.action X n over), ⟨hn, _, hov⟩ =>
        refine agree_action (hlook hk) (hexps hk) (hlook hn) (fun g hg => ?_)
          (by simpa [agreeing, SymbolNorm.equations, RootForm.equations] using he) σ hσ
        subst hg
        rcases hov with hg | ⟨a, ng, z, ml, o, rfl, hg⟩
        · exact ⟨none, ⟨hlook hg, .inl rfl⟩, hac hg, fun _ h => by cases h⟩
        · refine ⟨_, ⟨hlook hg, .inr ⟨a, rfl⟩⟩, hac hg, fun h' hh' a' b' c' ha hb hc => ?_⟩
          cases hh'
          obtain ⟨-, hml, -⟩ := hs _ _ hk
          obtain ⟨ha', -⟩ := hs _ _ hml
          obtain ⟨hng, hz⟩ := hs _ _ ha'
          obtain ⟨hd, har, hR⟩ := ringOps_of_symbols hsym (hlook hml)
          refine ⟨(sumLaws_group (hlook ha') (hlook hng) (hlook hz) (hG ha')).canon _ _ ha hb, ?_⟩
          rw [baseTop_of_lookup (hlook ha'), baseTop_of_lookup (hlook ha')]
          exact ring_dist (hd := hd) (har := har) hR ha hb hc
    | .root (.fn _), _ | .group _ _ (some .cancel), _ | .group _ _ (some (.rule _)), _
    | .group _ _ (some (.fn _)), _ => exact absurd rfl hkw
  refine ⟨hE, List.all_eq_true.mpr fun e he => ?_, hinE, hsym, fun e he σ hσ => ?_⟩
  · have h := hinE e (hrE he)
    simp [freshFree_of_inTheory _ h.1, freshFree_of_inTheory _ h.2]
  · rcases hrules e he with he | he
    · obtain ⟨f, k, hk, he⟩ := mem_tableAgreeing.mp he
      exact hAgree f k hk e he σ hσ
    · exact he.2 σ hσ

theorem linPats_two_zero (v : GTermPattern TSig) : linPats 2 0 v = [v, .metaVar ⟨2⟩] := rfl

theorem linPats_two_one (v : GTermPattern TSig) : linPats 2 1 v = [.metaVar ⟨0⟩, v] := rfl

/-- No rules to prove. -/
theorem holds_nil : ∀ e ∈ ([] : Equations TSig), ∀ σ : TermValuation TSig,
    EquationalEq E (e.1.eval σ) (e.2.eval σ) := fun _ h => nomatch h

/-- The facts of a table of primitives by `simp`, unfolding the given definitions, then `tauto`. -/
syntax "per_symbol_close" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| per_symbol_close [$defs,*]) => `(tactic|
      (all_goals try simp only [$defs,*, EquationalTheory.equations, PerSymbol.equations,
         PerSymbol.acSpec, PerSymbol.acDecls, AC.ACSpec.equations, AC.SpineDecl.equations,
         Spine.swapEq, Tamalean.Spec.Theories.AC.equations, SymbolNorm.equations,
         RootForm.equations, SymbolNorm.unitEquation, SymbolNorm.groupEquations,
         SymbolNorm.ringEquations, actionEquations, Exponents.one, Exponents.mult,
         MergeForm.equation, tableAgreeing, agreeing, lankford, linPats_two_zero, linPats_two_one,
         SymbolNorm.isAC, SymbolNorm.handWritten, Bool.false_eq_true, reduceIte,
         List.filterMap_cons, List.filterMap_nil,
         List.flatMap_cons, List.flatMap_nil, Option.map_some, Option.map_none, Option.bind_some,
         Option.bind_none, Option.toList_some, Option.toList_none, List.mem_cons,
         List.not_mem_nil, or_false, List.nil_append, List.append_nil, List.cons_append,
         List.forall_mem_cons, List.mem_append, true_or, or_true, and_true, true_and,
         false_implies, implies_true, forall_const, forall_eq_or_imp, forall_eq,
         GTermPattern.x, GTermPattern.y,
         GTermPattern.z, GTermPattern.x_id, GTermPattern.y_id, GTermPattern.z_id]
       all_goals first
         | done
         | (simp [$defs,*, *, RuleHolds, UnitRuleOf, UnitInstance, unitRule, linPats, linKey,
             argPut, Recognized, ExpsEntry, RootRule, SimpleRule, KeptPat, KeptPats,
             PerSymbol.isOpaque, patInTheory, patInTheoryList, replaceVar, replaceVarList, clash,
             clashList,
             Exponents.isZero, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_true,
             Bool.true_or, Bool.not_true]; done)
         | tauto
         | (simp [$defs,*, *, RuleHolds, UnitRuleOf, UnitInstance, unitRule, linPats, linKey,
             argPut, Recognized, ExpsEntry, RootRule, SimpleRule, KeptPat, KeptPats,
             PerSymbol.isOpaque, patInTheory, patInTheoryList, replaceVar, replaceVarList, clash,
             clashList,
             Exponents.isZero, GTermPattern.x, GTermPattern.y, GTermPattern.z, List.any_cons,
             List.any_nil, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true] <;>
           tauto)))

/-- **The laws of a table of primitives**, written out: `Laws.ofShapes`, its facts by `simp`
unfolding the given definitions (the table, the theory's equations); with `with h`, `h` proves
the rules at a root that are no equations of the theory; with `using t…`, the facts `t…` (a ring's
symbols distinct and their arities) are read. -/
syntax "per_symbol_laws" " [" Lean.Parser.Tactic.simpLemma,* "]" (" with " term)?
  (" using " term,+)? : tactic

macro_rules
  | `(tactic| per_symbol_laws [$defs,*] $[with $h]? using $ts,*) => `(tactic|
      ($[have := $ts];*
       simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
         List.map_cons, List.map_nil, List.cons.injEq, and_true, List.nodup_nil] at *
       per_symbol_laws [$defs,*] $[with $h]?))
  | `(tactic| per_symbol_laws [$defs,*]) => `(tactic|
      per_symbol_laws [$defs,*] with holds_nil)
  | `(tactic| per_symbol_laws [$defs,*] with $h) => `(tactic|
      (refine Laws.ofShapes _ (fun _ => ?_) ?_ ?_ $h ?_ ?_
       per_symbol_close [$defs,*]))

end Tamalean.Metatheory.Theories.PerSymbol
