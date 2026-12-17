module

public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Metatheory.Theory.GroupsSound
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Quot
import Tamalean.Metatheory.Normalized.NodeNormalSound
import Tamalean.Metatheory.Proof.Constraints.AtomPartitionSound

/-!
# The root of a linear equation in a group passes the step's comparison

The search takes the root of an equation `l = r` in a torsion-free group (`linearMove`) where
`?x` is the one unsorted metavariable among the atoms of the normal form of `l · r⁻¹`, with
coefficient `g`, and `g` divides the coefficient of every other atom: the root replaces the
equation by `?x = b`, `b` the product of the other atoms with their coefficients divided by `-g`
(`linearRootTerm`).  The step (`Checker.checkRootReduction`) accepts it where `l · r⁻¹` and
`(?x · b⁻¹)ᵍ` are equal open terms.  This module shows that they are, in every group the carrier
records with its law (`openEq_of_linearMove_root`).

The argument is the arithmetic of a commutative group, which the law gives the classes of terms
with one normal form (`SymbolGroup.classesGroup`): a product, an inverse and the unit of the
group's symbols are the product, the inverse and the unit of the classes.  In such a group a
term is the product of its atoms to their coefficients (`val_eq_prod_atoms`), each atom once:
the coefficients the search reads (`groupCoefs`) are those of the normal form of `l · r⁻¹`, and
the normal form has the value of `l · r⁻¹`.  So `l · r⁻¹` is `xᵍ · Π aᶜ`, and `(x · b⁻¹)ᵍ` is
`xᵍ · Π a^(-(c/g)·(-g))`, the same product, since `g` divides every `c`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

/-! ## The classes of terms with one normal form -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory

namespace SymbolGroup

variable {TSig : GTermSignature} [Destructors TSig]

/-- Two terms with one normal form. -/
@[expose] def classesSetoid (nrm : GTerm TSig → GTerm TSig) : Setoid (GTerm TSig) where
  r a b := nrm a = nrm b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- **The classes of terms with one normal form.** -/
abbrev Classes (nrm : GTerm TSig → GTerm TSig) : Type := Quotient (classesSetoid nrm)

/-- The class of a term. -/
abbrev cls (nrm : GTerm TSig → GTerm TSig) (a : GTerm TSig) : Classes nrm :=
  Quotient.mk (classesSetoid nrm) a

theorem cls_eq_iff {nrm : GTerm TSig → GTerm TSig} {a b : GTerm TSig} :
    cls nrm a = cls nrm b ↔ nrm a = nrm b :=
  Quotient.eq (r := classesSetoid nrm)

/-- **The classes form a commutative group** under the group's symbols, where the normalizer is a
congruence and the group has its law. -/
abbrev classesGroup {nrm : GTerm TSig → GTerm TSig} {G : SymbolGroup TSig} (h : G.Law nrm)
    (hc : Congruence nrm) : CommGroup (Classes nrm) where
  mul := Quotient.map₂ G.mulT fun _ _ ha _ _ hb => mulT_congr hc ha hb
  one := cls nrm G.unitT
  inv := Quotient.map G.invT fun _ _ ha => invT_congr hc ha
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun a b c =>
    cls_eq_iff.mpr (h.assoc a b c)
  one_mul a := Quotient.inductionOn a fun a => cls_eq_iff.mpr (h.unit_left a)
  mul_one a := Quotient.inductionOn a fun a => cls_eq_iff.mpr (h.unit_right a)
  inv_mul_cancel a := Quotient.inductionOn a fun a =>
    cls_eq_iff.mpr ((h.comm _ _).trans (h.inv_right a))
  mul_comm a b := Quotient.inductionOn₂ a b fun a b => cls_eq_iff.mpr (h.comm a b)

end SymbolGroup

end Tamalean.Engine

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Lists -/

/-- `eraseDups` leaves each element once. -/
theorem nodup_eraseDups {α : Type _} [BEq α] [LawfulBEq α] : ∀ (l : List α), l.eraseDups.Nodup
  | [] => List.nodup_nil
  | a :: as => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_eraseDups _⟩
      have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      simp at this
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) as
  omega

section Products

variable {Q : Type _} [CommGroup Q] {α : Type _}

theorem prod_map_mul_eq : ∀ (l : List α) (f g : α → Q),
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod
  | [], _, _ => by simp
  | a :: l, f, g => by
      simp only [List.map_cons, List.prod_cons, prod_map_mul_eq l f g]
      exact mul_mul_mul_comm _ _ _ _

theorem prod_map_inv_eq : ∀ (l : List α) (f : α → Q),
    (l.map fun a => (f a)⁻¹).prod = ((l.map f).prod)⁻¹
  | [], _ => by simp
  | a :: l, f => by
      simp only [List.map_cons, List.prod_cons, prod_map_inv_eq l f, mul_inv]

theorem prod_map_eq_one : ∀ (l : List α) (f : α → Q), (∀ a ∈ l, f a = 1) → (l.map f).prod = 1
  | [], _, _ => by simp
  | a :: l, f, h => by
      simp only [List.map_cons, List.prod_cons, h a List.mem_cons_self,
        prod_map_eq_one l f fun b hb => h b (List.mem_cons_of_mem _ hb), mul_one]

theorem prod_map_zpow_eq (z : ℤ) : ∀ (l : List α) (f : α → Q),
    ((l.map f).prod) ^ z = (l.map fun a => f a ^ z).prod
  | [], _ => by simp
  | a :: l, f => by
      simp only [List.map_cons, List.prod_cons, mul_zpow, prod_map_zpow_eq z l f]

/-- Dropping factors that are the unit keeps a product. -/
theorem prod_map_filter_eq (q : α → Bool) : ∀ (l : List α) (f : α → Q),
    (∀ a ∈ l, q a = false → f a = 1) → ((l.filter q).map f).prod = (l.map f).prod
  | [], _, _ => by simp
  | a :: l, f, h => by
      have ih := prod_map_filter_eq q l f fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hq : q a
      · simp [hq, ih, h a List.mem_cons_self hq]
      · simp [hq, ih]

/-- **A product over a list with each element once, of a power that is `1` at `p` and `0`
elsewhere**, is the value at `p`. -/
theorem prod_indicator [DecidableEq α] (val : α → Q) : ∀ (S : List α), S.Nodup → ∀ p ∈ S,
    (S.map fun a => val a ^ (if p = a then (1 : ℤ) else 0)).prod = val p
  | [], _, _, hp => nomatch hp
  | b :: S, hS, p, hp => by
      obtain ⟨hb, hS'⟩ := List.nodup_cons.mp hS
      simp only [List.map_cons, List.prod_cons]
      by_cases hpb : p = b
      · subst hpb
        rw [prod_map_eq_one S _ fun a ha => by
          have : p ≠ a := fun h => hb (h ▸ ha)
          simp [this]]
        simp
      · rw [prod_indicator val S hS' p ((List.mem_cons.mp hp).resolve_left hpb)]
        simp [hpb]

end Products

/-! ## A term is the product of its atoms to their coefficients -/

section Expansion

variable {Q : Type _} [CommGroup Q] (G : SymbolGroup Sig.toGTermSignature)
  (val : Sig.GTermPattern → Q)

/-- **Values that respect the group's symbols**: a product, an inverse and the unit of the
group's symbols have the product, the inverse and the unit of the values; where every element is
its own inverse, every value is. -/
structure GroupValues : Prop where
  op : ∀ a b, val (.func G.op [a, b]) = val a * val b
  inv : ∀ i a, G.inv = some i → val (.func i [a]) = (val a)⁻¹
  invNone : G.inv = none → ∀ a, (val a)⁻¹ = val a
  unit : val (.func G.unit []) = 1

variable {G val}

/-- An atom is the product of the atoms to their coefficients: itself, once. -/
theorem atom_expansion {p : Sig.GTermPattern} (hat : G.atomsP p = [p])
    (hsum : ∀ w : Sig.GTermPattern → Int, patSum G w p = w p) (S : List Sig.GTermPattern)
    (hS : S.Nodup) (hsub : ∀ a ∈ G.atomsP p, a ∈ S) :
    val p = (S.map fun a => val a ^ patCoeff G a p).prod := by
  have hp : p ∈ S := hsub p (by rw [hat]; exact List.mem_singleton_self _)
  simp only [patCoeff, hsum]
  exact (prod_indicator val S hS p hp).symm

/-- **A term is the product of its atoms to their coefficients** (`patCoeff`), over any list of
its atoms with each once, for values that respect the group's symbols. -/
theorem val_eq_prod_atoms (hv : GroupValues G val) (p : Sig.GTermPattern) :
    ∀ S : List Sig.GTermPattern, S.Nodup → (∀ a ∈ G.atomsP p, a ∈ S) →
      val p = (S.map fun a => val a ^ patCoeff G a p).prod := by
  induction p using GTermPattern.inductionOn with
  | func f args ih =>
      intro S hS hsub
      match args, ih, hsub with
      | [a, b], ih, hsub =>
          by_cases hf : f = G.op
          · subst hf
            have hat : G.atomsP (.func G.op [a, b]) = G.atomsP a ++ G.atomsP b := by
              simp [SymbolGroup.atomsP]
            rw [hat] at hsub
            rw [hv.op, ih a (by simp) S hS fun x hx => hsub x (List.mem_append_left _ hx),
              ih b (by simp) S hS fun x hx => hsub x (List.mem_append_right _ hx),
              ← prod_map_mul_eq]
            congr 1
            refine List.map_congr_left fun x _ => ?_
            rw [← zpow_add]
            congr 1
            simp [patSum]
          · exact atom_expansion (by simp [SymbolGroup.atomsP, hf]) (fun w => by simp [patSum, hf])
              S hS hsub
      | [a], ih, hsub =>
          by_cases hi : G.inv = some f
          · have hat : G.atomsP (.func f [a]) = G.atomsP a := by simp [SymbolGroup.atomsP, hi]
            rw [hat] at hsub
            rw [hv.inv f a hi, ih a (by simp) S hS hsub, ← prod_map_inv_eq]
            congr 1
            refine List.map_congr_left fun x _ => ?_
            rw [← zpow_neg]
            congr 1
            simp [patSum, hi]
          · exact atom_expansion (by simp [SymbolGroup.atomsP, hi]) (fun w => by simp [patSum, hi])
              S hS hsub
      | [], _, hsub =>
          by_cases hu : f = G.unit
          · subst hu
            rw [hv.unit, prod_map_eq_one S _ fun x _ => by simp [patSum]]
          · exact atom_expansion (by simp [SymbolGroup.atomsP, hu]) (fun w => by simp [patSum, hu])
              S hS hsub
      | _ :: _ :: _ :: _, _, hsub =>
          exact atom_expansion (by simp [SymbolGroup.atomsP]) (fun w => by simp [patSum]) S hS hsub
  | metaVar _ | fresh _ | const _ =>
      intro S hS hsub
      exact atom_expansion (by simp [SymbolGroup.atomsP]) (fun w => by simp [patSum]) S hS hsub

/-- **A term is the product of its coefficients' atoms** as the search reads them
(`groupCoefs`): each atom once, those of coefficient `0` dropped. -/
theorem val_eq_prod_groupCoefs (hv : GroupValues G val) (p : Sig.GTermPattern) :
    val p = ((groupCoefs G p).map fun e => val e.1 ^ e.2).prod := by
  rw [val_eq_prod_atoms hv p _ (nodup_eraseDups _) fun a ha => List.mem_eraseDups.mpr ha]
  unfold groupCoefs
  rw [prod_map_filter_eq _ _ _ fun e _ he => by
    have : e.2 = 0 := by simpa using he
    simp [this], List.map_map]
  rfl

/-- A power with one factor more than `n`. -/
theorem val_groupPow1 (hv : GroupValues G val) (p : Sig.GTermPattern) :
    ∀ n, val (groupPow1 G p n) = val p ^ (n + 1)
  | 0 => by simp [groupPow1]
  | n + 1 => by rw [groupPow1, hv.op, val_groupPow1 hv p n, pow_succ' (val p) (n + 1)]

/-- **A power of a pattern**, to a nonzero exponent. -/
theorem val_groupZPow (hv : GroupValues G val) (p : Sig.GTermPattern) {n : Int} (hn : n ≠ 0) :
    val (groupZPow G p n) = val p ^ n := by
  unfold groupZPow
  split
  · rename_i hlt
    rw [val_groupPow1 hv]
    have hk : ((-n).toNat - 1 + 1 : ℕ) = (-n).toNat := by omega
    rw [hk]
    split
    · rename_i i hi
      rw [hv.inv i p hi, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
    · rename_i hi
      conv_lhs => rw [← hv.invNone hi p]
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1
      omega
  · rw [val_groupPow1 hv, ← zpow_natCast]
    congr 1
    omega

/-- **A product of powers**, to nonzero exponents. -/
theorem val_groupProd (hv : GroupValues G val) :
    ∀ (a : Sig.GTermPattern × Int) (rest : List (Sig.GTermPattern × Int)), a.2 ≠ 0 →
      (∀ e ∈ rest, e.2 ≠ 0) →
      val (groupProd G a rest) = ((a :: rest).map fun e => val e.1 ^ e.2).prod
  | a, [], ha, _ => by simp [groupProd, val_groupZPow hv _ ha]
  | a, b :: rest, ha, hr => by
      rw [groupProd, hv.op, val_groupZPow hv _ ha,
        val_groupProd hv b rest (hr b List.mem_cons_self) fun e he =>
          hr e (List.mem_cons_of_mem _ he)]
      simp

end Expansion

/-! ## The root passes the comparison -/

section Root

variable {T : GTheory Sig} {G : SymbolGroup Sig.toGTermSignature}

/-- **The values of patterns under a valuation, as classes, respect the group's symbols.** -/
theorem groupValues_cls (hlaw : G.Law T.normTerm) (θ : Sig.TermValuation) :
    letI := SymbolGroup.classesGroup hlaw T.normFunc_congr
    GroupValues G fun p : Sig.GTermPattern => SymbolGroup.cls T.normTerm (p.eval θ) := by
  let _inst := SymbolGroup.classesGroup hlaw T.normFunc_congr
  refine ⟨fun a b => rfl, fun i a hi => ?_, fun hi a => ?_, rfl⟩
  · show SymbolGroup.cls T.normTerm (.func i [a.eval θ]) =
      SymbolGroup.cls T.normTerm (G.invT (a.eval θ))
    simp only [SymbolGroup.invT, hi]
  · show SymbolGroup.cls T.normTerm (G.invT (a.eval θ)) = _
    simp only [SymbolGroup.invT, hi]

/-- A list of pairs whose atoms are all unsorted metavariables is the list of the
metavariables' pairs, read back as atoms. -/
theorem eq_map_filterMap_of_isGroupVar {sorted : TermMetaId → Bool} :
    ∀ (L : List (Sig.GTermPattern × Int)), (∀ e ∈ L, isGroupVar sorted e = true) →
      L = (L.filterMap fun (a, c) => match a with
          | .metaVar m => some (m, c)
          | _ => none).map fun e => ((.metaVar e.1 : Sig.GTermPattern), e.2)
  | [], _ => rfl
  | (a, c) :: L, h => by
      have ih := eq_map_filterMap_of_isGroupVar L fun e he => h e (List.mem_cons_of_mem _ he)
      cases a with
      | metaVar m =>
          show _ = ((m, c) :: L.filterMap _).map _
          rw [List.map_cons, ← ih]
      | _ => exact absurd (h _ List.mem_cons_self) (by simp [isGroupVar])

/-- The pairs of the variables are the variables' pairs of atoms. -/
theorem filter_isGroupVar_eq {sorted : TermMetaId → Bool} (cs : List (Sig.GTermPattern × Int)) :
    cs.filter (isGroupVar sorted) =
      (linearVars sorted cs).map fun e => ((.metaVar e.1 : Sig.GTermPattern), e.2) :=
  eq_map_filterMap_of_isGroupVar _ fun _ he => (List.mem_filter.mp he).2

/-- **The root of a linear equation passes the step's comparison**: where the search's linear
move on `l = r` is the root `l' = r'` by `a = b` and `g`, `l' · r'⁻¹` and `(a · b⁻¹)ᵍ` are equal
open terms, `g` is positive, `l' = r'` `l r` in an orientation, and `a` unsorted
metavariable. -/
theorem openEq_of_linearMove_root (hlaw : G.Law T.normTerm) {sorted defined : TermMetaId → Bool}
    {l r : Sig.GTermPattern} {m : Reduction Sig} (h : linearMove T sorted defined G l r = some m)
    {l' r' a b : Sig.GTermPattern} {g : Nat} (hm : m = .root l' r' a b g) :
    openEq T (G.divP l' r') (G.powP (G.divP a b) g) = true ∧ 0 < g ∧
      ((l', r') = (l, r) ∨ (l', r') = (r, l)) ∧ ∃ x, a = .metaVar x ∧ sorted x = false := by
  subst hm
  set cs := groupCoefs G (normPat T (G.divP l r)) with hcs
  unfold linearMove at h
  dsimp only at h
  rw [← hcs] at h
  split at h
  · cases h
  rename_i hguard
  split at h
  · cases h
  · rename_i x g₀ hsort
    split at h
    · cases h
    rename_i hdiv
    have hall : (linearOthers sorted cs).all (fun e => e.2 % g₀ == 0) = true := by
      simpa using hdiv
    -- the variables are `?x` alone
    have hvars : linearVars sorted cs = [(x, g₀)] := by
      have hp := perm_sortBy (fun a b : TermMetaId × Int => decide (a.2.natAbs ≤ b.2.natAbs))
        (linearVars sorted cs)
      rw [hsort] at hp
      exact List.perm_singleton.mp hp.symm
    have hx : sorted x = false := by
      have hmem : ((GTermPattern.metaVar x : Sig.GTermPattern), g₀) ∈
          cs.filter (isGroupVar sorted) := by
        rw [filter_isGroupVar_eq, hvars]
        simp
      simpa [isGroupVar] using (List.mem_filter.mp hmem).2
    have hg₀ : g₀ ≠ 0 := by
      have hmem : ((GTermPattern.metaVar x : Sig.GTermPattern), g₀) ∈ cs := by
        have : ((GTermPattern.metaVar x : Sig.GTermPattern), g₀) ∈
            cs.filter (isGroupVar sorted) := by
          rw [filter_isGroupVar_eq, hvars]
          simp
        exact (List.mem_filter.mp this).1
      rw [hcs] at hmem
      unfold groupCoefs at hmem
      simpa using (List.mem_filter.mp hmem).2
    -- every other coefficient is a multiple of `g₀`, and not `0`
    have hothers : ∀ e ∈ linearOthers sorted cs, e.2 ≠ 0 ∧ g₀ ∣ e.2 := by
      intro e he
      have hc : e ∈ cs := (List.mem_filter.mp he).1
      rw [hcs] at hc
      unfold groupCoefs at hc
      refine ⟨by simpa using (List.mem_filter.mp hc).2, ?_⟩
      exact Int.dvd_of_emod_eq_zero (by simpa using List.all_eq_true.mp hall e he)
    -- the value of the quotient, as classes
    let _inst := SymbolGroup.classesGroup hlaw T.normFunc_congr
    have key : ∀ θ : Sig.TermValuation,
        SymbolGroup.cls T.normTerm ((G.divP l r).eval θ) =
          SymbolGroup.cls T.normTerm (θ x) ^ g₀ *
            ((linearOthers sorted cs).map fun e =>
              SymbolGroup.cls T.normTerm (e.1.eval θ) ^ e.2).prod := by
      intro θ
      have hv := groupValues_cls hlaw θ
      have hn : SymbolGroup.cls T.normTerm ((G.divP l r).eval θ) =
          SymbolGroup.cls T.normTerm ((normPat T (G.divP l r)).eval θ) :=
        SymbolGroup.cls_eq_iff.mpr (normTerm_eval_normPat T _ θ).symm
      have e : SymbolGroup.cls T.normTerm ((normPat T (G.divP l r)).eval θ) =
          ((groupCoefs G (normPat T (G.divP l r))).map fun e =>
            SymbolGroup.cls T.normTerm (e.1.eval θ) ^ e.2).prod :=
        val_eq_prod_groupCoefs hv _
      have hp := ((List.filter_append_perm (isGroupVar sorted) cs).map
        (fun e : Sig.GTermPattern × Int => SymbolGroup.cls T.normTerm (e.1.eval θ) ^ e.2)).prod_eq
      rw [hn, e, ← hcs, ← hp, List.map_append, List.prod_append, filter_isGroupVar_eq, hvars]
      simp [linearOthers, GTerm.eval]
    -- the value of the root's term
    have hb : ∀ θ : Sig.TermValuation,
        SymbolGroup.cls T.normTerm ((linearRootTerm T G x g₀ (linearOthers sorted cs)).eval θ) =
          ((linearOthers sorted cs).map fun e =>
            SymbolGroup.cls T.normTerm (e.1.eval θ) ^ (-(e.2 / g₀))).prod := by
      intro θ
      have hv := groupValues_cls hlaw θ
      generalize hos : linearOthers sorted cs = os at hothers ⊢
      match os, hothers with
      | [], _ =>
          rw [linearRootTerm, SymbolGroup.cls_eq_iff.mpr (normTerm_eval_normPat T _ θ),
            SymbolGroup.divP_eval]
          show (SymbolGroup.cls T.normTerm (θ x)) * (SymbolGroup.cls T.normTerm (θ x))⁻¹ = _
          simp
      | o :: os, hothers =>
          have hne : ∀ e ∈ o :: os, -(e.2 / g₀) ≠ 0 := fun e he => by
            obtain ⟨h0, k, hk⟩ := hothers e he
            rw [hk, Int.mul_ediv_cancel_left _ hg₀]
            intro hk0
            apply h0
            rw [hk, show k = 0 by omega, Int.mul_zero]
          rw [linearRootTerm, val_groupProd hv _ _ (hne o List.mem_cons_self) fun e he => by
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
            exact hne e' (List.mem_cons_of_mem _ he')]
          simp [Function.comp_def, zpow_neg]
    -- `(b⁻¹)^g₀` is the product of the other atoms to their coefficients
    have hpow : ∀ θ : Sig.TermValuation,
        (((linearOthers sorted cs).map fun e =>
            SymbolGroup.cls T.normTerm (e.1.eval θ) ^ (-(e.2 / g₀))).prod)⁻¹ ^ g₀ =
          ((linearOthers sorted cs).map fun e =>
            SymbolGroup.cls T.normTerm (e.1.eval θ) ^ e.2).prod := by
      intro θ
      rw [← prod_map_inv_eq, prod_map_zpow_eq]
      congr 1
      refine List.map_congr_left fun e he => ?_
      rw [← zpow_neg, ← zpow_mul]
      congr 1
      obtain ⟨-, k, hk⟩ := hothers e he
      rw [hk, Int.mul_ediv_cancel_left _ hg₀, Int.neg_neg, Int.mul_comm]
    have hcmp : ∀ θ : Sig.TermValuation,
        SymbolGroup.cls T.normTerm ((G.divP (.metaVar x)
            (linearRootTerm T G x g₀ (linearOthers sorted cs))).eval θ) ^ g₀ =
          SymbolGroup.cls T.normTerm ((G.divP l r).eval θ) := by
      intro θ
      rw [key, SymbolGroup.divP_eval]
      show (SymbolGroup.cls T.normTerm (θ x) *
          (SymbolGroup.cls T.normTerm ((linearRootTerm T G x g₀ _).eval θ))⁻¹) ^ g₀ = _
      rw [mul_zpow, hb, hpow]
    -- a power of a class is the class of the power
    have hcpow : ∀ (v : Sig.GTerm) (n : Nat),
        SymbolGroup.cls T.normTerm (G.powT v n) = SymbolGroup.cls T.normTerm v ^ n := by
      intro v n
      induction n with
      | zero => rw [pow_zero]; rfl
      | succ n ih =>
          rw [pow_succ', ← ih]
          rfl
    split at h
    · rename_i hpos
      cases h
      refine ⟨(openEq_iff_eval T).mpr fun θ => ?_, by omega, .inl rfl, x, rfl, hx⟩
      rw [SymbolGroup.powP_eval]
      apply SymbolGroup.cls_eq_iff.mp
      rw [hcpow, ← zpow_natCast, Int.toNat_of_nonneg (le_of_lt hpos), hcmp θ]
    · rename_i hneg
      cases h
      refine ⟨(openEq_iff_eval T).mpr fun θ => ?_, by omega, .inr rfl, x, rfl, hx⟩
      rw [SymbolGroup.powP_eval]
      apply SymbolGroup.cls_eq_iff.mp
      have hswap : SymbolGroup.cls T.normTerm ((G.divP r l).eval θ) =
          (SymbolGroup.cls T.normTerm ((G.divP l r).eval θ))⁻¹ := by
        rw [SymbolGroup.divP_eval, SymbolGroup.divP_eval]
        show SymbolGroup.cls T.normTerm (r.eval θ) * (SymbolGroup.cls T.normTerm (l.eval θ))⁻¹ =
          (SymbolGroup.cls T.normTerm (l.eval θ) * (SymbolGroup.cls T.normTerm (r.eval θ))⁻¹)⁻¹
        rw [mul_inv, inv_inv, mul_comm]
      rw [hswap, hcpow, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, hcmp θ]
  · cases h

/-- **A linear move is a change of variables or a root.** -/
theorem linearMove_cases {sorted defined : TermMetaId → Bool} {l r : Sig.GTermPattern}
    {m : Reduction Sig} (h : linearMove T sorted defined G l r = some m) :
    (∃ x f s, m = .changeVar x f s) ∨ ∃ l' r' a b g, m = .root l' r' a b g := by
  unfold linearMove at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
    exact .inl ⟨_, _, _, rfl⟩
  · split at h
    · cases h
    split at h <;> cases h <;> exact .inr ⟨_, _, _, _, _, rfl⟩
  · cases h

/-- **A change of variables the search proposes** is by the group's operation, of a variable of
the equation, against a power of another. -/
theorem linearMove_changeVar {sorted defined : TermMetaId → Bool} {l r : Sig.GTermPattern}
    {m : Reduction Sig} (h : linearMove T sorted defined G l r = some m) {x : TermMetaId}
    {f : Sig.FunSym} {s : Sig.GTermPattern} (hm : m = .changeVar x f s) :
    f = G.op ∧ x ∈ l.metas ++ r.metas ∧
      ∃ y n, s = groupZPow G (.metaVar y) n ∧ y ∈ l.metas ++ r.metas := by
  subst hm
  unfold linearMove at h
  dsimp only at h
  split at h
  · cases h
  rename_i hguard
  -- every variable is one of the equation's
  have hin : ∀ e ∈ linearVars sorted (groupCoefs G (normPat T (G.divP l r))),
      e.1 ∈ l.metas ++ r.metas := by
    rintro ⟨m, c⟩ he
    by_contra hne
    apply hguard
    have : (l.metas ++ r.metas).contains m = false := by
      cases hc : (l.metas ++ r.metas).contains m
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) hne
    simp only [Bool.or_eq_true, List.any_eq_true]
    exact .inl (.inr ⟨(m, c), he, .inr (by rw [this]; rfl)⟩)
  split at h
  · rename_i x' a y b _ hsort
    cases h
    have hmem : ∀ e, e ∈ sortBy (fun a b : TermMetaId × Int => decide (a.2.natAbs ≤ b.2.natAbs))
        (linearVars sorted (groupCoefs G (normPat T (G.divP l r)))) →
        e ∈ linearVars sorted (groupCoefs G (normPat T (G.divP l r))) :=
      fun e he => mem_sortBy.mp he
    rw [hsort] at hmem
    exact ⟨rfl, hin _ (hmem _ List.mem_cons_self), y, _, rfl,
      hin _ (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  · split at h
    · cases h
    split at h <;> cases h
  · cases h

end Root

end Tamalean.Metatheory.Refutation.Search
