module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Group
public import Tamalean.Metatheory.Theories.SymbolNormalizer.RTheory
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Match

/-!
# A linear merge, proved once

`MergeForm.linear g n i h one` at the AC symbol `f` with unit `u`: `g`, of arity `n`, is linear in
its `i`-th argument, `f(g(…x…), g(…y…)) = g(…h(x, y)…)` with the other arguments (the key) equal.
Two atoms with one key merge into `g` at the key and the sum by `h` of their values, as `g`'s own
entry normalizes it, and into nothing when that is `u` (`Merge.linear`).  With `one`, an atom `t`
of another shape stands for `g(t, one)`.

* `SumLaws`: what the merge needs of `h`: a commutative monoid with unit `e` on normal forms.  An
  AC symbol with a unit and no merge has them (`sumLaws_ac`), and so does a group (`sumLaws_group`).
* `LinearLaws`: what it needs of `g`: linearity and, at the key of a normal atom, a normal form
  that is `u` only at `e` and otherwise a normal atom with that key and value.  A kept `g` has them
  (`linearLaws_kept`).
* `linear_laws`: the merge's laws on normal atoms (`MergeLaws`).
* `agree_linear`: both sides of the linear equation have one normal form, when `g`'s normal forms
  are like that at every normal key (`BuildsAtoms`).
* At a group's product: `g` at `h`'s unit is the group's unit (`linear_unit`), which a rule at
  `g`'s root says (`unitRule`, with what the merge needs of `g`: `linearLaws_unitRule`); the merge
  has its laws on the group's atoms (`linear_groupLaws`), so has its negation through `h`'s
  inverse (`linear_negLaws`), and the linear equation has one normal form (`agree_linearGroup`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Theories.Xor (xflat)
open Tamalean.Engine.Theories.DHMonoid (mulN)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
open Tamalean.Metatheory.Theories.DHGroup (HasGroup coef coef_gmul)
open GTermPattern (x y x_id y_id)

/-! ## A list around one position -/

section Args

variable {α : Type}

theorem argPut_of_argSplit : ∀ {i : Nat} {l k : List α} {v : α}, argSplit i l = some (k, v) →
    argPut i v k = l ∧ k.length + 1 = l.length
  | 0, [], _, _, h | _ + 1, [], _, _, h => by simp [argSplit] at h
  | 0, a :: as, k, v, h => by
      simp only [argSplit, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | i + 1, a :: as, k, v, h => by
      cases hs : argSplit i as with
      | none => simp [argSplit, hs] at h
      | some p =>
          simp only [argSplit, hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h₁, h₂⟩ := argPut_of_argSplit hs
          exact ⟨by simp [argPut, h₁], by simp [h₂]⟩

theorem argSplit_argPut : ∀ {i : Nat} {k : List α} (v : α), i ≤ k.length →
    argSplit i (argPut i v k) = some (k, v)
  | 0, k, v, _ => by cases k <;> rfl
  | _ + 1, [], _, h => by simp at h
  | i + 1, a :: as, v, h => by
      simp only [argPut, argSplit, argSplit_argPut v (Nat.le_of_succ_le_succ h), Option.map_some]

theorem mem_argPut : ∀ {i : Nat} {v w : α} {k : List α}, w ∈ argPut i v k ↔ w = v ∨ w ∈ k
  | 0, _, _, _ => by simp [argPut]
  | _ + 1, _, _, [] => by simp [argPut]
  | i + 1, v, w, a :: as => by
      simp only [argPut, List.mem_cons, mem_argPut (i := i)]
      tauto

theorem argPut_map {β : Type} (f : α → β) : ∀ {i : Nat} {v : α} {k : List α},
    (argPut i v k).map f = argPut i (f v) (k.map f)
  | 0, _, _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, v, a :: as => by simp [argPut, argPut_map f (i := i)]

theorem argPut_ne_nil : ∀ {i : Nat} {v : α} {k : List α}, argPut i v k ≠ []
  | 0, _, _ => by simp [argPut]
  | _ + 1, _, [] => by simp [argPut]
  | _ + 1, _, _ :: _ => by simp [argPut]

end Args

/-! ## Keys and values -/

section Split

variable {TSig : GTermSignature} {g : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}

theorem gSplit_some {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (h : gSplit g n i t = some (k, v)) : t = .func g (argPut i v k) ∧ k.length + 1 = n := by
  match t with
  | .fresh _ | .const _ => simp [gSplit] at h
  | .func g' args =>
      simp only [gSplit] at h
      split at h
      · next hg =>
          obtain ⟨rfl, rfl⟩ := hg
          obtain ⟨h₁, h₂⟩ := argPut_of_argSplit h
          exact ⟨by rw [h₁], h₂⟩
      · cases h

theorem gSplit_func {k : List (GTerm TSig)} {s : GTerm TSig} (hi : i < n) (hk : k.length + 1 = n) :
    gSplit g n i (.func g (argPut i s k)) = some (k, s) := by
  have hlen : (argPut i s k).length = n := by
    rw [← hk]
    exact (argPut_of_argSplit (argSplit_argPut (k := k) s (by omega))).2.symm
  simp only [gSplit, hlen, and_self, ite_true]
  exact argSplit_argPut s (by omega)

/-- What `linSplit` returns: the arguments of a `g`-application without its `i`-th and that one,
or, with `one` and `n = 2`, the atom itself and `one`. -/
theorem linSplit_cases {t : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (h : linSplit g n i one t = some (k, v)) :
    (t = .func g (argPut i v k) ∧ k.length + 1 = n) ∨
      (n = 2 ∧ k = [t] ∧ ∃ o, one = some o ∧ v = .func o []) := by
  unfold linSplit at h
  cases hs : gSplit g n i t with
  | some p =>
      rw [hs] at h
      cases h
      exact Or.inl (gSplit_some hs)
  | none =>
      rw [hs] at h
      simp only at h
      split at h
      · next hn =>
          obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at he
          exact Or.inr ⟨hn, he.1.symm, o, ho, he.2.symm⟩
      · cases h

theorem linSplit_func {k : List (GTerm TSig)} {s : GTerm TSig} (hi : i < n)
    (hk : k.length + 1 = n) : linSplit g n i one (.func g (argPut i s k)) = some (k, s) := by
  unfold linSplit
  rw [gSplit_func hi hk]

end Split

/-! ## The merge -/

section Merge

variable {TSig : GTermSignature} {base : NormConstructor TSig} {u g h : TSig.FunSym} {n i : Nat}
  {one : Option TSig.FunSym}

theorem linear_mergeable {a b : GTerm TSig} :
    Mergeable (Merge.linear base u g n i h one) a b ↔
      ∃ k va vb, linSplit g n i one a = some (k, va) ∧ linSplit g n i one b = some (k, vb) := by
  constructor
  · rintro ⟨k, ha, hb⟩
    obtain ⟨⟨k₁, va⟩, ha', rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨⟨k₂, vb⟩, hb', hk⟩ := Option.map_eq_some_iff.mp hb
    cases hk
    exact ⟨_, _, _, ha', hb'⟩
  · rintro ⟨k, va, vb, ha, hb⟩
    exact ⟨k, by simp [Merge.linear, ha], by simp [Merge.linear, hb]⟩

theorem linear_combine {a b : GTerm TSig} {k k' : List (GTerm TSig)} {va vb : GTerm TSig}
    (ha : linSplit g n i one a = some (k, va)) (hb : linSplit g n i one b = some (k', vb)) :
    (Merge.linear base u g n i h one).combine a b = linBuild base u g i k (base h [va, vb]) := by
  simp [Merge.linear, ha, hb]

theorem linBuild_getD {k : List (GTerm TSig)} {s : GTerm TSig} :
    (linBuild base u g i k s).getD (.func u []) = base g (argPut i s k) := by
  by_cases h : base g (argPut i s k) = .func u [] <;> simp [linBuild, h]

theorem linBuild_some {k : List (GTerm TSig)} {s r : GTerm TSig} :
    linBuild base u g i k s = some r ↔ r = base g (argPut i s k) ∧ r ≠ .func u [] := by
  by_cases h : base g (argPut i s k) = .func u []
  · simp only [linBuild, h, ite_true, reduceCtorEq, false_iff, not_and, not_not]
    intro h'; rw [h']
  · simp only [linBuild, h, ite_false, Option.some.injEq]
    exact ⟨fun h' => ⟨h'.symm, h'.symm ▸ h⟩, fun h' => h'.1.symm⟩

theorem linBuild_none {k : List (GTerm TSig)} {s : GTerm TSig} :
    linBuild base u g i k s = none ↔ base g (argPut i s k) = .func u [] := by
  by_cases h : base g (argPut i s k) = .func u [] <;> simp [linBuild, h]

end Merge

theorem eqList_refl {TSig : GTermSignature} {E : Equations TSig} :
    ∀ l : List (GTerm TSig), EquationalEqList E l l
  | [] => .nil
  | a :: as => .cons (.refl a) (eqList_refl as)

theorem congr_argPut {TSig : GTermSignature} {E : Equations TSig} {a a' : GTerm TSig}
    (h : EquationalEq E a a') :
    ∀ {i : Nat} {k : List (GTerm TSig)}, EquationalEqList E (argPut i a k) (argPut i a' k)
  | 0, k => .cons h (eqList_refl k)
  | _ + 1, [] => .cons h .nil
  | _ + 1, b :: _ => .cons (.refl b) (congr_argPut h)

/-! ## What the merge needs -/

variable {TSig : GTermSignature} (P : SymbolNormalizer TSig) (E : Equations TSig)
  (C : GTerm TSig → Prop)

/-- **What a linear merge needs of the sum `h` of values**, on the values `C` calls normal: `h`'s
normalization is commutative and associative with the unit `e`, and normal; it equals `h`'s
application and brings in no layer atom. -/
structure SumLaws (h e : TSig.FunSym) : Prop where
  unit_canon : C (.func e [])
  canon : ∀ a b, C a → C b → C (P.baseTop h [a, b])
  comm : ∀ a b, C a → C b → P.baseTop h [a, b] = P.baseTop h [b, a]
  assoc : ∀ a b c, C a → C b → C c →
    P.baseTop h [P.baseTop h [a, b], c] = P.baseTop h [a, P.baseTop h [b, c]]
  unit : ∀ a, C a → P.baseTop h [.func e [], a] = a
  equal : ∀ a b, EquationalEq E (.func h [a, b]) (P.baseTop h [a, b])
  atoms : ∀ a b v, v ∈ layerAtoms (layer P) (P.baseTop h [a, b]) →
    v ∈ layerAtoms (layer P) a ∨ v ∈ layerAtoms (layer P) b

/-- **What a linear merge at `f` with unit `u` needs of `g`**, linear in the `i`-th of its `n`
arguments over the sum `h` with unit `e`: `g` is linear, and with `one`, an atom stands for `g` at
it and `one`; `g`'s normalization equals its application and brings in no layer atom; a normal
`g`-application has normal arguments; a normal atom is `g`'s normal form at its key and value, and
at its key and a normal value, `g`'s normal form is `u` only at `e`, and otherwise a normal atom
with that key and value. -/
structure LinearLaws (f u g : TSig.FunSym) (n i : Nat) (h e : TSig.FunSym)
    (one : Option TSig.FunSym) : Prop where
  sum : SumLaws P E C h e
  sub : ∀ args, C (.func g args) → ∀ a ∈ args, C a
  linear : ∀ k a b, k.length + 1 = n →
    EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
      (.func g (argPut i (.func h [a, b]) k))
  one_eq : ∀ o, one = some o → ∀ t, EquationalEq E t (.func g (argPut i (.func o []) [t]))
  one_canon : ∀ o, one = some o → C (.func o [])
  one_layer : ∀ o, one = some o → layer P o = true
  equal : ∀ args, EquationalEq E (.func g args) (P.baseTop g args)
  atoms : ∀ args v, v ∈ layerAtoms (layer P) (P.baseTop g args) →
    ∃ a ∈ args, v ∈ layerAtoms (layer P) a
  g_layer : layer P g = true
  readback : ∀ a k v, (C a ∧ ACU.IsAtom f u a) → linSplit g n i one a = some (k, v) →
    P.baseTop g (argPut i v k) = a
  build : ∀ a k v s, (C a ∧ ACU.IsAtom f u a) → linSplit g n i one a = some (k, v) →
    C s → (P.baseTop g (argPut i s k) = .func u [] → s = .func e []) ∧
      (P.baseTop g (argPut i s k) ≠ .func u [] →
        (C (P.baseTop g (argPut i s k)) ∧ ACU.IsAtom f u (P.baseTop g (argPut i s k))) ∧
          linSplit g n i one (P.baseTop g (argPut i s k)) = some (k, s))

/-- **`g`'s normal forms at every normal key** of length `n - 1` and normal value: `u` only at
`e`, and otherwise a normal atom with that key and value. -/
def BuildsAtoms (f u g : TSig.FunSym) (n i : Nat) (e : TSig.FunSym) (one : Option TSig.FunSym) :
    Prop :=
  ∀ k s, (∀ a ∈ k, Canon P.top a) → k.length + 1 = n → Canon P.top s →
    (P.baseTop g (argPut i s k) = .func u [] → s = .func e []) ∧
      (P.baseTop g (argPut i s k) ≠ .func u [] →
        CanonAtom P.top f u (P.baseTop g (argPut i s k)) ∧
          linSplit g n i one (P.baseTop g (argPut i s k)) = some (k, s))

variable {P E C}

namespace LinearLaws

variable {f u g h e : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}
  (hL : LinearLaws P E C f u g n i h e one)
include hL

theorem split_canon {a : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (ha : C a) (hs : linSplit g n i one a = some (k, v)) :
    (∀ w ∈ k, C w) ∧ C v := by
  rcases linSplit_cases hs with ⟨rfl, -⟩ | ⟨-, rfl, o, ho, rfl⟩
  · exact ⟨fun w hw => hL.sub _ ha w (mem_argPut.mpr (Or.inr hw)),
      hL.sub _ ha v (mem_argPut.mpr (Or.inl rfl))⟩
  · exact ⟨fun w hw => by rw [List.mem_singleton.mp hw]; exact ha, hL.one_canon o ho⟩

theorem split_eq {a : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (hs : linSplit g n i one a = some (k, v)) :
    EquationalEq E a (.func g (argPut i v k)) ∧ k.length + 1 = n := by
  rcases linSplit_cases hs with ⟨rfl, hk⟩ | ⟨hn, rfl, o, ho, rfl⟩
  · exact ⟨.refl _, hk⟩
  · exact ⟨hL.one_eq o ho a, by simp [hn]⟩

theorem split_layer {a : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (hs : linSplit g n i one a = some (k, v)) :
    ∀ w ∈ argPut i v k, ∀ z ∈ layerAtoms (layer P) w, z ∈ layerAtoms (layer P) a := by
  intro w hw z hz
  rcases linSplit_cases hs with ⟨rfl, -⟩ | ⟨-, rfl, o, ho, rfl⟩
  · exact (mem_layerAtoms_func_in hL.g_layer).mpr ⟨w, hw, hz⟩
  · rcases mem_argPut.mp hw with rfl | hw
    · rw [layerAtoms_func_in (hL.one_layer o ho)] at hz; simp at hz
    · rw [List.mem_singleton.mp hw] at hz; exact hz

/-- A normal atom is its own merge with nothing: `g`'s normal form at its key and value. -/
theorem build_self {a : GTerm TSig} {k : List (GTerm TSig)} {v : GTerm TSig}
    (ha : (C a ∧ ACU.IsAtom f u a)) (hs : linSplit g n i one a = some (k, v)) :
    linBuild P.baseTop u g i k v = some a := by
  rw [linBuild_some, hL.readback a k v ha hs]
  exact ⟨rfl, fun h => ha.2.2 (h ▸ rfl)⟩

/-- A merge of values at the key of a normal atom: a normal atom with that key, or none at `e`. -/
theorem build_some {a : GTerm TSig} {k : List (GTerm TSig)} {v s r : GTerm TSig}
    (ha : (C a ∧ ACU.IsAtom f u a)) (hs : linSplit g n i one a = some (k, v)) (hsc : C s)
    (hr : linBuild P.baseTop u g i k s = some r) :
    (C r ∧ ACU.IsAtom f u r) ∧ linSplit g n i one r = some (k, s) := by
  obtain ⟨rfl, hne⟩ := linBuild_some.mp hr
  exact (hL.build a k v s ha hs hsc).2 hne

theorem build_none {a : GTerm TSig} {k : List (GTerm TSig)} {v s : GTerm TSig}
    (ha : (C a ∧ ACU.IsAtom f u a)) (hs : linSplit g n i one a = some (k, v)) (hsc : C s)
    (hr : linBuild P.baseTop u g i k s = none) : s = .func e [] :=
  (hL.build a k v s ha hs hsc).1 (linBuild_none.mp hr)

end LinearLaws

/-! ## The merge's laws -/

section Laws

variable {f u g h e : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}

/-- **A linear merge has the laws of a merge** on normal atoms. -/
theorem linear_laws (hL : LinearLaws P E C f u g n i h e one) :
    MergeLaws (Merge.linear P.baseTop u g n i h one) E f u (layer P)
      (fun a => C a ∧ ACU.IsAtom f u a) where
  equal a b hab := by
    obtain ⟨k, va, vb, ha, hb⟩ := linear_mergeable.mp hab
    rw [linear_combine ha hb, linBuild_getD]
    obtain ⟨hea, hk⟩ := hL.split_eq ha
    obtain ⟨heb, -⟩ := hL.split_eq hb
    exact (ACU.congr2 f hea heb).trans ((hL.linear k va vb hk).trans
      ((EquationalEq.congr (congr_argPut (hL.sum.equal va vb))).trans (hL.equal _)))
  closed a b c ha hb hab hc := by
    obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
    rw [linear_combine hsa hsb] at hc
    exact (hL.build_some ha hsa (hL.sum.canon _ _ (hL.split_canon ha.1 hsa).2
      (hL.split_canon hb.1 hsb).2) hc).1
  key_combine a b c kk ha hb hka hkb hc := by
    obtain ⟨⟨k, va⟩, hsa, rfl⟩ := Option.map_eq_some_iff.mp hka
    obtain ⟨⟨k', vb⟩, hsb, -⟩ := Option.map_eq_some_iff.mp hkb
    rw [linear_combine hsa hsb] at hc
    have := (hL.build_some ha hsa (hL.sum.canon _ _ (hL.split_canon ha.1 hsa).2
      (hL.split_canon hb.1 hsb).2) hc).2
    simp [Merge.linear, this]
  comm a b ha hb hab := by
    obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
    rw [linear_combine hsa hsb, linear_combine hsb hsa,
      hL.sum.comm _ _ (hL.split_canon ha.1 hsa).2 (hL.split_canon hb.1 hsb).2]
  assoc a b c kk ha hb hc hka hkb hkc := by
    obtain ⟨⟨k, va⟩, hsa, rfl⟩ := Option.map_eq_some_iff.mp hka
    obtain ⟨⟨k₂, vb⟩, hsb, hk₂⟩ := Option.map_eq_some_iff.mp hkb
    obtain ⟨⟨k₃, vc⟩, hsc, hk₃⟩ := Option.map_eq_some_iff.mp hkc
    have hk₂' : k₂ = k := hk₂
    have hk₃' : k₃ = k := hk₃
    rw [hk₂'] at hsb
    rw [hk₃'] at hsc
    have hva := (hL.split_canon ha.1 hsa).2
    have hvb := (hL.split_canon hb.1 hsb).2
    have hvc := (hL.split_canon hc.1 hsc).2
    have S := hL.sum
    have hab := S.canon _ _ hva hvb
    have hbc := S.canon _ _ hvb hvc
    rw [linear_combine hsa hsb, linear_combine hsb hsc]
    -- the sum of the three values, either way
    have h3 : P.baseTop h [P.baseTop h [va, vb], vc] = P.baseTop h [va, P.baseTop h [vb, vc]] :=
      S.assoc _ _ _ hva hvb hvc
    cases hAB : linBuild P.baseTop u g i k (P.baseTop h [va, vb]) with
    | some r =>
        obtain ⟨hr, hsr⟩ := hL.build_some ha hsa hab hAB
        cases hBC : linBuild P.baseTop u g i k (P.baseTop h [vb, vc]) with
        | some r' =>
            obtain ⟨hr', hsr'⟩ := hL.build_some ha hsa hbc hBC
            simp only [oplus, linear_combine hsr hsc, linear_combine hsa hsr', h3]
        | none =>
            have he := hL.build_none ha hsa hbc hBC
            simp only [oplus, linear_combine hsr hsc, h3, he, S.comm _ _ hva S.unit_canon,
              S.unit _ hva, hL.build_self ha hsa]
    | none =>
        have he := hL.build_none ha hsa hab hAB
        cases hBC : linBuild P.baseTop u g i k (P.baseTop h [vb, vc]) with
        | some r' =>
            obtain ⟨hr', hsr'⟩ := hL.build_some ha hsa hbc hBC
            simp only [oplus, linear_combine hsa hsr', ← h3, he, S.unit _ hvc,
              hL.build_self hc hsc]
        | none =>
            have he' := hL.build_none ha hsa hbc hBC
            have hac : va = vc := by
              rw [← S.unit _ hvc, ← he, h3, he', S.comm _ _ hva S.unit_canon, S.unit _ hva]
            have h₁ := hL.build_self ha hsa
            have h₂ := hL.build_self hc hsc
            rw [hac, h₂] at h₁
            simp only [oplus, h₁]
  atom a b c ha hb hab hc := by
    obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
    rw [linear_combine hsa hsb] at hc
    exact (hL.build_some ha hsa (hL.sum.canon _ _ (hL.split_canon ha.1 hsa).2
      (hL.split_canon hb.1 hsb).2) hc).1.2
  layer a b c hab hc v hv := by
    obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
    rw [linear_combine hsa hsb] at hc
    obtain ⟨rfl, -⟩ := linBuild_some.mp hc
    obtain ⟨w, hw, hvw⟩ := hL.atoms _ v hv
    rcases mem_argPut.mp hw with rfl | hw
    · rcases hL.sum.atoms va vb v hvw with h' | h'
      · exact Or.inl (hL.split_layer hsa va (mem_argPut.mpr (Or.inl rfl)) v h')
      · exact Or.inr (hL.split_layer hsb vb (mem_argPut.mpr (Or.inl rfl)) v h')
    · exact Or.inl (hL.split_layer hsa w (mem_argPut.mpr (Or.inr hw)) v hvw)

end Laws

/-! ## Sums and `g`s that have them -/

section Instances

variable {f u g h e : TSig.FunSym} {n i : Nat}

/-- **An AC symbol with a unit and no merge is a sum of values.** -/
theorem sumLaws_ac (hh : P.lookup h = some (.ac e none)) (he : P.lookup e = some .kept)
    (hA : ACU.HasACU E h e) : SumLaws P E (Canon P.top) h e := by
  have hb : ∀ a b, P.baseTop h [a, b] = mulN h e a b := fun a b => by
    rw [baseTop_of_lookup hh]; rfl
  have hu := top_kept he []
  refine ⟨canon_func.mpr ⟨by simp, hu⟩, fun a b ha hb' => ?_, fun a b _ _ => ?_,
    fun a b c _ _ _ => ?_, fun a ha => ?_, fun a b => ?_, fun a b v hv => ?_⟩
  · rw [hb]; exact canon_mulN hu hh ha hb'
  · rw [hb, hb, DHMonoid.mulN_comm]
  · rw [hb, hb, hb, hb, DHMonoid.mulN_assoc]
  · rw [hb, DHMonoid.mulN_comm, ← top_mulN hh]
    exact ac_unit_right (E := E) hh noKeys_laws ha
  · rw [hb, mulN_eq_sum]; exact eq_sum hA (noKeys_laws (inT := layer P) (Q := fun _ => True)) a b
  · rw [hb] at hv; exact layerAtoms_mulN (layer_of_lookup he) hh hv

/-- **A group is a sum of values**, on the normal forms of any `nm` that computes it. -/
theorem sumLaws_groupOf {i' : TSig.FunSym} {nm : NormConstructor TSig}
    {mg : Option (MergeForm TSig)} (hh : P.lookup h = some (.group i' e mg))
    (hi : P.lookup i' = some (.inverse h e))
    (he : P.lookup e = some .kept) (hG : HasGroup E h i' e)
    (hm : ∀ a b, nm h [a, b] = gmul h i' e a b) (hinv : ∀ a, nm i' [a] = ginv h i' e a)
    (ho : nm e [] = .func e []) : SumLaws P E (Canon nm) h e := by
  have hb : ∀ a b, P.baseTop h [a, b] = gmul h i' e a b := fun a b => by
    rw [baseTop_of_lookup hh]; cases mg <;> rfl
  refine ⟨canon_groupUnit ho, fun a b ha hb' => ?_, fun a b ha hb' => ?_,
    fun a b c ha hb' hc => ?_, fun a ha => ?_, fun a b => ?_, fun a b v hv => ?_⟩
  · rw [hb]; exact canon_gmul hm hinv ho ha hb'
  · rw [hb, hb]
    refine canon_ext_coef hm hinv (canon_gmul hm hinv ho ha hb') (canon_gmul hm hinv ho hb' ha)
      fun w => ?_
    rw [coef_gmul, coef_gmul]; omega
  · rw [hb, hb, hb, hb]
    have hab := canon_gmul hm hinv ho ha hb'
    have hbc := canon_gmul hm hinv ho hb' hc
    refine canon_ext_coef hm hinv (canon_gmul hm hinv ho hab hc) (canon_gmul hm hinv ho ha hbc)
      fun w => ?_
    simp only [coef_gmul]; omega
  · rw [hb]; exact gmul_one_left_of_canon hm hinv ha
  · rw [hb]; exact DHGroup.eq_gmul hG a b
  · rw [hb] at hv
    exact layerAtoms_gmul (layer_of_lookup hh) (layer_of_lookup hi) (layer_of_lookup he) hv

theorem sumLaws_group {i' : TSig.FunSym} (hh : P.lookup h = some (.group i' e none))
    (hi : P.lookup i' = some (.inverse h e)) (he : P.lookup e = some .kept)
    (hG : HasGroup E h i' e) : SumLaws P E (Canon P.top) h e :=
  sumLaws_groupOf hh hi he hG (top_group hh) (top_inverse hi hh) (top_kept he [])

/-- **A kept `g` builds atoms at every key.** -/
theorem buildsAtoms_kept {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.ac u m))
    (hg : P.lookup g = some .kept) (hi : i < n) {e : TSig.FunSym} {one : Option TSig.FunSym} :
    BuildsAtoms P f u g n i e one := by
  intro k s hk hlen hs
  have hb : P.baseTop g (argPut i s k) = .func g (argPut i s k) := by
    rw [baseTop_of_lookup hg]; rfl
  rw [hb]
  refine ⟨fun h' => absurd (GTerm.func.inj h').2 argPut_ne_nil, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact canon_kept hg fun a ha => (mem_argPut.mp ha).elim (fun h => h ▸ hs) (hk a)
  · exact isAtom_of_lookup hf hg rfl argPut_ne_nil
  · exact linSplit_func hi hlen

/-- **A kept `g` has what a linear merge needs**, without `one`. -/
theorem linearLaws_kept {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.ac u m))
    (hg : P.lookup g = some .kept) (hi : i < n) (hS : SumLaws P E (Canon P.top) h e)
    (hlin : ∀ k a b, k.length + 1 = n →
      EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
        (.func g (argPut i (.func h [a, b]) k))) :
    LinearLaws P E (Canon P.top) f u g n i h e none := by
  have hb : ∀ args, P.baseTop g args = .func g args := fun args => by
    rw [baseTop_of_lookup hg]; rfl
  refine ⟨hS, fun _ h => canon_args h, hlin, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun args => (hb args).symm ▸ .refl _, fun args v hv => ?_,
    layer_of_lookup hg, fun a k v _ hs => ?_, fun a k v s ha hs hsc => ?_⟩
  · rw [hb] at hv; exact (mem_layerAtoms_func_in (layer_of_lookup hg)).mp hv
  · rcases linSplit_cases hs with ⟨rfl, -⟩ | ⟨-, -, o, ho, -⟩
    · exact hb _
    · cases ho
  · rcases linSplit_cases hs with ⟨rfl, hk⟩ | ⟨-, -, o, ho, -⟩
    · exact buildsAtoms_kept hf hg hi k s (fun w hw => canon_args ha.1 w
        (mem_argPut.mpr (Or.inr hw))) hk hsc
    · cases ho

end Instances

/-! ## The linear equation has one normal form on both sides -/

section Agree

variable {f u g h e : TSig.FunSym} {n i : Nat} {one : Option TSig.FunSym}

theorem linPats_eval (σ : TermValuation TSig) (v : GTermPattern TSig) :
    (linPats n i v).map (·.eval σ) =
      argPut i (v.eval σ) ((List.range (n - 1)).map fun j => σ (linKey i j)) := by
  simp [linPats, argPut_map, List.map_map, Function.comp_def]

/-- **The linear equation among `E`**, at every key. -/
theorem linear_of_mem
    (he : ((.func f [.func g (linPats n i (.metaVar ⟨i⟩)),
        .func g (linPats n i (.metaVar ⟨i + 1⟩))],
      .func g (linPats n i (.func h [.metaVar ⟨i⟩, .metaVar ⟨i + 1⟩]))) :
        GTermPattern TSig × GTermPattern TSig) ∈ E)
    (k : List (GTerm TSig)) (a b : GTerm TSig) (hk : k.length + 1 = n) :
    EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
      (.func g (argPut i (.func h [a, b]) k)) := by
  let σ : TermValuation TSig := fun v =>
    if v.val = i then a else if v.val = i + 1 then b
    else k.getD (if v.val < i then v.val else v.val - 2) a
  have hK : ((List.range (n - 1)).map fun j => σ (linKey i j)) = k := by
    refine List.ext_getElem (by simp; omega) fun j _ hj => ?_
    by_cases hji : j < i
    · simp [σ, linKey, hji, List.getElem?_eq_getElem hj, Nat.ne_of_lt hji,
        show j ≠ i + 1 by omega]
    · simp [σ, linKey, hji, List.getElem?_eq_getElem hj, show j + 2 ≠ i by omega,
        show j + 2 ≠ i + 1 by omega, show ¬ j + 2 < i by omega]
  have heq := EquationalEq.equation he σ
  simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, linPats_eval, hK] at heq
  simpa [σ] using heq

/-- **Both sides of the linear equation have one normal form**, on normal values, for any
normalization at `f` with the unit `u`, commutative, and adding two normal atoms of one key up to
their merge. -/
theorem agree_linearOf (hL : LinearLaws P E (Canon P.top) f u g n i h e one)
    (hB : BuildsAtoms P f u g n i e one) (hi : i < n) (hu : P.top u [] = .func u [])
    (hg : ∀ args, P.top g args = P.baseTop g args) (hh : ∀ a b, P.top h [a, b] = P.baseTop h [a, b])
    (hunit : ∀ c, Canon P.top c → P.top f [c, .func u []] = c)
    (hcomm : ∀ a b, Canon P.top a → Canon P.top b → P.top f [a, b] = P.top f [b, a])
    (hpair : ∀ a b, CanonAtom P.top f u a → CanonAtom P.top f u b →
      Mergeable (Merge.linear P.baseTop u g n i h one) b a →
      P.top f [a, b] = ((Merge.linear P.baseTop u g n i h one).combine b a).getD (.func u []))
    (σ : TermValuation TSig) (hσ : ∀ v, Canon P.top (σ v)) :
    norm P.top (GTerm.func f [.func g ((linPats n i (.metaVar ⟨i⟩)).map (·.eval σ)),
        .func g ((linPats n i (.metaVar ⟨i + 1⟩)).map (·.eval σ))]) =
      norm P.top
        (.func g ((linPats n i (.func h [.metaVar ⟨i⟩, .metaVar ⟨i + 1⟩])).map (·.eval σ))) := by
  simp only [linPats_eval, GTermPattern.eval_metaVar, GTermPattern.eval_func, List.map_cons,
    List.map_nil, norm_func]
  set K := (List.range (n - 1)).map fun j => σ (linKey i j) with hKdef
  have hK : ∀ a ∈ K, Canon P.top a := by simp [K, hσ]
  have hKl : K.length + 1 = n := by simp [K]; omega
  have hx := hσ ⟨i⟩
  have hy := hσ ⟨i + 1⟩
  have hKn : K.map (norm P.top) = K :=
    (List.map_congr_left fun a ha => canon_norm_eq (hK a ha)).trans (List.map_id _)
  simp only [argPut_map, hKn, norm_func, canon_norm_eq hx, canon_norm_eq hy, List.map_cons,
    List.map_nil]
  rw [hh, hg, hg, hg]
  set A := P.baseTop g (argPut i (σ ⟨i⟩) K)
  set B := P.baseTop g (argPut i (σ ⟨i + 1⟩) K)
  have hcu : Canon P.top (.func u []) := canon_func.mpr ⟨by simp, hu⟩
  obtain ⟨hA0, hA1⟩ := hB K (σ ⟨i⟩) hK hKl hx
  obtain ⟨hB0, hB1⟩ := hB K (σ ⟨i + 1⟩) hK hKl hy
  by_cases hAu : A = .func u []
  · have hxe := hA0 hAu
    rw [hAu, hxe, hL.sum.unit _ hy]
    by_cases hBu : B = .func u []
    · rw [hBu, hunit _ hcu]; exact hBu.symm
    · rw [hcomm _ _ hcu (hB1 hBu).1.1, hunit _ (hB1 hBu).1.1]
  · obtain ⟨hAc, hAs⟩ := hA1 hAu
    by_cases hBu : B = .func u []
    · have hye := hB0 hBu
      rw [hBu, hye, hL.sum.comm _ _ hx hL.sum.unit_canon, hL.sum.unit _ hx, hunit _ hAc.1]
    · obtain ⟨hBc, hBs⟩ := hB1 hBu
      rw [hpair _ _ hAc hBc (linear_mergeable.mpr ⟨K, _, _, hBs, hAs⟩), linear_combine hBs hAs,
        linBuild_getD, hL.sum.comm _ _ hy hx]

/-- …at an AC symbol, whose normalization is the sum with the merge. -/
theorem agree_linear (hop : P.lookup f = some (.ac u (some (.linear g n i h one))))
    (hL : LinearLaws P E (Canon P.top) f u g n i h e one) (hB : BuildsAtoms P f u g n i e one)
    (hi : i < n)
    (hu : P.top u [] = .func u [])
    (hg : ∀ args, P.top g args = P.baseTop g args) (hh : ∀ a b, P.top h [a, b] = P.baseTop h [a, b])
    (σ : TermValuation TSig) (hσ : ∀ v, Canon P.top (σ v)) :
    norm P.top (GTerm.func f [.func g ((linPats n i (.metaVar ⟨i⟩)).map (·.eval σ)),
        .func g ((linPats n i (.metaVar ⟨i + 1⟩)).map (·.eval σ))]) =
      norm P.top
        (.func g ((linPats n i (.func h [.metaVar ⟨i⟩, .metaVar ⟨i + 1⟩])).map (·.eval σ))) := by
  have hM := linear_laws hL
  have hop' : ∀ a b, P.top f [a, b] = (Merge.linear P.baseTop u g n i h one).sum f u a b :=
    top_ac hop
  refine agree_linearOf hL hB hi hu hg hh (fun c hc => by rw [hop']; exact sum_unit hop' hM hc)
    (fun a b ha hb => ?_) (fun a b ha hb hab => by rw [hop']; exact sum_pair ha.2 hb.2 hab) σ hσ
  rw [hop', hop']
  exact sum_comm hM (canonAtom_xflat hop' hM ha) (canonAtom_xflat hop' hM hb)

end Agree

/-! ## A linear merge at a group -/

section Group

variable {f iv u g h hi e : TSig.FunSym} {n i : Nat}

/-- **`g` at `h`'s unit is the group's unit**: `g(…e…) = g(…h(e, e)…) = f(g(…e…), g(…e…))`, and a
term equal to its square is the unit. -/
theorem linear_unit (hG : HasGroup E f iv u) (he : ∀ a, EquationalEq E (.func h [a, .func e []]) a)
    (hlin : ∀ k a b, k.length + 1 = n →
      EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
        (.func g (argPut i (.func h [a, b]) k)))
    {k : List (GTerm TSig)} (hk : k.length + 1 = n) :
    EquationalEq E (.func g (argPut i (.func e []) k)) (.func u []) :=
  eq_unit_of_idem hG ((EquationalEq.congr (congr_argPut (he _).symm)).trans (hlin k _ _ hk).symm)

/-- The rule at `g` a linear merge at a group needs: `g` at `h`'s unit `e` is the group's unit
`u` (`linear_unit`). -/
def unitRule (g : TSig.FunSym) (n i : Nat) (e u : TSig.FunSym) :
    GTermPattern TSig × GTermPattern TSig :=
  (.func g (linPats n i (.func e [])), .func u [])

/-- The values that make `linPats` the key `k`. -/
def keyVal (i : Nat) (k : List (GTerm TSig)) : TermValuation TSig :=
  fun v => k.getD (if v.val < i then v.val else v.val - 2) (.const "")

theorem linPats_keyVal {k : List (GTerm TSig)} (hk : k.length + 1 = n) (v : GTermPattern TSig) :
    (linPats n i v).map (·.eval (keyVal i k)) = argPut i (v.eval (keyVal i k)) k := by
  rw [linPats_eval]
  congr 1
  refine List.ext_getElem (by simp; omega) fun j _ hj => ?_
  by_cases hji : j < i
  · simp [keyVal, linKey, hji, List.getElem?_eq_getElem hj]
  · simp [keyVal, linKey, hji, List.getElem?_eq_getElem hj, show ¬ j + 2 < i by omega]

/-- Normalization at a root, by the root's rules alone. -/
theorem top_eq_baseTop_root {r : RootForm TSig} (hg : P.lookup g = some (.root r))
    (args : List (GTerm TSig)) : P.top g args = P.baseTop g args := by
  rw [top_of_lookup hg, baseTop_of_lookup hg]; rfl

/-- **`g` with the unit rule**: `u` at `e`, and itself elsewhere. -/
theorem baseTop_unitRule (hg : P.lookup g = some (.root (.rules [unitRule g n i e u])))
    (hi : i < n) {k : List (GTerm TSig)} (hk : k.length + 1 = n) (s : GTerm TSig) :
    P.baseTop g (argPut i s k) = if s = .func e [] then .func u [] else .func g (argPut i s k) := by
  rw [baseTop_of_lookup hg]
  show (rewriteBy (.func g (argPut i s k)) [unitRule g n i e u]).getD _ = _
  split_ifs with hs
  · subst hs
    have := rewriteBy_eval (l := (unitRule g n i e u).1) (r := (unitRule g n i e u).2) (keyVal i k)
      (by simp [unitRule]) (List.pairwise_singleton _ _) (List.mem_singleton_self _)
    simp only [unitRule, GTermPattern.eval_func, linPats_keyVal hk, List.map_nil] at this ⊢
    rw [this]
    rfl
  · cases hr : rewriteBy (.func g (argPut i s k)) [unitRule g n i e u] with
    | none => rfl
    | some r =>
        exfalso
        obtain ⟨e', he', b, hb, -⟩ := rewriteBy_some hr
        rw [List.mem_singleton.mp he'] at hb
        have hev := (matchPat_sound _ _ [] b hb).2.2
        simp only [unitRule, GTermPattern.eval_func, linPats_eval, List.map_nil,
          GTerm.func.injEq] at hev
        have := congrArg (argSplit i) hev.2
        rw [argSplit_argPut _ (by simp; omega), argSplit_argPut _ (by omega)] at this
        exact hs (Prod.mk.inj (Option.some.inj this)).2.symm

/-- The unit rule holds when `g` at `h`'s unit is the group's unit at every key. -/
theorem unitRule_holds
    (hunit : ∀ k, k.length + 1 = n → EquationalEq E (.func g (argPut i (.func e []) k)) (.func u []))
    (hn : 0 < n) (σ : TermValuation TSig) :
    EquationalEq E ((unitRule g n i e u).1.eval σ) ((unitRule g n i e u).2.eval σ) := by
  simp only [unitRule, GTermPattern.eval_func, linPats_eval, List.map_nil]
  exact hunit _ (by simp; omega)

/-- **A rule at the root that is the unit rule has the laws of a rule**, `u` being a kept symbol of
the theory. -/
theorem rootLaws_unitRule
    (hunit : ∀ k, k.length + 1 = n → EquationalEq E (.func g (argPut i (.func e []) k)) (.func u []))
    (hn : 0 < n) (hu : P.lookup u = some .kept) :
    RootLaws P E g ((RootForm.rules [unitRule g n i e u]).rewrite g) := by
  have hres : ∀ args t, (RootForm.rules [unitRule g n i e u]).rewrite g args = some t →
      t = .func u [] := fun args t ht => by
    obtain ⟨e', he', b, -, rfl⟩ := rewriteBy_some ht
    rw [List.mem_singleton.mp he']
    rfl
  refine ⟨fun args t ht => rewriteBy_equal (fun e' he' σ => ?_) ht, fun args t _ ht => ?_,
    fun args t ht v hv => ?_⟩
  · rw [List.mem_singleton.mp he']
    exact unitRule_holds hunit hn σ
  · rw [hres args t ht]
    exact canon_kept hu (by simp)
  · rw [hres args t ht, layerAtoms_func_in (layer_of_lookup hu)] at hv
    simp at hv

/-- **`g` with the unit rule builds atoms at every key**: `u` exactly at `e`. -/
theorem buildsAtoms_unitRule (hg : P.lookup g = some (.root (.rules [unitRule g n i e u])))
    {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.group iv u m)) (hi : i < n) :
    BuildsAtoms P f u g n i e none := by
  intro k s hk hlen hs
  rw [baseTop_unitRule hg hi hlen]
  split_ifs with hse
  · exact ⟨fun _ => hse, fun h => absurd rfl h⟩
  · refine ⟨fun h' => absurd (GTerm.func.inj h').2 argPut_ne_nil, fun _ => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · refine canon_func.mpr ⟨fun a ha => (mem_argPut.mp ha).elim (fun h => h ▸ hs) (hk a), ?_⟩
      rw [top_eq_baseTop_root hg, baseTop_unitRule hg hi hlen, ite_eq_right hse]
    · refine ACU.isAtom_func (fun h => ?_) (fun h => argPut_ne_nil h.2)
      rw [h.1, hf] at hg
      cases hg
    · exact linSplit_func hi hlen

/-- **`g` with the unit rule has what a linear merge at a group needs**, without `one`. -/
theorem linearLaws_unitRule (hg : P.lookup g = some (.root (.rules [unitRule g n i e u])))
    {m : Option (MergeForm TSig)} (hf : P.lookup f = some (.group iv u m))
    (hu : P.lookup u = some .kept) (hi : i < n) (hS : SumLaws P E (Canon P.top) h e)
    (hlin : ∀ k a b, k.length + 1 = n →
      EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
        (.func g (argPut i (.func h [a, b]) k)))
    (hunit : ∀ k, k.length + 1 = n → EquationalEq E (.func g (argPut i (.func e []) k)) (.func u [])) :
    LinearLaws P E (Canon P.top) f u g n i h e none := by
  have hR := rootLaws_unitRule hunit (by omega) hu
  refine ⟨hS, fun _ h => canon_args h, hlin, (fun _ h => nomatch h), (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun args => ?_, fun args v hv => ?_, layer_of_lookup hg,
    fun a k v ha hs => ?_, fun a k v s ha hs hsc => ?_⟩
  · rw [baseTop_of_lookup hg]
    show EquationalEq E _ (((RootForm.rules [unitRule g n i e u]).rewrite g args).getD _)
    cases hr : (RootForm.rules [unitRule g n i e u]).rewrite g args with
    | none => exact .refl _
    | some t => exact hR.equal args t hr
  · rw [baseTop_of_lookup hg] at hv
    change v ∈ layerAtoms (layer P) (((RootForm.rules [unitRule g n i e u]).rewrite g args).getD _)
      at hv
    cases hr : (RootForm.rules [unitRule g n i e u]).rewrite g args with
    | none =>
        rw [hr] at hv
        exact (mem_layerAtoms_func_in (layer_of_lookup hg)).mp hv
    | some t =>
        rw [hr] at hv
        exact hR.layer args t hr v hv
  · rcases linSplit_cases hs with ⟨rfl, -⟩ | ⟨-, -, o, ho, -⟩
    · rw [← top_eq_baseTop_root hg]
      exact (canon_func.mp ha.1).2
    · cases ho
  · rcases linSplit_cases hs with ⟨rfl, hk⟩ | ⟨-, -, o, ho, -⟩
    · exact buildsAtoms_unitRule hg hf hi k s (fun w hw => canon_args ha.1 w
        (mem_argPut.mpr (Or.inr hw))) hk hsc
    · cases ho

/-- A `g`-application is an atom of the group when `g` is neither its product nor its inverse. -/
theorem isGAtom_of_linSplit (hgf : g ≠ f) (hgi : g ≠ iv) {t : GTerm TSig}
    {k : List (GTerm TSig)} {v : GTerm TSig} (hs : linSplit g n i none t = some (k, v)) :
    DHGroup.IsGAtom f iv u t := by
  rcases linSplit_cases hs with ⟨rfl, -⟩ | ⟨-, -, o, ho, -⟩
  · exact DHGroup.isGAtom_func (fun h => hgf h.1) (fun h => hgi h.1) (fun h => argPut_ne_nil h.2)
  · cases ho

/-- **A linear merge at a group has the laws of a merge** on the group's normal atoms, when `g` is
neither the group's product nor its inverse. -/
theorem linear_groupLaws (hL : LinearLaws P E (Canon P.top) f u g n i h e none) (hgf : g ≠ f)
    (hgi : g ≠ iv) :
    MergeLaws (Merge.linear P.baseTop u g n i h none) E f u (layer P) (GroupAtom P.top f iv u) :=
  (linear_laws hL).restrict (fun a ha => ⟨ha.1, ha.2.1, ha.2.2.2⟩) fun a b c ha hb hab hc => by
    obtain ⟨k, va, vb, hsa, hsb⟩ := linear_mergeable.mp hab
    rw [linear_combine hsa hsb] at hc
    obtain ⟨hcQ, hcs⟩ := hL.build_some ⟨ha.1, ha.2.1, ha.2.2.2⟩ hsa
      (hL.sum.canon _ _ (hL.split_canon ha.1 hsa).2 (hL.split_canon hb.1 hsb).2) hc
    exact ⟨hcQ.1, isGAtom_of_linSplit hgf hgi hcs⟩

/-- **The negation of a linear merge at a group has its laws**: `g` at the key and the value's
inverse by `h`'s group is the atom's inverse, a normal atom's cancels it, and it brings in no
layer atom; `g` at `h`'s unit being the group's unit. -/
theorem linear_negLaws (hL : LinearLaws P E (Canon P.top) f u g n i h e none)
    (hG : HasGroup E f iv u) (hhG : HasGroup E h hi e) (hh : P.lookup h = some (.group hi e none))
    (hhi : P.lookup hi = some (.inverse h e)) (he : P.lookup e = some .kept) (hgf : g ≠ f)
    (hgi : g ≠ iv)
    (hunit : ∀ k, k.length + 1 = n → P.baseTop g (argPut i (.func e []) k) = .func u []) :
    NegLaws (Merge.linear P.baseTop u g n i h none)
      ((MergeForm.linear g n i h none).neg (SymbolNorm.invOf P.lookup) P.baseTop u) E f iv u
      (layer P) (GroupAtom P.top f iv u) := by
  have hinv : SymbolNorm.invOf P.lookup h = some hi := by simp [SymbolNorm.invOf, hh]
  have hneg : ∀ {t k v}, linSplit g n i none t = some (k, v) →
      (MergeForm.linear g n i h none).neg (SymbolNorm.invOf P.lookup) P.baseTop u t =
        linBuild P.baseTop u g i k (P.baseTop hi [v]) := fun hs => by
    simp [MergeForm.neg, hs, hinv]
  have hbh : ∀ a b, P.baseTop h [a, b] = gmul h hi e a b := fun a b => by
    rw [baseTop_of_lookup hh]; rfl
  have hbi : ∀ a, P.baseTop hi [a] = ginv h hi e a := fun a => by
    rw [baseTop_of_lookup hhi]; rfl
  have hm := top_group hh
  have hiv := top_inverse hhi hh
  have ho := top_kept he []
  have hsplit : ∀ {t}, (Merge.linear P.baseTop u g n i h none).key t |>.isSome →
      ∃ k v, linSplit g n i none t = some (k, v) := fun {t} ht => by
    obtain ⟨kk, hkk⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨⟨k, v⟩, hs, -⟩ := Option.map_eq_some_iff.mp hkk
    exact ⟨k, v, hs⟩
  refine ⟨fun t ht => ?_, fun t ht hk => ?_, fun t r htr w hw => ?_⟩
  · -- `t·g(…v⁻¹…) = g(…v·v⁻¹…) = g(…e…) = u`
    obtain ⟨k, v, hs⟩ := hsplit ht
    obtain ⟨hte, hk⟩ := hL.split_eq hs
    refine eq_inv_of_mul hG ?_
    rw [hneg hs, linBuild_getD]
    have hve : EquationalEq E (.func h [v, P.baseTop hi [v]]) (.func e []) := by
      rw [hbi]
      exact (ACU.congr2 h (.refl v) (DHGroup.eq_ginv hhG v).symm).trans (hhG.inv_right v)
    exact (ACU.congr2 f hte (hL.equal _).symm).trans ((hL.linear k v _ hk).trans
      ((EquationalEq.congr (congr_argPut hve)).trans
        (linear_unit hG (ACU.eq_unit hhG.acu) hL.linear hk)))
  · obtain ⟨k, v, hs⟩ := hsplit hk
    have hk' := (hL.split_eq hs).2
    have ht' : Canon P.top t ∧ ACU.IsAtom f u t := ⟨ht.1, ht.2.1, ht.2.2.2⟩
    have hvC := (hL.split_canon ht.1 hs).2
    have hsC : Canon P.top (P.baseTop hi [v]) := by
      rw [hbi]; exact canon_ginv hm hiv ho hvC
    -- `v·v⁻¹ = e`
    have hvv : P.baseTop h [v, P.baseTop hi [v]] = .func e [] := by
      rw [hbh, hbi]
      refine canon_ext_coef hm hiv (canon_gmul hm hiv ho hvC (canon_ginv hm hiv ho hvC))
        (canon_groupUnit ho) fun w => ?_
      simp only [coef_gmul, DHGroup.coef_ginv, DHGroup.coef_one]
      omega
    obtain ⟨hb0, hb1⟩ := hL.build t k v _ ht' hs hsC
    have hne : P.baseTop g (argPut i (P.baseTop hi [v]) k) ≠ .func u [] := fun hr => by
      have hse := hb0 hr
      rw [hse, hbh, gmul_one_right_of_canon hm hiv hvC] at hvv
      rw [← hL.readback t k v ht' hs, hvv, hunit k hk'] at ht
      exact ht.2.2.2 rfl
    obtain ⟨⟨hrC, -⟩, hrs⟩ := hb1 hne
    refine ⟨_, by rw [hneg hs]; exact linBuild_some.mpr ⟨rfl, hne⟩,
      ⟨hrC, isGAtom_of_linSplit hgf hgi hrs⟩, by simp [Merge.linear, hrs, hs], ?_⟩
    rw [linear_combine hs hrs, hvv]
    exact linBuild_none.mpr (hunit k hk')
  · cases hs : linSplit g n i none t with
    | none => simp [MergeForm.neg, hs] at htr
    | some p =>
        obtain ⟨k, v⟩ := p
        rw [hneg hs] at htr
        obtain ⟨rfl, -⟩ := linBuild_some.mp htr
        obtain ⟨a, ha, hwa⟩ := hL.atoms _ w hw
        rcases mem_argPut.mp ha with rfl | ha
        · rw [hbi] at hwa
          exact hL.split_layer hs v (mem_argPut.mpr (Or.inl rfl)) w
            (layerAtoms_ginv (layer_of_lookup hh) (layer_of_lookup hhi) (layer_of_lookup he) hwa)
        · exact hL.split_layer hs a (mem_argPut.mpr (Or.inr ha)) w hwa

/-- **Both sides of the linear equation have one normal form at a group**, on normal values. -/
theorem agree_linearGroup (hop : P.lookup f = some (.group iv u (some (.linear g n i h none))))
    (hL : LinearLaws P E (Canon P.top) f u g n i h e none) (hB : BuildsAtoms P f u g n i e none)
    (hi : i < n) (hiv : P.lookup iv = some (.inverse f u)) (hu : P.lookup u = some .kept)
    (hM : MergeLaws (acMerge P u (some (.linear g n i h none))) E f u (layer P)
      (GroupAtom P.top f iv u))
    (hN : NegLaws (acMerge P u (some (.linear g n i h none)))
      (groupNeg P u (some (.linear g n i h none))) E f iv u (layer P) (GroupAtom P.top f iv u))
    (hgf : g ≠ f) (hgi : g ≠ iv)
    (hg : ∀ args, P.top g args = P.baseTop g args) (hh : ∀ a b, P.top h [a, b] = P.baseTop h [a, b])
    (σ : TermValuation TSig) (hσ : ∀ v, Canon P.top (σ v)) :
    norm P.top (GTerm.func f [.func g ((linPats n i (.metaVar ⟨i⟩)).map (·.eval σ)),
        .func g ((linPats n i (.metaVar ⟨i + 1⟩)).map (·.eval σ))]) =
      norm P.top
        (.func g ((linPats n i (.func h [.metaVar ⟨i⟩, .metaVar ⟨i + 1⟩])).map (·.eval σ))) := by
  have hm := top_groupM hop
  have hin := top_inverseM hiv hop
  refine agree_linearOf hL hB hi (top_kept hu []) hg hh
    (fun c hc => mulM_unit _ _ hm hin hM hN hc) (fun a b ha hb => mulM_comm _ _ hm hin hM hN ha hb)
    (fun a b _ _ hab => ?_) σ hσ
  obtain ⟨k, vb, va, hsb, hsa⟩ := linear_mergeable.mp hab
  rw [hm]
  exact gmulM_pair _ _ (isGAtom_of_linSplit hgf hgi hsa) (isGAtom_of_linSplit hgf hgi hsb)
    (mergeable_comm.mp hab)

end Group

end Tamalean.Metatheory.Theories.SymbolNormalizer
