module

public import Tamalean.Metatheory.Theories.PerSymbol.Group
public import Tamalean.Metatheory.Theories.PerSymbol.RTheory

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
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.PerSymbol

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

variable {TSig : GTermSignature} (P : PerSymbol TSig) (E : Equations TSig)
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
    (hh : P.lookup h = some (.group i' e)) (hi : P.lookup i' = some (.inverse h e))
    (he : P.lookup e = some .kept) (hG : HasGroup E h i' e)
    (hm : ∀ a b, nm h [a, b] = gmul h i' e a b) (hinv : ∀ a, nm i' [a] = ginv h i' e a)
    (ho : nm e [] = .func e []) : SumLaws P E (Canon nm) h e := by
  have hb : ∀ a b, P.baseTop h [a, b] = gmul h i' e a b := fun a b => by
    rw [baseTop_of_lookup hh]; rfl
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

theorem sumLaws_group {i' : TSig.FunSym} (hh : P.lookup h = some (.group i' e))
    (hi : P.lookup i' = some (.inverse h e)) (he : P.lookup e = some .kept)
    (hG : HasGroup E h i' e) : SumLaws P E (Canon P.top) h e :=
  sumLaws_groupOf hh hi he hG (top_group hh) (top_inverse hi) (top_kept he [])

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
      argPut i (v.eval σ) ((List.range (n - 1)).map fun j => σ ⟨j + 2⟩) := by
  simp [linPats, argPut_map, List.map_map, Function.comp_def]

/-- **The linear equation among `E`**, at every key. -/
theorem linear_of_mem
    (he : ((.func f [.func g (linPats n i x), .func g (linPats n i y)],
      .func g (linPats n i (.func h [x, y]))) : GTermPattern TSig × GTermPattern TSig) ∈ E)
    (k : List (GTerm TSig)) (a b : GTerm TSig) (hk : k.length + 1 = n) :
    EquationalEq E (.func f [.func g (argPut i a k), .func g (argPut i b k)])
      (.func g (argPut i (.func h [a, b]) k)) := by
  let σ : TermValuation TSig := fun v =>
    if v.val = 0 then a else if v.val = 1 then b else k.getD (v.val - 2) a
  have hK : ((List.range (n - 1)).map fun j => σ ⟨j + 2⟩) = k := by
    refine List.ext_getElem (by simp; omega) fun j _ hj => ?_
    simp [σ, List.getElem?_eq_getElem hj]
  have heq := EquationalEq.equation he σ
  simp only [GTermPattern.eval_func, List.map_cons, List.map_nil, linPats_eval, hK] at heq
  simpa [σ] using heq

/-- **Both sides of the linear equation have one normal form**, on normal values. -/
theorem agree_linear (hop : P.lookup f = some (.ac u (some (.linear g n i h one))))
    (hL : LinearLaws P E (Canon P.top) f u g n i h e one) (hB : BuildsAtoms P f u g n i e one)
    (hi : i < n)
    (hu : P.top u [] = .func u [])
    (hg : ∀ args, P.top g args = P.baseTop g args) (hh : ∀ a b, P.top h [a, b] = P.baseTop h [a, b])
    (σ : TermValuation TSig) (hσ : ∀ v, Canon P.top (σ v)) :
    norm P.top (GTerm.func f [.func g ((linPats n i x).map (·.eval σ)),
        .func g ((linPats n i y).map (·.eval σ))]) =
      norm P.top (.func g ((linPats n i (.func h [x, y])).map (·.eval σ))) := by
  have hM := linear_laws hL
  have hop' : ∀ a b, P.top f [a, b] = (Merge.linear P.baseTop u g n i h one).sum f u a b :=
    top_ac hop
  simp only [linPats_eval, GTermPattern.eval_metaVar, GTermPattern.eval_func, List.map_cons,
    List.map_nil, norm_func]
  set K := (List.range (n - 1)).map fun j => σ ⟨j + 2⟩ with hKdef
  have hK : ∀ a ∈ K, Canon P.top a := by simp [K, hσ]
  have hKl : K.length + 1 = n := by simp [K]; omega
  have hargs : ∀ s, Canon P.top s → ∀ a ∈ argPut i s K, Canon P.top a := fun s hs a ha =>
    (mem_argPut.mp ha).elim (fun h => h ▸ hs) (hK a)
  have hnK : ∀ s, Canon P.top s → (argPut i s K).map (norm P.top) = argPut i s K := fun s hs =>
    (List.map_congr_left fun a ha => canon_norm_eq (hargs s hs a ha)).trans (List.map_id _)
  have hx := hσ x_id
  have hy := hσ y_id
  have hxy : Canon P.top (P.baseTop h [σ x_id, σ y_id]) := hL.sum.canon _ _ hx hy
  have hKn : K.map (norm P.top) = K :=
    (List.map_congr_left fun a ha => canon_norm_eq (hK a ha)).trans (List.map_id _)
  simp only [argPut_map, hKn, norm_func, canon_norm_eq hx, canon_norm_eq hy, List.map_cons,
    List.map_nil]
  rw [hh, hg, hg, hg, hop']
  set A := P.baseTop g (argPut i (σ x_id) K)
  set B := P.baseTop g (argPut i (σ y_id) K)
  have hcu : Canon P.top (.func u []) := canon_func.mpr ⟨by simp, hu⟩
  have hsum_unit : ∀ c, Canon P.top c → (Merge.linear P.baseTop u g n i h one).sum f u c
      (.func u []) = c := fun c hc => sum_unit hop' hM hc
  have hxflat_atom : ∀ c, CanonAtom P.top f u c → ∀ w ∈ xflat f u c, CanonAtom P.top f u w :=
    fun c hc w hw => by rw [ACU.xflat_atom hc.2] at hw; rw [List.mem_singleton.mp hw]; exact hc
  have hxflat_unit : ∀ w ∈ xflat f u (.func u [] : GTerm TSig), CanonAtom P.top f u w := by
    simp [ACU.xflat_unit]
  obtain ⟨hA0, hA1⟩ := hB K (σ x_id) hK hKl hx
  obtain ⟨hB0, hB1⟩ := hB K (σ y_id) hK hKl hy
  by_cases hAu : A = .func u []
  · have hxe := hA0 hAu
    rw [hAu, hxe, hL.sum.unit _ hy]
    by_cases hBu : B = .func u []
    · rw [hBu, hsum_unit _ hcu]; exact hBu.symm
    · rw [sum_comm hM hxflat_unit (hxflat_atom B (hB1 hBu).1), hsum_unit _ (hB1 hBu).1.1]
  · obtain ⟨hAc, hAs⟩ := hA1 hAu
    by_cases hBu : B = .func u []
    · have hye := hB0 hBu
      rw [hBu, hye, hL.sum.comm _ _ hx hL.sum.unit_canon, hL.sum.unit _ hx, hsum_unit _ hAc.1]
    · obtain ⟨hBc, hBs⟩ := hB1 hBu
      rw [sum_pair hAc.2 hBc.2 (linear_mergeable.mpr ⟨K, _, _, hBs, hAs⟩), linear_combine hBs hAs,
        linBuild_getD, hL.sum.comm _ _ hy hx]

end Agree

end Tamalean.Metatheory.Theories.PerSymbol
