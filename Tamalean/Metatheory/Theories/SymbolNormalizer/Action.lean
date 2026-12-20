module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Ring
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Linear
public import Tamalean.Metatheory.Theories.ExpRing.RingLaws
import Tamalean.Metatheory.Theories.ExpRing.Polynomial
import Mathlib.Tactic.Ring

/-!
# An action of exponents, proved once

A table's entry `.root (.action X n over)` at `f`: the exponents' product `X.mult`, a group's or a
ring's entry of the table, acts on bases, `f(x, one) = x` and `f(f(x, y), z) = f(x, y·z)`, with
the absorbing base `n`, `f(n, x) = n`, and at a ring's zero `f(x, zero) = n`; with `over`, an AC
symbol with the unit `n`, it distributes, `f(over(x, y), z) = over(f(x, z), f(y, z))`
(`actionTop`, `actionEquations`).  `ExpsLaws` is what it needs of the product, which a group
(`expsLaws_group`) and a ring (`expsLaws_ring`) have.

* **Normal forms**: a normal `f`-node has a normal base, not `n` nor an `f`-node (with `over`, an
  atom of `over`), and a normal exponent, neither `one` nor zero (`canon_act_iff`).  The layer at
  one base (`tw`) keeps such a base and the base's key at `over`'s merge (`key_tw`); the action
  returns normal forms (`canon_actionTop`).
* **Its laws** (`rootLaws_action`): it equals its application, returns normal forms, and brings in
  no layer atom.
* **Agreement**: both sides of each of its equations have one normal form (`agree_action`); at a
  linear merge of `over` in `f`'s exponent over the ring's sum, the merge has its laws
  (`linearLaws_action`) and the merge's equation agrees (`actionTop_linear`).

What it cannot express: an action without an absorbing base; a product of exponents with a merge
(a group's) or of another kind; distributing over a symbol that is not AC with the unit `n`, or
whose merge is not the linear one in `f`'s exponent over the ring's sum; an action at a position
other than the second argument of a binary symbol; rules at the same root besides the action's.
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Metatheory.Theories.SymbolNormalizer

open Tamalean.Engine.Normalization Tamalean.Metatheory.Normalization
open Tamalean.Engine.Sorted Tamalean.Metatheory.Sorted
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHGroup (gflat gmul)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly RingOps)
open GTermPattern (x y z)

variable {TSig : GTermSignature} {P : SymbolNormalizer TSig} {E : Equations TSig}

private theorem sizeOf_lt_of_mem {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (h : a ∈ args) : sizeOf a < sizeOf (GTerm.func f args) := by
  have := List.sizeOf_lt_of_mem h
  simp only [GTerm.func.sizeOf_spec]
  omega

private theorem sizeOf_le_of_subterm {u t : GTerm TSig} (h : u.IsSubterm t) :
    sizeOf u ≤ sizeOf t := by
  induction h with
  | refl => exact Nat.le_refl _
  | func hb _ ih =>
      have := List.sizeOf_lt_of_mem hb
      simp only [GTerm.func.sizeOf_spec]
      omega

private theorem filterMap_eq_map {α β : Type} {φ : α → Option β} {ψ : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, φ a = some (ψ a)) → l.filterMap φ = l.map ψ
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, h a (by simp), List.map_cons,
        filterMap_eq_map fun b hb => h b (by simp [hb])]

private theorem filterMap_eq_nil {α β : Type} {φ : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, φ a = none) → l.filterMap φ = []
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, h a (by simp), filterMap_eq_nil fun b hb => h b (by simp [hb])]

private theorem filterMap_cons_toList {α β : Type} (φ : α → Option β) (a : α) (l : List α) :
    (a :: l).filterMap φ = (φ a).toList ++ l.filterMap φ := by
  rw [List.filterMap_cons]; cases φ a <;> rfl

/-! ## What the action needs of its exponents -/

variable (P E) in
/-- **What an action needs of its exponents' product**, on normal forms: the table computes it,
it is normal, associative with the unit `one`, zero only at a zero factor, equals its application
and brings in no layer atom. -/
structure ExpsLaws (X : Exponents TSig) : Prop where
  top_mul : ∀ a b, P.top X.mult [a, b] = X.mul a b
  top_one : P.top X.one [] = .func X.one []
  one_layer : layer P X.one = true
  mult_layer : layer P X.mult = true
  canon : ∀ a b, Canon P.top a → Canon P.top b → Canon P.top (X.mul a b)
  one_left : ∀ a, Canon P.top a → X.mul (.func X.one []) a = a
  one_right : ∀ a, Canon P.top a → X.mul a (.func X.one []) = a
  assoc : ∀ a b c, Canon P.top a → Canon P.top b → Canon P.top c →
    X.mul (X.mul a b) c = X.mul a (X.mul b c)
  comm : ∀ a b, Canon P.top a → Canon P.top b → X.mul a b = X.mul b a
  one_ne_zero : X.isZero (.func X.one []) = false
  zero_top : ∀ zr, X.isZero (.func zr []) = true → P.top zr [] = .func zr []
  zero : ∀ a b, Canon P.top a → Canon P.top b →
    (X.isZero (X.mul a b) = true ↔ X.isZero a = true ∨ X.isZero b = true)
  equal : ∀ a b, EquationalEq E (.func X.mult [a, b]) (X.mul a b)
  layer : ∀ a b v, v ∈ layerAtoms (layer P) (X.mul a b) →
    v ∈ layerAtoms (layer P) a ∨ v ∈ layerAtoms (layer P) b

/-- **An abelian group's product has what an action needs.** -/
theorem expsLaws_group {m i o : TSig.FunSym} (hm : P.lookup m = some (.group i o none))
    (hi : P.lookup i = some (.inverse m o)) (ho : P.lookup o = some .kept)
    (hG : DHGroup.HasGroup E m i o) : ExpsLaws P E (.group m i o) where
  top_mul := top_group hm
  top_one := top_kept ho []
  one_layer := layer_of_lookup ho
  mult_layer := layer_of_lookup hm
  canon _ _ ha hb := canon_gmul (top_group hm) (top_inverse hi hm) (top_kept ho []) ha hb
  one_left _ ha := gmul_one_left_of_canon (top_group hm) (top_inverse hi hm) ha
  one_right _ ha := gmul_one_right_of_canon (top_group hm) (top_inverse hi hm) ha
  assoc a b c _ _ _ := DHGroup.gmul_assoc a b c
  comm a b _ _ := DHGroup.gmul_comm a b
  one_ne_zero := rfl
  zero_top _ h := by cases h
  zero _ _ _ _ := by simp [Exponents.isZero]
  equal a b := DHGroup.eq_gmul hG a b
  layer _ _ _ h := layerAtoms_gmul (layer_of_lookup hm) (layer_of_lookup hi) (layer_of_lookup ho) h

section RingExps

variable {a n z m o : TSig.FunSym} {hd : [a, n, z, m, o].Nodup}
  {har : [a, n, z, m, o].map TSig.funArity = [2, 1, 0, 2, 0]}

theorem ring_mul_eq (x' y' : GTerm TSig) :
    (Exponents.ring a n z m o).mul x' y' = rmul (ringSyms hd har) x' y' := rfl

/-- **A commutative ring's product has what an action needs**: integer polynomials have no zero
divisors. -/
theorem expsLaws_ring (hm : P.lookup m = some (.ring a n z o))
    (hR : RingOps (ringSyms hd har) P.top) (hE : Engine.Theories.ExpRing.eqs (ringSyms hd har) ⊆ E)
    (ha : P.lookup a = some (.group n z none)) (hn : P.lookup n = some (.inverse a z))
    (hz : P.lookup z = some .kept) (ho : P.lookup o = some .kept) :
    ExpsLaws P E (.ring a n z m o) where
  top_mul x' y' := hR.mult x' y'
  top_one := top_kept ho []
  one_layer := layer_of_lookup ho
  mult_layer := layer_of_lookup hm
  canon x' y' hx hy := by
    have := canon_ring hR hx hy (f := m)
    rwa [hR.mult] at this
  one_left x' hx := ExpRing.rmul_one_left (S := ringSyms hd har) (ExpRing.isPoly_of_canon hR hx)
  one_right x' hx := ExpRing.rmul_one_right (S := ringSyms hd har) (ExpRing.isPoly_of_canon hR hx)
  assoc x' y' z' hx hy hz := ExpRing.rmul_assoc (S := ringSyms hd har)
    (ExpRing.isPoly_of_canon hR hx) (ExpRing.isPoly_of_canon hR hy) (ExpRing.isPoly_of_canon hR hz)
  comm x' y' hx hy := ExpRing.rmul_comm (S := ringSyms hd har) (ExpRing.isPoly_of_canon hR hx)
    (ExpRing.isPoly_of_canon hR hy)
  one_ne_zero := by
    have : o ≠ z := fun h => by
      have := hd; simp [h] at this
    simp [Exponents.isZero, Exponents.one, this]
  zero_top zr h := by
    obtain rfl : zr = z := by simpa [Exponents.isZero] using h
    exact top_kept hz []
  zero x' y' hx hy := by
    have px := ExpRing.isPoly_of_canon hR hx
    have py := ExpRing.isPoly_of_canon hR hy
    simp only [Exponents.isZero, decide_eq_true_eq]
    constructor
    · exact ExpRing.rmul_eq_zero (S := ringSyms hd har) px py
    · rintro (rfl | rfl)
      · exact ExpRing.rmul_zero_left (S := ringSyms hd har) py
      · exact ExpRing.rmul_zero_right (S := ringSyms hd har) px
  equal x' y' := by
    have := eq_ring hm hE x' y'
    rwa [hR.mult] at this
  layer x' y' v h := by
    rw [ring_mul_eq (hd := hd) (har := har), ← hR.mult] at h
    have hl : ∀ {g k}, P.lookup g = some k → layer P g = true := layer_of_lookup
    exact layerAtoms_ring hm (hl ha) (hl hn) (hl hz) (hl hm) (hl ho) h

/-- The ring's product distributes over its sum, on normal forms. -/
theorem ring_dist (hR : RingOps (ringSyms hd har) P.top) {x' y' w : GTerm TSig}
    (hx : Canon P.top x') (hy : Canon P.top y') (hw : Canon P.top w) :
    gmul a n z ((Exponents.ring a n z m o).mul x' w) ((Exponents.ring a n z m o).mul y' w) =
      (Exponents.ring a n z m o).mul (gmul a n z x' y') w := by
  have px := ExpRing.isPoly_of_canon hR hx
  have py := ExpRing.isPoly_of_canon hR hy
  have pw := ExpRing.isPoly_of_canon hR hw
  let S := ringSyms hd har
  show gmul S.add S.neg S.zero (rmul S x' w) (rmul S y' w) =
    rmul S (gmul S.add S.neg S.zero x' y') w
  refine ExpRing.den_injective
    (ExpRing.isPoly_gmul (ExpRing.isPoly_rmul px pw) (ExpRing.isPoly_rmul py pw))
    (ExpRing.isPoly_rmul (ExpRing.isPoly_gmul px py) pw) ?_
  rw [ExpRing.den_gmul, ExpRing.den_rmul px pw, ExpRing.den_rmul py pw,
    ExpRing.den_rmul (ExpRing.isPoly_gmul px py) pw, ExpRing.den_gmul]
  ring

end RingExps

/-! ## The action, term by term -/

section Terms

variable {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}

/-- The exponent layer at one base. -/
abbrev tw (X : Exponents TSig) (n f : TSig.FunSym) (c e : GTerm TSig) : GTerm TSig :=
  expTop f X.one n X.mul c e

theorem tw_one (c : GTerm TSig) : tw X n f c (.func X.one []) = c := expTop_one c

theorem tw_neutral {e : GTerm TSig} (he : e ≠ .func X.one []) :
    tw X n f (.func n []) e = .func n [] := expTop_neutral he

theorem tw_exp {b' e' e : GTerm TSig} (he : e ≠ .func X.one []) :
    tw X n f (.func f [b', e']) e =
      if X.mul e' e = .func X.one [] then b' else .func f [b', X.mul e' e] := expTop_exp he

theorem tw_other {b e : GTerm TSig} (he : e ≠ .func X.one []) (hb : b ≠ .func n [])
    (hna : ¬ Spine.IsApp f b) : tw X n f b e = .func f [b, e] := expTop_other he hb hna

/-- **A base** of a normal `f`-node: not `n`, and with `over`, an atom of `over`. -/
def IsBase (n : TSig.FunSym) : Option TSig.FunSym → GTerm TSig → Prop
  | none, b => b ≠ .func n []
  | some g, b => ACU.IsAtom g n b

theorem IsBase.ne {b : GTerm TSig} (h : IsBase n over b) : b ≠ .func n [] := by
  cases over with
  | none => exact h
  | some g => exact h.2

theorem actionTop_zero {b e : GTerm TSig} (h : X.isZero e = true) :
    actionTop X n over f b e = .func n [] := by
  simp [actionTop, h]

theorem actionTop_none {b e : GTerm TSig} (h : X.isZero e = false) :
    actionTop X n none f b e = tw X n f b e := by
  simp [actionTop, h]

theorem actionTop_some {g : TSig.FunSym} {b e : GTerm TSig} (h : X.isZero e = false) :
    actionTop X n (some g) f b e =
      encode g n (insertAll ((xflat g n b).map fun c => tw X n f c e) []) := by
  simp [actionTop, h]

/-- At a base, the action is the layer. -/
theorem actionTop_base {b e : GTerm TSig} (h : X.isZero e = false) (hb : IsBase n over b) :
    actionTop X n over f b e = tw X n f b e := by
  cases over with
  | none => exact actionTop_none h
  | some g =>
      rw [actionTop_some h, ACU.xflat_atom hb, List.map_singleton,
        insertAll_of_sorted (by simp [Sorted])]
      rfl

/-- A comb of two atoms or more is an application of its symbol. -/
theorem encode_isApp {g : TSig.FunSym} {c d : GTerm TSig} (ds : List (GTerm TSig)) :
    Spine.IsApp g (encode g n (c :: d :: ds)) := by
  obtain ⟨l, a, hl⟩ : ∃ l a, d :: ds = l ++ [a] :=
    ⟨(d :: ds).dropLast, (d :: ds).getLast (by simp), (List.dropLast_append_getLast _).symm⟩
  show Spine.IsApp g (Spine.rebuild g c (d :: ds))
  rw [hl, Spine.rebuild_append_one]
  exact ⟨_, _, rfl⟩

theorem linSplit_app {o : Option TSig.FunSym} (b p : GTerm TSig) :
    linSplit f 2 1 o (.func f [b, p]) = some ([b], p) := by
  simp [linSplit, gSplit, argSplit]

theorem linSplit_other {o : TSig.FunSym} {t : GTerm TSig} (h : ¬ Spine.IsApp f t) :
    linSplit f 2 1 (some o) t = some ([t], .func o []) := by
  have : gSplit f 2 1 t = none := by
    match t with
    | .fresh _ | .const _ => rfl
    | .func g args =>
        unfold gSplit
        split_ifs with hg
        · obtain ⟨rfl, hl⟩ := hg
          match args, hl with
          | [a, b], _ => exact absurd ⟨a, b, rfl⟩ h
        · rfl
  simp [linSplit, this]

variable (hf : P.lookup f = some (.root (.action X n over)))
include hf

theorem top_action (b e : GTerm TSig) : P.top f [b, e] = actionTop X n over f b e := by
  rw [top_root hf]; rfl

theorem top_action_of_length {args : List (GTerm TSig)} (hl : args.length ≠ 2) :
    P.top f args = .func f args := by
  rw [top_root hf]
  match args, hl with
  | [], _ | [_], _ | _ :: _ :: _ :: _, _ => rfl

/-- **A normal `f`-node** has a normal base, neither `n` nor an `f`-node (with `over`, an atom
of `over`), and a normal exponent, neither `one` nor zero. -/
theorem canon_act_iff (hfg : ∀ g, over = some g → g ≠ f) {b e : GTerm TSig} :
    Canon P.top (.func f [b, e]) ↔ Canon P.top b ∧ Canon P.top e ∧ X.isZero e = false ∧
      e ≠ .func X.one [] ∧ IsBase n over b ∧ ¬ Spine.IsApp f b := by
  rw [canon_func, top_action hf]
  constructor
  · rintro ⟨hargs, hfix⟩
    have hb := hargs b (by simp)
    have he := hargs e (by simp)
    have hz : X.isZero e = false := by
      cases hz : X.isZero e
      · rfl
      · rw [actionTop_zero hz] at hfix; simp at hfix
    -- the layer at a subterm `c` of `b` is `f(b, e)` only at `c = b`, a plain base
    have key : ∀ c, sizeOf c ≤ sizeOf b → tw X n f c e = .func f [b, e] →
        c = b ∧ e ≠ .func X.one [] ∧ c ≠ .func n [] ∧ ¬ Spine.IsApp f c := by
      intro c hc h
      have hlt := sizeOf_lt_of_mem (f := f) (a := b) (args := [b, e]) (by simp)
      have he1 : e ≠ .func X.one [] := by
        rintro rfl; rw [tw_one] at h; rw [h] at hc; omega
      have hcn : c ≠ .func n [] := by
        rintro rfl; rw [tw_neutral he1] at h; simp at h
      have hca : ¬ Spine.IsApp f c := by
        rintro ⟨b', e', rfl⟩
        have h1 := sizeOf_lt_of_mem (f := f) (a := b') (args := [b', e']) (by simp)
        rw [tw_exp he1] at h
        split at h
        · have := congrArg sizeOf h; omega
        · simp only [GTerm.func.injEq, List.cons.injEq] at h
          have := congrArg sizeOf h.2.1; omega
      rw [tw_other he1 hcn hca] at h
      simp only [GTerm.func.injEq, List.cons.injEq] at h
      exact ⟨h.2.1, he1, hcn, hca⟩
    cases over with
    | none =>
        rw [actionTop_none hz] at hfix
        obtain ⟨-, he1, hbn, hba⟩ := key b (Nat.le_refl _) hfix
        exact ⟨hb, he, hz, he1, hbn, hba⟩
    | some g =>
        rw [actionTop_some hz] at hfix
        have hp := perm_insertAll_nil ((xflat g n b).map fun c => tw X n f c e)
        match hL : insertAll ((xflat g n b).map fun c => tw X n f c e) [], hp, hfix with
        | [], _, hfix => simp [encode, Engine.Theories.Xor.zeroT] at hfix
        | c' :: d :: ds, _, hfix =>
            obtain ⟨_, _, h⟩ := encode_isApp (g := g) (n := n) (c := c') (d := d) ds
            rw [h] at hfix
            exact absurd (GTerm.func.inj hfix).1 (hfg g rfl)
        | [c'], hp, hfix =>
            have hlen := hp.length_eq
            simp only [List.length_map, List.length_singleton] at hlen
            obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen.symm
            rw [hc, List.map_singleton] at hp
            have hcc : tw X n f c e = c' := (List.singleton_perm_singleton.mp hp.symm)
            have hmem : c ∈ xflat g n b := by rw [hc]; simp
            have hsize := sizeOf_le_of_subterm (ACU.isSubterm_of_mem_xflat hmem)
            have hcfix : tw X n f c e = .func f [b, e] := by rw [hcc]; exact hfix
            obtain ⟨rfl, he1, -, hca⟩ := key c hsize hcfix
            exact ⟨hb, he, hz, he1, ACU.isAtom_of_mem_xflat hmem, hca⟩
  · rintro ⟨hb, he, hz, he1, hbase, hba⟩
    refine ⟨fun a ha => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hb
      · exact he
    · rw [actionTop_base hz hbase]
      exact tw_other he1 hbase.ne hba

end Terms

/-! ## Normal forms -/

section Canonical

variable {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
  (hf : P.lookup f = some (.root (.action X n over))) (hX : ExpsLaws P E X)
  (hn : P.lookup n = some .kept) (hfg : ∀ g, over = some g → g ≠ f)
include hf hX hn hfg

/-- **The layer at a normal base is normal**, with `over` a base again. -/
theorem canon_tw {c e : GTerm TSig} (hc : Canon P.top c) (he : Canon P.top e)
    (hz : X.isZero e = false) (hcb : over ≠ none → IsBase n over c) :
    Canon P.top (tw X n f c e) ∧ (over ≠ none → IsBase n over (tw X n f c e)) := by
  have hbase : ∀ {a b : GTerm TSig}, IsBase n over (.func f [a, b]) := by
    intro a b
    cases over with
    | none => exact fun h => by simp at h
    | some g =>
        refine ACU.isAtom_func (fun h => hfg g rfl h.1.symm) (fun h => by simp at h)
  by_cases he1 : e = .func X.one []
  · subst he1; rw [tw_one]; exact ⟨hc, hcb⟩
  by_cases hcn : c = .func n []
  · subst hcn
    refine ⟨by rw [tw_neutral he1]; exact canon_kept hn (by simp), fun h => ?_⟩
    exact absurd (hcb h).ne (by simp)
  by_cases hca : Spine.IsApp f c
  · obtain ⟨b', e', rfl⟩ := hca
    obtain ⟨hb', he', hz', -, hbb, hba⟩ := (canon_act_iff hf hfg).mp hc
    rw [tw_exp he1]
    split
    · exact ⟨hb', fun _ => hbb⟩
    · rename_i hm
      have hmz : X.isZero (X.mul e' e) = false := by
        cases h : X.isZero (X.mul e' e)
        · rfl
        · rcases (hX.zero e' e he' he).mp h with h' | h'
          · rw [hz'] at h'; cases h'
          · rw [hz] at h'; cases h'
      exact ⟨(canon_act_iff hf hfg).mpr ⟨hb', hX.canon _ _ he' he, hmz, hm, hbb, hba⟩,
        fun _ => hbase⟩
  · rw [tw_other he1 hcn hca]
    refine ⟨(canon_act_iff hf hfg).mpr ⟨hc, he, hz, he1, ?_, hca⟩, fun _ => hbase⟩
    cases over with
    | none => exact hcn
    | some g => exact hcb (by simp)

omit hX hn in
/-- **The layer keeps a base's key** at `over`'s merge, none or linear in `f`'s exponent. -/
theorem key_tw {m : Option (MergeForm TSig)} {h : TSig.FunSym}
    (hm : m = none ∨ m = some (.linear f 2 1 h (some X.one))) {c e : GTerm TSig}
    (hc : Canon P.top c) (hcn : c ≠ .func n []) :
    (acMerge P n m).key (tw X n f c e) = (acMerge P n m).key c := by
  rcases hm with rfl | rfl
  · rfl
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge, Merge.linear]
  by_cases he1 : e = .func X.one []
  · subst he1; rw [tw_one]
  by_cases hca : Spine.IsApp f c
  · obtain ⟨b', e', rfl⟩ := hca
    obtain ⟨-, -, -, -, -, hba⟩ := (canon_act_iff hf hfg).mp hc
    rw [tw_exp he1, linSplit_app]
    split
    · rw [linSplit_other hba]; rfl
    · rw [linSplit_app]; rfl
  · rw [tw_other he1 hcn hca, linSplit_app, linSplit_other hca]; rfl

end Canonical

/-! ## The action's laws -/

variable (P f) in
/-- **What the action needs of `over`**: an AC entry with the unit `n`, without a merge or with the
linear merge in `f`'s exponent, `f(x, y)` with the key `x`, an atom `t` of another shape standing
for `f(t, one)`. -/
def OverEntry (X : Exponents TSig) (n g : TSig.FunSym) (m : Option (MergeForm TSig)) : Prop :=
  P.lookup g = some (.ac n m) ∧ (m = none ∨ ∃ h, m = some (.linear f 2 1 h (some X.one)))

variable (E) in
/-- The action's equations, at every instance. -/
structure ActionEqs (X : Exponents TSig) (n f : TSig.FunSym) (over : Option TSig.FunSym) :
    Prop where
  one : ∀ t, EquationalEq E (.func f [t, .func X.one []]) t
  neutral : ∀ t, EquationalEq E (.func f [.func n [], t]) (.func n [])
  tower : ∀ a b c, EquationalEq E (.func f [.func f [a, b], c]) (.func f [a, .func X.mult [b, c]])
  zero : ∀ t e, X.isZero e = true → EquationalEq E (.func f [t, e]) (.func n [])
  dist : ∀ g, over = some g → ∀ a b c,
    EquationalEq E (.func f [.func g [a, b], c]) (.func g [.func f [a, c], .func f [b, c]])

/-- The values `a`, `b`, `c` of `x`, `y`, `z`. -/
def val3 (a b c : GTerm TSig) : TermValuation TSig :=
  fun v => if v.val = 0 then a else if v.val = 1 then b else c

/-- **The action's equations hold at every instance**, from their memberships. -/
theorem actionEqs_of_mem {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
    (h : ∀ e ∈ actionEquations f X n over, e ∈ E) : ActionEqs E X n f over where
  one t := by
    simpa [x, val3] using EquationalEq.equation
      (h (.func f [x, .func X.one []], x) (by simp [actionEquations])) (val3 t t t)
  neutral t := by
    simpa [x, val3] using EquationalEq.equation
      (h (.func f [.func n [], x], .func n []) (by simp [actionEquations])) (val3 t t t)
  tower a b c := by
    simpa [x, y, z, val3] using EquationalEq.equation
      (h (.func f [.func f [x, y], z], .func f [x, .func X.mult [y, z]])
        (by simp [actionEquations])) (val3 a b c)
  zero t e hz := by
    match X, hz with
    | .ring _ _ zr _ _, hz =>
        obtain rfl : e = .func zr [] := by simpa [Exponents.isZero] using hz
        simpa [x, val3] using EquationalEq.equation
          (h (.func f [x, .func zr []], .func n []) (by simp [actionEquations])) (val3 t t t)
  dist g hg a b c := by
    subst hg
    simpa [x, y, z, val3] using EquationalEq.equation
      (h (.func f [.func g [x, y], z], .func g [.func f [x, z], .func f [y, z]])
        (by simp [actionEquations])) (val3 a b c)

section Laws

variable {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}

/-- An atom list's comb, exponentiated, is the comb of the atoms exponentiated. -/
theorem eq_dist_encode {g : TSig.FunSym} (hA : ActionEqs E X n f over) (hg : over = some g)
    (hG : ACU.HasACU E g n) (e : GTerm TSig) : ∀ L : List (GTerm TSig),
    EquationalEq E (.func f [encode g n L, e]) (encode g n (L.map fun c => .func f [c, e]))
  | [] => hA.neutral e
  | c :: cs =>
      ((ACU.congr2 f (ACU.eq_encode_cons hG c cs) (.refl e)).trans (hA.dist g hg _ _ _)).trans
        ((ACU.congr2 g (.refl _) (eq_dist_encode hA hg hG e cs)).trans
          (ACU.eq_encode_cons hG _ _).symm)

/-- Combs of pointwise equal lists are equal. -/
theorem eq_encode_pointwise {g : TSig.FunSym} (hG : ACU.HasACU E g n) :
    ∀ {L L' : List (GTerm TSig)}, List.Forall₂ (EquationalEq E) L L' →
      EquationalEq E (encode g n L) (encode g n L')
  | [], [], _ => .refl _
  | c :: cs, c' :: cs', .cons hc hcs =>
      ((ACU.eq_encode_cons hG c cs).trans (ACU.congr2 g hc (eq_encode_pointwise hG hcs))).trans
        (ACU.eq_encode_cons hG c' cs').symm

/-- **The action equals its application**, by its equations. -/
theorem eq_actionTop (hA : ActionEqs E X n f over) (hX : ExpsLaws P E X)
    (hG : ∀ g, over = some g → ACU.HasACU E g n) (b e : GTerm TSig) :
    EquationalEq E (.func f [b, e]) (actionTop X n over f b e) := by
  have htw : ∀ c, EquationalEq E (.func f [c, e]) (tw X n f c e) := fun c =>
    DHMonoid.expTop_stays_equal hA.one hA.neutral hA.tower hX.equal c e
  cases hz : X.isZero e
  · cases over with
    | none => rw [actionTop_none hz]; exact htw b
    | some g =>
        rw [actionTop_some hz]
        have hG := hG g rfl
        refine (ACU.congr2 f (ACU.eq_encode_xflat hG b) (.refl e)).trans
          ((eq_dist_encode hA rfl hG e _).trans ((eq_encode_pointwise hG ?_).trans
            (ACU.eq_encode_perm hG (perm_insertAll_nil _).symm)))
        rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
        exact List.forall₂_same.mpr fun c _ => htw c
  · rw [actionTop_zero hz]; exact hA.zero b e hz

/-- The layer brings in no layer atom. -/
theorem layerAtoms_tw (hX : ExpsLaws P E X) (hfL : layer P f = true) (hnL : layer P n = true)
    {c e v : GTerm TSig} (h : v ∈ layerAtoms (layer P) (tw X n f c e)) :
    v ∈ layerAtoms (layer P) c ∨ v ∈ layerAtoms (layer P) e := by
  by_cases he1 : e = .func X.one []
  · subst he1; rw [tw_one] at h; exact Or.inl h
  by_cases hcn : c = .func n []
  · subst hcn; rw [tw_neutral he1, layerAtoms_func_in hnL] at h; simp at h
  by_cases hca : Spine.IsApp f c
  · obtain ⟨b', e', rfl⟩ := hca
    have hlift : ∀ w, (w ∈ layerAtoms (layer P) b' ∨ w ∈ layerAtoms (layer P) e') →
        w ∈ layerAtoms (layer P) (.func f [b', e']) := by
      intro w hw
      refine (mem_layerAtoms_func_in hfL).mpr ?_
      rcases hw with hw | hw
      · exact ⟨b', by simp, hw⟩
      · exact ⟨e', by simp, hw⟩
    rw [tw_exp he1] at h
    split at h
    · exact Or.inl (hlift v (Or.inl h))
    · obtain ⟨w, hw, hv⟩ := (mem_layerAtoms_func_in hfL).mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Or.inl (hlift v (Or.inl hv))
      · rcases hX.layer _ _ _ hv with h' | h'
        · exact Or.inl (hlift v (Or.inr h'))
        · exact Or.inr h'
  · rw [tw_other he1 hcn hca] at h
    obtain ⟨w, hw, hv⟩ := (mem_layerAtoms_func_in hfL).mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv

/-- **The action brings in no layer atom.** -/
theorem layerAtoms_actionTop (hX : ExpsLaws P E X) (hfL : layer P f = true)
    (hnL : layer P n = true) (hgL : ∀ g, over = some g → layer P g = true) {b e v : GTerm TSig}
    (h : v ∈ layerAtoms (layer P) (actionTop X n over f b e)) :
    v ∈ layerAtoms (layer P) b ∨ v ∈ layerAtoms (layer P) e := by
  cases hz : X.isZero e
  · cases over with
    | none => rw [actionTop_none hz] at h; exact layerAtoms_tw hX hfL hnL h
    | some g =>
        rw [actionTop_some hz] at h
        obtain ⟨w, hw, hv⟩ := layerAtoms_encode (hgL g rfl) hnL _ v h
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_insertAll.mp hw |>.resolve_right (by simp))
        rcases layerAtoms_tw hX hfL hnL hv with h' | h'
        · exact Or.inl (layerAtoms_of_mem_xflat (hgL g rfl) b hc h')
        · exact Or.inr h'
  · rw [actionTop_zero hz, layerAtoms_func_in hnL] at h; simp at h

variable (hf : P.lookup f = some (.root (.action X n over))) (hX : ExpsLaws P E X)
  (hn : P.lookup n = some .kept)
  (hover : ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
    MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n))
include hf hX hn hover

/-- **The action returns normal forms** on normal arguments. -/
theorem canon_actionTop {b e : GTerm TSig} (hb : Canon P.top b) (he : Canon P.top e) :
    Canon P.top (actionTop X n over f b e) := by
  have hfg : ∀ g, over = some g → g ≠ f := by
    intro g hg hgf
    obtain ⟨m, ⟨hg', -⟩, -⟩ := hover g hg
    rw [hgf, hf] at hg'; cases hg'
  cases hz : X.isZero e
  · cases over with
    | none =>
        rw [actionTop_none hz]
        exact (canon_tw hf hX hn hfg hb he hz (fun h => absurd rfl h)).1
    | some g =>
        obtain ⟨m, ⟨hg, hm⟩, hM⟩ := hover g rfl
        rw [actionTop_some hz]
        have hcx := canon_xflat (top_ac hg) hM b hb
        have hat : ∀ c ∈ xflat g n b, Canon P.top (tw X n f c e) ∧
            ACU.IsAtom g n (tw X n f c e) := fun c hc => by
          have h := canon_tw hf hX hn hfg (hcx.2.1 c hc) he hz
            (fun _ => ACU.isAtom_of_mem_xflat hc)
          exact ⟨h.1, h.2 (by simp)⟩
        refine canon_encode (top_ac hg) (top_kept hn []) (insertAll_sorted _ sorted_nil)
          (fun v hv => ?_) (noMerge_perm (perm_insertAll_nil _).symm ?_)
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_insertAll.mp hv |>.resolve_right (by simp))
          exact hat c hc
        · have hkey : ∀ c ∈ xflat g n b,
              (acMerge P n m).key (tw X n f c e) = (acMerge P n m).key c := fun c hc => by
            rcases hm with rfl | ⟨h, rfl⟩
            · exact key_tw hf hfg (h := g) (Or.inl rfl) (hcx.2.1 c hc)
                (ACU.isAtom_of_mem_xflat hc).2
            · exact key_tw hf hfg (Or.inr rfl) (hcx.2.1 c hc) (ACU.isAtom_of_mem_xflat hc).2
          refine List.pairwise_map.mpr (hcx.2.2.imp_of_mem fun ha hb' hab hm' => hab ?_)
          obtain ⟨k, h1, h2⟩ := hm'
          exact ⟨k, (hkey _ ha).symm.trans h1, (hkey _ hb').symm.trans h2⟩
  · rw [actionTop_zero hz]; exact canon_kept hn (by simp)

/-- **The action's laws as a rule at the root**: it equals its application, returns normal forms
on normal arguments, and brings in no layer atom. -/
theorem rootLaws_action (hA : ActionEqs E X n f over) (hG : ∀ g, over = some g → ACU.HasACU E g n) :
    RootLaws P E f ((RootForm.action X n over).rewrite f) where
  equal args t h := by
    match args, h with
    | [b, e], h => cases h; exact eq_actionTop hA hX hG b e
  normal args t hargs h := by
    match args, h with
    | [b, e], h =>
        cases h
        exact canon_actionTop hf hX hn hover (hargs b (by simp)) (hargs e (by simp))
  layer args t h v hv := by
    match args, h with
    | [b, e], h =>
        cases h
        have hgL : ∀ g, over = some g → layer P g = true := fun g hg => by
          obtain ⟨m, ⟨hg', -⟩, -⟩ := hover g hg
          exact layer_of_lookup hg'
        rcases layerAtoms_actionTop hX (layer_of_lookup hf) (layer_of_lookup hn) hgL hv with h' | h'
        · exact ⟨b, by simp, h'⟩
        · exact ⟨e, by simp, h'⟩

end Laws

/-! ## Both sides of the action's equations have one normal form -/

section Agree

variable {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
  (hf : P.lookup f = some (.root (.action X n over))) (hX : ExpsLaws P E X)
  (hn : P.lookup n = some .kept)
  (hover : ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
    MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n))
include hf hX hn hover

omit hX hn in
theorem over_ne : ∀ g, over = some g → g ≠ f := by
  intro g hg hgf
  obtain ⟨m, ⟨hg', -⟩, -⟩ := hover g hg
  rw [hgf, hf] at hg'; cases hg'

omit hX in
/-- The atoms of a normal term at `over`: sorted, normal bases, none two of one key. -/
theorem over_xflat {g : TSig.FunSym} (hg : over = some g) {b : GTerm TSig} (hb : Canon P.top b) :
    ∃ m, OverEntry P f X n g m ∧ Sorted (xflat g n b) ∧ (∀ c ∈ xflat g n b, Canon P.top c) ∧
      NoMerge (acMerge P n m) (xflat g n b) ∧ encode g n (xflat g n b) = b := by
  obtain ⟨m, ⟨hg', hm⟩, hM⟩ := hover g hg
  exact ⟨m, ⟨hg', hm⟩, (canon_xflat (top_ac hg') hM b hb).1, (canon_xflat (top_ac hg') hM b hb).2.1,
    (canon_xflat (top_ac hg') hM b hb).2.2, encode_xflat (top_ac hg') hM b hb⟩

/-- `f(x, one) = x`, on normal forms. -/
theorem actionTop_one {b : GTerm TSig} (hb : Canon P.top b) :
    actionTop X n over f b (.func X.one []) = b := by
  cases over with
  | none => rw [actionTop_none hX.one_ne_zero, tw_one]
  | some g =>
      obtain ⟨m, -, hs, -, -, henc⟩ := over_xflat hf hn hover rfl hb
      rw [actionTop_some hX.one_ne_zero]
      simp only [tw_one, List.map_id', insertAll_of_sorted hs, henc]

omit hX in
/-- `f(n, x) = n`. -/
theorem actionTop_neutral (e : GTerm TSig) :
    actionTop X n over f (.func n []) e = .func n [] := by
  cases hz : X.isZero e
  · cases over with
    | none =>
        rw [actionTop_none hz]
        by_cases he1 : e = .func X.one []
        · rw [he1, tw_one]
        · exact tw_neutral he1
    | some g => rw [actionTop_some hz, ACU.xflat_unit]; rfl
  · exact actionTop_zero hz

/-- The tower law at a normal base, of the layer. -/
theorem tw_tower {c y z : GTerm TSig} (hc : Canon P.top c) (hy : Canon P.top y)
    (hz : Canon P.top z) : tw X n f (tw X n f c y) z = tw X n f c (X.mul y z) :=
  DHMonoid.expTop_tower (Canon P.top) hX.one_left hX.one_right hX.assoc hy hz
    fun X' E' hc' => by
      subst hc'
      obtain ⟨-, hE, -, hE1, hb, hba⟩ := (canon_act_iff hf (over_ne hf hover)).mp hc
      exact ⟨hE, hE1, hb.ne, hba⟩

/-- **`f(f(x, y), z) = f(x, y·z)`**, on normal forms. -/
theorem actionTop_tower {b y z : GTerm TSig} (hb : Canon P.top b) (hy : Canon P.top y)
    (hz : Canon P.top z) :
    actionTop X n over f (actionTop X n over f b y) z = actionTop X n over f b (X.mul y z) := by
  cases hyz : X.isZero y
  · cases hzz : X.isZero z
    · have hm : X.isZero (X.mul y z) = false := by
        cases h : X.isZero (X.mul y z)
        · rfl
        · rcases (hX.zero y z hy hz).mp h with h' | h'
          · rw [hyz] at h'; cases h'
          · rw [hzz] at h'; cases h'
      cases over with
      | none =>
          rw [actionTop_none hyz, actionTop_none hzz, actionTop_none hm]
          exact tw_tower hf hX hn hover hb hy hz
      | some g =>
          obtain ⟨m, -, -, hcs, -, -⟩ := over_xflat hf hn hover rfl hb
          have hat : ∀ c ∈ xflat g n b, Canon P.top (tw X n f c y) ∧
              ACU.IsAtom g n (tw X n f c y) := fun c hc => by
            have h := canon_tw hf hX hn (over_ne hf hover) (hcs c hc) hy hyz
              (fun _ => ACU.isAtom_of_mem_xflat hc)
            exact ⟨h.1, h.2 (by simp)⟩
          rw [actionTop_some hyz, actionTop_some hzz, actionTop_some hm,
            ACU.xflat_encode (fun v hv => by
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp
                (mem_insertAll.mp hv |>.resolve_right (by simp))
              exact (hat c hc).2)]
          congr 1
          rw [insertAll_canon ((perm_insertAll_nil _).map _), List.map_map]
          congr 1
          exact List.map_congr_left fun c hc => tw_tower hf hX hn hover (hcs c hc) hy hz
    · rw [actionTop_zero hzz, actionTop_zero ((hX.zero y z hy hz).mpr (Or.inr hzz))]
  · rw [actionTop_zero hyz, actionTop_neutral hf hn hover,
      actionTop_zero ((hX.zero y z hy hz).mpr (Or.inl hyz))]

end Agree

/-! ## A map of atoms that respects a merge -/

section MapMerge

variable {M : Merge TSig} {op u : TSig.FunSym} {inT : TSig.FunSym → Bool} {Q : GTerm TSig → Prop}
  (hM : MergeLaws M E op u inT Q) {φ : GTerm TSig → GTerm TSig}
  (hkey : ∀ v, Q v → M.key (φ v) = M.key v)
  (hcomb : ∀ a b, Q a → Q b → Mergeable M a b → M.combine (φ a) (φ b) = (M.combine a b).map φ)
include hM hkey hcomb

omit hM hcomb in
theorem valAt_map (k : List (GTerm TSig)) {v : GTerm TSig} (hv : Q v) :
    valAt M k (φ v) = (valAt M k v).map φ := by
  unfold valAt; rw [hkey v hv]; split <;> rfl

theorem encAt_map (k : List (GTerm TSig)) :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → encAt M k (L.map φ) = (encAt M k L).map φ
  | [], _ => rfl
  | v :: vs, hL => by
      have hvs : ∀ w ∈ vs, Q w := fun w hw => hL w (by simp [hw])
      rw [List.map_cons, encAt_cons, encAt_cons, valAt_map hkey k (hL v (by simp)),
        encAt_map k hvs]
      have ho := keyVal_valAt (M := M) k (hL v (by simp))
      have hp := keyVal_encAt hM k hvs
      match hva : valAt M k v, hea : encAt M k vs with
      | none, _ => rfl
      | some a, none => rfl
      | some a, some b =>
          rw [hva] at ho; rw [hea] at hp
          exact hcomb a b (ho a rfl).2 (hp b rfl).2 ⟨k, (ho a rfl).1, (hp b rfl).1⟩

omit hM hcomb in
theorem aliens_map :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, Q v) → aliens M (L.map φ) = (aliens M L).map φ
  | [], _ => rfl
  | v :: vs, hL => by
      have hvs : ∀ w ∈ vs, Q w := fun w hw => hL w (by simp [hw])
      simp only [aliens, List.map_cons, List.filter_cons, hkey v (hL v (by simp))]
      have := aliens_map hvs
      simp only [aliens] at this
      split <;> simp [this]

/-- **A map of atoms that keeps keys and respects merges keeps what lists add up to.** -/
theorem denEq_map {L L' : List (GTerm TSig)} (hL : ∀ v ∈ L, Q v) (hL' : ∀ v ∈ L', Q v)
    (h : DenEq M L L') : DenEq M (L.map φ) (L'.map φ) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [aliens_map hkey hL, aliens_map hkey hL']; exact h.1.map φ
  · rw [encAt_map hM hkey hcomb k hL, encAt_map hM hkey hcomb k hL', h.2 k]

omit hkey hcomb in
/-- **A sum is the comb of a sorted list without two atoms of one key** that adds up to the
summands' atoms. -/
theorem sum_eq_encode {a b : GTerm TSig} {L : List (GTerm TSig)}
    (hQ : ∀ v ∈ xflat op u a ++ xflat op u b, Q v) (hs : Sorted L) (hn : NoMerge M L)
    (h : DenEq M L (xflat op u a ++ xflat op u b)) : M.sum op u a b = encode op u L := by
  rw [← encode_xflat_sum hM hQ, eq_of_denEq (sorted_xflat_sum hM hQ).1 hs
    (sorted_xflat_sum hM hQ).2 hn ((denEq_sum hM hQ).trans h.symm)]

end MapMerge

/-! ## Distributing over `over` -/

section Over

variable {X : Exponents TSig} {n f g : TSig.FunSym}
  (hf : P.lookup f = some (.root (.action X n (some g)))) (hX : ExpsLaws P E X)
  (hn : P.lookup n = some .kept) (hfg : ∀ g', some g = some g' → g' ≠ f)
include hf hX hn hfg

omit hn in
/-- A normal atom of `over`: the layer at a base and a non-zero value. -/
theorem split_atom {c : GTerm TSig} (hc : Canon P.top c) (hca : ACU.IsAtom g n c) :
    ∃ B v, linSplit f 2 1 (some X.one) c = some ([B], v) ∧ c = tw X n f B v ∧ Canon P.top B ∧
      ACU.IsAtom g n B ∧ ¬ Spine.IsApp f B ∧ Canon P.top v ∧ X.isZero v = false := by
  by_cases hcf : Spine.IsApp f c
  · obtain ⟨B, v, rfl⟩ := hcf
    obtain ⟨hB, hv, hz, hv1, hBa, hBf⟩ := (canon_act_iff hf hfg).mp hc
    exact ⟨B, v, linSplit_app B v, (tw_other hv1 hBa.2 hBf).symm, hB, hBa, hBf, hv, hz⟩
  · exact ⟨c, .func X.one [], linSplit_other hcf, (tw_one c).symm, hc, hca, hcf,
      canon_func.mpr ⟨by simp, hX.top_one⟩, hX.one_ne_zero⟩

omit hf hX hn hfg in
/-- The layer at a base splits into the base and the value. -/
theorem split_tw {B v : GTerm TSig} (hBn : B ≠ .func n []) (hBf : ¬ Spine.IsApp f B) :
    linSplit f 2 1 (some X.one) (tw X n f B v) = some ([B], v) := by
  by_cases hv1 : v = .func X.one []
  · subst hv1; rw [tw_one, linSplit_other hBf]
  · rw [tw_other hv1 hBn hBf, linSplit_app]

omit hfg in
/-- A linear merge at a base: the layer at the sum of values, none at zero. -/
theorem combine_linear {h : TSig.FunSym} {a b B B' va vb : GTerm TSig}
    (ha : linSplit f 2 1 (some X.one) a = some ([B], va))
    (hb : linSplit f 2 1 (some X.one) b = some ([B'], vb)) (hBa : ACU.IsAtom g n B)
    (hBf : ¬ Spine.IsApp f B) :
    (Merge.linear P.baseTop n f 2 1 h (some X.one)).combine a b =
      if X.isZero (P.baseTop h [va, vb]) then none
      else some (tw X n f B (P.baseTop h [va, vb])) := by
  rw [linear_combine ha hb]
  unfold linBuild
  simp only [argPut, ← top_eq_baseTop_root hf, top_action hf]
  cases hz : X.isZero (P.baseTop h [va, vb])
  · rw [actionTop_base (over := some g) hz hBa]
    have hne : tw X n f B (P.baseTop h [va, vb]) ≠ .func n [] := by
      by_cases hv1 : P.baseTop h [va, vb] = .func X.one []
      · rw [hv1, tw_one]; exact hBa.2
      · rw [tw_other hv1 hBa.2 hBf]; simp
    simp [hne]
  · simp [actionTop_zero hz]

variable (hover : ∀ g', some g = some g' → ∃ m, OverEntry P f X n g' m ∧
    MergeLaws (acMerge P n m) E g' n (layer P) (CanonAtom P.top g' n))
include hover

/-- **The layer at a non-zero exponent respects `over`'s merge**: it keeps keys, and the layer at
a merge is the merge of the layers, when the exponents' product distributes over the merge's
sum. -/
theorem mapsMerge {m : Option (MergeForm TSig)} (hm : OverEntry P f X n g m)
    (hdist : ∀ h, m = some (.linear f 2 1 h (some X.one)) → ∀ a b c, Canon P.top a →
      Canon P.top b → Canon P.top c → Canon P.top (P.baseTop h [a, b]) ∧
        P.baseTop h [X.mul a c, X.mul b c] = X.mul (P.baseTop h [a, b]) c)
    {z : GTerm TSig} (hz : Canon P.top z) (hz0 : X.isZero z = false) :
    (∀ v, CanonAtom P.top g n v → (acMerge P n m).key (tw X n f v z) = (acMerge P n m).key v) ∧
    (∀ a b, CanonAtom P.top g n a → CanonAtom P.top g n b → Mergeable (acMerge P n m) a b →
      (acMerge P n m).combine (tw X n f a z) (tw X n f b z) =
        ((acMerge P n m).combine a b).map (tw X n f · z)) := by
  obtain ⟨-, hm⟩ := hm
  refine ⟨fun v hv => ?_, fun a b ha hb hab => ?_⟩
  · rcases hm with rfl | ⟨h, rfl⟩
    · exact key_tw hf hfg (h := g) (Or.inl rfl) hv.1 hv.2.2
    · exact key_tw hf hfg (Or.inr rfl) hv.1 hv.2.2
  rcases hm with rfl | ⟨h, rfl⟩
  · obtain ⟨k, hk, -⟩ := hab; cases hk
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge] at hab ⊢
  obtain ⟨B, va, hsa, rfl, hB, hBa, hBf, hva, hza⟩ := split_atom hf hX hfg ha.1 ha.2
  obtain ⟨B', vb, hsb, rfl, hB', -, -, hvb, hzb⟩ := split_atom hf hX hfg hb.1 hb.2
  obtain ⟨k, va', vb', ha', hb'⟩ := linear_mergeable.mp hab
  rw [hsa] at ha'; rw [hsb] at hb'
  obtain rfl : B' = B := by
    have := (Prod.mk.inj (Option.some.inj ha')).1.trans (Prod.mk.inj (Option.some.inj hb')).1.symm
    exact (List.singleton_inj.mp this).symm
  have hmz : ∀ {v}, Canon P.top v → X.isZero v = false → X.isZero (X.mul v z) = false := by
    intro v hv hv0
    cases h' : X.isZero (X.mul v z)
    · rfl
    · rcases (hX.zero v z hv hz).mp h' with h'' | h''
      · rw [hv0] at h''; cases h''
      · rw [hz0] at h''; cases h''
  have hover' : ∀ g', some g = some g' → g' ≠ f := hfg
  rw [tw_tower hf hX hn hover hB hva hz, tw_tower hf hX hn hover hB hvb hz,
    combine_linear hf hX hn hsa hsb hBa hBf,
    combine_linear hf hX hn (split_tw hBa.2 hBf) (split_tw hBa.2 hBf) hBa hBf]
  obtain ⟨hsc, hd⟩ := hdist h rfl va vb z hva hvb hz
  rw [hd]
  cases hs0 : X.isZero (P.baseTop h [va, vb])
  · rw [hmz hsc hs0]
    simp only [Option.map_some, Bool.false_eq_true, ite_false]
    rw [tw_tower hf hX hn hover hB hsc hz]
  · have : X.isZero (X.mul (P.baseTop h [va, vb]) z) = true :=
      (hX.zero _ z hsc hz).mpr (Or.inl hs0)
    simp [this]

/-- The atoms of the action at a normal term: the layer at each of its atoms, sorted. -/
theorem xflat_actionTop {b z : GTerm TSig} (hb : Canon P.top b) (hz : Canon P.top z)
    (hz0 : X.isZero z = false) :
    xflat g n (actionTop X n (some g) f b z) =
      insertAll ((xflat g n b).map fun c => tw X n f c z) [] ∧
    ∀ c ∈ xflat g n b, CanonAtom P.top g n (tw X n f c z) := by
  obtain ⟨m, -, -, hcs, -, -⟩ := over_xflat hf hn hover rfl hb
  have hat : ∀ c ∈ xflat g n b, CanonAtom P.top g n (tw X n f c z) := fun c hc => by
    have h := canon_tw hf hX hn hfg (hcs c hc) hz hz0 (fun _ => ACU.isAtom_of_mem_xflat hc)
    exact ⟨h.1, h.2 (by simp)⟩
  refine ⟨?_, hat⟩
  rw [actionTop_some hz0]
  refine ACU.xflat_encode fun v hv => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_insertAll.mp hv |>.resolve_right (by simp))
  exact (hat c hc).2

/-- **`f(over(x, y), z) = over(f(x, z), f(y, z))`**, on normal forms. -/
theorem actionTop_dist {m : Option (MergeForm TSig)} (hm : OverEntry P f X n g m)
    (hM : MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n))
    (hdist : ∀ h, m = some (.linear f 2 1 h (some X.one)) → ∀ a b c, Canon P.top a →
      Canon P.top b → Canon P.top c → Canon P.top (P.baseTop h [a, b]) ∧
        P.baseTop h [X.mul a c, X.mul b c] = X.mul (P.baseTop h [a, b]) c)
    {a b z : GTerm TSig} (ha : Canon P.top a) (hb : Canon P.top b) (hz : Canon P.top z) :
    actionTop X n (some g) f ((acMerge P n m).sum g n a b) z =
      (acMerge P n m).sum g n (actionTop X n (some g) f a z) (actionTop X n (some g) f b z) := by
  have hop := top_ac hm.1
  have hu := top_kept hn []
  cases hz0 : X.isZero z
  · obtain ⟨hkey, hcomb⟩ := mapsMerge hf hX hn hfg hover hm hdist hz hz0
    have hab := canon_xflat_pair hop hM ha hb
    have hsum := canon_sum hop hu hM ha hb
    obtain ⟨hxa, hata⟩ := xflat_actionTop hf hX hn hfg hover ha hz hz0
    obtain ⟨hxb, hatb⟩ := xflat_actionTop hf hX hn hfg hover hb hz hz0
    obtain ⟨-, hats⟩ := xflat_actionTop hf hX hn hfg hover hsum hz hz0
    rw [actionTop_some hz0]
    have hS := canon_xflat hop hM _ hsum
    have hAB : ∀ v ∈ xflat g n (actionTop X n (some g) f a z) ++
        xflat g n (actionTop X n (some g) f b z), CanonAtom P.top g n v := by
      rw [hxa, hxb]
      intro v hv
      rcases List.mem_append.mp hv with hv | hv <;>
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_insertAll.mp hv |>.resolve_right (by simp))
      · exact hata c hc
      · exact hatb c hc
    have hSQ : ∀ v ∈ xflat g n ((acMerge P n m).sum g n a b), CanonAtom P.top g n v :=
      canonAtom_xflat hop hM hsum
    have hmS : ∀ v ∈ (xflat g n ((acMerge P n m).sum g n a b)).map fun c => tw X n f c z,
        CanonAtom P.top g n v := fun v hv => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv; exact hats c hc
    refine (sum_eq_encode hM hAB (insertAll_sorted _ sorted_nil)
      (noMerge_perm (perm_insertAll_nil _).symm (List.pairwise_map.mpr
        (hS.2.2.imp_of_mem fun hx hy hxy hm' => hxy (by
          obtain ⟨k, h1, h2⟩ := hm'
          exact ⟨k, (hkey _ (hSQ _ hx)).symm.trans h1,
            (hkey _ (hSQ _ hy)).symm.trans h2⟩)))) ?_).symm
    refine (DenEq.of_perm hM (perm_insertAll_nil _) fun v hv =>
      hmS v ((perm_insertAll_nil _).subset hv)).trans ?_
    refine (denEq_map hM hkey hcomb hSQ hab (denEq_sum hM hab)).trans ?_
    rw [hxa, hxb, List.map_append]
    exact DenEq.of_perm hM ((perm_insertAll_nil _).append (perm_insertAll_nil _)).symm
      (fun v hv => by
        rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
        · exact hata c (by simpa using hc)
        · exact hatb c (by simpa using hc))
  · rw [actionTop_zero hz0, actionTop_zero hz0, actionTop_zero hz0]
    exact (sum_unit hop hM (canon_unit hu)).symm

section Linear

variable {h e0 : TSig.FunSym}
  (hg : P.lookup g = some (.ac n (some (.linear f 2 1 h (some X.one)))))
  (hM : MergeLaws (acMerge P n (some (.linear f 2 1 h (some X.one)))) E g n (layer P)
    (CanonAtom P.top g n))
  (hSum : SumLaws P E (Canon P.top) h e0)
  (hzero : ∀ s, Canon P.top s → (X.isZero s = true ↔ s = .func e0 []))
  (hdist : ∀ a b c, Canon P.top a → Canon P.top b → Canon P.top c →
    P.baseTop h [X.mul a c, X.mul b c] = X.mul (P.baseTop h [a, b]) c)
include hg hM hSum hzero hdist

omit hover hM hdist in
/-- **The linear merge in the action's exponent has what a linear merge needs**, from the action's
equations and laws. -/
theorem linearLaws_action (hA : ActionEqs E X n f (some g)) (hG : ACU.HasACU E g n)
    (hlin : ∀ k a b, k.length + 1 = 2 → EquationalEq E
      (.func g [.func f (argPut 1 a k), .func f (argPut 1 b k)])
      (.func f (argPut 1 (.func h [a, b]) k))) :
    LinearLaws P E (Canon P.top) g n f 2 1 h e0 (some X.one) where
  sum := hSum
  sub _ h' := canon_args h'
  linear := hlin
  one_eq o ho t := by cases ho; exact (hA.one t).symm
  one_canon o ho := by cases ho; exact canon_func.mpr ⟨by simp, hX.top_one⟩
  one_layer o ho := by cases ho; exact hX.one_layer
  equal args := by
    rw [← top_eq_baseTop_root hf]
    match args with
    | [b, e] =>
        rw [top_action hf]
        exact eq_actionTop hA hX (fun g' hg' => by cases hg'; exact hG) b e
    | [] | [_] | _ :: _ :: _ :: _ => rw [top_action_of_length hf (by simp)]; exact .refl _
  atoms args v hv := by
    rw [← top_eq_baseTop_root hf] at hv
    match args with
    | [b, e] =>
        rw [top_action hf] at hv
        rcases layerAtoms_actionTop hX (layer_of_lookup hf) (layer_of_lookup hn)
            (fun g' hg' => by cases hg'; exact layer_of_lookup hg) hv with h' | h'
        · exact ⟨b, by simp, h'⟩
        · exact ⟨e, by simp, h'⟩
    | [] | [_] | _ :: _ :: _ :: _ =>
        rw [top_action_of_length hf (by simp)] at hv
        exact (mem_layerAtoms_func_in (layer_of_lookup hf)).mp hv
  g_layer := layer_of_lookup hf
  readback a k v ha hs := by
    obtain ⟨B, v', hs', rfl, hB, hBa, hBf, hv, hv0⟩ := split_atom hf hX hfg ha.1 ha.2
    rw [hs'] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [← top_eq_baseTop_root hf]
    show P.top f [B, v'] = _
    rw [top_action hf, actionTop_base (over := some g) hv0 hBa]
  build a k v s ha hs hsc := by
    obtain ⟨B, v', hs', rfl, hB, hBa, hBf, hv, hv0⟩ := split_atom hf hX hfg ha.1 ha.2
    rw [hs'] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    rw [← top_eq_baseTop_root hf]
    rw [show argPut 1 s [B] = [B, s] from rfl, top_action hf]
    cases hs0 : X.isZero s
    · rw [actionTop_base (over := some g) hs0 hBa]
      have hc := canon_tw hf hX hn hfg hB hsc hs0 (fun _ => hBa)
      have hne : tw X n f B s ≠ .func n [] := (hc.2 (by simp)).2
      exact ⟨fun h' => absurd h' hne, fun _ => ⟨⟨hc.1, hc.2 (by simp)⟩, split_tw hBa.2 hBf⟩⟩
    · rw [actionTop_zero hs0]
      exact ⟨fun _ => (hzero s hsc).mp hs0, fun h' => absurd rfl h'⟩

omit hzero in
/-- Two layers of one atom at the exponents `y` and `z` merge into its layer at their sum. -/
theorem combine_tw {c y z : GTerm TSig} (hc : CanonAtom P.top g n c) (hy : Canon P.top y)
    (hz : Canon P.top z) :
    (acMerge P n (some (.linear f 2 1 h (some X.one)))).combine (tw X n f c y) (tw X n f c z) =
      if X.isZero (P.baseTop h [y, z]) then none
      else some (tw X n f c (P.baseTop h [y, z])) := by
  obtain ⟨B, v, hs, rfl, hB, hBa, hBf, hv, hv0⟩ := split_atom hf hX hfg hc.1 hc.2
  simp only [acMerge, Option.map_some, Option.getD_some, MergeForm.toMerge]
  rw [tw_tower hf hX hn hover hB hv hy, tw_tower hf hX hn hover hB hv hz,
    combine_linear hf hX hn (split_tw hBa.2 hBf) (split_tw hBa.2 hBf) hBa hBf,
    hX.comm v y hv hy, hX.comm v z hv hz, hdist y z v hy hz hv,
    tw_tower hf hX hn hover hB hv (hSum.canon y z hy hz), hX.comm v _ hv (hSum.canon y z hy hz)]
  have hyz := hSum.canon y z hy hz
  cases ht : X.isZero (P.baseTop h [y, z])
  · have : X.isZero (X.mul (P.baseTop h [y, z]) v) = false := by
      cases h' : X.isZero (X.mul (P.baseTop h [y, z]) v)
      · rfl
      · rcases (hX.zero _ v hyz hv).mp h' with h'' | h''
        · rw [ht] at h''; cases h''
        · rw [hv0] at h''; cases h''
    simp [this]
  · simp [(hX.zero _ v hyz hv).mpr (Or.inl ht)]

omit hzero in
/-- The layers of a list's atoms at `y` and `z` add up to their merges. -/
theorem denEq_pair {y z : GTerm TSig} (hy : Canon P.top y) (hz : Canon P.top z)
    (hy0 : X.isZero y = false) (hz0 : X.isZero z = false) :
    ∀ {L : List (GTerm TSig)}, (∀ c ∈ L, CanonAtom P.top g n c) →
      DenEq (acMerge P n (some (.linear f 2 1 h (some X.one))))
        (L.map (tw X n f · y) ++ L.map (tw X n f · z))
        (L.filterMap fun c => (acMerge P n (some (.linear f 2 1 h (some X.one)))).combine
          (tw X n f c y) (tw X n f c z))
  | [], _ => DenEq.refl _
  | c :: L, hL => by
      have hc := hL c (by simp)
      have hL' : ∀ c ∈ L, CanonAtom P.top g n c := fun c' hc' => hL c' (by simp [hc'])
      have htw : ∀ {c' w}, CanonAtom P.top g n c' → Canon P.top w → X.isZero w = false →
          CanonAtom P.top g n (tw X n f c' w) := fun hc' hw hw0 => by
        have h' := canon_tw hf hX hn hfg hc'.1 hw hw0 (fun _ => hc'.2)
        exact ⟨h'.1, h'.2 (by simp)⟩
      have hQ : ∀ w, Canon P.top w → X.isZero w = false →
          ∀ v ∈ L.map (tw X n f · w), CanonAtom P.top g n v := fun w hw hw0 v hv => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hv; exact htw (hL' c' hc') hw hw0
      have hmerg : Mergeable (acMerge P n (some (.linear f 2 1 h (some X.one))))
          (tw X n f c y) (tw X n f c z) := by
        obtain ⟨B, v, hs, rfl, hB, hBa, hBf, hv, hv0⟩ := split_atom hf hX hfg hc.1 hc.2
        rw [tw_tower hf hX hn hover hB hv hy, tw_tower hf hX hn hover hB hv hz]
        exact ⟨[B], by simp [acMerge, MergeForm.toMerge, Merge.linear, split_tw hBa.2 hBf],
          by simp [acMerge, MergeForm.toMerge, Merge.linear, split_tw hBa.2 hBf]⟩
      have hcomb := (denEq_combine hM (htw hc hy hy0) (htw hc hz hz0) hmerg).symm
      have hcQ : ∀ v ∈ ((acMerge P n (some (.linear f 2 1 h (some X.one)))).combine
          (tw X n f c y) (tw X n f c z)).toList, CanonAtom P.top g n v := fun v hv => by
        rw [Option.mem_toList] at hv
        exact hM.closed _ _ _ (htw hc hy hy0) (htw hc hz hz0) hmerg hv
      have hrest := denEq_pair hy hz hy0 hz0 hL'
      have hperm : (List.map (tw X n f · y) (c :: L) ++ List.map (tw X n f · z) (c :: L)).Perm
          ([tw X n f c y, tw X n f c z] ++ (L.map (tw X n f · y) ++ L.map (tw X n f · z))) := by
        simp only [List.map_cons, List.cons_append, List.nil_append]
        exact List.Perm.cons _ List.perm_middle
      rw [filterMap_cons_toList]
      refine (DenEq.of_perm hM hperm fun v hv => ?_).trans
        (DenEq.append hM (fun v hv => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            exacts [htw hc hy hy0, htw hc hz hz0]) hcQ
          (List.forall_mem_append.mpr ⟨hQ y hy hy0, hQ z hz hz0⟩)
          (fun v hv => ?_) hcomb hrest)
      · simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hv
        rcases hv with rfl | hv | rfl | hv
        · exact htw hc hy hy0
        · exact hQ y hy hy0 v hv
        · exact htw hc hz hz0
        · exact hQ z hz hz0 v hv
      · obtain ⟨c', hc', hv'⟩ := List.mem_filterMap.mp hv
        obtain ⟨B, w, -, rfl, hB, -, -, hw, -⟩ := split_atom hf hX hfg (hL' c' hc').1 (hL' c' hc').2
        exact hM.closed _ _ _ (htw (hL' _ hc') hy hy0) (htw (hL' _ hc') hz hz0) (by
          have hc'' := hL' _ hc'
          obtain ⟨B', v', hs', heq, hB', hBa', hBf', hv'', -⟩ :=
            split_atom hf hX hfg hc''.1 hc''.2
          rw [heq, tw_tower hf hX hn hover hB' hv'' hy, tw_tower hf hX hn hover hB' hv'' hz]
          exact ⟨[B'], by simp [acMerge, MergeForm.toMerge, Merge.linear, split_tw hBa'.2 hBf'],
            by simp [acMerge, MergeForm.toMerge, Merge.linear, split_tw hBa'.2 hBf']⟩) hv'

/-- **The linear merge's equation, `over(f(x, y), f(x, z)) = f(x, h(y, z))`**, on normal forms. -/
theorem actionTop_linear {x' y z : GTerm TSig} (hx : Canon P.top x') (hy : Canon P.top y)
    (hz : Canon P.top z) :
    (acMerge P n (some (.linear f 2 1 h (some X.one)))).sum g n
        (actionTop X n (some g) f x' y) (actionTop X n (some g) f x' z) =
      actionTop X n (some g) f x' (P.baseTop h [y, z]) := by
  have hop := top_ac hg
  have hu := top_kept hn []
  have hm : OverEntry P f X n g (some (.linear f 2 1 h (some X.one))) := ⟨hg, Or.inr ⟨h, rfl⟩⟩
  have hdl : ∀ h', some (MergeForm.linear f 2 1 h (some X.one)) =
      some (.linear f 2 1 h' (some X.one)) → ∀ a b c, Canon P.top a → Canon P.top b →
        Canon P.top c → Canon P.top (P.baseTop h' [a, b]) ∧
          P.baseTop h' [X.mul a c, X.mul b c] = X.mul (P.baseTop h' [a, b]) c := by
    intro h' hh a b c ha hb hc
    cases hh
    exact ⟨hSum.canon a b ha hb, hdist a b c ha hb hc⟩
  have hca : ∀ {w}, Canon P.top w → Canon P.top (actionTop X n (some g) f x' w) := fun hw =>
    canon_actionTop hf hX hn hover hx hw
  cases hy0 : X.isZero y
  · cases hz0 : X.isZero z
    · obtain ⟨hxy, haty⟩ := xflat_actionTop hf hX hn hfg hover hx hy hy0
      obtain ⟨hxz, hatz⟩ := xflat_actionTop hf hX hn hfg hover hx hz hz0
      have hcs := (canon_xflat hop hM x' hx).2.1
      have hnm := (canon_xflat hop hM x' hx).2.2
      have hL : ∀ c ∈ xflat g n x', CanonAtom P.top g n c :=
        fun c hc => ⟨hcs c hc, ACU.isAtom_of_mem_xflat hc⟩
      have hAB : ∀ v ∈ xflat g n (actionTop X n (some g) f x' y) ++
          xflat g n (actionTop X n (some g) f x' z), CanonAtom P.top g n v := by
        rw [hxy, hxz]
        intro v hv
        rcases List.mem_append.mp hv with hv | hv <;>
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (mem_insertAll.mp hv |>.resolve_right (by simp))
        · exact haty c hc
        · exact hatz c hc
      have hden : DenEq (acMerge P n (some (.linear f 2 1 h (some X.one))))
          ((xflat g n x').filterMap fun c => (acMerge P n (some (.linear f 2 1 h
            (some X.one)))).combine (tw X n f c y) (tw X n f c z))
          (xflat g n (actionTop X n (some g) f x' y) ++
            xflat g n (actionTop X n (some g) f x' z)) := by
        refine (denEq_pair hf hX hn hfg hover hg hM hSum hdist hy hz hy0 hz0 hL).symm.trans ?_
        rw [hxy, hxz]
        refine DenEq.of_perm hM ((perm_insertAll_nil _).append (perm_insertAll_nil _)).symm
          fun v hv => ?_
        rcases List.mem_append.mp hv with hv | hv <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
        · exact haty c hc
        · exact hatz c hc
      have hfm : ∀ c ∈ xflat g n x', (acMerge P n (some (.linear f 2 1 h (some X.one)))).combine
          (tw X n f c y) (tw X n f c z) = if X.isZero (P.baseTop h [y, z]) then none
            else some (tw X n f c (P.baseTop h [y, z])) := fun c hc =>
        combine_tw hf hX hn hfg hover hg hM hSum hdist (hL c hc) hy hz
      have hyz := hSum.canon y z hy hz
      cases ht : X.isZero (P.baseTop h [y, z])
      · rw [filterMap_eq_map (ψ := (tw X n f · (P.baseTop h [y, z])))
          (fun c hc => by rw [hfm c hc, ht]; rfl)] at hden
        · obtain ⟨hxt, hatt⟩ := xflat_actionTop hf hX hn hfg hover hx hyz ht
          rw [actionTop_some ht]
          refine sum_eq_encode hM hAB (insertAll_sorted _ sorted_nil) ?_
            ((DenEq.of_perm hM (perm_insertAll_nil _) fun v hv => ?_).trans hden)
          · obtain ⟨-, hkey⟩ := (mapsMerge hf hX hn hfg hover hm hdl
              hyz ht)
            refine noMerge_perm (perm_insertAll_nil _).symm (List.pairwise_map.mpr
              (hnm.imp_of_mem fun ha hb hab hm' => hab ?_))
            obtain ⟨k, h1, h2⟩ := hm'
            have hk := (mapsMerge hf hX hn hfg hover hm hdl hyz ht).1
            exact ⟨k, (hk _ (hL _ ha)).symm.trans h1, (hk _ (hL _ hb)).symm.trans h2⟩
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ((perm_insertAll_nil _).subset hv)
            exact hatt c hc
      · rw [filterMap_eq_nil (fun c hc => by rw [hfm c hc, ht]; rfl)] at hden
        rw [actionTop_zero ht]
        exact sum_eq_encode hM hAB sorted_nil (by simp [NoMerge]) hden
    · rw [actionTop_zero hz0, sum_unit hop hM (hca hy)]
      rw [(hzero z hz).mp hz0, hSum.comm y _ hy hSum.unit_canon, hSum.unit y hy]
  · rw [actionTop_zero hy0, (hzero y hy).mp hy0, hSum.unit z hz,
      sum_comm hM (by rw [ACU.xflat_unit]; simp) (canonAtom_xflat hop hM (hca hz)),
      sum_unit hop hM (hca hz)]

end Linear

end Over

/-! ## Both sides of the action's equations have one normal form -/

theorem mem_actionEquations {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
    {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ actionEquations f X n over) :
    e = (.func f [x, .func X.one []], x) ∨ e = (.func f [.func n [], x], .func n []) ∨
      e = (.func f [.func f [x, y], z], .func f [x, .func X.mult [y, z]]) ∨
      (∃ zr, X.isZero (.func zr []) = true ∧ e = (.func f [x, .func zr []], .func n [])) ∨
      ∃ g, over = some g ∧
        e = (.func f [.func g [x, y], z], .func g [.func f [x, z], .func f [y, z]]) := by
  simp only [actionEquations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl) | he) | he
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · cases X with
    | group => simp at he
    | ring _ _ zr _ _ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        exact .inr (.inr (.inr (.inl ⟨zr, by simp [Exponents.isZero], he⟩)))
  · cases over with
    | none => simp at he
    | some g =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        exact .inr (.inr (.inr (.inr ⟨g, rfl, he⟩)))

/-- **Both sides of each of the action's equations have one normal form**, on normal values. -/
theorem agree_action {X : Exponents TSig} {n f : TSig.FunSym} {over : Option TSig.FunSym}
    (hf : P.lookup f = some (.root (.action X n over))) (hX : ExpsLaws P E X)
    (hn : P.lookup n = some .kept)
    (hover : ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
      MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n) ∧
      ∀ h, m = some (.linear f 2 1 h (some X.one)) → ∀ a b c, Canon P.top a →
        Canon P.top b → Canon P.top c → Canon P.top (P.baseTop h [a, b]) ∧
          P.baseTop h [X.mul a c, X.mul b c] = X.mul (P.baseTop h [a, b]) c)
    {e : GTermPattern TSig × GTermPattern TSig} (he : e ∈ actionEquations f X n over)
    (σ : TermValuation TSig) (hσ : ∀ v, Canon P.top (σ v)) :
    norm P.top (e.1.eval σ) = norm P.top (e.2.eval σ) := by
  have hover' : ∀ g, over = some g → ∃ m, OverEntry P f X n g m ∧
      MergeLaws (acMerge P n m) E g n (layer P) (CanonAtom P.top g n) := fun g hg => by
    obtain ⟨m, h1, h2, -⟩ := hover g hg; exact ⟨m, h1, h2⟩
  rcases mem_actionEquations he with rfl | rfl | rfl | ⟨zr, hzr, rfl⟩ | ⟨g, rfl, rfl⟩ <;>
    simp only [GTermPattern.eval_func, GTermPattern.eval_metaVar, List.map_cons, List.map_nil,
      norm_func, canon_norm_eq (hσ _), hX.top_one, top_kept hn, top_action hf, hX.top_mul]
  · exact actionTop_one hf hX hn hover' (hσ _)
  · exact actionTop_neutral hf hn hover' _
  · exact actionTop_tower hf hX hn hover' (hσ _) (hσ _) (hσ _)
  · rw [hX.zero_top zr hzr, actionTop_zero hzr]
  · obtain ⟨m, hm, hM, hd⟩ := hover g rfl
    rw [top_ac hm.1, top_ac hm.1]
    exact actionTop_dist hf hX hn (over_ne hf hover') hover' hm hM hd (hσ _) (hσ _) (hσ _)

end Tamalean.Metatheory.Theories.SymbolNormalizer
