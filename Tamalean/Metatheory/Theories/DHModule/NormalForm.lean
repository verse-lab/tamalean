module

public import Tamalean.Engine.Theory.DHModuleNormalize
public import Tamalean.Engine.Theory.ClashGated
public import Tamalean.Metatheory.Theories.DHRing.NormalForm
public import Tamalean.Metatheory.Theories.ACU
import Tamalean.Metatheory.Theories.ExpRing.RingLaws
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec
import Tamalean.Metatheory.Theory.NormalizationSpecSound
import Tamalean.Metatheory.Theory.TermOrderSound

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# The module: its normal forms

What the normal forms of `DHModule.top` look like, and that `top` returns one: `top` sends canonical
arguments to a canonical result (`top_topCanon`), which gives `NormalizerCert.output_normal`
(`top_output_normal`) and the subterm law (`top_subtermNormal`).

* §1 — the shape of `top`: the exponent ring's constructor away from a binary `gmult` or `exp`
  node, so it computes the ring's operations (`ringOps`), and every canonical term is a polynomial
  normal form of the ring (`isPoly_of_canon`).
* §2 — factors: `fbase`, `fexp` and `mkF` read and write a factor.
* §3 — **group normal forms** (`IsGrp`): the `gmult`-comb of a sorted list of factors (`IsFactor`)
  over distinct bases (`IsBase`).  `gmultTop` and `expTop` map group normal forms to group normal
  forms (`isGrp_gmultTop`, `isGrp_expTop`).
* §4 — canonical terms are exactly the group normal forms (`isGrp_of_canon`, `canon_of_isGrp`).
  Every canonical term is so both a polynomial normal form and a group normal form: a ring term is
  one base, and a group element is one ring atom.
-/

namespace Tamalean.Spec.Theories.DHModule

open Tamalean.Metatheory.Theories Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
variable {TSig : GTermSignature}

/-! ## §0  Distinctness -/

namespace Symbols

variable (S : Symbols TSig)

theorem gmult_ne_add : S.gmult ≠ S.add := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_neg : S.gmult ≠ S.neg := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_zero : S.gmult ≠ S.zero := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_mult : S.gmult ≠ S.mult := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_one : S.gmult ≠ S.one := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_exp : S.gmult ≠ S.exp := fun e => by have h := S.distinct; rw [e] at h; simp at h
theorem gmult_ne_neutral : S.gmult ≠ S.neutral := fun e => by
  have h := S.distinct; rw [e] at h; simp at h

theorem exp_ne_neutral : S.exp ≠ S.neutral := fun e => by
  have h := S.distinct; rw [e] at h; simp at h
theorem zero_ne_one : S.zero ≠ S.one := fun e => by have h := S.distinct; rw [e] at h; simp at h

@[simp] theorem toRing_add : S.toRing.add = S.add := rfl
@[simp] theorem toRing_neg : S.toRing.neg = S.neg := rfl
@[simp] theorem toRing_zero : S.toRing.zero = S.zero := rfl
@[simp] theorem toRing_mult : S.toRing.mult = S.mult := rfl
@[simp] theorem toRing_one : S.toRing.one = S.one := rfl

end Symbols

end Tamalean.Spec.Theories.DHModule

namespace Tamalean.Metatheory.Theories.DHModule
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHModule

open Tamalean.Spec.Theories.DHModule
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Metatheory.Theories.ExpRing (IsPoly)
open Tamalean.Engine.Theories.ExpRing (rmul)
open Tamalean.Engine.Theories.DHGroup (gmul ginv)
variable {TSig : GTermSignature}

/-! ## §1  The shape of `top` -/

section Shape

variable (S : Symbols TSig)

@[simp] theorem top_gmult (a b : GTerm TSig) : top S S.gmult [a, b] = gmultTop S a b := by
  simp [top]

@[simp] theorem top_exp (a b : GTerm TSig) : top S S.exp [a, b] = expTop S a b := by
  simp [top, S.gmult_ne_exp.symm]

/-- Away from a binary `gmult` or `exp` node, `top` is the exponent ring's constructor. -/
theorem top_ring (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ ((f = S.gmult ∨ f = S.exp) ∧ args.length = 2)) :
    top S f args = ExpRing.top S.toRing f args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
      have hg : f ≠ S.gmult := fun hf => h ⟨Or.inl hf, rfl⟩
      have he : f ≠ S.exp := fun hf => h ⟨Or.inr hf, rfl⟩
      simp [top, hg, he]
  | _ :: _ :: _ :: _ => rfl

@[simp] theorem top_nil (f : TSig.FunSym) : top S f [] = .func f [] := rfl

/-- **`top` computes the ring's operations** at the ring's five symbols. -/
theorem ringOps : ExpRing.RingOps S.toRing (top S) where
  add a b := (top_ring S S.add [a, b] (fun h => h.1.elim (S.gmult_ne_add ·.symm)
    (fun h' => (DHRing.Symbols.exp_ne_add S.toDHRing) h'.symm))).trans
    (ExpRing.top_add S.toRing a b)
  neg a := (top_ring S S.neg [a] (fun h => by simp at h)).trans (ExpRing.top_neg S.toRing a)
  mult a b := (top_ring S S.mult [a, b] (fun h => h.1.elim (S.gmult_ne_mult ·.symm)
    (fun h' => (DHRing.Symbols.exp_ne_mult S.toDHRing) h'.symm))).trans
    (ExpRing.top_mult S.toRing a b)
  zero := rfl
  one := rfl

@[simp] theorem top_add (a b : GTerm TSig) : top S S.add [a, b] = gmul S.add S.neg S.zero a b :=
  (ringOps S).add a b

@[simp] theorem top_neg (a : GTerm TSig) : top S S.neg [a] = ginv S.add S.neg S.zero a :=
  (ringOps S).neg a

@[simp] theorem top_mult (a b : GTerm TSig) : top S S.mult [a, b] = rmul S.toRing a b :=
  (ringOps S).mult a b

/-- Away from the binary `add`, `mult`, `exp` and `gmult` nodes and the unary `neg` nodes, `top`
is `GTerm.func`. -/
theorem top_id (f : TSig.FunSym) (args : List (GTerm TSig))
    (h₁ : ¬ ((f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2))
    (h₂ : ¬ (f = S.neg ∧ args.length = 1)) : top S f args = .func f args := by
  rw [top_ring S f args (fun h => h₁ ⟨h.1.elim (Or.inr ∘ Or.inr ∘ Or.inr)
    (Or.inr ∘ Or.inr ∘ Or.inl), h.2⟩)]
  exact ExpRing.top_id _ f args (fun h => h₁ ⟨h.1.elim Or.inl (Or.inr ∘ Or.inl), h.2⟩) h₂

/-- **Canonical terms are polynomial normal forms** of the ring over this constructor. -/
theorem isPoly_of_canon {t : GTerm TSig} (h : Canon (top S) t) : IsPoly S.toRing (top S) t :=
  ExpRing.isPoly_of_canon (ringOps S) h

/-! The ring's laws, stated with the module's symbols. -/

theorem isPoly_one : IsPoly S.toRing (top S) (.func S.one []) := ExpRing.isPoly_one

theorem rmul_one_left {e : GTerm TSig} (he : IsPoly S.toRing (top S) e) :
    rmul S.toRing (.func S.one []) e = e := ExpRing.rmul_one_left he

theorem rmul_one_right {e : GTerm TSig} (he : IsPoly S.toRing (top S) e) :
    rmul S.toRing e (.func S.one []) = e := ExpRing.rmul_one_right he

theorem rmul_ne_zero {a b : GTerm TSig} (ha : IsPoly S.toRing (top S) a)
    (hb : IsPoly S.toRing (top S) b) (ha0 : a ≠ .func S.zero []) (hb0 : b ≠ .func S.zero []) :
    rmul S.toRing a b ≠ .func S.zero [] := ExpRing.rmul_ne_zero ha hb ha0 hb0

end Shape

/-! ## §2  Factors -/

section Factors

variable {exp one : TSig.FunSym}

@[simp] theorem fbase_exp (b p : GTerm TSig) : fbase exp (.func exp [b, p]) = b := by simp [fbase]

@[simp] theorem fexp_exp (b p : GTerm TSig) : fexp exp one (.func exp [b, p]) = p := by
  simp [fexp]

theorem fbase_of_not {t : GTerm TSig} (h : ¬ Spine.IsApp exp t) : fbase exp t = t := by
  match t, h with
  | .fresh _, _ | .const _, _ | .func _ [], _ | .func _ [_], _ => rfl
  | .func _ (_ :: _ :: _ :: _), _ => rfl
  | .func g [b, p], h =>
      have hg : g ≠ exp := fun hg => h ⟨b, p, by rw [hg]⟩
      simp [fbase, hg]

theorem fexp_of_not {t : GTerm TSig} (h : ¬ Spine.IsApp exp t) :
    fexp exp one t = .func one [] := by
  match t, h with
  | .fresh _, _ | .const _, _ | .func _ [], _ | .func _ [_], _ => rfl
  | .func _ (_ :: _ :: _ :: _), _ => rfl
  | .func g [b, p], h =>
      have hg : g ≠ exp := fun hg => h ⟨b, p, by rw [hg]⟩
      simp [fexp, hg]

theorem fbase_mkF {b p : GTerm TSig} (hb : ¬ Spine.IsApp exp b) :
    fbase exp (mkF exp one b p) = b := by
  unfold mkF; split
  · exact fbase_of_not hb
  · exact fbase_exp b p

theorem fexp_mkF {b p : GTerm TSig} (hb : ¬ Spine.IsApp exp b) :
    fexp exp one (mkF exp one b p) = p := by
  unfold mkF; split
  · rename_i h; rw [fexp_of_not hb, h]
  · exact fexp_exp b p

end Factors

/-! ## §3  Group normal forms -/

section Grp

variable (S : Symbols TSig)

/-- A **base**: a canonical term headed by none of `gmult`, `exp` and `DH-neutral`. -/
def IsBase (b : GTerm TSig) : Prop :=
  Canon (top S) b ∧ ¬ Spine.IsApp S.gmult b ∧ ¬ Spine.IsApp S.exp b ∧ b ≠ .func S.neutral []

/-- A **factor**: the factor over a base with an exponent that is a polynomial normal form other
than `zero`. -/
def IsFactor (v : GTerm TSig) : Prop :=
  ∃ b p, IsBase S b ∧ IsPoly S.toRing (top S) p ∧ p ≠ .func S.zero [] ∧ v = mkF S.exp S.one b p

/-- A **group normal form**: the `gmult`-comb of a sorted list of factors over distinct bases. -/
def IsGrp (t : GTerm TSig) : Prop :=
  ∃ L, Sorted L ∧ (∀ v ∈ L, IsFactor S v) ∧ (L.map (fbase S.exp)).Nodup ∧
    t = encode S.gmult S.neutral L

variable {S}

theorem IsFactor.base {v : GTerm TSig} (h : IsFactor S v) : IsBase S (fbase S.exp v) := by
  obtain ⟨b, p, hb, _, _, rfl⟩ := h; rw [fbase_mkF hb.2.2.1]; exact hb

theorem IsFactor.poly {v : GTerm TSig} (h : IsFactor S v) :
    IsPoly S.toRing (top S) (fexp S.exp S.one v) := by
  obtain ⟨b, p, hb, hp, _, rfl⟩ := h; rw [fexp_mkF hb.2.2.1]; exact hp

theorem IsFactor.ne_zero {v : GTerm TSig} (h : IsFactor S v) :
    fexp S.exp S.one v ≠ .func S.zero [] := by
  obtain ⟨b, p, hb, _, h0, rfl⟩ := h; rw [fexp_mkF hb.2.2.1]; exact h0

theorem IsFactor.eq {v : GTerm TSig} (h : IsFactor S v) :
    v = mkF S.exp S.one (fbase S.exp v) (fexp S.exp S.one v) := by
  obtain ⟨b, p, hb, _, _, rfl⟩ := h; rw [fbase_mkF hb.2.2.1, fexp_mkF hb.2.2.1]

/-- A factor is an atom of the product. -/
theorem IsFactor.atom {v : GTerm TSig} (h : IsFactor S v) : ACU.IsAtom S.gmult S.neutral v := by
  obtain ⟨b, p, hb, _, _, rfl⟩ := h
  unfold mkF; split
  · exact ⟨hb.2.1, hb.2.2.2⟩
  · exact ⟨Spine.not_expApp_of_ne S.gmult_ne_exp.symm, by simp [S.exp_ne_neutral]⟩

theorem isFactor_base {b : GTerm TSig} (hb : IsBase S b) : IsFactor S b :=
  ⟨b, .func S.one [], hb, isPoly_one S, by simp [S.zero_ne_one.symm],
    by simp [mkF]⟩

/-- The scalar action on a factor `exp(b, e)` over an atom of the product is exponentiation over
the ring's. -/
theorem expTop_atom {b e : GTerm TSig} (hb : ACU.IsAtom S.gmult S.neutral b)
    (he : e ≠ .func S.zero []) : expTop S b e = DHRing.expTop S.toDHRing b e := by
  simp only [expTop, ite_eq_right he, ACU.xflat_atom hb, List.map_cons, List.map_nil, insertAll,
    sortedInsert]
  rfl

/-- The scalar action on `DH-neutral`, whatever the exponent, is `DH-neutral`. -/
theorem expTop_neutral (e : GTerm TSig) : expTop S (.func S.neutral []) e = .func S.neutral [] := by
  by_cases he : e = .func S.zero []
  · subst he; simp [expTop]
  · simp [expTop, he, ACU.xflat_unit, insertAll, Xor.encode, Xor.zeroT]

/-- **`exp` is a tower head with the sink `DH-neutral`**: over an atom `a`, `a^e` is `a`, `a^e` or
`DH-neutral`; `(a^w)^e` likewise; and `DH-neutral^e` is `DH-neutral`. -/
theorem top_towerTopS : GTermPattern.TowerTopS (top S) S.exp [S.neutral] := by
  intro a ha w e
  have hna : ¬ Spine.IsApp S.exp a := by rintro ⟨b, c, rfl⟩; exact absurd ha (by simp)
  have hatom : ACU.IsAtom S.gmult S.neutral a := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨b, c, rfl⟩ := h; exact absurd ha (by simp)
    · rw [h] at ha; exact absurd ha (by simp)
  -- the sink is `DH-neutral`
  have hsink : ∀ x : GTerm TSig, GTermPattern.InTowerS [S.neutral] S.exp a x ↔
      GTermPattern.InTower S.exp a x ∨ x = .func S.neutral [] := by
    intro x; simp [GTermPattern.InTowerS]
  refine ⟨?_, ?_, fun s hs => ?_⟩
  · rw [top_exp]
    by_cases he0 : e = .func S.zero []
    · subst he0; exact (hsink _).2 (.inr (by simp [expTop]))
    · rw [expTop_atom hatom he0, DHRing.expTop_of_ne _ he0]
      by_cases he1 : e = .func S.one []
      · subst he1; rw [DHMonoid.expTop_one]; exact .inl (.inl rfl)
      · rw [DHMonoid.expTop_other he1 hatom.2 hna]; exact .inl (.inr ⟨e, rfl⟩)
  · rw [top_exp]
    by_cases he0 : e = .func S.zero []
    · subst he0; exact (hsink _).2 (.inr (by simp [expTop]))
    · have hatom' : ACU.IsAtom S.gmult S.neutral (.func S.exp [a, w]) :=
        ⟨fun h => by obtain ⟨b, c, h⟩ := h; exact S.gmult_ne_exp (GTerm.func.inj h).1.symm,
          by simp [S.exp_ne_neutral]⟩
      rw [expTop_atom hatom' he0, DHRing.expTop_of_ne _ he0]
      by_cases he1 : e = .func S.one []
      · subst he1; rw [DHMonoid.expTop_one]; exact .inl (.inr ⟨w, rfl⟩)
      · rw [DHMonoid.expTop_exp he1]
        split
        · exact .inl (.inl rfl)
        · exact .inl (.inr ⟨_, rfl⟩)
  · simp only [List.mem_singleton] at hs; subst hs
    rw [top_exp, expTop_neutral]
    exact (hsink _).2 (.inr rfl)

/-- **Exponentiation over the ring's layer on a factor** multiplies its exponent. -/
theorem dhrExpTop_mkF {b p e : GTerm TSig} (hb : IsBase S b) (hp : IsPoly S.toRing (top S) p)
    (he : IsPoly S.toRing (top S) e) (h0 : e ≠ .func S.zero []) :
    DHRing.expTop S.toDHRing (mkF S.exp S.one b p) e = mkF S.exp S.one b (rmul S.toRing p e) := by
  rw [DHRing.expTop_of_ne _ h0]
  by_cases he1 : e = .func S.one []
  · subst he1; rw [DHMonoid.expTop_one, rmul_one_right S hp]
  unfold mkF
  by_cases hp1 : p = .func S.one []
  · subst hp1
    simp only [ite_true]
    rw [rmul_one_left S he, ite_eq_right he1]
    exact DHMonoid.expTop_other he1 hb.2.2.2 hb.2.2.1
  · rw [ite_eq_right hp1]
    exact DHMonoid.expTop_exp he1

/-- **A canonical exponentiation**: a base raised to a canonical exponent other than `zero` and
`one`. -/
theorem canon_exp_base {b e : GTerm TSig} (hb : IsBase S b) (he : Canon (top S) e)
    (h0 : e ≠ .func S.zero []) (h1 : e ≠ .func S.one []) : Canon (top S) (.func S.exp [b, e]) := by
  refine canon_func.mpr ⟨fun a ha => ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hb.1
    · exact he
  · rw [top_exp, expTop_atom ⟨hb.2.1, hb.2.2.2⟩ h0, DHRing.expTop_of_ne _ h0]
    exact DHMonoid.expTop_other h1 hb.2.2.2 hb.2.2.1

theorem IsFactor.canon {v : GTerm TSig} (h : IsFactor S v) : Canon (top S) v := by
  obtain ⟨b, p, hb, hp, h0, rfl⟩ := h
  unfold mkF; split
  · exact hb.1
  · rename_i h1
    exact canon_exp_base hb (ExpRing.canon_of_isPoly (ringOps S) hp) h0 h1

/-! ### Inserting a factor -/

theorem ins_of_notMem {f : GTerm TSig} : ∀ {L : List (GTerm TSig)},
    fbase S.exp f ∉ L.map (fbase S.exp) → ins S f L = L ++ [f]
  | [], _ => rfl
  | g :: gs, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [ins, ite_eq_right h.1, List.cons_append, ins_of_notMem h.2]

/-- **`ins` keeps factors over distinct bases**, and adds no base but the inserted factor's. -/
theorem ins_spec {f : GTerm TSig} (hf : IsFactor S f) : ∀ {L : List (GTerm TSig)},
    (∀ v ∈ L, IsFactor S v) → (L.map (fbase S.exp)).Nodup →
    (∀ v ∈ ins S f L, IsFactor S v) ∧ ((ins S f L).map (fbase S.exp)).Nodup ∧
      (ins S f L).map (fbase S.exp) ⊆ fbase S.exp f :: L.map (fbase S.exp)
  | [], _, _ => by simp [ins, hf]
  | g :: gs, hL, hn => by
      have hg := hL g (by simp)
      have hgs : ∀ v ∈ gs, IsFactor S v := fun v hv => hL v (by simp [hv])
      simp only [List.map_cons, List.nodup_cons] at hn
      by_cases hb : fbase S.exp f = fbase S.exp g
      · simp only [ins, ite_eq_left hb]
        split
        · exact ⟨hgs, hn.2, fun x hx => by simp [hx]⟩
        · rename_i h0
          have hB := hg.base
          refine ⟨?_, ?_, ?_⟩
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨_, _, hB, ExpRing.isPoly_gmul hf.poly hg.poly, h0, rfl⟩
            · exact hgs v hv
          · simp only [List.map_cons, fbase_mkF hB.2.2.1, List.nodup_cons]; exact hn
          · simp only [List.map_cons, fbase_mkF hB.2.2.1]
            exact List.subset_cons_self _ _
      · simp only [ins, ite_eq_right hb]
        obtain ⟨h1, h2, h3⟩ := ins_spec hf hgs hn.2
        refine ⟨?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hg
          · exact h1 v hv
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, h2⟩
          rcases List.mem_cons.mp (h3 hm) with h | h
          · exact hb h.symm
          · exact hn.1 h
        · simp only [List.map_cons]
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · simp
          · rcases List.mem_cons.mp (h3 hx) with rfl | h
            · simp
            · simp [h]

/-- Merging a list of factors into another keeps factors over distinct bases. -/
theorem foldr_spec {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsFactor S v)
    (hn : (L.map (fbase S.exp)).Nodup) : ∀ {M : List (GTerm TSig)}, (∀ v ∈ M, IsFactor S v) →
    (∀ v ∈ M.foldr (ins S) L, IsFactor S v) ∧ ((M.foldr (ins S) L).map (fbase S.exp)).Nodup
  | [], _ => ⟨hL, hn⟩
  | m :: ms, hM => by
      obtain ⟨h1, h2⟩ := foldr_spec hL hn (M := ms) (fun v hv => hM v (by simp [hv]))
      obtain ⟨h1', h2', _⟩ := ins_spec (hM m (by simp)) h1 h2
      exact ⟨h1', h2'⟩

/-- A group normal form's atoms are its factors. -/
theorem IsGrp.xflat_eq {L : List (GTerm TSig)} (hL : ∀ v ∈ L, IsFactor S v) :
    xflat S.gmult S.neutral (encode S.gmult S.neutral L) = L :=
  ACU.xflat_encode (fun v hv => (hL v hv).atom)

/-- Sorting a list of factors over distinct bases gives a group normal form. -/
theorem isGrp_insertAll {R : List (GTerm TSig)} (hR : ∀ v ∈ R, IsFactor S v)
    (hn : (R.map (fbase S.exp)).Nodup) :
    IsGrp S (encode S.gmult S.neutral (insertAll R [])) := by
  have hp : (insertAll R []).Perm R := by simpa using insertAll_perm R []
  refine ⟨_, insertAll_sorted R sorted_nil, fun v hv => hR v (hp.subset hv), ?_, rfl⟩
  exact (hp.map _).nodup_iff.mpr hn

theorem isGrp_neutral : IsGrp S (.func S.neutral []) :=
  ⟨[], sorted_nil, by simp, by simp, rfl⟩

theorem isGrp_factor {v : GTerm TSig} (hv : IsFactor S v) : IsGrp S v :=
  ⟨[v], by simp [Sorted], by simp [hv], by simp, rfl⟩

/-- **The product of two group normal forms is a group normal form.** -/
theorem isGrp_gmultTop {a b : GTerm TSig} (ha : IsGrp S a) (hb : IsGrp S b) :
    IsGrp S (gmultTop S a b) := by
  obtain ⟨La, _, hLa, hna, rfl⟩ := ha
  obtain ⟨Lb, _, hLb, _, rfl⟩ := hb
  rw [gmultTop, IsGrp.xflat_eq hLa, IsGrp.xflat_eq hLb]
  obtain ⟨h1, h2⟩ := foldr_spec hLa hna hLb
  exact isGrp_insertAll h1 h2

/-- The scalar action on a comb of factors scales every factor's exponent by the ring's product. -/
theorem expTop_encode {L : List (GTerm TSig)} {e : GTerm TSig} (hL : ∀ c ∈ L, IsFactor S c)
    (he : IsPoly S.toRing (top S) e) (h0 : e ≠ .func S.zero []) :
    expTop S (encode S.gmult S.neutral L) e = encode S.gmult S.neutral (insertAll (L.map fun c =>
      mkF S.exp S.one (fbase S.exp c) (rmul S.toRing (fexp S.exp S.one c) e)) []) := by
  rw [expTop, ite_eq_right h0, IsGrp.xflat_eq hL]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  have hf := hL c hc
  conv_lhs => rw [hf.eq]
  exact dhrExpTop_mkF hf.base hf.poly he h0

/-- A scaled factor is a factor over the same base. -/
theorem IsFactor.scale {c e : GTerm TSig} (hc : IsFactor S c) (he : IsPoly S.toRing (top S) e)
    (h0 : e ≠ .func S.zero []) :
    IsFactor S (mkF S.exp S.one (fbase S.exp c) (rmul S.toRing (fexp S.exp S.one c) e)) :=
  ⟨_, _, hc.base, ExpRing.isPoly_rmul hc.poly he, rmul_ne_zero S hc.poly he hc.ne_zero h0, rfl⟩

/-- **The scalar action on a group normal form is a group normal form.** -/
theorem isGrp_expTop {b e : GTerm TSig} (hb : IsGrp S b) (he : IsPoly S.toRing (top S) e) :
    IsGrp S (expTop S b e) := by
  by_cases h0 : e = .func S.zero []
  · rw [expTop, ite_eq_left h0]; exact isGrp_neutral
  obtain ⟨Lb, _, hLb, hnb, rfl⟩ := hb
  rw [expTop_encode hLb he h0]
  refine isGrp_insertAll ?_ ?_
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    exact (hLb c hc).scale he h0
  · rw [List.map_map]
    refine (List.map_congr_left fun c hc => ?_).symm ▸ hnb
    exact fbase_mkF (hLb c hc).base.2.2.1

end Grp

/-! ## §4  Canonical terms -/

section Canonical

variable (S : Symbols TSig)

/-- **The comb criterion**: the `gmult`-comb of a sorted list of factors over distinct bases is
canonical. -/
theorem canon_encode : ∀ {L : List (GTerm TSig)}, Sorted L → (∀ v ∈ L, IsFactor S v) →
    (L.map (fbase S.exp)).Nodup → Canon (top S) (encode S.gmult S.neutral L)
  | [], _, _, _ => canon_func.mpr ⟨by simp, rfl⟩
  | c :: cs, hs, hl, hn => by
      have key : ∀ m : List (GTerm TSig), Sorted (c :: m) → (∀ v ∈ c :: m, IsFactor S v) →
          ((c :: m).map (fbase S.exp)).Nodup → Canon (top S) (Spine.rebuild S.gmult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro _ hm _; exact (hm c (by simp)).canon
        | snoc m a ih =>
            intro hs hm hn
            have hs' := (sorted_append_one (l := c :: m) (a := a)).mp hs
            have hm' : ∀ v ∈ c :: m, IsFactor S v := fun v hv => hm v (by
              rcases List.mem_cons.mp hv with rfl | hv
              · simp
              · simp [hv])
            have hn' : ((c :: m).map (fbase S.exp)).Nodup := by
              rw [← List.cons_append, List.map_append] at hn; exact (List.nodup_append.mp hn).1
            have hnot : fbase S.exp a ∉ (c :: m).map (fbase S.exp) := by
              rw [← List.cons_append, List.map_append, List.nodup_append] at hn
              exact fun h => hn.2.2 _ h _ (by simp) rfl
            have ha := hm a (by simp)
            rw [Spine.rebuild_append_one, canon_func]
            refine ⟨?_, ?_⟩
            · intro q hq
              rcases List.mem_cons.mp hq with h' | h'
              · rw [h']; exact ih hs'.1 hm' hn'
              · rw [List.mem_singleton.mp h']; exact ha.canon
            · rw [top_gmult, gmultTop,
                show Spine.rebuild S.gmult c m = encode S.gmult S.neutral (c :: m) from rfl,
                IsGrp.xflat_eq hm', ACU.xflat_atom ha.atom, List.foldr_cons, List.foldr_nil,
                ins_of_notMem hnot, List.cons_append, insertAll_of_sorted hs]
              exact Spine.rebuild_append_one _ _ _ _
      exact key cs hs hl hn

theorem canon_of_isGrp {t : GTerm TSig} (h : IsGrp S t) : Canon (top S) t := by
  obtain ⟨L, hs, hL, hn, rfl⟩ := h
  exact canon_encode S hs hL hn

/-- A comb of at least two factors is headed by `gmult`. -/
theorem isApp_encode {L : List (GTerm TSig)} (h : 2 ≤ L.length) :
    Spine.IsApp S.gmult (encode S.gmult S.neutral L) := by
  match L, h with
  | c :: d :: ds, _ =>
      show Spine.IsApp S.gmult (Spine.rebuild S.gmult c (d :: ds))
      rw [show d :: ds = (d :: ds).dropLast ++ [(d :: ds).getLast (by simp)] from
        (List.dropLast_append_getLast (by simp)).symm, Spine.rebuild_append_one]
      exact ⟨_, _, rfl⟩

/-- **Canonical terms are group normal forms.** -/
theorem isGrp_of_canon {t : GTerm TSig} (ht : Canon (top S) t) : IsGrp S t := by
  have hbase : ∀ {t : GTerm TSig}, Canon (top S) t → ¬ Spine.IsApp S.gmult t →
      ¬ Spine.IsApp S.exp t → t ≠ .func S.neutral [] → IsGrp S t :=
    fun hc hg he hn => isGrp_factor (isFactor_base ⟨hc, hg, he, hn⟩)
  induction t using GTerm.inductionOn with
  | fresh n => exact hbase ht (Spine.not_expApp_fresh n) (Spine.not_expApp_fresh n) (by simp)
  | const s => exact hbase ht (Spine.not_expApp_const s) (Spine.not_expApp_const s) (by simp)
  | func f args ih =>
      have hc : ∀ a ∈ args, Canon (top S) a := canon_args ht
      have hfix := (canon_func.mp ht).2
      by_cases hg : f = S.gmult ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hg
        match args, hl, ih, hc, hfix with
        | [a, b], _, ih, hc, hfix =>
            rw [← hfix, top_gmult]
            exact isGrp_gmultTop (ih a (by simp) (hc a (by simp))) (ih b (by simp) (hc b (by simp)))
      by_cases hx : f = S.exp ∧ args.length = 2
      · obtain ⟨rfl, hl⟩ := hx
        match args, hl, ih, hc, hfix with
        | [b, e], _, ih, hc, hfix =>
            rw [top_exp] at hfix
            have h0 : e ≠ .func S.zero [] := by
              rintro rfl
              rw [expTop, ite_eq_left rfl] at hfix
              simp at hfix
            obtain ⟨Lb, _, hLb, _, rfl⟩ := ih b (by simp) (hc b (by simp))
            match Lb, hLb with
            | [], _ =>
                simp [expTop, h0, ACU.xflat_unit, insertAll, encode, Xor.zeroT] at hfix
            | [v], hLb =>
                have hv := hLb v (by simp)
                change expTop S v e = .func S.exp [v, e] at hfix
                rw [expTop_atom hv.atom h0, DHRing.expTop_of_ne _ h0] at hfix
                obtain ⟨h1, hvn, hva⟩ := DHRing.dhExpTop_fix hfix
                exact isGrp_factor ⟨v, e, ⟨hv.canon, hv.atom.1, hva, hvn⟩,
                  isPoly_of_canon S (hc e (by simp)), h0, by rw [mkF, ite_eq_right h1]; rfl⟩
            | c :: d :: ds, hLb =>
                have hl : 2 ≤ (insertAll (((c :: d :: ds).map
                    fun c => DHRing.expTop S.toDHRing c e)) []).length := by
                  rw [insertAll_length]; simp
                rw [expTop, ite_eq_right h0, IsGrp.xflat_eq hLb] at hfix
                obtain ⟨_, _, h'⟩ := isApp_encode S hl
                rw [hfix] at h'
                exact absurd (GTerm.func.inj h').1 S.gmult_ne_exp.symm
      by_cases hn : f = S.neutral ∧ args = []
      · obtain ⟨rfl, rfl⟩ := hn; exact isGrp_neutral
      exact hbase ht (Spine.not_expApp_func _ _ _ hg) (Spine.not_expApp_func _ _ _ hx)
        (fun h => hn (by injection h with h1 h2; exact ⟨h1, h2⟩))

/-- **`top` sends canonical arguments to a canonical result.** -/
theorem top_topCanon : TopCanon (top S) := by
  intro f args hargs
  have hc : ∀ a ∈ args, Canon (top S) a := canonList_iff.mp hargs
  have hp : ∀ a ∈ args, IsPoly S.toRing (top S) a := fun a ha => isPoly_of_canon S (hc a ha)
  by_cases h₁ : (f = S.add ∨ f = S.mult ∨ f = S.exp ∨ f = S.gmult) ∧ args.length = 2
  · obtain ⟨hf, hl⟩ := h₁
    match args, hl, hc, hp with
    | [a, b], _, hc, hp =>
        rcases hf with rfl | rfl | rfl | rfl
        · rw [top_add]
          exact ExpRing.canon_of_isPoly (ringOps S)
            (ExpRing.isPoly_gmul (hp a (by simp)) (hp b (by simp)))
        · rw [top_mult]
          exact ExpRing.canon_of_isPoly (ringOps S)
            (ExpRing.isPoly_rmul (hp a (by simp)) (hp b (by simp)))
        · rw [top_exp]
          exact canon_of_isGrp S (isGrp_expTop (isGrp_of_canon S (hc a (by simp)))
            (hp b (by simp)))
        · rw [top_gmult]
          exact canon_of_isGrp S (isGrp_gmultTop (isGrp_of_canon S (hc a (by simp)))
            (isGrp_of_canon S (hc b (by simp))))
  by_cases h₂ : f = S.neg ∧ args.length = 1
  · obtain ⟨rfl, hl⟩ := h₂
    match args, hl, hp with
    | [a], _, hp =>
        rw [top_neg]
        exact ExpRing.canon_of_isPoly (ringOps S) (ExpRing.isPoly_ginv (hp a (by simp)))
  have hid := top_id S f args h₁ h₂
  rw [hid]
  exact canon_func.mpr ⟨hc, hid⟩

/-- Every normal form is canonical. -/
theorem canon_norm (t : GTerm TSig) : Canon (top S) (norm (top S) t) :=
  Normalization.canon_norm (top_topCanon S) t

/-- **Every normal form is a group normal form**… -/
theorem isGrp_norm (t : GTerm TSig) : IsGrp S (norm (top S) t) :=
  isGrp_of_canon S (canon_norm S t)

/-- …and a polynomial normal form of the ring over this constructor. -/
theorem isPoly_norm (t : GTerm TSig) : IsPoly S.toRing (top S) (norm (top S) t) :=
  isPoly_of_canon S (canon_norm S t)

/-- **`NormalizerCert.output_normal`**. -/
theorem top_output_normal :
    ∀ f args, (∀ a ∈ args, IsNormalized (top S) a) → IsNormalized (top S) (top S f args) :=
  output_normal_of_topCanon (top_topCanon S)

/-- **The subterm law**: a subterm of a normal form is a normal form. -/
theorem top_subtermNormal : SubtermNormal (norm (top S)) :=
  fun _ _ ht hsub => isNormalized_of_subterm (top_topCanon S) hsub ht

end Canonical

end Tamalean.Metatheory.Theories.DHModule
