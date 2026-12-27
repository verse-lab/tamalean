module

public import Tamalean.Metatheory.Theories.DHGroup.Theory
public import Tamalean.Metatheory.Theories.DHMonoid.Theory
import Tamalean.Metatheory.ModuloE.EquationsSound

public section

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Spec Tamalean.Spec.Theories

/-!
# The DH group is conservative over the DH monoid

The DH monoid (`Tamalean.Metatheory.Theories.DHMonoid`: AC for `mult` and rules 1, 2, 3, 9) is the
`inv`-free fragment of the DH group.  Two statements, both proved:

* **every monoid equality is a group equality** (`equationalEq_of_monoid`), for all
  terms: the monoid's equation list is literally a sub-list of the group's
  (`monoid_eqs_subset` — rules 1, 2, 3, 9 are written with the monoid's very patterns);
* **conversely, on `inv`-free terms the group proves nothing new**
  (`conservative : InvFree S.inv s → InvFree S.inv t → (group-equal ↔ monoid-equal)`).
  The proof goes through the certified normalizers: on an `inv`-free term the group
  normal form *is* the monoid normal form, syntactically (`dhgNorm_eq_dhmNorm`) —
  without an `inv` the signed bag has an empty denominator, nothing cancels, and `gmul`
  computes exactly the monoid's `mulN`; the shared exponent layer then agrees because
  its products do.  Both theories' `IsNormalizingFor` finish the argument.

`InvFree inv t` says that no subterm of `t` is a unary `inv` application; it is
decidable (`invFreeB`, structural, so `decide` evaluates it in the kernel).  The
carrier-level corollary is `theory_termEq_iff_monoid`.
-/

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (xflat encode)
open Tamalean.Engine.Theories.DHMonoid (expTop mulN)

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## The monoid's equations are among the group's -/

/-- The DH monoid's equation list is a sub-list of the DH group's. -/
theorem monoid_eqs_subset (S : Symbols TSig) :
    DHMonoid.eqs S.toMonoid ⊆ EquationalTheory.equations S := by
  intro e he
  simp only [DHMonoid.eqs, List.mem_append] at he
  change e ∈ Tamalean.Spec.Theories.AC.equations S.mult ++ eqsWithoutAC S
  simp only [List.mem_append]
  rcases he with h | h
  · exact Or.inl h
  · right
    simp only [DHMonoid.eqsWithoutAC, Symbols.toMonoid, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [eqsWithoutAC]

/-- **Every DH monoid equality is a DH group equality.** -/
theorem equationalEq_of_monoid (S : Symbols TSig) {s t : GTerm TSig}
    (h : EquationalEq (DHMonoid.eqs S.toMonoid) s t) :
    EquationalEq (EquationalTheory.equations S) s t :=
  h.mono (monoid_eqs_subset S)

/-! ## Inverse-free terms -/

/-- `t` nowhere applies `inv` to a single argument. -/
@[expose] def InvFree (inv : TSig.FunSym) (t : GTerm TSig) : Prop :=
  ∀ a, ¬ (GTerm.func inv [a]).IsSubterm t

section InvFree

variable {inv : TSig.FunSym}

theorem InvFree.of_subterm {u t : GTerm TSig} (h : InvFree inv t) (hu : u.IsSubterm t) :
    InvFree inv u :=
  fun a ha => h a (ha.trans hu)

theorem InvFree.arg {f : TSig.FunSym} {args : List (GTerm TSig)} {a : GTerm TSig}
    (h : InvFree inv (.func f args)) (ha : a ∈ args) : InvFree inv a :=
  h.of_subterm (GTerm.IsSubterm.of_mem ha)

theorem InvFree.not_inv {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : InvFree inv (.func f args)) : ¬ (f = inv ∧ args.length = 1) := by
  rintro ⟨rfl, hl⟩
  match args, hl with
  | [a], _ => exact h a (.refl _)

theorem invFree_fresh (n : Nat) : InvFree inv (GTerm.fresh (TSig := TSig) (V := Empty) n) :=
  fun _ h => GTerm.IsSubterm.not_fresh h

theorem invFree_const (s : String) : InvFree inv (GTerm.const (TSig := TSig) (V := Empty) s) :=
  fun _ h => GTerm.IsSubterm.not_const h

theorem invFree_func {f : TSig.FunSym} {args : List (GTerm TSig)}
    (hf : ¬ (f = inv ∧ args.length = 1)) (hargs : ∀ a ∈ args, InvFree inv a) :
    InvFree inv (.func f args) := by
  intro b hb
  cases hb with
  | refl => exact hf ⟨rfl, rfl⟩
  | func ha h => exact hargs _ ha b h

theorem invFree_func_iff {f : TSig.FunSym} {args : List (GTerm TSig)} :
    InvFree inv (.func f args) ↔ ¬ (f = inv ∧ args.length = 1) ∧ ∀ a ∈ args, InvFree inv a :=
  ⟨fun h => ⟨h.not_inv, fun _ ha => h.arg ha⟩, fun h => invFree_func h.1 h.2⟩

/-! ### Decidability -/

mutual

/-- `InvFree`, as a structurally recursive test. -/
def invFreeB (inv : TSig.FunSym) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => !(decide (f = inv) && args.length == 1) && invFreeListB inv args

/-- `invFreeB` on every element of a list. -/
def invFreeListB (inv : TSig.FunSym) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => invFreeB inv t && invFreeListB inv ts

end

theorem invFreeListB_iff (l : List (GTerm TSig)) :
    invFreeListB inv l = true ↔ ∀ a ∈ l, invFreeB inv a = true := by
  induction l with
  | nil => simp [invFreeListB]
  | cons t ts ih => simp [invFreeListB, ih]

theorem invFree_iff_invFreeB (t : GTerm TSig) : InvFree inv t ↔ invFreeB inv t = true := by
  induction t using GTerm.inductionOn with
  | fresh n => exact ⟨fun _ => rfl, fun _ => invFree_fresh n⟩
  | const s => exact ⟨fun _ => rfl, fun _ => invFree_const s⟩
  | func f args ih =>
      rw [invFree_func_iff]
      simp only [invFreeB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
        invFreeListB_iff]
      constructor
      · rintro ⟨h₁, h₂⟩
        refine ⟨?_, fun a ha => (ih a ha).mp (h₂ a ha)⟩
        by_cases hf : f = inv
        · exact Or.inr (fun hl => h₁ ⟨hf, hl⟩)
        · exact Or.inl hf
      · rintro ⟨h₁, h₂⟩
        refine ⟨?_, fun a ha => (ih a ha).mpr (h₂ a ha)⟩
        rintro ⟨hf, hl⟩
        rcases h₁ with h | h
        · exact h hf
        · exact h hl

instance (t : GTerm TSig) : Decidable (InvFree inv t) :=
  decidable_of_iff _ (invFree_iff_invFreeB t).symm

end InvFree

/-! ## On inverse-free terms, the two normal forms coincide -/

section Coincide

variable {inv : TSig.FunSym}

/-- Without `inv`, the signed bag is the ACU atom list over an empty denominator. -/
theorem gflat_of_invFree {mult one : TSig.FunSym} :
    ∀ t : GTerm TSig, InvFree inv t → gflat mult inv one t = (xflat mult one t, []) := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro h
      rw [gflat_mult, iha (h.arg (by simp)), ihb (h.arg (by simp)), ACU.xflat_app]
      rfl
  | neg a _ => intro h; exact absurd ⟨rfl, rfl⟩ h.not_inv
  | unit => intro _; rw [gflat_one, ACU.xflat_unit]
  | atom t ht => intro _; rw [gflat_atom ht, ACU.xflat_atom ⟨ht.1, ht.2.2⟩]

theorem cancelCommon_nil_right : ∀ P : List (GTerm TSig), cancelCommon P [] = (P, [])
  | [] => rfl
  | p :: ps => by simp [cancelCommon, cancelCommon_nil_right ps]

/-- **On `inv`-free factors the group product is the monoid product.** -/
theorem gmul_eq_mulN {mult one : TSig.FunSym} {a b : GTerm TSig} (ha : InvFree inv a)
    (hb : InvFree inv b) : gmul mult inv one a b = mulN mult one a b := by
  rw [gmul, gflat_of_invFree a ha, gflat_of_invFree b hb, gNF_def]
  simp only [nfPair, gadd, List.append_nil, cancelCommon_nil_right]
  rfl

/-- The exponent layer depends on the product only at the tower it multiplies. -/
theorem expTop_congr_mul {exp one neutral : TSig.FunSym}
    {mul₁ mul₂ : GTerm TSig → GTerm TSig → GTerm TSig} {b e : GTerm TSig}
    (h : ∀ b' e', b = .func exp [b', e'] → mul₁ e' e = mul₂ e' e) :
    expTop exp one neutral mul₁ b e = expTop exp one neutral mul₂ b e := by
  by_cases he : e = .func one []
  · subst he; rw [DHMonoid.expTop_one, DHMonoid.expTop_one]
  by_cases hb : b = .func neutral []
  · subst hb; rw [DHMonoid.expTop_neutral he, DHMonoid.expTop_neutral he]
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [DHMonoid.expTop_exp he, DHMonoid.expTop_exp he, h b' e' rfl]
  · rw [DHMonoid.expTop_other he hb hna, DHMonoid.expTop_other he hb hna]

theorem invFree_encode {mult one : TSig.FunSym} :
    ∀ {L : List (GTerm TSig)}, (∀ v ∈ L, InvFree inv v) → InvFree inv (encode mult one L)
  | [], _ => invFree_func (by simp) (by simp)
  | c :: cs, h => by
      have key : ∀ m : List (GTerm TSig), (∀ v ∈ c :: m, InvFree inv v) →
          InvFree inv (Spine.rebuild mult c m) := by
        intro m
        induction m using Spine.snocRec with
        | nil => intro hm; exact hm c (by simp)
        | snoc m a ih =>
            intro hm
            rw [Spine.rebuild_append_one]
            refine invFree_func (by simp) ?_
            intro u hu
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact ih (fun v hv => hm v (by
                rcases List.mem_cons.mp hv with h' | h'
                · rw [h']; simp
                · simp [h']))
            · exact hm u (by simp)
      exact key cs h

theorem invFree_mulN {mult one : TSig.FunSym} {a b : GTerm TSig} (ha : InvFree inv a)
    (hb : InvFree inv b) : InvFree inv (mulN mult one a b) := by
  refine invFree_encode (fun v hv => ?_)
  rcases mem_insertAll.mp hv with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact ha.of_subterm (ACU.isSubterm_of_mem_xflat h')
    · exact hb.of_subterm (ACU.isSubterm_of_mem_xflat h')
  · simp at h

theorem invFree_expTop {exp one neutral : TSig.FunSym}
    {mul : GTerm TSig → GTerm TSig → GTerm TSig}
    (hmul : ∀ a b, InvFree inv a → InvFree inv b → InvFree inv (mul a b))
    {b e : GTerm TSig} (hb : InvFree inv b) (he : InvFree inv e) :
    InvFree inv (expTop exp one neutral mul b e) := by
  by_cases he1 : e = .func one []
  · subst he1; rw [DHMonoid.expTop_one]; exact hb
  by_cases hbn : b = .func neutral []
  · rw [hbn, DHMonoid.expTop_neutral he1]; exact invFree_func (by simp) (by simp)
  by_cases hba : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hba
    rw [DHMonoid.expTop_exp he1]
    have hb' : InvFree inv b' := hb.arg (by simp)
    have he' : InvFree inv e' := hb.arg (by simp)
    split
    · exact hb'
    · refine invFree_func (by simp) ?_
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact hb'
      · exact hmul _ _ he' he
  · rw [DHMonoid.expTop_other he1 hbn hba]
    refine invFree_func (by simp) ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hb
    · exact he

private theorem mtop_mult (S : Symbols TSig) (a b : GTerm TSig) :
    DHMonoid.top S.toMonoid S.mult [a, b] = mulN S.mult S.one a b :=
  DHMonoid.top_mult S.toMonoid a b

private theorem mtop_exp (S : Symbols TSig) (a b : GTerm TSig) :
    DHMonoid.top S.toMonoid S.exp [a, b] =
      expTop S.exp S.one S.neutral (mulN S.mult S.one) a b :=
  DHMonoid.top_exp S.toMonoid a b

private theorem mtop_id (S : Symbols TSig) (f : TSig.FunSym) (args : List (GTerm TSig))
    (h : ¬ ((f = S.mult ∨ f = S.exp) ∧ args.length = 2)) :
    DHMonoid.top S.toMonoid f args = .func f args :=
  DHMonoid.top_id S.toMonoid f args h

/-- **On an `inv`-free term, the DH group normal form is the DH monoid normal form**
(and it is again `inv`-free). -/
theorem dhgNorm_eq_dhmNorm (S : Symbols TSig) : ∀ t : GTerm TSig, InvFree S.inv t →
    dhgNorm S t = DHMonoid.dhmNorm S.toMonoid t ∧
      InvFree S.inv (DHMonoid.dhmNorm S.toMonoid t) := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh n => intro _; exact ⟨rfl, invFree_fresh n⟩
  | const s => intro _; exact ⟨rfl, invFree_const s⟩
  | func f args ih =>
      intro h
      have hargs : ∀ a ∈ args, dhgNorm S a = DHMonoid.dhmNorm S.toMonoid a ∧
          InvFree S.inv (DHMonoid.dhmNorm S.toMonoid a) :=
        fun a ha => ih a ha (h.arg ha)
      have hmap : args.map (norm (top S)) = args.map (norm (DHMonoid.top S.toMonoid)) :=
        List.map_congr_left (fun a ha => (hargs a ha).1)
      have hfree : ∀ a' ∈ args.map (norm (DHMonoid.top S.toMonoid)), InvFree S.inv a' := by
        intro a' ha'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
        exact (hargs a ha).2
      have hnf := h.not_inv
      show norm (top S) (.func f args) = norm (DHMonoid.top S.toMonoid) (.func f args) ∧
        InvFree S.inv (norm (DHMonoid.top S.toMonoid) (.func f args))
      rw [norm_func, norm_func, hmap]
      have hlen : (args.map (norm (DHMonoid.top S.toMonoid))).length = args.length :=
        List.length_map _
      generalize args.map (norm (DHMonoid.top S.toMonoid)) = A at hfree hlen
      by_cases h₁ : (f = S.mult ∨ f = S.exp) ∧ A.length = 2
      · obtain ⟨hf, hl⟩ := h₁
        match A, hl, hfree with
        | [a, b], _, hfree =>
            have ha := hfree a (by simp)
            have hb := hfree b (by simp)
            rcases hf with rfl | rfl
            · rw [top_mult, mtop_mult]
              exact ⟨gmul_eq_mulN ha hb, invFree_mulN ha hb⟩
            · rw [top_exp, mtop_exp]
              refine ⟨expTop_congr_mul (fun b' e' hab => ?_),
                invFree_expTop (fun _ _ => invFree_mulN) ha hb⟩
              subst hab
              exact gmul_eq_mulN (ha.arg (by simp)) hb
      · have h₂ : ¬ (f = S.inv ∧ A.length = 1) := by rw [hlen]; exact hnf
        rw [top_id S f A h₁ h₂, mtop_id S f A h₁]
        exact ⟨rfl, invFree_func h₂ hfree⟩

end Coincide

/-! ## Conservativity -/

/-- **Conservativity.**  On `inv`-free terms, equality modulo the DH group (AC and all
thirteen rules) is exactly equality modulo the DH monoid (AC and rules 1, 2, 3, 9). -/
theorem conservative (S : Symbols TSig) {s t : GTerm TSig} (hs : InvFree S.inv s)
    (ht : InvFree S.inv t) :
    EquationalEq (EquationalTheory.equations S) s t ↔ EquationalEq (DHMonoid.eqs S.toMonoid) s t := by
  rw [dhgNorm_isNormalizingFor S s t, DHMonoid.dhmNorm_isNormalizingFor S.toMonoid s t,
    (dhgNorm_eq_dhmNorm S s hs).1, (dhgNorm_eq_dhmNorm S t ht).1]

/-- Conservativity at the carriers: on `inv`-free terms the DH group carrier and the DH
monoid carrier decide the same term equality. -/
theorem theory_termEq_iff_monoid {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (syms : Symbols Sig.toGTermSignature) {s t : Sig.GTerm} (hs : InvFree syms.inv s)
    (ht : InvFree syms.inv t) :
    (theory Sig syms).TermEq s t ↔ (DHMonoid.theory Sig syms.toMonoid).TermEq s t := by
  rw [theory_termEq_iff, DHMonoid.theory_termEq_iff]
  exact conservative syms hs ht

end Tamalean.Metatheory.Theories.DHGroup
