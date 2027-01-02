module

public import Tamalean.Metatheory.Theories.DHGroup.Leaves
import Tamalean.Metatheory.Theory.BagCountSound
import Tamalean.Metatheory.Theory.DestructorMatchSound
import Tamalean.Metatheory.Theories.DHMonoid.NormalizeSpec

/-!
# Accessible products: what normalization does to their factors

Tamarin's normal-form conditions on the attacker's Diffie–Hellman steps rest on one fact about a
model's traces: the attacker knows, up to inverse, every factor of every product that a message
exposes (CSF'12, extended version, Lemma 13).  A product in an exponent is not exposed, since
nothing extracts an exponent.  This file is the algebra behind that fact, over the normalizer of
the DH group (`DHGroup.top`) and the layers a model puts on it.

* A position is **accessible** when no exponent lies on the way down to it (`Accessible`,
  the paper's Definition 2): the second argument of a binary `exp` is the one argument that is
  not.  An **accessible factor** of a term is an atom of the signed bag (`gflat`) of a product at
  an accessible position (`AFactor`, the paper's `afactors`, Definition 3).
* Signed bags and accessible factors (`afactor_gflat`, `gflat_afactor`, `afactor_of_gflat`): the
  factors of a term are atoms of its own bag, or factors of those atoms; an atom of a bag of two
  or more is a factor; and a factor of an atom of the bag is a factor of the term.
* The normalizer makes no factor (the paper's Lemmas 8 to 11, which are about rewriting steps,
  read off the normal forms instead): a product has the atoms of its two arguments' bags and
  their factors (`afactor_gmul`), an inverse and an exponentiation the factors of their first
  argument (`afactor_ginv`, `afactor_expTop`).  So away from a product the normalizing
  constructor has the **accessible-factor law** (`AFactorsClosed`, `top_afactorsClosed`): a factor
  of the result is a factor of an argument.
* The law survives the layer of a model's equations (`AFactorsClosed.withDestructors`): a
  destructor returns a subterm that sits below constructors of the model, an accessible position,
  and a ground result has no product.
* A normal form with a signed atom is that atom, its inverse, or has it as a factor
  (`DHCarrier.factor_cases`): what makes "known up to inverse" the right reading of a factor of a
  product of two known terms.

`FactorCarrier` states the law of a registry's carrier, and holds of every carrier the frontend
builds over the DH group (`OverDH.factorCarrier`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Theories.DHGroup
open Tamalean.Engine.Theories Tamalean.Engine.Theories.DHGroup

open Tamalean.Engine.Theories.DHGroup
open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Sorted Tamalean.Engine.Sorted
  Tamalean.Metatheory.Normalization Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.Xor (encode)
open Tamalean.Engine.Theories.DHMonoid (expTop)
open Tamalean.Metatheory.Theories.DHMonoid (expTop_one expTop_neutral expTop_exp expTop_other)

variable {TSig : GTermSignature} [Destructors TSig]

/-! ## Accessible positions -/

/-- The arguments of an application that are not exponents: all of them, except the second of a
binary `exp`.  Of terms, and of the patterns of a rule. -/
@[expose] def accArgs {α : Type} (exp f : TSig.FunSym) : List α → List α
  | [b, e] => if f = exp then [b] else [b, e]
  | args => args

theorem accArgs_subset {α : Type} {exp f : TSig.FunSym} {args : List α} {a : α}
    (h : a ∈ accArgs exp f args) : a ∈ args := by
  match args, h with
  | [], h => exact h
  | [_], h => exact h
  | [b, e], h =>
      simp only [accArgs] at h
      split at h
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp h))
      · exact h
  | _ :: _ :: _ :: _, h => exact h

theorem accArgs_of_ne {α : Type} {exp f : TSig.FunSym} (h : f ≠ exp) (args : List α) :
    accArgs exp f args = args := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [b, e] => simp [accArgs, h]
  | _ :: _ :: _ :: _ => rfl

@[simp] theorem accArgs_exp {α : Type} (exp : TSig.FunSym) (b e : α) :
    accArgs exp exp [b, e] = [b] := by
  simp [accArgs]

/-- The arguments that are not exponents, of a list of images. -/
theorem accArgs_map {α β : Type} (exp f : TSig.FunSym) (g : α → β) (args : List α) :
    accArgs exp f (args.map g) = (accArgs exp f args).map g := by
  match args with
  | [] => rfl
  | [_] => rfl
  | [b, e] => by_cases h : f = exp <;> simp [accArgs, h]
  | _ :: _ :: _ :: _ => rfl

/-- `p` is at an **accessible position** of `t`: no exponent lies on the way down to it
(CSF'12, extended version, Definition 2). -/
inductive Accessible (exp : TSig.FunSym) : GTerm TSig → GTerm TSig → Prop
  | refl (t : GTerm TSig) : Accessible exp t t
  | arg {p a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)} :
      a ∈ accArgs exp f args → Accessible exp p a → Accessible exp p (.func f args)

theorem Accessible.trans {exp : TSig.FunSym} {p q t : GTerm TSig} (h₁ : Accessible exp p q)
    (h₂ : Accessible exp q t) : Accessible exp p t := by
  induction h₂ with
  | refl => exact h₁
  | arg ha _ ih => exact .arg ha ih

/-- Below an application, an accessible position runs through an argument that is no exponent. -/
theorem accessible_func {exp : TSig.FunSym} {p : GTerm TSig} {f : TSig.FunSym}
    {args : List (GTerm TSig)} (h : Accessible exp p (.func f args)) :
    p = .func f args ∨ ∃ a ∈ accArgs exp f args, Accessible exp p a := by
  cases h with
  | refl => exact .inl rfl
  | arg ha h => exact .inr ⟨_, ha, h⟩

theorem not_accessible_nullary {exp c : TSig.FunSym} {u : GTerm TSig} (hu : u ≠ .func c []) :
    ¬ Accessible exp u (.func c []) := by
  intro h
  cases h with
  | refl => exact hu rfl
  | arg ha _ => cases ha

/-! ## Accessible factors -/

/-- **An accessible factor** of `t`: an atom of the signed bag of a product at an accessible
position of `t` (the paper's `afactors`, Definition 3). -/
@[expose] def AFactor (S : Symbols TSig) (u t : GTerm TSig) : Prop :=
  ∃ a b, Accessible S.exp (.func S.mult [a, b]) t ∧
    InBag u (gflat S.mult S.inv S.one (.func S.mult [a, b]))

section Factors

variable {S : Symbols TSig}

/-- A factor of an argument that is no exponent is a factor of the application. -/
theorem AFactor.arg {u a : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (ha : a ∈ accArgs S.exp f args) (h : AFactor S u a) : AFactor S u (.func f args) :=
  let ⟨x, y, hacc, hu⟩ := h
  ⟨x, y, .arg ha hacc, hu⟩

/-- A factor of a term at an accessible position is a factor of the whole. -/
theorem AFactor.of_accessible {u p t : GTerm TSig} (hp : Accessible S.exp p t)
    (h : AFactor S u p) : AFactor S u t :=
  let ⟨x, y, hacc, hu⟩ := h
  ⟨x, y, hacc.trans hp, hu⟩

/-- The factors of an application: the atoms of its bag, if it is a product, and the factors of
its arguments that are no exponents. -/
theorem afactor_func {u : GTerm TSig} {f : TSig.FunSym} {args : List (GTerm TSig)}
    (h : AFactor S u (.func f args)) :
    (∃ a b, f = S.mult ∧ args = [a, b] ∧
        InBag u (gflat S.mult S.inv S.one (.func S.mult [a, b]))) ∨
      ∃ a ∈ accArgs S.exp f args, AFactor S u a := by
  obtain ⟨x, y, hacc, hu⟩ := h
  rcases accessible_func hacc with heq | ⟨a, ha, hacc'⟩
  · injection heq with hf hargs
    exact .inl ⟨x, y, hf.symm, hargs.symm, hu⟩
  · exact .inr ⟨a, ha, x, y, hacc', hu⟩

theorem not_afactor_fresh (u : GTerm TSig) (n : Nat) : ¬ AFactor S u (.fresh n) := by
  rintro ⟨x, y, hacc, -⟩
  cases hacc

theorem not_afactor_const (u : GTerm TSig) (c : String) : ¬ AFactor S u (.const c) := by
  rintro ⟨x, y, hacc, -⟩
  cases hacc

/-- A constant symbol has no factor. -/
theorem not_afactor_nil (u : GTerm TSig) (f : TSig.FunSym) : ¬ AFactor S u (.func f []) := by
  intro h
  rcases afactor_func h with ⟨a, b, -, hargs, -⟩ | ⟨a, ha, -⟩
  · cases hargs
  · cases ha

theorem afactor_mult {u a b : GTerm TSig} :
    AFactor S u (.func S.mult [a, b]) ↔
      InBag u (gflat S.mult S.inv S.one (.func S.mult [a, b])) ∨ AFactor S u a ∨
        AFactor S u b := by
  constructor
  · intro h
    rcases afactor_func h with ⟨x, y, -, hargs, hu⟩ | ⟨c, hc, hu⟩
    · obtain ⟨rfl, rfl⟩ : a = x ∧ b = y := by simpa using hargs
      exact .inl hu
    · rw [accArgs_of_ne S.exp_ne_mult.symm] at hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact .inr (.inl hu)
      · exact .inr (.inr hu)
  · rintro (h | h | h)
    · exact ⟨a, b, .refl _, h⟩
    · exact h.arg (by rw [accArgs_of_ne S.exp_ne_mult.symm]; simp)
    · exact h.arg (by rw [accArgs_of_ne S.exp_ne_mult.symm]; simp)

theorem afactor_inv {u a : GTerm TSig} : AFactor S u (.func S.inv [a]) ↔ AFactor S u a := by
  constructor
  · intro h
    rcases afactor_func h with ⟨x, y, -, hargs, -⟩ | ⟨c, hc, hu⟩
    · cases hargs
    · rw [List.mem_singleton.mp hc] at hu
      exact hu
  · exact fun h => h.arg (List.mem_singleton_self _)

/-- The factors of an exponentiation are those of its base. -/
theorem afactor_exp {u b e : GTerm TSig} : AFactor S u (.func S.exp [b, e]) ↔ AFactor S u b := by
  constructor
  · intro h
    rcases afactor_func h with ⟨x, y, hf, -, -⟩ | ⟨c, hc, hu⟩
    · exact absurd hf S.exp_ne_mult
    · rw [accArgs_exp, List.mem_singleton] at hc
      rw [hc] at hu
      exact hu
  · exact fun h => h.arg (by rw [accArgs_exp]; exact List.mem_singleton_self _)

/-! ## Signed bags and accessible factors -/

theorem inBag_gadd_left {v : GTerm TSig} {X : SBag TSig} (h : InBag v X) (Y : SBag TSig) :
    InBag v (gadd X Y) :=
  h.imp (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h)

theorem inBag_gadd_right {v : GTerm TSig} {Y : SBag TSig} (X : SBag TSig) (h : InBag v Y) :
    InBag v (gadd X Y) :=
  h.imp (fun h => List.mem_append_right _ h) (fun h => List.mem_append_right _ h)

/-- **The factors of a term are atoms of its signed bag, or factors of those atoms.** -/
theorem afactor_gflat {u : GTerm TSig} : ∀ t : GTerm TSig, AFactor S u t →
    InBag u (gflat S.mult S.inv S.one t) ∨
      ∃ v, InBag v (gflat S.mult S.inv S.one t) ∧ AFactor S u v := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b iha ihb =>
      intro h
      rw [gflat_mult]
      rcases afactor_mult.mp h with h | h | h
      · rw [gflat_mult] at h
        exact .inl h
      · rcases iha h with h | ⟨v, hv, hu⟩
        · exact .inl (inBag_gadd_left h _)
        · exact .inr ⟨v, inBag_gadd_left hv _, hu⟩
      · rcases ihb h with h | ⟨v, hv, hu⟩
        · exact .inl (inBag_gadd_right _ h)
        · exact .inr ⟨v, inBag_gadd_right _ hv, hu⟩
  | neg a iha =>
      intro h
      rw [gflat_inv]
      rcases iha (afactor_inv.mp h) with h | ⟨v, hv, hu⟩
      · exact .inl h.symm
      · exact .inr ⟨v, hv.symm, hu⟩
  | unit => exact fun h => absurd h (not_afactor_nil _ _)
  | atom t ht =>
      intro h
      rw [gflat_atom ht]
      exact .inr ⟨t, .inl (List.mem_singleton_self _), h⟩

/-- **An atom of a signed bag of two or more is a factor**: such a term is a product, or the
inverse of one. -/
theorem gflat_afactor {u : GTerm TSig} : ∀ t : GTerm TSig,
    InBag u (gflat S.mult S.inv S.one t) →
    2 ≤ (gflat S.mult S.inv S.one t).1.length + (gflat S.mult S.inv S.one t).2.length →
    AFactor S u t := by
  intro t
  induction t using gInduction (mult := S.mult) (inv := S.inv) (one := S.one) with
  | mul a b _ _ => exact fun h _ => ⟨a, b, .refl _, h⟩
  | neg a iha =>
      intro h hlen
      rw [gflat_inv] at h hlen
      exact afactor_inv.mpr (iha h.symm (by simpa [Nat.add_comm] using hlen))
  | unit => intro h; rw [gflat_one] at h; simp [InBag] at h
  | atom t ht => intro _ hlen; rw [gflat_atom ht] at hlen; simp at hlen

/-- An atom of the signed bag of a term is at an accessible position of it, when neither the
product nor the inverse is `exp`. -/
theorem accessible_of_inBag {exp mult inv one : TSig.FunSym} (hmult : mult ≠ exp)
    (hinv : inv ≠ exp) :
    ∀ {t v : GTerm TSig}, InBag v (gflat mult inv one t) → Accessible exp v t := by
  intro t
  induction t using gInduction (mult := mult) (inv := inv) (one := one) with
  | mul a b iha ihb =>
      intro v hv
      rw [gflat_mult] at hv
      rcases inBag_gadd hv with h | h
      · exact .arg (by rw [accArgs_of_ne hmult]; simp) (iha h)
      · exact .arg (by rw [accArgs_of_ne hmult]; simp) (ihb h)
  | neg a iha =>
      intro v hv
      rw [gflat_inv] at hv
      exact .arg (by rw [accArgs_of_ne hinv]; simp) (iha hv.symm)
  | unit => intro v hv; rw [gflat_one] at hv; simp [InBag] at hv
  | atom t ht =>
      intro v hv
      rw [gflat_atom ht] at hv
      rcases hv with hv | hv
      · rw [List.mem_singleton.mp hv]; exact .refl _
      · simp at hv

/-- **A factor of an atom of the signed bag is a factor of the term**: the way down to a signed
atom runs through `mult` and `inv`, never through an exponent. -/
theorem afactor_of_gflat {u v : GTerm TSig} : ∀ t : GTerm TSig,
    InBag v (gflat S.mult S.inv S.one t) → AFactor S u v → AFactor S u t :=
  fun _ hv hu => hu.of_accessible (accessible_of_inBag S.exp_ne_mult.symm S.exp_ne_inv.symm hv)

/-! ## Exponents in a signed bag -/

/-- An atom of a reduced signed bag has a non-zero exponent in it… -/
theorem gcoef_ne_zero {X : SBag TSig} (hX : Reduced X) {v : GTerm TSig} (hv : InBag v X) :
    gcoef v X ≠ 0 := by
  have hd := hX.disjoint v
  rcases hv with hv | hv
  · have := List.count_pos_iff.mpr hv
    simp only [gcoef]
    omega
  · have := List.count_pos_iff.mpr hv
    simp only [gcoef]
    omega

/-- …and what has a non-zero exponent in a signed bag is an atom of it. -/
theorem inBag_of_gcoef {X : SBag TSig} {v : GTerm TSig} (h : gcoef v X ≠ 0) : InBag v X := by
  simp only [gcoef] at h
  by_cases h1 : 0 < List.count v X.1
  · exact .inl (List.count_pos_iff.mp h1)
  · exact .inr (List.count_pos_iff.mp (by omega))

/-- **Two signed bags that are the same quotient have equal signed encodings**, in every theory
with the group laws: both equal the normal form of their exponents. -/
theorem eq_senc_of_cross {E : Equations TSig} {mult inv one : TSig.FunSym}
    (h : HasGroup E mult inv one) {X Y : SBag TSig} (hp : (X.1 ++ Y.2).Perm (X.2 ++ Y.1)) :
    EquationalEq E (senc mult inv one X) (senc mult inv one Y) := by
  have hc : ∀ x, gcoef x X = gcoef x Y := by
    intro x
    have := hp.count_eq x
    simp only [List.count_append] at this
    simp only [gcoef]
    omega
  exact (eq_senc_gNF h X).trans
    (gNF_congr (mult := mult) (inv := inv) (one := one) hc ▸ (eq_senc_gNF h Y).symm)

/-! ## Normal forms -/

/-- Cancellation removes atoms. -/
theorem length_cancelCommon : ∀ P Q : List (GTerm TSig),
    (cancelCommon P Q).1.length + (cancelCommon P Q).2.length ≤ P.length + Q.length
  | [], Q => by simp [cancelCommon]
  | p :: ps, Q => by
      by_cases hp : p ∈ Q
      · have ih := length_cancelCommon ps (Q.erase p)
        have := List.length_erase_of_mem hp
        have : 0 < Q.length := List.length_pos_of_mem hp
        simp only [cancelCommon, ite_eq_left hp, List.length_cons]
        omega
      · have ih := length_cancelCommon ps Q
        simp only [cancelCommon, ite_eq_right hp, List.length_cons]
        omega

theorem length_nfPair (X : SBag TSig) :
    (nfPair X).1.length + (nfPair X).2.length ≤ X.1.length + X.2.length := by
  simp only [nfPair, (perm_insertAll_nil _).length_eq]
  exact length_cancelCommon X.1 X.2

/-- **The factors of a Lankford normal form**: the atoms of its bag, if they are two or more, and
their factors. -/
theorem afactor_genc {P Q : List (GTerm TSig)}
    (hP : ∀ v ∈ P, IsGAtom S.mult S.inv S.one v) (hQ : ∀ v ∈ Q, IsGAtom S.mult S.inv S.one v)
    {u : GTerm TSig} (h : AFactor S u (genc S.mult S.inv S.one P Q)) :
    (InBag u (P, Q) ∧ 2 ≤ P.length + Q.length) ∨ ∃ v, InBag v (P, Q) ∧ AFactor S u v := by
  by_cases hlen : 2 ≤ P.length + Q.length
  · rcases afactor_gflat _ h with h | ⟨v, hv, hu⟩
    · rw [gflat_genc hP hQ] at h
      exact .inl ⟨h, hlen⟩
    · rw [gflat_genc hP hQ] at hv
      exact .inr ⟨v, hv, hu⟩
  · match P, Q, h, hlen with
    | [], [], h, _ => exact absurd h (not_afactor_nil _ _)
    | [p], [], h, _ => exact .inr ⟨p, .inl (List.mem_singleton_self _), h⟩
    | [], [q], h, _ =>
        exact .inr ⟨q, .inr (List.mem_singleton_self _),
          afactor_inv.mp (show AFactor S u (.func S.inv [q]) from h)⟩
    | _ :: _ :: _, _, _, hlen => simp only [List.length_cons] at hlen; omega
    | _ :: _, _ :: _, _, hlen => simp only [List.length_cons] at hlen; omega
    | _, _ :: _ :: _, _, hlen => simp only [List.length_cons] at hlen; omega

/-- …and of the normal form of a signed bag of atoms: cancellation only removes atoms. -/
theorem afactor_gNF {X : SBag TSig} (hX : ∀ v, InBag v X → IsGAtom S.mult S.inv S.one v)
    {u : GTerm TSig} (h : AFactor S u (gNF S.mult S.inv S.one X)) :
    (InBag u X ∧ 2 ≤ X.1.length + X.2.length) ∨ ∃ v, InBag v X ∧ AFactor S u v := by
  rw [gNF_def] at h
  rcases afactor_genc (fun v hv => hX v (mem_nfPair (.inl hv)))
      (fun v hv => hX v (mem_nfPair (.inr hv))) h with ⟨hu, hlen⟩ | ⟨v, hv, hu⟩
  · exact .inl ⟨mem_nfPair hu, Nat.le_trans hlen (length_nfPair X)⟩
  · exact .inr ⟨v, mem_nfPair hv, hu⟩

/-- **A product makes no factor but the atoms of its arguments** (the multiplication case of the
paper's Lemma 13): a factor of `gmul a b` is an atom of the bag of `a` or of `b`, or a factor of
one of them. -/
theorem afactor_gmul {u a b : GTerm TSig} (h : AFactor S u (gmul S.mult S.inv S.one a b)) :
    InBag u (gflat S.mult S.inv S.one a) ∨ InBag u (gflat S.mult S.inv S.one b) ∨
      AFactor S u a ∨ AFactor S u b := by
  unfold gmul at h
  rcases afactor_gNF (atoms_gadd_gflat a b) h with ⟨hu, -⟩ | ⟨v, hv, hu⟩
  · exact (inBag_gadd hu).elim .inl (fun h => .inr (.inl h))
  · rcases inBag_gadd hv with hv | hv
    · exact .inr (.inr (.inl (afactor_of_gflat a hv hu)))
    · exact .inr (.inr (.inr (afactor_of_gflat b hv hu)))

/-- The signed atoms of a product are atoms of its two arguments. -/
theorem inBag_gflat_gmul {u a b : GTerm TSig}
    (h : InBag u (gflat S.mult S.inv S.one (gmul S.mult S.inv S.one a b))) :
    InBag u (gflat S.mult S.inv S.one a) ∨ InBag u (gflat S.mult S.inv S.one b) := by
  unfold gmul at h
  rw [gflat_gNF (atoms_gadd_gflat a b)] at h
  exact inBag_gadd (mem_nfPair h)

/-- The signed atoms of an inverse are those of its argument. -/
theorem inBag_gflat_ginv {u a : GTerm TSig}
    (h : InBag u (gflat S.mult S.inv S.one (ginv S.mult S.inv S.one a))) :
    InBag u (gflat S.mult S.inv S.one a) := by
  unfold ginv at h
  rw [gflat_gNF (atoms_swap_gflat a)] at h
  exact (mem_nfPair h).symm

/-- **An inverse makes no factor.** -/
theorem afactor_ginv {u a : GTerm TSig} (h : AFactor S u (ginv S.mult S.inv S.one a)) :
    AFactor S u a := by
  unfold ginv at h
  rcases afactor_gNF (atoms_swap_gflat a) h with ⟨hu, hlen⟩ | ⟨v, hv, hu⟩
  · exact gflat_afactor a hu.symm (by simpa [Nat.add_comm] using hlen)
  · exact afactor_of_gflat a hv.symm hu

/-- Below `exp`'s layer on a base, a term that is neither a binary `exp` nor `neutral` is at an
accessible position of the base. -/
theorem accessible_expTop {exp one neutral : TSig.FunSym}
    {mul : GTerm TSig → GTerm TSig → GTerm TSig} {u b e : GTerm TSig}
    (hu₁ : ¬ Spine.IsApp exp u) (hu₂ : u ≠ .func neutral [])
    (h : Accessible exp u (expTop exp one neutral mul b e)) : Accessible exp u b := by
  have hexp : ∀ {x y : GTerm TSig}, Accessible exp u (.func exp [x, y]) → Accessible exp u x := by
    intro x y hxy
    rcases accessible_func hxy with he | ⟨a, ha, hua⟩
    · exact absurd ⟨x, y, he⟩ hu₁
    · rw [accArgs_exp, List.mem_singleton] at ha
      exact ha ▸ hua
  by_cases he : e = .func one []
  · subst he
    rwa [expTop_one] at h
  by_cases hb : b = .func neutral []
  · subst hb
    rw [expTop_neutral he] at h
    exact absurd h (not_accessible_nullary hu₂)
  by_cases hna : Spine.IsApp exp b
  · obtain ⟨b', e', rfl⟩ := hna
    have hb' : Accessible exp b' (.func exp [b', e']) := .arg (by simp) (.refl b')
    rw [expTop_exp he] at h
    split at h
    · exact h.trans hb'
    · exact (hexp h).trans hb'
  · rw [expTop_other he hb hna] at h
    exact hexp h

/-- **An exponentiation has the factors of its base**, whatever the product of exponents: the
exponent layer returns its base, the base's base, `DH-neutral`, or an `exp` node over one of the
two. -/
theorem afactor_expTop {mul : GTerm TSig → GTerm TSig → GTerm TSig} {u b e : GTerm TSig}
    (h : AFactor S u (expTop S.exp S.one S.neutral mul b e)) : AFactor S u b := by
  obtain ⟨x, y, hacc, hu⟩ := h
  refine ⟨x, y, accessible_expTop ?_ (by simp) hacc, hu⟩
  rintro ⟨_, _, he⟩
  exact S.exp_ne_mult (GTerm.func.inj he).1.symm

/-- …and keeps them all: a factor of the base is a factor of the exponentiation. -/
theorem afactor_expTop_base {mul : GTerm TSig → GTerm TSig → GTerm TSig} {u b : GTerm TSig}
    (e : GTerm TSig) (h : AFactor S u b) :
    AFactor S u (expTop S.exp S.one S.neutral mul b e) := by
  by_cases he : e = .func S.one []
  · subst he; rwa [expTop_one]
  by_cases hb : b = .func S.neutral []
  · subst hb; exact absurd h (not_afactor_nil _ _)
  by_cases hna : Spine.IsApp S.exp b
  · obtain ⟨b', e', rfl⟩ := hna
    rw [expTop_exp he]
    split
    · exact afactor_exp.mp h
    · exact afactor_exp.mpr (afactor_exp.mp h)
  · rw [expTop_other he hb hna]
    exact afactor_exp.mpr h

/-! ## The accessible-factor law -/

/-- **The accessible-factor law** for a normalizing constructor: away from a product, a factor of
the result is a factor of an argument. -/
def AFactorsClosed (S : Symbols TSig) (top : NormConstructor TSig) : Prop :=
  ∀ (f : TSig.FunSym) (args : List (GTerm TSig)) (u : GTerm TSig),
    ¬ (f = S.mult ∧ args.length = 2) → AFactor S u (top f args) → ∃ a ∈ args, AFactor S u a

variable (S)

/-- **The DH normalizer makes no accessible factor away from a product.**  No hypothesis on the
arguments. -/
theorem top_afactorsClosed : AFactorsClosed S (top S) := by
  intro f args u hf hu
  by_cases he : f = S.exp ∧ args.length = 2
  · obtain ⟨rfl, hl⟩ := he
    match args, hl with
    | [a, b], _ =>
        rw [top_exp] at hu
        exact ⟨a, by simp, afactor_expTop hu⟩
  · by_cases hi : f = S.inv ∧ args.length = 1
    · obtain ⟨rfl, hl⟩ := hi
      match args, hl with
      | [a], _ =>
          rw [top_inv] at hu
          exact ⟨a, by simp, afactor_ginv hu⟩
    · rw [top_id S f args (fun h => h.1.elim (fun hm => hf ⟨hm, h.2⟩) (fun hx => he ⟨hx, h.2⟩))
        hi] at hu
      rcases afactor_func hu with ⟨a, b, hm, hargs, -⟩ | ⟨a, ha, hu⟩
      · exact absurd ⟨hm, by rw [hargs]; rfl⟩ hf
      · exact ⟨a, accArgs_subset ha, hu⟩

theorem rtheory_afactorsClosed : AFactorsClosed S (rtheory S).top := by
  rw [rtheory_top]; exact top_afactorsClosed S

variable {S}

/-! ### Through a layer of destructor equations -/

/-- A variable of a constructor pattern sits at an accessible position of every instance: the
symbols above it are foreign to the theory, so none is `exp`. -/
theorem accessible_eval_of_mem_metas {exp : TSig.FunSym} {isOpaque hasRule : TSig.FunSym → Bool}
    (hexp : isOpaque exp = false) (τ : TermValuation TSig) :
    ∀ {p : GTermPattern TSig} {x : TermMetaId}, patConstructor isOpaque hasRule p = true →
      x ∈ p.metas → Accessible exp (τ x) (p.eval τ) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro x _ hx
      simp only [GTermPattern.metas_metaVar, List.mem_singleton] at hx
      subst hx
      exact .refl _
  | fresh _ | const _ => intro x _ hx; simp at hx
  | func f ps ih =>
      intro x hp hx
      simp only [patConstructor, Bool.and_eq_true] at hp
      obtain ⟨⟨hf, -⟩, hps⟩ := hp
      simp only [GTermPattern.metas_func, List.mem_flatMap] at hx
      obtain ⟨q, hq, hxq⟩ := hx
      rw [GTermPattern.eval_func]
      refine .arg ?_ (ih q hq (patConstructorList_iff.mp hps q hq) hxq)
      rw [accArgs_of_ne (fun h => by rw [h, hexp] at hf; cases hf)]
      exact List.mem_map_of_mem hq

/-- **The law survives the layer of a model's equations**: a destructor returns a variable of a
constructor pattern its argument matched, a term at an accessible position of that argument, and a
ground equation returns a public constant or a constant symbol, which has no product. -/
theorem AFactorsClosed.withDestructors {R : RTheory TSig} {D : DestructorRules TSig}
    (hd : D.DisjointFrom R) (hexp : R.isOpaque S.exp = false) (h : AFactorsClosed S R.top) :
    AFactorsClosed S (destrTop R D) := by
  intro f args u hf hu
  cases hr : D.ruleFor f with
  | none => rw [destrTop_of_none R D hr] at hu; exact h f args u hf hu
  | some r =>
      obtain ⟨hmem, -⟩ := D.ruleFor_some hr
      cases hm : dmatchList r.args args [] with
      | none => rw [destrTop_of_nomatch R D hr hm] at hu; exact h f args u hf hu
      | some σ =>
          rw [destrTop_of_match R D hr hm] at hu
          rcases D.rhs_cases hmem with ⟨x, hrhs, p, hp, hx⟩ | hg
          · have hargs := dmatchList_sound hm σ (DBind.Extends.refl σ)
            rw [hrhs, GTermPattern.eval_metaVar] at hu
            exact ⟨p.eval (DBind.toVal σ), hargs ▸ List.mem_map_of_mem hp,
              hu.of_accessible (accessible_eval_of_mem_metas hexp _
                (patConstructorList_iff.mp (hd.args_constructor r hmem) p hp) hx)⟩
          · rcases GRewriteRule.publicGround_cases hg with ⟨s, hs⟩ | ⟨c, hc⟩
            · rw [hs] at hu; exact absurd hu (not_afactor_const _ _)
            · rw [hc] at hu; exact absurd hu (not_afactor_nil _ _)

end Factors

/-! ## Carriers -/

section Carrier

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **A carrier of the DH group with the accessible-factor law**: it normalizes at `exp`, `mult`
and `inv` as the DH group does (`DHCarrier`), away from a product a factor of a normal form is
a factor of the normal form of an argument, and its AC canonicalization is the AC engine at
`mult` (`acCanon`), which the normal-form condition of a construction at `mult` reads. -/
structure FactorCarrier (T : GTheory Sig) (S : Symbols Sig.toGTermSignature) : Prop where
  dh : DHCarrier T S.exp S.mult S.inv S.one S.neutral
  closed : ∀ (f : Sig.FunSym) (args : List Sig.GTerm) (u : Sig.GTerm),
    ¬ (f = S.mult ∧ args.length = 2) → AFactor S u (T.normTerm (.func f args)) →
      ∃ a ∈ args, AFactor S u (T.normTerm a)
  acCanon : ∀ t, T.acCanon t = AC.acNorm (AC.acSpec₁ S.mult) t

/-- **The carrier of a rewrite theory over the DH group has the law** when its normalizing
constructor does and `mult` is its only AC symbol. -/
theorem OverDH.factorCarrier {R : RTheory Sig.toGTermSignature}
    {S : Symbols Sig.toGTermSignature} (h : OverDH R S) (hac : R.ac = AC.acSpec₁ S.mult)
    (hc : AFactorsClosed S R.top) :
    FactorCarrier (GTheory.ofRTheory (Sig := Sig) R) S where
  dh := h.dhCarrier
  closed f args u hf hu := by
    change AFactor S u (norm R.top (.func f args)) at hu
    rw [norm_func] at hu
    obtain ⟨c, hcm, hu⟩ := hc f _ u (by simpa using hf) hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hcm
    exact ⟨a, ha, hu⟩
  acCanon t := by
    show AC.acNorm R.ac t = _
    rw [hac]

/-- **Tamarin's full DH theory with a model's equations** has the law: the carrier of a model over
`diffie-hellman`, with or without ground equations. -/
theorem FactorCarrier.withDestructors (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S)) :
    FactorCarrier (GTheory.ofRTheory (Sig := Sig) (RTheory.withDestructors (rtheory S) D hc hd))
      S :=
  ((rtheory_overDH S).withDestructors D hc hd).factorCarrier rfl
    ((rtheory_afactorsClosed S).withDestructors hd ((rtheory_overDH S).inTheory _ (.inl rfl)))

namespace DHCarrier

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

/-- A normal form headed by `mult` or `inv` is the Lankford normal form of its own signed bag. -/
theorem eq_genc_gflat (h : DHCarrier T e m i o n) {f : Sig.FunSym} {args : List Sig.GTerm}
    (hf : (f = m ∧ args.length = 2) ∨ (f = i ∧ args.length = 1))
    (ht : T.normTerm (.func f args) = .func f args) :
    (.func f args : Sig.GTerm) =
      genc m i o (gflat m i o (.func f args)).1 (gflat m i o (.func f args)).2 := by
  have key : ∃ X : SBag Sig.toGTermSignature, (∀ v, InBag v X → IsGAtom m i o v) ∧
      (.func f args : Sig.GTerm) = gNF m i o X := by
    rcases hf with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
    · match args, hl with
      | [a, b], _ => exact ⟨_, atoms_gadd_gflat _ _, by rw [← ht, h.mul_eq]; rfl⟩
    · match args, hl with
      | [a], _ => exact ⟨_, atoms_swap_gflat _, by rw [← ht, h.inv_eq]; rfl⟩
  obtain ⟨X, hX, heq⟩ := key
  rw [heq, gflat_gNF hX]
  rfl

/-- **The signed bag of a normal form is reduced**: a product and an inverse are normal forms
of bags, and anything else is one atom, or none. -/
theorem reduced_gflat (h : DHCarrier T e m i o n) {t : Sig.GTerm} (ht : T.normTerm t = t) :
    Reduced (gflat m i o t) := by
  have single : ∀ x : Sig.GTerm, Reduced (([x], []) : SBag Sig.toGTermSignature) := fun x =>
    reduced_of_sorted_nil (sorted_cons.mpr ⟨by simp, sorted_nil⟩)
  induction t using gInduction (mult := m) (inv := i) (one := o) with
  | mul a b _ _ =>
      rw [← ht, h.mul_eq, gmul, gflat_gNF (atoms_gadd_gflat _ _)]
      exact reduced_nfPair _
  | neg a _ =>
      rw [← ht, h.inv_eq, ginv, gflat_gNF (atoms_swap_gflat _)]
      exact reduced_nfPair _
  | unit => rw [gflat_one]; exact reduced_of_sorted_nil sorted_nil
  | atom t hat => rw [gflat_atom hat]; exact single t

/-- **A normal form with a signed atom is that atom, its inverse, or has it as a factor.** -/
theorem factor_cases (h : DHCarrier T e m i o n) : ∀ {t u : Sig.GTerm}, T.normTerm t = t →
    InBag u (gflat m i o t) → t = u ∨ t = .func i [u] ∨ AFactor h.syms u t := by
  intro t u ht hu
  by_cases hlen : 2 ≤ (gflat m i o t).1.length + (gflat m i o t).2.length
  · exact .inr (.inr (gflat_afactor (S := h.syms) t hu hlen))
  -- a bag of one atom: the normal form is the atom, or its inverse
  have hone : ∀ {f : Sig.FunSym} {args : List Sig.GTerm}, t = .func f args →
      ((f = m ∧ args.length = 2) ∨ (f = i ∧ args.length = 1)) → t = u ∨ t = .func i [u] := by
    intro f args heq hf
    subst heq
    have hg := h.eq_genc_gflat hf ht
    generalize gflat m i o (.func f args) = X at hu hlen hg
    obtain ⟨P, Q⟩ := X
    match P, Q, hu, hlen with
    | [p], [], hu, _ =>
        rcases hu with hu | hu
        · rw [List.mem_singleton.mp hu]; exact .inl hg
        · simp at hu
    | [], [q], hu, _ =>
        rcases hu with hu | hu
        · simp at hu
        · rw [List.mem_singleton.mp hu]; exact .inr hg
    | [], [], hu, _ => simp [InBag] at hu
    | _ :: _ :: _, _, _, hlen => simp only [List.length_cons] at hlen; omega
    | _ :: _, _ :: _, _, hlen => simp only [List.length_cons] at hlen; omega
    | _, _ :: _ :: _, _, hlen => simp only [List.length_cons] at hlen; omega
  cases t with
  | metaVar e => exact e.elim
  | fresh k =>
      rcases hu with hu | hu
      · exact .inl (List.mem_singleton.mp hu).symm
      · simp [gflat] at hu
  | const c =>
      rcases hu with hu | hu
      · exact .inl (List.mem_singleton.mp hu).symm
      · simp [gflat] at hu
  | func f args =>
      by_cases h₁ : f = m ∧ args.length = 2
      · exact (hone rfl (.inl h₁)).imp id .inl
      by_cases h₂ : f = i ∧ args.length = 1
      · exact (hone rfl (.inr h₂)).imp id .inl
      by_cases h₃ : f = o ∧ args = []
      · obtain ⟨rfl, rfl⟩ := h₃
        rw [gflat_one] at hu
        simp [InBag] at hu
      · rw [gflat_atom (isGAtom_func h₁ h₂ h₃)] at hu
        rcases hu with hu | hu
        · exact .inl (List.mem_singleton.mp hu).symm
        · simp at hu

end DHCarrier

end Carrier

end Tamalean.Metatheory.Theories.DHGroup
