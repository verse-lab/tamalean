import Tamalean.Theories.DHGroup.Theory
import Tamalean.Theories.DHGroup.LeafAttr
import Tamalean.Core.Proof.Leaves.Lemmas
import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Core.Theory.GroundLayerSound

/-!
# The Diffie–Hellman group's lemmas for the leaf tactics

A realized leaf mentions a DH term as `T.normTerm (.func exp [b, x])`, which `grind` sees as an
uninterpreted function.  Two kinds of contradiction need the theory:

* two terms **equal** modulo the theory, such as Alice's key `(g^y)^x` and Bob's `(g^x)^y`: the
  tower law `(b^x)^y = b^(x·y)` (`dh_tower`) and the commutativity of `mult`, which `grind`'s AC
  module provides on `mult`'s normal form (`Leaf.opN`, `Leaf.ACAt`);
* two terms **distinct** modulo the theory, by facts of the normal form: an `exp` node over an
  atom base is that node unless its exponent is `one` (`dh_exp_atom`), and the integer
  coefficient of a fresh name in a product is the sum of its coefficients in the factors, its
  negation in an inverse, zero in `one` (`dh_coef_*`, the coefficient map of the exponent group,
  `DHGroup.coef`): so `(g^y₁)^x₁` and `(g^y₂)^x₂` differ when `y₁` is neither `y₂` nor `x₂`.

Everything reads the carrier through one fact, `DHCarrier T exp mult inv one neutral`: the
carrier is sound for the DH group's equations, normalizes at `exp`, `mult` and `inv` as the DH
group's normalizing constructor does, and fixes atoms.  It holds for every carrier the frontend
builds over the DH group, with the model's destructor and ground equations layered on
(`OverDH`, `OverDH.dhCarrier`), from the theory's certificate.  `leafTheory` packages it, with
`ACAt` at `mult` and the instances of `opN`, as the `Leaf.LeafTheory` instance the frontend
emits for a model; each lemma starts its pattern with the fact, so it fires only on such a leaf.
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Refutation.Leaf
open Tamalean.Theories.DHMonoid (expTop expTop_other)

variable {Sig : GProtocolSignature}

/-! ## The carrier's facts -/

/-- **A carrier of the DH group at five symbols**, as the leaf lemmas read it: it is sound for
the DH group's equations, it normalizes at `exp`, `mult` and `inv` as the DH group's normalizing
constructor does on normalized arguments, and it fixes atoms. -/
structure DHCarrier (T : GTheory Sig) (exp mult inv one neutral : Sig.FunSym) : Prop where
  distinct : [exp, mult, inv, one, neutral].Nodup
  sound : ∀ s t : Sig.GTerm,
    EquationalEq (eqs (Symbols.mk exp mult inv one neutral distinct)) s t →
      T.normTerm s = T.normTerm t
  top : ∀ (f : Sig.FunSym) (args : List Sig.GTerm), (f = exp ∨ f = mult ∨ f = inv) →
    T.normTerm (.func f args) =
      DHGroup.top (Symbols.mk exp mult inv one neutral distinct) f (args.map T.normTerm)
  fresh : ∀ k, T.normTerm (.fresh k) = .fresh k
  const : ∀ c, T.normTerm (.const c) = .const c

namespace DHCarrier

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

/-- The five symbols, bundled. -/
abbrev syms (h : DHCarrier T e m i o n) : Symbols Sig.toGTermSignature :=
  ⟨e, m, i, o, n, h.distinct⟩

theorem mul_eq (h : DHCarrier T e m i o n) (a b : Sig.GTerm) :
    T.normTerm (.func m [a, b]) = gmul m i o (T.normTerm a) (T.normTerm b) := by
  rw [h.top m [a, b] (.inr (.inl rfl))]
  exact top_mult h.syms _ _

theorem inv_eq (h : DHCarrier T e m i o n) (a : Sig.GTerm) :
    T.normTerm (.func i [a]) = ginv m i o (T.normTerm a) := by
  rw [h.top i [a] (.inr (.inr rfl))]
  exact top_inv h.syms _

theorem exp_eq (h : DHCarrier T e m i o n) (a b : Sig.GTerm) :
    T.normTerm (.func e [a, b]) = expTop e o n (gmul m i o) (T.normTerm a) (T.normTerm b) := by
  rw [h.top e [a, b] (.inl rfl)]
  exact top_exp h.syms _ _

theorem atom_eq (h : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : AtomT a) : T.normTerm a = a := by
  rcases a with k | c | _
  · exact h.fresh k
  · exact h.const c
  · rcases ha with ha | ha <;> exact ha.elim

/-- The carrier is sound for AC at `mult`, so `mult`'s normal form is an operation for `grind`'s
AC module (`Leaf.opN`). -/
theorem acAt (h : DHCarrier T e m i o n) : ACAt T m :=
  ACAt.of_sound (hasGroup h.syms).acu.ac h.sound

end DHCarrier

/-! ## Every carrier the frontend builds -/

section Layers

variable {TSig : GTermSignature}

/-- **A rewrite theory over the DH group** at `S`: its equations contain the DH group's, and at
`exp`, `mult` and `inv`, which are symbols of its theory, it normalizes as the DH group does. -/
structure OverDH (R : RTheory TSig) (S : Symbols TSig) : Prop where
  equations : eqs S ⊆ R.equations
  top : ∀ f args, (f = S.exp ∨ f = S.mult ∨ f = S.inv) → R.top f args = top S f args
  inTheory : ∀ f, (f = S.exp ∨ f = S.mult ∨ f = S.inv) → R.isOpaque f = false

theorem rtheory_overDH (S : Symbols TSig) : OverDH (rtheory S) S where
  equations := fun _ h => h
  top _ _ _ := rfl
  inTheory f hf := by rcases hf with rfl | rfl | rfl <;> simp [rtheory, opaqueGate]

/-- A layer of destructor equations keeps the DH group. -/
theorem OverDH.withDestructors {R : RTheory TSig} {S : Symbols TSig} (h : OverDH R S)
    (D : DestructorRules TSig) (hc : R.Composable) (hd : D.DisjointFrom R) :
    OverDH (RTheory.withDestructors R D hc hd) S where
  equations := by
    rw [withDestructors_equations]
    exact fun _ hx => List.mem_append_left _ (h.equations hx)
  top f args hf := by
    show destrTop R D f args = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withDestructors, destrOpaque, h.inTheory f hf]

/-- A layer of ground equations keeps the DH group. -/
theorem OverDH.withGround {B : RTheory TSig} {S : Symbols TSig} (h : OverDH B S)
    (G : GroundRules TSig) (hB : B.AlienSubterm) (hG : G.DisjointFrom B) :
    OverDH (RTheory.withGround B G hB hG) S where
  equations := by
    rw [withGround_equations]
    exact fun _ hx => List.mem_append_left _ (h.equations hx)
  top f args hf := by
    show groundTop B G f args = _
    rw [groundTop_of_none B G (ruleFor_of_not_opaque B G hG (h.inTheory f hf))]
    exact h.top f args hf
  inTheory f hf := by simp [RTheory.withGround, groundOpaque, h.inTheory f hf]

end Layers

/-- **The carrier of a rewrite theory over the DH group is a carrier of the DH group.** -/
theorem OverDH.dhCarrier {R : RTheory Sig.toGTermSignature} {S : Symbols Sig.toGTermSignature}
    (h : OverDH R S) :
    DHCarrier (GTheory.ofRTheory (Sig := Sig) R) S.exp S.mult S.inv S.one S.neutral where
  distinct := S.distinct
  sound s t hst := (R.rNorm_isNormalizingFor s t).mp (EquationalEq.mono h.equations hst)
  top f args hf := by
    show norm R.top (.func f args) = _
    rw [norm_func]
    exact h.top f _ hf
  fresh _ := rfl
  const _ := rfl

/-- The DH group's own carrier. -/
theorem theory_dhCarrier (S : Symbols Sig.toGTermSignature) :
    DHCarrier (theory Sig S) S.exp S.mult S.inv S.one S.neutral :=
  (rtheory_overDH S).dhCarrier

/-- **The DH group's facts for the leaf tactics**, for a registry whose carrier is a carrier of
the DH group: the carrier fact, `ACAt` at `mult` and the AC instances of `mult`'s normal form,
with this lemma set and `tamalean_ac`.  The frontend emits it for every model over
`diffie-hellman`. -/
@[instance_reducible] def leafTheory (registry : GRuleRegistry Sig) (e m i o n : Sig.FunSym)
    (h : DHCarrier registry.theory e m i o n) : LeafTheory registry where
  fact := DHCarrier registry.theory e m i o n ∧ ACAt registry.theory m ∧
    Std.Associative (opN registry.theory m) ∧ Std.Commutative (opN registry.theory m)
  proof := ⟨h, h.acAt, opN_assoc h.acAt, opN_comm h.acAt⟩
  attrs := ["tamalean_dh", "tamalean_ac"]

/-! ## Equal modulo the theory -/

section Lemmas

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

/-- **The tower law**, on every term: `(b^x)^y = b^(x·y)`. -/
theorem dh_tower (hdh : DHCarrier T e m i o n) (b x y : Sig.GTerm) :
    T.normTerm (.func e [T.normTerm (.func e [b, x]), y]) =
      T.normTerm (.func e [b, T.normTerm (.func m [x, y])]) := by
  have h1 : T.normTerm (.func e [T.normTerm (.func e [b, x]), y]) =
      T.normTerm (.func e [.func e [b, x], y]) :=
    T.normFunc_congr e _ _ (by simp [T.normTerm_idempotent])
  have h2 : T.normTerm (.func e [b, T.normTerm (.func m [x, y])]) =
      T.normTerm (.func e [b, .func m [x, y]]) :=
    T.normFunc_congr e _ _ (by simp [T.normTerm_idempotent])
  rw [h1, h2]
  exact hdh.sound _ _ (eq_exp_exp hdh.syms b x y)

grind_pattern [tamalean_dh] dh_tower =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func e [T.normTerm (GTerm.func e [b, x]), y])

/-! ## Distinct modulo the theory -/

/-- **An `exp` node over an atom base** is that node, unless the exponent is `one`.  (A
disjunction: `grind` splits on a disjunction it derives.) -/
theorem dh_exp_atom (hdh : DHCarrier T e m i o n) {b x : Sig.GTerm} (hb : AtomT b)
    (hx : T.normTerm x = x) :
    x = .func o [] ∨ T.normTerm (.func e [b, x]) = .func e [b, x] := by
  by_cases h1 : x = .func o []
  · exact .inl h1
  refine .inr ?_
  rw [hdh.exp_eq, hx, hdh.atom_eq hb]
  refine expTop_other h1 ?_ ?_
  · rintro rfl
    rcases hb with hb | hb <;> exact hb.elim
  · rintro ⟨_, _, rfl⟩
    rcases hb with hb | hb <;> exact hb.elim

grind_pattern [tamalean_dh] dh_exp_atom => DHCarrier T e m i o n, T.normTerm (GTerm.func e [b, x])

/-- The coefficient of an atom in a product is the sum of its coefficients in the factors. -/
theorem dh_coef_mul (hdh : DHCarrier T e m i o n) (x a b : Sig.GTerm) :
    coef m i o x (T.normTerm (.func m [a, b])) =
      coef m i o x (T.normTerm a) + coef m i o x (T.normTerm b) := by
  rw [hdh.mul_eq, coef_gmul]

grind_pattern [tamalean_dh] dh_coef_mul =>
  DHCarrier T e m i o n, coef m i o x (T.normTerm (GTerm.func m [a, b]))

/-- …in an inverse, its negation. -/
theorem dh_coef_inv (hdh : DHCarrier T e m i o n) (x a : Sig.GTerm) :
    coef m i o x (T.normTerm (.func i [a])) = - coef m i o x (T.normTerm a) := by
  rw [hdh.inv_eq, coef_ginv]

grind_pattern [tamalean_dh] dh_coef_inv =>
  DHCarrier T e m i o n, coef m i o x (T.normTerm (GTerm.func i [a]))

/-- …in `one`, zero. -/
theorem dh_coef_one (_hdh : DHCarrier T e m i o n) (x : Sig.GTerm) :
    coef m i o x (.func o []) = 0 :=
  coef_one x

grind_pattern [tamalean_dh] dh_coef_one => DHCarrier T e m i o n, coef m i o x (GTerm.func o [])

/-- …in a fresh name, one at itself… -/
theorem dh_coef_fresh_self (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsFresh) :
    coef m i o a a = 1 := by
  rcases a with k | c | _
  · simp [coef, gflat, gcoef]
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh] dh_coef_fresh_self => DHCarrier T e m i o n, coef m i o a a, a.IsFresh

/-- …and zero at a term known to be another one.  (No case split: an atom whose distinctness the
leaf does not state keeps an unknown coefficient.) -/
theorem dh_coef_fresh_ne (_hdh : DHCarrier T e m i o n) {a x : Sig.GTerm} (ha : a.IsFresh)
    (hx : a ≠ x) : coef m i o x a = 0 := by
  rcases a with k | c | _
  · simp [coef, gflat, gcoef, hx]
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh] dh_coef_fresh_ne => DHCarrier T e m i o n, coef m i o x a, a.IsFresh

/-- …and zero or one in any case: what linear arithmetic needs where the leaf does not say
whether two atoms are one, as in `y·x = one` over fresh names. -/
theorem dh_coef_fresh_bounds (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsFresh)
    (x : Sig.GTerm) : 0 ≤ coef m i o x a ∧ coef m i o x a ≤ 1 := by
  rcases a with k | c | _
  · by_cases h : GTerm.fresh k = x
    · subst h; simp [coef, gflat, gcoef]
    · simp [coef, gflat, gcoef, h]
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh] dh_coef_fresh_bounds =>
  DHCarrier T e m i o n, coef m i o x a, a.IsFresh

/-- Where the coefficients start: a product's coefficient at a fresh left factor… -/
theorem dh_coef_seed_l (hdh : DHCarrier T e m i o n) {a b : Sig.GTerm} (_ha : a.IsFresh) :
    coef m i o a (T.normTerm (.func m [a, b])) =
      coef m i o a (T.normTerm a) + coef m i o a (T.normTerm b) :=
  dh_coef_mul hdh a a b

grind_pattern [tamalean_dh] dh_coef_seed_l =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b]), a.IsFresh

/-- …and at a fresh right factor. -/
theorem dh_coef_seed_r (hdh : DHCarrier T e m i o n) {a b : Sig.GTerm} (_hb : b.IsFresh) :
    coef m i o b (T.normTerm (.func m [a, b])) =
      coef m i o b (T.normTerm a) + coef m i o b (T.normTerm b) :=
  dh_coef_mul hdh b a b

grind_pattern [tamalean_dh] dh_coef_seed_r =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b]), b.IsFresh

end Lemmas

end Tamalean.Theories.DHGroup
