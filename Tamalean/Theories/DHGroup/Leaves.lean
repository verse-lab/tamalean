module

public import Tamalean.Theories.DHGroup.Theory
import Tamalean.Theories.DHGroup.LeafAttr
public import Tamalean.Core.Proof.Leaves.Lemmas
public import Tamalean.Core.Theory.DestructorLayerSound
public import Tamalean.Core.Theory.GroundLayerSound
public import Tamalean.Core.Proof.Leaves.ACOp
public import Tamalean.Core.Proof.Leaves.Theory
import Tamalean.Theories.DHMonoid.NormalizeSpec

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
  `DHGroup.coef`): so `(g^y₁)^x₁` and `(g^y₂)^x₂` differ when `y₁` is neither `y₂` nor `x₂`, and
  a fresh name is neither a product of two names nor the inverse of one, which an equation
  between exponents that has no solution often comes down to.

Everything reads the carrier through one fact, `DHCarrier T exp mult inv one neutral`: the
carrier is sound for the DH group's equations, normalizes at `exp`, `mult` and `inv` as the DH
group's normalizing constructor does, and fixes atoms.  It holds for every carrier the frontend
builds over the DH group, with the model's destructor and ground equations layered on
(`OverDH`, `OverDH.dhCarrier`), from the theory's certificate.  `leafTheory` packages it, with
`ACAt` at `mult` and the instances of `opN`, as the `Leaf.LeafTheory` instance the frontend
emits for a model; each lemma starts its pattern with the fact, so it fires only on such a leaf.
-/

@[expose] public section

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Refutation.Leaf
open Tamalean.Theories.DHMonoid (expTop expTop_other expTop_one expTop_neutral expTop_exp)

variable {Sig : GProtocolSignature}

/-! ## The carrier's facts -/

/-- **A carrier of the DH group at five symbols**, as the leaf lemmas read it: it is sound for
the DH group's equations, it normalizes at `exp`, `mult` and `inv` as the DH group's normalizing
constructor does on normalized arguments, and it fixes atoms, `one` and `DH-neutral`. -/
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
  one : T.normTerm (.func one []) = .func one []
  neutral : T.normTerm (.func neutral []) = .func neutral []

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
`exp`, `mult` and `inv`, which are symbols of its theory, it normalizes as the DH group does;
`one` and `DH-neutral` are symbols of its theory too, and normal forms; and its AC part is the DH
group's, `mult` (`ac`). -/
structure OverDH (R : RTheory TSig) (S : Symbols TSig) : Prop where
  equations : eqs S ⊆ R.equations
  top : ∀ f args, (f = S.exp ∨ f = S.mult ∨ f = S.inv) → R.top f args = top S f args
  inTheory : ∀ f, (f = S.exp ∨ f = S.mult ∨ f = S.inv) → R.isOpaque f = false
  consts : ∀ f, (f = S.one ∨ f = S.neutral) → R.top f [] = .func f [] ∧ R.isOpaque f = false
  ac : R.ac = AC.acSpec₁ S.mult

theorem rtheory_overDH (S : Symbols TSig) : OverDH (rtheory S) S where
  equations := fun _ h => h
  top _ _ _ := rfl
  inTheory f hf := by rcases hf with rfl | rfl | rfl <;> simp [rtheory, opaqueGate]
  consts f hf := by rcases hf with rfl | rfl <;> exact ⟨rfl, by simp [rtheory, opaqueGate]⟩
  ac := rfl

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
  consts f hf := by
    refine ⟨?_, by simp [RTheory.withDestructors, destrOpaque, (h.consts f hf).2]⟩
    show destrTop R D f [] = _
    rw [destrTop_of_none R D (ruleFor_of_inTheory R D hd (h.consts f hf).2)]
    exact (h.consts f hf).1
  ac := h.ac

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
  consts f hf := by
    refine ⟨?_, by simp [RTheory.withGround, groundOpaque, (h.consts f hf).2]⟩
    show groundTop B G f [] = _
    rw [groundTop_of_none B G (ruleFor_of_not_opaque B G hG (h.consts f hf).2)]
    exact (h.consts f hf).1
  ac := h.ac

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
  one := by
    show norm R.top (.func S.one []) = _
    rw [norm_func]
    exact (h.consts S.one (.inl rfl)).1
  neutral := by
    show norm R.top (.func S.neutral []) = _
    rw [norm_func]
    exact (h.consts S.neutral (.inr rfl)).1

/-- The DH group's own carrier. -/
theorem theory_dhCarrier (S : Symbols Sig.toGTermSignature) :
    DHCarrier (theory Sig S) S.exp S.mult S.inv S.one S.neutral :=
  (rtheory_overDH S).dhCarrier

/-- **The DH group's facts for the leaf tactics**, for a registry whose carrier is a carrier of
the DH group: the carrier fact, `ACAt` at `mult` and the AC instances of `mult`'s normal form,
with this lemma set and `tamalean_ac`, and the degrees (`tamalean_dh_degree`) for a leaf the
search judged closed by them.  The frontend emits it for every model over
`diffie-hellman`. -/
@[instance_reducible] def leafTheory (registry : GRuleRegistry Sig) (e m i o n : Sig.FunSym)
    (h : DHCarrier registry.theory e m i o n) : LeafTheory registry where
  fact := DHCarrier registry.theory e m i o n ∧ ACAt registry.theory m ∧
    Std.Associative (opN registry.theory m) ∧ Std.Commutative (opN registry.theory m)
  proof := ⟨h, h.acAt, opN_assoc h.acAt, opN_comm h.acAt⟩
  attrs := ["tamalean_dh", "tamalean_ac"]
  groupAttrs := ["tamalean_dh_degree"]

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

/-- …and one only at itself: a fresh name is no product of two names, which have coefficient `1`
at two atoms. -/
theorem dh_coef_fresh_one (_hdh : DHCarrier T e m i o n) {a x : Sig.GTerm} (ha : a.IsFresh)
    (h : coef m i o x a = 1) : a = x := by
  rcases a with k | c | _
  · by_contra hx
    simp [coef, gflat, gcoef, hx] at h
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh] dh_coef_fresh_one => DHCarrier T e m i o n, coef m i o x a, a.IsFresh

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

/-- …and at a fresh name under an inverse. -/
theorem dh_coef_seed_inv (hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (_ha : a.IsFresh) :
    coef m i o a (T.normTerm (.func i [a])) = - coef m i o a (T.normTerm a) :=
  dh_coef_inv hdh a a

grind_pattern [tamalean_dh] dh_coef_seed_inv =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func i [a]), a.IsFresh

/-! ## Degrees

The degree of an exponent (`deg`, the group's `SymbolGroup.degree` of all atoms: its atoms counted
with their signs) is additive on normal forms (`DHCarrier.degreeLaw`), and an atom has degree `1`:
so a product of degree other than `1`, such as `(~a·~b)·(~c·~d)⁻¹`, is no fresh name, no public
name, no hash and no exponentiation, whatever its names are, and one of degree other than `0` is
not `one`.  So is the degree of the atoms with one head (`hdeg`): a hash has degree `1` at the
hashes, and a product of names `0`, `~a·~b·~c⁻¹` included.  The lemmas count at the head of every
symbol the carrier normalizes argument-wise, which the prelude states (`T.argwise f = true`), and
at the exponentiations, which are atoms of the group of exponents. -/

/-- The atoms with the head `f`. -/
def headed (f : Sig.FunSym) : Sig.GTerm → Bool
  | .func g _ => decide (g = f)
  | _ => false

/-- The degree of `t` in the group of exponents at `m`, `i`, `o`: its atoms, with their signs. -/
def deg (m i o : Sig.FunSym) (t : Sig.GTerm) : Int :=
  (SymbolGroup.mk m (some i) o).degree (fun _ => true) t

/-- The degree of `t` at the head `f`: its atoms with that head, with their signs. -/
def hdeg (m i o f : Sig.FunSym) (t : Sig.GTerm) : Int :=
  (SymbolGroup.mk m (some i) o).degree (headed f) t

/-- **The degree law of the group of exponents**, for every carrier of the DH group. -/
theorem DHCarrier.degreeLaw (hdh : DHCarrier T e m i o n) :
    (SymbolGroup.mk m (some i) o).DegreeLaw T.normTerm where
  mul q a b := by
    show (SymbolGroup.mk m (some i) o).degree q (T.normTerm (.func m [a, b])) % _ = _
    rw [hdh.mul_eq, degree_gmul]
  inv q a := by
    show (SymbolGroup.mk m (some i) o).degree q (T.normTerm (.func i [a])) % _ = _
    rw [hdh.inv_eq, degree_ginv]
  unit q := by
    show (SymbolGroup.mk m (some i) o).degree q (T.normTerm (.func o [])) % _ = _
    rw [hdh.one]
    simp [SymbolGroup.degree]

/-- The degree of a product is the sum of its factors'… -/
theorem dh_deg_mul (hdh : DHCarrier T e m i o n) (a b : Sig.GTerm) :
    deg m i o (T.normTerm (.func m [a, b])) =
      deg m i o (T.normTerm a) + deg m i o (T.normTerm b) := by
  rw [hdh.mul_eq]
  exact degree_gmul _ _ _

grind_pattern [tamalean_dh_degree] dh_deg_mul =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b])

/-- …that of an inverse its negation… -/
theorem dh_deg_inv (hdh : DHCarrier T e m i o n) (a : Sig.GTerm) :
    deg m i o (T.normTerm (.func i [a])) = - deg m i o (T.normTerm a) := by
  rw [hdh.inv_eq]
  exact degree_ginv _ _

grind_pattern [tamalean_dh_degree] dh_deg_inv =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func i [a])

/-- …and so at a head, at that of a symbol the carrier normalizes argument-wise… -/
theorem dh_hdeg_mul (hdh : DHCarrier T e m i o n) {f : Sig.FunSym} (_hf : T.argwise f = true)
    (a b : Sig.GTerm) :
    hdeg m i o f (T.normTerm (.func m [a, b])) =
      hdeg m i o f (T.normTerm a) + hdeg m i o f (T.normTerm b) := by
  rw [hdh.mul_eq]
  exact degree_gmul _ _ _

grind_pattern [tamalean_dh_degree] dh_hdeg_mul =>
  DHCarrier T e m i o n, T.argwise f, T.normTerm (GTerm.func m [a, b])

theorem dh_hdeg_inv (hdh : DHCarrier T e m i o n) {f : Sig.FunSym} (_hf : T.argwise f = true)
    (a : Sig.GTerm) : hdeg m i o f (T.normTerm (.func i [a])) = - hdeg m i o f (T.normTerm a) := by
  rw [hdh.inv_eq]
  exact degree_ginv _ _

grind_pattern [tamalean_dh_degree] dh_hdeg_inv =>
  DHCarrier T e m i o n, T.argwise f, T.normTerm (GTerm.func i [a])

/-- …and at that of exponentiation. -/
theorem dh_hdeg_mul_exp (hdh : DHCarrier T e m i o n) (a b : Sig.GTerm) :
    hdeg m i o e (T.normTerm (.func m [a, b])) =
      hdeg m i o e (T.normTerm a) + hdeg m i o e (T.normTerm b) := by
  rw [hdh.mul_eq]
  exact degree_gmul _ _ _

grind_pattern [tamalean_dh_degree] dh_hdeg_mul_exp =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b])

theorem dh_hdeg_inv_exp (hdh : DHCarrier T e m i o n) (a : Sig.GTerm) :
    hdeg m i o e (T.normTerm (.func i [a])) = - hdeg m i o e (T.normTerm a) := by
  rw [hdh.inv_eq]
  exact degree_ginv _ _

grind_pattern [tamalean_dh_degree] dh_hdeg_inv_exp =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func i [a])

/-- `one` has degree `0`… -/
theorem dh_deg_one (_hdh : DHCarrier T e m i o n) : deg m i o (.func o []) = 0 := by
  simp [deg, SymbolGroup.degree]

grind_pattern [tamalean_dh_degree] dh_deg_one => DHCarrier T e m i o n, deg m i o (GTerm.func o [])

theorem dh_hdeg_one (_hdh : DHCarrier T e m i o n) (f : Sig.FunSym) :
    hdeg m i o f (.func o []) = 0 := by
  simp [hdeg, SymbolGroup.degree]

grind_pattern [tamalean_dh_degree] dh_hdeg_one =>
  DHCarrier T e m i o n, hdeg m i o f (GTerm.func o [])

/-- …and a name `1`, and `0` at every head: a fresh name… -/
theorem dh_deg_fresh (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsFresh) :
    deg m i o a = 1 := by
  rcases a with _ | _ | _
  · rfl
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh_degree] dh_deg_fresh => DHCarrier T e m i o n, deg m i o a, a.IsFresh

theorem dh_hdeg_fresh (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsFresh)
    (f : Sig.FunSym) : hdeg m i o f a = 0 := by
  rcases a with _ | _ | _
  · rfl
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh_degree] dh_hdeg_fresh => DHCarrier T e m i o n, hdeg m i o f a, a.IsFresh

/-- …a public name… -/
theorem dh_deg_public (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsConst) :
    deg m i o a = 1 := by
  rcases a with _ | _ | _
  · exact ha.elim
  · rfl
  · exact ha.elim

grind_pattern [tamalean_dh_degree] dh_deg_public => DHCarrier T e m i o n, deg m i o a, a.IsConst

theorem dh_hdeg_public (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsConst)
    (f : Sig.FunSym) : hdeg m i o f a = 0 := by
  rcases a with _ | _ | _
  · exact ha.elim
  · rfl
  · exact ha.elim

grind_pattern [tamalean_dh_degree] dh_hdeg_public =>
  DHCarrier T e m i o n, hdeg m i o f a, a.IsConst

/-- …a quoted constant… -/
theorem dh_deg_const (_hdh : DHCarrier T e m i o n) (c : String) : deg m i o (.const c) = 1 := rfl

grind_pattern [tamalean_dh_degree] dh_deg_const => DHCarrier T e m i o n, deg m i o (GTerm.const c)

theorem dh_hdeg_const (_hdh : DHCarrier T e m i o n) (f : Sig.FunSym) (c : String) :
    hdeg m i o f (.const c) = 0 := rfl

grind_pattern [tamalean_dh_degree] dh_hdeg_const =>
  DHCarrier T e m i o n, hdeg m i o f (GTerm.const c)

/-- An application of another symbol is an atom, of degree `1`, and `1` at its own head. -/
theorem dh_deg_func (_hdh : DHCarrier T e m i o n) {g : Sig.FunSym} (hm : g ≠ m) (hi : g ≠ i)
    (ho : g ≠ o) (bs : List Sig.GTerm) : deg m i o (.func g bs) = 1 := by
  match bs with
  | [] => simp [deg, SymbolGroup.degree, ho]
  | [_] => simp [deg, SymbolGroup.degree, Ne.symm hi]
  | [_, _] => simp [deg, SymbolGroup.degree, hm]
  | _ :: _ :: _ :: _ => simp [deg, SymbolGroup.degree]

grind_pattern [tamalean_dh_degree] dh_deg_func => DHCarrier T e m i o n, deg m i o (GTerm.func g bs)

theorem dh_hdeg_func (_hdh : DHCarrier T e m i o n) {g : Sig.FunSym} (hm : g ≠ m) (hi : g ≠ i)
    (ho : g ≠ o) (f : Sig.FunSym) (bs : List Sig.GTerm) :
    hdeg m i o f (.func g bs) = if g = f then 1 else 0 := by
  match bs with
  | [] =>
      by_cases h : g = f
      · subst h; simp [hdeg, SymbolGroup.degree, ho, headed]
      · simp [hdeg, SymbolGroup.degree, ho, headed, h]
  | [_] =>
      by_cases h : g = f
      · subst h; simp [hdeg, SymbolGroup.degree, Ne.symm hi, headed]
      · simp [hdeg, SymbolGroup.degree, Ne.symm hi, headed, h]
  | [_, _] =>
      by_cases h : g = f
      · subst h; simp [hdeg, SymbolGroup.degree, hm, headed]
      · simp [hdeg, SymbolGroup.degree, hm, headed, h]
  | _ :: _ :: _ :: _ =>
      by_cases h : g = f
      · subst h; simp [hdeg, SymbolGroup.degree, headed]
      · simp [hdeg, SymbolGroup.degree, headed, h]

grind_pattern [tamalean_dh_degree] dh_hdeg_func =>
  DHCarrier T e m i o n, hdeg m i o f (GTerm.func g bs)

/-- An exponentiation is an atom of the group of exponents. -/
theorem dh_deg_exp (hdh : DHCarrier T e m i o n) (b x : Sig.GTerm) :
    deg m i o (.func e [b, x]) = 1 := by
  have hd := hdh.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hd
  exact dh_deg_func hdh (fun h => hd.1 (.inl h)) (fun h => hd.1 (.inr (.inl h)))
    (fun h => hd.1 (.inr (.inr (.inl h)))) _

grind_pattern [tamalean_dh_degree] dh_deg_exp =>
  DHCarrier T e m i o n, deg m i o (GTerm.func e [b, x])

theorem dh_hdeg_exp (hdh : DHCarrier T e m i o n) (f : Sig.FunSym) (b x : Sig.GTerm) :
    hdeg m i o f (.func e [b, x]) = if e = f then 1 else 0 := by
  have hd := hdh.distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hd
  exact dh_hdeg_func hdh (fun h => hd.1 (.inl h)) (fun h => hd.1 (.inr (.inl h)))
    (fun h => hd.1 (.inr (.inr (.inl h)))) f _

grind_pattern [tamalean_dh_degree] dh_hdeg_exp =>
  DHCarrier T e m i o n, hdeg m i o f (GTerm.func e [b, x])

/-! ## Irreducible exponentiations

A leaf may say that an exponentiation is irreducible (`Constraint.irreducible`, which the split
on the variants of an exponentiation adds): its hypothesis is that `exp(b, x)`, a constructor
application over the values of `b` and `x`, is its own normal form.  Against a term with another
head, `grind`'s constructor distinctness closes the leaf as it stands.  The lemmas below give
it what such a hypothesis says of the arguments, the conditions of Tamarin's normal form of an
`exp`: the exponent is not `one`, and the base is neither `DH-neutral` nor an exponentiation
(`DHGroup.canon_exp`). -/

/-- `one` is its own normal form. -/
theorem dh_one_normal (hdh : DHCarrier T e m i o n) : T.normTerm (.func o []) = .func o [] :=
  hdh.one

grind_pattern [tamalean_dh] dh_one_normal => DHCarrier T e m i o n, T.normTerm (GTerm.func o [])

/-- `DH-neutral` is its own normal form. -/
theorem dh_neutral_normal (hdh : DHCarrier T e m i o n) :
    T.normTerm (.func n []) = .func n [] :=
  hdh.neutral

grind_pattern [tamalean_dh] dh_neutral_normal =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func n [])

/-- A public name is its own normal form. -/
theorem dh_const_normal (hdh : DHCarrier T e m i o n) (c : String) :
    T.normTerm (.const c) = .const c :=
  hdh.const c

grind_pattern [tamalean_dh] dh_const_normal =>
  DHCarrier T e m i o n, T.normTerm (GTerm.const c)

/-- `exp(b, one) = b`, on every term. -/
theorem dh_exp_one (hdh : DHCarrier T e m i o n) (b : Sig.GTerm) :
    T.normTerm (.func e [b, .func o []]) = T.normTerm b :=
  hdh.sound _ _ (eq_exp_one hdh.syms b)

grind_pattern [tamalean_dh] dh_exp_one =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func e [b, GTerm.func o []])

/-- `exp(DH-neutral, x) = DH-neutral`, on every term. -/
theorem dh_exp_neutral (hdh : DHCarrier T e m i o n) (x : Sig.GTerm) :
    T.normTerm (.func e [.func n [], x]) = .func n [] := by
  rw [hdh.sound _ _ (eq_exp_neutral hdh.syms x)]
  exact hdh.neutral

grind_pattern [tamalean_dh] dh_exp_neutral =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func e [GTerm.func n [], x])

/-- **The arguments of an irreducible exponentiation**: when `exp(b, x)` over two normal forms is
its own normal form, the exponent is not `one` and the base is not `DH-neutral`. -/
theorem dh_irreducible_args (hdh : DHCarrier T e m i o n) {b x : Sig.GTerm}
    (hb : T.normTerm b = b) (hx : T.normTerm x = x)
    (h : T.normTerm (.func e [b, x]) = .func e [b, x]) :
    x ≠ .func o [] ∧ b ≠ .func n [] := by
  rw [hdh.exp_eq, hb, hx] at h
  refine ⟨?_, ?_⟩
  · rintro rfl
    rw [expTop_one] at h
    exact absurd (congrArg sizeOf h) (Nat.ne_of_lt (size_arg2_1 e b _))
  · rintro rfl
    by_cases hx1 : x = .func o []
    · subst hx1
      rw [expTop_one] at h
      exact absurd (congrArg sizeOf h) (Nat.ne_of_lt (size_arg2_1 e _ _))
    · rw [expTop_neutral hx1] at h
      simp at h

grind_pattern [tamalean_dh] dh_irreducible_args =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func e [b, x])

/-- **The base of an irreducible exponentiation is no exponentiation**: an exponentiation over an
irreducible exponentiation, with a normal-form exponent, is not its own normal form, since the
tower law rewrites it. -/
theorem dh_tower_reducible (hdh : DHCarrier T e m i o n) {b x y : Sig.GTerm}
    (hb : T.normTerm (.func e [b, x]) = .func e [b, x]) (hy : T.normTerm y = y) :
    T.normTerm (.func e [.func e [b, x], y]) ≠ .func e [.func e [b, x], y] := by
  intro h
  rw [hdh.exp_eq, hb, hy] at h
  by_cases hy1 : y = .func o []
  · subst hy1
    rw [expTop_one] at h
    exact absurd (congrArg sizeOf h) (Nat.ne_of_lt (size_arg2_1 e _ _))
  · rw [expTop_exp hy1] at h
    have h1 := size_arg2_1 e b x
    have h2 := size_arg2_1 e (.func e [b, x]) y
    split at h
    · have := congrArg sizeOf h
      omega
    · simp only [GTerm.func.injEq, List.cons.injEq, true_and] at h
      have := congrArg sizeOf h.1
      omega

grind_pattern [tamalean_dh] dh_tower_reducible =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func e [GTerm.func e [b, x], y])

end Lemmas

end Tamalean.Theories.DHGroup
