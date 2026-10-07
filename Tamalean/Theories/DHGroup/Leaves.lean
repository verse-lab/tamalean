import Tamalean.Theories.DHGroup.Theory
import Tamalean.Theories.DHGroup.LeafAttr
import Tamalean.Core.Proof.Leaves.Lemmas
import Tamalean.Core.Theory.DestructorLayerSound

/-!
# The DH group's lemmas for the leaf tactics (experiment)

A leaf's hypotheses mention a DH term as `T.normTerm (.func exp [b, x])`, which `grind` sees as an
uninterpreted function.  Two kinds of contradiction need the theory:

* two terms **equal** modulo the theory, `(g^x)^y` and `(g^y)^x`: consequences of the equations
  (the tower law `exp(exp(b, x), y) = exp(b, x·y)`, and `x·y = y·x`);
* two terms **distinct** modulo the theory: facts true in the term model only, read off the
  normal form (an `exp` node over an atom base is that node; the integer coefficient of an atom
  in a product is the sum of its coefficients in the factors).

Everything here reads the carrier through one fact, `DHCarrier T exp mult inv one neutral`, which
holds for every carrier built on the DH group (`RTheory.dhCarrier`, and for a model's carrier with
its destructor equations layered on, `withDestructors_dhCarrier`), proved from the theory's
certificate.  The lemmas carry patterns that start at that fact, so they fire only on a leaf
whose prelude states it (a `Leaf.LeafTheory` instance of the model).

The lemma sets (`LeafAttr.lean`): `tamalean_dh` (tower law, the `exp` node over an atom),
`tamalean_dh_comm` (commutativity and associativity of `mult` by E-matching), `tamalean_dh_coef`
(the coefficients).  For `grind`'s AC module instead of `tamalean_dh_comm`, a model states
`ACAt T mult` (`DHCarrier.acAt`) and the instances of `Leaf.opN T mult` (`ACOp.lean`).
-/

namespace Tamalean.Theories.DHGroup

open Tamalean.Core Tamalean.Core.Normalization Tamalean.Core.Refutation.Leaf
open Tamalean.Theories.DHMonoid (expTop expTop_other)

variable {Sig : GProtocolSignature}

/-! ## The carrier's facts -/

/-- **A carrier of the DH group at five symbols**, as the leaf lemmas read it: the carrier is
sound for the DH group's equations, it normalizes at `exp`, `mult` and `inv` as the DH group's
normalizing constructor does (on normalized arguments), and it fixes atoms. -/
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

end DHCarrier

/-- Every carrier of a rewrite theory that contains the DH group's equations and normalizes at
`exp`, `mult`, `inv` as the DH group does is a carrier of the DH group. -/
theorem dhCarrier_ofRTheory (R : RTheory Sig.toGTermSignature) (S : Symbols Sig.toGTermSignature)
    (hE : eqs S ⊆ R.equations)
    (htop : ∀ f args, (f = S.exp ∨ f = S.mult ∨ f = S.inv) → R.top f args = top S f args) :
    DHCarrier (GTheory.ofRTheory (Sig := Sig) R) S.exp S.mult S.inv S.one S.neutral where
  distinct := S.distinct
  sound s t h := (R.rNorm_isNormalizingFor s t).mp (EquationalEq.mono hE h)
  top f args hf := by
    show norm R.top (.func f args) = _
    rw [norm_func]
    exact htop f _ hf
  fresh _ := rfl
  const _ := rfl

/-- **A model's carrier**: the DH group with the model's destructor equations layered on. -/
theorem withDestructors_dhCarrier (S : Symbols Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : (rtheory S).Composable)
    (hd : D.DisjointFrom (rtheory S)) :
    DHCarrier (GTheory.ofRTheory (Sig := Sig) (RTheory.withDestructors (rtheory S) D hc hd))
      S.exp S.mult S.inv S.one S.neutral :=
  dhCarrier_ofRTheory _ S
    (by rw [withDestructors_equations]; exact List.subset_append_left _ _)
    (fun f args hf => by
      have hop : (rtheory S).isOpaque f = false := by
        rcases hf with rfl | rfl | rfl <;> simp [rtheory, opaqueGate]
      show destrTop (rtheory S) D f args = top S f args
      rw [destrTop_of_none _ _ (ruleFor_of_inTheory _ _ hd hop)]
      rfl)

/-- The DH group's own carrier. -/
theorem theory_dhCarrier (S : Symbols Sig.toGTermSignature) :
    DHCarrier (theory Sig S) S.exp S.mult S.inv S.one S.neutral :=
  dhCarrier_ofRTheory (rtheory S) S (fun _ h => h) (fun _ _ _ => rfl)

/-! ## Consequences of the equations: `tamalean_dh` -/

section Equal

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

/-- `mult` is commutative, on every term. -/
theorem dh_mult_comm (hdh : DHCarrier T e m i o n) (a b : Sig.GTerm) :
    T.normTerm (.func m [a, b]) = T.normTerm (.func m [b, a]) :=
  hdh.sound _ _ (ACU.eq_comm (hasGroup hdh.syms).acu a b)

grind_pattern [tamalean_dh_comm] dh_mult_comm => DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b])

/-- `mult` is associative, on every term. -/
theorem dh_mult_assoc (hdh : DHCarrier T e m i o n) (a b c : Sig.GTerm) :
    T.normTerm (.func m [T.normTerm (.func m [a, b]), c]) =
      T.normTerm (.func m [a, T.normTerm (.func m [b, c])]) := by
  have h1 : T.normTerm (.func m [T.normTerm (.func m [a, b]), c]) =
      T.normTerm (.func m [.func m [a, b], c]) :=
    T.normFunc_congr m _ _ (by simp [T.normTerm_idempotent])
  have h2 : T.normTerm (.func m [a, T.normTerm (.func m [b, c])]) =
      T.normTerm (.func m [a, .func m [b, c]]) :=
    T.normFunc_congr m _ _ (by simp [T.normTerm_idempotent])
  rw [h1, h2]
  exact hdh.sound _ _ (ACU.eq_assoc (hasGroup hdh.syms).acu a b c).symm

grind_pattern [tamalean_dh_comm] dh_mult_assoc =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [T.normTerm (GTerm.func m [a, b]), c])

/-- **An `exp` node over an atom base** is that node, unless the exponent is `one`.  (Stated as
a disjunction: `grind` splits on a disjunction it derives, not on a negated hypothesis.) -/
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

/-- The DH group's carrier is sound for AC at `mult`. -/
theorem DHCarrier.acAt (hdh : DHCarrier T e m i o n) : ACAt T m :=
  ACAt.of_sound (hasGroup hdh.syms).acu.ac hdh.sound

grind_pattern [tamalean_dh] dh_exp_atom => DHCarrier T e m i o n, T.normTerm (GTerm.func e [b, x])

end Equal

/-! ## The coefficient map: `tamalean_dh_coef` -/

section Coef

variable {T : GTheory Sig} {e m i o n : Sig.FunSym}

/-- The coefficient of an atom in a product is the sum of its coefficients in the factors. -/
theorem dh_coef_mul (hdh : DHCarrier T e m i o n) (x a b : Sig.GTerm) :
    coef m i o x (T.normTerm (.func m [a, b])) =
      coef m i o x (T.normTerm a) + coef m i o x (T.normTerm b) := by
  rw [hdh.mul_eq, coef_gmul]

grind_pattern [tamalean_dh_coef] dh_coef_mul =>
  DHCarrier T e m i o n, coef m i o x (T.normTerm (GTerm.func m [a, b]))

/-- …in an inverse, its negation. -/
theorem dh_coef_inv (hdh : DHCarrier T e m i o n) (x a : Sig.GTerm) :
    coef m i o x (T.normTerm (.func i [a])) = - coef m i o x (T.normTerm a) := by
  rw [hdh.inv_eq, coef_ginv]

grind_pattern [tamalean_dh_coef] dh_coef_inv =>
  DHCarrier T e m i o n, coef m i o x (T.normTerm (GTerm.func i [a]))

/-- …in `one`, zero. -/
theorem dh_coef_one (_hdh : DHCarrier T e m i o n) (x : Sig.GTerm) :
    coef m i o x (.func o []) = 0 :=
  coef_one x

grind_pattern [tamalean_dh_coef] dh_coef_one => DHCarrier T e m i o n, coef m i o x (GTerm.func o [])

/-- …in a fresh name, one at itself and zero elsewhere. -/
theorem dh_coef_fresh (_hdh : DHCarrier T e m i o n) {a : Sig.GTerm} (ha : a.IsFresh)
    (x : Sig.GTerm) : coef m i o x a = if a = x then 1 else 0 := by
  rcases a with k | c | _
  · by_cases h : GTerm.fresh k = x
    · subst h; simp [coef, gflat, gcoef]
    · simp [coef, gflat, gcoef, h]
  · exact ha.elim
  · exact ha.elim

grind_pattern [tamalean_dh_coef] dh_coef_fresh => DHCarrier T e m i o n, coef m i o x a, a.IsFresh

/-- Where the coefficients start: a product's coefficient at a fresh left factor… -/
theorem dh_coef_seed_l (hdh : DHCarrier T e m i o n) {a b : Sig.GTerm} (_ha : a.IsFresh) :
    coef m i o a (T.normTerm (.func m [a, b])) =
      coef m i o a (T.normTerm a) + coef m i o a (T.normTerm b) :=
  dh_coef_mul hdh a a b

grind_pattern [tamalean_dh_coef] dh_coef_seed_l =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b]), a.IsFresh

/-- …and at a fresh right factor. -/
theorem dh_coef_seed_r (hdh : DHCarrier T e m i o n) {a b : Sig.GTerm} (_hb : b.IsFresh) :
    coef m i o b (T.normTerm (.func m [a, b])) =
      coef m i o b (T.normTerm a) + coef m i o b (T.normTerm b) :=
  dh_coef_mul hdh b a b

grind_pattern [tamalean_dh_coef] dh_coef_seed_r =>
  DHCarrier T e m i o n, T.normTerm (GTerm.func m [a, b]), b.IsFresh

end Coef

end Tamalean.Theories.DHGroup
