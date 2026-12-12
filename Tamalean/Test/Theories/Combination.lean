module

public import Tamalean.Core.Theory.Join
public import Tamalean.Core.Theory.ACComposable
public import Tamalean.Theories.Xor.Composable
public import Tamalean.Theories.DHGroup.Composable
public import Tamalean.Theories.Xor.Swap
public import Tamalean.Theories.DHGroup.Swap
public import Tamalean.Core.Textbook.DestructorConstructions.JoinSwap
public import Tamalean.Theories.Xor.Atoms
public import Tamalean.Theories.DHGroup.Atoms
public import Tamalean.Core.Proof.Invariants.ACLayerAtoms

/-!
# PROTOTYPE: unions of two builtin theories, checked against Tamarin

Scratch branch `combinations-proto`.  Three pairs of Tamarin's builtins, each combined by the one
generic construction `joinTop` (`Core/Theory/Join.lean`), with its certificate from the generic
`Join.isNormalizingFor`:

* xor with multiset union;
* Diffie–Hellman with xor;
* Diffie–Hellman with multiset union.

The expected normal forms are Maude's, from the module Tamarin generates for the three builtins
(`~/NUS/.tamalean-tools/work/combinations/tamarin/msg.maude`, `red` commands; fresh names `f(i)`
are `.fresh i` here).  Maude's AC normal forms list AC arguments in Maude's order; here they are
compared up to the union's own normal form: the expected term is shown to be a normal form, and the
mixed term to normalize to it.
-/

@[expose] public section

namespace Tamalean.Test.Theories.Combination

open Tamalean.Core Tamalean.Core.Normalization

/-- xor, multiset union, the five Diffie–Hellman symbols, a hash, a pair and symmetric
encryption. -/
inductive CFun where
  | xor | zero | mun | exp | mult | inv | one | neutral | h | pair | senc | sdec
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := CFun
  funArity := fun
    | .xor => 2 | .zero => 0 | .mun => 2 | .exp => 2 | .mult => 2 | .inv => 1 | .one => 0
    | .neutral => 0 | .h => 1 | .pair => 2 | .senc => 2 | .sdec => 2
  funName := fun
    | .xor => "xor" | .zero => "zero" | .mun => "mun" | .exp => "exp" | .mult => "mult"
    | .inv => "inv" | .one => "one" | .neutral => "DH_neutral" | .h => "h" | .pair => "pair"
    | .senc => "senc" | .sdec => "sdec"
  funSymbols := [.xor, .zero, .mun, .exp, .mult, .inv, .one, .neutral, .h, .pair, .senc, .sdec]

def dh : Tamalean.Theories.DHGroup.Symbols sig :=
  ⟨CFun.exp, CFun.mult, CFun.inv, CFun.one, CFun.neutral, by decide⟩

/-! ## The three components, as they are today -/

abbrev X : RTheory sig := Tamalean.Theories.Xor.xorTheory (TSig := sig) CFun.xor CFun.zero
abbrev M : RTheory sig := RTheory.ofAC (AC.acSpec₁ (TSig := sig) CFun.mun)
abbrev D : RTheory sig := Tamalean.Theories.DHGroup.rtheory dh

theorem X_composable : X.Composable := Tamalean.Theories.Xor.xorTheory_composable _ _
theorem M_composable : M.Composable := AC.ofAC_composable _
theorem D_composable : D.Composable := Tamalean.Theories.DHGroup.rtheory_composable dh

/-! ## Disjointness, by evaluation -/

theorem XM_disjoint : X.Disjoint M := by intro f; cases f <;> decide
theorem DX_disjoint : D.Disjoint X := by intro f; cases f <;> decide
theorem DM_disjoint : D.Disjoint M := by intro f; cases f <;> decide

/-! ## The certificates, from the generic theorem -/

theorem XM_normalizing : IsNormalizingFor (X.equations ++ M.equations) (norm (joinTop X M)) :=
  Join.isNormalizingFor XM_disjoint X_composable M_composable
theorem DX_normalizing : IsNormalizingFor (D.equations ++ X.equations) (norm (joinTop D X)) :=
  Join.isNormalizingFor DX_disjoint D_composable X_composable
theorem DM_normalizing : IsNormalizingFor (D.equations ++ M.equations) (norm (joinTop D M)) :=
  Join.isNormalizingFor DM_disjoint D_composable M_composable

/-! ## Terms -/

abbrev T : Type := GTerm sig
def a : T := .fresh 1
def b : T := .fresh 2
def c : T := .fresh 3
def d : T := .fresh 4
def e : T := .fresh 5
def g : T := .const "g"
def xor (s t : T) : T := .func CFun.xor [s, t]
def zero : T := .func CFun.zero []
def mun (s t : T) : T := .func CFun.mun [s, t]
def exp (s t : T) : T := .func CFun.exp [s, t]
def mult (s t : T) : T := .func CFun.mult [s, t]
def inv (s : T) : T := .func CFun.inv [s]
def one : T := .func CFun.one []
def neutral : T := .func CFun.neutral []
def h (s : T) : T := .func CFun.h [s]

abbrev nXM : T → T := norm (joinTop X M)
abbrev nDX : T → T := norm (joinTop D X)
abbrev nDM : T → T := norm (joinTop D M)

/-! ## Mixed terms normalize as in Tamarin (Maude's `red` in Tamarin's module) -/

/-- `red xor(mun(f(1),f(2)), xor(f(3), mun(f(2),f(1))))` gives `f(3)`: the two multisets are
equal modulo AC, so they cancel. -/
example : nXM (xor (mun a b) (xor c (mun b a))) = c := by decide +kernel

/-- `red mun(xor(f(1), f(1)), h(f(3)))` gives `mun(zero, h(f(3)))` (here without the DH part). -/
example : nXM (mun (xor a a) (h c)) = nXM (mun zero (h c)) := by decide +kernel
example : nXM (mun zero (h c)) = mun zero (h c) ∨ nXM (mun zero (h c)) = mun (h c) zero := by
  decide +kernel

/-- `red exp(xor(mun(f(1),f(2)), mun(f(2),f(1))), f(5))` gives `exp(zero, f(5))` (DH with xor:
here the multisets are replaced by hashes, as the pair has no multiset). -/
example : nDX (exp (xor (h a) (h a)) e) = exp zero e := by decide +kernel

/-- `red xor(exp(f(1), f(5)), f(1))`-style collapse through the top: `exp(x, one) = x` turns an
`exp` node into a xor term, which then cancels with its sibling.
`red xor(exp(xor(f(1), f(2)), one), f(1))` gives `f(2)`. -/
example : nDX (xor (exp (xor a b) one) a) = b := by decide +kernel

/-- `red xor(exp(f(1), mult(f(2), f(3))), exp(exp(f(1), f(3)), f(2)))` gives `zero`. -/
example : nDX (xor (exp a (mult b c)) (exp (exp a c) b)) = zero := by decide +kernel

/-- `red exp(exp(xor(zero, f(1)), xor(f(2), f(2))), inv(zero))` gives `f(1)`. -/
example : nDX (exp (exp (xor zero a) (xor b b)) (inv zero)) = a := by decide +kernel

/-- `red mult(xor(f(1),f(2)), inv(xor(f(2),f(1))))` gives `one`: the inverse cancels an
xor-headed factor equal to it modulo xor's AC. -/
example : nDX (mult (xor a b) (inv (xor b a))) = one := by decide +kernel

/-- `red mun(mun(f(1), f(2)), exp(mun(f(1), f(2)), one))` gives `mun(f(1), f(1), f(2), f(2))`:
the `exp` node collapses to a multiset, which is flattened into the outer one. -/
example : nDM (mun (mun a b) (exp (mun a b) one)) = nDM (mun (mun a a) (mun b b)) := by
  decide +kernel

/-- `exp(mun(f(1),f(2)), mult(f(3), inv(f(3))))` gives `mun(f(1), f(2))`. -/
example : nDM (exp (mun a b) (mult c (inv c))) = nDM (mun a b) := by decide +kernel

/-! ## No cancellation across theories -/

example : nXM (xor (mun a b) (mun a c)) ≠ zero := by decide +kernel
example : nDX (mult (xor a b) (inv (xor a c))) ≠ one := by decide +kernel

/-! ## On a component's own terms, the union normalizes as the component -/

example : nXM (xor a (xor b a)) = norm X.top (xor a (xor b a)) := by decide +kernel
example : nXM (mun (mun c a) b) = norm M.top (mun (mun c a) b) := by decide +kernel
example : nDX (exp (exp g a) (mult b (inv a))) = norm D.top (exp (exp g a) (mult b (inv a))) := by
  decide +kernel
example : nDX (xor (h a) (xor zero (h a))) = norm X.top (xor (h a) (xor zero (h a))) := by
  decide +kernel
example : nDM (exp (exp g a) b) = norm D.top (exp (exp g a) b) := by decide +kernel

/-! ## Equalities modulo the union, through the generic certificate -/

/-- `x ⊕ x = 0` at an alien `x` that is itself a collapsed exponentiation. -/
theorem xor_of_collapsed :
    EquationalEq (D.equations ++ X.equations) (xor (exp (h a) one) (h a)) zero :=
  (DX_normalizing _ _).mpr (by decide +kernel)

theorem not_mun_xor :
    ¬ EquationalEq (X.equations ++ M.equations) (xor (mun a b) (mun a c)) zero :=
  fun hE => absurd ((XM_normalizing _ _).mp hE) (by decide +kernel)

/-! ## Three builtins and a destructor equation

The union is itself a composable rewrite theory (`Join.join_composable`), so it iterates, and the
model's destructor layer goes on top of it as on a single builtin. -/

theorem X_ac : Join.ACInTheory X := by unfold Join.ACInTheory; decide
theorem M_ac : Join.ACInTheory M := by unfold Join.ACInTheory; decide
theorem D_ac : Join.ACInTheory D := by unfold Join.ACInTheory; decide

abbrev XM : RTheory sig := RTheory.join X M XM_disjoint X_composable M_composable X_ac M_ac

theorem D_XM_disjoint : D.Disjoint XM := by intro f; cases f <;> decide

/-- Diffie–Hellman, xor and multiset union. -/
abbrev DXM : RTheory sig :=
  RTheory.join D XM D_XM_disjoint D_composable
    (Join.join_composable XM_disjoint X_composable M_composable X_ac M_ac) D_ac
    (Join.join_acInTheory XM_disjoint X_composable M_composable X_ac M_ac)

def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

def Dsenc : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem Dsenc_disjoint : Dsenc.DisjointFrom DXM := ⟨by decide, by decide, by decide⟩

/-- **The model's theory** for `builtins: diffie-hellman, xor, multiset, symmetric-encryption`. -/
abbrev R3 : RTheory sig :=
  RTheory.withDestructors DXM Dsenc
    (Join.join_composable D_XM_disjoint D_composable
      (Join.join_composable XM_disjoint X_composable M_composable X_ac M_ac) D_ac
      (Join.join_acInTheory XM_disjoint X_composable M_composable X_ac M_ac))
    Dsenc_disjoint

/-- **Its certificate**: the generic one of a rewrite theory, nothing per combination. -/
theorem R3_normalizing : IsNormalizingFor R3.equations R3.rNorm := R3.rNorm_isNormalizingFor

/-- The model's equations are the three builtins' and the destructor equation. -/
example : ∀ e, e ∈ R3.equations ↔
    e ∈ D.equations ∨ e ∈ X.equations ∨ e ∈ M.equations ∨ e ∈ Dsenc.equations := by
  intro e
  simp only [RTheory.equations, R3, DXM, XM, RTheory.withDestructors, RTheory.join,
    Join.acJoin, AC.ACSpec.equations, List.flatMap_append, List.mem_append]
  tauto

def senc (s t : T) : T := .func CFun.senc [s, t]
def sdec (s t : T) : T := .func CFun.sdec [s, t]
def m : T := .fresh 9

/-- `red mun(mun(f(1), xor(f(2), zero)), exp(mun(f(1), f(2)), one))` gives
`mun(f(1), f(1), f(2), f(2))`: all three theories in one term. -/
example : R3.rNorm (mun (mun a (xor b zero)) (exp (mun a b) one)) =
    R3.rNorm (mun (mun a a) (mun b b)) := by decide +kernel

/-- `red mun(xor(f(1), f(1)), exp(h(f(3)), mult(f(4), inv(f(4)))))` gives `mun(zero, h(f(3)))`. -/
example : R3.rNorm (mun (xor a a) (exp (h c) (mult d (inv d)))) = R3.rNorm (mun zero (h c)) := by
  decide +kernel

/-- `red exp(xor(mun(f(1),f(2)), mun(f(2),f(1))), f(5))` gives `exp(zero, f(5))`. -/
example : R3.rNorm (exp (xor (mun a b) (mun b a)) e) = exp zero e := by decide +kernel

/-- A key built across the three theories decrypts. -/
example : R3.rNorm (sdec (senc m (xor (exp (h c) one) (mun a b))) (xor (mun b a) (h c))) = m := by
  decide +kernel

/-- A wrong key does not. -/
example : R3.rNorm (sdec (senc m (xor (h c) (mun a b))) (xor (mun a c) (h c))) ≠ m := by
  decide +kernel

/-! ## The swap's theory law of the three-builtin model, from each theory's law

Each theory proves its law once, in the local form (`RTheory.LocalSwapAt`, or `RTheory.UnionAt`
for multiset union); the union and the destructor layer carry it (`Join.localSwapAt_left`/`_right`,
`Join.unionAt_left`/`_right`, `RTheory.withDestructors_localSwapAt`,
`RTheory.withDestructors_unionAt`).  The per-theory parts below would live with the theories. -/

theorem X_localSwap {f : CFun} (hf : X.isOpaque f = false) : X.LocalSwapAt f := by
  have hx : ∀ g : CFun, X.isOpaque g = false ↔ (g = CFun.xor ∨ g = CFun.zero) := by
    intro g; cases g <;> decide
  intro N hN hT hI β hβ args hargs
  exact Tamalean.Theories.Xor.Swap.swap_theory (TSig := sig) CFun.xor CFun.zero
    (fun t => (Tamalean.Theories.Xor.canon_iff (TSig := sig) CFun.xor CFun.zero _).mpr (hN t))
    (fun g hg args => hT g ((hx g).mpr hg) args) hI (fun g hg => hβ g ((hx g).mpr hg)) f
    ((hx f).mp hf) args hargs

theorem D_localSwap {f : CFun} (hf : D.isOpaque f = false) : D.LocalSwapAt f := by
  intro N hN hT _ β hβ args hargs
  exact Tamalean.Theories.DHGroup.Swap.swap_theory
    (fun t => (Tamalean.Theories.DHGroup.canon_iff dh _).mpr (hN t)) hT hβ hf args hargs

theorem M_unionAt : M.UnionAt CFun.mun :=
  RTheory.ofAC_unionAt (AC.acSpec₁ (TSig := sig) CFun.mun) (d := ⟨CFun.mun⟩) rfl

theorem R3_topCanon : TopCanon R3.top :=
  destrTop_topCanon DXM Dsenc
    (Join.join_composable D_XM_disjoint D_composable
      (Join.join_composable XM_disjoint X_composable M_composable X_ac M_ac) D_ac
      (Join.join_acInTheory XM_disjoint X_composable M_composable X_ac M_ac)) Dsenc_disjoint

theorem XM_c : XM.Composable := Join.join_composable XM_disjoint X_composable M_composable X_ac M_ac
theorem XM_a : Join.ACInTheory XM := Join.join_acInTheory XM_disjoint X_composable M_composable X_ac M_ac
theorem DXM_c : DXM.Composable := Join.join_composable D_XM_disjoint D_composable XM_c D_ac XM_a

theorem DXM_localSwap_X {f : CFun} (hf : X.isOpaque f = false) : DXM.LocalSwapAt f :=
  Join.localSwapAt_right D_XM_disjoint D_composable XM_c D_ac XM_a
    (Join.localSwapAt_left XM_disjoint X_composable M_composable X_ac M_ac (X_localSwap hf))

theorem DXM_localSwap_D {f : CFun} (hf : D.isOpaque f = false) : DXM.LocalSwapAt f :=
  Join.localSwapAt_left D_XM_disjoint D_composable XM_c D_ac XM_a (D_localSwap hf)

/-- **The swap's theory law at every symbol of the three builtins**, for the model's normalizer
(the field `GTheory.SwapLaw.theory` at the carrier of `R3`, whose theory is `DXM`'s symbols). -/
theorem R3_swap_theory (f : CFun) (hf : DXM.isOpaque f = false) (β : T → T)
    (hβ : ∀ g, DXM.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))
    (args : List T) (hargs : ∀ a ∈ args, R3.rNorm a = a) :
    R3.rNorm (β (R3.rNorm (.func f args))) = R3.rNorm (.func f (args.map β)) := by
  have sw := fun {f : CFun} (h : DXM.LocalSwapAt f) =>
    RTheory.withDestructors_swap DXM Dsenc DXM_c Dsenc_disjoint h β hβ args hargs
  cases f
  case mun =>
    have hU : R3.UnionAt CFun.mun :=
      RTheory.withDestructors_unionAt _ _ DXM_c Dsenc_disjoint
        (Join.unionAt_right D_XM_disjoint D_composable XM_c D_ac XM_a
          (Join.unionAt_right XM_disjoint X_composable M_composable X_ac M_ac M_unionAt))
    exact hU.swap_theory (hβ CFun.mun hf) args hargs
  case xor => exact sw (DXM_localSwap_X (f := CFun.xor) (by decide))
  case zero => exact sw (DXM_localSwap_X (f := CFun.zero) (by decide))
  case exp => exact sw (DXM_localSwap_D (f := CFun.exp) (by decide))
  case mult => exact sw (DXM_localSwap_D (f := CFun.mult) (by decide))
  case inv => exact sw (DXM_localSwap_D (f := CFun.inv) (by decide))
  case one => exact sw (DXM_localSwap_D (f := CFun.one) (by decide))
  case neutral => exact sw (DXM_localSwap_D (f := CFun.neutral) (by decide))
  all_goals exact absurd hf (by decide)

/-! ## The layer-atom law of the three-builtin model, from each theory's

Normal construction and the origin of the attacker's knowledge read it for the model's theory
symbols (`GTheory.LayerAtomsLaw`). -/

theorem X_layer : LayerAtomsClosed (fun f => !X.isOpaque f) X.top := by
  have h := Tamalean.Theories.Xor.xorTop_layerAtomsClosed (TSig := sig) (xr := CFun.xor)
    (zr := CFun.zero)
  have he : Tamalean.Theories.Xor.xorLayer (TSig := sig) CFun.xor CFun.zero =
      fun f => !X.isOpaque f := by
    funext f; cases f <;> decide
  rw [he] at h
  exact h
theorem D_layer : LayerAtomsClosed (fun f => !D.isOpaque f) D.top :=
  Tamalean.Theories.DHGroup.rtheory_layerAtomsClosed dh
theorem M_layer : LayerAtomsClosed (fun f => !M.isOpaque f) M.top := AC.ofAC_layerAtomsClosed _

theorem R3_layer : LayerAtomsClosed (fun f => !DXM.isOpaque f) R3.top :=
  destrTop_layerAtomsClosed DXM Dsenc Dsenc_disjoint
    (Join.layerAtomsClosed D_XM_disjoint D_layer
      (Join.layerAtomsClosed XM_disjoint X_layer M_layer))

/-! ## The swap's law of a union's carrier, for any protocol signature

Each theory states its laws once (`RTheory.SwapAtEach`); a union gets them (`Join.swapAtEach`); the
carrier of any layered theory with them meets the swap's law and `DestructorNormal`
(`GTheory.swapLaw_withDestructors`, `GTheory.destructorNormal_of_swapAtEach`).  Nothing below is
about a pair of theories except the last example, which only instantiates. -/

section Generic

variable {Sig : GProtocolSignature}

theorem xor_swapAtEach (xr zr : Sig.FunSym) :
    (Tamalean.Theories.Xor.xorTheory xr zr).SwapAtEach := by
  intro f hf
  left
  have hx : ∀ g, (Tamalean.Theories.Xor.xorTheory xr zr).isOpaque g = false ↔
      (g = xr ∨ g = zr) := by
    intro g; simp [Tamalean.Theories.Xor.xorTheory]; tauto
  intro N hN hT hI β hβ args hargs
  exact Tamalean.Theories.Xor.Swap.swap_theory xr zr
    (fun t => (Tamalean.Theories.Xor.canon_iff xr zr _).mpr (hN t))
    (fun g hg args => hT g ((hx g).mpr hg) args) hI (fun g hg => hβ g ((hx g).mpr hg)) f
    ((hx f).mp hf) args hargs

theorem dh_swapAtEach (S : Tamalean.Theories.DHGroup.Symbols Sig.toGTermSignature) :
    (Tamalean.Theories.DHGroup.rtheory S).SwapAtEach := by
  intro f hf
  left
  intro N hN hT _ β hβ args hargs
  exact Tamalean.Theories.DHGroup.Swap.swap_theory
    (fun t => (Tamalean.Theories.DHGroup.canon_iff S _).mpr (hN t)) hT hβ hf args hargs

theorem ac_swapAtEach (A : AC.ACSpec Sig.toGTermSignature) : (RTheory.ofAC A).SwapAtEach :=
  fun f hf => .inr (RTheory.ofAC_unionAt_of_not_opaque A f hf)

/-- **xor with multiset union, under any destructor layer, at any protocol signature where their
symbols are disjoint constructors**: the carrier reads its destructor equations and meets the swap's
law.  The proof only instantiates the generic theorems. -/
example (xr zr mun : Sig.FunSym)
    (hd : (Tamalean.Theories.Xor.xorTheory xr zr).Disjoint (RTheory.ofAC (AC.acSpec₁ mun)))
    (ha₁ : Join.ACInTheory (Tamalean.Theories.Xor.xorTheory xr zr))
    (ha₂ : Join.ACInTheory (RTheory.ofAC (AC.acSpec₁ mun)))
    (D : DestructorRules Sig.toGTermSignature)
    (hD : D.DisjointFrom (RTheory.join _ _ hd (Tamalean.Theories.Xor.xorTheory_composable xr zr)
      (AC.ofAC_composable _) ha₁ ha₂))
    (hRd : ∀ f, Sig.isDestructor f = true → (RTheory.join _ _ hd
      (Tamalean.Theories.Xor.xorTheory_composable xr zr) (AC.ofAC_composable _) ha₁ ha₂).isOpaque f
        = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors _ D
      (Join.join_composable hd (Tamalean.Theories.Xor.xorTheory_composable xr zr)
        (AC.ofAC_composable _) ha₁ ha₂) hD)).DestructorNormal D :=
  GTheory.destructorNormal_of_swapAtEach _ D _ hD hRd hDd
    (Join.swapAtEach hd _ _ ha₁ ha₂ (xor_swapAtEach xr zr) (ac_swapAtEach _))

end Generic

end Tamalean.Test.Theories.Combination
