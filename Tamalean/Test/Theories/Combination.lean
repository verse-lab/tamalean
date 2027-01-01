module

public import Tamalean.Metatheory.Theory.JoinSound
public import Tamalean.Metatheory.Theory.ACComposable
public import Tamalean.Metatheory.Theories.Xor.Composable
public import Tamalean.Metatheory.Theories.DHGroup.Composable
public import Tamalean.Metatheory.Textbook.DestructorConstructions.SwapAtEach
public import Tamalean.Metatheory.Theory.JoinLaws
public import Tamalean.Metatheory.Theory.FreshSubstSound
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.Xor.Atoms
public import Tamalean.Metatheory.Proof.Invariants.ACLayerAtoms
public import Tamalean.Metatheory.Theories.Builtins

/-!
# Unions of builtin theories, checked against Tamarin

Three of Tamarin's builtins: xor, multiset union and Diffie–Hellman, as rewrite theories
(`Xor.rtheory`, the AC engine's `RTheory.ofAC (acSpec₁ mun)`, `DHGroup.rtheory`).  Each pair is combined
by the one generic construction `joinTop` (`Engine/Theory/Join.lean`), with its certificate from
the generic `Join.isNormalizingFor` (`Metatheory/Theory/JoinSound.lean`).  The three together, with a
destructor equation on top, form one rewrite theory (`R3`).

The expected normal forms come from Maude 3.5.1, reducing in the module Tamarin 1.12.0 generates
for `builtins: diffie-hellman, xor, multiset` (`ppTheory`, `lib/term/src/Term/Maude/Parser.hs`,
with the rules of `lib/term/src/Term/Builtin/Rules.hs`).  Each such row is quoted in a comment:
the `red` command and Maude's result.  Maude's fresh names `f(i)` are `.fresh i` here.  Maude
lists the arguments of an AC symbol in its own order; where the result has several arguments
under an AC symbol, the test compares the normal forms of the mixed term and of Maude's result.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Theories.Combination

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization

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

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig := .none _

def dh : Tamalean.Engine.Theories.DHGroup.Symbols sig :=
  ⟨CFun.exp, CFun.mult, CFun.inv, CFun.one, CFun.neutral, by decide, by decide⟩

/-! ## The three components, as they are today -/

abbrev X : RTheory sig := Tamalean.Metatheory.Theories.Xor.rtheory (TSig := sig) CFun.xor CFun.zero
abbrev M : RTheory sig := RTheory.ofAC (AC.acSpec₁ (TSig := sig) CFun.mun)
abbrev D : RTheory sig := Tamalean.Metatheory.Theories.DHGroup.rtheory dh

theorem X_composable : X.Composable := Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _
theorem M_composable : M.Composable := AC.ofAC_composable _
theorem D_composable : D.Composable := Tamalean.Metatheory.Theories.DHGroup.rtheory_composable dh

/-! ## The pairs: disjointness by evaluation, certificates from the generic theorem -/

theorem XM_disjoint : X.Disjoint M := by intro f; cases f <;> decide
theorem DX_disjoint : D.Disjoint X := by intro f; cases f <;> decide
theorem DM_disjoint : D.Disjoint M := by intro f; cases f <;> decide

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

/-! ## Mixed terms of two theories normalize as in Tamarin

Five of the eight rows involve two theories only; they are checked on the pair.  The other three
are checked on `R3` below. -/

/-- Maude 3.5.1, the module Tamarin 1.12.0 generates for `builtins: diffie-hellman, xor, multiset`:
`red xor(exp(xor(f(1), f(2)), one), f(1))` gives `f(2)`.  The unit exponent turns an `exp` node
into a xor term, which then cancels with its sibling. -/
example : nDX (xor (exp (xor a b) one) a) = b := by decide +kernel

/-- Maude 3.5.1, the same module: `red xor(exp(f(1), mult(f(2), f(3))),
exp(exp(f(1), f(3)), f(2)))` gives `zero`. -/
example : nDX (xor (exp a (mult b c)) (exp (exp a c) b)) = zero := by decide +kernel

/-- Maude 3.5.1, the same module: `red xor(mun(f(1),f(2)), xor(f(3), mun(f(2),f(1))))` gives
`f(3)`.  The two multisets are equal modulo AC, so they cancel. -/
example : nXM (xor (mun a b) (xor c (mun b a))) = c := by decide +kernel

/-- Maude 3.5.1, the same module: `red exp(exp(xor(f(1), zero), xor(f(2), f(2))), inv(zero))`
gives `f(1)`.  xor's `zero` is an atom for Diffie–Hellman. -/
example : nDX (exp (exp (xor a zero) (xor b b)) (inv zero)) = a := by decide +kernel

/-- Maude 3.5.1, the same module: `red mult(xor(f(1),f(2)), inv(xor(f(2),f(1))))` gives `one`.
The inverse cancels a xor-headed factor equal to it modulo xor's AC. -/
example : nDX (mult (xor a b) (inv (xor b a))) = one := by decide +kernel

/-! Pair versions of the three-theory rows below, with one theory replaced by a hash. -/

example : nXM (mun (xor a a) (h c)) = nXM (mun zero (h c)) := by decide +kernel
example : nDX (exp (xor (h a) (h a)) e) = exp zero e := by decide +kernel
example : nDM (mun (mun a b) (exp (mun a b) one)) = nDM (mun (mun a a) (mun b b)) := by
  decide +kernel
example : nDM (exp (mun a b) (mult c (inv c))) = nDM (mun a b) := by decide +kernel

/-! ## No cancellation across theories -/

example : nXM (xor (mun a b) (mun a c)) ≠ zero := by decide +kernel
example : nDX (mult (xor a b) (inv (xor a c))) ≠ one := by decide +kernel
example : nDM (mun (exp a b) (exp a c)) ≠ nDM (exp a (mult b c)) := by decide +kernel

/-! ## On a component's own terms, the union normalizes as the component -/

example : nXM (xor a (xor b a)) = norm X.top (xor a (xor b a)) := by decide +kernel
example : nXM (mun (mun c a) b) = norm M.top (mun (mun c a) b) := by decide +kernel
example : nDX (exp (exp g a) (mult b (inv a))) = norm D.top (exp (exp g a) (mult b (inv a))) := by
  decide +kernel
example : nDX (xor (h a) (xor zero (h a))) = norm X.top (xor (h a) (xor zero (h a))) := by
  decide +kernel
example : nDM (exp (exp g a) b) = norm D.top (exp (exp g a) b) := by decide +kernel

/-! ## Equalities modulo the union, through the generic certificate -/

/-- `x ⊕ x = 0` at an `x` that is itself a collapsed exponentiation. -/
theorem xor_of_collapsed :
    EquationalEq (D.equations ++ X.equations) (xor (exp (h a) one) (h a)) zero :=
  (DX_normalizing _ _).mpr (by decide +kernel)

/-- Two different multisets do not cancel under xor. -/
theorem not_mun_xor :
    ¬ EquationalEq (X.equations ++ M.equations) (xor (mun a b) (mun a c)) zero :=
  fun hE => absurd ((XM_normalizing _ _).mp hE) (by decide +kernel)

/-! ## Three builtins and a destructor equation

The union is itself a composable rewrite theory (`Join.join_composable`), so it iterates, and the model's destructor layer goes on
top of it as on a single builtin. -/

abbrev XM : RTheory sig := RTheory.join X M XM_disjoint X_composable M_composable

theorem XM_composable : XM.Composable :=
  Join.join_composable XM_disjoint X_composable M_composable

theorem D_XM_disjoint : D.Disjoint XM := by intro f; cases f <;> decide

/-- Diffie–Hellman, xor and multiset union. -/
abbrev DXM : RTheory sig := RTheory.join D XM D_XM_disjoint D_composable XM_composable

/-- The union keeps multiset union's union (`RTheory.unions`), at which its carrier splits
equations. -/
example : XM.unions = [.mun] ∧ DXM.unions = [.mun] := ⟨rfl, rfl⟩

def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

@[instance_reducible] def Dsenc : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem Dsenc_disjoint : Dsenc.DisjointFrom DXM := ⟨by decide, by decide, by decide⟩

/-- **The model's theory** for `builtins: diffie-hellman, xor, multiset, symmetric-encryption`. -/
abbrev R3 : RTheory sig :=
  RTheory.withDestructors DXM Dsenc
    (Join.join_composable D_XM_disjoint D_composable XM_composable) Dsenc_disjoint

/-- **Its certificate**: the generic one of a rewrite theory, nothing per combination. -/
theorem R3_normalizing : IsNormalizingFor R3.equations R3.rNorm := R3.rNorm_isNormalizingFor

/-- The model's equations are the three builtins' and the destructor equation. -/
example : ∀ e, e ∈ R3.equations ↔
    e ∈ D.equations ∨ e ∈ X.equations ∨ e ∈ M.equations ∨ e ∈ Dsenc.equations := by
  intro e
  simp only [RTheory.equations, R3, DXM, XM, RTheory.withDestructors, RTheory.join,
    acJoin, AC.ACSpec.equations, List.flatMap_append, List.mem_append]
  tauto

def senc (s t : T) : T := .func CFun.senc [s, t]
def sdec (s t : T) : T := .func CFun.sdec [s, t]
def m : T := .fresh 9

/-- Maude 3.5.1, the module Tamarin 1.12.0 generates for `builtins: diffie-hellman, xor,
multiset`: `red mun(xor(f(1), f(1)), exp(h(f(3)), mult(f(4), inv(f(4)))))` gives
`mun(zero, h(f(3)))`. -/
example : R3.rNorm (mun (xor a a) (exp (h c) (mult d (inv d)))) = R3.rNorm (mun zero (h c)) := by
  decide +kernel

/-- Maude 3.5.1, the same module: `red exp(xor(mun(f(1),f(2)), mun(f(2),f(1))), f(5))` gives
`exp(zero, f(5))`. -/
example : R3.rNorm (exp (xor (mun a b) (mun b a)) e) = exp zero e := by decide +kernel

/-- Maude 3.5.1, the same module: `red mun(mun(f(1), xor(f(2), zero)), exp(mun(f(1), f(2)),
one))` gives `mun(f(1), f(1), f(2), f(2))`.  All three theories in one term. -/
example : R3.rNorm (mun (mun a (xor b zero)) (exp (mun a b) one)) =
    R3.rNorm (mun (mun a a) (mun b b)) := by decide +kernel

/-- On terms of xor and multiset only, `R3` normalizes as their union. -/
example : R3.rNorm (mun (xor a a) (h c)) = nXM (mun (xor a a) (h c)) := by decide +kernel

/-- A key built across the three theories decrypts. -/
example : R3.rNorm (sdec (senc m (xor (exp (h c) one) (mun a b))) (xor (mun b a) (h c))) = m := by
  decide +kernel

/-- A wrong key does not. -/
example : R3.rNorm (sdec (senc m (xor (h c) (mun a b))) (xor (mun a c) (h c))) ≠ m := by
  decide +kernel

/-- Decryption modulo the three theories, as an equality of the model's theory. -/
theorem sdec_across : EquationalEq R3.equations
    (sdec (senc m (xor (exp (h c) one) (mun a b))) (xor (mun b a) (h c))) m :=
  (R3_normalizing _ _).mpr (by decide +kernel)

/-! ## The swap's theory law of the three-builtin model, from each theory's law

Each theory states its law once, in local form, next to the theory (`RTheory.ofAC_swapAtEach`),
or has it as a composable theory (xor and Diffie–Hellman, `RTheory.Composable.swapAtEach`).  The
union carries it (`Join.swapAtEach`), and so does the destructor layer
(`RTheory.withDestructors_swap`, `RTheory.withDestructors_unionAt`).  Nothing below is proved per symbol. -/

theorem DXM_composable : DXM.Composable :=
  Join.join_composable D_XM_disjoint D_composable XM_composable

theorem DXM_swapAtEach : DXM.SwapAtEach :=
  Join.swapAtEach D_XM_disjoint D_composable XM_composable
    (Tamalean.Metatheory.Theories.DHGroup.rtheory_composable dh).swapAtEach
    (Join.swapAtEach XM_disjoint X_composable M_composable
      (Tamalean.Metatheory.Theories.Xor.rtheory_composable _ _).swapAtEach
      (RTheory.ofAC_swapAtEach _))

/-- **The swap's theory law at every symbol of the three builtins**, for the model's normalizer
(the field `GTheory.SwapLaw.theory` at the carrier of `R3`, whose theory is `DXM`'s symbols). -/
theorem R3_swap_theory (f : CFun) (hf : DXM.isOpaque f = false) (β : T → T)
    (hβ : ∀ g, DXM.isOpaque g = false → ∀ args, β (.func g args) = .func g (args.map β))
    (args : List T) (hargs : ∀ a ∈ args, R3.rNorm a = a) :
    R3.rNorm (β (R3.rNorm (.func f args))) = R3.rNorm (.func f (args.map β)) := by
  rcases DXM_swapAtEach f hf with h | h
  · exact RTheory.withDestructors_swap DXM Dsenc DXM_composable Dsenc_disjoint h β hβ args
      hargs
  · exact (RTheory.withDestructors_unionAt _ _ DXM_composable Dsenc_disjoint h).swap_theory
      (hβ f hf) args hargs

/-! An instance: `β₀` puts `b ⊕ c` for the name `a`.  A renaming of names commutes with every
symbol, so the law applies, and normalizing the arguments first or not gives the same term. -/

/-- Put `b ⊕ c` for `a`. -/
def β₀ : T → T := GTerm.substFresh fun n => if n = 1 then xor b c else .fresh n

theorem β₀_func (g : CFun) (args : List T) : β₀ (.func g args) = .func g (args.map β₀) := by
  unfold β₀; exact GTerm.substFresh_func _ g args

theorem swap_instance :
    R3.rNorm (β₀ (R3.rNorm (xor a (mun b (xor a c))))) =
      R3.rNorm (xor (β₀ a) (β₀ (mun b (xor a c)))) :=
  R3_swap_theory .xor (by decide) β₀ (fun g _ args => β₀_func g args) [a, mun b (xor a c)]
    (by decide +kernel)

/-- Both sides, computed: `(b ⊕ c) ⊕ (b ∪ ((b ⊕ c) ⊕ c))` is `b ⊕ c ⊕ (b ∪ b)`. -/
example : R3.rNorm (β₀ (R3.rNorm (xor a (mun b (xor a c))))) =
    R3.rNorm (xor b (xor c (mun b b))) := by
  decide +kernel

/-! ## The layer-atom law of the three-builtin model, from each theory's

Normal construction and the origin of the attacker's knowledge read it for the model's theory
symbols (`GTheory.LayerAtomsLaw`). -/

theorem X_layer : LayerAtomsClosed (fun f => !X.isOpaque f) X.top :=
  Tamalean.Metatheory.Theories.SymbolNormalizer.layerAtomsClosed
    (Tamalean.Metatheory.Theories.Xor.laws _ _)
theorem D_layer : LayerAtomsClosed (fun f => !D.isOpaque f) D.top :=
  Tamalean.Metatheory.Theories.DHGroup.rtheory_layerAtomsClosed dh
theorem M_layer : LayerAtomsClosed (fun f => !M.isOpaque f) M.top := AC.ofAC_layerAtomsClosed _

theorem R3_layer : LayerAtomsClosed (fun f => !DXM.isOpaque f) R3.top :=
  destrTop_layerAtomsClosed DXM Dsenc Dsenc_disjoint
    (Join.layerAtomsClosed D_XM_disjoint D_layer
      (Join.layerAtomsClosed XM_disjoint X_layer M_layer))

/-! ## The swap's law of a union's carrier, for any protocol signature

The carrier of any layered theory whose symbols all have the law in local form meets the swap's law
and `DestructorNormal` (`GTheory.swapLaw_withDestructors`,
`GTheory.destructorNormal_of_swapAtEach`).  The examples below only instantiate the generic
theorems. -/

section Generic

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- xor with multiset union, under any destructor layer, at any protocol signature where their
symbols are disjoint constructors: the carrier reads its destructor equations. -/
example (xr zr mun : Sig.FunSym)
    (hd : (Tamalean.Metatheory.Theories.Xor.rtheory xr zr).Disjoint (RTheory.ofAC (AC.acSpec₁ mun)))
    (D : DestructorRules Sig.toGTermSignature)
    (hD : D.DisjointFrom (RTheory.join _ _ hd (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr)
      (AC.ofAC_composable _)))
    (hRd : ∀ f, Sig.isDestructor f = true → (RTheory.join _ _ hd
      (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr) (AC.ofAC_composable _)).isOpaque f
        = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (GTheory.ofRTheory (RTheory.withDestructors _ D
      (Join.join_composable hd (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr)
        (AC.ofAC_composable _)) hD)).DestructorNormal D :=
  GTheory.destructorNormal_of_swapAtEach _ D _ hD hRd hDd
    (Join.swapAtEach hd _ _ (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr).swapAtEach
      (RTheory.ofAC_swapAtEach _))

open Tamalean.Metatheory.Theories (NormalizedEquationalTheory) in
/-- The module of group elements with xor: the module's law, from its composability, composes like
the others. -/
example (S : Tamalean.Engine.Theories.DHModule.Symbols Sig.toGTermSignature)
    (xr zr : Sig.FunSym)
    (hd : (NormalizedEquationalTheory.rtheory S).Disjoint
      (Tamalean.Metatheory.Theories.Xor.rtheory xr zr)) :
    (RTheory.join _ _ hd (NormalizedEquationalTheory.composable S)
      (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr)).SwapAtEach :=
  Join.swapAtEach hd _ _ (NormalizedEquationalTheory.composable S).swapAtEach
    (Tamalean.Metatheory.Theories.Xor.rtheory_composable xr zr).swapAtEach

end Generic

/-! ## xor and multiset union as tables -/

open Tamalean.Metatheory.Theories in
/-- United as tables, xor and multiset union have their laws from each table's check: the pair
needs only its symbols distinct. -/
example : NormalizedEquationalTheory.Union Tamalean.Engine.Theories.Xor.Symbols
    Tamalean.Engine.Theories.Multiset.Symbols sig where
  left := ⟨.xor, .zero, rfl⟩
  right := ⟨.mun, rfl⟩
  nodup := by decide

open Tamalean.Metatheory.Theories in
example : NormalizedEquationalTheory (NormalizedEquationalTheory.Union
    Tamalean.Engine.Theories.Xor.Symbols Tamalean.Engine.Theories.Multiset.Symbols) :=
  inferInstance

end Tamalean.Test.Theories.Combination
