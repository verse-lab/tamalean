module

public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theory.FreshSubstSound

/-!
# Unions of theories, checked against Tamarin

Three of Tamarin's builtins, xor, multiset union and Diffie–Hellman, united by the one union of
theories (`NormalizedEquationalTheory.Union`): each pair, and the three together, which with a
destructor equation on top form one rewrite theory (`R3`).  Diffie–Hellman and xor unite in the
same way with additively homomorphic encryption, whose sum of ciphertexts merges.  A union is
written by its theories' symbols, checked to be distinct; its normalizer, its laws and its
certificate are the general instance's.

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

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Theories Tamalean.Metatheory.Normalization
  Tamalean.Engine.Normalization
open Tamalean.Metatheory.Theories (NormalizedEquationalTheory)
open Tamalean.Metatheory.Theories.NormalizedEquationalTheory

/-- xor, multiset union, the five Diffie–Hellman symbols, a hash, a pair, symmetric encryption and
the nine symbols of additively homomorphic encryption. -/
inductive CFun where
  | xor | zero | mun | exp | mult | inv | one | neutral | h | pair | senc | sdec
  | henc | hdec | hpk | hadd | hneg | hzero | padd | pneg | pzero
  deriving DecidableEq

def sig : GTermSignature where
  FunSym := CFun
  funArity := fun
    | .xor => 2 | .zero => 0 | .mun => 2 | .exp => 2 | .mult => 2 | .inv => 1 | .one => 0
    | .neutral => 0 | .h => 1 | .pair => 2 | .senc => 2 | .sdec => 2
    | .henc => 2 | .hdec => 2 | .hpk => 1 | .hadd => 2 | .hneg => 1 | .hzero => 0
    | .padd => 2 | .pneg => 1 | .pzero => 0
  funName := fun
    | .xor => "xor" | .zero => "zero" | .mun => "mun" | .exp => "exp" | .mult => "mult"
    | .inv => "inv" | .one => "one" | .neutral => "DH_neutral" | .h => "h" | .pair => "pair"
    | .senc => "senc" | .sdec => "sdec"
    | .henc => "henc" | .hdec => "hdec" | .hpk => "hpk" | .hadd => "hadd" | .hneg => "hneg"
    | .hzero => "hzero" | .padd => "padd" | .pneg => "pneg" | .pzero => "pzero"
  funSymbols := [.xor, .zero, .mun, .exp, .mult, .inv, .one, .neutral, .h, .pair, .senc, .sdec,
    .henc, .hdec, .hpk, .hadd, .hneg, .hzero, .padd, .pneg, .pzero]

/-- No symbol of the signature is a destructor (`Destructors.none`): the engine reads the
destructors from an instance, which a model gets from its layer of destructor equations. -/
instance : Destructors sig := .none _

/-! ## The theories and their unions -/

def dh : DHGroup.Symbols sig :=
  ⟨CFun.exp, CFun.mult, CFun.inv, CFun.one, CFun.neutral, by decide, by decide⟩
def xo : Xor.Symbols sig := ⟨CFun.xor, CFun.zero, rfl⟩
def mu : Multiset.Symbols sig := ⟨CFun.mun, rfl⟩
def he : AdditiveHomomorphicEncryption.Symbols sig :=
  ⟨CFun.henc, CFun.hdec, CFun.hpk, CFun.hadd, CFun.hneg, CFun.hzero, CFun.padd, CFun.pneg,
    CFun.pzero, by decide, by decide⟩

def XM : Union Xor.Symbols Multiset.Symbols sig := ⟨xo, mu, by decide⟩
def DX : Union DHGroup.Symbols Xor.Symbols sig := ⟨dh, xo, by decide⟩
def DM : Union DHGroup.Symbols Multiset.Symbols sig := ⟨dh, mu, by decide⟩

/-- Diffie–Hellman, xor and multiset union. -/
def DXM : Union DHGroup.Symbols (Union Xor.Symbols Multiset.Symbols) sig := ⟨dh, XM, by decide⟩

/-- Diffie–Hellman, xor and additively homomorphic encryption. -/
def DXH : Union (Union DHGroup.Symbols Xor.Symbols) AdditiveHomomorphicEncryption.Symbols sig :=
  ⟨DX, he, by decide⟩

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

def henc (s k : T) : T := .func CFun.henc [s, k]
def hdec (s k : T) : T := .func CFun.hdec [s, k]
def hpk (s : T) : T := .func CFun.hpk [s]
def hadd (s t : T) : T := .func CFun.hadd [s, t]
def hneg (s : T) : T := .func CFun.hneg [s]
def hzero : T := .func CFun.hzero []
def padd (s t : T) : T := .func CFun.padd [s, t]
def pneg (s : T) : T := .func CFun.pneg [s]

abbrev nXM : T → T := (rtheory XM).rNorm
abbrev nDX : T → T := (rtheory DX).rNorm
abbrev nDM : T → T := (rtheory DM).rNorm
abbrev nDXH : T → T := (rtheory DXH).rNorm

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

/-! ## A theory whose sum merges, next to Diffie–Hellman and xor

Maude reduces here in the same module with the encryption's rules added: each group's as
Diffie–Hellman's, the merge and the negation of ciphertexts, `henc(pzero, k) = hzero`, and
decryption. -/

/-- Maude 3.5.1: `red hdec(hadd(henc(exp(h(f(1)), one), hpk(f(3))), henc(xor(f(2), f(2)),
hpk(f(3)))), f(3))` gives `padd(zero, h(f(1)))`.  The merge adds plaintexts of the two other
theories. -/
example : nDXH (hdec (hadd (henc (exp (h a) one) (hpk c)) (henc (xor b b) (hpk c))) c) =
    nDXH (padd zero (h a)) := by decide +kernel

/-- Maude 3.5.1, the same module: `red hadd(henc(f(1), mult(f(2), f(3))), henc(pneg(f(1)),
mult(f(3), f(2))))` gives `hzero`.  The keys are equal modulo Diffie–Hellman's AC. -/
example : nDXH (hadd (henc a (mult b c)) (henc (pneg a) (mult c b))) = hzero := by decide +kernel

/-- Maude 3.5.1, the same module: `red xor(hdec(hadd(henc(f(1), hpk(f(3))), henc(f(2),
hpk(f(3)))), f(3)), padd(f(2), f(1)))` gives `zero`.  The merged plaintext cancels under xor. -/
example : nDXH (xor (hdec (hadd (henc a (hpk c)) (henc b (hpk c))) c) (padd b a)) = zero := by
  decide +kernel

/-- Maude 3.5.1, the same module: `red hneg(henc(exp(f(1), one), f(2)))` gives
`henc(pneg(f(1)), f(2))`.  The merge negates a ciphertext in its plaintext. -/
example : nDXH (hneg (henc (exp a one) b)) = henc (pneg a) b := by decide +kernel

/-! ## No cancellation across theories -/

example : nXM (xor (mun a b) (mun a c)) ≠ zero := by decide +kernel
example : nDX (mult (xor a b) (inv (xor a c))) ≠ one := by decide +kernel
example : nDM (mun (exp a b) (exp a c)) ≠ nDM (exp a (mult b c)) := by decide +kernel
/-- xor's `zero` is no unit of the plaintexts' sum. -/
example : nDXH (hadd (henc a c) (henc zero c)) ≠ henc a c := by decide +kernel

/-! ## On a component's own terms, the union normalizes as the component -/

example : nXM (xor a (xor b a)) = (rtheory xo).rNorm (xor a (xor b a)) := by decide +kernel
example : nXM (mun (mun c a) b) = (rtheory mu).rNorm (mun (mun c a) b) := by decide +kernel
example : nDX (exp (exp g a) (mult b (inv a))) =
    (rtheory dh).rNorm (exp (exp g a) (mult b (inv a))) := by decide +kernel
example : nDX (xor (h a) (xor zero (h a))) = (rtheory xo).rNorm (xor (h a) (xor zero (h a))) := by
  decide +kernel
example : nDM (exp (exp g a) b) = (rtheory dh).rNorm (exp (exp g a) b) := by decide +kernel

/-! ## Equalities modulo the union, through the generic certificate -/

/-- **A theory's normal form decides its equations**, a union's as any other's. -/
theorem normalizing {Symbols : GTermSignature → Type} [NormalizedEquationalTheory Symbols]
    (S : Symbols sig) : IsNormalizingFor (EquationalTheory.equations S) (rtheory S).rNorm :=
  isNormalizingFor (Theories.SymbolNormalizer.cert (laws S))

/-- `x ⊕ x = 0` at an `x` that is itself a collapsed exponentiation. -/
theorem xor_of_collapsed :
    EquationalEq (EquationalTheory.equations dh ++ EquationalTheory.equations xo)
      (xor (exp (h a) one) (h a)) zero :=
  (normalizing DX _ _).mpr (by decide +kernel)

/-- Two different multisets do not cancel under xor. -/
theorem not_mun_xor :
    ¬ EquationalEq (EquationalTheory.equations xo ++ EquationalTheory.equations mu)
      (xor (mun a b) (mun a c)) zero :=
  fun hE => absurd ((normalizing XM _ _).mp hE) (by decide +kernel)

/-! ## Three builtins and a destructor equation

The union is itself a theory, so it unites with a third (`DXM`), and the model's destructor layer
goes on top of it as on a single builtin. -/

/-- The union keeps multiset union's union (`RTheory.unions`), at which its carrier splits
equations. -/
example : (rtheory XM).unions = [.mun] ∧ (rtheory DXM).unions = [.mun] := ⟨rfl, rfl⟩

def sdecRule : GRewriteRule sig :=
  { head := .sdec, args := [.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
    rhs := .metaVar ⟨0⟩ }

@[instance_reducible] def Dsenc : DestructorRules sig where
  rules := [sdecRule]
  rhs_admitted := by decide
  heads_nodup := by decide
  args_freshFree := by decide

theorem Dsenc_disjoint : Dsenc.DisjointFrom (rtheory DXM) := ⟨by decide, by decide, by decide⟩

/-- **The model's theory** for `builtins: diffie-hellman, xor, multiset, symmetric-encryption`. -/
abbrev R3 : RTheory sig :=
  RTheory.withDestructors (rtheory DXM) Dsenc (composable DXM) Dsenc_disjoint

/-- **Its certificate**: the generic one of a rewrite theory, nothing per combination. -/
theorem R3_normalizing : IsNormalizingFor R3.equations R3.rNorm := R3.rNorm_isNormalizingFor

/-- The model's equations are the three builtins' and the destructor equation. -/
example : ∀ e, e ∈ R3.equations ↔ (e ∈ EquationalTheory.equations dh ∨
    e ∈ EquationalTheory.equations xo ∨ e ∈ EquationalTheory.equations mu) ∨
      e ∈ Dsenc.equations := by
  intro e
  rw [show R3.equations = (rtheory DXM).equations ++ Dsenc.equations from
    (List.append_assoc ..).symm, List.mem_append, rtheory_equations, Union.mem_equations,
    Union.mem_equations]
  rfl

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

/-! ## The swap's theory law of the three-builtin model

Every theory has it in local form (`swapAtEach`), a union as any other, and the destructor layer
keeps it (`RTheory.withDestructors_swap`, `RTheory.withDestructors_unionAt`).  Nothing below is
proved per symbol. -/

/-- **The swap's theory law at every symbol of the three builtins**, for the model's normalizer
(the field `GTheory.SwapLaw.theory` at the carrier of `R3`, whose theory is `DXM`'s symbols). -/
theorem R3_swap_theory (f : CFun) (hf : (rtheory DXM).isOpaque f = false) (β : T → T)
    (hβ : ∀ g, (rtheory DXM).isOpaque g = false → ∀ args,
      β (.func g args) = .func g (args.map β))
    (args : List T) (hargs : ∀ a ∈ args, R3.rNorm a = a) :
    R3.rNorm (β (R3.rNorm (.func f args))) = R3.rNorm (.func f (args.map β)) := by
  rcases swapAtEach DXM f hf with h | h
  · exact RTheory.withDestructors_swap _ Dsenc (composable DXM) Dsenc_disjoint h β hβ args hargs
  · exact (RTheory.withDestructors_unionAt _ _ (composable DXM) Dsenc_disjoint h).swap_theory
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

/-! ## The layer-atom law of the three-builtin model

Normal construction and the origin of the attacker's knowledge read it for the model's theory
symbols (`GTheory.LayerAtomsLaw`). -/

theorem R3_layer : LayerAtomsClosed (fun f => !(rtheory DXM).isOpaque f) R3.top :=
  destrTop_layerAtomsClosed _ Dsenc Dsenc_disjoint (layerAtomsClosed DXM)

/-! ## Any two theories, at any protocol signature -/

section Generic

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
  {S₁ S₂ : GTermSignature → Type} [NormalizedEquationalTheory S₁] [NormalizedEquationalTheory S₂]

/-- Two theories under any destructor layer, where their symbols are constructors: the carrier
reads its destructor equations. -/
example (S : Union S₁ S₂ Sig.toGTermSignature) (D : DestructorRules Sig.toGTermSignature)
    (hD : D.DisjointFrom (rtheory S))
    (hRd : ∀ f, Sig.isDestructor f = true → (rtheory S).isOpaque f = true)
    (hDd : (D.rules.all fun r => Sig.isDestructor r.head) = true) :
    (carrier S D hD).DestructorNormal D :=
  GTheory.destructorNormal_of_swapAtEach _ D _ hD hRd hDd (swapAtEach S)

/-- The module of group elements with xor has the swap's laws. -/
example (S : Union DHModule.Symbols Xor.Symbols Sig.toGTermSignature) : (rtheory S).SwapAtEach :=
  swapAtEach S

end Generic

end Tamalean.Test.Theories.Combination
