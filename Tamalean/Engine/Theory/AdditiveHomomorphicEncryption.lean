module

public import Tamalean.Engine.Theory.DHGroupNormalize
public import Tamalean.Spec.Model.Theories.AdditiveHomomorphicEncryption

@[expose] public section

open Tamalean.Engine
open Tamalean.Spec

/-!
# Additively homomorphic encryption: the normalizer

The builtin `additive-homomorphic-encryption` (`Theories.AdditiveHomomorphicEncryption`):
encryption `henc(m, hpk(k))`, decryption `hdec`, and two abelian groups, of plaintexts (`padd`,
`pneg`, `pzero`) and of ciphertexts (`hadd`, `hneg`, `hzero`), with
`hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`.

## The normal form

One bottom-up normalizing constructor, `top`.  Both groups are normalized as the Diffie–Hellman
group's `mult` (`DHGroup.gmul`, `DHGroup.ginv`): a signed bag of atoms, written back in Lankford
normal form.

* `henc(m, k)` (`hencTop`) distributes over the plaintext group: the ciphertext sum of `henc(x, k)`
  over the signed atoms `x` of `m`.  So `henc(pzero, k)` is `hzero`, and a ciphertext atom
  `henc(x, k)` has a plaintext atom `x`.
* `hdec(c, s)` (`hdecTop`) decrypts when every atom of `c` is a ciphertext under `hpk(s)`: the
  plaintext sum of their plaintexts, with their signs (`pzero` for `hzero`).  Otherwise it stays.

Structural recursion only, so the kernel evaluates `norm (top S)` under `decide`.
-/

namespace Tamalean.Engine.Theory.AdditiveHomomorphicEncryption

open Tamalean.Spec.Theories.AdditiveHomomorphicEncryption
open Tamalean.Engine.Normalization
open Tamalean.Engine.Theories.DHGroup (SBag gflat gNF gmul ginv)

variable {TSig : GTermSignature}

/-- Distinct `padd` and `hadd` give an AC specification with one declaration per symbol. -/
theorem acSpec_decls_nodup {henc hdec hpk hadd hneg hzero padd pneg pzero : TSig.FunSym}
    (distinct : [henc, hdec, hpk, hadd, hneg, hzero, padd, pneg, pzero].Nodup) :
    ([⟨padd⟩, ⟨hadd⟩] : List (AC.SpineDecl TSig)).Pairwise (fun a b => a.head ≠ b.head) := by
  have h := distinct
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq, ne_eq,
    List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  exact fun e => h.2.2.2.1.2.2.1 e.symm

/-- AC for `padd` and `hadd`, as the engine's AC declarations. -/
def acSpec (S : Symbols TSig) : AC.ACSpec TSig where
  decls := [⟨S.padd⟩, ⟨S.hadd⟩]
  decls_nodup := acSpec_decls_nodup S.distinct

/-- The theory's equations in the form of the engine's AC declarations. -/
theorem eqs_eq (S : Symbols TSig) :
    EquationalTheory.equations S = (acSpec S).equations ++ eqsWithoutAC S := rfl

/-! ## Encryption and decryption -/

/-- The ciphertexts `henc(x, k)` of a signed bag of plaintexts `x`. -/
def encBag (henc : TSig.FunSym) (k : GTerm TSig) (X : SBag TSig) : SBag TSig :=
  (X.1.map fun x => .func henc [x, k], X.2.map fun x => .func henc [x, k])

/-- **Encryption**: the ciphertext sum of `henc(x, k)` over the signed plaintext atoms `x` of
`m`. -/
def hencTop (S : Symbols TSig) (m k : GTerm TSig) : GTerm TSig :=
  gNF S.hadd S.hneg S.hzero (encBag S.henc k (gflat S.padd S.pneg S.pzero m))

/-- `t` is a ciphertext `henc(_, k)`. -/
def isEncUnder (henc : TSig.FunSym) (k : GTerm TSig) : GTerm TSig → Bool
  | .func f [_, k'] => decide (f = henc) && decide (k' = k)
  | _ => false

/-- Every atom of the bag is a ciphertext `henc(_, k)`. -/
def allEncUnder (henc : TSig.FunSym) (k : GTerm TSig) (X : SBag TSig) : Bool :=
  X.1.all (isEncUnder henc k) && X.2.all (isEncUnder henc k)

/-- The plaintext of a ciphertext `henc(x, _)`. -/
def plain : GTerm TSig → GTerm TSig
  | .func _ [x, _] => x
  | t => t

/-- The plaintexts of a bag of ciphertexts. -/
def plainBag (X : SBag TSig) : SBag TSig := (X.1.map plain, X.2.map plain)

/-- **Decryption**: the plaintext sum of the plaintexts of `c`'s signed atoms, when each is a
ciphertext under `hpk(s)`; else stuck. -/
def hdecTop (S : Symbols TSig) (c s : GTerm TSig) : GTerm TSig :=
  if allEncUnder S.henc (.func S.hpk [s]) (gflat S.hadd S.hneg S.hzero c) then
    gNF S.padd S.pneg S.pzero (plainBag (gflat S.hadd S.hneg S.hzero c))
  else .func S.hdec [c, s]

/-! ## The normalizing constructor -/

/-- **The normalizing constructor.**  Unary `pneg` and `hneg` nodes and binary `padd`, `hadd`,
`henc` and `hdec` nodes are rewritten; everything else is `GTerm.func`. -/
@[noinline] def top (S : Symbols TSig) : NormConstructor TSig := fun f args =>
  match args with
  | [a] =>
      if f = S.pneg then ginv S.padd S.pneg S.pzero a
      else if f = S.hneg then ginv S.hadd S.hneg S.hzero a
      else .func f [a]
  | [a, b] =>
      if f = S.padd then gmul S.padd S.pneg S.pzero a b
      else if f = S.hadd then gmul S.hadd S.hneg S.hzero a b
      else if f = S.henc then hencTop S a b
      else if f = S.hdec then hdecTop S a b
      else .func f [a, b]
  | _ => .func f args

/-- **The normalizer.** -/
def heNorm (S : Symbols TSig) : GTerm TSig → GTerm TSig := norm (top S)

/-- Argument-wise heads: everything but the nine symbols. -/
@[noinline] def opaqueGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.henc) && !decide (f = S.hdec) && !decide (f = S.hpk) && !decide (f = S.hadd) &&
    !decide (f = S.hneg) && !decide (f = S.hzero) && !decide (f = S.padd) &&
    !decide (f = S.pneg) && !decide (f = S.pzero)

/-- Shape-preserving heads: everything but the six rewritten ones (`hpk`, `hzero` and `pzero`
are never rewritten). -/
@[noinline] def shapeGate (S : Symbols TSig) (f : TSig.FunSym) : Bool :=
  !decide (f = S.henc) && !decide (f = S.hdec) && !decide (f = S.hadd) &&
    !decide (f = S.hneg) && !decide (f = S.padd) && !decide (f = S.pneg)

end Tamalean.Engine.Theory.AdditiveHomomorphicEncryption
