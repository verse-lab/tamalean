module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# Frontend: Tamarin's signature builtins, implicit pairing, declared symbols

The subterm-convergent builtins of Tamarin 1.10 expand to exactly Tamarin's function symbols
and equations (the theory `tamarin-prover` prints for them):

* `hashing` — `h/1`;
* `symmetric-encryption` — `senc/2`, `sdec/2`; `sdec(senc(m, k), k) = m`;
* `asymmetric-encryption` — `aenc/2`, `adec/2`, `pk/1`; `adec(aenc(m, pk(k)), k) = m`;
* `signing` — `sign/2`, `verify/3`, `pk/1`, `true/0`; `verify(sign(m, k), m, pk(k)) = true`;
* `revealing-signing` — `revealSign/2`, `revealVerify/3`, `getMessage/1`, `pk/1`, `true/0`;
  `revealVerify(revealSign(m, k), m, pk(k)) = true`, `getMessage(revealSign(m, k)) = m`.

Implicit pairing (`pair/2`, `fst/1`, `snd/1`, `fst(<x, y>) = x`, `snd(<x, y>) = y`) is in every
theory.  The blocks below check, by `rfl` and `decide`, the generated signature, equations and
attacker rules, and that each equation holds in the registry's normalizer (and a near miss
does not).  The rejection tests pin the errors for what Tamarin rejects: undeclared symbols,
conflicting arities, reserved names, facts used inconsistently.
-/

@[expose] public section

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Frontend
open Tamalean.Spec

namespace Tamalean.Test.Frontend.Signature

/-! ## All five builtins together -/

tamarin_theory FsAll
builtins: hashing, symmetric-encryption, asymmetric-encryption, signing, revealing-signing
rule Key: [ Fr(~k) ] --[ Key(~k) ]-> [ !Ltk(~k), Out(pk(~k)) ]
rule Sign: [ !Ltk(k), Fr(~m) ] --> [ Out(<sign(~m, k), revealSign(~m, k), true>) ]
end

namespace FsAll

/-- Tamarin's symbols, each once (`pk` and `true` are shared): implicit pairing's, then the
builtins' in declaration order. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["pair", "fst", "snd", "h", "senc", "sdec", "aenc", "adec", "pk", "sign", "verify", "true",
     "revealSign", "revealVerify", "getMessage"] := by decide +kernel
example : protocolSig.funSymbols.map protocolSig.funArity =
    [2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 3, 0, 2, 3, 1] := by decide +kernel

/-- The destructors are the heads of the destructor equations; `verify` and `revealVerify`
stay constructors, as in Tamarin. -/
example : protocolSig.funSymbols.filter protocolSig.isDestructor =
    [Fun.fst, Fun.snd, Fun.sdec, Fun.adec, Fun.getMessage] := by decide +kernel

/-- The destructor equations, in order: implicit pairing's, then the builtins'. -/
example : axioms.map (·.rule) =
    [{ head := Fun.fst, args := [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]],
       rhs := .metaVar ⟨0⟩ },
     { head := Fun.snd, args := [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]],
       rhs := .metaVar ⟨1⟩ },
     { head := Fun.sdec, args := [.func Fun.senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨1⟩],
       rhs := .metaVar ⟨0⟩ },
     { head := Fun.adec,
       args := [.func Fun.aenc [.metaVar ⟨0⟩, .func Fun.pk [.metaVar ⟨1⟩]], .metaVar ⟨1⟩],
       rhs := .metaVar ⟨0⟩ },
     { head := Fun.getMessage, args := [.func Fun.revealSign [.metaVar ⟨0⟩, .metaVar ⟨1⟩]],
       rhs := .metaVar ⟨0⟩ }] := rfl

/-- The ground equations, which are equations only (no deconstruction rule). -/
example : groundRules.rules =
    [{ head := Fun.verify,
       args := [.func Fun.sign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩,
                .func Fun.pk [.metaVar ⟨1⟩]],
       rhs := .func Fun.«true» [] },
     { head := Fun.revealVerify,
       args := [.func Fun.revealSign [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨0⟩,
                .func Fun.pk [.metaVar ⟨1⟩]],
       rhs := .func Fun.«true» [] }] := rfl

/-- The attacker: construction for every constructor, Tamarin's deconstruction rule for each
destructor equation, and nothing for the ground ones. -/
example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv",
     "ku_pair", "ku_h", "ku_senc", "ku_aenc", "ku_pk", "ku_sign", "ku_verify", "ku_true",
     "ku_revealSign", "ku_revealVerify",
     "kd_fst", "kd_snd", "kd_sdec", "kd_adec", "kd_getMessage", "Key", "Sign"] := by decide +kernel

/-- `adec`'s deconstruction rule is Tamarin's `[KD(aenc(x, pk(y))), KU(y)] --> [KD(x)]`. -/
example : (AttackerRules.kdApplyRule protocolSig adecAxiom).premises =
    [.KD (.func Fun.aenc [.metaVar ⟨0⟩, .func Fun.pk [.metaVar ⟨1⟩]]), .KU (.metaVar ⟨1⟩)] := rfl

/-- A declared nullary function is a constant in a rule, never a variable. -/
example : SignRule.conclusions =
    [.Out (.func Fun.pair [.func Fun.sign [.metaVar ⟨1⟩, .metaVar ⟨0⟩],
      .func Fun.pair [.func Fun.revealSign [.metaVar ⟨1⟩, .metaVar ⟨0⟩], .func Fun.«true» []]])] := rfl

/-! Each equation holds in the model's normalizer, and a near miss does not. -/

abbrev T : Type := protocolSig.GTerm
private def m : T := .fresh 0
private def k : T := .fresh 1
private def k' : T := .fresh 2
abbrev N : T → T := registry.theory.normTerm

example : N (.func Fun.sdec [.func Fun.senc [m, k], k]) = m := by decide
example : N (.func Fun.sdec [.func Fun.senc [m, k], k']) ≠ m := by decide
example : N (.func Fun.adec [.func Fun.aenc [m, .func Fun.pk [k]], k]) = m := by decide
example : N (.func Fun.adec [.func Fun.aenc [m, .func Fun.pk [k]], .func Fun.pk [k]]) ≠ m := by decide
example : N (.func Fun.verify [.func Fun.sign [m, k], m, .func Fun.pk [k]]) = .func Fun.«true» [] := by
  decide
example : N (.func Fun.verify [.func Fun.sign [m, k], k, .func Fun.pk [k]]) ≠ .func Fun.«true» [] := by
  decide
example : N (.func Fun.revealVerify [.func Fun.revealSign [m, k], m, .func Fun.pk [k]]) =
    .func Fun.«true» [] := by decide
example : N (.func Fun.getMessage [.func Fun.revealSign [m, k]]) = m := by decide
example : N (.func Fun.fst [.func Fun.pair [m, k]]) = m := by decide
example : N (.func Fun.snd [.func Fun.pair [m, k]]) = k := by decide

end FsAll

/-! ## With an equational builtin

`signing` over `diffie-hellman`: the verify equation matches its key modulo DH. -/

tamarin_theory FsDH
builtins: diffie-hellman, signing
rule R: [ Fr(~x), Fr(~y) ] --> [ Out(sign('m', 'g'^~x^~y)) ]
end

namespace FsDH
example : protocolSig.funSymbols.map protocolSig.funName =
    ["pair", "fst", "snd", "exp", "mult", "inv", "one", "DH_neutral", "sign", "verify", "pk",
     "true"] := by decide +kernel
example : registry.theory.normTerm (.func Fun.verify [
    .func Fun.sign [.const "m", .func Fun.exp [.func Fun.exp [.const "g", .fresh 1], .fresh 2]],
    .const "m",
    .func Fun.pk [.func Fun.exp [.func Fun.exp [.const "g", .fresh 2], .fresh 1]]]) =
      .func Fun.«true» [] := by decide
end FsDH

/-! ## Implicit pairing

A model need not declare pairing.  Declaring it anyway, as Tamarin allows, is a restatement:
the registry is the same. -/

tamarin_theory FsPairImplicit
builtins: hashing
rule R: [ Fr(~x), Fr(~y) ] --> [ Out(<~x, h(~y)>) ]
end

tamarin_theory FsPairDeclared
builtins: hashing
functions: pair/2, fst/1, snd/1
equations: fst(<a, b>) = a, snd(<a, b>) = b
rule R: [ Fr(~x), Fr(~y) ] --> [ Out(<~x, h(~y)>) ]
end

example : FsPairImplicit.registry.names = FsPairDeclared.registry.names := by decide +kernel
example : FsPairImplicit.registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv",
     "ku_pair", "ku_h", "kd_fst", "kd_snd", "R"] := by decide +kernel
example : FsPairImplicit.axioms.map (·.rule.toString) =
    FsPairDeclared.axioms.map (·.rule.toString) := by decide +kernel

/-! A builtin's equation stated again (with other variable names) is not repeated. -/

tamarin_theory FsRestated
builtins: symmetric-encryption
equations: sdec(senc(x, y), y) = x
rule R: [ Fr(~k), Fr(~m) ] --> [ Out(senc(~m, ~k)) ]
end

example : FsRestated.axioms.map (·.rule.toString) =
    ["fst(pair(?0, ?1)) → ?0", "snd(pair(?0, ?1)) → ?1", "sdec(senc(?0, ?1), ?1) → ?0"] := by
  decide +kernel

/-! ## Rejections -/

/--
error: tamarin_theory: undeclared function symbol `senc`; declare it with `functions: senc/2` or with the builtin that provides it (Tamarin rejects undeclared symbols)
-/
#guard_msgs in
tamarin_theory FsErrUndeclared
rule R: [ Fr(~k), Fr(~m) ] --> [ Out(senc(~m, ~k)) ]
end

/--
error: tamarin_theory: undeclared function symbol `dec` in an equation; declare it with `functions: dec/2` (Tamarin rejects undeclared symbols)
-/
#guard_msgs in
tamarin_theory FsErrUndeclaredEq
functions: enc/2
equations: dec(enc(m, k), k) = m
rule R: [ Fr(~k), Fr(~m) ] --> [ Out(enc(~m, ~k)) ]
end

/--
error: tamarin_theory: `h` is declared with arity 1 but applied to 2 argument(s)
-/
#guard_msgs in
tamarin_theory FsErrArity
builtins: hashing
rule R: [ Fr(~k), Fr(~m) ] --> [ Out(h(~m, ~k)) ]
end

/--
error: tamarin_theory: conflicting arities for `h`: `h/1` and `h/2`
-/
#guard_msgs in
tamarin_theory FsErrConflict
builtins: hashing
functions: h/2
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: conflicting arities for `fst`: `fst/1` and `fst/2`
-/
#guard_msgs in
tamarin_theory FsErrPairArity
functions: fst/2
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: `fst` heads an equation of pairing and occurs in an equation of the model's own theory; theories may share constructors, but not a symbol that one of them defines
-/
#guard_msgs in
tamarin_theory FsErrPairEq
equations: fst(<x, y>) = y
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: `sdec` heads an equation of builtin `symmetric-encryption` and occurs in an equation of the model's own theory; theories may share constructors, but not a symbol that one of them defines
-/
#guard_msgs in
tamarin_theory FsErrHeadInArg
builtins: symmetric-encryption
functions: f/1
equations: f(sdec(x, y)) = x
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

/--
error: tamarin_theory: `g` heads an equation of the model's own theory and occurs below the root of one of its equations
-/
#guard_msgs in
tamarin_theory FsErrOwnNested
functions: f/1, g/1
equations: f(g(x)) = x, g(y) = y
rule R: [ Fr(~k) ] --> [ Out(~k) ]
end

-- a constructor of a builtin (`pk`) in the model's own equation
tamarin_theory FsSharePk
builtins: asymmetric-encryption
functions: sg/2, ver/2
equations: ver(sg(m, sk), pk(sk)) = m
rule R: [ Fr(~k) ] --> [ Out(pk(~k)) ]
end

/--
error: tamarin_theory: rule `R` applies the destructor `sdec`; Tamalean's protocol rules are constructor-only (match the message's structure in a premise instead)
-/
#guard_msgs in
tamarin_theory FsErrDestructorInRule
builtins: symmetric-encryption
rule R: [ Fr(~k), In(c) ] --> [ Out(sdec(c, ~k)) ]
end

/--
error: tamarin_theory: `KU` is a reserved fact name (the attacker's knowledge); a protocol rule may not use it
-/
#guard_msgs in
tamarin_theory FsErrReservedFact
rule R: [ KU(x) ] --> [ Out(x) ]
end

/--
error: tamarin_theory: `K` is a reserved action name (the attacker's knowledge); a protocol rule may not use it
-/
#guard_msgs in
tamarin_theory FsErrReservedAction
rule R: [ Fr(~x) ] --[ K(~x) ]-> [ Out(~x) ]
end

/--
error: tamarin_theory: fact `St` is used with arity 1 and with arity 2 (Tamarin's wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory FsErrFactArity
rule A: [ Fr(~x) ] --> [ St(~x) ]
rule B: [ St(x, y) ] --> [ Out(x) ]
end

/--
error: tamarin_theory: fact `St` is used both persistent (`!St`) and linear (Tamarin's wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory FsErrFactPersistence
rule A: [ Fr(~x) ] --> [ !St(~x) ]
rule B: [ St(x) ] --> [ Out(x) ]
end

/--
error: tamarin_theory: action `Seen` is used with arity 1 and with arity 0 (Tamarin's wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory FsErrActionArity
rule A: [ Fr(~x) ] --[ Seen(~x), Seen() ]-> [ Out(~x) ]
end

/--
error: tamarin_theory: rule `R` uses `~n` and `n`, which Tamarin reads as two different variables (its wellformedness check rejects this); write the variable with one sort
-/
#guard_msgs in
tamarin_theory FsErrSorts
rule R: [ Fr(~n) ] --> [ Out(n) ]
end

/--
error: tamarin_theory: `Fr` in a rule's conclusion; Tamarin allows `Fr` only in premises (its wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory FsErrSpecial
rule R: [ Fr(~n) ] --> [ Out(~n), Fr(~n) ]
end

/-! The laws of a structural carrier the completeness proofs read, emitted by the frontend
(`emitCarrierLaws`): the shape law by structure (`GTheory.ShapeLaw.of_structural`). -/

example : Refutation.Search.TableLaws FsPairImplicit.registry := FsPairImplicit.registry_tableLaws
example : Refutation.Search.SearchFacts FsPairImplicit.registry :=
  FsPairImplicit.registry_searchFacts
example : Normalization.Generic FsPairImplicit.registry.theory.normTerm :=
  FsPairImplicit.registry_generic

end Tamalean.Test.Frontend.Signature
