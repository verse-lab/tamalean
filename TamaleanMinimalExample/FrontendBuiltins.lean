import TamaleanCore.TamarinFrontend
import TamaleanTheories.DH
import TamaleanTheories.DHGroup
import TamaleanTheories.Xor
import TamaleanTheories.Multiset

/-!
# Frontend builtins: one small `tamarin_theory` per equational builtin

Each block below selects one equational builtin and checks, by `rfl`, that the emitted
registry carries exactly the certified theory carrier from `TamaleanTheories`:

* `diffie-hellman` — Tamarin's full DH theory, `TamaleanTheories.DHGroup.theory`
  (`^`, `*`, `inv(·)`, `one` (also the literal `1`), `DH_neutral`);
* `diffie-hellman-commutation` — the exponent-commutation fragment,
  `TamaleanTheories.DH.theory` (only `^`; not a Tamarin builtin name);
* `xor` — `TamaleanTheories.Xor.theory` (`⊕`, `zero`; Tamarin's `XOR` spelling is not
  supported, because it would have to become a global Lean token);
* `multiset` — `TamaleanTheories.Multiset.theory` (`+`, or its printed form `++`).

The `decide +kernel` equalities are written in the surface syntax: each rule's output
term is read off the generated rule and normalized by `registry.theory.normTerm`.
The error tests pin the frontend's rejections: two equational builtins, an unknown
builtin, and operators used without their builtin.
-/

open TamaleanCore TamaleanCore.Frontend

namespace FrontendBuiltins

/-- The normal form of a generated rule's (single) output term, with metavariable `k`
instantiated to the fresh name `k` (rules below bind `~x`, `~y`, `~z` first, so the ids
agree across rules).  Reads surface-syntax terms off the generated rules. -/
def nfOut {Sig : GProtocolSignature} (T : GTheory Sig) (r : GProtocolRule Sig) :
    Option Sig.GTerm :=
  match r.conclusions with
  | [.Out t] => some (T.normTerm (t.eval fun m => .fresh m.val))
  | _ => none

/-! ## `diffie-hellman`: Tamarin's full DH group -/

tamarin_theory FbDHG
builtins: diffie-hellman
rule L1: [Fr(~x), Fr(~y)] --> [Out('g'^~x^~y)]
rule R1: [Fr(~x), Fr(~y)] --> [Out('g'^~y^~x)]
rule L2: [Fr(~x), Fr(~y)] --> [Out(('g'^(~x*~y))^inv(~y))]
rule R2: [Fr(~x), Fr(~y)] --> [Out('g'^~x)]
rule L3: [Fr(~x)] --> [Out('g'^one)]
rule L4: [Fr(~x)] --> [Out('g'^1)]
rule R4: [Fr(~x)] --> [Out('g')]
rule L5: [Fr(~x)] --> [Out(DH_neutral^~x)]
rule R5: [Fr(~x)] --> [Out(DH_neutral)]
end

example : FbDHG.registry.theory =
    TamaleanTheories.DHGroup.theory FbDHG.protocolSig
      ⟨.exp, .mult, .inv, .one, .DH_neutral, by decide⟩ := rfl

section
open FbDHG
/-- `^` is left-associative, and exponents commute: `("g"^x)^y = ("g"^y)^x`. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- The inverse cancels: `("g"^(x*y))^inv(y) = "g"^x`. -/
example : nfOut registry.theory L2Rule = nfOut registry.theory R2Rule := by decide +kernel
/-- `one` and the literal `1` are the unit. -/
example : nfOut registry.theory L3Rule = nfOut registry.theory R4Rule := by decide +kernel
example : nfOut registry.theory L4Rule = nfOut registry.theory R4Rule := by decide +kernel
/-- `DH_neutral` absorbs exponentiation. -/
example : nfOut registry.theory L5Rule = nfOut registry.theory R5Rule := by decide +kernel
/-- Distinct exponents stay distinct. -/
example : nfOut registry.theory L1Rule ≠ nfOut registry.theory R2Rule := by decide +kernel
end

/-! Parse shape, as in Tamarin 1.10: `^` is LEFT-associative and binds tighter than `*`. -/

tamarin_theory FbPrec
builtins: diffie-hellman
rule P1: [Fr(~x), Fr(~y)] --> [Out('g'^~x^~y)]
rule P2: [Fr(~x), Fr(~y)] --> [Out('g'^~x * ~y)]
end

section
open FbPrec
example : P1Rule.conclusions =
    [.Out (.func .exp [.func .exp [.concrete (.const "g"), .metaVar ⟨0⟩], .metaVar ⟨1⟩])] := by decide +kernel
example : P2Rule.conclusions =
    [.Out (.func .mult [.func .exp [.concrete (.const "g"), .metaVar ⟨0⟩], .metaVar ⟨1⟩])] := by decide +kernel
end

/-! ## `diffie-hellman-commutation`: the exponent-commutation fragment -/

tamarin_theory FbDHC
builtins: diffie-hellman-commutation
rule L1: [Fr(~x), Fr(~y)] --> [Out('g'^~x^~y)]
rule R1: [Fr(~x), Fr(~y)] --> [Out('g'^~y^~x)]
rule R2: [Fr(~x), Fr(~y)] --> [Out('g'^~x)]
end

example : FbDHC.registry.theory = TamaleanTheories.DH.theory FbDHC.protocolSig .exp := rfl

section
open FbDHC
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
example : nfOut registry.theory L1Rule ≠ nfOut registry.theory R2Rule := by decide +kernel
end

/-! ## `xor` -/

tamarin_theory FbXor
builtins: xor
rule L1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~x ⊕ ~y ⊕ ~z)]
rule R1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~z ⊕ (~y ⊕ ~x))]
rule L2: [Fr(~x), Fr(~y)] --> [Out(~x ⊕ ~y ⊕ ~x)]
rule R2: [Fr(~x), Fr(~y)] --> [Out(~y)]
rule L3: [Fr(~x)] --> [Out(~x ⊕ zero)]
rule R3: [Fr(~x)] --> [Out(~x)]
rule L4: [Fr(~x)] --> [Out(~x ⊕ ~x)]
rule R4: [Fr(~x)] --> [Out(zero)]
end

example : FbXor.registry.theory = TamaleanTheories.Xor.theory FbXor.protocolSig .xor .zero := rfl

section
open FbXor
/-- `⊕` is associative and commutative. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- `x ⊕ y ⊕ x = y` (nilpotence under AC). -/
example : nfOut registry.theory L2Rule = nfOut registry.theory R2Rule := by decide +kernel
/-- `zero` is the unit, written as a bare identifier. -/
example : nfOut registry.theory L3Rule = nfOut registry.theory R3Rule := by decide +kernel
example : nfOut registry.theory L4Rule = nfOut registry.theory R4Rule := by decide +kernel
example : nfOut registry.theory L1Rule ≠ nfOut registry.theory R3Rule := by decide +kernel
end

/-! ## `multiset` -/

tamarin_theory FbMset
builtins: multiset
rule L1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~x + ~y + ~z)]
rule R1: [Fr(~x), Fr(~y), Fr(~z)] --> [Out(~z ++ (~y + ~x))]
rule L2: [Fr(~x), Fr(~y)] --> [Out(~x + ~x)]
rule R2: [Fr(~x), Fr(~y)] --> [Out(~x)]
end

example : FbMset.registry.theory = TamaleanTheories.Multiset.theory FbMset.protocolSig .mun := rfl

section
open FbMset
/-- `+` and `++` are the same AC union. -/
example : nfOut registry.theory L1Rule = nfOut registry.theory R1Rule := by decide +kernel
/-- A multiset keeps multiplicities: `x + x ≠ x`. -/
example : nfOut registry.theory L2Rule ≠ nfOut registry.theory R2Rule := by decide +kernel
end

/-! ## Rejections -/

/--
error: tamarin_theory: builtin `xor` cannot be combined with `diffie-hellman`: at most one equational builtin per theory (combining their certificates is future work)
-/
#guard_msgs in
tamarin_theory FbErrTwo
builtins: diffie-hellman, xor
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: unsupported builtin `signing` (supported: diffie-hellman, diffie-hellman-commutation, xor, multiset)
-/
#guard_msgs in
tamarin_theory FbErrUnknown
builtins: signing
rule A: [Fr(~x)] --> [Out(~x)]
end

/--
error: tamarin_theory: infix `*` needs `builtins: diffie-hellman`
-/
#guard_msgs in
tamarin_theory FbErrMult
builtins: diffie-hellman-commutation
rule A: [Fr(~x), Fr(~y)] --> [Out('g'^(~x*~y))]
end

/--
error: tamarin_theory: `exp(…)` is not Tamarin syntax under this builtin; write it infix with `^`
-/
#guard_msgs in
tamarin_theory FbErrExpApp
builtins: diffie-hellman
rule A: [Fr(~x)] --> [Out(exp('g', ~x))]
end

end FrontendBuiltins
