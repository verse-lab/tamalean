module

public import Tamalean.Spec.Model.Builtin

/-!
# Hashing

The builtin `hashing`: its symbol (`Theories.Hashing.Symbols`) and its theory
(`Theories.Hashing.builtinTheory`).  It has no equation: a hash is a free symbol.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Hashing

/-- The symbol of hashing and its arity (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- the hash function, unary -/
  h : TSig.FunSym
  /-- the arity per symbol -/
  arities : [h].map TSig.funArity = [1]

/-- **The builtin `hashing`**: its symbol, no equation, and no attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .hashing
  symbols S := [S.h]
  -- none: a hash has no equation
  equations _ := []
  attackerRules _ := []

end Tamalean.Spec.Theories.Hashing
