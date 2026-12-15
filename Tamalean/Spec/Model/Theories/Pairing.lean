module

public import Tamalean.Spec.Model.Builtin

/-!
# Pairing

Pairing as a builtin: its symbols (`Theories.Pairing.Symbols`) and its theory
(`Theories.Pairing.builtinTheory`).  Tamarin has no `pairing` to name in `builtins:`; every
signature starts from it.  Here a model names it like any other builtin.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Pairing

open GTermPattern (x y)

/-- The three symbols of pairing and their arities (`by decide` at a concrete signature). -/
structure Symbols (TSig : GTermSignature) where
  /-- the pair `<a, b>`, binary -/
  pair : TSig.FunSym
  /-- the first projection, unary -/
  fst : TSig.FunSym
  /-- the second projection, unary -/
  snd : TSig.FunSym
  /-- the arity per symbol -/
  arities : [pair, fst, snd].map TSig.funArity = [2, 1, 1]

/-- **Pairing**: its three symbols, the equations `fst(<x, y>) = x` and `snd(<x, y>) = y`, and no
attacker rule. -/
instance builtinTheory : BuiltinTheory Symbols where
  kind := .pairing
  symbols S := [S.pair, S.fst, S.snd]
  equations S :=
    [ -- fst(<x, y>) = x
      (.func S.fst [.func S.pair [x, y]], x),
      -- snd(<x, y>) = y
      (.func S.snd [.func S.pair [x, y]], y) ]
  attackerRules _ := []

end Tamalean.Spec.Theories.Pairing
