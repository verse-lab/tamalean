module

/-!
# Terms over a function signature

A protocol's function symbols with their arities (`GTermSignature`), and terms over them
(`GTerm`): fresh names, public names and applications.  `GTerm.IsFresh` and `GTerm.IsConst` say
which sort a term has.
-/

@[expose] public section

namespace Tamalean.Core

/-- A protocol's function vocabulary: function symbols with arities.
`FunSym` is typically a small enum defined by the protocol author. -/
structure GTermSignature where
  FunSym : Type
  funArity : FunSym → Nat
  /-- Display name, also used by DSL layers later. -/
  funName : FunSym → String
  [deqFun : DecidableEq FunSym]
  /-- Enumeration of all function symbols, e.g. for generating the attacker's
      construction rules (the attacker can apply any function). -/
  funSymbols : List FunSym
  /-- The enumeration is complete.  For enum-like symbol types the default
      tactic discharges this automatically. -/
  funSymbols_complete : ∀ f, f ∈ funSymbols := by (intro f; cases f <;> simp)
  /-- Destructor symbols (`fst`, `snd`, `sdec`, …): interpreted by the
      signature's subterm-convergent rewrite rules (`GRewriteRule`) rather than
      free constructors. -/
  isDestructor : FunSym → Bool := fun _ => false

-- specifies that a DecidableEq instance is available for a GTermSignature by using
-- the deqFun field, which will be derived for each GTermSignature instance.
instance (TSig : GTermSignature) : DecidableEq TSig.FunSym := TSig.deqFun

/-- Terms over a term signature: fresh names (`~n`), public constants (`$c`),
and function applications. -/
inductive GTerm (TSig : GTermSignature) where
  | fresh : Nat → GTerm TSig
  | const : String → GTerm TSig
  | func : (f : TSig.FunSym) → (args : List (GTerm TSig)) → GTerm TSig

namespace GTerm

variable {TSig : GTermSignature}

def IsFresh : GTerm TSig → Prop
  | .fresh _ => True
  | _ => False

def IsConst : GTerm TSig → Prop
  | .const _ => True
  | _ => False

end GTerm

end Tamalean.Core
