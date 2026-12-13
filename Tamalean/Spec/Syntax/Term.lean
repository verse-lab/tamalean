module

/-!
# Terms over a function signature

A protocol's function symbols with their arities (`GTermSignature`), and terms over them
(`GTerm`): variables, fresh names, public names and applications; by default without variables.
`GTerm.IsFresh` and `GTerm.IsConst` say which sort a ground term has.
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

/-- Terms over a term signature, with variables of type `V`: a variable (`metaVar x`), a fresh
name (`fresh n`, `~n`), a public name (`const s`, `'s'`), and the application of a function
symbol.  By default there are no variables (`V` is `Empty`): `GTerm TSig` is a ground term, a
message of a trace.  A term of a rule or a formula is a pattern (`GTermPattern`), whose variables
are metavariables.  `V` is declared after the colon so that the constructors take it implicitly;
it is a parameter all the same.  Equality of terms is decided in
`Tamalean/Spec/Syntax/Proofs/Term.lean`. -/
inductive GTerm (TSig : GTermSignature) : (V : Type := Empty) → Type where
  | metaVar {V : Type} : V → GTerm TSig V
  | fresh {V : Type} : Nat → GTerm TSig V
  | const {V : Type} : String → GTerm TSig V
  | func {V : Type} : (f : TSig.FunSym) → (args : List (GTerm TSig V)) → GTerm TSig V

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
