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

-- `deriving DecidableEq` does not support nested inductives; write it manually
-- as mutual recursion with list equality.
mutual

def decEq : (a b : GTerm TSig) → Decidable (a = b)
  | .fresh n, .fresh m =>
    if h : n = m then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .const s, .const s' =>
    if h : s = s' then isTrue (h ▸ rfl)
    else isFalse (fun heq => by injection heq; contradiction)
  | .func f args, .func g bs =>
    if hf : f = g then
      match decEqList args bs with
      | isTrue hl => isTrue (by rw [hf, hl])
      | isFalse hl => isFalse (fun heq => by injection heq; contradiction)
    else isFalse (fun heq => by injection heq; contradiction)
  | .fresh _, .const _ => isFalse (fun h => nomatch h)
  | .fresh _, .func _ _ => isFalse (fun h => nomatch h)
  | .const _, .fresh _ => isFalse (fun h => nomatch h)
  | .const _, .func _ _ => isFalse (fun h => nomatch h)
  | .func _ _, .fresh _ => isFalse (fun h => nomatch h)
  | .func _ _, .const _ => isFalse (fun h => nomatch h)

def decEqList : (as bs : List (GTerm TSig)) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match decEq a b, decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h1, _ => isFalse (fun heq => by injection heq; contradiction)
    | _, isFalse h2 => isFalse (fun heq => by injection heq; contradiction)
  | [], _ :: _ => isFalse (fun h => nomatch h)
  | _ :: _, [] => isFalse (fun h => nomatch h)

end

instance : DecidableEq (GTerm TSig) := decEq

def IsFresh : GTerm TSig → Prop
  | .fresh _ => True
  | _ => False

def IsConst : GTerm TSig → Prop
  | .const _ => True
  | _ => False

end GTerm

end Tamalean.Core
