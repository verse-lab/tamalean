module

public import Tamalean.Engine.Tactics.SearchCompiled
meta import Tamalean.Engine.Tactics.SearchCompiled

/-!
# The search boxes each symbol type that is an enumeration

A signature whose function symbols are declarations (a subtype of a list of names and arities) and
whose facts and actions are enumerations: the search's copy (`SearchCompiled.boxSymbols`) boxes the
equality of the facts and actions and leaves the function symbols' (`enumBoxed DSig false true
true`), the kernel reads the copy as the signature (`rfl`), the boxed equalities agree with the
derived instances, and everything the search would be given of the copy is the signature's, which
`tamalean.searchCompiled` accepts.
-/

@[expose] public section

namespace Tamalean.Test.Tactics.SymbolBoxing

open Tamalean.Spec Tamalean.Engine

inductive Fct | Key | St deriving DecidableEq
inductive Act | Secret | Honest deriving DecidableEq

def decls : List (String × Nat) := [("pair", 2), ("fst", 1), ("senc", 2)]

/-- Function symbols that are declarations; facts and actions that are enumerations. -/
def DSig : GProtocolSignature where
  FunSym := {d : String × Nat // d ∈ decls}
  funArity d := d.val.2
  funName d := d.val.1
  funSymbols := decls.attach
  funSymbols_complete := List.mem_attach _
  ActionSym := Act
  actionArity _ := 1
  actionName | .Secret => "Secret" | .Honest => "Honest"
  FactSym := Fct
  factArity | .Key => 1 | .St => 2
  persistent | .Key => true | .St => false
  factName | .Key => "Key" | .St => "St"

open Lean Meta in
/--
info: Tamalean.Engine.enumBoxed Tamalean.Test.Tactics.SymbolBoxing.DSig Bool.false Bool.true Bool.true
---
info: what the search would be given of the copy outside the signature: 0
-/
#guard_msgs in
run_meta do
  let e ← SearchCompiled.boxSymbols (mkConst ``DSig)
  logInfo m!"{toString e}"
  let found ← SearchCompiled.interpretedSearch
    (mkApp4 (mkConst ``Prod.mk [1, 0]) (mkConst ``GProtocolSignature) (mkConst ``Nat) e
      (mkConst ``Nat.zero))
  logInfo m!"what the search would be given of the copy outside the signature: \
    {(found.filter (!·.signature)).size}"

example : enumBoxed DSig false true true = DSig := rfl

/-- `deq` and `inst` give the same answer on every pair of `xs`. -/
def agreeOn {α : Type} (deq inst : DecidableEq α) (xs : List α) : Bool :=
  xs.all fun a => xs.all fun b => @decide (a = b) (deq a b) == @decide (a = b) (inst a b)

#guard agreeOn (α := Fct) (enumBoxed DSig false true true).deqFact instDecidableEqFct [.Key, .St]
#guard agreeOn (α := Act) (enumBoxed DSig false true true).deqAction instDecidableEqAct
  [.Secret, .Honest]
#guard agreeOn (enumBoxed DSig false true true).deqFun DSig.deqFun DSig.funSymbols

end Tamalean.Test.Tactics.SymbolBoxing
