module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.RingActionEntry
public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Metatheory.SplitAttacker.Bridge
public import Tamalean.Engine.Tactics.KernelRegistry

/-!
# The ring action's part kind

* Additive Diffie–Hellman's table is one theory, which the kernel finds to be a ring acting on a
  group merged over its powers, from the table's shape (`SymbolNormalizer.kindOf`).
* The same table at symbols with other names, declared in another order, gets the same kind: no
  check reads a name.
* At a table that holds additive Diffie–Hellman's entries next to xor's, the carrier of a model
  computes additive Diffie–Hellman at the part's symbols (`ringActionCarrier`).
-/

@[expose] public section

namespace Tamalean.Test.Theories.RingActionPart

open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec Tamalean.Metatheory.Theories
  Tamalean.Metatheory.Theories.SymbolNormalizer

/-! ## The builtin's table -/

/-- Additive Diffie–Hellman's symbols, at its own declarations. -/
abbrev builtin : Engine.Theories.DHModule.Symbols
    (Decl.sig Theories.DHModule.theory.decls FASig.none).toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.DHModule.theory) (TableParts.self _)

example : (parts (NormalizedEquationalTheory.table builtin)).map (·.kind) =
    [some (.ringAction builtin.add builtin.neg builtin.zero builtin.mult builtin.one builtin.exp
      builtin.neutral builtin.gmult)] := by
  kernel_rfl

/-! ## The same shape at other names -/

def times : Decl := ⟨"times", 2⟩
def plus : Decl := ⟨"plus", 2⟩
def unit : Decl := ⟨"unit", 0⟩
def pow : Decl := ⟨"pow", 2⟩
def idt : Decl := ⟨"idt", 0⟩
def minus : Decl := ⟨"minus", 1⟩
def prod : Decl := ⟨"prod", 2⟩
def nought : Decl := ⟨"nought", 0⟩

abbrev decls : List Decl := [times, plus, unit, pow, idt, minus, prod, nought]

/-- The symbols, in the table's roles. -/
def renamed : Engine.Theories.DHModule.Symbols (Decl.tsig decls) where
  add := plus.sym
  neg := minus.sym
  zero := nought.sym
  mult := times.sym
  one := unit.sym
  exp := pow.sym
  neutral := idt.sym
  gmult := prod.sym
  distinct := by decide
  arities := rfl

example : (parts (DHModule.perSymbol renamed)).map (·.kind) =
    [some (.ringAction plus.sym minus.sym nought.sym times.sym unit.sym pow.sym idt.sym
      prod.sym)] := by
  kernel_rfl

/-! ## Next to xor -/

def theories : List Theory :=
  [Theories.Pairing.theory, Theories.DHModule.theory, Theories.Xor.theory]
abbrev Sig : GProtocolSignature := Model.sig theories FASig.none
abbrev interp : Interpretation theories Sig := .embed theories FASig.none

/-- Additive Diffie–Hellman's symbols in the model. -/
abbrev S : Engine.Theories.DHModule.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.DHModule.theory) (interp.map (by simp [theories]))

/-- Xor's. -/
abbrev X : Engine.Theories.Xor.Symbols Sig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.Xor.theory) (interp.map (by simp [theories]))

/-- The two theories, as one. -/
def symbols : TheoryList Sig.toGTermSignature := ⟨[.of S, .of X], by decide +kernel⟩

theorem check : ringActionAtB (NormalizedEquationalTheory.table symbols)
    [S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult]
    S.add S.neg S.zero S.mult S.one S.exp S.neutral S.gmult = true := by
  decide +kernel

/-- The carrier of a model over the two computes additive Diffie–Hellman at its symbols. -/
example [Destructors Sig.toGTermSignature] (D : DestructorRules Sig.toGTermSignature)
    (hd : D.DisjointFrom (NormalizedEquationalTheory.rtheory symbols)) :
    DHModule.FullCarrier (NormalizedEquationalTheory.carrier symbols D hd) S :=
  NormalizedEquationalTheory.ringActionCarrier symbols D hd check

end Tamalean.Test.Theories.RingActionPart
