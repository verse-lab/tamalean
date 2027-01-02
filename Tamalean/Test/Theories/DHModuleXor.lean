module

public import Tamalean.Metatheory.Theories.SymbolNormalizer.Union
public import Tamalean.Metatheory.Theories.Builtins
public import Tamalean.Test.Theories.SumXor

/-!
# Additive Diffie–Hellman next to xor, as one theory

The builtin `diffie-hellman-additive` and xor written as a table (`SumXor.XorT`, at `xx` and `zz`)
side by side: their declarations, their equations, and their tables as one (`TheoryList`).  The table's
parts are additive Diffie–Hellman's, a ring acting on a group merged over its powers, and xor's
cancelling entry, each with its check (`TableParts`).  A model supplies it with `with_theories`
(`Test/Redundancy/TheoryParts.lean`).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine Tamalean.Metatheory

namespace Tamalean.Test.Theories.DHModuleXor

open Tamalean.Metatheory.Theories Tamalean.Metatheory.Theories.SymbolNormalizer

variable {TSig : GTermSignature}

/-- The ten symbols, distinct, with their arities. -/
structure Symbols (TSig : GTermSignature) where
  add : TSig.FunSym
  neg : TSig.FunSym
  zero : TSig.FunSym
  mult : TSig.FunSym
  one : TSig.FunSym
  exp : TSig.FunSym
  neutral : TSig.FunSym
  gmult : TSig.FunSym
  xx : TSig.FunSym
  zz : TSig.FunSym
  distinct : [add, neg, zero, mult, one, exp, neutral, gmult, xx, zz].Nodup
  arities : [add, neg, zero, mult, one, exp, neutral, gmult, xx, zz].map TSig.funArity =
    [2, 1, 0, 2, 0, 2, 0, 2, 2, 0]

namespace Symbols

variable (S : Symbols TSig)

/-- Additive Diffie–Hellman's symbols. -/
def dh : Engine.Theories.DHModule.Symbols TSig :=
  ⟨S.add, S.neg, S.zero, S.mult, S.one, S.exp, S.neutral, S.gmult,
    S.distinct.sublist (List.sublist_append_left _ [S.xx, S.zz]),
    by simpa using congrArg (List.take 8) S.arities⟩

/-- xor's symbols. -/
def xor : SumXor.XorT.Symbols TSig :=
  ⟨S.xx, S.zz, S.distinct.sublist (List.sublist_append_right [S.add, S.neg, S.zero, S.mult, S.one,
    S.exp, S.neutral, S.gmult] _), by simpa using congrArg (List.drop 8) S.arities⟩

end Symbols

abbrev decls : List Decl := Theories.DHModule.theory.decls ++ SumXor.XorT.theory.decls

/-- Additive Diffie–Hellman's symbols among both theories'. -/
def inl (d : (Decl.tsig Theories.DHModule.theory.decls).FunSym) : (Decl.tsig decls).FunSym :=
  ⟨d.1, List.mem_append_left _ d.2⟩

/-- xor's symbols among both theories'. -/
def inr (d : (Decl.tsig SumXor.XorT.theory.decls).FunSym) : (Decl.tsig decls).FunSym :=
  ⟨d.1, List.mem_append_right _ d.2⟩

/-- **The theory**: both theories' declarations and equations. -/
def theory : Theory where
  decls := decls
  equations := Theories.DHModule.theory.equations.rename inl ++
    SumXor.XorT.theory.equations.rename inr

instance equationalTheory : EquationalTheory Symbols where
  equations S := EquationalTheory.equations S.dh ++ EquationalTheory.equations S.xor

open Spec.Theories.DHModule in
/-- In a model with the theory, its ten declarations. -/
instance impl : TheoryImpl theory Symbols where
  symbolsIn ι :=
    let ρ := ι.fn
    ⟨ρ add.sym, ρ neg.sym, ρ zero.sym, ρ mult.sym, ρ one.sym, ρ exp.sym, ρ neutral.sym,
      ρ gmult.sym, ρ SumXor.XorT.xx.sym, ρ SumXor.XorT.zz.sym,
      ι.nodup_map (l := [add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym,
        gmult.sym, SumXor.XorT.xx.sym, SumXor.XorT.zz.sym]) (by decide),
      by simp only [List.map, ρ, ι.fn_arity]; rfl⟩
  equations_symbolsIn _ _ _ := .rfl

/-- The two theories, as one. -/
def both (S : Symbols TSig) : TheoryList TSig := ⟨[.of S.dh, .of S.xor], S.distinct⟩

/-- **The normalizer**: the two tables, one after the other. -/
def perSymbol (S : Symbols TSig) : SymbolNormalizer TSig := (both S).table

/-- …with its laws from theirs. -/
theorem laws (S : Symbols TSig) :
    LawfulSymbolNormalizer (perSymbol S) (EquationalTheory.equations S)
      (Engine.Theories.DHModule.eqsWithoutAC S.dh ++ Engine.Theories.Xor.xorRules S.xx S.zz) :=
  (both S).laws

instance normalized : NormalizedEquationalTheory Symbols :=
  .ofSymbolNormalizer laws

open Spec.Theories.DHModule in
/-- **The theory's table parts, decided once**: additive Diffie–Hellman's and xor's. -/
instance tableParts : TableParts theory where
  parts := [⟨[add.sym, neg.sym, zero.sym, mult.sym, one.sym, exp.sym, neutral.sym, gmult.sym],
      some (.ringAction add.sym neg.sym zero.sym mult.sym one.sym exp.sym neutral.sym gmult.sym)⟩,
    ⟨[SumXor.XorT.xx.sym, SumXor.XorT.zz.sym],
      some (.cancelling SumXor.XorT.xx.sym SumXor.XorT.zz.sym)⟩]
  keeps := true
  ok := by decide +kernel
  table_symbolsIn _ := rfl

end Tamalean.Test.Theories.DHModuleXor
