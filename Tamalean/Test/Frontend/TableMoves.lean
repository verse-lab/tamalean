module

public import Tamalean.Examples.UserTheory.Model
public import Tamalean.Test.Theories.NoMoves
public import Tamalean.Test.Theories.SumRule
meta import Tamalean.Examples.UserTheory.Model
meta import Tamalean.Test.Theories.NoMoves
meta import Tamalean.Test.Theories.SumRule

/-!
# A table gives each of its symbols search moves, or the model is rejected

Every entry of a table must give its symbol search moves, computed from the entry: a group's record
or a table of variants (`SymbolNormalizer.withoutMoves`).  The frontend rejects a model whose base
theory's table has an entry that gives none:

1. **a sum whose merge is a function**, and
2. **rules at the root given by a function**: a function has no patterns to compute moves from,
   though both tables have their laws (`Test/Theories/NoMoves.lean`);
3. **an entry whose computed mechanism does not exist**, such as a merge by a rule that fails the
   kernel's checks (`ruleMergeOk`).

A group entry whose inverse and unit are not the table's has no laws (`SymbolLaws`), so no lawful
table has one.  Every builtin with a table and every theory the repo's models supply is accepted:
each model that reads one runs the check (`Test/Frontend/Builtins.lean` for the builtins).
-/

@[expose] public section

open Tamalean.Spec Tamalean.Engine

namespace Tamalean.Test.Frontend.TableMoves

open Tamalean.Test.Theories.NoMoves

/-! ## 1. A sum whose merge is a function -/

/--
error: tamarin_theory: the table of `Tamalean.Test.Theories.NoMoves.FnMerge.theory` gives these symbols no search moves: `fsum`, AC with the unit `fzero` and a merge given by a function: a function has no patterns to build cases of variants from.  Every entry of a table must give its symbol search moves, a group's record or a table of variants computed from the entry.
-/
#guard_msgs in
tamarin_theory FnMergeModel with_theories [FnMerge.theory]
rule A: [Fr(~x), Fr(~y)] --> [Out(fsum(~x, ~y))]
end

/-! ## 2. Rules at the root given by a function -/

/--
error: tamarin_theory: the table of `Tamalean.Test.Theories.NoMoves.RootFn.theory` gives these symbols no search moves: `rf`, rules at the root given by a function: a function has no patterns to build cases of variants from.  Every entry of a table must give its symbol search moves, a group's record or a table of variants computed from the entry.
-/
#guard_msgs in
tamarin_theory RootFnModel with_theories [RootFn.theory]
rule A: [Fr(~x)] --> [Out(rf(~x))]
end

/-! ## 3. A merge by a rule that fails the kernel's checks -/

/-- The signature of `SumRule`'s theory alone. -/
abbrev ballotSig : GProtocolSignature := Model.sig [Theories.SumRule.theory] FASig.none

/-- `SumRule`'s symbols at it. -/
def ballots : Theories.SumRule.Symbols ballotSig.toGTermSignature :=
  TheoryImpl.symbolsIn (T := Theories.SumRule.theory)
    (Theory.embed (theories := [Theories.SumRule.theory]) FASig.none (List.mem_singleton_self _))

/-- `SumRule`'s table with the rule's `left` an application of the sum itself, which the kernel's
checks refuse (`ruleMergeOk`). -/
def ballotsBadRule : SymbolNormalizer ballotSig.toGTermSignature :=
  let S := ballots
  { (Theories.SumRule.perSymbol S) with
    entries := [(S.ballot, .kept), (S.bsum, .ac S.bnone (some (.rule
      ⟨.func S.bsum [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .func S.bsum [.metaVar ⟨1⟩, .metaVar ⟨2⟩],
        .metaVar ⟨2⟩⟩))), (S.bnone, .kept), (S.wadd, .ac S.wzero none), (S.wzero, .kept)] }

#guard (Theories.SumRule.perSymbol ballots).withoutMoves ballotSig.funName == []

#guard ballotsBadRule.withoutMoves ballotSig.funName ==
  ["`bsum`, AC with the unit `bnone` and a merge by a rule: the table records no group at it, and \
    its merge has no cases of variants (`SymbolNormalizer.mergeCases`) or its table names a \
    symbol outside the theory"]

end Tamalean.Test.Frontend.TableMoves
