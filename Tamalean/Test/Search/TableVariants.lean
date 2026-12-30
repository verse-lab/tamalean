module

public import Tamalean.Metatheory
public import Tamalean.Test.Theories.HEncGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Test.Theories.HEncGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Tables of variants from a theory's table

A theory described per symbol (`SymbolNormalizer`) gives each symbol it rewrites at the root by
rules a table of variants (`SymbolNormalizer.variants`): a case per rule and the case where none
fires.  Its rewrite theory records them (`SymbolNormalizer.rtheory`), so the search splits
applications of those symbols as it splits Diffie–Hellman's exponentiation.  On a model over
additively homomorphic encryption over groups (`Tamalean/Test/Theories/HEncGroup.lean`):

1. **the tables**: `henc`'s, with the case of `henc(pzero, z) ⇒ hzero`, `hdec`'s, with the
   cases of its two rules, and `hadd`'s (section 4); the group `padd` gets none;
2. **`isFresh(henc(?0, ?1))` closes**: each case's result is `hzero` or an encryption, no name;
3. **`hdec(?0, ?1)` equal to a fresh name** ends at one solution, the decryption of an encryption
   of the name; the decryption of `hzero` is `pzero`, and an irreducible decryption no name;
4. **`hadd`, a group whose sum merges encryptions under one key**, is a group of the carrier with
   `henc` keyed and not torsion-free: an equation with unknown parts at `hadd` and a sort
   condition on a sum end at one solution each, by `solveFor` and `nameTerm`.  Where two keys may
   coincide, its table's merge case finds the solution that makes the two atoms one
   (`SymbolNormalizer.groupTable?`).

Without the tables and the group the search has no move at these leaves.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.TableVariants

open Tamalean.Test.Theories

/--
info: tamarin_theory: `registry` is over a theory the model supplies whose theory at `henc`, `pzero`, `hzero`, `hdec`, `hpk`, `hadd`, `hneg`, `padd`, `pneg` passes none of the kernel's checks (non-cancelling, cancelling, group, extracting): its entries at `hdec`, `hadd`, `hneg` are no primitive of it the kernel's check recognizes.  It gets the exempt slice, with its layer-atom law alone and no order closure, so the model's criteria stop at deconstruction at the first argument of a commutative symbol (`Slice.deductionCriteria`).
-/
#guard_msgs in
tamarin_theory HEGroup with_theories [HEncGroup.theory]
functions: henc/2, hdec/2, hpk/1, hadd/2, hneg/1, hzero/0, padd/2, pneg/1, pzero/0
rule Setup: [Fr(~sk)] --[Key(~sk)]-> [!Sk(~sk), Out(hpk(~sk))]
end

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open HEGroup

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

private def mv (k : Nat) : Pat := .metaVar ⟨k⟩
private def fr (k : Nat) : Pat := .fresh k
private def isFresh (t : Pat) : Constraint S := .termCondition (.isFresh t)
abbrev eq (a b : Pat) : Constraint S := Constraint.eqTerm a b

/-- The constraints of a context are as the checker writes them. -/
private def asWritten (ctx : Ctx S) : Bool :=
  ctx.all fun c => c.toNormal registry.theory == c && c.normalShapedB registry.theory

/-- The tags of the moves the search accepts. -/
private def tags (ctx : Ctx S) : List String :=
  (Search.acceptedMoves registry {} ctx {}).map (Search.reductionTag ·.1)

/-- Every equation of a context holds as its definitions leave it. -/
private def solved (ctx : Ctx S) : Bool :=
  let rc := Search.readCtx ctx
  let defs := ctxDefs registry.theory rc
  (Search.eqTermList rc).all fun (a, b) => Search.equated registry defs (defs.length + 1) a b

/-- The open leaves of the search from a context with fuel `10`: each with the moves of its path,
and whether every equation holds there. -/
private def ends (ctx : Ctx S) : List (List String × Bool) :=
  match Search.synthPlanE registry {} 10 ctx with
  | .ok _ => []
  | .error ls => ls.map fun l => (l.path.map (Search.reductionTag ·.move), solved l.ctx)

private def enc (a b : Pat) : Pat := .func Fun.henc [a, b]
private def dec (a b : Pat) : Pat := .func Fun.hdec [a, b]

/-! ## 1. The tables -/

/-- `henc`, `hdec` and `hadd` have tables, of two, three and four cases. -/
example : registry.theory.variants.map (fun V => (V.sym, V.arity, V.cases.length)) =
    [(Fun.henc, 2, 2), (Fun.hdec, 2, 3), (Fun.hadd, 2, 4)] := by decide +kernel

/-- `hdec`'s first case is decryption: the ciphertext is an encryption, normal (`henc` has a
rule), under the key's public key. -/
example : (registry.theory.variants[1]?.bind (·.cases.head?)).map
      (fun c => (c.args, c.eqs, c.normal, c.result)) =
    some ([enc (mv 0) (.func Fun.hpk [mv 1]), mv 1], [], [enc (mv 0) (.func Fun.hpk [mv 1])], mv 0) := by
  decide +kernel

/-! ## 2. `isFresh(henc(?0, ?1))` -/

private def encLeaf : Ctx S := [isFresh (enc (mv 0) (mv 1)), .last ⟨0⟩]

example : asWritten encLeaf = true := by decide +kernel

#guard tags encLeaf == ["sortVariants"]

-- the split closes every case
#guard ends encLeaf == []

/-! ## 3. A decryption equal to a fresh name -/

private def decLeaf : Ctx S := [eq (dec (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten decLeaf = true := by decide +kernel

/-- Three cases, one per variant of `hdec`… -/
example : (checkReduction registry decLeaf (.variants (dec (mv 0) (mv 1)) (fr 5))).map
    List.length = some 3 := by decide +kernel

-- …of which only the decryption of an encryption of `~5` stays open, where every equation holds
#guard ends decLeaf == [(["variants", "substitute", "substitute"], true)]

/-- The same name as a definition sorted fresh: the split replaces the definition. -/
private def decDef : Ctx S := [isFresh (mv 2), eq (dec (mv 0) (mv 1)) (mv 2), .last ⟨0⟩]

example : asWritten decDef = true := by decide +kernel

#guard ends decDef == [(["defVariants", "substitute"], true)]

/-! ## 4. `hadd`, a group with a merge -/

private def hadd (a b : Pat) : Pat := .func Fun.hadd [a, b]

-- `hadd` with `henc` keyed, not torsion-free; `padd`, without a merge, torsion-free
#guard registry.theory.groups.map (fun G => (G.op, G.keyed, registry.theory.torsionFree G)) ==
  [(Fun.hadd, [Fun.henc], false), (Fun.padd, [], true)]

/-- An equation with two unknown parts. -/
private def sumLeaf : Ctx S := [eq (hadd (mv 0) (mv 1)) (fr 5), .last ⟨0⟩]

example : asWritten sumLeaf = true := by decide +kernel

#guard tags sumLeaf == ["solveFor"]
#guard ends sumLeaf == [(["solveFor"], true)]

/-- An equation with one unknown part and a keyed atom. -/
private def keyedLeaf : Ctx S :=
  [eq (hadd (mv 0) (enc (fr 1) (fr 2))) (enc (fr 3) (fr 2)), .last ⟨0⟩]

example : asWritten keyedLeaf = true := by decide +kernel

#guard ends keyedLeaf == [(["solveFor"], true)]

/-- A sort condition on a sum. -/
private def sortLeaf : Ctx S := [isFresh (hadd (mv 0) (mv 1)), .last ⟨0⟩]

example : asWritten sortLeaf = true := by decide +kernel

#guard tags sortLeaf == ["nameTerm"]
#guard ends sortLeaf == [(["nameTerm", "solveFor"], true)]

/-- `hadd`'s table: two encryptions under one key merge, a sum on the right or the left, and the
application, which the last two may keep. -/
example : (registry.theory.variants[2]?.map (·.cases.map fun c => (c.args, c.result, c.mayKeep))) =
    some [([enc (mv 0) (mv 2), enc (mv 1) (mv 2)], enc (.func Fun.padd [mv 1, mv 0]) (mv 2), false),
      ([mv 0, hadd (mv 1) (mv 2)], hadd (hadd (mv 0) (mv 1)) (mv 2), false),
      ([hadd (mv 0) (mv 1), mv 2], hadd (hadd (mv 0) (mv 2)) (mv 1), true),
      ([mv 0, mv 1], hadd (mv 0) (mv 1), true)] := by
  decide +kernel

/-- Two keyed atoms whose keys may coincide. -/
private def keysLeaf : Ctx S :=
  [eq (hadd (enc (mv 1) (mv 3)) (enc (mv 2) (fr 3))) (enc (fr 4) (fr 3)), .last ⟨0⟩]

example : asWritten keysLeaf = true := by decide +kernel

-- the sum's split, and `henc`'s at each encryption
#guard tags keysLeaf == ["variants", "variants", "variants", "variants"]

-- three leaves hold solutions: the merge's case, `?3 = ~3` and `padd(?1, ?2) = ~4`, first, then
-- those where an encryption is `hzero`; two end with no move on the case that keeps the sum, the
-- encryptions apart, with no solution the first leaf does not hold
#guard (ends keysLeaf).map (·.2) == [true, true, true, false, false]
#guard (ends keysLeaf).head?.map (·.1.length) == some 17

end Tamalean.Test.Search.TableVariants
