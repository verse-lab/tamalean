module

public import Tamalean.Examples.DH.Model
public import Tamalean.Core.Proof.Checker.LemmaReuseSound
public import Tamalean.Core.Proof.Checker.RefutationCheckerSound
public import Tamalean.Engine.Search.RefutationSearch
public import Tamalean.Core
meta import Tamalean.Examples.DH.Model
meta import Tamalean.Core.Proof.Checker.LemmaReuseSound
meta import Tamalean.Core.Proof.Checker.RefutationCheckerSound
meta import Tamalean.Engine.Search.RefutationSearch
meta import Tamalean.Core
import Tamalean.Theories
meta import Tamalean.Theories

/-!
# Reuse modulo the DH theory

`Reduction.instantiate` drops a disjunct the context refutes, also when the refutation needs the
model's equations: `('g'^x)^y` and `('g'^y)^x` are different terms, equal modulo Tamarin's DH
theory, so the disjunct `¬(('g'^x)^y = ('g'^y)^x)` is false and the branch closes.  A disjunct
whose terms are not equal modulo the theory stays.

The search finds such instances by matching a guard modulo the theory
(`Refutation.Search.matchActModE`), as Tamarin matches modulo AC on the normal forms of its
constraint system: a key and the attacker's knowledge of it with the exponents in the other
order, three exponents multiplied in another order and grouping (the AC of `mult`), a guard
whose variables the rest of the guard needs bound with the exponents swapped, the same in an
equality of the guard (`matchEqGuards`), and an instance already taken at bindings equal modulo
the theory.  These `decide` tests evaluate the search's
move (`saturationMove?`) and the checker's step in the kernel.  The lemma `fSwap` and the
contexts' terms write `^` explicitly, which a Tamarin formula may not (`^` is reducible,
`dhReducibleFunSig`; `Theory/Tools/Wellformedness.hs`): they stand for what a well-formed lemma
meets after solving (`LemmasDH.lean`).
-/

public section

namespace Tamalean.Test.Reuse.CheckerDH

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.DH Tamalean.Examples.DH.Dh

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def cst (s : String) : S.GTermPattern := .const s
private def ex (b e : S.GTermPattern) : S.GTermPattern := .func Fun.exp [b, e]

private def commitObs : GActionPattern S := .ProtoAction .Commit [cst "R", cst "I", mv 1]

/-- `∀#60. ¬Commit('R', 'I', ?1)@#60 ∨ ¬(p = q)`. -/
private def neClause (p q : S.GTermPattern) : NNFFormula S :=
  .allT ⟨60⟩ (.or (.atom false (.action commitObs ⟨60⟩)) (.atom false (.mEq p q)))

private def ctxD (φ : NNFFormula S) : Ctx S := [.formula φ, .observed commitObs ⟨8⟩]

private def gxy : S.GTermPattern := ex (ex (cst "g") (mv 2)) (mv 3)
private def gyx : S.GTermPattern := ex (ex (cst "g") (mv 3)) (mv 2)
private def gxx : S.GTermPattern := ex (ex (cst "g") (mv 2)) (mv 2)

example : checkReduction baseRegistry (ctxD (neClause gxy gyx)) (.instantiate (neClause gxy gyx)
    [] [(⟨60⟩, ⟨8⟩)]) = some [] := by decide

example : (checkReduction baseRegistry (ctxD (neClause gxy gxx)) (.instantiate (neClause gxy gxx)
    [] [(⟨60⟩, ⟨8⟩)])).map List.length = some 1 := by decide

/-! ## A guard matched modulo the theory -/

section Matching

open Tamalean.Core.Refutation.Search

private def g : S.GTermPattern := cst "g"
private def mu (a b : S.GTermPattern) : S.GTermPattern := .func Fun.mult [a, b]

/-- A lemma as it is seeded: its binders moved above the test contexts' variables. -/
private def seed (f : TraceFormula S) : NNFFormula S :=
  (f.toNNF true).mapVars (shiftM 50) (shiftT 50)

/-- The move is the instance of `φ` at `σ`/`ρ`. -/
private def isInstance (φ : NNFFormula S) (σ : Bindings S) (ρ : List (TimeMetaId × TimeMetaId)) :
    Option (Refutation.Reduction S) → Bool
  | some (.instantiate φ' σ' ρ') => decide (φ' = φ ∧ σ' = σ ∧ ρ' = ρ)
  | _ => false

/-- The theory's AC symbol is `mult`, and `('g'^?3)^?4` is `'g'^(?3*?4)` in normal form. -/
example : acSymbols baseRegistry.theory = [Fun.mult] := by decide
example : normPat baseRegistry.theory (ex (ex g (mv 3)) (mv 4)) = ex g (mu (mv 3) (mv 4)) := by
  decide

private def secret (k : S.GTermPattern) : GActionPattern S := .ProtoAction .Secret [mv 1, mv 2, k]

/-- `Secret(A, B, m) @ #i & K(m) @ #j ==> #j < #i`.  Not a lemma of the model: the checker
instantiates whatever universal the context holds, and here every disjunct is refuted. -/
private def fOrd : TraceFormula S := tamarinFormula
  All A B m #i #j. Secret(A, B, m) @ #i & K(m) @ #j ==> #j < #i

private def ρ2 : List (TimeMetaId × TimeMetaId) := [(⟨51⟩, ⟨2⟩), (⟨50⟩, ⟨1⟩)]

/-- A key, and the attacker's knowledge of it with the exponents in the other order. -/
private def ctxC : Ctx S :=
  [.formula (seed fOrd), .observed (secret (ex (ex g (mv 3)) (mv 4))) ⟨1⟩,
   .observed (.K (ex (ex g (mv 4)) (mv 3))) ⟨2⟩, .ltIdx ⟨1⟩ ⟨2⟩]

private def σC : Bindings S := [(⟨52⟩, ex (ex g (mv 3)) (mv 4)), (⟨51⟩, mv 2), (⟨50⟩, mv 1)]

/-- Syntactically, the guard's `K(m)` at `m := ('g'^?3)^?4` does not match. -/
example : matchActionPat (.K (mv 52)) (.K (ex (ex g (mv 4)) (mv 3))) σC = none := by decide

/-- Modulo the theory it does: the search takes the instance, and the checker refutes both
guards and the consequence, so the branch closes. -/
example : isInstance (seed fOrd) σC ρ2 (saturationMove? baseRegistry ctxC {}) = true := by
  decide
example : checkReduction baseRegistry ctxC (.instantiate (seed fOrd) σC ρ2) = some [] := by
  decide

/-- An instance taken at bindings equal modulo the theory is not taken again. -/
example : (saturationMove? baseRegistry ctxC
    { applied := [(seed fOrd, [(⟨52⟩, ex g (mu (mv 3) (mv 4))), (⟨51⟩, mv 2), (⟨50⟩, mv 1)],
      ρ2)] }).isNone = true := by decide

/-- A key with other exponents does not match. -/
example : (saturationMove? baseRegistry
    [.formula (seed fOrd), .observed (secret (ex (ex g (mv 3)) (mv 4))) ⟨1⟩,
     .observed (.K (ex (ex g (mv 4)) (mv 4))) ⟨2⟩, .ltIdx ⟨1⟩ ⟨2⟩] {}).isNone = true := by
  decide

/-- Three exponents, multiplied in another order and grouping: `(('g'^?3)^?4)^?5` and
`'g'^(?5*(?3*?4))` are one term modulo the AC of `mult`. -/
private def ctx3 : Ctx S :=
  [.formula (seed fOrd), .observed (secret (ex (ex (ex g (mv 3)) (mv 4)) (mv 5))) ⟨1⟩,
   .observed (.K (ex g (mu (mv 5) (mu (mv 3) (mv 4))))) ⟨2⟩, .ltIdx ⟨1⟩ ⟨2⟩]

example : isInstance (seed fOrd)
    [(⟨52⟩, ex (ex (ex g (mv 3)) (mv 4)) (mv 5)), (⟨51⟩, mv 2), (⟨50⟩, mv 1)] ρ2
    (saturationMove? baseRegistry ctx3 {}) = true := by decide

/-- `K(('g'^x)^y) @ #i & Corrupt(x) @ #j ==> #j < #i`: the syntactic matcher of `K` binds
`x := ?1`, but the `Corrupt` observation needs `x := ?2`, the matcher with the exponents
swapped, which only matching modulo the theory finds.  (`Corrupt` is just a unary action the
model declares; the test is about matching, not about corruption.) -/
private def fSwap : TraceFormula S := tamarinFormula
  All x y #i #j. K(exp(exp("g", x), y)) @ #i & Corrupt(x) @ #j ==> #j < #i

private def ctxS : Ctx S :=
  [.formula (seed fSwap), .observed (.K (ex (ex g (mv 1)) (mv 2))) ⟨1⟩,
   .observed (.ProtoAction .Corrupt [mv 2]) ⟨2⟩, .ltIdx ⟨1⟩ ⟨2⟩]

example : isInstance (seed fSwap) [(⟨51⟩, mv 1), (⟨50⟩, mv 2)] ρ2
    (saturationMove? baseRegistry ctxS {}) = true := by decide

/-- The same exponents swap in an equality guard: `k = ('g'^x)^y` binds `y` once the actions fix
`k` and `x`, and with `x := ?2` only matching modulo the theory binds it, `y := ?1`. -/
private def fEq : TraceFormula S := tamarinFormula
  All k x y #i #j. K(k) @ #i & Corrupt(x) @ #j & k = exp(exp("g", x), y) ==> #j < #i

private def ctxE : Ctx S := .formula (seed fEq) :: ctxS.drop 1

private def σE : Bindings S := [(⟨52⟩, mv 1), (⟨51⟩, mv 2), (⟨50⟩, ex (ex g (mv 1)) (mv 2))]

example : isInstance (seed fEq) σE ρ2 (saturationMove? baseRegistry ctxE {}) = true := by decide
example : checkReduction baseRegistry ctxE (.instantiate (seed fEq) σE ρ2) = some [] := by decide

/-- Syntactically the equality has no matcher, and modulo the theory it has exactly this one. -/
example : (matchEqGuards baseRegistry.theory (Thunk.mk fun _ => [Fun.mult]) false [] 1
    [⟨50⟩, ⟨51⟩, ⟨52⟩] [⟨50⟩, ⟨51⟩] true [.mEq (mv 50) (ex (ex g (mv 51)) (mv 52))]
    [(⟨51⟩, mv 2), (⟨50⟩, ex (ex g (mv 1)) (mv 2))] ρ2).isEmpty = true := by decide
example : (matchEqGuards baseRegistry.theory (Thunk.mk fun _ => [Fun.mult]) true [] 1
    [⟨50⟩, ⟨51⟩, ⟨52⟩] [⟨50⟩, ⟨51⟩] true [.mEq (mv 50) (ex (ex g (mv 51)) (mv 52))]
    [(⟨51⟩, mv 2), (⟨50⟩, ex (ex g (mv 1)) (mv 2))] ρ2) = [(σE, ρ2)] := by decide

end Matching

end Tamalean.Test.Reuse.CheckerDH
