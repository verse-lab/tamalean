import TamaleanDHExample.Model
import TamaleanCore.LemmaReuse
import TamaleanCore.RefutationChecker

/-!
# A disjunct refuted modulo the DH theory

`Reduction.instantiate` drops a disjunct the context refutes, also when the refutation needs the
model's equations: `('g'^x)^y` and `('g'^y)^x` are different terms, equal modulo Tamarin's DH
theory, so the disjunct `¬(('g'^x)^y = ('g'^y)^x)` is false and the branch closes.  A disjunct
whose terms are not equal modulo the theory stays.
-/

namespace TamaleanDHExample.ReuseChecker

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanDHExample TamaleanDHExample.DH

abbrev S := protocolSig
private def mv (n : Nat) : S.GTermPattern := .metaVar ⟨n⟩
private def cst (s : String) : S.GTermPattern := .concrete (.const s)
private def ex (b e : S.GTermPattern) : S.GTermPattern := .func Fun.exp [b, e]

private def commitObs : GActionPattern S := .ProtoAction .Commit [cst "R", cst "I", mv 1]

/-- `∀#60. ¬Commit('R', 'I', ?1)@#60 ∨ ¬(p = q)`. -/
private def neClause (p q : S.GTermPattern) : NNFFormula S :=
  .allT ⟨60⟩ (.or (.atom false (.action commitObs ⟨60⟩)) (.atom false (.mEq p q)))

private def ctxD (φ : NNFFormula S) : Ctx S := [.formula φ, .observed commitObs ⟨8⟩]

/-- The checker substitutes into the theory's normal forms: equality modulo DH is decided. -/
example : baseRegistry.theory.openSubst = true := by decide

private def gxy : S.GTermPattern := ex (ex (cst "g") (mv 2)) (mv 3)
private def gyx : S.GTermPattern := ex (ex (cst "g") (mv 3)) (mv 2)
private def gxx : S.GTermPattern := ex (ex (cst "g") (mv 2)) (mv 2)

example : checkInstantiateReduction baseRegistry (ctxD (neClause gxy gyx)) (neClause gxy gyx)
    [] [(⟨60⟩, ⟨8⟩)] = some [] := by decide

example : (checkInstantiateReduction baseRegistry (ctxD (neClause gxy gxx)) (neClause gxy gxx)
    [] [(⟨60⟩, ⟨8⟩)]).map List.length = some 1 := by decide

end TamaleanDHExample.ReuseChecker
