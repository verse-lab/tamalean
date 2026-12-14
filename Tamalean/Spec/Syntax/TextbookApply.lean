module

public import Tamalean.Spec.Syntax.Attacker

/-!
# The textbook attacker's knowledge, and its rule that applies a function symbol

The textbook attacker's knowledge fact as a pattern (`TextbookAttacker.know`) and the rule that
applies a function symbol (`TextbookAttacker.applyRule`), split from
`Tamalean/Spec/Syntax/Textbook.lean`: the proof that the rule is valid
(`Tamalean/Spec/Syntax/Proofs/Textbook.lean`) is about them, and `Textbook.lean` uses it.
-/

@[expose] public section

namespace Tamalean.Core

namespace TextbookAttacker

variable (Sig : GProtocolSignature)

/-- **The textbook attacker's knowledge fact, as a pattern**: `MD`'s `K(p)`. -/
def know (p : Sig.GTermPattern) : GFactPattern Sig .textbook := .K p

/-- The argument patterns of an application of `f`: the variables `?0, …, ?(n-1)`. -/
def argPatterns (f : Sig.FunSym) : List Sig.GTermPattern :=
  (List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩

/-- **The rule that applies the function symbol `f`**:
`[K(x₁), …, K(xₙ)] --> [K(f(x₁, …, xₙ))]`.  Silent, as in `MD`. -/
def applyRule (f : Sig.FunSym) : GProtocolRule Sig .textbook :=
  { name := s!"apply_{Sig.funName f}"
    params := (List.range (Sig.funArity f)).map (⟨·⟩)
    premises := (argPatterns Sig f).map (know Sig)
    actions := []
    conclusions := [know Sig (.func f (argPatterns Sig f))]
    sideConditions := [] }

end TextbookAttacker

end Tamalean.Core
