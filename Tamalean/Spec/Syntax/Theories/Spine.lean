module

public import Tamalean.Spec.Syntax.Equations

/-!
# The reordering equation of an associative and commutative symbol

`Spine.swapEq f`: the equation `f(f(x, y), z) = f(f(x, z), y)`, which with commutativity gives an
associative and commutative symbol its equations.  Moved from `Engine/Theory/Spine.lean`, which
keeps the rest.
-/

@[expose] public section

namespace Tamalean.Core.Spine

open Tamalean.Core Tamalean.Core.Normalization
variable {TSig : GTermSignature}

/-! ## The reordering equation -/

/-- The spine-reordering equation of `exp`: `exp(exp(b,x),y) = exp(exp(b,y),x)`, which swaps
the last two elements of a spine.  Together with commutativity it generates associativity and
commutativity (`AC.SpineDecl.equations`). -/
def swapEq (exp : TSig.FunSym) : Equations TSig :=
  [(.func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨1⟩], .metaVar ⟨2⟩],
    .func exp [.func exp [.metaVar ⟨0⟩, .metaVar ⟨2⟩], .metaVar ⟨1⟩])]

end Tamalean.Core.Spine
