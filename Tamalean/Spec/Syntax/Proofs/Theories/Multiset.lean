module

public import Tamalean.Spec.Syntax.Theories.Multiset

/-!
# The equations of multisets: the proofs

That the union of the multiset theory is binary (`Theories.Multiset.Symbols.arity_mun`), from the
arity its symbols list.  Proofs only: a reader of the specification need not read this file.
-/

@[expose] public section

namespace Tamalean.Spec.Syntax

/-- The union is binary. -/
theorem Theories.Multiset.Symbols.arity_mun {TSig : GTermSignature}
    (S : Theories.Multiset.Symbols TSig) : TSig.funArity S.mun = 2 := by
  simpa using S.arities

end Tamalean.Spec.Syntax
