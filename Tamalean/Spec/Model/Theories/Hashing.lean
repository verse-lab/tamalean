module

public import Tamalean.Spec.Model.Theory

/-!
# Hashing

The builtin `hashing`: the symbol `h`, with no equation.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Hashing

/-- The hash function. -/
def h : Decl := ⟨"h", 1⟩

/-- **The builtin `hashing`**: a free symbol. -/
def theory : Theory where
  decls := [h]
  equations := []

end Tamalean.Spec.Theories.Hashing
