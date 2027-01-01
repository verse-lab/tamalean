module

public import Tamalean.Spec.Model.Theory

/-!
# A model's own symbols and equations

The symbols a model declares itself (Tamarin's `functions:`) and the equations it writes
(`equations:`), as one theory.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.ConstructorSystem

/-- **A model's own theory**: its declarations `ds` and its equations `eqs`, as written. -/
def theory (ds : List Decl) (eqs : Equations (Decl.tsig ds)) : Theory where
  decls := ds
  equations := eqs

end Tamalean.Spec.Theories.ConstructorSystem
