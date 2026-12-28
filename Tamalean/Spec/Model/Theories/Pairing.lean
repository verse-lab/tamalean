module

public import Tamalean.Spec.Model.Theory

/-!
# Pairing

Pairing, which every model has, as in Tamarin: `pair`, `fst`, `snd` and the equations
`fst(<x, y>) = x` and `snd(<x, y>) = y`.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Pairing

open GTermPattern (x y)

/-- The pair `<a, b>`. -/
def pair : Decl := ⟨"pair", 2⟩
/-- The first projection. -/
def fst : Decl := ⟨"fst", 1⟩
/-- The second projection. -/
def snd : Decl := ⟨"snd", 1⟩

/-- **Pairing**: `fst(<x, y>) = x` and `snd(<x, y>) = y`. -/
def theory : Theory where
  decls := [pair, fst, snd]
  equations :=
    [ -- fst(<x, y>) = x 
      (.func fst.sym [.func pair.sym [x, y]], x),
      -- snd(<x, y>) = y
      (.func snd.sym [.func pair.sym [x, y]], y) ]

end Tamalean.Spec.Theories.Pairing
