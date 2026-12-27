module

public import Tamalean.Spec.Model.Theory
public import Tamalean.Spec.Model.Theories.AC

/-!
# Multisets

The builtin `multiset`: the union `mun`, associative and commutative and nothing else, and the
attacker rule that takes a union apart (`takeApart`), which no equation can state.
-/

@[expose] public section

namespace Tamalean.Spec.Theories.Multiset

open GTermPattern (x y x_id y_id)

/-- Multiset union. -/
def mun : Decl := ⟨"mun", 2⟩

/-- `[K(x ++ y)] --> [K(x)]`: the attacker takes a union apart.  By commutativity he learns `y`
too. -/
def takeApart : GLawfulProtocolRule (Decl.sig [mun] FASig.none) where
  rule :=
    { name := "take_apart_mun"
      params := [x_id, y_id]
      premises := [.K (.func mun.sym [x, y])]
      actions := []
      conclusions := [.K x] }
  role := .attacker

/-- **The builtin `multiset`**: (x ++ y) ++ z = (x ++ z) ++ y and x ++ y = y ++ x
(`AC.equations`), and `takeApart`. -/
def theory : Theory where
  decls := [mun]
  equations := AC.equations mun.sym
  attackerRules := [takeApart]

end Tamalean.Spec.Theories.Multiset
