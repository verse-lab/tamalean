module

public import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Test.Spthy.MinimalSpthy

/-!
# Every quantifier of a lemma is guarded

Tamarin requires every lemma and every restriction to be a guarded formula (`checkGuarded`,
`lib/theory/src/Theory/Tools/Wellformedness.hs:1064–1069`, for every lemma and restriction,
line 1085; `formulaToGuarded`, `lib/theory/src/Theory/Constraint/System/Guarded.hs:513–590`, which
checks every quantifier, in the consequent and nested ones too).  Without the check, a hand proof
could prove `All a b s #i. Secret(a, b, s) @ #i ==> Ex #k. #i < #k`, which holds here only
because time ranges over `Nat`; Tamarin rejects the same lemma (`err_unguarded_lemma.spthy`) with
`unguarded variable(s) '#k' in the subformula "∃ #k. #i < #k"`.

Both front ends check every quantifier: the property DSL on the syntax, naming the variables,
and the reader with the restrictions' check (`TraceFormula.guardedB`, decided by the kernel).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Frontend.Guardedness

open Tamalean.Metatheory Tamalean.Engine Tamalean.Test.Spthy.MinimalExample

/-! ## The property DSL -/

-- A timepoint of the consequent that only an ordering mentions.
/--
error: unguarded variable(s) #k in the subformula `Ex #k. #i < #k`: as in Tamarin (`formulaToGuarded`), a variable an `Ex` binds must occur in an action among the conjuncts of its body, and a timepoint an `All` binds in an action among the conjuncts of its antecedent, or be fixed by an equality among them whose other side is guarded
-/
#guard_msgs in
example : Prop := model.Holds (tamarinFormula All a b s #i. Secret(a, b, s) @ #i ==> Ex #k. #i < #k)

-- A message variable of the consequent under a negation.
/--
error: unguarded variable(s) y in the subformula `Ex y. not (Reveal(y) @ #i)`: as in Tamarin (`formulaToGuarded`), a variable an `Ex` binds must occur in an action among the conjuncts of its body, and a timepoint an `All` binds in an action among the conjuncts of its antecedent, or be fixed by an equality among them whose other side is guarded
-/
#guard_msgs in
example : Prop :=
  model.Holds (tamarinFormula All a #i. Reveal(a) @ #i ==> not (Ex y. not (Reveal(y) @ #i)))

-- A universal of the consequent whose antecedent is an ordering.
/--
error: unguarded variable(s) #k in the subformula `All #k. #k < #i ==> Reveal(a) @ #k`: as in Tamarin (`formulaToGuarded`), a variable an `Ex` binds must occur in an action among the conjuncts of its body, and a timepoint an `All` binds in an action among the conjuncts of its antecedent, or be fixed by an equality among them whose other side is guarded
-/
#guard_msgs in
example : Prop :=
  model.Holds (tamarinFormula All a #i. Reveal(a) @ #i ==> (All #k. #k < #i ==> Reveal(a) @ #k))

-- A quantifier nested in a guarded one.
/--
error: unguarded variable(s) #l in the subformula `Ex #l. #l < #k`: as in Tamarin (`formulaToGuarded`), a variable an `Ex` binds must occur in an action among the conjuncts of its body, and a timepoint an `All` binds in an action among the conjuncts of its antecedent, or be fixed by an equality among them whose other side is guarded
-/
#guard_msgs in
example : Prop :=
  model.Holds
    (tamarinFormula All a #i. Reveal(a) @ #i ==> (All #k. Honest(a) @ #k ==> (Ex #l. #l < #k)))

-- Guarded quantifiers elaborate: an `Ex` block over several quantifiers and parentheses, as
-- Tamarin opens it, whose equality guards `x` from the guarded side `s`; and a guarded `All`.
example : TraceFormula protocolSig := tamarinFormula
  All a b s #i. Secret(a, b, s) @ #i ==> (Ex x. (Ex #j. (K(x) @ #j & x = s)))
example : TraceFormula protocolSig := tamarinFormula
  All a #i. Reveal(a) @ #i ==> (All #k. Honest(a) @ #k ==> #k < #i | #i < #k | #i = #k)

/-! ## The `.spthy` reader -/

/--
error: ../Spthy/spthy/err_unguarded_lemma.spthy:4:7: tamarin_theory_file: the lemma `later` is not guarded, as Tamarin requires (`formulaToGuarded`): every variable a quantifier binds must occur in an action among the conjuncts of an `Ex`'s body or of an `All`'s antecedent, or be fixed by an equality among them whose other side is guarded
-/
#guard_msgs in
tamarin_theory_file "../Spthy/spthy/err_unguarded_lemma.spthy"

end Tamalean.Test.Frontend.Guardedness
