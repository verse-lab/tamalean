module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Names that are Lean keywords

A model's names become Lean identifiers in the commands the frontend generates: its theory, its
symbols, facts and actions (constructors), and its rules, lemmas and restrictions (definitions).
Where Lean expects an identifier it reads a keyword as the keyword, and the keywords are those of
the syntax in scope, which every import extends (each tactic's name is one), so the frontend
writes every such name `«…»`-quoted (`ctorId`).

`spthy/lean_keywords.spthy`, which `tamarin-prover` 1.12.0 verifies, has the rules `repeat` (as
the rule of Tamarin's manual's `InductionExample`), `fun` and `at`, the function `end/1`, the fact
`Type`, and the lemmas `fun` and `at`.  The reader stopped at the rule `repeat` ("could not
elaborate generated command: def repeat …").  The same names written in the `tamarin_theory`
DSL, quoted there, read too.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/lean_keywords.spthy"

namespace LeanKeywords

open Tamalean.Metatheory Tamalean.Engine

/-- The rules are definitions named as in the file, with their names. -/
example : [«repeat», «fun», «at»].map (·.rule.name) = ["repeat", "fun", "at"] := rfl

/-- The function `end` and the fact `Type` are constructors. -/
example : protocolSig.funName Fun.«end» = "end" := rfl

example : Fact := .«Type»

/-- **The lemma `fun`**, an exists-trace lemma, by a trace through the three rules. -/
theorem fun_trace : Lemmas.«fun» := by
  certify

/-- **The lemma `at`**: a `Stop` follows a `Loop`. -/
theorem at_holds : Lemmas.«at» := by
  certify

/--
info: 'Tamalean.Test.Spthy.LeanKeywords.at_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms at_holds

end LeanKeywords

/-! ## The same names in the DSL -/

tamarin_theory KeywordsDSL
functions: «end»/1
rule «repeat»: [Fr(~x)] --[ Start(~x) ]-> [«Type»(~x), Out(«end»(~x))]
rule «fun»: [«Type»(x)] --[ Loop(x) ]-> []
end

example : [KeywordsDSL.«repeat», KeywordsDSL.«fun»].map (·.rule.name) = ["repeat", "fun"] :=
  rfl

end Tamalean.Test.Spthy
