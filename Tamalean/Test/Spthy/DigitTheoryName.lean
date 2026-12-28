module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Names that start with a digit

Tamarin's identifiers may start with a digit (`identStart = alphaNum`,
`lib/theory/src/Theory/Text/Parser/Token.hs:224`), and models of its distribution have such
names (`theory 5G_AKA`, the variables `5G_AV` and `~5G_GUTI`).  The reader stopped at them
("expected the theory's name, found `5`"); it now reads them (`Spthy.identAt`).  A name that is
no Lean identifier is quoted in Lean, as every name of a model is (`ctorId`).

`spthy/digit_name.spthy`, which `tamarin-prover` 1.12.0 verifies with no wellformedness warning,
has such a theory name, function symbol, rule, `let` binding, fresh, public and message variable,
time point and lemma.  Its theory is the namespace `«5G_Digits»`, its rule `5G_Start` is
`«5G_Digits».«5G_Start»`, and its lemma `5G_unique` is `«5G_Digits».Lemmas.«5G_unique»`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/digit_name.spthy"

namespace DigitTheoryName

open Tamalean.Metatheory Tamalean.Engine

/-- The rule, with its name, and the function symbol, with its name. -/
example : «5G_Digits».«5G_Start».rule.name = "5G_Start" := rfl
example : «5G_Digits».protocolSig.funName «5G_Digits».Fun.«5G_kdf» = "5G_kdf" := rfl

/-- The `let` binding and the variables: `5G_AV` is `5G_kdf(~5G_GUTI, $5G)`. -/
example : «5G_Digits».«5G_StartRule».conclusions =
    [.Out (.func «5G_Digits».Fun.«5G_kdf» [.metaVar ⟨0⟩, .metaVar ⟨1⟩])] := rfl

/-- **`started`**, an exists-trace lemma, by a trace of one step. -/
theorem started : «5G_Digits».Lemmas.started := by
  certify

/-- **`5G_unique`**: a fresh name starts one step. -/
theorem unique : «5G_Digits».Lemmas.«5G_unique» := by
  certify

/-- **`5G_secret`**: the attacker never learns a started name. -/
theorem secret : «5G_Digits».Lemmas.«5G_secret» := by
  certify

/--
info: 'Tamalean.Test.Spthy.DigitTheoryName.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms unique

/--
info: 'Tamalean.Test.Spthy.DigitTheoryName.secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret

/-! The same names in the DSL, written `«…»` there. -/

tamarin_theory DigitsDSL
functions: «5G_kdf»/1
rule «5G_Start»: [Fr(~«5G»)] --> [Out(«5G_kdf»(~«5G»))]
end

example : DigitsDSL.«5G_Start».rule.name = "5G_Start" := rfl

end DigitTheoryName

end Tamalean.Test.Spthy
