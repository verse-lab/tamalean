module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory.Theories

/-!
# A rule with deeply nested messages

`spthy/arpki_reg_ver_a2.spthy` is the rule `Reg_Ver_A2` of Tamarin's ARPKI model
(`examples/ccs14/arpki-NoThreeUntrusted.spthy`): its messages nest signatures of tuples of
signatures some twenty deep, and repeat them.  The reader states each rule as a
`GLawfulProtocolRule`, whose validity (`rule.valid .protocol = true`) it proves.  The structure's
default proof, `by rfl`, evaluates `valid` with the elaborator's definitional equality, whose
recursion grows with the rule's terms: on this rule it reached Lean's maximum recursion depth,
and the whole file failed to read.  The reader decides it with the kernel
(`decide +kernel`), which evaluates the same closed Boolean without that limit.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy

tamarin_theory_file "spthy/arpki_reg_ver_a2.spthy"

namespace ARPKIRegVerA2

open Tamalean.Metatheory Tamalean.Engine

/-- The rule is read, and its lawful form is the rule as written. -/
example : Reg_Ver_A2.rule = Reg_Ver_A2Rule := rfl

/-- Its validity, as the reader decides it. -/
example : Reg_Ver_A2Rule.valid .protocol = true := by decide +kernel

end ARPKIRegVerA2

end Tamalean.Test.Spthy
