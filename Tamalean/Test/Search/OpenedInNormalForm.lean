module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The solved check reads an instance in normal form

The checker writes what an opening adds in normal form (`Supply.case`), the instance of an
existential included.  A formula keeps the spelling of a term that mentions a variable it binds:
over Diffie–Hellman, the instance of `∃x. Got(x) @ #0 ∧ Got(exp(exp('g', x), one)) @ #0` at `?1`
is written `Got(?1) @ #0 ∧ Got('g'^?1) @ #0`.  The solved check (`openedIn`) read an existential
as opened only where the context had its instance as written, so it never read this one as
opened, and the search opened it again at a new witness until its fuel ran out: an exists-trace
lemma got no witness, and a lemma over every trace whose negation has such an existential got no
proof.  The check now also takes the instance in normal form (`Ctx.containsNormal`).

* **The opening** (`OpenedInDH`): after one opening the check reads the existential as opened,
  and the search's formula move reads it as solved.
* **Lemmas that name `('g'^x)^y` under their binders** (`spthy/dh_opened_normal.spthy`): the
  exists-trace lemma gets its witness, and the lemma over every trace, whose negation has such an
  existential under a conjunction, its proof, where `certify` ran out of fuel before.

Tamarin marks an existential solved when it opens it (`insertFormula`,
`Theory/Constraint/Solver/Reduction.hs:456-460`); here the check reads the instance off the context
instead, so it must read it as the checker writes it.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Search.OpenedInNormalForm

open Tamalean.Engine.Frontend

tamarin_theory OpenedInDH

builtins: diffie-hellman

rule Send:
  [ Fr(~x) ] --[ Got('g'^~x) ]-> [ ]

end

namespace OpenedInDH

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation Tamalean.Engine.Refutation
  Tamalean.Metatheory.Refutation.Checker Tamalean.Engine.Refutation.Checker
open Tamalean.Metatheory.Refutation.Search Tamalean.Engine.Refutation.Search

abbrev S := protocolSig
abbrev Pat := S.GTermPattern

def mv (k : Nat) : Pat := .metaVar ⟨k⟩
def g : Pat := .const "g"
def expP (b e : Pat) : Pat := .func Fun.exp [b, e]
def oneP : Pat := .func Fun.one []
def got (t : Pat) : GActionPattern S := .ProtoAction .Got [t]

/-- `∃x. Got(x) @ #0 ∧ Got(exp(exp('g', x), one)) @ #0`, guarded by `Got(x)`. -/
def φ : NNFFormula S := .exM .msg ⟨0⟩ (.and (.atom true (.action (got (mv 0)) ⟨0⟩))
  (.atom true (.action (got (expP (expP g (mv 0)) oneP)) ⟨0⟩)))

/-- The instance at `?k`, in normal form. -/
def inst (k : Nat) : NNFFormula S := .and (.atom true (.action (got (mv k)) ⟨0⟩))
  (.atom true (.action (got (expP g (mv k))) ⟨0⟩))

def ctx : Ctx S := [.formula φ]

/-- The seed passes the checks on existentials and binders. -/
example : ctx.guardedExistentialsB registry.theory = true ∧ ctx.bindersOccurB = true ∧
    ctx.constructorOnlyB = true := by decide +kernel

/-- The case of the opening, as the checker writes it. -/
def opened : Ctx S := ((checkReduction registry ctx (.openExistsMsg φ)).getD []).headD []

/-- The checker adds the instance in normal form: `Got(?1) @ #0 ∧ Got('g'^?1) @ #0`. -/
example : checkReduction registry ctx (.openExistsMsg φ) =
    some [[.formula (inst 1), .solved φ, .formula φ]] := by
  decide +kernel

/-- **The check reads `φ` as opened in the case**: the case records it as opened
(`Constraint.solved`), next to the instance in normal form. -/
example : openedIn registry.theory (readCtx opened)
    ((readCtx opened).flatMap Constraint.timeMetas).eraseDups φ = true := by
  decide +kernel

/-- **The search's formula move reads it as solved** on a path that opened it, and proposes no
second opening. -/
example : formulaMove? registry.theory opened { opened := [φ] } φ = some none := by
  decide +kernel

end OpenedInDH

tamarin_theory_file "../Spthy/spthy/dh_opened_normal.spthy"

namespace DHOpenedNormal

/-- **Some trace shares a key** `('g'^x)^y`: the opening of `y` adds `'g'^(?0*?1)`, which the
check reads as the instance.  The witness has four steps; the search used to open `y` again at
each step, and ran out of fuel. -/
theorem shared_exists : Lemmas.shared_exists := by
  certify

/-- **A key is generated before it is shared**: the negation has `∃y #j. Shared(?0, y,
('g'^?0)^y) @ #j ∧ ¬(#0 < #j)` once its leading existentials are opened, whose opening adds
`Shared(?0, ?1, 'g'^(?0*?1))`.  The plan has six steps; the search used to open `y` again at
each step, and ran out of fuel. -/
theorem gen_before_share : Lemmas.gen_before_share := by
  certify

/--
info: 'Tamalean.Test.Search.OpenedInNormalForm.DHOpenedNormal.shared_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shared_exists

/--
info: 'Tamalean.Test.Search.OpenedInNormalForm.DHOpenedNormal.gen_before_share' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gen_before_share

end DHOpenedNormal

end Tamalean.Test.Search.OpenedInNormalForm
