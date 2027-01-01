module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Examples.Minimal.MinimalPSK
public import Tamalean.Examples.DH
public import Tamalean.Test.Textbook.DestructorConstructions.Bridge
public import Tamalean.Test.Textbook.DestructorConstructions.Xor
public import Tamalean.Test.Sources.MultisetSources
public import Tamalean.Test.Spthy.MinimalSpthy
public import Tamalean.Test.Frontend.Builtins
public import Tamalean.Test.Frontend.GroundEquations
meta import Tamalean.Metatheory
meta import Tamalean.Test.Tactics.SoundForms
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Examples.Minimal.MinimalPSK
meta import Tamalean.Examples.DH
meta import Tamalean.Test.Textbook.DestructorConstructions.Bridge
meta import Tamalean.Test.Textbook.DestructorConstructions.Xor
meta import Tamalean.Test.Sources.MultisetSources
meta import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Test.Frontend.Builtins
meta import Tamalean.Test.Frontend.GroundEquations
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories
-- the bodies of the requirements the frontend proved, which a check below reads
import all Tamalean.Examples.Minimal.MinimalPSK
import all Tamalean.Examples.DH.Model
import all Tamalean.Examples.Xor.Model
import all Tamalean.Test.Sources.MultisetSources
import all Tamalean.Test.Frontend.Builtins
import all Tamalean.Test.Frontend.GroundEquations

/-!
# The tactics on lemmas stated against the textbook attacker

A lemma of a model (`model.Holds φ`) is stated against the textbook attacker, which has one
knowledge fact `K` and applies any function symbol modulo the model's equations.  The tactics take
it to the split attacker's traces in normal form (`TraceFormula.Holds registry φ`), through the
model's bridge (`model_holds_iff`), and from there as any lemma over them: to its non-redundant
traces for `certify` and the step tactics, over every trace for `certify_all_traces`.  The
frontend emits the bridge for a model with its requirements, which it declares as an instance
(`TextbookRequirements`), and the bridge takes a stuck-invariant formula
(`TraceFormula.stuckInvariantB`).  An exists-trace lemma and the negation of a lemma go through the
same bridge (`model_sat_iff`).  What is checked here:

* the instances the frontend declares: those of MinimalPSK, of `minimal.spthy`, of models with a
  ground equation, of models over every equational builtin, and of the case studies; the
  requirements of the swap of stuck terms in them, read off the registry's shape; the parts of
  that check a registry without `pub` fails, as the frontend would report them;
* MinimalPSK's lemmas against the textbook attacker, by bare `certify`: nonce secrecy, injective
  agreement, `executable` by a trace, one by `certify_all_traces`, one by the step tactics; what
  the proofs go through;
* an attack on a false lemma against the textbook attacker, and its negation proved;
* a lemma proved against the textbook attacker, reused (`ReusableLemma.ofHolds`, through the
  model's bridge);
* every refusal, before any search, naming what fails: `KU`, a time point that no action or
  equality with a guarded time point guards, a formula that is not closed, a destructor, a
  quantifier over public names;
* a lemma each of a model with a ground equation, a model over multiset union, LAK06 over xor, a
  model over xor with a ground equation, `dh.spthy` over Diffie-Hellman and `minimal.spthy`.
-/

public section

open Tamalean.Spec

namespace Tamalean.Test.Textbook.Tactics

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.Interactive

open Lean Meta in
/-- The constants the proof of `thm` mentions, through the auxiliary declarations it made. -/
private meta partial def proofConstants (thm : Name) : MetaM NameSet := do
  let rec go (n : Name) (acc : NameSet) : MetaM NameSet := do
    let some info := (← getEnv).find? n | return acc
    let some v := info.value? (allowOpaque := true) | return acc
    let mut acc := acc
    for c in v.getUsedConstants do
      unless acc.contains c do
        acc := acc.insert c
        if thm.isPrefixOf c then acc ← go c acc
    return acc
  go thm {}

open Lean Meta in
/-- The proof of `thm` mentions every constant of `must` and none of `mustNot`, and takes the plan
checker's soundness over every trace (`all := some true`) or over non-redundant traces
(`some false`) and not the other way. -/
private meta def mentions (thm : Name) (must mustNot : List Name) (all : Option Bool := none) :
    MetaM Unit := do
  let consts ← proofConstants thm
  for c in must do
    unless consts.contains c do throwError "the proof of {thm} does not mention {c}"
  for c in mustNot do
    if consts.contains c then throwError "the proof of {thm} mentions {c}"
  if let some a := all then
    unless ← takesSound thm a do
      throwError "the proof of {thm} does not take the plan checker's soundness (all: {a})"
    if ← takesSound thm (!a) then
      throwError "the proof of {thm} takes the plan checker's soundness (all: {!a})"

/-! ## The instances the frontend declares -/

section Instances

example : TextbookRequirements Tamalean.Examples.Minimal.MinimalPSK.registry := inferInstance
example : TextbookRequirements Tamalean.Test.Spthy.MinimalExample.registry := inferInstance
example : TextbookRequirements Tamalean.Test.Frontend.GroundEquations.GrPair.registry :=
  inferInstance
example : TextbookRequirements Tamalean.Test.Frontend.GroundEquations.GrDestr.registry :=
  inferInstance
example : TextbookRequirements Tamalean.Test.Frontend.GroundEquations.GrDH.registry :=
  inferInstance
example : TextbookRequirements Tamalean.Test.Frontend.Builtins.FbXor.registry := inferInstance
example : TextbookRequirements Tamalean.Test.Frontend.Builtins.FbDHG.registry := inferInstance
example : TextbookRequirements Tamalean.Test.Sources.MultisetSecrecy.registry := inferInstance
example : TextbookRequirements Tamalean.Test.Sources.GroundUnion.registry := inferInstance
example : TextbookRequirements Tamalean.Examples.Xor.LAK06.registry := inferInstance
example : TextbookRequirements Tamalean.Examples.DH.Dh.registry := inferInstance
example : TextbookRequirements
    Tamalean.Test.Textbook.DestructorConstructions.Xor.XorSig.registry := inferInstance

/-- The requirements of the swap of stuck terms, the bridge's internal step, are MinimalPSK's,
with its destructor equations. -/
example : (TextbookRequirements.requirements
      (registry := Tamalean.Examples.Minimal.MinimalPSK.registry)).destructors =
    Tamalean.Examples.Minimal.MinimalPSK.destructors := rfl

-- Their check is read off the registry's shape (`okB_of_default`), the kernel deciding only what
-- reads the protocol rules and the destructor equations, for every kind of model, with ground
-- equations or without.
open Lean Meta in
run_meta do
  for r in [``Tamalean.Examples.Minimal.MinimalPSK.registryDestructorConstructions,
      ``Tamalean.Test.Sources.MultisetSecrecy.registryDestructorConstructions,
      ``Tamalean.Test.Frontend.Builtins.FbXor.registryDestructorConstructions,
      ``Tamalean.Examples.Xor.LAK06.registryDestructorConstructions,
      ``Tamalean.Examples.DH.Dh.registryDestructorConstructions,
      ``Tamalean.Test.Frontend.GroundEquations.GrPair.registryDestructorConstructions] do
    unless (← proofConstants r).contains ``DestructorConstructions.okB_of_default do
      throwError "{r} does not read the check off the registry's shape"

/-- A registry without `pub`, built by hand: the parts of the check it fails, as the frontend would
report them in a model's `TextbookDiagnostic` (`DestructorConstructions.checks`). -/
def noPubRegistry : GRuleRegistry Tamalean.Examples.Minimal.MinimalPSK.protocolSig where
  rules := Tamalean.Examples.Minimal.MinimalPSK.registry.rules.filter (·.name != "pub")
  constructorOnly := false
  constructorOnly_sound := fun h => absurd h Bool.false_ne_true

/-- Its normalizer is the model's. -/
instance : RegistryCarrier noPubRegistry := ⟨Tamalean.Examples.Minimal.MinimalPSK.registry.theory⟩

/--
info: ["`pub` is a rule", "the rules are constructor-only (the registry's flag)"]
-/
#guard_msgs in
#eval ((DestructorConstructions.checks noPubRegistry
    Tamalean.Examples.Minimal.MinimalPSK.destructors).filter (!·.2)).map (·.1)

end Instances

/-! ## MinimalPSK's lemmas against the textbook attacker -/

section MinimalPSK

open Tamalean.Examples.Minimal.MinimalPSK

/-- **Nonce secrecy against the textbook attacker**, by bare `certify`: the bridge takes it to
the split attacker's traces, the bridge to non-redundant traces takes it on, and the search and
the kernel do what they do for `CertifiedProofs.nonce_secrecy`. -/
theorem nonce_secrecy_textbook :
    model.Holds
      (tamarinFormula All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)) := by
  certify

/-- **Injective agreement for the initiator, against the textbook attacker.** -/
theorem injective_agreement_A_textbook :
    model.Holds
      (tamarinFormula All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

/-- **`executable` against the textbook attacker**: `certify` builds the trace of the split
attacker, and the model's bridge takes it to the model. -/
theorem executable_textbook :
    model.Sat
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-- **By `certify_all_traces`**: the bridge to the split attacker's traces, then the checker over
every one of them. -/
theorem running_implies_fresh_all_traces :
    model.Holds
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify_all_traces

/-- **By the step tactics**: `refute_enter` enters the lemma through the same bridges, and the
search closes the leaf it leaves. -/
theorem register_fresh_unique_steps :
    model.Holds
      (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  certify_leaf

/-! ### What the proofs go through -/

open Lean Meta in
run_meta do
  for thm in [``nonce_secrecy_textbook, ``injective_agreement_A_textbook,
      ``register_fresh_unique_steps] do
    mentions thm [``model_holds_iff]
      [``TraceFormula.holds_withDestructorConstructions_iff] (all := some false)
  mentions ``running_implies_fresh_all_traces
    [``model_holds_iff, ``RedundancyCriteria.holds_iff_none]
    [``RedundancyCriteria.holds_iff] (all := some true)
  mentions ``executable_textbook [``model_sat_iff] []

/-! ### An attack

An initiator starts a run, and no responder commits to it. -/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~2)]-> [Fr(~2)]
  1. fr: [] --[FreshBuiltin(~4)]-> [Fr(~4)]
  2. fr: [] --[FreshBuiltin(~6)]-> [Fr(~6)]
  3. registerPsk: [Fr(~6)] --[Register($A', $B', ~6)]-> [Psk($A', $B', ~6)]
  4. initA: [Fr(~4), Psk($A', $B', ~6)] --[]-> [Setup_I($A', ~4, $B', ~6)]
  5. i1Send: [Setup_I($A', ~4, $B', ~6), Fr(~2)] --[Running($R, $I, pair(pair($A', $B'), ~2)), Fresh(~2)]-> [St_I_1($A', ~4, $B', ~6, ~2), Out(senc(pair($1, ~2), ~6))]
-/
#guard_msgs in
example : model.Holds
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-- Its negation, by bare `certify`: the attack, taken to the textbook attacker by the model's
bridge. -/
theorem running_without_commit_textbook :
    ¬ model.Holds
      (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

open Lean Meta in
run_meta mentions ``running_without_commit_textbook [``model_holds_iff] []

/-! ### Reuse

A lemma proved against the textbook attacker holds on every trace of the split attacker, through
the model's bridge, so it is seeded as any lemma over them. -/

/-- `register_fresh_unique_steps`, ready to be seeded. -/
@[expose] def registerUnique : ReusableLemma registry :=
  ReusableLemma.ofHolds
    ((model_holds_iff (by decide +kernel) (by decide +kernel)).mp register_fresh_unique_steps)

example : registerUnique.Holds := ReusableLemma.ofHolds_holds _ _

/-- Seeded, it closes its own statement at once. -/
example : model.Holds
    (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  certify with [registerUnique]

/-! ### Refusals

Each before any search, naming what fails and where to state the lemma instead. -/

/--
error: certify: the bridge from the model `Tamalean.Examples.Minimal.MinimalPSK.model` to the traces the tactics refute (`Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`) does not take this lemma: its formula mentions `KU`.
State the lemma over the model's split attacker: over its non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : model.Holds
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/--
error: certify_all_traces: the bridge from the model `Tamalean.Examples.Minimal.MinimalPSK.model` to the traces the tactics refute (`Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`) does not take this lemma: its formula mentions `KU`.
State the lemma over the model's split attacker: over its non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : model.Holds
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify_all_traces

/--
error: certify: the bridge from the model `Tamalean.Examples.Minimal.MinimalPSK.model` to the traces the tactics refute (`Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`) does not take this lemma: its formula has a time point that no action or equality with a guarded time point guards.
State the lemma over the model's split attacker: over its non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : model.Holds (.allT ⟨0⟩ (.tEq ⟨0⟩ ⟨0⟩)) := by
  certify

/--
error: check: the formula of this lemma of `Tamalean.Examples.Minimal.MinimalPSK.model` has a free variable:
  TraceFormula.action (GAction.ProtoAction Action.Finish []) { val := 0 }
The tactics prove a lemma of a model through `Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`, which takes a closed formula: a lemma of a model holds under every value of a free variable, and the tactics read the formula at one.
-/
#guard_msgs in
example : model.Holds (.action (.ProtoAction .Finish []) ⟨0⟩) := by
  check (Refutation.Plan.close .contra : Refutation.Plan protocolSig)

/--
error: refute_enter: the bridge from the model `Tamalean.Examples.Minimal.MinimalPSK.model` to the traces the tactics refute (`Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`) does not take this lemma: a term of its formula applies a destructor, and against the textbook attacker such a term can be stuck.
Tamarin's wellformedness check rejects such a lemma too.
-/
#guard_msgs in
example : model.Holds
    (tamarinFormula All m k #i. K(sdec(m, k)) @ #i ==> Ex #j. K(m) @ #j) := by
  refute_enter

/--
error: certify: the bridge from the model `Tamalean.Examples.Minimal.MinimalPSK.model` to the traces the tactics refute (`Tamalean.Examples.Minimal.MinimalPSK.model_holds_iff`) does not take this lemma: its formula has a message quantifier over public names (`$x`), which tells a stuck term from the public name the bridge swaps it with.
Tamarin's wellformedness check rejects such a lemma too.
-/
#guard_msgs in
example : model.Holds
    (.allM .pub ⟨0⟩
      (.allT ⟨0⟩ (.neg (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩)))) := by
  certify

end MinimalPSK

/-! ## The other models

The bridge covers models with ground equations, multiset union, xor and Diffie-Hellman, and
the frontend declares their requirements as it does the others'.  Bare `certify` proves a lemma
of each, stated against the textbook attacker, through them and the model's default sources. -/

section Models

open Tamalean.Test.Textbook.DestructorConstructions.Bridge.SigModel in
/-- **With a ground equation** (`builtins: signing`): each key is generated once. -/
theorem sig_key_unique_textbook :
    model.Holds
      (tamarinFormula All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j) := by
  certify

open Tamalean.Test.Sources.MultisetSecrecy in
/-- **Over multiset union**: the key is secret. -/
theorem ms_key_secret_textbook :
    Lemmas.key_secret := by
  certify

open Tamalean.Examples.Xor.LAK06 in
/-- **Over xor**: LAK06's `helpingSecrecy`, a key `setup` creates stays secret. -/
theorem lak_helpingSecrecy_textbook :
    model.Holds
      (tamarinFormula All k #i. Create(k) @ #i ==> not (Ex #j. K(k) @ #j)) := by
  certify

open Tamalean.Test.Textbook.DestructorConstructions.Xor.XorSig in
/-- **Over xor with a ground equation**: a message is signed under a key generated before. -/
theorem xs_signed_after_key_textbook :
    model.Holds
      (tamarinFormula All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i) := by
  certify

open Tamalean.Examples.DH.Dh in
/-- **Over Diffie-Hellman**: `dh.spthy`'s `ni_agreement_init`, over the model's table refined by
`types`. -/
theorem dh_ni_agreement_init_textbook :
    Lemmas.ni_agreement_init := by
  certify

open Tamalean.Test.Spthy.MinimalExample in
/-- **`minimal.spthy`**, read by the `.spthy` reader: its `nonce_secrecy`. -/
theorem spthy_nonce_secrecy_textbook :
    Lemmas.nonce_secrecy := by
  certify

open Lean Meta in
run_meta do
  for thm in [``sig_key_unique_textbook, ``ms_key_secret_textbook, ``lak_helpingSecrecy_textbook,
      ``xs_signed_after_key_textbook, ``dh_ni_agreement_init_textbook,
      ``spthy_nonce_secrecy_textbook] do
    unless (← proofConstants thm).toList.any (· matches .str _ "model_holds_iff") do
      throwError "the proof of {thm} does not mention its model's bridge"
    mentions thm [] [] (all := some false)

end Models

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Textbook.Tactics.nonce_secrecy_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms nonce_secrecy_textbook

/--
info: 'Tamalean.Test.Textbook.Tactics.executable_textbook' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms executable_textbook

/--
info: 'Tamalean.Test.Textbook.Tactics.dh_ni_agreement_init_textbook' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dh_ni_agreement_init_textbook

end Tamalean.Test.Textbook.Tactics
