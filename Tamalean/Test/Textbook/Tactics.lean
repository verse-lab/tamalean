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

A lemma stated against the textbook attacker (`ModuloTheory.Holds registry.textbook φ`), which
has one knowledge fact `K` and applies any function symbol modulo the model's equations, is taken
by the tactics to the split attacker's traces in normal form (`TraceFormula.Holds registry φ`),
through one bridge (`TextbookAttacker.holds_iff`), and from there as any lemma over them: to its
non-redundant traces for `certify` and the step tactics, over every trace for
`certify_all_traces`.  The bridge applies when the model has its requirements, which the
frontend declares as an instance (`TextbookRequirements`), and the formula is stuck-invariant
(`TraceFormula.stuckInvariantB`).  An exists-trace lemma and the negation of a lemma need a
formula that is bridgeable (`TraceFormula.bridgeableB`): their trace of the split attacker is
taken to the textbook attacker by the simulation.  What is checked here:

* the instances the frontend declares: those of MinimalPSK, of `minimal.spthy`, of models with a
  ground equation, of models over every equational builtin, and of the case studies; the
  requirements of the swap of stuck terms in them, read off the registry's shape; the parts of
  that check a registry without `pub` fails, as the frontend would report them;
* MinimalPSK's lemmas against the textbook attacker, by bare `certify`: nonce secrecy, injective
  agreement, `executable` by a trace, over normalized traces too, one by `certify_all_traces`,
  one by the step tactics; what the proofs go through;
* an attack on a false lemma against the textbook attacker, and its negation proved;
* a lemma proved against the textbook attacker, reused (`ReusableLemma.ofTextbook`);
* every refusal, before any search, naming what fails: `KU`, a time point that no action or
  equality with a guarded time point guards, a formula that is not closed, a destructor, a
  quantifier over public names, a registry without requirements;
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

open Lean in
/-- A soundness theorem of the plan checker, with its forms for a plan checked in pieces with a
frame (`tamalean.check "framed"`, `checkFramedPiece_sound…`): a proof names one or the other. -/
private meta def withFramed (c : Name) : List Name :=
  let f := (c.toString.replace "checkLeafPlanPiece_sound" "checkFramedPiece_sound").replace
    "checkLeafPlan_sound" "checkFramedPiece_sound"
  [c, f.toName, (f ++ "On").toName]

open Lean Meta in
/-- The proof of `thm` mentions every constant of `must` (or its form with graph sources) and
none of `mustNot`. -/
private meta def mentions (thm : Name) (must mustNot : List Name) : MetaM Unit := do
  let consts ← proofConstants thm
  let has := fun c => (withFramed c ++ withFramed (c.appendAfter "_graph")).any consts.contains
  for c in must do
    unless has c do throwError "the proof of {thm} does not mention {c}"
  for c in mustNot do
    if has c then throwError "the proof of {thm} mentions {c}"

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
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)) := by
  certify

/-- **Injective agreement for the initiator, against the textbook attacker.** -/
theorem injective_agreement_A_textbook :
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i)) := by
  certify

/-- **`executable` against the textbook attacker**: `certify` builds the trace of the split
attacker, and the simulation takes it to the textbook attacker. -/
theorem executable_textbook :
    ModuloTheory.Sat registry.textbook
      (.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩)) := by
  certify

/-- The same over normalized traces (`TraceFormula.Sat`). -/
theorem executable_textbook_normalized :
    (TraceFormula.exT ⟨0⟩ (.action (.ProtoAction .Finish []) ⟨0⟩) :
      TraceFormula protocolSig).Sat registry.textbook := by
  certify

/-- A lemma over normalized traces (`TraceFormula.Holds`), through
`TextbookAttacker.holdsNormalized_iff`. -/
theorem running_implies_fresh_textbook_normalized :
    (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j :
      TraceFormula protocolSig).Holds registry.textbook := by
  certify

/-- **By `certify_all_traces`**: the bridge to the split attacker's traces, then the checker over
every one of them. -/
theorem running_implies_fresh_all_traces :
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All I R n #i.
        Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j) := by
  certify_all_traces

/-- **By the step tactics**: `refute_enter` enters the lemma through the same bridges, and the
search closes the leaf it leaves. -/
theorem register_fresh_unique_steps :
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  refute_enter
  certify_leaf

/-! ### What the proofs go through -/

open Lean Meta in
run_meta do
  for thm in [``nonce_secrecy_textbook, ``injective_agreement_A_textbook,
      ``register_fresh_unique_steps] do
    mentions thm [``TextbookAttacker.holds_iff, ``checkLeafPlan_sound]
      [``checkLeafPlan_sound_all, ``ModuloTheory.holds_withDestructorConstructions_iff]
  mentions ``running_implies_fresh_textbook_normalized
    [``TextbookAttacker.holdsNormalized_iff, ``checkLeafPlan_sound] []
  mentions ``running_implies_fresh_all_traces
    [``TextbookAttacker.holds_iff, ``checkLeafPlan_sound_all]
    [``checkLeafPlan_sound, ``RedundancyCriteria.NonRedundant]
  mentions ``executable_textbook [``TextbookAttacker.sat_of_moduloSat] []
  mentions ``executable_textbook_normalized [``TextbookAttacker.satNormalized_of_sat] []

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
example : ModuloTheory.Holds registry.textbook
    (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
      ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

/-- Its negation, by bare `certify`: the attack, taken to the textbook attacker by the
simulation. -/
theorem running_without_commit_textbook :
    ¬ ModuloTheory.Holds registry.textbook
      (tamarinFormula All A B t #i. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
        ==> Ex #j. Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #j) := by
  certify

open Lean Meta in
run_meta mentions ``running_without_commit_textbook [``TextbookAttacker.not_holds_of_not_moduloHolds] []

/-! ### Reuse

A lemma proved against the textbook attacker holds on every trace of the split attacker
(`TextbookAttacker.holds_of_holds`), so it is seeded as any lemma over them. -/

/-- `register_fresh_unique_steps`, ready to be seeded. -/
@[expose] def registerUnique : ReusableLemma registry :=
  ReusableLemma.ofTextbook register_fresh_unique_steps

example : registerUnique.Holds := ReusableLemma.ofTextbook_holds _ _

/-- Seeded, it closes its own statement at once. -/
example : ModuloTheory.Holds registry.textbook
    (tamarinFormula All a b c d n #i #j.
      Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j) := by
  certify with [registerUnique]

/-! ### Refusals

Each before any search, naming what fails and where to state the lemma instead. -/

/--
error: certify: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `certify` works, does not apply to it: its formula mentions `KU`.
State the lemma below the textbook attacker: over the split attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace of the split attacker (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify

/--
error: certify_all_traces: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `certify_all_traces` works, does not apply to it: its formula mentions `KU`.
State the lemma below the textbook attacker: over the split attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace of the split attacker (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook
    (tamarinFormula All x #i. KU(x) @ #i ==> Ex #j. K(x) @ #j) := by
  certify_all_traces

/--
error: certify: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `certify` works, does not apply to it: its formula has a time point that no action or equality with a guarded time point guards.
State the lemma below the textbook attacker: over the split attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace of the split attacker (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook (.allT ⟨0⟩ (.tEq ⟨0⟩ ⟨0⟩)) := by
  certify

/--
error: check: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `check` works, does not apply to it: its formula is not closed.
State the lemma below the textbook attacker: over the split attacker's non-redundant traces (`ModuloTheory.HoldsNonRedundant registry φ`), where a lemma on `KU` belongs, or over every trace of the split attacker (`TraceFormula.Holds registry φ`), and prove it there with `certify_all_traces`.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook (.action (.ProtoAction .Finish []) ⟨0⟩) := by
  check (Refutation.Plan.close .contra : Refutation.Plan protocolSig)

/--
error: refute_enter: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `refute_enter` works, does not apply to it: a term of its formula applies a destructor, and against the textbook attacker such a term can be stuck.
Tamarin's wellformedness check rejects such a lemma too.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook
    (tamarinFormula All m k #i. K(sdec(m, k)) @ #i ==> Ex #j. K(m) @ #j) := by
  refute_enter

/--
error: certify: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `certify` works, does not apply to it: its formula has a message quantifier over public names (`$x`), which tells a stuck term from the public name the bridge swaps it with.
Tamarin's wellformedness check rejects such a lemma too.
-/
#guard_msgs in
example : ModuloTheory.Holds registry.textbook
    (.allM .pub ⟨0⟩
      (.allT ⟨0⟩ (.neg (.action (.ProtoAction .Reveal [.metaVar ⟨0⟩]) ⟨0⟩)))) := by
  certify

/-- A registry without requirements: a definition the instances do not see through. -/
def handRegistry : GRuleRegistry protocolSig := registry

/-- Its equations are the model's: a textbook registry reads the union symbols of its registry's
equations. -/
instance : ModuloTheory handRegistry := inferInstanceAs (ModuloTheory registry)

/-- Its normalizer is the model's, which decides those equations. -/
instance : RegistryCarrier handRegistry := inferInstanceAs (RegistryCarrier registry)

instance : LawfulCarrier handRegistry := inferInstanceAs (LawfulCarrier registry)

/--
error: certify: this lemma is stated against the textbook attacker (`registry.textbook`), and the bridge to the split attacker's traces, where `certify` works, does not apply to it: the model has no requirements for it (its registry has no `TextbookRequirements` instance, which the frontend declares for every model that meets them).
State the lemma over the split attacker's traces (`TraceFormula.Holds registry φ`), and prove it there with `certify`.
-/
#guard_msgs in
example : (tamarinFormula All I R n #i. Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
      ==> Ex #j. Fresh(n) @ #j : TraceFormula protocolSig).Holds handRegistry.textbook := by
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
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All k #i #j. Key(k) @ #i & Key(k) @ #j ==> #i = #j) := by
  certify

open Tamalean.Test.Sources.MultisetSecrecy in
/-- **Over multiset union**: the key is secret. -/
theorem ms_key_secret_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% Lemmas.key_secret) := by
  certify

open Tamalean.Examples.Xor.LAK06 in
/-- **Over xor**: LAK06's `helpingSecrecy`, a key `setup` creates stays secret. -/
theorem lak_helpingSecrecy_textbook :
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All k #i. Create(k) @ #i ==> not (Ex #j. K(k) @ #j)) := by
  certify

open Tamalean.Test.Textbook.DestructorConstructions.Xor.XorSig in
/-- **Over xor with a ground equation**: a message is signed under a key generated before. -/
theorem xs_signed_after_key_textbook :
    ModuloTheory.Holds registry.textbook
      (tamarinFormula All m k #i. Signed(m, k) @ #i ==> Ex #j. Key(k) @ #j & #j < #i) := by
  certify

open Tamalean.Examples.DH.Dh in
/-- **Over Diffie-Hellman**: `dh.spthy`'s `ni_agreement_init`, over the model's table refined by
`types`. -/
theorem dh_ni_agreement_init_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% Lemmas.ni_agreement_init) := by
  certify

open Tamalean.Test.Spthy.MinimalExample in
/-- **`minimal.spthy`**, read by the `.spthy` reader: its `nonce_secrecy`. -/
theorem spthy_nonce_secrecy_textbook :
    ModuloTheory.Holds registry.textbook (formula_of% Lemmas.nonce_secrecy) := by
  certify

open Lean Meta in
run_meta do
  for thm in [``sig_key_unique_textbook, ``ms_key_secret_textbook, ``lak_helpingSecrecy_textbook,
      ``xs_signed_after_key_textbook, ``dh_ni_agreement_init_textbook,
      ``spthy_nonce_secrecy_textbook] do
    mentions thm [``TextbookAttacker.holds_iff, ``checkLeafPlan_sound] []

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
