module

public import Tamalean.Metatheory
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# Restrictions in `.spthy` files

`tamarin_theory_file` on the files in `spthy/` with restrictions, each run through
`tamarin-prover` 1.12.0, whose verdicts the lemmas below agree with:

* `restrictions.spthy` — named restrictions: an equality (`Eq`), uniqueness (`OnlyOnce`, spelled
  `axiom`) and one with an existential consequent.  Each lemma but the last holds only under its
  restriction: `certify` proves it, and refutes it stated without the restrictions; the last is
  false, and `certify` refutes it by a trace the restrictions admit.  An exists-trace lemma is
  proved by a trace that satisfies them;
* `restrict_embedded.spthy` — embedded restrictions `_restrict(φ)`, desugared as Tamarin does: the
  expected actions and restrictions below are Tamarin's printout of the file (variables `x`,
  `x.1`, … are the metavariables `⟨0⟩`, `⟨1⟩`, …);
* `restriction_unknown.spthy` — restrictions on an action no rule has;
* `err_*.spthy` — what the reader refuses: an unguarded restriction (Tamarin requires guarded
  ones), `#NOW` twice in a `_restrict`, `_restrict` on a mixed term of an associative-commutative
  operator, `rule (modulo AC)` (an intruder rule in Tamarin, here with a `_restrict`; Tamarin
  1.12.0 reports "invalid intruder rule name 'R'"), two restrictions of one name, a diff-mode attribute.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy.Restrictions

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

/--
info: spthy/restrictions.spthy:27:1: tamarin_theory_file: `axiom` is Tamarin's retired spelling of `restriction`, read as one (Tamarin warns about it)
-/
#guard_msgs in
tamarin_theory_file "spthy/restrictions.spthy"

namespace Restricted

example : restrictions = [Restrictions.Equality, Restrictions.OnlyOnce, Restrictions.PongFirst] :=
  rfl

example : Restrictions.Equality =
    .allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩
      (.imp (.action (.ProtoAction .Eq [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
        (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨1⟩))))) := rfl

/-- The lemmas are the model's statements, over its traces, which the restrictions admit. -/
example : ∃ φ, Lemmas.auth = model.Holds φ := ⟨_, rfl⟩

example : ∃ φ, Lemmas.accepted = model.Sat φ := ⟨_, rfl⟩

example : model.restrictions = modelRestrictions := rfl

/-- The model's bridges take them to the statements the tactics prove: the formula under the
restrictions, over the registry's normalized traces. -/
example : ∃ φ, (Lemmas.auth ↔ (TraceFormula.restricted restrictions φ).Holds registry) :=
  ⟨_, model_holds_iff (by decide +kernel) (by decide +kernel)⟩

example : ∃ φ, (Lemmas.accepted ↔ (TraceFormula.admitted restrictions φ).Sat registry) :=
  ⟨_, model_sat_iff (by decide +kernel) (by decide +kernel)⟩

-- A formula with a free variable is no lemma the tactics prove: the model's statement reads it
-- under every value of the variable, the tactics at one.
/--
error: certify: the formula of this lemma of `Tamalean.Test.Spthy.Restrictions.Restricted.model` has a free variable:
-/
#guard_msgs (substring := true) in
example : model.Holds (.exT ⟨0⟩ (.action (.ProtoAction .Accept [.metaVar ⟨0⟩]) ⟨0⟩)) := by
  certify

theorem auth : Lemmas.auth := by certify

theorem auth_unrestricted :
    ¬ ModuloTheory.Holds registry.textbook
      (tamarinFormula All m #i. Accept(m) @ #i ==> Ex #s. Sent(m) @ #s & #s < #i) := by
  certify

theorem auth_every_trace : Lemmas.auth := by certify_all_traces

theorem one_gen : Lemmas.one_gen := by certify

theorem one_gen_unrestricted :
    ¬ ModuloTheory.Holds registry.textbook
      (tamarinFormula All a b #i #j. Gen(a) @ #i & Gen(b) @ #j ==> #i = #j) := by
  certify

theorem pong_first : Lemmas.pong_first := by certify

theorem pong_first_unrestricted :
    ¬ ModuloTheory.Holds registry.textbook
      (tamarinFormula All x #i. Ping(x) @ #i ==> Ex #j. Pong(x) @ #j) := by
  certify

theorem accepted : Lemmas.accepted := by certify

theorem no_gen : ¬ Lemmas.no_gen := by certify

/-- The other statement forms, by hand: over the model's non-redundant traces, and over every
normalized trace. -/
theorem one_gen_nonRedundant :
    ModuloTheory.HoldsNonRedundantUnder registry restrictions
      (tamarinFormula All a b #i #j. Gen(a) @ #i & Gen(b) @ #j ==> #i = #j) := by
  certify

theorem accepted_nonRedundant :
    ModuloTheory.SatNonRedundantUnder registry restrictions
      (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Accept [.metaVar ⟨0⟩]) ⟨0⟩))) := by
  certify

theorem one_gen_normalized :
    TraceFormula.HoldsUnder registry restrictions
      (tamarinFormula All a b #i #j. Gen(a) @ #i & Gen(b) @ #j ==> #i = #j) := by
  certify_all_traces

end Restricted

tamarin_theory_file "spthy/restrict_embedded.spthy"

namespace Embedded

/-- Tamarin: `Got( x ), Restr_R_1( x, y, x, h(w) ), Restr_R_2( x ), Restr_R_3( <x, y> )`. -/
example : RRule.actions =
    [.ProtoAction .Got [.metaVar ⟨0⟩],
     .ProtoAction .Restr_R_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨0⟩, .func Fun.h [.metaVar ⟨2⟩]],
     .ProtoAction .Restr_R_2 [.metaVar ⟨0⟩],
     .ProtoAction .Restr_R_3 [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]] := rfl

/-- Tamarin: `Accept( m ), Restr_Recv_1( t, h(<k, m>) )`. -/
example : RecvRule.actions =
    [.ProtoAction .Accept [.metaVar ⟨1⟩],
     .ProtoAction .Restr_Recv_1
       [.metaVar ⟨2⟩, .func Fun.h [.func Fun.pair [.metaVar ⟨0⟩, .metaVar ⟨1⟩]]]] := rfl

example : restrictions = [Restrictions.Restr_R_1, Restrictions.Restr_R_2, Restrictions.Restr_R_3,
    Restrictions.Restr_Recv_1] := rfl

/-- Tamarin: `∀ x #NOW x.1 x.2 x.3. (Restr_R_1( x, x.1, x.2, x.3 ) @ #NOW) ⇒
((x = x.1) ∨ (x.2 = x.3))`. -/
example : Restrictions.Restr_R_1 =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allM .msg ⟨1⟩ (.allM .msg ⟨2⟩ (.allM .msg ⟨3⟩
      (.imp (.action (.ProtoAction .Restr_R_1
          [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩]) ⟨0⟩)
        (.or (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨1⟩)) (.mEq (.metaVar ⟨2⟩) (.metaVar ⟨3⟩)))))))) :=
  rfl

/-- Tamarin: `∀ x #NOW. (Restr_R_2( x ) @ #NOW) ⇒ (∀ #j. (A( x ) @ #j) ⇒ (#j < #NOW))`. -/
example : Restrictions.Restr_R_2 =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩
      (.imp (.action (.ProtoAction .Restr_R_2 [.metaVar ⟨0⟩]) ⟨0⟩)
        (.allT ⟨1⟩ (.imp (.action (.ProtoAction .A [.metaVar ⟨0⟩]) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))) :=
  rfl

/-- Tamarin: `∀ x #NOW. (Restr_R_3( x ) @ #NOW) ⇒ (∀ m #i. (B( <m, x> ) @ #i) ⇒ (m = c))`. -/
example : Restrictions.Restr_R_3 =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩
      (.imp (.action (.ProtoAction .Restr_R_3 [.metaVar ⟨0⟩]) ⟨0⟩)
        (.allM .msg ⟨1⟩ (.allT ⟨1⟩
          (.imp (.action (.ProtoAction .B [.func Fun.pair [.metaVar ⟨1⟩, .metaVar ⟨0⟩]]) ⟨1⟩)
            (.mEq (.metaVar ⟨1⟩) (.func Fun.c []))))))) := rfl

/-- Tamarin: `∀ x #NOW x.1. (Restr_Recv_1( x, x.1 ) @ #NOW) ⇒ (x = x.1)`. -/
example : Restrictions.Restr_Recv_1 =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allM .msg ⟨1⟩
      (.imp (.action (.ProtoAction .Restr_Recv_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
        (.mEq (.metaVar ⟨0⟩) (.metaVar ⟨1⟩))))) := rfl

theorem auth : Lemmas.auth := by certify

end Embedded

/--
info: spthy/restriction_unknown.spthy:8:58: tamarin_theory_file: the restriction `answered` names the action `Pong`, which no rule of the theory has, so that no trace has it: it is read with `F` in place of its atoms (Tamarin accepts such a restriction, with at most a warning)
---
info: spthy/restriction_unknown.spthy:11:33: tamarin_theory_file: the restriction `vacuous` names the action `Pong`, which no rule of the theory has, so that no trace has it: it is read with `F` in place of its atoms, holds on every trace, and is left out of `restrictions` (Tamarin accepts such a restriction, with at most a warning)
-/
#guard_msgs in
tamarin_theory_file "spthy/restriction_unknown.spthy"

namespace Unknown

example : restrictions = [Restrictions.answered] := rfl

example : Restrictions.answered =
    .allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (.action (.ProtoAction .Ping [.metaVar ⟨0⟩]) ⟨0⟩) .ff)) :=
  rfl

theorem no_ping : Lemmas.no_ping := by certify

end Unknown

/--
error: spthy/err_unguarded.spthy:4:13: tamarin_theory_file: the restriction `bad` is not guarded, as Tamarin requires (`formulaToGuarded`)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_unguarded.spthy"

/--
error: spthy/err_restrict_now.spthy:3:23: tamarin_theory_file: `_restrict`: `#NOW` occurs 2 times; Tamarin then puts the occurrences after the first into the rule's action, as time points, which a rule's action cannot have
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restrict_now.spthy"

/--
error: spthy/err_restrict_ac.spthy:3:14: tamarin_theory_file: `rule (modulo AC)` declares an intruder rule in Tamarin, not a protocol rule: user-defined intruder rules are not supported (a protocol rule is `rule NAME:` or `rule (modulo E) NAME:`)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restrict_ac.spthy"

/--
error: spthy/err_restrict_xor.spthy:4:23: tamarin_theory_file: `_restrict`: a term of `*`, `⊕` or `+` that mentions both a variable of the rule and one of the formula's quantifiers: Tamarin's rewriting of its flattened arguments is not supported
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restrict_xor.spthy"

/--
error: spthy/err_restriction_twice.spthy:4:13: tamarin_theory_file: a second restriction named `Restr_R_1`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restriction_twice.spthy"

/--
error: spthy/err_restriction_diff.spthy:4:18: tamarin_theory_file: restriction attributes (`[left]`, `[right]`, `[both]`) are for observational equivalence, which the reader does not read
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restriction_diff.spthy"

end Tamalean.Test.Spthy.Restrictions
