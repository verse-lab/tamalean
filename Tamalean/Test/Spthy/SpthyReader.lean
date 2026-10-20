import Tamalean.Core
import Tamalean.Theories.DHGroup
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Test.Spthy.MinimalSpthy

/-!
# The `.spthy` reader: builtins, formulas, rejections

`tamarin_theory_file` on small Tamarin files in `spthy/` (each accepted by `tamarin-prover`
1.10 where it is meant to be read):

* `builtins.spthy` — all five subterm-convergent builtins, a `let … in` block, fact
  annotations, a rule colour and a lemma attribute (hints without meaning), and lemmas of
  both kinds;
* `formulas.spthy` — the formula grammar: precedence and associativity, the Unicode
  connectives, term and timepoint equality, `<=>`, `K` and `!KU`, `T`/`F`; one of its lemmas
  is proved by `certify` from its generated statement;
* `nested_comments.spthy` — a block comment inside a block comment, which comments out a
  whole rule, as in Tamarin;
* `lemma_comments.spthy` — comments in every position Tamarin allows in a lemma, among them
  comments inside the formula that hold a `"`;
* `braces.spthy` — Tamarin's brace form `f{t⃗}u` of a binary symbol, with one element and with
  several, nested, in rules, in a `let` block and in lemmas; `braces_app.spthy` is the same
  theory written with applications, and reads to the same rules and lemma statements;
* `delims.spthy`, in a directory named `-comment-` — a path holding both Lean comment
  delimiters, which the lemmas' doc comments quote;
* `minimal_saved.spthy` — `minimal.spthy` as `tamarin-prover --prove` saves it: rules printed
  as `rule (modulo E)`, the signature spelled out alphabetically instead of `builtins:`,
  indexed variables `x.1`, Unicode formulas, and a proof script after every lemma.  It reads
  to the same protocol rules and the same lemma formulas as `minimal.spthy` itself;
* `err_*.spthy` — constructs the core cannot represent, and what Tamarin rejects.  Each error
  names the construct and the file position.  Two of them have a quoted name with a newline and
  with a prime, which no quoted name can contain.
-/

namespace Tamalean.Test.Spthy.SpthyReader

open Tamalean.Core Tamalean.Core.Refutation.Interactive

tamarin_theory_file "spthy/builtins.spthy"

namespace SpthyBuiltins

/-- The builtins' symbols, in the order the `builtins:` line names them, then pairing's. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["h", "senc", "sdec", "aenc", "adec", "pk", "sign", "verify", "true", "revealSign",
     "revealVerify", "getMessage", "pair", "fst", "snd"] := rfl

/-- Two ground equations, so the model has a base registry and the full one, with the same
rules. -/
example : groundRules.rules.map (·.head) = [.verify, .revealVerify] := rfl
example : registry.rules = baseRegistry.rules := rfl
example : registry.names.drop 22 = ["Register", "Send", "Receive"] := rfl

/-- `Send`'s `let` block is inlined: `c = aenc(senc(m, ~k), pk(ltkB))` with `m = <'msg', ~n>`. -/
example : SendRule.conclusions =
    [.Out (.func .pair [
      .func .aenc [.func .senc [.func .pair [.concrete (.const "msg"), .metaVar ⟨4⟩],
        .metaVar ⟨5⟩], .func .pk [.metaVar ⟨3⟩]],
      .func .pair [
        .func .sign [.func .h [.func .aenc [.func .senc [.func .pair
          [.concrete (.const "msg"), .metaVar ⟨4⟩], .metaVar ⟨5⟩], .func .pk [.metaVar ⟨3⟩]]],
          .metaVar ⟨1⟩],
        .func .revealSign [.metaVar ⟨5⟩, .metaVar ⟨1⟩]]])] := rfl

example : Lemmas.received_was_sent =
    tamarinProperty
      All A B n #i. Received(A, B, n) @ #i ==> (Ex #j. Sent(A, B, n) @ #j & #j < #i) := rfl

example : Lemmas.sent_is_secret =
    tamarinProperty All A B n #i. Sent(A, B, n) @ #i ==> not (Ex #j. K(n) @ #j) := rfl

example : Lemmas.executable =
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
        (.and (.action (.ProtoAction .Sent [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
          (.action (.ProtoAction .Received [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩])
            ⟨1⟩))))))) := rfl

end SpthyBuiltins

tamarin_theory_file "spthy/formulas.spthy"

namespace SpthyFormulas

private abbrev start (n i : Nat) : TraceFormula protocolSig :=
  .action (.ProtoAction .Start [.metaVar ⟨n⟩]) ⟨i⟩

/-- `&` and `|` associate to the left and `&` binds tighter; `F` is false; `i < j` is a
timepoint comparison. -/
example : Lemmas.precedence =
    ModuloTheory.Holds registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
        (.and (.and (start 0 0) (start 0 1)) (start 0 1))
        (.or (.or (.tEq ⟨0⟩ ⟨1⟩) .ff) (.tLt ⟨0⟩ ⟨1⟩)))))) := rfl

/-- The Unicode connectives are the ASCII ones; `⊤` is true. -/
example : Lemmas.unicode =
    ModuloTheory.Holds registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (start 0 0)
        (.or (.neg (.exT ⟨1⟩ (.and (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))
          .tt)))) := rfl

/-- Term equality is `mEq`; the inner quantifier takes the next free identifier. -/
example : Lemmas.equality =
    ModuloTheory.Holds registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
        (.action (.ProtoAction .Tag [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨1⟩) (.concrete (.const "one")))
          (.exM .msg ⟨2⟩ (.mEq (.metaVar ⟨0⟩) (.func .h [.metaVar ⟨2⟩])))))))) := rfl

/-- `<=>` is both implications; `!KU` is the attacker's construction action, `K` its
knowledge action.  A lemma on `KU` is read and stated as any other, against the full attacker;
the tactics refuse it there (`Tamalean/Test/FullAttacker/Frontend.lean`). -/
example : Lemmas.iff =
    let ku : TraceFormula protocolSig := .exT ⟨1⟩ (.action (.KU (.func .h [.metaVar ⟨0⟩])) ⟨1⟩)
    let k : TraceFormula protocolSig := .exT ⟨1⟩ (.action (.K (.func .h [.metaVar ⟨0⟩])) ⟨1⟩)
    ModuloTheory.Holds registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (start 0 0) (.and (.imp ku k) (.imp k ku))))) := rfl

end SpthyFormulas

/-! A lemma read from the file, proved by `certify` from its statement name: two `Start`
steps with the same nonce are one step, since each consumes the nonce's `Fr` fact. -/

theorem precedence : SpthyFormulas.Lemmas.precedence := by
  certify

/--
info: 'Tamalean.Test.Spthy.SpthyReader.precedence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms precedence

tamarin_theory_file "spthy/nested_comments.spthy"

/-- The outer comment ends at the second `*/`, so `Old` is not a rule of the theory. -/
example : SpthyNested.registry.names.getLast? = some "New" := rfl
example : (SpthyNested.registry.names.filter (· == "Old")).length = 0 := rfl

tamarin_theory_file "spthy/lemma_comments.spthy"

namespace SpthyLemmaComments

/-- The comments, the `"` in them included, are whitespace: the formula is the one without
them. -/
example : Lemmas.once =
    tamarinProperty All n #i #j. Start(n) @ #i & Start(n) @ #j ==> #i = #j := rfl

example : Lemmas.started =
    ModuloTheory.Sat registry.withDestructorConstructions
      (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨0⟩))) := rfl

end SpthyLemmaComments

tamarin_theory_file "spthy/braces.spthy"
tamarin_theory_file "spthy/braces_app.spthy"

/-- `f{t1, t2, t3}u` is `f(<t1, t2, t3>, u)`, in a premise as anywhere. -/
example : SpthyBraces.ReceiveRule.premises =
    [.In (.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩]),
     .In (.func .sign [.func .pair [.concrete (.const "tag"), .func .pair [.metaVar ⟨0⟩,
       .metaVar ⟨2⟩]], .metaVar ⟨3⟩])] := rfl

/-- The brace spelling and the application spelling read to the same rules … -/
example : SpthyBraces.registry.rules.map (fun r => (toString r.rule,
      r.rule.sideConditions.map toString)) =
    SpthyBracesApp.registry.rules.map (fun r => (toString r.rule,
      r.rule.sideConditions.map toString)) := by decide +kernel

/-! … and to the same lemma statements: in either theory, the statement `tamarinProperty`
gives for the formula written with applications. -/

namespace SpthyBraces
example : Lemmas.sent_secret =
    tamarinProperty
      All A c s n e m k #i. Sent(A, c, s, n, e) @ #i & c = senc(m, k)
        ==> not (Ex #j. K(m) @ #j) := rfl
end SpthyBraces

namespace SpthyBracesApp
example : Lemmas.sent_secret =
    tamarinProperty
      All A c s n e m k #i. Sent(A, c, s, n, e) @ #i & c = senc(m, k)
        ==> not (Ex #j. K(m) @ #j) := rfl
end SpthyBracesApp

/-! The path of a file goes into the doc comment of each of its lemmas, escaped like the
formula: this one's directory, `-comment-`, puts both comment delimiters in the path. -/

tamarin_theory_file "spthy/-comment-/delims.spthy"

example : SpthyDelims.Lemmas.once =
    ModuloTheory.Holds SpthyDelims.registry.withDestructorConstructions
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
      (.and (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨0⟩)
        (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨1⟩))
      (.tEq ⟨0⟩ ⟨1⟩))))) := rfl

tamarin_theory_file "spthy/minimal_saved.spthy"

namespace MinimalExample

/-- The saved file spells the signature out, in Tamarin's (alphabetical) order. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["fst", "h", "pair", "sdec", "senc", "snd"] := rfl

/-- The protocol rules are `minimal.spthy`'s, rule by rule: same premises, actions,
conclusions and side conditions. -/
example : (registry.rules.drop 13).map (fun r => (toString r.rule,
      r.rule.sideConditions.map toString)) =
    (Tamalean.Test.Spthy.MinimalExample.registry.rules.drop 13).map (fun r =>
      (toString r.rule, r.rule.sideConditions.map toString)) := by decide +kernel

/-- The printed formulas (Unicode, fully parenthesized) read to the same statements. -/
example : Lemmas.nonce_secrecy =
    tamarinProperty
      All A B s #i. Secret(A, B, s) @ #i
        ==> not (Ex #j. K(s) @ #j) | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := rfl

example : Lemmas.injective_agreement_A =
    tamarinProperty
      All A B t #i. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #i
        ==> ((Ex #j. Running("I", "R", ⟨A, ⟨B, t⟩⟩) @ #j)
              & (All #ii. Commit("I", "R", ⟨A, ⟨B, t⟩⟩) @ #ii ==> #i = #ii))
          | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := rfl

end MinimalExample

/-! ## Rejections -/

/--
error: spthy/err_undeclared.spthy:4:41: tamarin_theory: undeclared function symbol `senc`; declare it with `functions: senc/2` or with the builtin that provides it (Tamarin rejects undeclared symbols)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_undeclared.spthy"

/--
error: spthy/err_restriction.spthy:4:1: tamarin_theory_file: `restriction`: restrictions are not supported: the core has no trace restrictions
-/
#guard_msgs in
tamarin_theory_file "spthy/err_restriction.spthy"

/--
error: spthy/err_last.spthy:4:58: tamarin_theory_file: `last(#i)` is not supported: the core's trace formulas have no last-timepoint atom
-/
#guard_msgs in
tamarin_theory_file "spthy/err_last.spthy"

/--
error: spthy/err_predicate.spthy:4:45: tamarin_theory_file: the predicate `Fresh(…)` is not supported (Tamarin `predicates:`); an action atom is `Fresh(…) @ #i`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_predicate.spthy"

/--
error: spthy/err_nat.spthy:3:37: tamarin_theory_file: the nat sort (`%x`, `builtins: natural-numbers`) is not supported
-/
#guard_msgs in
tamarin_theory_file "spthy/err_nat.spthy"

/--
error: spthy/err_unbound.spthy:4:49: tamarin_theory_file: the variable `m` is not bound by a quantifier
-/
#guard_msgs in
tamarin_theory_file "spthy/err_unbound.spthy"

/--
error: spthy/err_action.spthy:5:50: tamarin_theory_file: the lemma refers to the action `Fresh`, which no rule of the theory has (Tamarin's wellformedness check)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_action.spthy"

/--
error: spthy/err_reducible.spthy:6:57: tamarin_theory_file: the reducible function symbol `verify` in a lemma: Tamarin's wellformedness check allows only irreducible function symbols in formulas
-/
#guard_msgs in
tamarin_theory_file "spthy/err_reducible.spthy"

/--
error: spthy/err_special.spthy:4:14: tamarin_theory: `Out` in a rule's premise; Tamarin allows `Out` only in conclusions (its wellformedness check rejects this)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_special.spthy"

/--
error: spthy/err_brace_arity.spthy:5:38: tamarin_theory: `h` is declared with arity 1 but applied to 2 argument(s)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_brace_arity.spthy"

/--
error: spthy/err_brace_empty.spthy:5:35: tamarin_theory_file: expected a term, found `}`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_brace_empty.spthy"

/--
error: spthy/err_comment_formula.spthy:5:37: tamarin_theory_file: unterminated comment `/* … */`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_comment_formula.spthy"

/--
error: spthy/err_trace_word.spthy:5:16: tamarin_theory_file: expected `exists-trace` written as one word
-/
#guard_msgs in
tamarin_theory_file "spthy/err_trace_word.spthy"

/-! ## Quoted names

A quoted name never contains a prime or a newline, in Tamarin and in the reader: Tamarin's lexer
reads `'…'` as `many1 (noneOf "'\n")`, and the reader scans from the opening prime to the next
prime or newline (`Spthy.lexFrom`), so a prime ends the name, and a newline before the closing
prime is an error.  The trace construction relies on it: it gives the public variables a solved
leaf leaves open the names `A'`, `B'`, … (`SolvedForm.publicName`), which no model or lemma read
from a file mentions.  In `'it's'` the name `'it'` ends at the second prime, and the third opens a name
that no prime closes.  Tamarin 1.10.0 rejects both files below too: at the newline, and at the
`s` after `'it'`. -/

/-- The quoted names the reader's lexer reads from `src`, or its error. -/
def quotedNames (src : String) : String :=
  let cs := src.toList.toArray
  match Frontend.Spthy.lexFrom cs cs.size 0 #[] with
  | .ok toks => toString ((toks.toList.filter (·.kind == .quoted)).map (·.val))
  | .error (i, msg) => s!"error at {i}: {msg}"

/-- info: "[A, B1, A, B]" -/
#guard_msgs in
#eval quotedNames "Got('A', 'B1', 'A''B')"

/-- info: "error at 7: unterminated public name `'…'`" -/
#guard_msgs in
#eval quotedNames "Got('A'')"

/-- info: "error at 4: unterminated public name `'…'`" -/
#guard_msgs in
#eval quotedNames "Got('two\nlines')"

/-- info: "error at 9: unterminated public name `'…'`" -/
#guard_msgs in
#eval quotedNames "Got('it's')"

/--
error: spthy/err_quote_newline.spthy:3:38: tamarin_theory_file: unterminated public name `'…'`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_quote_newline.spthy"

/--
error: spthy/err_quote_prime.spthy:3:43: tamarin_theory_file: unterminated public name `'…'`
-/
#guard_msgs in
tamarin_theory_file "spthy/err_quote_prime.spthy"

/-! The frontend's own syntax (`tamarin_theory … end`) reads a quoted name the same way
(`quotedNameFn`): the name ends at the next prime, and a newline in it is an error.  It also takes
a Lean string for a name (`"A"`), which may have a prime (`"A'"`) or, by an escape, a newline: a
model or a lemma with a prime in such a name is outside the scope of the completeness statements
(`GRuleRegistry.unprimedNamesB`, `Ctx.unprimedNamesB`; `Tamalean/Test/Search/Completeness.lean`
tests a lemma with `"A'"`). -/

/-- The error of the parser on the command `src`, or `ok`. -/
def commandError (src : String) : Lean.Elab.Command.CommandElabM String := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `command src with
  | .ok _ => return "ok"
  | .error e => return e

/-- info: "ok" -/
#guard_msgs in
#eval commandError "tamarin_theory Q\nrule R: [ ] --[ A('x') ]-> [ ]\nend"

/-- info: "<input>:2:22: newline in Tamarin public name" -/
#guard_msgs in
#eval commandError "tamarin_theory Q\nrule R: [ ] --[ A('two\nlines') ]-> [ ]\nend"

/-- info: "<input>:2:22: expected ')'" -/
#guard_msgs in
#eval commandError "tamarin_theory Q\nrule R: [ ] --[ A('it's') ]-> [ ]\nend"

/-- info: "ok" -/
#guard_msgs in
#eval commandError "tamarin_theory Q\nrule R: [ ] --[ A(\"it's\") ]-> [ ]\nend"

/-! ## Models without derived sources

For a registry it derives no default sources for, the frontend registers why as the registry's
`SourcesDiagnostic`, which `certify` adds to a report that stops for want of a source.  The
builtins fixture's `adec(aenc(m, pk(k)), k)` has a key that is not an argument of its carrier, and
the whole theory of a model with ground equations normalizes at their heads.  With
`tamalean.sourcesInfo` set, the frontend also logs the reason (the file is read again in a
namespace of its own). -/

example : SourcesDiagnostic.why (registry := SpthyBuiltins.baseRegistry) =
    "these registry checks fail: every destructor equation's keys are arguments of its carrier" :=
  rfl

example : SourcesDiagnostic.why (registry := ErrReducible.registry) =
    "its ground equations make the carrier normalize at their heads, which the attacker \
      constructs" := rfl

namespace SourcesInfo

/--
info: tamarin_theory: no derived `DefaultSources` for `registry`, since its ground equations make the carrier normalize at their heads, which the attacker constructs. `certify` falls back to the raw sources unless sources are given with `using` or by an instance.
---
error: spthy/err_reducible.spthy:6:57: tamarin_theory_file: the reducible function symbol `verify` in a lemma: Tamarin's wellformedness check allows only irreducible function symbols in formulas
-/
#guard_msgs in
set_option tamalean.sourcesInfo true in
tamarin_theory_file "spthy/err_reducible.spthy"

end SourcesInfo

end Tamalean.Test.Spthy.SpthyReader
