module

public import Tamalean.Core
public import Tamalean.Theories.DHGroup
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Tamalean.Test.Spthy.MinimalSpthy
meta import Tamalean.Core
meta import Tamalean.Theories.DHGroup
meta import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Test.Spthy.MinimalSpthy
import Tamalean.Theories
meta import Tamalean.Theories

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
* `ifdef_after_lemma.spthy` — an `#ifdef … #else … #endif` right after a lemma, its flag not
  defined; `ifdef_after_lemma_defined.spthy` is the same file with `#define` for the flag;
* `annotations.spthy` — Tamarin's fact annotations `[+]` and `[-]`, which order its proof
  search: the reader keeps them as data (`SpthyAnnotations.guidance`), with a warning that no
  ranking here reads them;
* `err_*.spthy` — constructs the core cannot represent, and what Tamarin rejects.  Each error
  names the construct and the file position.  Two of them have a quoted name with a newline and
  with a prime, which no quoted name can contain.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Spthy.SpthyReader

open Tamalean.Core Tamalean.Core.Refutation.Interactive

tamarin_theory_file "spthy/builtins.spthy"

namespace SpthyBuiltins

/-- The builtins' symbols, in the order the `builtins:` line names them, then pairing's. -/
example : protocolSig.funSymbols.map protocolSig.funName =
    ["h", "senc", "sdec", "aenc", "adec", "pk", "sign", "verify", "true", "revealSign",
     "revealVerify", "getMessage", "pair", "fst", "snd"] := rfl

/-- Two ground equations, in the one layer of the model's equations. -/
example : groundRules.rules.map (·.head) = [.verify, .revealVerify] := rfl
example : registry.names.drop 22 = ["Register", "Send", "Receive"] := rfl

/-- `Send`'s `let` block is inlined: `c = aenc(senc(m, ~k), pk(ltkB))` with `m = <'msg', ~n>`. -/
example : SendRule.conclusions =
    [.Out (.func .pair [
      .func .aenc [.func .senc [.func .pair [.const "msg", .metaVar ⟨4⟩],
        .metaVar ⟨5⟩], .func .pk [.metaVar ⟨3⟩]],
      .func .pair [
        .func .sign [.func .h [.func .aenc [.func .senc [.func .pair
          [.const "msg", .metaVar ⟨4⟩], .metaVar ⟨5⟩], .func .pk [.metaVar ⟨3⟩]]],
          .metaVar ⟨1⟩],
        .func .revealSign [.metaVar ⟨5⟩, .metaVar ⟨1⟩]]])] := rfl

example : Lemmas.received_was_sent =
    tamarinProperty
      All A B n #i. Received(A, B, n) @ #i ==> (Ex #j. Sent(A, B, n) @ #j & #j < #i) := rfl

example : Lemmas.sent_is_secret =
    tamarinProperty All A B n #i. Sent(A, B, n) @ #i ==> not (Ex #j. K(n) @ #j) := rfl

example : Lemmas.executable =
    ModuloTheory.Sat registry.textbook
      (.exM .msg ⟨0⟩ (.exM .msg ⟨1⟩ (.exM .msg ⟨2⟩ (.exT ⟨0⟩ (.exT ⟨1⟩
        (.and (.action (.ProtoAction .Sent [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩]) ⟨0⟩)
          (.action (.ProtoAction .Received [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩])
            ⟨1⟩))))))) := rfl

end SpthyBuiltins

tamarin_theory_file "spthy/formulas.spthy" restating_non_redundant [iff]

namespace SpthyFormulas

abbrev start (n i : Nat) : TraceFormula protocolSig :=
  .action (.ProtoAction .Start [.metaVar ⟨n⟩]) ⟨i⟩

/-- `&` and `|` associate to the left and `&` binds tighter; `F` is false; `i < j` is a
timepoint comparison. -/
example : Lemmas.precedence =
    ModuloTheory.Holds registry.textbook
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.allT ⟨1⟩ (.imp
        (.and (.and (start 0 0) (start 0 1)) (start 0 1))
        (.or (.or (.tEq ⟨0⟩ ⟨1⟩) .ff) (.tLt ⟨0⟩ ⟨1⟩)))))) := rfl

/-- The Unicode connectives are the ASCII ones; `⊤` is true. -/
example : Lemmas.unicode =
    ModuloTheory.Holds registry.textbook
      (.allM .msg ⟨0⟩ (.allT ⟨0⟩ (.imp (start 0 0)
        (.or (.neg (.exT ⟨1⟩ (.and (.action (.K (.metaVar ⟨0⟩)) ⟨1⟩) (.tLt ⟨1⟩ ⟨0⟩))))
          .tt)))) := rfl

/-- Term equality is `mEq`; the inner quantifier takes the next free identifier. -/
example : Lemmas.equality =
    ModuloTheory.Holds registry.textbook
      (.allM .msg ⟨0⟩ (.allM .msg ⟨1⟩ (.allT ⟨0⟩ (.imp
        (.action (.ProtoAction .Tag [.metaVar ⟨0⟩, .metaVar ⟨1⟩]) ⟨0⟩)
        (.and (.mEq (.metaVar ⟨1⟩) (.const "one"))
          (.exM .msg ⟨2⟩ (.mEq (.metaVar ⟨0⟩) (.func .h [.metaVar ⟨2⟩])))))))) := rfl

/-- `<=>` is both implications; `!KU` is the attacker's construction action, `K` its
knowledge action.  A lemma on `KU` is stated on the layer the command names: here the model's
non-redundant traces (`restating_non_redundant [iff]`; `Tamalean/Test/Frontend/Restating.lean`).
-/
example : Lemmas.iff =
    let ku : TraceFormula protocolSig := .exT ⟨1⟩ (.action (.KU (.func .h [.metaVar ⟨0⟩])) ⟨1⟩)
    let k : TraceFormula protocolSig := .exT ⟨1⟩ (.action (.K (.func .h [.metaVar ⟨0⟩])) ⟨1⟩)
    ModuloTheory.HoldsNonRedundant registry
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
    ModuloTheory.Sat registry.textbook
      (.exM .msg ⟨0⟩ (.exT ⟨0⟩ (.action (.ProtoAction .Start [.metaVar ⟨0⟩]) ⟨0⟩))) := rfl

end SpthyLemmaComments

tamarin_theory_file "spthy/braces.spthy"
tamarin_theory_file "spthy/braces_app.spthy"

/-- `f{t1, t2, t3}u` is `f(<t1, t2, t3>, u)`, in a premise as anywhere. -/
example : SpthyBraces.ReceiveRule.premises =
    [.In (.func .senc [.metaVar ⟨0⟩, .metaVar ⟨1⟩]),
     .In (.func .sign [.func .pair [.const "tag", .func .pair [.metaVar ⟨0⟩,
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
    ModuloTheory.Holds SpthyDelims.registry.textbook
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

/-! ## The preprocessor

`tamarin-prover` (1.12) reads the rules `Setup` and `Send` and the lemmas `secret` and
`sent_reachable` from `ifdef_after_lemma.spthy`, where the flag `LEAK` is not defined, and
`Setup`, `Send`, `Leak`, `secret` and `leak_reachable` from `ifdef_after_lemma_defined.spthy`,
where it is.  The reader reads the same.  It used to take the directives after a lemma for the
lemma's proof script, and read both branches. -/

tamarin_theory_file "spthy/ifdef_after_lemma.spthy"
tamarin_theory_file "spthy/ifdef_after_lemma_defined.spthy"

example : IfdefAfterLemma.registry.names.filter (["Setup", "Send", "Leak"].contains ·) =
    ["Setup", "Send"] := rfl

example : IfdefAfterLemmaDefined.registry.names.filter (["Setup", "Send", "Leak"].contains ·) =
    ["Setup", "Send", "Leak"] := rfl

/-- The rules and the lemmas the reader reads from the theory `src`, by name, or its error. -/
meta def readNames (src : String) : String :=
  let cs := src.toList.toArray
  match Frontend.Spthy.readTheory cs with
  | .ok thy =>
      let rules := thy.items.filterMap fun i =>
        if i.getKind == ``Frontend.itemRule then some i[0][1].getId.toString else none
      s!"rules {rules.toList}, lemmas {(thy.lemmas.map (·.name)).toList}"
  | .error (i, msg) => s!"error at {Frontend.Spthy.showPos cs i}: {msg}"

/-- info: Tamalean.Test.Spthy.SpthyReader.IfdefAfterLemma.Lemmas.sent_reachable : Prop -/
#guard_msgs in
#check IfdefAfterLemma.Lemmas.sent_reachable

/-- error: Unknown identifier `IfdefAfterLemma.Lemmas.leak_reachable` -/
#guard_msgs in
#check IfdefAfterLemma.Lemmas.leak_reachable

/-- error: Unknown identifier `IfdefAfterLemmaDefined.Lemmas.sent_reachable` -/
#guard_msgs in
#check IfdefAfterLemmaDefined.Lemmas.sent_reachable

/--
info: Tamalean.Test.Spthy.SpthyReader.IfdefAfterLemmaDefined.Lemmas.leak_reachable : Prop
-/
#guard_msgs in
#check IfdefAfterLemmaDefined.Lemmas.leak_reachable

/-! The same after a proof script, as `tamarin-prover` saves a file, and with the `#else` part
skipped. -/

/-- info: "rules [A, B], lemmas [l, m]" -/
#guard_msgs in
#eval readNames "theory T begin\nrule A: [ ] --[ A() ]-> [ ]\n\
  lemma l: \"All #i. A() @ #i ==> F\"\nsimplify\nby contradiction\n\
  #define X\n#ifdef X\nrule B: [ ] --> [ ]\nlemma m: \"T\"\n#else\nrule C: [ ] --> [ ]\n#endif\n\
  end"

/-! Flag formulas: `not`, `&`, `|`, their Unicode spellings, and parentheses (which
`tamarin-prover` 1.12 rejects and its development version reads).  An `#ifdef` inside a branch
that is read is read in turn. -/

/-- info: "rules [R1, R3, R4, R6], lemmas []" -/
#guard_msgs in
#eval readNames "theory T begin\n#define B\n\
  #ifdef not A & (B | C)\nrule R1: [ ] --> [ ]\n#endif\n\
  #ifdef ¬B ∨ A\nrule R2: [ ] --> [ ]\n#else\nrule R3: [ ] --> [ ]\n#endif\n\
  #ifdef B\nrule R4: [ ] --> [ ]\n#ifdef A\nrule R5: [ ] --> [ ]\n#endif\nrule R6: [ ] --> [ ]\n\
  #endif\nend"

/-! Tamarin skips characters: in a branch it skips, the first `#` followed by `else` or `endif`
ends it, white space between them allowed.  So in a skipped branch, a nested `#ifdef`'s
`#endif` ends the outer one, whose own `#endif` is then left over: Tamarin 1.12 rejects the
second file below, as the reader does. -/

/-- info: "rules [R2], lemmas []" -/
#guard_msgs in
#eval readNames "theory T begin\n#ifdef A\nrule R1: [ ] --> [ ]\n#   else\nrule R2: [ ] --> [ ]\n\
  #endif\nend"

/-- info: "error at 6:1: `#endif` without `#ifdef`" -/
#guard_msgs in
#eval readNames "theory T begin\n#ifdef A\n#ifdef B\nrule R1: [ ] --> [ ]\n#endif\n#endif\nend"

/-! The reader rejects what Tamarin reads in a way it does not follow: a skipped branch that a
`#endif` inside a comment ends (Tamarin then reads on from inside the comment), a directive's
name run together with a flag (Tamarin reads `#ifdefA` as `#ifdef A`), a flag starting with
`not` (Tamarin reads `notA` as `not A`), and `#include`. -/

/-- info: "error at 4:7: Tamarin's preprocessor stops skipping at this `#`, which is inside a comment, a string or a text block, and reads on from there: not supported" -/
#guard_msgs in
#eval readNames "theory T begin\n#ifdef A\nrule R1: [ ] --> [ ]\n// no #endif here\n#endif\nend"

/-- info: "error at 2:2: Tamarin's preprocessor reads `#ifdefA` as `#ifdef A`: not supported" -/
#guard_msgs in
#eval readNames "theory T begin\n#ifdefA\nrule R1: [ ] --> [ ]\n#endif\nend"

/-- info: "error at 2:8: Tamarin reads the flag `notA` as `not A`: not supported" -/
#guard_msgs in
#eval readNames "theory T begin\n#ifdef notA\nrule R1: [ ] --> [ ]\n#endif\nend"

/-- info: "error at 3:1: `#include` is not supported: the reader reads a single file" -/
#guard_msgs in
#eval readNames "theory T begin\nlemma l: \"T\"\n#include \"more.splib\"\nend"

/-! ## Rejections -/

/--
error: spthy/err_undeclared.spthy:4:41: tamarin_theory: undeclared function symbol `senc`; declare it with `functions: senc/2` or with the builtin that provides it (Tamarin rejects undeclared symbols)
-/
#guard_msgs in
tamarin_theory_file "spthy/err_undeclared.spthy"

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
meta def quotedNames (src : String) : String :=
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
meta def commandError (src : String) : Lean.Elab.Command.CommandElabM String := do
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

/-! ## Fact annotations -/

/--
warning: spthy/annotations.spthy:9:27: tamarin_theory_file: the fact annotations `[+]` and `[-]` (2 in the file) are kept as data (`SpthyAnnotations.guidance`), and no ranking here reads them, `tamarinSmart` included: they order Tamarin's proof search, so a search on this model is not at equal guidance with Tamarin's
-/
#guard_msgs in
tamarin_theory_file "spthy/annotations.spthy"

/-- The annotated facts are read as they are. -/
example : SpthyAnnotations.StartRule.conclusions.length = 2 := rfl

/-- The marks, kept as data: the rule, where in it, the fact's position there, and the mark. -/
example : SpthyAnnotations.guidance.marks =
    [{ place := .conclusion, owner := "Start", index := 0, fact := "Key", first := true },
     { place := .premise, owner := "Use", index := 0, fact := "Key", first := false }] := rfl

end Tamalean.Test.Spthy.SpthyReader
