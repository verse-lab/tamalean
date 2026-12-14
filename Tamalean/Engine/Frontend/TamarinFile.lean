module

public import Tamalean.Engine.Frontend.TamarinFrontend
public import Tamalean.Engine.Frontend.Guidance
public import Tamalean.Engine.Search.Guarded
public import Tamalean.Engine.Tactics.Timing
public meta import Tamalean.Engine.Frontend.TamarinFrontend
public meta import Tamalean.Engine.Frontend.Guidance
public meta import Tamalean.Engine.Search.Guarded
public meta import Tamalean.Engine.Tactics.Timing

/-!
# Reading a Tamarin `.spthy` file: `tamarin_theory_file`

`tamarin_theory_file "path/to/model.spthy"` reads a Tamarin theory file, so that the Lean
model *is* the file.  The path is relative to the directory of the Lean file containing the
command.  The command emits everything `tamarin_theory NAME … end` emits for the same theory
(the file's `theory NAME`), through the same elaborator (`Tamalean.Core.Frontend.elabTheory`),
and in addition one Lean statement per lemma, in `namespace NAME.Lemmas`:

* an all-traces lemma `lemma l: "φ"` becomes
  `abbrev l : Prop := ModuloTheory.Holds registry.textbook φ'`, the shape
  `tamarinProperty` produces, so a proof reads `theorem l : NAME.Lemmas.l := by certify`;
* an exists-trace lemma `lemma l: exists-trace "φ"` becomes
  `ModuloTheory.Sat registry.textbook φ'`.  One read under a restriction that
  mentions `KU` is an error: Tamarin evaluates `KU` over its normal dependency graphs only, and
  this statement is over every trace, so a trace that is not normal could witness it;
* a lemma that mentions `KU` or `KD` is an error, unless a clause of the command names it and
  so the layer it is stated on (see "Lemmas on `KU` and `KD`" below).

A name of the file that is a Lean keyword is that name in Lean too (the generated commands quote
every name, `ctorId`): a lemma `at` is `NAME.Lemmas.«at»`.  So is a name that starts with a
digit, which Tamarin allows (`identAt`): the namespace of `theory 5G_AKA` is `«5G_AKA»`, its
lemma `5G_l` is `«5G_AKA».Lemmas.«5G_l»`, and its rule `5G_R` is `«5G_AKA».«5G_R»`.

In a theory with restrictions, the lemmas are stated over the traces they admit, as in Tamarin:
`ModuloTheory.HoldsUnder registry.textbook restrictions φ'` and
`ModuloTheory.SatUnder …` (`Tamalean/Core/NonRedundant/Restrictions.lean`), where
`NAME.restrictions` lists the restrictions, each a definition `NAME.Restrictions.r`.  Every
restriction applies to every lemma, wherever it is in the file.  The tactics prove such a lemma as
the lemma of one formula, the restrictions' conjunction implying `φ'` (or conjoined with it).

**Reused lemmas.**  Tamarin reuses an all-traces lemma with the attribute `reuse` in the proofs
of the lemmas after it (`gatherReusableLemmas`, `lib/theory/src/CloseRule.hs:213-222`).  For
each lemma `l` the reader emits `NAME.Lemmas.l.reused`, the list of the statements Tamarin reuses
in the proof of `l`: those of the all-traces `[reuse]` lemmas before `l`, `[]` where there are
none.  As in Tamarin, `hide_lemma=l` on a lemma leaves `l` out of its list (`hide_lemma=ALL`
every lemma), and the list of a `[sources]` lemma has only the `[sources]` lemmas among them
(`lemmaSourceKind lem <= kind`).  A proof reuses exactly the lemmas of its `with` clause, and
`certify with NAME.Lemmas.l.reused` (or `certify_all_traces`, and their `by_induction` forms) is
Tamarin's choice for `l`: each statement is taken with the theorem that proves it, and one no
theorem proves yet is an error.  Without a `with` clause no `[reuse]` lemma is reused.  A lemma
proved against the textbook attacker is seeded (`ReusableLemma.ofTextbook`); in a theory with
restrictions, one proved under them is added to the goal's restrictions, which contain its own
(`ReusableLemma.ofTextbookUnder`, `Tamalean/Core/NonRedundant/RestrictedReuse.lean`).

Both are **against the textbook attacker**, the attacker of the message deduction rules of
Tamarin's publications, which applies every function symbol, destructors included
(`registry.textbook`: the registry's protocol rules after the textbook attacker's rules,
`Tamalean/Core/Textbook/Registry.lean`), and modulo the theory's equations.  The tactics search
and check against the registry's split attacker, over normal forms, and take a lemma there
through the bridge (`TextbookAttacker.holds_iff`), which applies to a formula whose value a stuck
term cannot change (`TraceFormula.stuckInvariantB`).  Of its conditions, the checks below leave
one open: an action must guard each of its time points.  A lemma against the textbook attacker
mentions the attacker through `K` only; one on `KU` or `KD` is stated on another layer (below).
An exists-trace lemma, and the negation of a lemma, are proved by a trace of the registry's
split attacker, which the bridge one way (`TextbookAttacker.sat_of_sat`,
`TextbookAttacker.not_holds_of_not_holds`) takes to one of the textbook attacker.

## Lemmas on `KU` and `KD`

`KU` and `KD` are the attacker's knowledge as Tamarin's solver splits it.  Tamarin evaluates a
lemma on them over its normal dependency graphs, and such lemmas are typical of `[sources]`
lemmas.  The textbook attacker has no `KU` or `KD` (its one knowledge fact is `K`), so the reader
states no lemma on `KU` or `KD` against it.  Such a
lemma is an error on the command, which lists each with its position in the file, unless one of
the command's two clauses names it, and so the layer it is stated on:

    tamarin_theory_file "dh.spthy" restating_non_redundant [types]

* `restating_non_redundant [l, …]` states each `l` over the model's non-redundant traces, its
  built-in criteria, Tamarin's reading of `KU`: `ModuloTheory.HoldsNonRedundant registry φ'`, or
  `ModuloTheory.SatNonRedundant registry φ'` for an exists-trace lemma;
* `restating [l, …]` states each `l` over every trace of the registry's attacker, redundant ones
  included: `ModuloTheory.Holds registry φ'`, or `ModuloTheory.Sat registry φ'`.

In a theory with restrictions, they are the `Under` forms (`HoldsNonRedundantUnder registry
restrictions φ'`, `HoldsUnder`, and the exists-trace ones).  Each clause is optional and comes at
most once, in either order.  The error suggests two rewrites of the command, a click each, that
name every lemma it lists in one clause: `restating_non_redundant` first, then `restating`,
extending a clause the command has.  A name that is no lemma of the file, whose lemma mentions
neither `KU` nor `KD`, or that the clauses name twice, is an error, so that the lists cannot go
stale.  The documentation of a restated statement says its layer and why it is restated.

In a restated lemma, `KD(t) @ #i` is read as `F`, with an info message: no rule logs the action
`KD`, as in Tamarin.  A restated lemma is reused through a `with` clause of reusable lemmas only:
it is stated over another registry than the lemmas against the textbook attacker, so it is in no
`NAME.Lemmas.l.reused` list and has none.  An exists-trace one may be read under a restriction on
`KU`, since its layer is explicit.  A restriction is read as written, one on `KU` included; one
on `KD` is read with `F` in place of its atoms, as for any action no rule has (below).

`φ'` is the formula as a `TraceFormula`, numbered as `tamarinProperty` numbers it: the binders
of a quantifier block take the next free message and timepoint identifiers (counted separately,
from `0`, and inherited by the subformulas below the block); action atoms are
`TraceFormula.action`, `#i < #j` is `tLt`, `#i = #j` is `tEq`, `t = u` is `mEq`.  For a lemma the
`tamarinProperty` grammar can state, the two statements are logically equivalent, but they need
not be the same term: the reader nests `&` and `|` to the left, as Tamarin does, and keeps the
binders of a block in their order, while `tamarinProperty` nests them to the right and binds the
message variables of its prefix before its timepoints.

## What is read

The file is read with Tamarin's own lexical conventions: `//` and `/* … */` comments (block
comments nest, as in Tamarin) between any two tokens, inside a lemma's formula too, where a
`"` in a comment does not end the formula; `'…'` public names (the blanks after the opening quote
are skipped, as Tamarin's quote is a lexeme, so `' a'` is `'a'`; `''` is an error), `~x` fresh and
`$x` public
variables, indexed variables `x.1` (Tamarin's `indexedIdentifier`: the variable `x` with index
`1`, another variable than `x`; the index is `0` by default, so `x.0` is `x`, and white space may
stand around the `.`), `<a, b, c>` tuples, the brace form `f{t⃗}u` of a binary
symbol (`f(<t⃗>, u)`, or `f(t, u)` for one element, with `u` a term without infix operators:
`senc{m}k ^ x` is `senc(m, k) ^ x`), the rule arrows `-->` and `--[ … ]->`, `let … in`
blocks (applied as Tamarin applies them: a binding sees only the bindings before it,
`Tamalean.Core.Frontend.LetMap`), special fact names in any capitalization (`OUT(t)` is
`Out(t)`, `Ku(t) @ #i` is `KU(t) @ #i`), and `XOR` or `⊕` for xor.  It reads Tamalean's own
builtin `diffie-hellman-additive` as `tamarin_theory` does, with `add(…)`, `neg(…)` and
`gmult(…)` for the sum and the inverse of exponents and the product of group elements (the
reader has no `-` and no `·`, and `+` stays multiset union); Tamarin does not load such a file.
The accepted items are `builtins:`, `functions:`, `equations:`, `rule` (also `rule (modulo E)`,
as `tamarin-prover` saves a protocol rule), `lemma`, `restriction` and `axiom` (Tamarin's
retired spelling of `restriction`, with an info message, as Tamarin warns), and
`section{* … *}` / `text{* … *}` blocks, which are documentation.  An embedded restriction
`_restrict(φ)` among a rule's actions is desugared as Tamarin desugars it (see "Embedded
restrictions" below).
Tamarin's preprocessor is read as Tamarin reads it, between items and after a lemma's proof
script: `#ifdef` (with `not`, `&`, `|` and parentheses over flags), `#else`, `#endif` and
`#define`, with the flags of no `-D` option (see "The preprocessor" below).
What has no meaning for the model is accepted and skipped: the proof script after a lemma (in
the files `tamarin-prover` saves), the fact annotation `[no_precomp]`, and the rule attributes
`color`/`colour` and `no_derivcheck`; `reuse`, `sources` and `hide_lemma=…` decide which lemmas a
proof reuses (see "Reused lemmas" below), and `use_induction` is kept for `certify_theory`.
The guidance a model gives Tamarin's proof search is read as Tamarin reads it and kept as data, in
`NAME.guidance` (`Spthy.Guidance`, `Tamalean/Engine/Frontend/Guidance.lean`): the `heuristic:`
line, the `tactic:` blocks, a lemma's `heuristic=…` and the fact marks `[+]` and `[-]`, each with
the rule or lemma it is in.  No ranking here reads it, `tamarinSmart` included, so an info message
(a warning for the marks) says that a search on the model is not at equal guidance with Tamarin's.
An unknown ranking letter is an error, as in Tamarin.

Lemma formulas follow Tamarin's formula parser: `All`/`∀`, `Ex`/`∃` (a block of binders `x`
and `#i` ending in `.`, extending as far right as possible), `not`/`¬` on an atom, a
quantified formula or a parenthesized one, `&`/`∧` and `|`/`∨` (left-associative, `&`
tighter), `==>`/`⇒` (right-associative), `<=>`/`⇔` (read as the conjunction of both
implications), `T`/`⊤`, `F`/`⊥`, and the atoms `F(t⃗) @ #i` (also `@ i`), `#i < #j`
(also `i < j`), `#i = #j`, `t = u`.  `K(t) @ #i` is the attacker's knowledge action
(`GAction.K`), `KU(t) @ #i` (or `!KU`) its construction action, and `KD(t) @ #i` its
deconstruction fact (`KU` and `KD` in any capitalization, as in Tamarin; see "Lemmas on `KU` and
`KD`" above); every other action must be one some rule of the theory has, with the same arity.
`Fresh(n)` is no exception: as in Tamarin, it is the theory's own protocol action (as in
`minimal.spthy`, whose `I_1_send` logs it), and an error if no rule has it.  The built-in action
`GAction.Fresh` that the attacker's `fr` rule logs, where Tamarin's Fresh rule logs none, has no
spelling in a `.spthy` file.

Several of the lemma checks of Tamarin's wellformedness check are errors here: a variable no
quantifier binds, a quantifier over fresh (`~x`) or public (`$x`) names, an action no rule has,
an action or a function symbol applied to another number of arguments than its arity, a
reducible function symbol in a term (the head of an equation: a destructor such as `sdec` or
`fst`, or a ground equation's head such as `verify`), and a formula that is not guarded
(`formulaToGuarded`: every variable a quantifier binds, in the consequent and in nested
quantifiers too, must occur in an action among the conjuncts of an `Ex`'s body or of an `All`'s
antecedent, or be fixed by an equality among them whose other side is guarded, as Tamarin
requires; `All s #i. Sec(s) @ i ==> Ex #k. i < k` is not guarded).  A lemma on `KU` or `KD`
that no clause of the command names is an error too, and so is an exists-trace lemma no clause
names read under a restriction that mentions `KU` (see above).  A
restriction gets the same checks, but for an action no rule has, which no trace has: its atoms are
read as `F`, with an info message (Tamarin accepts it, with at most a warning).

The rule checks are those of `tamarin_theory` (`Tamalean.Core.Frontend.elabTheory`), and its
warnings, as Tamarin's wellformedness check gives them (an `Fr` premise whose term is no variable;
a variable of a rule's actions or conclusions that no premise binds, a public one excepted), are
reported with the file's line and column.

## What is not read

A construct the core cannot represent is an error naming it, never skipped: the diff-mode
restriction attributes `[left]`, `[right]`, `[both]`, `last(#i)`, predicates (`predicates:` and predicate atoms), the
subterm relation (`<<`, `⊏`), macros, the nat sort (`%x`, `natural-numbers`), fresh constants
(`~'n'`), private and destructor function attributes, a sort marker on a variable of an equation
(`f(g($x, y)) = y`, which Tamarin applies only where `x` is a public name, while Tamalean's
equations carry no sorts), user-defined intruder rules (a top-level `rule (modulo AC)`, which
Tamarin reads as one), a rule's `variants`, a variable index in hexadecimal or octal, the
builtins the frontend lacks, `options:`, `export`, processes
(`process:`, top-level `let`), equivalence lemmas and `#include`.  Errors are reported as
`path:line:column: message`, with the line and column of the `.spthy` file.

Lake does not see a file a command reads.  The library whose modules read `.spthy` files
declares them as its inputs in `lakefile.toml` (an `[[input_file]]` or `[[input_dir]]` target
listed in the library's `needs`), so that a change to one rebuilds that library's modules;
`Tamalean.Test` does this for `minimal.spthy` and its test fixtures.  A module that reads a
`.spthy` file from a library without such a declaration is not rebuilt when the file changes.
-/

public meta section

open Tamalean.Spec

namespace Tamalean.Core.Frontend.Spthy

open Lean Lean.Elab Lean.Elab.Command Tamalean.Core.Frontend

/-! ## Tokens -/

/-- The kinds of token of Tamarin's concrete syntax. -/
inductive TokKind where
  | ident | quoted | str | num | sym | text | eof
  /-- an item of the guidance a model gives Tamarin's search, read whole (`scanGuidance`): `val`
  is `heuristic:`, `heuristic=` (a lemma's attribute) or `tactic:` -/
  | guidance
  deriving BEq, Inhabited, Repr

/-- A token, with the character offsets in the file where it starts and stops.  For a
string, the offsets are those of its contents (the quotes excluded). -/
structure Token where
  kind : TokKind
  val : String
  pos : Nat
  stop : Nat
  deriving Inhabited

/-- A read error: the character offset where it arose, and the message. -/
abbrev ReadError := Nat × String

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdRest (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The symbols of more than one character, longest first.  `<<` is not among them, so that
a nested tuple `<<a, b>, c>` lexes as two `<`. -/
def multiSyms : List String := ["==>", "<=>", "-->", "--[", "]->", "++"]

/-- `cs` spells `s` at offset `i`. -/
def spellsAt (cs : Array Char) (i : Nat) (s : String) : Bool :=
  (s.toList.zipIdx.all fun (c, k) => cs[i + k]? == some c)

/-- The first offset at or after `i` (and before `stop`) whose character fails `p`. -/
partial def scanWhile (cs : Array Char) (stop : Nat) (p : Char → Bool) (i : Nat) : Nat :=
  if i < stop && p cs[i]! then scanWhile cs stop p (i + 1) else i

/-- The offset just after the `*/` that closes a comment, scanning from `i` inside `depth`
open comments: block comments nest, as in Tamarin (`/* … /* … */ … */` is one comment). -/
partial def skipComment (cs : Array Char) (stop depth i : Nat) : Option Nat :=
  if i ≥ stop then none
  else if spellsAt cs i "*/" then
    if depth ≤ 1 then some (i + 2) else skipComment cs stop (depth - 1) (i + 2)
  else if spellsAt cs i "/*" then skipComment cs stop (depth + 1) (i + 2)
  else skipComment cs stop depth (i + 1)

/-- The offset just after the first occurrence of `s` at or after `i`, if any. -/
partial def scanPast (cs : Array Char) (stop : Nat) (s : String) (i : Nat) : Option Nat :=
  if i ≥ stop then none
  else if spellsAt cs i s then some (i + s.length)
  else scanPast cs stop s (i + 1)

/-- The offset of the `"` that closes a string, scanning from `i` inside it.  A string holds
a lemma's formula, which Tamarin reads token by token, so comments and public names inside it
are skipped whole: a `"` in them does not close the string (as in `/* "not clean" */`).  An
error names the comment that does not end. -/
partial def scanString (cs : Array Char) (stop i : Nat) : Except ReadError (Option Nat) :=
  if i ≥ stop then .ok none
  else if cs[i]! == '"' then .ok (some i)
  else if spellsAt cs i "//" then scanString cs stop (scanWhile cs stop (· != '\n') i)
  else if spellsAt cs i "/*" then
    match skipComment cs stop 1 (i + 2) with
    | some j => scanString cs stop j
    | none => .error (i, "unterminated comment `/* … */`")
  else if cs[i]! == '\'' then
    scanString cs stop (scanWhile cs stop (fun d => d != '\'' && d != '\n') (i + 1) + 1)
  else scanString cs stop (i + 1)

def mkTok (cs : Array Char) (kind : TokKind) (i j : Nat) : Token :=
  { kind, val := String.ofList (cs.extract i j).toList, pos := i, stop := j }

/-- The first offset at or after `i` (and before `stop`) that starts neither white space nor a
comment, as Tamarin's lexemes skip them: `//` comments and nested `/* … */` comments.  At a block
comment that does not end, that comment's offset (the lexer reports it). -/
partial def blanksEnd (cs : Array Char) (stop i : Nat) : Nat :=
  if i ≥ stop then i
  else if cs[i]!.isWhitespace then blanksEnd cs stop (i + 1)
  else if spellsAt cs i "//" then blanksEnd cs stop (scanWhile cs stop (· != '\n') i)
  else if spellsAt cs i "/*" then
    match skipComment cs stop 1 (i + 2) with
    | some j => blanksEnd cs stop j
    | none => i
  else i

/-- **Tamarin's variable index after an identifier** that ends at offset `j`: `.` and a natural
number, the index, and the offset after it.  Tamarin reads an identifier, then optionally `.` and
a natural number (`indexedIdentifier`, `lib/theory/src/Theory/Text/Parser/Token.hs:403–406`), each
a lexeme, so white space and comments may stand around the `.`; the number is read in decimal,
leading zeros included (`x.01` is `x.1`).  A hexadecimal or octal index (`x.0x1`, `x.0o1`), which
Tamarin's `natural` also reads, is an error. -/
def indexAfter (cs : Array Char) (stop j : Nat) : Except ReadError (Option (Nat × Nat)) :=
  let d := blanksEnd cs stop j
  if d < stop && cs[d]! == '.' then
    let k := blanksEnd cs stop (d + 1)
    if k < stop && cs[k]!.isDigit then
      let e := scanWhile cs stop Char.isDigit k
      let digits := String.ofList (cs.extract k e).toList
      if digits == "0" && e < stop && "xXoO".contains cs[e]! then
        .error (k, "a variable index in hexadecimal or octal (`x.0x1`, `x.0o1`) is not supported")
      else .ok (some (digits.toNat!, e))
    else .ok none
  else .ok none

/-- **An identifier starts at offset `i`**: at a letter or `_`, or at digits followed by a letter
or `_`.  Tamarin's identifiers start with a letter or a digit (`identStart = alphaNum`,
`lib/theory/src/Theory/Text/Parser/Token.hs:224`), so `5G_AV` is one.  Tamarin has no number
token: it reads digits only where a number stands (an arity `f/2`, an index `x.1`), and its `1`
(`reserved "1"`, the unit of Diffie–Hellman) stops at an identifier boundary, so `1x` is the
identifier `1x`.  Digits alone stay a number here, as before; Tamarin reads them as an
identifier where one stands (`rule 5:`, `~5`). -/
def identAt (cs : Array Char) (stop i : Nat) : Bool :=
  isIdStart cs[i]! || (cs[i]!.isDigit &&
    let j := scanWhile cs stop Char.isDigit i
    j < stop && isIdRest cs[j]!)

/-! ### The guidance a model gives Tamarin's search

Tamarin reads a `heuristic:` line, a lemma's attribute `heuristic=…` and a `tactic:` block
character by character (`heuristic` and `goalRanking`,
`lib/theory/src/Theory/Text/Parser/Signature.hs`; `tactic`,
`lib/theory/src/Theory/Text/Parser/Tactics.hs`): rankings are separated by spaces only, an
oracle's path and a tactic's name stay on the line of their ranking, and the strings a tactic's
tests take are raw, their characters up to the next `"`, with no comment or public name inside.
So the lexer reads such an item whole, as one token of kind `guidance` (`guidanceAt?`), and the
parser reads its parts from the characters again (`scanRankings`, `scanTactic`). -/

/-- The letters of Tamarin's built-in rankings (`goalRankingIdentifiers`,
`lib/theory/src/Theory/Constraint/System.hs`); `o` and `O` are its oracles. -/
def rankingLetters : List Char := ['s', 'S', 'p', 'P', 'c', 'C', 'i', 'I']

/-- The offset after the spaces from `i` on: only `' '`, as Tamarin's `skipMany (char ' ')`. -/
def skipSpaces (cs : Array Char) (i : Nat) : Nat := scanWhile cs cs.size (· == ' ') i

/-- Tamarin's white space from `i` on, comments included, over the whole file. -/
def blanks (cs : Array Char) (i : Nat) : Nat := blanksEnd cs cs.size i

/-- The characters of `cs` from `i` to `j` (exclusive). -/
def sliceOf (cs : Array Char) (i j : Nat) : String := String.ofList (cs.extract i j).toList

/-- `j`, moved back over the white space before it, down to `i`. -/
partial def trimBack (cs : Array Char) (i j : Nat) : Nat :=
  if j > i && cs[j - 1]!.isWhitespace then trimBack cs i (j - 1) else j

/-- **The rankings from offset `i` on**, one or more, as Tamarin's `many1 goalRanking` reads them:
`o` or `O`, an oracle, with its path `"…"` if one follows on the same line; `{name}`, a tactic of
the model; a run of letters, each a ranking (an `o` among them an oracle with no path); each
followed by spaces.  The rankings, and the offset after the last one's spaces. -/
partial def scanRankings (cs : Array Char) (i : Nat) (acc : Array Ranking := #[]) :
    Except ReadError (Array Ranking × Nat) :=
  let expected := "a ranking of Tamarin's proof search: `s`, `S`, `o`, `O`, `p`, `P`, `c`, `C`, \
    `i`, `I`, or a tactic `{name}`"
  if i < cs.size && (cs[i]! == 'o' || cs[i]! == 'O') then
    let smart := cs[i]! == 'O'
    let j := skipSpaces cs (i + 1)
    if j < cs.size && cs[j]! == '"' then
      let k := scanWhile cs cs.size (fun d => d != '"' && d != '\n' && d != '\r') (j + 1)
      if k < cs.size && cs[k]! == '"' && k > j + 1 then
        scanRankings cs (skipSpaces cs (k + 1))
          (acc.push (.oracle smart (some (sliceOf cs (j + 1) k))))
      else .error (j, "an oracle's path is a non-empty `\"…\"` on the line of its ranking")
    else scanRankings cs j (acc.push (.oracle smart none))
  else if i < cs.size && cs[i]! == '{' then
    let j := skipSpaces cs (i + 1)
    let k := scanWhile cs cs.size (fun d => !"\"\n\r{}".contains d) j
    if k < cs.size && cs[k]! == '}' && k > j then
      scanRankings cs (skipSpaces cs (k + 1)) (acc.push (.tactic (sliceOf cs j (trimBack cs j k))))
    else .error (i, "a tactic in a ranking is `{name}`, its name on the line of the ranking")
  else if i < cs.size && cs[i]!.isAlpha then
    let j := scanWhile cs cs.size Char.isAlpha i
    let run := (cs.extract i j).toList
    match run.zipIdx.find? (fun (c, _) => !(c == 'o' || c == 'O' || rankingLetters.contains c)) with
    | some (c, k) => .error (i + k, s!"unknown ranking `{c}`: expected {expected}")
    | none =>
        let rs := run.map fun c =>
          if c == 'o' || c == 'O' then Ranking.oracle (c == 'O') none else .builtin c
        scanRankings cs (skipSpaces cs j) (acc ++ rs.toArray)
  else if acc.isEmpty then .error (i, s!"expected {expected}")
  else .ok (acc, i)

/-- The end of an identifier at offset `i`, as Tamarin reads one (a letter or digit, then letters,
digits and `_`); `i` where none starts there. -/
def identEndAt (cs : Array Char) (i : Nat) : Nat :=
  if i < cs.size && cs[i]!.isAlphanum then scanWhile cs cs.size isIdRest (i + 1) else i

/-- The word `w` at offset `i`, a whole identifier. -/
def wordAt (cs : Array Char) (i : Nat) (w : String) : Bool :=
  spellsAt cs i w && !(i + w.length < cs.size && isIdRest cs[i + w.length]!)

/-- **A test of a tactic** after offset `i`: `not` or `¬` at most once, a function's name and one
or more strings `"…"`, each raw up to the next `"` (`negation`, `function`, `functionValue`).  The
offset after its last string; `none` where no test starts there. -/
def scanTest (cs : Array Char) (i : Nat) : Except ReadError (Option Nat) := do
  let i := blanks cs i
  let (j, neg) :=
    if wordAt cs i "not" then (blanks cs (i + 3), true)
    else if i < cs.size && cs[i]! == '¬' then (blanks cs (i + 1), true)
    else (i, false)
  let e := identEndAt cs j
  let q := blanks cs e
  unless e > j && q < cs.size && cs[q]! == '"' do
    if neg then throw (j, "expected a test after `not`: a function and its strings, as \
      `regex \"…\"`")
    return none
  let mut k := q
  let mut stop := q
  while k < cs.size && cs[k]! == '"' do
    let close := scanWhile cs cs.size (· != '"') (k + 1)
    unless close < cs.size do throw (k, "unterminated string `\"…\"` of a tactic's test")
    stop := close + 1
    k := blanks cs stop
  return some stop

/-- **A disjunction of a tactic's tests** after offset `i` (`disjuncts`): conjunctions (`&`, `∧`)
of tests, joined by `|` or `∨`.  The offset after it; `none` where no test starts there. -/
def scanDisjunct (cs : Array Char) (i : Nat) : Except ReadError (Option Nat) := do
  let some e ← scanTest cs i | return none
  let mut stop := e
  repeat
    let k := blanks cs stop
    if k < cs.size && "&∧|∨".contains cs[k]! then
      match ← scanTest cs (k + 1) with
      | some e' => stop := e'
      | none => throw (k, "expected a test after the connective: a function and its strings, as \
          `regex \"…\"`")
    else break
  return some stop

/-- **A `prio:` or `deprio:` clause** (`kw`) after offset `i`, if one starts there (`prio`,
`deprio`): its ranking function `{name}`, if any, and its disjunctions as written; the offset after
it. -/
def scanClause (cs : Array Char) (i : Nat) (kw : String) :
    Except ReadError (Option (TacticClause × Nat)) := do
  let i := blanks cs i
  unless wordAt cs i kw do return none
  let c := blanks cs (i + kw.length)
  unless c < cs.size && cs[c]! == ':' do return none
  let mut k := blanks cs (c + 1)
  let mut ranking := none
  if k < cs.size && cs[k]! == '{' then
    let n := blanks cs (k + 1)
    let e := identEndAt cs n
    let close := blanks cs e
    unless e > n && close < cs.size && cs[close]! == '}' do
      throw (k, s!"a ranking function after `{kw}:` is `\{name}`")
    ranking := some (sliceOf cs n e)
    k := close + 1
  let mut tests : Array String := #[]
  let mut stop := k
  repeat
    let start := blanks cs stop
    match ← scanDisjunct cs start with
    | some e =>
        tests := tests.push (sliceOf cs start e)
        stop := e
    | none => break
  if tests.isEmpty then
    throw (blanks cs k, s!"expected a test after `{kw}:`: a function and its strings, as \
      `regex \"…\"`")
  return some ({ ranking, tests := tests.toList }, stop)

/-- **A `tactic:` block** at offset `i`, its keyword: `tactic: name`, an optional `presort:`
ranking, then its `prio:` clauses and its `deprio:` clauses, in that order (`tactic`).  The block,
and the offset after it. -/
def scanTactic (cs : Array Char) (i : Nat) : Except ReadError (TacticBlock × Nat) := do
  let c := blanks cs (i + "tactic".length)
  let n := blanks cs (c + 1)
  let e := identEndAt cs n
  if e == n then throw (n, "expected the tactic's name after `tactic:`")
  let mut stop := e
  let mut presort := none
  let p := blanks cs stop
  if wordAt cs p "presort" then
    let c' := blanks cs (p + "presort".length)
    unless c' < cs.size && cs[c']! == ':' do throw (c', "expected `:` after `presort`")
    let l := blanks cs (c' + 1)
    let le := scanWhile cs cs.size Char.isAlpha l
    let letters := sliceOf cs l le
    unless letters.length == 1 && rankingLetters.contains (letters.front) do
      throw (l, "a tactic's `presort:` is one built-in ranking: `s`, `S`, `p`, `P`, `c`, `C`, \
        `i` or `I`")
    presort := some letters
    stop := le
  let mut prio : Array TacticClause := #[]
  repeat
    match ← scanClause cs stop "prio" with
    | some (cl, e) =>
        prio := prio.push cl
        stop := e
    | none => break
  let mut deprio : Array TacticClause := #[]
  repeat
    match ← scanClause cs stop "deprio" with
    | some (cl, e) =>
        deprio := deprio.push cl
        stop := e
    | none => break
  return ({ name := sliceOf cs n e, presort, prio := prio.toList, deprio := deprio.toList }, stop)

/-- The identifiers after which the next one names an item (`rule heuristic:` is a rule). -/
def namingKeywords : List String :=
  ["rule", "lemma", "restriction", "axiom", "theory", "diffLemma", "equivLemma", "diffEquivLemma"]

/-- **A guidance item at the identifier `w`**, from offset `i` to `j` (`lexFrom`): `heuristic`
followed by `:` (unless the identifier names an item, `rule heuristic:`); `heuristic` followed by
`=` after `[` or `,`, a lemma's attribute; `tactic` followed by `:`.  The item's token, which ends
after the item; `none` where none starts there. -/
def guidanceAt? (cs : Array Char) (acc : Array Token) (w : String) (i j : Nat) :
    Option (Except ReadError Token) :=
  let named := acc.back?.any fun p => p.kind == .ident && namingKeywords.contains p.val
  let k := blanks cs j
  let next (c : Char) := k < cs.size && cs[k]! == c
  let tok (val : String) (e : Nat) : Token := { kind := .guidance, val, pos := i, stop := e }
  if w == "heuristic" && next ':' && !named then
    some ((scanRankings cs (skipSpaces cs (k + 1))).map fun (_, e) => tok "heuristic:" e)
  else if w == "heuristic" && next '=' &&
      acc.back?.any (fun p => p.kind == .sym && (p.val == "[" || p.val == ",")) then
    some ((scanRankings cs (blanks cs (k + 1))).map fun (_, e) => tok "heuristic=" e)
  else if w == "tactic" && next ':' && !named then
    some ((scanTactic cs i).map fun (_, e) => tok "tactic:" e)
  else none

/-- Lex `cs` from offset `i` to `stop` (exclusive), skipping whitespace and comments; the
result ends with an `eof` token.  An identifier may carry Tamarin's variable index (`x.1`, as
in the theories `tamarin-prover` saves; `indexAfter`): its token's value is the identifier, `.`
and the index in decimal (`x.0`, `x.1`), and a variable is read from it by `varTok`, which makes
`x.0` the variable `x`, as Tamarin does.  Any other character is a one-character symbol,
which the parser rejects wherever it is not expected (proof scripts, which are skipped, use
characters such as `▶`). -/
partial def lexFrom (cs : Array Char) (stop i : Nat) (acc : Array Token) :
    Except ReadError (Array Token) :=
  if i ≥ stop then .ok (acc.push { kind := .eof, val := "", pos := stop, stop := stop })
  else
    let c := cs[i]!
    if c.isWhitespace then lexFrom cs stop (i + 1) acc
    else if spellsAt cs i "//" then lexFrom cs stop (scanWhile cs stop (· != '\n') i) acc
    else if spellsAt cs i "/*" then
      match skipComment cs stop 1 (i + 2) with
      | some j => lexFrom cs stop j acc
      | none => .error (i, "unterminated comment `/* … */`")
    else if spellsAt cs i "{*" then
      match scanPast cs stop "*}" (i + 2) with
      | some j => lexFrom cs stop j (acc.push (mkTok cs .text i j))
      | none => .error (i, "unterminated text block `{* … *}`")
    else if identAt cs stop i then
      let j := scanWhile cs stop isIdRest (i + 1)
      -- an item of the model's guidance, read whole (at the top level only: not in a formula)
      match (if stop == cs.size then guidanceAt? cs acc (String.ofList (cs.extract i j).toList) i j
          else none) with
      | some (.ok t) => lexFrom cs stop t.stop (acc.push t)
      | some (.error e) => .error e
      | none =>
      match indexAfter cs stop j with
      | .error e => .error e
      | .ok (some (n, k)) =>
          let name := String.ofList (cs.extract i j).toList
          lexFrom cs stop k (acc.push { kind := .ident, val := s!"{name}.{n}", pos := i, stop := k })
      | .ok none => lexFrom cs stop j (acc.push (mkTok cs .ident i j))
    else if c.isDigit then
      let j := scanWhile cs stop Char.isDigit (i + 1)
      lexFrom cs stop j (acc.push (mkTok cs .num i j))
    else if c == '\'' then
      -- Tamarin's quote is a lexeme, so white space and comments after it are skipped, and the
      -- name is at least one character other than `'` and a newline (`singleQuotedString`,
      -- `lib/theory/src/Theory/Text/Parser/Token.hs:303–304, 459–460`): `' a'` is `'a'`
      let k := blanksEnd cs stop (i + 1)
      if spellsAt cs k "/*" then .error (k, "unterminated comment `/* … */`") else
      let j := scanWhile cs stop (fun d => d != '\'' && d != '\n') k
      if j < stop && cs[j]! == '\'' then
        if j == k then .error (i, "an empty public name `''`: Tamarin's names have at least one \
          character")
        else lexFrom cs stop (j + 1) (acc.push (mkTok cs .quoted k j))
      else .error (i, "unterminated public name `'…'`")
    else if c == '"' then
      match scanString cs stop (i + 1) with
      | .ok (some j) => lexFrom cs stop (j + 1) (acc.push (mkTok cs .str (i + 1) j))
      | .ok none => .error (i, "unterminated string `\"…\"`")
      | .error e => .error e
    else match multiSyms.find? (spellsAt cs i ·) with
      | some s => lexFrom cs stop (i + s.length) (acc.push (mkTok cs .sym i (i + s.length)))
      | none => lexFrom cs stop (i + 1) (acc.push (mkTok cs .sym i (i + 1)))

/-- Line and column (both from 1) of a character offset. -/
def lineCol (cs : Array Char) (p : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  for c in cs.extract 0 p do
    if c == '\n' then
      line := line + 1
      col := 1
    else col := col + 1
  return (line, col)

def showPos (cs : Array Char) (p : Nat) : String :=
  let (l, c) := lineCol cs p
  s!"{l}:{c}"

/-! ## The parser -/

structure PState where
  toks : Array Token
  i : Nat := 0
  /-- The offsets of the fact annotations `[+]` and `[-]` read so far (`skipFactAnnotation`). -/
  annotated : Array Nat := #[]
  /-- The fact marks `[+]` and `[-]` read so far, with where their facts are (`markCtx`). -/
  marks : Array FactMark := #[]
  /-- Where the facts being read are: a rule's premises, actions or conclusions, or a lemma's
  action atoms, and the rule's or the lemma's name; `none` elsewhere. -/
  markCtx : Option (MarkPlace × String) := none
  /-- The position of the next fact there, from `0`. -/
  factIndex : Nat := 0
  /-- The offsets of the items of the model's guidance read so far (`heuristic:`, `tactic:`, a
  lemma's `heuristic=`). -/
  guidanceAt : Array Nat := #[]

abbrev P := StateT PState (Except ReadError)

def peekAt (k : Nat) : P Token := do
  let s ← get
  return s.toks[min (s.i + k) (s.toks.size - 1)]!

def peek : P Token := peekAt 0

def advance : P Token := do
  let s ← get
  let t := s.toks[min s.i (s.toks.size - 1)]!
  if t.kind != .eof then set { s with i := s.i + 1 }
  return t

def failAt {α : Type} (t : Token) (msg : String) : P α := throw (t.pos, msg)

def isSym (t : Token) (s : String) : Bool := t.kind == .sym && t.val == s
def isKw (t : Token) (s : String) : Bool := t.kind == .ident && t.val == s

def describe (t : Token) : String :=
  match t.kind with
  | .eof => "the end of the input"
  | .str => "a string"
  | .quoted => s!"`'{t.val}'`"
  | .text => "a text block"
  | _ => s!"`{t.val}`"

def expectSym (s : String) : P Token := do
  let t ← peek
  unless isSym t s do failAt t s!"expected `{s}`, found {describe t}"
  advance

def expectIdent (what : String) : P Token := do
  let t ← peek
  unless t.kind == .ident do failAt t s!"expected {what}, found {describe t}"
  advance

def expectKw (s : String) : P Token := do
  let t ← peek
  unless isKw t s do failAt t s!"expected `{s}`, found {describe t}"
  advance

/-- The source information of a token: synthetic, with the token's character offsets in the
`.spthy` file.  Only the error relocation reads it (`relocate`). -/
def infoOf (t : Token) : SourceInfo := .synthetic ⟨t.pos⟩ ⟨t.stop⟩

def atomOf (t : Token) (val : String := t.val) : Syntax := .atom (infoOf t) val

def identOf (t : Token) : Syntax :=
  .ident (infoOf t) t.val.toRawSubstring (.mkSimple t.val) []

/-- **A variable, as Tamarin names it**, from its identifier token: `x.0` is `x`, since Tamarin's
`indexedIdentifier` reads `x.N` as the pair `(x, N)` with the index `0` by default
(`lib/theory/src/Theory/Text/Parser/Token.hs:403–406`), and `x.N` for another `N` stays `x.N`, a
variable other than `x`.  Every variable of a term, a quantifier, a timepoint and a `let` binding
is read through it; a name (of a fact, a function, a rule, a lemma) is not, as Tamarin reads no
index on one. -/
def varTok (t : Token) : Token :=
  if t.kind == .ident && t.val.endsWith ".0" then { t with val := (t.val.toSlice.dropEnd 2).toString }
  else t

/-- A syntax node standing for a position of the file, to throw errors at. -/
def refAt (p : Nat) : Syntax := .atom (.synthetic ⟨p⟩ ⟨p⟩) ""

def commaSep (xs : Array Syntax) : Syntax := Syntax.mkSep xs (mkAtom ",")

/-- `p (, p)*`. -/
partial def sepBy1 {α : Type} (p : P α) : P (Array α) := do
  let mut xs := #[← p]
  while isSym (← peek) "," do
    discard advance
    xs := xs.push (← p)
  return xs

/-! ### Terms

The terms are built as the syntax trees the `tamarin_theory` grammar produces (`appT`,
`tupleT`, `expT`, …), so the frontend's code generation reads them unchanged. -/

mutual

/-- A term: multiset union (loosest), xor, product, exponentiation (tightest), all
left-associative, as in Tamarin 1.10 and the `tamarin_theory` grammar. -/
partial def pTerm : P Syntax := do
  let mut l ← pXor
  repeat
    let t ← peek
    if isSym t "++" then
      discard advance
      l := mkNode ``munT' #[l, atomOf t, ← pXor]
    else if isSym t "+" then
      discard advance
      l := mkNode ``munT #[l, atomOf t, ← pXor]
    else break
  return l

partial def pXor : P Syntax := do
  let mut l ← pMult
  repeat
    let t ← peek
    if isSym t "⊕" || isKw t "XOR" then
      discard advance
      l := mkNode ``xorT #[l, atomOf t "⊕", ← pMult]
    else break
  return l

partial def pMult : P Syntax := do
  let mut l ← pExp
  repeat
    let t ← peek
    if isSym t "*" then
      discard advance
      l := mkNode ``multT #[l, atomOf t, ← pExp]
    else break
  return l

partial def pExp : P Syntax := do
  let mut l ← pPrim
  repeat
    let t ← peek
    if isSym t "^" then
      discard advance
      l := mkNode ``expT #[l, atomOf t, ← pPrim]
    else break
  return l

/-- The arguments of an application or a fact, after its `(`, up to and including `)`. -/
partial def pArgs : P (Array Syntax × Token) := do
  let args ← if isSym (← peek) ")" then pure #[] else sepBy1 pTerm
  return (args, ← expectSym ")")

partial def pPrim : P Syntax := do
  let t ← peek
  match t.kind with
  | .quoted =>
      discard advance
      return mkNode `tamarinQuotedNameT #[atomOf t s!"'{t.val}'"]
  | .num =>
      discard advance
      return mkNode ``numT #[Syntax.mkNumLit t.val (infoOf t)]
  | .ident =>
      discard advance
      let o ← peek
      if isSym o "(" then
        discard advance
        let (args, c) ← pArgs
        return mkNode ``appT #[identOf t, atomOf o, commaSep args, atomOf c]
      if isSym o "{" then
        -- Tamarin's `f{t⃗}u` is `f(<t⃗>, u)` (`f(t, u)` for one element), with `u` a term
        -- without infix operators: the same node as the application
        discard advance
        let es ← sepBy1 pTerm
        let c ← expectSym "}"
        let arg := if h : es.size = 1 then es[0] else
          mkNode ``tupleT #[atomOf o "<", commaSep es, atomOf c ">"]
        return mkNode ``appT #[identOf t, atomOf o "(", commaSep #[arg, ← pPrim],
          atomOf c ")"]
      return mkNode ``varT #[identOf (varTok t)]
  | .sym =>
      if t.val == "(" then
        discard advance
        let e ← pTerm
        let c ← expectSym ")"
        return mkNode ``parenT #[atomOf t, e, atomOf c]
      else if t.val == "<" then
        discard advance
        let es ← sepBy1 pTerm
        let c ← expectSym ">"
        return mkNode ``tupleT #[atomOf t, commaSep es, atomOf c]
      else if t.val == "~" then
        discard advance
        let x ← peek
        if x.kind == .quoted then
          failAt x "fresh constants `~'…'` are not supported"
        let x ← expectIdent "a variable name after `~`"
        return mkNode ``freshT #[atomOf t, identOf (varTok x)]
      else if t.val == "$" then
        discard advance
        let x ← expectIdent "a variable name after `$`"
        -- the node the `tamarin_theory` grammar produces for `$x` (see `natT` there)
        return mkNode `tamt.pseudo.antiquot #[atomOf t, mkNullNode, identOf (varTok x), mkNullNode]
      else if t.val == "%" then
        failAt t "the nat sort (`%x`, `builtins: natural-numbers`) is not supported"
      else failAt t s!"expected a term, found {describe t}"
  | _ => failAt t s!"expected a term, found {describe t}"

end

/-! ### Facts and rules -/

/-- Skip the proof-search annotations Tamarin allows after a fact, here the fact `fact`: `[+]`,
`[-]`, `[no_precomp]`.  They do not change the model.  The marks `[+]` and `[-]`, which order
Tamarin's proof search and which no ranking here reads, are kept as data, with where the fact is
(`PState.marks`, `PState.markCtx`), and their offsets for a warning (`PState.annotated`).  The
position of the next fact moves on. -/
def skipFactAnnotation (fact : String) : P Unit := do
  let o ← peek
  if isSym o "[" then
    let a ← peekAt 1
    if (isSym a "+" || isSym a "-" || isKw a "no_precomp") && isSym (← peekAt 2) "]" then
      if isSym a "+" || isSym a "-" then
        modify fun s => { s with
          annotated := s.annotated.push o.pos
          marks := match s.markCtx with
            | some (place, owner) =>
                s.marks.push { place, owner, index := s.factIndex, fact, first := isSym a "+" }
            | none => s.marks }
      for _ in [0:3] do discard advance
    else failAt a s!"unsupported fact annotation {describe a}"
  modify fun s => { s with factIndex := s.factIndex + 1 }

/-- Read the facts after this as those of `place` in the rule or lemma `owner` (`none`: nowhere a
mark is kept), from position `0`. -/
def markFacts (ctx : Option (MarkPlace × String)) : P Unit :=
  modify fun s => { s with markCtx := ctx, factIndex := 0 }

/-- A fact `!?F(t⃗)`, as a `factStx` node (or an `actStx` node for an action). -/
def pFact (action : Bool) : P Syntax := do
  let t ← peek
  let bang ← if isSym t "!" then do discard advance; pure #[atomOf t] else pure #[]
  if action && !bang.isEmpty then failAt t "an action fact cannot be persistent (`!`)"
  let n ← expectIdent "a fact"
  unless n.val.front.isUpper do
    failAt n s!"a fact name starts with an upper-case letter (Tamarin): `{n.val}`"
  let o ← expectSym "("
  let (args, c) ← pArgs
  skipFactAnnotation n.val
  if action then return mkNode ``actStx #[identOf n, atomOf o, commaSep args, atomOf c]
  return mkNode ``factStx #[mkNullNode bang, identOf n, atomOf o, commaSep args, atomOf c]

/-- Facts separated by commas, up to (not including) the token `close`. -/
def pFacts (action : Bool) (close : String) : P (Array Syntax) := do
  if isSym (← peek) close then return #[]
  sepBy1 (pFact action)

/-- `[attr, …]` after a rule name: `color=…`/`colour=…` and `no_derivcheck` are accepted and
have no meaning for the model. -/
def pRuleAttrs : P Unit := do
  discard (expectSym "[")
  repeat
    let a ← expectIdent "a rule attribute"
    if a.val == "color" || a.val == "colour" then
      discard (expectSym "=")
      -- a colour: `#rrggbb`, a name, or a quoted string
      while !(isSym (← peek) "," || isSym (← peek) "]" || (← peek).kind == .eof) do
        discard advance
    else unless a.val == "no_derivcheck" do
      failAt a s!"unsupported rule attribute `{a.val}`"
    if isSym (← peek) "," then discard advance else break
  discard (expectSym "]")

/-! ### Lemma formulas -/

/-- A timepoint variable occurrence: its name and offset. -/
structure NodeRef where
  name : String
  pos : Nat
  deriving Inhabited

/-- A lemma formula, as Tamarin's formula parser reads it.  Terms are `tamt` syntax trees. -/
inductive Fml where
  | tt
  | ff
  /-- `F(t⃗) @ #i`; `bang` for `!F(…)`, `pos` the fact's offset -/
  | action (name : String) (bang : Bool) (args : Array Syntax) (time : NodeRef) (pos : Nat)
  | less (a b : NodeRef)
  | nodeEq (a b : NodeRef)
  | termEq (a b : Syntax)
  | neg (φ : Fml)
  | and (φ ψ : Fml)
  | or (φ ψ : Fml)
  | imp (φ ψ : Fml)
  | iff (φ ψ : Fml)
  /-- a quantifier block `All b⃗.`/`Ex b⃗.`; each binder is a variable token and whether it is
  a timepoint -/
  | quant (all : Bool) (binders : Array (Token × Bool)) (body : Fml)
  deriving Inhabited

/-- A timepoint variable: `#i`, or a bare `i` where only a timepoint can stand. -/
def pNodeVar : P NodeRef := do
  if isSym (← peek) "#" then discard advance
  let x := varTok (← expectIdent "a timepoint variable")
  return { name := x.val, pos := x.pos }

/-- The timepoint variable a bare-variable term denotes (`i` in `i < j`). -/
def nodeOfTerm (t : Syntax) (at_ : Token) : P NodeRef :=
  if t.getKind == ``varT then
    return { name := idName t[0], pos := (t.getPos?.map (·.byteIdx)).getD at_.pos }
  else failAt at_ "`<` relates timepoints: `#i < #j`"

mutual

/-- `φ <=> ψ` (loosest). -/
partial def fIff : P Fml := do
  let l ← fImp
  let t ← peek
  if isSym t "<=>" || isSym t "⇔" then
    discard advance
    return .iff l (← fImp)
  return l

/-- `φ ==> ψ`, right-associative. -/
partial def fImp : P Fml := do
  let l ← fDisj
  let t ← peek
  if isSym t "==>" || isSym t "⇒" then
    discard advance
    return .imp l (← fImp)
  return l

/-- `φ | ψ`, left-associative. -/
partial def fDisj : P Fml := do
  let mut l ← fConj
  while isSym (← peek) "|" || isSym (← peek) "∨" do
    discard advance
    l := .or l (← fConj)
  return l

/-- `φ & ψ`, left-associative. -/
partial def fConj : P Fml := do
  let mut l ← fNeg
  while isSym (← peek) "&" || isSym (← peek) "∧" do
    discard advance
    l := .and l (← fNeg)
  return l

/-- `not φ` negates an atom, a quantified formula or a parenthesized formula. -/
partial def fNeg : P Fml := do
  let t ← peek
  if isKw t "not" || isSym t "¬" then
    discard advance
    return .neg (← fAtomic)
  fAtomic

partial def fAtomic : P Fml := do
  let t ← peek
  let next ← peekAt 1
  if isSym t "⊥" || (isKw t "F" && !isSym next "(") then
    discard advance
    return .ff
  if isSym t "⊤" || (isKw t "T" && !isSym next "(") then
    discard advance
    return .tt
  if isKw t "All" || isSym t "∀" || isKw t "Ex" || isSym t "∃" then
    discard advance
    let all := isKw t "All" || isSym t "∀"
    let mut bs : Array (Token × Bool) := #[]
    while !isSym (← peek) "." do
      let b ← peek
      if isSym b "#" then
        discard advance
        bs := bs.push (varTok (← expectIdent "a timepoint variable after `#`"), true)
      else if isSym b "~" || isSym b "$" then
        failAt b "a lemma quantifier over fresh (`~x`) or public (`$x`) names: Tamarin's \
          wellformedness check requires message variables (`x`) and timepoints (`#i`)"
      else if b.kind == .ident then
        discard advance
        bs := bs.push (varTok b, false)
      else failAt b s!"expected a variable, a timepoint `#i` or `.`, found {describe b}"
    if bs.isEmpty then failAt t "a quantifier needs at least one variable"
    discard (expectSym ".")
    return .quant all bs (← fIff)
  if isSym t "(" then
    -- Tamarin tries an atom first (a parenthesized term compared by `=`), then a formula.
    let saved ← get
    try
      return (← fAtom)
    catch _ =>
      set saved
      discard advance
      let f ← fIff
      discard (expectSym ")")
      return f
  fAtom

partial def fAtom : P Fml := do
  let t ← peek
  if isKw t "last" && isSym (← peekAt 1) "(" then
    failAt t "`last(#i)` is not supported: the core's trace formulas have no last-timepoint \
      atom"
  let isFact := isSym t "!" ||
    (t.kind == .ident && t.val.front.isUpper && isSym (← peekAt 1) "(")
  if isFact then
    let bang := isSym t "!"
    if bang then discard advance
    let n ← expectIdent "an action"
    discard (expectSym "(")
    let (args, _) ← pArgs
    -- Tamarin's fact marks `[+]`, `[-]` (and `[no_precomp]`) on an action atom, which its smart
    -- ranking reads too: kept as data, as a rule's
    skipFactAnnotation n.val
    unless isSym (← peek) "@" do
      failAt n s!"the predicate `{n.val}(…)` is not supported (Tamarin `predicates:`); an \
        action atom is `{n.val}(…) @ #i`"
    discard advance
    -- Tamarin reads `KU` and `KD` in any capitalization as the attacker's `KU` and `KD`
    -- (`mkProtoFact`, `Theory/Text/Parser/Fact.hs:56–62`); `K` it spells exactly so
    -- (`isKLogFact`)
    let name := if n.val.toUpper == "KU" then "KU" else if n.val.toUpper == "KD" then "KD"
      else n.val
    return .action name bang args (← pNodeVar) t.pos
  if isSym t "#" then
    let a ← pNodeVar
    let op ← peek
    if isSym op "<" then
      discard advance
      return .less a (← pNodeVar)
    if isSym op "=" then
      discard advance
      return .nodeEq a (← pNodeVar)
    failAt op s!"expected `<` or `=` after a timepoint, found {describe op}"
  let l ← pTerm
  let op ← peek
  if isSym op "<" then
    if isSym (← peekAt 1) "<" then
      failAt op "the subterm relation `<<` is not supported"
    discard advance
    return .less (← nodeOfTerm l op) (← pNodeVar)
  if isSym op "⊏" then failAt op "the subterm relation `⊏` is not supported"
  if isSym op "=" then
    discard advance
    if isSym (← peek) "#" then
      failAt op "`=` between a message and a timepoint"
    return .termEq l (← pTerm)
  failAt op s!"expected an atom (`F(…) @ #i`, `#i < #j`, `#i = #j` or `t = u`), found \
    {describe op}"

end

/-! ### Embedded restrictions

A rule's action `_restrict(φ)` is sugar, which Tamarin removes as it reads the rule
(`liftedAddProtoRule` in `Theory/Text/Parser.hs`, `fromRuleRestriction` and `rewrite` in
`Theory/Model/Restriction.hs`), and the reader removes it the same way.  The `k`-th
`_restrict(φ)` of rule `R` becomes the action `Restr_R_k(t⃗)`, appended to the rule's actions,
and the restriction

    restriction Restr_R_k: "All x #NOW x.1 …. Restr_R_k(x, x.1, …) @ #NOW ==> φ'"

where `φ'` is `φ` with the rule's `let` bindings applied and every term `φ` mentions rewritten
(`rewrite`): a variable of the rule, and a function application whose arguments mention variables
of the rule but none of `φ`'s own quantifiers, is replaced by a new variable (`x`, `x.1`, …, one
per occurrence, in the order of the formula), and moves into the action `t⃗`; an application
whose arguments mention both is rewritten argument by argument; anything else stays.  A tuple is
a nest of pairs (`<a, b, c>` is `<a, <b, c>>`), as in Tamarin.  `#NOW` is the time point of the
rule's step.  The restriction's variables are bound in Tamarin's order (`x`, `#NOW`, `x.1`, …).

Two cases make Tamarin build what the core cannot represent, and are errors: `#NOW` more than
once (Tamarin puts the occurrences after the first into the action, a time point as an argument
of a rule's action), and a term of the associative-commutative operators (`*`, `⊕`, `+`) that
mentions both kinds of variable (Tamarin rewrites its flattened, sorted arguments). -/

/-- The state of the rewriting: the terms moved into the action so far, in order, and the number
of free occurrences of `#NOW`. -/
structure Rewritten where
  moved : Array Syntax := #[]
  nows : Nat := 0

abbrev RW := StateT Rewritten (Except String)

/-- The new variable that replaces the `k`-th moved term, `x`, `x.1`, … in Tamarin's printout.
Here it is named apart from every variable of a `.spthy` file (whose names are ASCII), so that no
quantifier of `φ` can capture it. -/
def restrVar (k : Nat) : String := s!"ρ{k}"

/-- `t` with the rule's `let` bindings applied to the variables no quantifier of `φ` binds
(`bound`), as Tamarin applies them to `φ`.  `lets` lists the bindings last first; the term of a
binding sees only the bindings before it (`Tamalean.Core.Frontend.LetMap`). -/
partial def expandLets (lets : List (String × Syntax)) (bound : List String) (t : Syntax) :
    Except String Syntax := do
  if t.getKind == ``varT then
    let x := idName t[0]
    if bound.contains x then return t
    let some k := lets.findIdx? (·.1 == x) | return t
    let u ← expandLets (lets.drop (k + 1)) [] lets[k]!.2
    if let some y := (collectKind ``varT u).find? (fun y => bound.contains (idName y[0])) then
      throw s!"`_restrict`: the `let` binding of `{x}` mentions `{y[0].getId}`, which a \
        quantifier of the formula binds where `{x}` occurs: not supported"
    return u
  match t with
  | .node info k args => return .node info k (← args.mapM (expandLets lets bound))
  | _ => return t

/-- Whether `t` mentions a variable of the rule, and whether it mentions a variable a quantifier
of `φ` binds (`bound`); the names in `consts` are constants. -/
def ruleAndBoundVars (consts bound : List String) (t : Syntax) : Bool × Bool :=
  let vars := collectKind ``varT t |>.map (idName ·[0])
  (vars.any (fun x => !bound.contains x && !consts.contains x) ||
      !(collectKind ``freshT t).isEmpty || !(collectKind `tamt.pseudo.antiquot t).isEmpty,
    vars.any bound.contains)

/-- Tamarin's `rewrite` on a term whose `let` bindings are applied. -/
partial def rewriteTerm (consts bound : List String) (t : Syntax) : RW Syntax := do
  let (rule, bnd) := ruleAndBoundVars consts bound t
  if !rule then return t
  if t.getKind == ``parenT then return ← rewriteTerm consts bound t[1]
  let k := t.getKind
  if !bnd || k == ``varT || k == ``freshT || k == `tamt.pseudo.antiquot then
    let s ← get
    set { s with moved := s.moved.push t }
    let x := restrVar s.moved.size
    return mkNode ``varT #[.ident .none x.toRawSubstring (.mkSimple x) []]
  if k == ``appT then
    let args ← t[2].getSepArgs.mapM (rewriteTerm consts bound)
    return t.setArg 2 (commaSep args)
  if k == ``expT then
    return (t.setArg 0 (← rewriteTerm consts bound t[0])).setArg 2 (← rewriteTerm consts bound t[2])
  if k == ``tupleT then
    let es := t[1].getSepArgs
    if h : es.size = 1 then return ← rewriteTerm consts bound es[0]
    -- `<a, b, c>` is `<a, <b, c>>`
    let rest := if h : es.size = 2 then es[1] else t.setArg 1 (commaSep (es.extract 1))
    return t.setArg 1 (commaSep #[← rewriteTerm consts bound es[0]!,
      ← rewriteTerm consts bound rest])
  throw "`_restrict`: a term of `*`, `⊕` or `+` that mentions both a variable of the rule and \
    one of the formula's quantifiers: Tamarin's rewriting of its flattened arguments is not \
    supported"

/-- The occurrences of `#NOW` that no quantifier of `φ` binds (`nodes`) are counted. -/
def noteNow (nodes : List String) (r : NodeRef) : RW Unit :=
  if r.name == "NOW" && !nodes.contains "NOW" then modify fun s => { s with nows := s.nows + 1 }
  else pure ()

/-- `t` with the `let` bindings applied, rewritten (`rewriteTerm`). -/
def rewriteArg (consts : List String) (lets : List (String × Syntax)) (bound : List String)
    (t : Syntax) : RW Syntax := do
  match expandLets lets bound t with
  | .ok t => rewriteTerm consts bound t
  | .error m => throw m

/-- Tamarin's `rewrite` on `φ`, with the rule's `let` bindings and constants; `bound` and `nodes`
are the message variables and time points `φ`'s quantifiers bind there. -/
partial def rewriteFml (consts : List String) (lets : List (String × Syntax))
    (bound nodes : List String) : Fml → RW Fml
  | .action n b args time pos => do
      noteNow nodes time
      return .action n b (← args.mapM (rewriteArg consts lets bound)) time pos
  | .less a b => do noteNow nodes a; noteNow nodes b; return .less a b
  | .nodeEq a b => do noteNow nodes a; noteNow nodes b; return .nodeEq a b
  | .termEq a b => do
      let a ← rewriteArg consts lets bound a
      return .termEq a (← rewriteArg consts lets bound b)
  | .neg φ => do return .neg (← rewriteFml consts lets bound nodes φ)
  | .and φ ψ => do
      let φ ← rewriteFml consts lets bound nodes φ
      return .and φ (← rewriteFml consts lets bound nodes ψ)
  | .or φ ψ => do
      let φ ← rewriteFml consts lets bound nodes φ
      return .or φ (← rewriteFml consts lets bound nodes ψ)
  | .imp φ ψ => do
      let φ ← rewriteFml consts lets bound nodes φ
      return .imp φ (← rewriteFml consts lets bound nodes ψ)
  | .iff φ ψ => do
      let φ ← rewriteFml consts lets bound nodes φ
      return .iff φ (← rewriteFml consts lets bound nodes ψ)
  | .quant all bs body => do
      let bound := (bs.filter (!·.2)).toList.map (·.1.val) ++ bound
      let nodes := (bs.filter (·.2)).toList.map (·.1.val) ++ nodes
      return .quant all bs (← rewriteFml consts lets bound nodes body)
  | φ => return φ

/-- **Tamarin's desugaring of `_restrict(φ)`**, the `k`-th of rule `rule`, written at `at_`: the
action `Restr_rule_k(t⃗)` for the rule, and the restriction's formula. -/
def desugarRestrict (consts : List String) (lets : List (String × Syntax)) (rule : String)
    (k : Nat) (at_ : Token) (φ : Fml) : Except String (Syntax × Fml) := do
  let (φ', s) ← (rewriteFml consts lets [] [] φ).run {}
  if s.nows > 1 then
    throw s!"`_restrict`: `#NOW` occurs {s.nows} times; Tamarin then puts the occurrences after \
      the first into the rule's action, as time points, which a rule's action cannot have"
  let name := s!"Restr_{rule}_{k}"
  let tok (v : String) : Token := { at_ with val := v }
  let xs := (List.range s.moved.size).map fun i => tok (restrVar i)
  let act := mkNode ``actStx #[identOf (tok name), atomOf at_ "(", commaSep s.moved,
    atomOf at_ ")"]
  -- Tamarin's order of the variables: `x`, `#NOW`, `x.1`, …
  let binders := match xs with
    | [] => #[(tok "NOW", true)]
    | x :: rest => #[(x, false), (tok "NOW", true)] ++ (rest.map (·, false)).toArray
  let guard := Fml.action name false (xs.map fun x => mkNode ``varT #[identOf x]).toArray
    { name := "NOW", pos := at_.pos } at_.pos
  return (act, .quant true binders (.imp guard φ'))

/-- A restriction of the file: a `restriction` (or `axiom`) item, or an embedded restriction
desugared (`desugarRestrict`). -/
structure RestrictionDecl where
  name : String
  pos : Nat
  formula : Fml
  /-- the formula as written, for the generated definition's documentation -/
  source : String
  /-- the rule of an embedded restriction -/
  ofRule : Option String := none
  deriving Inhabited

/-! ### Rules -/

/-- `rule NAME[attrs]: let … in [prems] --[acts]-> [concls]` (or `-->`), after `rule`, as the
`ruleActStx`/`ruleNoActStx` node of the `tamarin_theory` grammar, with its embedded restrictions
desugared (`desugarRestrict`; `consts` are the theory's constants so far). -/
def pRule (cs : Array Char) (consts : List String) (kw : Token) :
    P (Syntax × Array RestrictionDecl) := do
  -- `rule (modulo E) NAME:`, as `tamarin-prover` prints and saves a protocol rule
  -- (`protoRuleInfo`, `lib/theory/src/Theory/Text/Parser/Rule.hs:100–107`).  A top-level
  -- `rule (modulo AC) NAME:` is no protocol rule in Tamarin but an intruder rule (`intrRule`,
  -- `Rule.hs:159–162`, read by `addItems`, `lib/theory/src/Theory/Text/Parser.hs:286`), whose name
  -- must be an intruder rule's (`c_f`, `d_…`).  A saved file has none: the printer of a closed
  -- theory leaves the intruder rules out (`prettyClosedTheory`,
  -- `lib/theory/src/ClosedTheory.hs:383–399`) and prints a rule's variants modulo AC in a comment
  -- (or after `variants`, which the reader does not read).
  if isSym (← peek) "(" then
    discard advance
    discard (expectKw "modulo")
    let m ← expectIdent "`E` or `AC`"
    if m.val == "AC" then
      failAt m "`rule (modulo AC)` declares an intruder rule in Tamarin, not a protocol rule: \
        user-defined intruder rules are not supported (a protocol rule is `rule NAME:` or \
        `rule (modulo E) NAME:`)"
    unless m.val == "E" do failAt m s!"expected `E` or `AC`, found `{m.val}`"
    discard (expectSym ")")
  let name ← expectIdent "a rule name"
  if isSym (← peek) "[" then pRuleAttrs
  let colon ← expectSym ":"
  let mut lets : List (String × Syntax) := []
  let letNode ← if isKw (← peek) "let" then do
      let l ← advance
      let mut binds := #[]
      while !isKw (← peek) "in" do
        let x := varTok (← expectIdent "a `let` binding `x = t`, or `in`")
        let eq ← expectSym "="
        let b : Syntax := mkNode ``letBind #[identOf x, atomOf eq, ← pTerm]
        binds := binds.push b
        lets := (idName b[0], b[2]) :: lets
      let inTok ← advance
      if binds.isEmpty then failAt inTok "a `let` block needs at least one binding"
      pure (mkNullNode #[atomOf l, mkNullNode binds, atomOf inTok])
    else pure mkNullNode
  let lb ← expectSym "["
  markFacts (some (.premise, name.val))
  let prems ← pFacts false "]"
  let rb ← expectSym "]"
  let arrow ← peek
  if isSym arrow "-->" then
    discard advance
    let lb2 ← expectSym "["
    markFacts (some (.conclusion, name.val))
    let concls ← pFacts false "]"
    markFacts none
    let rb2 ← expectSym "]"
    return (mkNode ``ruleNoActStx #[atomOf kw, identOf name, atomOf colon, letNode, atomOf lb,
      commaSep prems, atomOf rb "] -->", atomOf lb2, commaSep concls, atomOf rb2], #[])
  unless isSym arrow "--[" do failAt arrow s!"expected `-->` or `--[`, found {describe arrow}"
  discard advance
  -- the actions, and the embedded restrictions `_restrict(φ)` among them, whose actions Tamarin
  -- appends to the rule's
  let mut acts : Array Syntax := #[]
  let mut restrActs : Array Syntax := #[]
  let mut restrs : Array RestrictionDecl := #[]
  markFacts (some (.action, name.val))
  unless isSym (← peek) "]->" do
    repeat
      let t ← peek
      if isKw t "_restrict" && isSym (← peekAt 1) "(" then
        discard advance
        discard advance
        let start := (← peek).pos
        -- the restriction's atoms are no facts of the rule: no mark of theirs is kept
        let ctx := (← get).markCtx
        let index := (← get).factIndex
        modify fun s => { s with markCtx := none }
        let φ ← fIff
        modify fun s => { s with markCtx := ctx, factIndex := index }
        let c ← expectSym ")"
        let k := restrs.size + 1
        match desugarRestrict consts lets name.val k t φ with
        | .ok (act, formula) =>
            restrActs := restrActs.push act
            restrs := restrs.push (.mk s!"Restr_{name.val}_{k}" t.pos formula
              (String.ofList (cs.extract start c.pos).toList) (some name.val))
        | .error msg => failAt t msg
      else acts := acts.push (← pFact true)
      if isSym (← peek) "," then discard advance else break
  let close ← expectSym "]->"
  let lb2 ← expectSym "["
  markFacts (some (.conclusion, name.val))
  let concls ← pFacts false "]"
  markFacts none
  let rb2 ← expectSym "]"
  return (mkNode ``ruleActStx #[atomOf kw, identOf name, atomOf colon, letNode, atomOf lb,
    commaSep prems, atomOf rb "] --[", commaSep (acts ++ restrActs), atomOf close, atomOf lb2,
    commaSep concls, atomOf rb2], restrs)

/-! ### The theory -/

/-- One lemma of the file. -/
structure LemmaDecl where
  name : String
  pos : Nat
  existsTrace : Bool
  formula : Fml
  /-- the formula as written, for the generated statement's documentation -/
  source : String
  /-- the lemma has the attribute `reuse` -/
  reuse : Bool := false
  /-- the lemma has the attribute `sources` -/
  sources : Bool := false
  /-- the lemmas its attributes `hide_lemma=…` name (`ALL`: every lemma), which its proof does not
  reuse, as in Tamarin -/
  hidden : Array String := #[]
  /-- the lemma has the attribute `use_induction` -/
  useInduction : Bool := false
  /-- the rankings of its first attribute `heuristic=…`, if it has one -/
  heuristic : Option (Array Ranking) := none
  deriving Inhabited

/-- The attributes of a lemma the reader reads (`pLemmaAttrs`); the others are skipped. -/
structure LemmaAttrs where
  reuse : Bool := false
  sources : Bool := false
  hidden : Array String := #[]
  useInduction : Bool := false
  heuristic : Option (Array Ranking) := none

/-- A read theory: its name, its items as `tamitem` syntax nodes, its lemmas, its restrictions
(named and embedded, in the order of the file), and the notes for the user (Tamarin's warnings
about what the reader accepts), with their offsets. -/
structure Theory where
  name : String
  items : Array Syntax
  lemmas : Array LemmaDecl
  restrictions : Array RestrictionDecl := #[]
  notes : Array ReadError := #[]
  /-- The offsets of the fact annotations `[+]` and `[-]`. -/
  annotated : Array Nat := #[]
  /-- The rankings of the theory's `heuristic:` line, if it has one. -/
  heuristic : Option (Array Ranking) := none
  /-- Its `tactic:` blocks. -/
  tactics : Array TacticBlock := #[]
  /-- Its fact marks `[+]` and `[-]`, with where their facts are. -/
  marks : Array FactMark := #[]
  /-- The offsets of the items of its guidance (`heuristic:`, `tactic:`, `heuristic=`). -/
  guidanceAt : Array Nat := #[]

/-- The top-level items the core cannot represent (or the reader does not accept), with the
reason given in the error. -/
def unsupportedItem : String → Option String
  | "predicates" | "predicate" => some "predicates are not supported"
  | "macros" => some "macros are not supported"
  | "options" => some "`options:` is not supported"
  | "export" => some "`export` is not supported"
  | "process" | "let" | "equivLemma" | "diffEquivLemma" =>
      some "processes (SAPIC) are not supported"
  | "diffLemma" => some "observational equivalence (`diffLemma`) is not supported"
  | "configuration" => some "`configuration:` is not supported"
  | _ => none

/-! ### The preprocessor

Tamarin's preprocessor is part of its parser (`addItems` in `Theory/Text/Parser.hs`): where an
item may start, it reads `#define F`, after which the flag `F` is defined; `#ifdef φ`, with `φ` a
formula over flags (`not`/`¬`, then `&`/`∧`, then `|`/`∨`, and parentheses, which
`tamarin-prover` 1.12 does not read yet); `#else`; `#endif`; and `#include "file"`.  A flag is defined by a `#define` above or by `tamarin-prover -D`; the
reader has no `-D`, so it reads a file as `tamarin-prover` without `-D` does.

When `φ` holds, the items up to `#else` or `#endif` are read, and after `#else` everything up to
the first `#endif` is skipped.  When it does not, everything up to the first `#else` or
`#endif` is skipped, and after `#else` the items up to `#endif` are read.  Tamarin skips
characters, not items (`manyTill anyChar` and `parseelse`), so the first `#else` or `#endif`
ends what is skipped, also one of a nested `#ifdef` (whose own `#endif` then closes the
enclosing one) and one inside a comment or a string.  The reader skips the same characters, and
rejects a file where that `#else` or `#endif` is inside a comment, a string or a text block,
since Tamarin reads on from the middle of it.  It also rejects `#include` (it reads one file),
and the spellings Tamarin reads apart: a directive's name run together with what follows
(`#ifdefA`, read as `#ifdef A`) and a flag whose name begins with `not` (`notA`, read as
`not A`). -/

/-- The names of the preprocessor's directives. -/
def directiveNames : List String := ["ifdef", "else", "endif", "define", "include"]

/-- `t` and `t1` start a preprocessor directive: `#` and, with no space between, a name that
begins with a directive's name, as Tamarin matches it. -/
def isDirective (t t1 : Token) : Bool :=
  isSym t "#" && t1.kind == .ident && t1.pos == t.stop && directiveNames.any (t1.val.startsWith ·)

/-- Tamarin's white space from offset `i` on: blanks, `//` comments and nested `/* … */`
comments; `none` at a block comment that does not end. -/
partial def skipBlanks (cs : Array Char) (i : Nat) : Option Nat :=
  if i ≥ cs.size then some i
  else if cs[i]!.isWhitespace then skipBlanks cs (i + 1)
  else if spellsAt cs i "//" then skipBlanks cs (scanWhile cs cs.size (· != '\n') i)
  else if spellsAt cs i "/*" then (skipComment cs cs.size 1 (i + 2)).bind (skipBlanks cs)
  else some i

/-- Where Tamarin stops skipping the branch of an `#ifdef` whose formula does not hold
(`parseelse`): from offset `i`, the first `#` followed, after white space, by `else` or
`endif`.  The offset of that `#`, the offset of the name, and whether it is `else`. -/
partial def scanElseEndif (cs : Array Char) (i : Nat) : Option (Nat × Nat × Bool) :=
  let q := scanWhile cs cs.size (· != '#') i
  if q ≥ cs.size then none
  else match skipBlanks cs (q + 1) with
    | none => scanElseEndif cs (q + 1)
    | some r =>
      if spellsAt cs r "else" then some (q, r, true)
      else if spellsAt cs r "endif" then some (q, r, false)
      else scanElseEndif cs r

/-- Where Tamarin stops skipping after the `#else` of a branch it read
(`manyTill anyChar (try (symbol_ "#endif"))`): from offset `i`, the first `#endif`. -/
def scanEndif (cs : Array Char) (i : Nat) : Option (Nat × Nat × Bool) :=
  (scanPast cs cs.size "#endif" i).map fun j => (j - 6, j - 5, false)

/-- Skip what Tamarin's preprocessor skips, from the next token on: after `#else` in a branch
that was read (`afterElse`), up to the first `#endif`; otherwise, in the branch of an `#ifdef`
whose formula does not hold, up to the first `#else` or `#endif`.  Whether it stopped at
`#else`. -/
def skipBranch (cs : Array Char) (afterElse : Bool) : P Bool := do
  let start ← peek
  let scan := if afterElse then scanEndif cs start.pos else scanElseEndif cs start.pos
  let some (q, r, isElse) := scan
    | failAt start (if afterElse then "`#else` without `#endif`"
        else "`#ifdef` without `#else` or `#endif`")
  let s ← get
  let some k := (List.range' s.i (s.toks.size - s.i)).find? fun k =>
      s.toks[k]!.pos == q && isSym s.toks[k]! "#"
    | throw (q, "Tamarin's preprocessor stops skipping at this `#`, which is inside a comment, \
        a string or a text block, and reads on from there: not supported")
  let name := s.toks[k + 1]!
  let want := if isElse then "else" else "endif"
  unless name.kind == .ident && name.pos == r && name.val == want do
    failAt name s!"Tamarin's preprocessor reads `#{name.val}` here as `#{want}` followed by \
      `{name.val.drop want.length}`: not supported"
  set { s with i := k + 2 }
  return isElse

/-- A flag's name, after `#define` or in the formula of an `#ifdef`: an identifier, as Tamarin
reads one there. -/
def pFlagName : P String := do
  let t ← expectIdent "a flag"
  if t.val.startsWith "_" || t.val.contains '.' then
    failAt t s!"`{t.val}` is not a flag: Tamarin's flags are letters, digits and `_`, starting \
      with a letter or digit"
  if ["in", "let", "rule", "diff"].contains t.val then
    failAt t s!"`{t.val}` is not a flag: Tamarin reserves it"
  return t.val

mutual

/-- The formula of an `#ifdef`, evaluated over the flags `defined`: disjunctions of
conjunctions of possibly negated flags and parenthesized formulas (`flagdisjuncts`). -/
partial def pFlagOr (defined : List String) : P Bool := do
  let mut v ← pFlagAnd defined
  while isSym (← peek) "|" || isSym (← peek) "∨" do
    discard advance
    let w ← pFlagAnd defined
    v := v || w
  return v

partial def pFlagAnd (defined : List String) : P Bool := do
  let mut v ← pFlagNot defined
  while isSym (← peek) "&" || isSym (← peek) "∧" do
    discard advance
    let w ← pFlagNot defined
    v := v && w
  return v

partial def pFlagNot (defined : List String) : P Bool := do
  let t ← peek
  if isSym t "¬" || isKw t "not" then
    discard advance
    return !(← pFlagAtom defined)
  pFlagAtom defined

partial def pFlagAtom (defined : List String) : P Bool := do
  let t ← peek
  if isSym t "(" then
    discard advance
    let v ← pFlagOr defined
    discard (expectSym ")")
    return v
  if t.kind == .ident && t.val.startsWith "not" && t.val != "not" then
    failAt t s!"Tamarin reads the flag `{t.val}` as `not {t.val.drop 3}`: not supported"
  return defined.contains (← pFlagName)

end

/-- The next tokens start a top-level item or a preprocessor directive, or end the theory: the
shapes after which a proof script (which is skipped) cannot continue. -/
def atItemStart : P Bool := do
  let t ← peek
  let t1 ← peekAt 1
  let t2 ← peekAt 2
  if t.kind == .eof then return true
  if t.kind == .guidance then return t.val != "heuristic="
  if isDirective t t1 then return true
  unless t.kind == .ident do return false
  match t.val with
  | "end" => return t1.kind == .eof
  | "rule" => return isSym t1 "(" || (t1.kind == .ident && (isSym t2 ":" || isSym t2 "["))
  | "lemma" | "restriction" | "axiom" | "diffLemma" | "equivLemma" | "diffEquivLemma" =>
      return t1.kind == .ident && (isSym t2 ":" || isSym t2 "[")
  | "builtins" | "functions" | "predicates" | "predicate" | "macros" | "heuristic" | "tactic"
  | "options" | "configuration" | "process" => return isSym t1 ":"
  | "equations" => return isSym t1 ":" || isSym t1 "["
  | "section" | "text" => return t1.kind == .text
  | "export" | "let" => return t1.kind == .ident
  | _ => return false

/-- The rankings of the guidance token `t`, `heuristic:` (spaces only before them, as Tamarin's
`char ':' *> skipMany (char ' ')`) or `heuristic=` (any white space, as after Tamarin's
`opEqual`). -/
def rankingsOf (cs : Array Char) (t : Token) : P (Array Ranking) := do
  let k := blanks cs (t.pos + "heuristic".length)
  let start := if t.val == "heuristic:" then skipSpaces cs (k + 1) else blanks cs (k + 1)
  match scanRankings cs start with
  | .ok (rs, _) => return rs
  | .error e => throw e

/-- `[sources, reuse, …]` after a lemma name: proof-search hints, accepted; whether `reuse`,
`sources` and `use_induction` are among them, the lemmas `hide_lemma=…` names, and the rankings of
the first `heuristic=…`, as Tamarin takes it (`lemmaAttribute`,
`lib/theory/src/Theory/Text/Parser/Lemma.hs`). -/
def pLemmaAttrs (cs : Array Char) : P LemmaAttrs := do
  discard (expectSym "[")
  let mut attrs : LemmaAttrs := {}
  repeat
    let t ← peek
    if t.kind == .guidance && t.val == "heuristic=" then
      discard advance
      let rs ← rankingsOf cs t
      modify fun s => { s with guidanceAt := s.guidanceAt.push t.pos }
      if attrs.heuristic.isNone then attrs := { attrs with heuristic := some rs }
    else
      let a ← expectIdent "a lemma attribute"
      match a.val with
      | "reuse" => attrs := { attrs with reuse := true }
      | "sources" => attrs := { attrs with sources := true }
      | "use_induction" => attrs := { attrs with useInduction := true }
      | "hide_lemma" =>
          discard (expectSym "=")
          let h ← expectIdent "a value for `hide_lemma`"
          attrs := { attrs with hidden := attrs.hidden.push h.val }
      | "heuristic" => failAt a "expected `=` and a ranking after the attribute `heuristic`"
      | _ => failAt a s!"unsupported lemma attribute `{a.val}`"
    if isSym (← peek) "," then discard advance else break
  discard (expectSym "]")
  return attrs

/-- A formula `"φ"`, of a `what`: the formula and its string token.  The marks on its action
atoms are kept as those of `ctx?` (a lemma's), where it is given. -/
def pFormulaString (cs : Array Char) (what : String)
    (ctx? : Option (MarkPlace × String) := none) : P (Fml × Token) := do
  let s ← peek
  unless s.kind == .str do failAt s s!"expected the {what}'s formula `\"…\"`, found {describe s}"
  discard advance
  let toks ← match lexFrom cs s.stop s.pos #[] with
    | .ok toks => pure toks
    | .error e => throw e
  match (fIff <* (do
        let t ← peek
        unless t.kind == .eof do failAt t s!"unexpected {describe t} in the formula")).run
      { toks, markCtx := ctx? } with
    | .ok (f, st) =>
        modify fun o => { o with marks := o.marks ++ st.marks, annotated := o.annotated ++ st.annotated }
        return (f, s)
    | .error e => throw e

/-- `restriction NAME: "φ"`, after `restriction` (or `axiom`). -/
def pRestriction (cs : Array Char) : P RestrictionDecl := do
  let name ← expectIdent "a restriction name"
  let t ← peek
  if isSym t "[" then
    failAt t "restriction attributes (`[left]`, `[right]`, `[both]`) are for observational \
      equivalence, which the reader does not read"
  discard (expectSym ":")
  let (formula, s) ← pFormulaString cs "restriction"
  return { name := name.val, pos := name.pos, formula, source := s.val }

/-- `lemma NAME[attrs]: [all-traces | exists-trace] "φ"`, after `lemma`. -/
def pLemma (cs : Array Char) : P LemmaDecl := do
  let name ← expectIdent "a lemma name"
  let attrs ← if isSym (← peek) "[" then pLemmaAttrs cs else pure {}
  discard (expectSym ":")
  let mut existsTrace := false
  let q ← peek
  if isKw q "all" || isKw q "exists" then
    discard advance
    let d ← expectSym "-"
    let w ← if isKw q "all" then expectKw "traces" else expectKw "trace"
    existsTrace := isKw q "exists"
    -- one word, as in Tamarin: no space or comment inside `all-traces`, `exists-trace`
    unless q.stop == d.pos && d.stop == w.pos do
      failAt q s!"expected `{q.val}-{w.val}` written as one word"
  let (formula, s) ← pFormulaString cs "lemma" (some (.lemma, name.val))
  -- A proof script (`simplify`, `solve( … )`, `case …`, `qed`, `by sorry`, as in the files
  -- `tamarin-prover` saves) is Tamarin's proof, not part of the model: skip it.
  while !(← atItemStart) do discard advance
  return { name := name.val, pos := name.pos, existsTrace, formula, source := s.val,
           reuse := attrs.reuse, sources := attrs.sources, hidden := attrs.hidden,
           useInduction := attrs.useInduction, heuristic := attrs.heuristic }

/-- The constants of the items read so far: the nullary function symbols the builtins and
`functions:` declare, and the equational builtins' constants. -/
def constsOf (items : Array Syntax) : List String := Id.run do
  let mut cs : List String := []
  for it in items do
    if it.getKind == ``itemBuiltin then
      for b in it[2].getSepArgs do
        let name := builtinNameOf b
        if let some (syms, _) := signatureBuiltin name then
          cs := cs ++ (syms.filter (·.2 == 0)).map (·.1)
        if let some (syms, consts) := equationalBuiltin name then
          cs := cs ++ consts ++ (syms.filter (·.2 == 0)).map (·.1)
    else if it.getKind == ``itemFuncs then
      for fd in it[2].getSepArgs do
        if fd[2].isNatLit? == some 0 then cs := idName fd[0] :: cs
  return cs

/-- A whole theory: `theory NAME begin … end`. -/
def pTheory (cs : Array Char) : P Theory := do
  discard (expectKw "theory")
  let name ← expectIdent "the theory's name"
  let b ← peek
  if isKw b "configuration" then failAt b "`configuration:` is not supported"
  discard (expectKw "begin")
  let mut items : Array Syntax := #[]
  let mut lemmas : Array LemmaDecl := #[]
  let mut restrictions : Array RestrictionDecl := #[]
  let mut notes : Array ReadError := #[]
  -- the preprocessor: the flags `#define` defined, and the branches being read, innermost
  -- first: `true` for the part before `#else`, `false` for the part after it
  let mut flags : List String := []
  let mut branches : List Bool := []
  -- the model's guidance for Tamarin's search: its `heuristic:` line and its `tactic:` blocks
  let mut heuristic : Option (Array Ranking) := none
  let mut tactics : Array TacticBlock := #[]
  repeat
    let t ← peek
    if isKw t "end" then break
    if t.kind == .guidance then
      discard advance
      modify fun s => { s with guidanceAt := s.guidanceAt.push t.pos }
      match t.val with
      | "heuristic:" =>
          -- as in Tamarin (`liftedAddHeuristic`): one default heuristic per theory
          if heuristic.isSome then failAt t "a second `heuristic:`: a theory has one"
          heuristic := some (← rankingsOf cs t)
      | "tactic:" =>
          let blk ← match scanTactic cs t.pos with
            | .ok (b, _) => pure b
            | .error e => throw e
          if tactics.any (·.name == blk.name) then failAt t s!"a second tactic `{blk.name}`"
          tactics := tactics.push blk
      | _ => failAt t "the attribute `heuristic=` is a lemma's, after its name: `lemma l \
          [heuristic=…]: …`"
      continue
    if isSym t "#" then
      let d ← peekAt 1
      let some name := (if isDirective t d then directiveNames.find? (d.val.startsWith ·)
          else none)
        | failAt t "expected an item or `end`, found `#`: the preprocessor's directives are \
            `#ifdef`, `#else`, `#endif`, `#define` and `#include`"
      unless d.val == name do
        failAt d s!"Tamarin's preprocessor reads `#{d.val}` as `#{name} \
          {d.val.drop name.length}`: not supported"
      discard advance
      discard advance
      match d.val with
      | "define" => flags := (← pFlagName) :: flags
      | "ifdef" =>
          if ← pFlagOr flags then branches := true :: branches
          else if ← skipBranch cs false then branches := false :: branches
      | "else" =>
          match branches with
          | true :: rest =>
              discard (skipBranch cs true)
              branches := rest
          | false :: _ => failAt t "a second `#else` for one `#ifdef`"
          | [] => failAt t "`#else` without `#ifdef`"
      | "endif" =>
          match branches with
          | _ :: rest => branches := rest
          | [] => failAt t "`#endif` without `#ifdef`"
      | _ => failAt t "`#include` is not supported: the reader reads a single file"
      continue
    unless t.kind == .ident do failAt t s!"expected an item or `end`, found {describe t}"
    if let some why := unsupportedItem t.val then failAt t s!"`{t.val}`: {why}"
    discard advance
    match t.val with
    | "builtins" =>
        let c ← expectSym ":"
        let names ← sepBy1 do
          let b ← expectIdent "a builtin name"
          let mut groups := #[]
          while isSym (← peek) "-" do
            let d ← advance
            groups := groups.push (mkNullNode #[atomOf d, identOf (← expectIdent "a name")])
          return mkNode ``builtinName #[identOf b, mkNullNode groups]
        items := items.push (mkNode ``itemBuiltin #[atomOf t, atomOf c, commaSep names])
    | "functions" =>
        let c ← expectSym ":"
        let decls ← sepBy1 do
          let f ← expectIdent "a function symbol"
          let sl ← expectSym "/"
          let n ← peek
          unless n.kind == .num do failAt n s!"expected an arity, found {describe n}"
          discard advance
          if isSym (← peek) "[" then
            failAt (← peek) "function attributes (`[private]`, `[destructor]`) are not supported"
          return mkNode ``funcDeclStx #[identOf f, atomOf sl, Syntax.mkNumLit n.val (infoOf n)]
        items := items.push (mkNode ``itemFuncs #[atomOf t, atomOf c, commaSep decls])
    | "equations" =>
        if isSym (← peek) "[" then
          failAt (← peek) "equation attributes (`[convergent]`) are not supported"
        let c ← expectSym ":"
        let eqs ← sepBy1 do
          let l ← pTerm
          let e ← expectSym "="
          return mkNode ``eqStx #[l, atomOf e, ← pTerm]
        items := items.push (mkNode ``itemEqs #[atomOf t, atomOf c, commaSep eqs])
    | "rule" =>
        let (rule, restrs) ← pRule cs (constsOf items) t
        items := items.push (mkNode ``itemRule #[rule])
        restrictions := restrictions ++ restrs
    | "restriction" | "axiom" =>
        if t.val == "axiom" then
          notes := notes.push (t.pos, "`axiom` is Tamarin's retired spelling of `restriction`, \
            read as one (Tamarin warns about it)")
        restrictions := restrictions.push (← pRestriction cs)
    | "lemma" => lemmas := lemmas.push (← pLemma cs)
    | "section" | "text" =>
        let b ← peek
        unless b.kind == .text do failAt b s!"expected `{t.val}\{* … *}`"
        discard advance
    | other => failAt t s!"unexpected `{other}`: expected an item or `end`"
  unless branches.isEmpty do failAt (← peek) "`#ifdef` without `#endif`"
  discard (expectKw "end")
  let e ← peek
  unless e.kind == .eof do failAt e s!"unexpected {describe e} after the theory's `end`"
  -- as in Tamarin, two restrictions of one name are an error, an embedded one's included
  for r in restrictions, k in [0:restrictions.size] do
    if restrictions[:k].toArray.any (·.name == r.name) then
      throw (r.pos, s!"a second restriction named `{r.name}`")
  let st ← get
  return { name := name.val, items, lemmas, restrictions, notes, annotated := st.annotated,
           heuristic, tactics, marks := st.marks, guidanceAt := st.guidanceAt }

/-- Read a whole `.spthy` file. -/
def readTheory (cs : Array Char) : Except ReadError Theory := do
  let toks ← lexFrom cs cs.size 0 #[]
  (pTheory cs).run' { toks }

/-! ## Lemma statements -/

/-- The variables bound at a point of a formula, innermost first: message variables and
timepoints, each with its identifier. -/
structure Env where
  msgs : List (String × Nat) := []
  nodes : List (String × Nat) := []

/-- The `TraceFormula` term of a lemma's term: every variable must be a message variable some
quantifier binds (or a declared constant), and no symbol may be reducible, that is head an
equation (a destructor such as `sdec`, or a ground equation's head such as `verify`), since
Tamarin's wellformedness check allows only irreducible symbols in formulas. -/
def genLemmaTerm (env : Env) (stx : Syntax) (what : String := "lemma") : GenM String := do
  let t ← get
  for n in collectKind ``freshT stx ++ collectKind `tamt.pseudo.antiquot stx do
    let x := s!"{n[0].getAtomVal}{(if n.getKind == ``freshT then n[1] else n[2]).getId}"
    throwErrorAt n "tamarin_theory_file: `{x}` is not bound: a {what} quantifies over message \
      variables `x` (Tamarin's wellformedness check)"
  for n in collectKind ``varT stx do
    let x := idName n[0]
    unless t.constIdents.contains x || env.msgs.any (·.1 == x) do
      if env.nodes.any (·.1 == x) then
        throwErrorAt n "tamarin_theory_file: `{x}` is a timepoint, not a message"
      throwErrorAt n "tamarin_theory_file: the variable `{x}` is not bound by a quantifier"
  for n in collectKind ``appT stx do
    let f := idName n[0]
    if t.destructors.contains f || t.groundHeads.contains f then
      throwErrorAt n[0] "tamarin_theory_file: the reducible function symbol `{f}` in a {what}: \
        Tamarin's wellformedness check allows only irreducible function symbols in formulas"
  let vars : Std.HashMap String Nat :=
    env.msgs.reverse.foldl (fun m (x, k) => m.insert x k) {}
  let before := t.funOrder.size
  let s ← genTerm {} vars stx
  unless (← get).funOrder.size == before do
    throwErrorAt stx "tamarin_theory_file: a tuple in a {what}, but the theory has no `pair`"
  return s

def timeIdOf (env : Env) (r : NodeRef) : GenM Nat := do
  match env.nodes.find? (·.1 == r.name) with
  | some (_, k) => return k
  | none =>
      throwErrorAt (refAt r.pos) "tamarin_theory_file: the timepoint `#{r.name}` is not bound \
        by a quantifier"

/-- How a formula is generated: for a lemma or a restriction (`what`, which errors name); with
`placeholder`, an action no rule has is read as the attacker's knowledge of each of its arguments at
its time point (`K(t₁) @ #i ∧ … ∧ ⊤`, or `K('·') @ #i` without arguments), which guards the same
variables, as the formula for Tamarin's guardedness check only. -/
structure FmlOpts where
  what : String := "lemma"
  placeholder : Bool := false

/-- The `TraceFormula` term of a lemma formula.  `nv`/`nt` are the next free message and
timepoint identifiers: a quantifier block gives its binders the next ones, in order, and the
formulas below it continue from there; the two sides of a connective start from the same
values.  This is `tamarinProperty`'s numbering; the term may still differ from
`tamarinProperty`'s in how `&` and `|` nest and in the order of a block's binders (see the module
documentation). -/
partial def genFml (o : FmlOpts) (env : Env) (nv nt : Nat) : Fml → GenM String
  | .tt => return "TraceFormula.tt"
  | .ff => return "TraceFormula.ff"
  | .action name bang args time pos => do
      let t ← get
      let tid ← timeIdOf env time
      let argStrs ← args.mapM (genLemmaTerm env · o.what)
      let pat ←
        if name == "K" || name == "KU" then do
          if bang && name == "K" then
            throwErrorAt (refAt pos) "tamarin_theory_file: `!K` is not an action; write `K(t)`"
          unless argStrs.size == 1 do
            throwErrorAt (refAt pos) s!"tamarin_theory_file: `{name}` takes one argument"
          pure s!"GActionPattern.{name} ({argStrs[0]!})"
        else do
          if bang then
            throwErrorAt (refAt pos) s!"tamarin_theory_file: `!{name}` in a {o.what}: only the \
              attacker's `!KU` is written with `!`"
          match t.actArity.get? name with
          | none =>
              if o.placeholder then
                let ks := if argStrs.isEmpty then #["GActionPattern.K (.const \"·\")"]
                  else argStrs.map (s!"GActionPattern.K ({·})")
                return ks.foldr (init := "TraceFormula.tt") fun k acc =>
                  s!"(TraceFormula.and (TraceFormula.action ({k}) ⟨{tid}⟩) {acc})"
              throwErrorAt (refAt pos) s!"tamarin_theory_file: the {o.what} refers to the action \
                `{name}`, which no rule of the theory has (Tamarin's wellformedness check)"
          | some n =>
              unless n == args.size do
                throwErrorAt (refAt pos) s!"tamarin_theory_file: the action `{name}` has arity \
                  {n} in the rules but {args.size} here"
          pure s!"GActionPattern.ProtoAction .{ctorId name} [{", ".intercalate argStrs.toList}]"
      return s!"(TraceFormula.action ({pat}) ⟨{tid}⟩)"
  | .less a b => do
      return s!"(TraceFormula.tLt ⟨{← timeIdOf env a}⟩ ⟨{← timeIdOf env b}⟩)"
  | .nodeEq a b => do
      return s!"(TraceFormula.tEq ⟨{← timeIdOf env a}⟩ ⟨{← timeIdOf env b}⟩)"
  | .termEq a b => do
      return s!"(TraceFormula.mEq ({← genLemmaTerm env a}) ({← genLemmaTerm env b}))"
  | .neg φ => do return s!"(TraceFormula.neg {← genFml o env nv nt φ})"
  | .and φ ψ => do
      return s!"(TraceFormula.and {← genFml o env nv nt φ} {← genFml o env nv nt ψ})"
  | .or φ ψ => do
      return s!"(TraceFormula.or {← genFml o env nv nt φ} {← genFml o env nv nt ψ})"
  | .imp φ ψ => do
      return s!"(TraceFormula.imp {← genFml o env nv nt φ} {← genFml o env nv nt ψ})"
  | .iff φ ψ => do
      let a ← genFml o env nv nt φ
      let b ← genFml o env nv nt ψ
      return s!"(TraceFormula.and (TraceFormula.imp {a} {b}) (TraceFormula.imp {b} {a}))"
  | .quant all bs body => do
      let mut env := env
      let mut nv := nv
      let mut nt := nt
      let mut ids : Array (Bool × Nat) := #[]
      for (x, isNode) in bs do
        if isNode then
          env := { env with nodes := (x.val, nt) :: env.nodes }
          ids := ids.push (true, nt)
          nt := nt + 1
        else
          env := { env with msgs := (x.val, nv) :: env.msgs }
          ids := ids.push (false, nv)
          nv := nv + 1
      let mut s ← genFml o env nv nt body
      for (isNode, k) in ids.reverse do
        s := if isNode then s!"(TraceFormula.{if all then "allT" else "exT"} ⟨{k}⟩ {s})"
          else s!"(TraceFormula.{if all then "allM" else "exM"} VarSort.msg ⟨{k}⟩ {s})"
      return s

/-- The actions a formula mentions, with their offsets. -/
def Fml.actions : Fml → List (String × Nat)
  | .action n _ _ _ p => [(n, p)]
  | .neg φ | .quant _ _ φ => φ.actions
  | .and φ ψ | .or φ ψ | .imp φ ψ | .iff φ ψ => φ.actions ++ ψ.actions
  | _ => []

/-- `¬ φ`, a constant folded. -/
def Fml.negate : Fml → Fml
  | .tt => .ff
  | .ff => .tt
  | φ => .neg φ

/-- `φ` with every atom of the actions `names` read as `F`, since no trace has them, and the
constants this makes folded where a connective or a quantifier (over a non-empty domain) has a
constant value: a formula with the same value on every trace of the model. -/
def Fml.dropActions (names : List String) : Fml → Fml
  | .action n b args t p => if names.contains n then .ff else .action n b args t p
  | .neg φ => (φ.dropActions names).negate
  | .and φ ψ => match φ.dropActions names, ψ.dropActions names with
    | .ff, _ | _, .ff => .ff
    | .tt, χ | χ, .tt => χ
    | φ, ψ => .and φ ψ
  | .or φ ψ => match φ.dropActions names, ψ.dropActions names with
    | .tt, _ | _, .tt => .tt
    | .ff, χ | χ, .ff => χ
    | φ, ψ => .or φ ψ
  | .imp φ ψ => match φ.dropActions names, ψ.dropActions names with
    | .ff, _ | _, .tt => .tt
    | .tt, χ => χ
    | φ, ψ => .imp φ ψ
  | .iff φ ψ => match φ.dropActions names, ψ.dropActions names with
    | .tt, χ | χ, .tt => χ
    | .ff, χ | χ, .ff => χ.negate
    | φ, ψ => .iff φ ψ
  | .quant all bs φ => match φ.dropActions names with
    | .tt => .tt
    | .ff => .ff
    | φ => .quant all bs φ
  | φ => φ

/-- Text to splice into a doc comment, every comment delimiter in it broken by a space: a
closing one would end the comment, an opening one start a nested one. -/
def noCommentDelims (s : String) : String :=
  (s.replace "-/" "- /").replace "/-" "/ -"

/-- A formula's text inside a doc comment: no comment delimiters, indented. -/
def docText (s : String) : String :=
  let s := noCommentDelims s
  "\n".intercalate ((s.splitOn "\n").map fun l => "    " ++ l.trimAscii.toString)

/-! ## The command -/

/-- Report an error raised while elaborating the file's items at the command, prefixed with
the `.spthy` line and column when it carries one. -/
def relocate (path : String) (cs : Array Char) (cmd : Syntax) (ex : Exception) :
    CommandElabM Exception :=
  match ex with
  | .error ref msg =>
      match ref.getPos? with
      | some p => return .error cmd (m!"{path}:{showPos cs p.byteIdx}: " ++ msg)
      | none => return .error cmd (m!"{path}: " ++ msg)
  | other => return other

/-- Whether the formula `src`, a `TraceFormula protocolSig` term of the theory being generated,
is guarded as Tamarin asks of a lemma and of a restriction (`TraceFormula.guardedB`, Tamarin's
`formulaToGuarded`), decided by the kernel. -/
def guardedFormula (src : String) : CommandElabM Bool := do
  let src := s!"TraceFormula.guardedB ({src} : TraceFormula protocolSig)"
  let stx ← match Parser.runParserCategory (← getEnv) `term src "<tamarin_theory_file>" with
    | .ok stx => pure stx
    | .error e => throwError "tamarin_theory_file: could not read the generated term:\n{src}\n\n\
        error: {e}"
  liftTermElabM do
    let e ← Term.elabTermEnsuringType stx (mkConst ``Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    match Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e) with
    | .ok v => return v.isConstOf ``Bool.true
    | .error _ => throwError "tamarin_theory_file: the kernel did not decide whether a \
        formula is guarded:\n{src}"

/-! ## Lemmas on `KU` and `KD` -/

/-- **The layers a lemma on `KU` or `KD` is restated on**, one per clause of the command. -/
inductive Restated where
  /-- `restating [l]`: over every trace of the registry's attacker, redundant ones included -/
  | everyTrace
  /-- `restating_non_redundant [l]`: over the model's non-redundant traces -/
  | nonRedundant
  deriving BEq, Inhabited

/-- The clause of the command that names a lemma restated on the layer. -/
def Restated.clause : Restated → String
  | .everyTrace => "restating"
  | .nonRedundant => "restating_non_redundant"

/-- The head of a statement on the layer, all-traces or exists-trace; under restrictions the
reader appends `Under` and puts the restrictions before the formula. -/
def Restated.head (allTraces : Bool) : Restated → String
  | .everyTrace => if allTraces then "ModuloTheory.Holds" else "ModuloTheory.Sat"
  | .nonRedundant =>
      if allTraces then "ModuloTheory.HoldsNonRedundant" else "ModuloTheory.SatNonRedundant"

/-- The layer, as the documentation of a statement on it names it. -/
def Restated.doc : Restated → String
  | .everyTrace => "over every trace of the registry's attacker, redundant ones included"
  | .nonRedundant => "over the model's non-redundant traces (its built-in criteria), Tamarin's \
      reading of `KU`"

/-- The formula mentions the attacker's facts `KU` or `KD`. -/
def Fml.mentionsKnowledge (φ : Fml) : Bool :=
  φ.actions.any fun (n, _) => n == "KU" || n == "KD"

/-- `restating [l₁, …]`: the lemmas `lᵢ`, on `KU` or `KD`, stated over every trace of the
registry's attacker. -/
syntax restatingClause := &" restating " "[" ident,* "]"

/-- `restating_non_redundant [l₁, …]`: the lemmas `lᵢ`, on `KU` or `KD`, stated over the
model's non-redundant traces. -/
syntax restatingNonRedundantClause := &" restating_non_redundant " "[" ident,* "]"

/-- A clause of the command, read: its layer, its syntax, and the identifiers it names. -/
structure ClauseRead where
  layer : Restated
  stx : Syntax
  names : Array Syntax

/-- A lemma's name as the command writes it: as it is, or `«l»` where it is a Lean keyword. -/
def lemmaIdent (env : Environment) (name : String) : String :=
  if ((Parser.getTokenTable env).find? name).isSome then s!"«{name}»" else name

/-- **The command rewritten** with its clauses (`clauses`, in their order, each with the names it
keeps), and the names `add` appended to the clause of `target`, or in a clause of its own after
them where the command has none.  `lit` is the path's string literal as written. -/
def rewriteCommand (env : Environment) (lit : String) (clauses : Array (Restated × Array String))
    (target : Restated) (add : Array String) : String := Id.run do
  let render (layer : Restated) (names : Array String) : String :=
    s!" {layer.clause} [{", ".intercalate (names.toList.map (lemmaIdent env))}]"
  let mut out := s!"tamarin_theory_file {lit}"
  for (layer, names) in clauses do
    out := out ++ render layer (if layer == target then names ++ add else names)
  unless clauses.any (·.1 == target) do out := out ++ render target add
  return out

/-- **Check the clauses against the file's lemmas**, and give the layer of each lemma a clause
names.  Each of these is an error: two clauses of one kind; a name that is no lemma of the file,
whose lemma mentions neither `KU` nor `KD`, or that the clauses name twice; and a lemma on `KU` or
`KD` that no clause names.  The last is reported at the command, with a suggestion per clause that
rewrites the command with all such lemmas named there (`restating_non_redundant` first). -/
def checkRestated (rel : String) (cs : Array Char) (cmd : Syntax) (lit : String)
    (clauses : Array ClauseRead) (lemmas : Array LemmaDecl) :
    CommandElabM (Std.HashMap String Restated) := do
  let env ← getEnv
  let mut bad := false
  let mut layers : Std.HashMap String Restated := {}
  let mut kept : Array (Restated × Array String) := #[]
  for c in clauses, k in [0:clauses.size] do
    if clauses[:k].toArray.any (·.layer == c.layer) then
      logErrorAt c.stx m!"tamarin_theory_file: a second `{c.layer.clause}` clause; name its \
        lemmas in the first"
      bad := true
      continue
    let mut names := #[]
    for id in c.names do
      let n := id.getId.toString (escape := false)
      match lemmas.find? (·.name == n) with
      | none =>
          logErrorAt id m!"tamarin_theory_file: `{rel}` has no lemma `{n}`"
          bad := true
      | some l =>
          if !l.formula.mentionsKnowledge then
            logErrorAt id m!"tamarin_theory_file: the lemma `{n}` ({rel}:{showPos cs l.pos}) \
              mentions neither `KU` nor `KD`, so it is stated against the textbook attacker: a \
              clause names lemmas on `KU` or `KD` only"
            bad := true
          else if let some other := layers.get? n then
            logErrorAt id m!"tamarin_theory_file: the lemma `{n}` is named twice{if other == c.layer
              then m!" in `{c.layer.clause}`" else m!", in `{other.clause}` and in \
              `{c.layer.clause}`: it is stated on one layer"}"
            bad := true
          else
            layers := layers.insert n c.layer
            names := names.push n
    kept := kept.push (c.layer, names)
  -- the lemmas on `KU` or `KD` that no clause names
  let missing := lemmas.filter fun l => l.formula.mentionsKnowledge && !layers.contains l.name
  unless missing.isEmpty do
    let add := missing.map (·.name)
    let list := missing.toList.map fun l => m!"\n  {rel}:{showPos cs l.pos}: `{l.name}`"
    let suggestion (layer : Restated) : Lean.Meta.Hint.Suggestion :=
      { suggestion := .string (rewriteCommand env lit kept layer add)
        diffGranularity := .none
        postInfo? := some s!"  -- {layer.doc}" }
    let hint ← liftCoreM <| MessageData.hint
      (if missing.size == 1 then m!"name it in a clause:" else m!"name them in one clause:")
      #[suggestion .nonRedundant, suggestion .everyTrace] (ref? := some cmd)
    let (subject, them) := if missing.size == 1 then ("a lemma mentions", "it")
      else ("these lemmas mention", "them")
    logErrorAt cmd (m!"{rel}: tamarin_theory_file: {subject} the attacker's facts `KU` or \
      `KD`, which Tamarin evaluates over its normal dependency graphs, and no clause of the \
      command names {them}:" ++ MessageData.joinSep list "" ++
      m!"\nThe reader states no lemma on `KU` or `KD` against the textbook attacker.  \
      `restating_non_redundant [l]` states `l` {Restated.nonRedundant.doc}; `restating [l]` \
      states it {Restated.everyTrace.doc}." ++ hint)
    bad := true
  if bad then throwAbortCommand
  return layers

/-! ## The model's guidance, emitted, and what `certify_theory` reads -/

/-- The Lean term of a ranking. -/
def Ranking.term : Ranking → String
  | .builtin c => s!".builtin '{c}'"
  | .oracle smart path =>
      s!".oracle {smart} {match path with | some p => s!"(some {p.quote})" | none => "none"}"
  | .tactic n => s!".tactic {n.quote}"

/-- The Lean term of a list of rankings. -/
def rankingsTerm (rs : Array Ranking) : String :=
  s!"[{", ".intercalate (rs.toList.map Ranking.term)}]"

/-- The Lean term of an optional string. -/
def optStringTerm : Option String → String
  | some x => s!"(some {x.quote})"
  | none => "none"

/-- The Lean term of a `prio:` or `deprio:` clause. -/
def TacticClause.term (c : TacticClause) : String :=
  s!"\{ ranking := {optStringTerm c.ranking}, tests := [{", ".intercalate (c.tests.map (·.quote))}] }"

/-- The Lean term of a `tactic:` block. -/
def TacticBlock.term (b : TacticBlock) : String :=
  s!"\{ name := {b.name.quote}, presort := {optStringTerm b.presort}, \
    prio := [{", ".intercalate (b.prio.map (·.term))}], \
    deprio := [{", ".intercalate (b.deprio.map (·.term))}] }"

/-- The Lean term of a fact mark. -/
def FactMark.term (m : FactMark) : String :=
  let place := match m.place with
    | .premise => "premise" | .action => "action" | .conclusion => "conclusion" | .lemma => "lemma"
  s!"\{ place := .{place}, owner := {m.owner.quote}, index := {m.index}, fact := {m.fact.quote}, \
    first := {m.first} }"

/-- **The definition `guidance`** of a theory that gives Tamarin's search any guidance: its
`heuristic:` line, its lemmas' `heuristic=`, its `tactic:` blocks and its fact marks, as written
(`Spthy.Guidance`); `none` for a theory that gives none. -/
def guidanceDef (rel : String) (thy : Theory) : Option String :=
  let lemmas := thy.lemmas.filterMap fun l => l.heuristic.map (l.name, ·)
  if thy.heuristic.isNone && lemmas.isEmpty && thy.tactics.isEmpty && thy.marks.isEmpty then none
  else some <|
    s!"/-- The guidance `{noCommentDelims rel}` gives Tamarin's proof search, as written: its \
      `heuristic:` line, its lemmas' `heuristic=…`, its `tactic:` blocks and its fact marks \
      `[+]` and `[-]`.  No ranking here reads it; it is data for a ranking that ports it \
      (`Tamalean.Core.Frontend.Spthy.Guidance.rankingOf`). -/\n" ++
    s!"def guidance : Tamalean.Core.Frontend.Spthy.Guidance where\n" ++
    s!"  heuristic := {rankingsTerm (thy.heuristic.getD #[])}\n" ++
    s!"  lemmas := [{", ".intercalate (lemmas.toList.map fun (n, rs) =>
      s!"({n.quote}, {rankingsTerm rs})")}]\n" ++
    s!"  tactics := [{", ".intercalate (thy.tactics.toList.map (·.term))}]\n" ++
    s!"  marks := [{", ".intercalate (thy.marks.toList.map (·.term))}]"

/-- What `certify_theory` needs to know of a lemma of a `.spthy` file (`theoryInfoExt`). -/
structure LemmaInfo where
  name : String
  existsTrace : Bool
  sources : Bool
  useInduction : Bool
  /-- the clause of the command that restates it (`restating_non_redundant`, `restating`), if
  one does -/
  restated : Option String := none
  /-- the lemmas of its list `NAME.Lemmas.l.reused`, by name; `none` for a restated lemma, which
  has no list -/
  reused : Option (Array String) := none
  deriving Inhabited

/-- **What `certify_theory` needs to know of a theory read from a `.spthy` file**: its namespace,
the file as the command named it, whether it has restrictions, and its lemmas, in the order of
the file. -/
structure TheoryInfo where
  name : Name
  file : String
  restricted : Bool
  lemmas : Array LemmaInfo
  deriving Inhabited

/-- The theories `tamarin_theory_file` read, by their namespace.  An entry is added when a module
reads a file, and an imported module's entries are read with it. -/
initialize theoryInfoExt :
    SimplePersistentEnvExtension TheoryInfo (NameMap TheoryInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.name r
    addImportedFn := fun mods =>
      mods.foldl (fun m rs => rs.foldl (fun m r => m.insert r.name r) m) {}
  }

/-- `tamarin_theory_file "model.spthy" [restating [l, …]] [restating_non_redundant [l, …]]` —
the theory in a Tamarin file, read with Tamarin's syntax; the path is relative to the directory
of the Lean file.  A lemma on `KU` or `KD` is stated only on the layer a clause names (in either
order, each optional).  See the module documentation. -/
syntax (name := theoryFileStx) "tamarin_theory_file " str
  (restatingClause <|> restatingNonRedundantClause)* : command

/-- The command's work (`elabTheoryFile`, which times it under `tamalean.timing`). -/
def elabTheoryFileCore (stx : Syntax) : CommandElabM Unit := do
      let p : TSyntax `str := ⟨stx[1]⟩
      let clauses : Array ClauseRead := stx[2].getArgs.map fun c =>
        { layer := if c.getKind == ``restatingNonRedundantClause then .nonRedundant
            else .everyTrace
          stx := c, names := c[2].getSepArgs }
      let rel := p.getString
      let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
      let path : System.FilePath :=
        if (System.FilePath.mk rel).isAbsolute then rel else dir / rel
      let text ← try IO.FS.readFile path
        catch e => throwError "tamarin_theory_file: cannot read `{rel}`: {e.toMessageData}"
      let cs := text.toList.toArray
      let thy ← match readTheory cs with
        | .ok thy => pure thy
        | .error (pos, msg) => throwError "{rel}:{showPos cs pos}: tamarin_theory_file: {msg}"
      let cmd ← getRef
      -- the layer of each lemma on `KU` or `KD`, which a clause must name
      let layers ← checkRestated rel cs cmd p.raw[0].getAtomVal clauses thy.lemmas
      let at_ (p : Nat) : String := s!"{rel}:{showPos cs p}: tamarin_theory_file"
      for (p, msg) in thy.notes do logInfo m!"{at_ p}: {msg}"
      -- Tamarin's `[+]` and `[-]` order its proof search; no ranking here reads them
      if let some p := thy.annotated[0]? then
        logWarning m!"{at_ p}: the fact annotations `[+]` and `[-]` ({thy.annotated.size} in the \
          file) are kept as data (`{thy.name}.guidance`), and no ranking here reads them, \
          `tamarinSmart` included: they order Tamarin's proof search, so a search on this model \
          is not at equal guidance with Tamarin's"
      -- the model's `heuristic:`, `tactic:` and `heuristic=`: Tamarin's guidance, kept as data
      if let some p := thy.guidanceAt[0]? then
        let ranked := (thy.lemmas.filter (·.heuristic.isSome)).size
        let parts := (if thy.heuristic.isSome then ["`heuristic:`"] else []) ++
          (if thy.tactics.isEmpty then [] else
            [s!"{thy.tactics.size} `tactic:` block{if thy.tactics.size == 1 then "" else "s"}"]) ++
          (if ranked == 0 then [] else
            [s!"`heuristic=` on {ranked} lemma{if ranked == 1 then "" else "s"}"])
        logInfo m!"{at_ p}: the guidance the model gives Tamarin's proof search \
          ({", ".intercalate parts}) is kept as data (`{thy.name}.guidance`), and no ranking here \
          reads it: `certify` ranks by its `ranked_by` clause or by the model's \
          `DefaultHeuristic` (Tamarin's smart ranking), so a search on this model is not at equal \
          guidance with Tamarin's"
      -- a warning about the items, at the command, with the file's line and column
      let warnAt (stx : Syntax) (msg : MessageData) : CommandElabM Unit :=
        logWarningAt cmd <| match stx.getPos? with
          | some p => m!"{rel}:{showPos cs p.byteIdx}: " ++ msg
          | none => m!"{rel}: " ++ msg
      -- each restriction: the formula Tamarin's guardedness check reads, the actions it names that
      -- no rule has, and the formula it is read as
      let restrs : GenM (Array (RestrictionDecl × String × List (String × Nat) × Fml × String)) :=
        thy.restrictions.mapM fun r => do
          let t ← get
          let unknown := r.formula.actions.filter fun (n, _) =>
            n != "K" && n != "KU" && !t.actArity.contains n
          let check ← genFml { what := "restriction", placeholder := true } {} 0 0 r.formula
          let φ := if unknown.isEmpty then r.formula
            else r.formula.dropActions (unknown.map (·.1))
          return (r, check, unknown, φ, ← genFml { what := "restriction" } {} 0 0 φ)
      -- the restrictions, emitted by `elabTheory` after the signature and before the model, which
      -- holds them: each must be guarded, as Tamarin requires
      let emitRestrictions (tables : Tables) : CommandElabM Bool := withRef cmd do
        if thy.restrictions.isEmpty then return false
        let (rdefs, _) ← withRef .missing do
          try restrs.run tables catch ex => throw (← relocate rel cs cmd ex)
        for (r, check, _) in rdefs do
          unless ← guardedFormula check do
            emitCmd s!"end {ctorId thy.name}"
            throwError "{at_ r.pos}: the restriction `{r.name}` is not guarded, as Tamarin \
              requires (`formulaToGuarded`)"
        let mut kept : Array String := #[]
        emitCmd "namespace Restrictions"
        for (r, _, unknown, φ, φStr) in rdefs do
          for (n, p) in unknown do
            logInfo m!"{at_ p}: the restriction `{r.name}` names the action `{n}`, which no rule \
              of the theory has, so that no trace has it: it is read with `F` in place of its \
              atoms{if φ matches .tt then ", holds on every trace, and is left out of \
              `restrictions`" else ""} (Tamarin accepts such a restriction, with at most a \
              warning)"
          let what := match r.ofRule with
            | some rule => s!"`{noCommentDelims rel}`, restriction `{r.name}`, embedded in rule \
                `{rule}` as `_restrict(φ)` and desugared as Tamarin does (`{r.name}(…)` appended \
                to the rule's actions), with `φ`"
            | none => s!"`{noCommentDelims rel}`, restriction `{r.name}`"
          emitCmd (s!"/-- {what}:\n\n{docText r.source}\n-/\n" ++
            s!"def {ctorId r.name} : TraceFormula protocolSig :=\n  {φStr}")
          unless φ matches .tt do kept := kept.push s!"Restrictions.{ctorId r.name}"
        emitCmd "end Restrictions"
        emitCmd (s!"/-- The restrictions of `{noCommentDelims rel}`: the theory's traces are \
            those of the model on which they all hold (`ModuloTheory.AdmittedTraces`), and its \
            lemmas are stated over them. -/\n" ++
          s!"def restrictions : List (TraceFormula protocolSig) :=\n  \
            [{", ".intercalate kept.toList}]")
        return true
      let tables ← withRef .missing <|
        elabTheory (.mkSimple thy.name) thy.items (relocate rel cs cmd) warnAt emitRestrictions
      let restricted := !thy.restrictions.isEmpty
      let names := ", ".intercalate (thy.restrictions.toList.map (s!"`{·.name}`"))
      -- each lemma: the formula Tamarin's guardedness check reads, the statement's formula,
      -- whether `KD` atoms are read as `F`, and the statement
      let stmts : GenM (Array (LemmaDecl × String × String × Bool × String)) :=
        thy.lemmas.mapM fun l => do
          let layer? := layers.get? l.name
          -- a restated lemma's `KD(t) @ #i` is read as `F`: no rule logs the action `KD`, as in
          -- Tamarin; an action no rule has is an error as in any lemma
          let kd := layer?.isSome && l.formula.actions.any (·.1 == "KD")
          if kd then
            let t ← get
            if let some (n, p) := l.formula.actions.find? fun (n, _) =>
                !["K", "KU", "KD"].contains n && !t.actArity.contains n then
              throwErrorAt (refAt p) s!"tamarin_theory_file: the lemma refers to the action \
                `{n}`, which no rule of the theory has (Tamarin's wellformedness check)"
          let φ ← genFml {} {} 0 0 (if kd then l.formula.dropActions ["KD"] else l.formula)
          let check ← if kd then genFml { placeholder := true } {} 0 0 l.formula else pure φ
          let (kind, allTraces) := if l.existsTrace then ("exists-trace", false)
            else ("all-traces", true)
          -- against the textbook attacker, as `tamarinProperty` states a lemma, or, for a lemma on
          -- `KU` or `KD`, on the layer its clause names; under the theory's restrictions, if it
          -- has any
          let named := ["KU", "KD"].filter fun f => l.formula.actions.any (·.1 == f)
          let facts := " and ".intercalate (named.map fun f => s!"`{f}`")
          let (stmt, reg, what) := match layer? with
            | some layer => (layer.head allTraces, "registry",
                s!"restated {layer.doc} (`{layer.clause}`), since it mentions {facts}, the \
                  attacker's facts as Tamarin's solver splits its knowledge, which no lemma \
                  against the textbook attacker mentions")
            | none => (if allTraces then "ModuloTheory.Holds" else "ModuloTheory.Sat",
                "(Tamalean.Core.GRuleRegistry.textbook registry)",
                "against the textbook attacker")
          let (under, stmt, rs) := if restricted then
              (s!", under the restrictions {names}", stmt ++ "Under", "restrictions\n    ")
            else ("", stmt, "")
          return (l, check, φ, kd, s!"/-- `{noCommentDelims rel}`, lemma `{l.name}` ({kind}), \
              {what}{under}:\n\n" ++
            s!"{docText l.source}\n-/\n" ++
            s!"abbrev {ctorId l.name} : Prop :=\n  {stmt}\n    {reg}\n    {rs}{φ}")
      -- for each lemma, the `[reuse]` all-traces lemmas before it that Tamarin reuses in its
      -- proof (`gatherReusableLemmas`, `lib/theory/src/CloseRule.hs:213-222`): the proof of a
      -- `[sources]` lemma reuses only the `[reuse]` lemmas that are `[sources]` lemmas too
      -- (`lemmaSourceKind lem <= kind`), and a lemma's `hide_lemma=l` leaves `l` out,
      -- `hide_lemma=ALL` every lemma.  A proof reuses them through `with NAME.Lemmas.l.reused`
      -- only.  Every lemma has the list, `[]` where it has none; a restated lemma, stated over
      -- another registry, has no list and is in none.
      let reusedNames : Std.HashMap String (Array String) := Id.run do
        let mut out := {}
        let mut before : Array LemmaDecl := #[]
        for l in thy.lemmas do
          if layers.contains l.name then continue
          let shown := before.filter fun b =>
            (!l.sources || b.sources) && !l.hidden.contains b.name && !l.hidden.contains "ALL"
          out := out.insert l.name (shown.map (·.name))
          if l.reuse && !l.existsTrace then before := before.push l
        return out
      let reused : Array String := Id.run do
        let mut out := #[]
        let mut before : Array LemmaDecl := #[]
        for l in thy.lemmas do
          if layers.contains l.name then continue
          let shown := before.filter fun b =>
            (!l.sources || b.sources) && !l.hidden.contains b.name && !l.hidden.contains "ALL"
          let how := if restricted then "each is added to the lemma's restrictions"
            else "each is seeded"
          out := out.push (s!"/-- The `[reuse]` lemmas of `{noCommentDelims rel}` before \
              `{l.name}` that Tamarin reuses in its proof: `certify with \
              Lemmas.{ctorId l.name}.reused` reuses them, each with the theorem that proves it \
              ({how}). -/\n" ++
            s!"def {ctorId l.name}.reused : List Prop :=\n  \
              [{", ".intercalate (shown.map (ctorId ·.name)).toList}]")
          if l.reuse && !l.existsTrace then before := before.push l
        return out
      let (defs, _) ← withRef .missing do
        try stmts.run tables
        catch ex => throw (← relocate rel cs cmd ex)
      let guidance? := guidanceDef rel thy
      unless defs.isEmpty && guidance?.isNone do
        emitCmd s!"namespace {ctorId thy.name}"
        emitCmd "open Tamalean.Core Tamalean.Spec"
      -- Tamarin's wellformedness check reports an unguarded lemma (`checkGuarded`,
      -- `lib/theory/src/Theory/Tools/Wellformedness.hs:1064–1069`, for every lemma and
      -- restriction, line 1085), and its proof search requires a guarded formula
      -- (`formulaToGuarded_`, `lib/theory/src/Theory/Constraint/System/Guarded.hs:507–508`)
      for (l, check, _) in defs do
        unless ← guardedFormula check do
          emitCmd s!"end {ctorId thy.name}"
          throwError "{at_ l.pos}: the lemma `{l.name}` is not guarded, as Tamarin requires \
            (`formulaToGuarded`): every variable a quantifier binds must occur in an action \
            among the conjuncts of an `Ex`'s body or of an `All`'s antecedent, or be fixed by an \
            equality among them whose other side is guarded"
      -- Tamarin evaluates `KU` over its normal dependency graphs only, and an exists-trace
      -- statement against the textbook attacker is over every trace, so a trace that is not normal
      -- could witness it.  So an exists-trace lemma read under a restriction that mentions `KU`
      -- is refused, unless a clause names it: then the layer it is stated on is explicit.
      let kuRestriction := thy.restrictions.find? fun r => r.formula.actions.any (·.1 == "KU")
      for (l, _) in defs do
        if l.existsTrace && !layers.contains l.name then
          let why := "Tamarin evaluates `KU` over its normal dependency graphs only, and the \
            statement here is over every trace, so a trace that is not normal could witness it"
          if let some r := kuRestriction then
            emitCmd s!"end {ctorId thy.name}"
            throwError "{at_ l.pos}: the exists-trace lemma `{l.name}` is read under the \
              restriction `{r.name}`, which mentions `KU`: {why}.  State the restriction without \
              `KU`, or the lemma for all traces"
      for (l, _, _, kd, _) in defs do
        if kd then
          logInfo m!"{at_ l.pos}: the lemma `{l.name}` names `KD`, which no rule logs as an \
            action, as in Tamarin, so that no trace has it: it is read with `F` in place of \
            its atoms"
      unless defs.isEmpty do
        emitCmd "namespace Lemmas"
        for (_, _, _, _, d) in defs do emitCmd d
        for d in reused do emitCmd d
        emitCmd "end Lemmas"
      if let some d := guidance? then emitCmd d
      unless defs.isEmpty && guidance?.isNone do
        emitCmd s!"end {ctorId thy.name}"
      -- what `certify_theory` reads: the lemmas in the order of the file, with their attributes
      modifyEnv <| (theoryInfoExt.addEntry · {
        name := (← getCurrNamespace) ++ Name.mkSimple thy.name, file := rel, restricted
        lemmas := thy.lemmas.map fun l =>
          { name := l.name, existsTrace := l.existsTrace, sources := l.sources
            useInduction := l.useInduction, restated := (layers.get? l.name).map (·.clause)
            reused := reusedNames.get? l.name } })

@[command_elab theoryFileStx] def elabTheoryFile : CommandElab := fun stx => do
  -- the reader's outcome and time, under `tamalean.timing`
  Tamalean.Timing.timedCommand "tamarin_theory_file" (⟨stx[1]⟩ : TSyntax `str).getString "read"
    "rejected" do
    elabTheoryFileCore stx
    return none

end Tamalean.Core.Frontend.Spthy
