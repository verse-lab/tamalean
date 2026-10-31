module

public import Tamalean.Engine.Frontend.TamarinFrontend
public meta import Tamalean.Engine.Frontend.TamarinFrontend

/-!
# Reading a Tamarin `.spthy` file: `tamarin_theory_file`

`tamarin_theory_file "path/to/model.spthy"` reads a Tamarin theory file, so that the Lean
model *is* the file.  The path is relative to the directory of the Lean file containing the
command.  The command emits everything `tamarin_theory NAME … end` emits for the same theory
(the file's `theory NAME`), through the same elaborator (`Tamalean.Core.Frontend.elabTheory`),
and in addition one Lean statement per lemma, in `namespace NAME.Lemmas`:

* an all-traces lemma `lemma l: "φ"` becomes
  `abbrev l : Prop := ModuloTheory.Holds registry.withDestructorConstructions φ'`, the shape
  `tamarinProperty` produces, so a proof reads `theorem l : NAME.Lemmas.l := by certify`;
* an exists-trace lemma `lemma l: exists-trace "φ"` becomes
  `ModuloTheory.Sat registry.withDestructorConstructions φ'`.

Both are **against the full attacker**, which applies every function symbol, destructors
included, as Tamarin's attacker does (`registry.withDestructorConstructions`: the registry's
rules followed by a construction rule for every destructor symbol,
`Tamalean/Core/FullAttacker/Registry.lean`), and modulo the theory's equations.  The tactics
search and check against the registry's attacker, and take a lemma there through the bridge
(`ModuloTheory.holds_withDestructorConstructions_iff`), which applies to a formula whose value
a stuck term cannot change (`TraceFormula.stuckInvariantB`).  Of its conditions, the checks
below leave two open: the lemma must not mention `KU`, and an action must guard each of its
time points.  A lemma against the full attacker mentions the attacker through `K` only; one on
`KU` is read and stated as any other, and the tactics refuse it, with the ways to state it by
hand against the registry's attacker (over its non-redundant traces, Tamalean's counterpart of
Tamarin's reading of it, or over every trace).  An exists-trace lemma, and the negation of a lemma, are proved by
a trace of the registry's attacker, which is one of the full attacker's, whatever they mention.

`φ'` is the formula as a `TraceFormula`, built exactly as `tamarinProperty` builds it: the
binders of a quantifier block take the next free message and timepoint identifiers (counted
separately, from `0`, and inherited by the subformulas below the block); action atoms are
`TraceFormula.action`, `#i < #j` is `tLt`, `#i = #j` is `tEq`, `t = u` is `mEq`.  For a lemma
the `tamarinProperty` grammar can state, the two statements are the same term.

## What is read

The file is read with Tamarin's own lexical conventions: `//` and `/* … */` comments (block
comments nest, as in Tamarin) between any two tokens, inside a lemma's formula too, where a
`"` in a comment does not end the formula; `'…'` public names, `~x` fresh and `$x` public
variables, indexed variables `x.1`, `<a, b, c>` tuples, the brace form `f{t⃗}u` of a binary
symbol (`f(<t⃗>, u)`, or `f(t, u)` for one element, with `u` a term without infix operators:
`senc{m}k ^ x` is `senc(m, k) ^ x`), the rule arrows `-->` and `--[ … ]->`, `let … in`
blocks, and `XOR` or `⊕` for xor.  The accepted items are `builtins:`,
`functions:`, `equations:`, `rule` (also `rule (modulo E)`/`(modulo AC)`, as `tamarin-prover`
saves it) and `lemma`, and `section{* … *}` / `text{* … *}` blocks, which are documentation.
Tamarin's preprocessor is read as Tamarin reads it, between items and after a lemma's proof
script: `#ifdef` (with `not`, `&`, `|` and parentheses over flags), `#else`, `#endif` and
`#define`, with the flags of no `-D` option (see "The preprocessor" below).
What has no meaning for the model is accepted and skipped: the proof script after a lemma (in
the files `tamarin-prover` saves), fact annotations (`[+]`, `[-]`, `[no_precomp]`), the rule
attributes `color`/`colour` and `no_derivcheck`, and the lemma attributes `sources`, `reuse`,
`use_induction`, `hide_lemma=…` and `heuristic=…`.

Lemma formulas follow Tamarin's formula parser: `All`/`∀`, `Ex`/`∃` (a block of binders `x`
and `#i` ending in `.`, extending as far right as possible), `not`/`¬` on an atom, a
quantified formula or a parenthesized one, `&`/`∧` and `|`/`∨` (left-associative, `&`
tighter), `==>`/`⇒` (right-associative), `<=>`/`⇔` (read as the conjunction of both
implications), `T`/`⊤`, `F`/`⊥`, and the atoms `F(t⃗) @ #i` (also `@ i`), `#i < #j`
(also `i < j`), `#i = #j`, `t = u`.  `K(t) @ #i` is the attacker's knowledge action
(`GAction.K`), `KU(t) @ #i` (or `!KU`) its construction action; every other action must be
one some rule of the theory has, with the same arity.  `Fresh(n)` is no exception: as in
Tamarin, it is the theory's own protocol action (as in `minimal.spthy`, whose `I_1_send` logs
it), and an error if no rule has it.  The built-in action `GAction.Fresh` that the attacker's
`fr` rule logs, unlike Tamarin's Fresh rule, has no spelling in a `.spthy` file.

Several of the lemma checks of Tamarin's wellformedness check are errors here: a variable no
quantifier binds, a quantifier over fresh (`~x`) or public (`$x`) names, an action no rule has,
and a reducible function symbol in a term (the head of an equation: a destructor such as
`sdec` or `fst`, or a ground equation's head such as `verify`).

## What is not read

A construct the core cannot represent is an error naming it, never skipped: restrictions
(`restriction`, `axiom`), `last(#i)`, predicates (`predicates:` and predicate atoms), the
subterm relation (`<<`, `⊏`), macros, the nat sort (`%x`, `natural-numbers`), fresh constants
(`~'n'`), private and destructor function attributes, the builtins the frontend lacks,
`heuristic:`, `tactic:`, `options:`, `export`, processes (`process:`, top-level `let`),
equivalence lemmas and `#include`.  Errors are reported as
`path:line:column: message`, with the line and column of the `.spthy` file.

Lake does not see a file a command reads.  The library whose modules read `.spthy` files
declares them as its inputs in `lakefile.toml` (an `[[input_file]]` or `[[input_dir]]` target
listed in the library's `needs`), so that a change to one rebuilds that library's modules;
`Tamalean.Test` does this for `minimal.spthy` and its test fixtures.  A module that reads a
`.spthy` file from a library without such a declaration is not rebuilt when the file changes.
-/

public meta section

namespace Tamalean.Core.Frontend.Spthy

open Lean Lean.Elab Lean.Elab.Command Tamalean.Core.Frontend

/-! ## Tokens -/

/-- The kinds of token of Tamarin's concrete syntax. -/
inductive TokKind where
  | ident | quoted | str | num | sym | text | eof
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

/-- Lex `cs` from offset `i` to `stop` (exclusive), skipping whitespace and comments; the
result ends with an `eof` token.  An identifier may carry Tamarin's variable index (`x.1`, as
in the theories `tamarin-prover` saves).  Any other character is a one-character symbol,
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
    else if isIdStart c then
      let j := scanWhile cs stop isIdRest (i + 1)
      let j := if j + 1 < stop && cs[j]! == '.' && cs[j + 1]!.isDigit then
          scanWhile cs stop Char.isDigit (j + 1)
        else j
      lexFrom cs stop j (acc.push (mkTok cs .ident i j))
    else if c.isDigit then
      let j := scanWhile cs stop Char.isDigit (i + 1)
      lexFrom cs stop j (acc.push (mkTok cs .num i j))
    else if c == '\'' then
      let j := scanWhile cs stop (fun d => d != '\'' && d != '\n') (i + 1)
      if j < stop && cs[j]! == '\'' then
        lexFrom cs stop (j + 1) (acc.push (mkTok cs .quoted (i + 1) j))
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
      return mkNode ``varT #[identOf t]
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
        return mkNode ``freshT #[atomOf t, identOf x]
      else if t.val == "$" then
        discard advance
        let x ← expectIdent "a variable name after `$`"
        -- the node the `tamarin_theory` grammar produces for `$x` (see `natT` there)
        return mkNode `tamt.pseudo.antiquot #[atomOf t, mkNullNode, identOf x, mkNullNode]
      else if t.val == "%" then
        failAt t "the nat sort (`%x`, `builtins: natural-numbers`) is not supported"
      else failAt t s!"expected a term, found {describe t}"
  | _ => failAt t s!"expected a term, found {describe t}"

end

/-! ### Facts and rules -/

/-- Skip the proof-search annotations Tamarin allows after a fact: `[+]`, `[-]`,
`[no_precomp]`.  They do not change the model. -/
def skipFactAnnotation : P Unit := do
  if isSym (← peek) "[" then
    let a ← peekAt 1
    if (isSym a "+" || isSym a "-" || isKw a "no_precomp") && isSym (← peekAt 2) "]" then
      for _ in [0:3] do discard advance
    else failAt a s!"unsupported fact annotation {describe a}"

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
  skipFactAnnotation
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

/-- `rule NAME[attrs]: let … in [prems] --[acts]-> [concls]` (or `-->`), after `rule`, as the
`ruleActStx`/`ruleNoActStx` node of the `tamarin_theory` grammar. -/
def pRule (kw : Token) : P Syntax := do
  -- `rule (modulo E) NAME:` and `(modulo AC)`, as `tamarin-prover` prints and saves rules
  if isSym (← peek) "(" then
    discard advance
    discard (expectKw "modulo")
    let m ← expectIdent "`E` or `AC`"
    unless m.val == "E" || m.val == "AC" do failAt m s!"expected `E` or `AC`, found `{m.val}`"
    discard (expectSym ")")
  let name ← expectIdent "a rule name"
  if isSym (← peek) "[" then pRuleAttrs
  let colon ← expectSym ":"
  let letNode ← if isKw (← peek) "let" then do
      let l ← advance
      let mut binds := #[]
      while !isKw (← peek) "in" do
        let x ← expectIdent "a `let` binding `x = t`, or `in`"
        let eq ← expectSym "="
        binds := binds.push (mkNode ``letBind #[identOf x, atomOf eq, ← pTerm])
      let inTok ← advance
      if binds.isEmpty then failAt inTok "a `let` block needs at least one binding"
      pure (mkNullNode #[atomOf l, mkNullNode binds, atomOf inTok])
    else pure mkNullNode
  let lb ← expectSym "["
  let prems ← pFacts false "]"
  let rb ← expectSym "]"
  let arrow ← peek
  if isSym arrow "-->" then
    discard advance
    let lb2 ← expectSym "["
    let concls ← pFacts false "]"
    let rb2 ← expectSym "]"
    return mkNode ``ruleNoActStx #[atomOf kw, identOf name, atomOf colon, letNode, atomOf lb,
      commaSep prems, atomOf rb "] -->", atomOf lb2, commaSep concls, atomOf rb2]
  unless isSym arrow "--[" do failAt arrow s!"expected `-->` or `--[`, found {describe arrow}"
  discard advance
  let acts ← pFacts true "]->"
  let close ← expectSym "]->"
  let lb2 ← expectSym "["
  let concls ← pFacts false "]"
  let rb2 ← expectSym "]"
  return mkNode ``ruleActStx #[atomOf kw, identOf name, atomOf colon, letNode, atomOf lb,
    commaSep prems, atomOf rb "] --[", commaSep acts, atomOf close, atomOf lb2,
    commaSep concls, atomOf rb2]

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
  let x ← expectIdent "a timepoint variable"
  return { name := x.val, pos := x.pos }

/-- The timepoint variable a bare-variable term denotes (`i` in `i < j`). -/
def nodeOfTerm (t : Syntax) (at_ : Token) : P NodeRef :=
  if t.getKind == ``varT then
    return { name := t[0].getId.toString, pos := (t.getPos?.map (·.byteIdx)).getD at_.pos }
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
        bs := bs.push (← expectIdent "a timepoint variable after `#`", true)
      else if isSym b "~" || isSym b "$" then
        failAt b "a lemma quantifier over fresh (`~x`) or public (`$x`) names: Tamarin's \
          wellformedness check requires message variables (`x`) and timepoints (`#i`)"
      else if b.kind == .ident then
        discard advance
        bs := bs.push (b, false)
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
    unless isSym (← peek) "@" do
      failAt n s!"the predicate `{n.val}(…)` is not supported (Tamarin `predicates:`); an \
        action atom is `{n.val}(…) @ #i`"
    discard advance
    return .action n.val bang args (← pNodeVar) t.pos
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

/-! ### The theory -/

/-- One lemma of the file. -/
structure LemmaDecl where
  name : String
  pos : Nat
  existsTrace : Bool
  formula : Fml
  /-- the formula as written, for the generated statement's documentation -/
  source : String
  deriving Inhabited

/-- A read theory: its name, its items as `tamitem` syntax nodes, and its lemmas. -/
structure Theory where
  name : String
  items : Array Syntax
  lemmas : Array LemmaDecl

/-- The top-level items the core cannot represent (or the reader does not accept), with the
reason given in the error. -/
def unsupportedItem : String → Option String
  | "restriction" | "axiom" =>
      some "restrictions are not supported: the core has no trace restrictions"
  | "predicates" | "predicate" => some "predicates are not supported"
  | "macros" => some "macros are not supported"
  | "heuristic" | "tactic" => some "proof-search heuristics and tactics are not supported"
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

/-- `[sources, reuse, …]` after a lemma name: proof-search hints, accepted. -/
def pLemmaAttrs : P Unit := do
  discard (expectSym "[")
  repeat
    let a ← expectIdent "a lemma attribute"
    match a.val with
    | "sources" | "reuse" | "use_induction" => pure ()
    | "hide_lemma" | "heuristic" =>
        discard (expectSym "=")
        discard (expectIdent s!"a value for `{a.val}`")
    | _ => failAt a s!"unsupported lemma attribute `{a.val}`"
    if isSym (← peek) "," then discard advance else break
  discard (expectSym "]")

/-- `lemma NAME[attrs]: [all-traces | exists-trace] "φ"`, after `lemma`. -/
def pLemma (cs : Array Char) : P LemmaDecl := do
  let name ← expectIdent "a lemma name"
  if isSym (← peek) "[" then pLemmaAttrs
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
  let s ← peek
  unless s.kind == .str do failAt s s!"expected the lemma's formula `\"…\"`, found {describe s}"
  discard advance
  let toks ← match lexFrom cs s.stop s.pos #[] with
    | .ok toks => pure toks
    | .error e => throw e
  let formula ← match (fIff <* (do
        let t ← peek
        unless t.kind == .eof do failAt t s!"unexpected {describe t} in the formula")).run'
      { toks } with
    | .ok f => pure f
    | .error e => throw e
  -- A proof script (`simplify`, `solve( … )`, `case …`, `qed`, `by sorry`, as in the files
  -- `tamarin-prover` saves) is Tamarin's proof, not part of the model: skip it.
  while !(← atItemStart) do discard advance
  return { name := name.val, pos := name.pos, existsTrace, formula, source := s.val }

/-- A whole theory: `theory NAME begin … end`. -/
def pTheory (cs : Array Char) : P Theory := do
  discard (expectKw "theory")
  let name ← expectIdent "the theory's name"
  let b ← peek
  if isKw b "configuration" then failAt b "`configuration:` is not supported"
  discard (expectKw "begin")
  let mut items : Array Syntax := #[]
  let mut lemmas : Array LemmaDecl := #[]
  -- the preprocessor: the flags `#define` defined, and the branches being read, innermost
  -- first: `true` for the part before `#else`, `false` for the part after it
  let mut flags : List String := []
  let mut branches : List Bool := []
  repeat
    let t ← peek
    if isKw t "end" then break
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
    | "rule" => items := items.push (mkNode ``itemRule #[← pRule t])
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
  return { name := name.val, items, lemmas }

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
def genLemmaTerm (env : Env) (stx : Syntax) : GenM String := do
  let t ← get
  for n in collectKind ``freshT stx ++ collectKind `tamt.pseudo.antiquot stx do
    let x := s!"{n[0].getAtomVal}{(if n.getKind == ``freshT then n[1] else n[2]).getId}"
    throwErrorAt n "tamarin_theory_file: `{x}` is not bound: a lemma quantifies over message \
      variables `x` (Tamarin's wellformedness check)"
  for n in collectKind ``varT stx do
    let x := n[0].getId.toString
    unless t.constIdents.contains x || env.msgs.any (·.1 == x) do
      if env.nodes.any (·.1 == x) then
        throwErrorAt n "tamarin_theory_file: `{x}` is a timepoint, not a message"
      throwErrorAt n "tamarin_theory_file: the variable `{x}` is not bound by a quantifier"
  for n in collectKind ``appT stx do
    let f := n[0].getId.toString
    if t.destructors.contains f || t.groundHeads.contains f then
      throwErrorAt n[0] "tamarin_theory_file: the reducible function symbol `{f}` in a lemma: \
        Tamarin's wellformedness check allows only irreducible function symbols in formulas"
  let vars : Std.HashMap String Nat :=
    env.msgs.reverse.foldl (fun m (x, k) => m.insert x k) {}
  let before := t.funOrder.size
  let s ← genTerm {} vars stx
  unless (← get).funOrder.size == before do
    throwErrorAt stx "tamarin_theory_file: a tuple in a lemma, but the theory has no `pair`"
  return s

def timeIdOf (env : Env) (r : NodeRef) : GenM Nat := do
  match env.nodes.find? (·.1 == r.name) with
  | some (_, k) => return k
  | none =>
      throwErrorAt (refAt r.pos) "tamarin_theory_file: the timepoint `#{r.name}` is not bound \
        by a quantifier"

/-- The `TraceFormula` term of a lemma formula.  `nv`/`nt` are the next free message and
timepoint identifiers: a quantifier block gives its binders the next ones, in order, and the
formulas below it continue from there; the two sides of a connective start from the same
values.  This is `tamarinProperty`'s numbering, so a lemma it can state gets the same term. -/
partial def genFml (env : Env) (nv nt : Nat) : Fml → GenM String
  | .tt => return "TraceFormula.tt"
  | .ff => return "TraceFormula.ff"
  | .action name bang args time pos => do
      let t ← get
      let tid ← timeIdOf env time
      let argStrs ← args.mapM (genLemmaTerm env)
      let pat ←
        if name == "K" || name == "KU" then do
          if bang && name == "K" then
            throwErrorAt (refAt pos) "tamarin_theory_file: `!K` is not an action; write `K(t)`"
          unless argStrs.size == 1 do
            throwErrorAt (refAt pos) s!"tamarin_theory_file: `{name}` takes one argument"
          pure s!"GActionPattern.{name} ({argStrs[0]!})"
        else do
          if bang then
            throwErrorAt (refAt pos) s!"tamarin_theory_file: `!{name}` in a lemma: only the \
              attacker's `!KU` is written with `!`"
          match t.actArity.get? name with
          | none =>
              throwErrorAt (refAt pos) s!"tamarin_theory_file: the lemma refers to the action \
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
  | .neg φ => do return s!"(TraceFormula.neg {← genFml env nv nt φ})"
  | .and φ ψ => do
      return s!"(TraceFormula.and {← genFml env nv nt φ} {← genFml env nv nt ψ})"
  | .or φ ψ => do
      return s!"(TraceFormula.or {← genFml env nv nt φ} {← genFml env nv nt ψ})"
  | .imp φ ψ => do
      return s!"(TraceFormula.imp {← genFml env nv nt φ} {← genFml env nv nt ψ})"
  | .iff φ ψ => do
      let a ← genFml env nv nt φ
      let b ← genFml env nv nt ψ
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
      let mut s ← genFml env nv nt body
      for (isNode, k) in ids.reverse do
        s := if isNode then s!"(TraceFormula.{if all then "allT" else "exT"} ⟨{k}⟩ {s})"
          else s!"(TraceFormula.{if all then "allM" else "exM"} VarSort.msg ⟨{k}⟩ {s})"
      return s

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

/-- `tamarin_theory_file "model.spthy"` — the theory in a Tamarin file, read with Tamarin's
syntax; the path is relative to the directory of the Lean file.  See the module
documentation. -/
syntax (name := theoryFileStx) "tamarin_theory_file " str : command

elab_rules : command
  | `(command| tamarin_theory_file $p:str) => do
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
      let tables ← withRef .missing <|
        elabTheory (.mkSimple thy.name) thy.items (relocate rel cs cmd)
      let stmts : GenM (Array String) := thy.lemmas.mapM fun l => do
        let φ ← genFml {} 0 0 l.formula
        let (kind, stmt) := if l.existsTrace then ("exists-trace", "ModuloTheory.Sat")
          else ("all-traces", "ModuloTheory.Holds")
        -- against the full attacker, as `tamarinProperty` states a lemma
        return s!"/-- `{noCommentDelims rel}`, lemma `{l.name}` ({kind}), against the full \
            attacker:\n\n" ++
          s!"{docText l.source}\n-/\n" ++
          s!"abbrev {ctorId l.name} : Prop :=\n  {stmt}\n    " ++
          s!"(Tamalean.Core.GRuleRegistry.withDestructorConstructions registry)\n    {φ}"
      let (defs, _) ← withRef .missing do
        try stmts.run tables catch ex => throw (← relocate rel cs cmd ex)
      unless defs.isEmpty do
        emitCmd s!"namespace {thy.name}"
        emitCmd "open Tamalean.Core"
        emitCmd "namespace Lemmas"
        for d in defs do emitCmd d
        emitCmd "end Lemmas"
        emitCmd s!"end {thy.name}"

end Tamalean.Core.Frontend.Spthy
