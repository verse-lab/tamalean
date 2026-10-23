import Tamalean.Engine.Normalized.Registry
import Tamalean.Engine.Syntax.Attacker
import Tamalean.Engine.Normalized.ModuloTheory
import Tamalean.Engine.Proof.Checker.RedundancyPairing
import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Engine.Normalized.DestructorFree
import Tamalean.Engine.Theory.DestructorConservative
import Tamalean.Engine.Theory.GroundLayer
import Tamalean.Engine.Proof.Sources.RegistrySources
import Tamalean.Engine.Proof.Invariants.TheoryExposure
import Tamalean.Engine.Tactics.RegistryRecord
import Tamalean.Engine.Syntax.ProbeSymEq

/-!
# Embedded Tamarin frontend: `tamarin_theory … end`

A command that accepts near-verbatim Tamarin rule syntax and *generates* the Lean
protocol definition this framework expects: the `Fun`/`Fact`/`Action` symbol enums,
the `GProtocolSignature`, one `GProtocolRule`/`GLawfulProtocolRule` per rule, and the
`GRuleRegistry` (`defaultAttackerRules … ++ protocolRules`), with its `ModuloTheory` instance,
the facts about its rules that the checkers read, decided once (`emitRegistryEvidence`), its
redundancy criteria and its default sources: for a model without an equational builtin
whose registry checks pass, the sources derived from the registry (`emitDerivedSources`); for a
model over multiset union, the sources of the exposure analysis (`emitExposureSources`).  For
any other registry it records why as a `SourcesDiagnostic` instance, and logs it only under
`set_option tamalean.sourcesInfo true`, so a build stays quiet.  Where the registry's theory is
a destructor layer over free constructors, with derived sources or without, it registers the
model's two source tables, with its criteria and over every trace, as the graph sources `certify`
reads (`emitSourceTables`); the derived sources stay for the step tactics.  Every model that meets them also
gets the requirements of the bridge to its full attacker, which also applies destructors, decided
by the kernel, as the instance the tactics find (`emitFullAttacker`); any other gets the reason as
a `FullAttackerDiagnostic` instance.  Last, it records the symbol tables of each registry and the
facts every leaf over its criteria gets (`record_registry`), so that the tactics evaluate them
once per model and not once per goal.  The model's lemmas are stated against that attacker, by
`tamarinProperty` and by the `.spthy` reader (`ModuloTheory.Holds
registry.withDestructorConstructions φ`), and the tactics take them to the registry's attacker
through the bridge, with these requirements.

Surface conventions:
* public constants use Tamarin single quotes — `'g'`, `'alice'` — or Lean double quotes;
* `~x` fresh variable, `$x` public variable, `x` message variable;
* `<a, b, c>` tuple (right-nested `pair`), `f(a, b)` application, `a ^ b` exponentiation,
  `let x = t in u` (inlined);
* facts `Fr(t)`, `In(t)`, `Out(t)`, `!Persistent(a, b)`, `Linear(a, b)`;
* `rule Name: [prems] --[acts]-> [concls]`, or `-->` for a rule with no action facts —
  Tamarin's own arrows, and only those;
* `builtins: b1, b2` names Tamarin builtins (hyphenated names allowed).  The
  subterm-convergent ones declare exactly Tamarin 1.10's symbols and equations, and combine
  with each other and with one equational builtin, as in Tamarin:
  - `hashing` — `h/1`;
  - `symmetric-encryption` — `senc/2`, `sdec/2`; `sdec(senc(m, k), k) = m`;
  - `asymmetric-encryption` — `aenc/2`, `adec/2`, `pk/1`; `adec(aenc(m, pk(k)), k) = m`;
  - `signing` — `sign/2`, `verify/3`, `pk/1`, `true/0`;
    `verify(sign(m, k), m, pk(k)) = true` (a ground equation, see `equations:` below);
  - `revealing-signing` — `revealSign/2`, `revealVerify/3`, `getMessage/1`, `pk/1`, `true/0`;
    `revealVerify(revealSign(m, k), m, pk(k)) = true`, `getMessage(revealSign(m, k)) = m`.
  A symbol two builtins share (`pk`, `true`) is declared once.  The equational builtins
  select a certified theory carrier from `Tamalean.Theories`:
  - `diffie-hellman` — Tamarin's FULL DH theory, `Tamalean.Theories.DHGroup.theory`
    (symbols `exp/2`, `mult/2`, `inv/1`, `one/0`, `DH_neutral/0`; surface `a ^ b`,
    `a * b`, `inv(a)`, `one` or the literal `1`, `DH_neutral`);
  - `xor` — `Tamalean.Theories.Xor.theory` (`a ⊕ b`, `zero`; Tamarin's alternative
    spelling `XOR` is not supported here, since it would have to become a global Lean token,
    but the `.spthy` reader accepts it);
  - `multiset` — `Tamalean.Theories.Multiset.theory` (`a + b`, or the printed form `a ++ b`).
  Infix precedence follows Tamarin 1.10, tightest first: `^` > `*` > `⊕` > `+`/`++`, all
  left-associative (`'g'^x^y` is `('g'^x)^y`).  An infix operator without its builtin, the
  function-call spelling of a builtin's infix symbol (`exp(a, b)`), more than one
  equational builtin (combining certificates is future work), and any other builtin name
  are errors.  While a builtin is active its 0-ary symbols (`one`, `DH_neutral`, `zero`)
  are constants, never rule variables;
* `functions: f/1, g/2` declares symbols (and fixes their order); `equations: d(c(x)) = x`
  declares destructor axioms — the framework represents exactly the subterm-convergent
  ones, and a non-representable equation is a hard error rather than a silent drop.
  An equation whose right-hand side is **ground**, a declared nullary function
  (`verify(sign(m, k), pk(k)) = true`, or `true()`), is also accepted.  Tamarin
  treats such an equation as an equation only: its symbols stay attacker constructors
  (`c_verify`, `c_true`), and a ground public right-hand side gives no deconstruction rule.
  So it is neither a destructor nor an entry of `axioms`.  It becomes a `GroundRules` layer
  over the rest of the theory (`RTheory.withGround`, `GroundLayer.lean`).  The block then
  emits two registries with the **same rules**.  `registry` is the model, with the whole
  theory, and `baseRegistry` is the same model without the ground equations.
  `GroundConservative.lean` transfers lemmas from `baseRegistry` to `registry`.
  An equation that restates one already in the theory (the same equation up to renaming of
  its variables, e.g. a builtin's) is accepted and not repeated, as Tamarin accepts it.  A
  second, different equation for the same head is an error: the destructor and ground
  layers take one equation per head;
* **implicit pairing.**  As in Tamarin, every theory has `pair/2`, `fst/1`, `snd/1` and the
  equations `fst(<x, y>) = x`, `snd(<x, y>) = y`, without declaring them; `<a, b, c>` is
  `pair(a, pair(b, c))`.  A model may still declare them (Tamarin accepts that too): the
  declaration is a restatement, and only fixes where the symbols and equations stand in the
  generated order (and so in the order of the attacker's rules).  Symbols and equations the
  model does not declare follow all declared ones.  Declaring one of them with another arity,
  or another equation for `fst`/`snd`, is an error.  So every theory has at least the two
  projection equations, and its theory is always a destructor layer
  (`RTheory.withDestructors`) over the builtin's rewrite theory (or the empty one);
* **declared symbols only.**  As in Tamarin, every function symbol a rule or an equation
  applies must be declared (by a builtin, `functions:`, or implicit pairing), with its
  arity: an undeclared symbol would otherwise enter the signature with no equations, and so
  silently weaken the attacker (`senc` without `sdec`).  A declared nullary function (`true`,
  `c/0`) written as a bare identifier is that constant, never a rule variable, as in Tamarin;
* **wellformedness.**  Several of the rule checks of Tamarin's wellformedness check are
  errors here: a fact or action used with two arities, a fact used both persistent and
  linear, a variable used with two sorts in one rule (`n` and `~n` are two variables in
  Tamarin; the frontend used to merge them), `Fr` or `In` in a conclusion or `Out` in a
  premise, and the reserved names `K`, `KU`, `KD` in a rule.  A rule that applies a
  destructor symbol (`sdec`, `fst`) is rejected too, because Tamalean's protocol rules are
  constructor-only.

A variable's *sort marker* is what generates the rule's side conditions: `~x` yields
`.isFresh`, `$x` yields `.isConst`, a bare `x` yields neither.  Metavariable ids are
assigned by first occurrence, scanning premises, then actions, then conclusions.

Untrusted front-end: everything it emits is re-checked (`GProtocolRule.valid` by `rfl`)
exactly as a hand-written protocol would be.  Generated names live in `namespace <Name>`,
and the Lean constructors are named *exactly* as the theory names them (`Fact.St_R_1`,
`Action.Running`) — the one spelling the tactics, `visualize` and the panel all print.
When an equational builtin is present, its certified rewrite theory is the base of the
model's theory, and the destructor equations (implicit pairing's and the model's own) are
layered on it (`RTheory.withDestructors`); the framework then normalizes rule projections and
query boundaries without protocol-specific calls to the normalizer.  The symbols of a builtin
with cancellation (`diffie-hellman`, `xor`) are also emitted as `builtinSymbols` and passed to
`defaultAttackerRules`, which gives the attacker Tamarin's theory-deconstruction rules for them
(`AttackerRules.kdTheoryRule`); under `multiset` the union symbol is emitted as `unionSymbols`
instead, and gives the attacker Tamarin's union deconstruction `d_union`
(`AttackerRules.kdUnionRule`) and no theory-deconstruction rule; a
model without an equational builtin emits `defaultAttackerRules protocolSig axioms`.  The
frontend only generates that text, so core does not import the theory library: a module using
a builtin must itself import the theory module (`Tamalean.Theories.DHGroup`, `.DH`, `.Xor` or
`.Multiset`).

The Tamarin clause words `rule`, `builtins`, `functions`, and `equations` are parsed as
soft keywords.  They therefore receive keyword highlighting inside this DSL without being
reserved globally; in particular, `rule` remains usable as an ordinary Lean field name.

`Tamalean/Examples/Minimal/MinimalPSK.lean` is the worked example: the whole running
protocol, and everything downstream of it, is generated by this command.
`Tamalean/Engine/Frontend/TamarinFile.lean` reads a `.spthy` file into the same elaborator
(`tamarin_theory_file`).
-/

/-- **Why a model got no derived sources**, off by default.  The frontend derives a model's
default sources from its registry (`emitDerivedSources`) and, when it cannot, registers the
reason as the registry's `SourcesDiagnostic` instance, which `certify` adds to a report that
stops for want of a source.  With `set_option tamalean.sourcesInfo true`, the frontend also logs
the reason as an info when it elaborates the model; by default it logs nothing, so a build stays
quiet. -/
register_option tamalean.sourcesInfo : Bool := {
  defValue := false
  descr := "the tamarin_theory frontend logs an info for every registry it derives no default \
    sources for, with the reason (also recorded as the registry's `SourcesDiagnostic` instance, \
    which `certify` reports)"
}

/-- **Why a model over Diffie-Hellman got no normal deduction**, off by default.  The frontend
gives such a model the criteria with normal deduction when the kernel confirms its requirements
(`emitNormalDeduction`), and the criteria without it otherwise.  With
`set_option tamalean.criteriaInfo true`, it logs which requirement fails as an info when it
elaborates the model, with the rules that fail the multiplication restriction; by default it logs
nothing, so a build stays quiet. -/
register_option tamalean.criteriaInfo : Bool := {
  defValue := false
  descr := "the tamarin_theory frontend logs an info for every registry over Diffie-Hellman \
    that gets no normal deduction, with the requirement that fails and the rules that fail the \
    multiplication restriction"
}

/-- PROBE (every-trace-speed, not for a PR): the frontend also emits the capped every-trace
table of `probe.patch`'s option (c).  Off: no measurement here needs it. -/
register_option tamalean.probe.emitCap : Bool := {
  defValue := false
  descr := "PROBE: the frontend emits the capped every-trace table too"
}

namespace Tamalean.Core.Frontend

open Lean Lean.Parser Lean.Elab Lean.Elab.Command

/-! ## Surface grammar -/

declare_syntax_cat tamt
declare_syntax_cat tamfact
declare_syntax_cat tamact
declare_syntax_cat tamrule (behavior := symbol)
declare_syntax_cat tamletbind

/-! Tamarin public names use single quotes for strings of arbitrary length.  Lean's
native single-quoted token is a one-character literal, so this parser reads the raw
source before Lean's ordinary token parser gets a chance to reject names such as
`'alice'`. -/

private def quotedNameKind : SyntaxNodeKind := `tamarinQuotedNameT

private partial def quotedNameRestFn (startPos : String.Pos.Raw) : ParserFn := fun c s =>
  let i := s.pos
  if h : c.atEnd i then
    s.mkUnexpectedErrorAt "unterminated Tamarin public name" startPos
  else
    let curr := c.get' i h
    if curr == '\n' || curr == '\r' then
      s.mkUnexpectedErrorAt "newline in Tamarin public name" i
    else
      let s := s.setPos (c.next' i h)
      if curr == '\'' then
        mkNodeToken quotedNameKind startPos true c s
      else
        quotedNameRestFn startPos c s

private def quotedNameFn : ParserFn := fun c s =>
  let startPos := s.pos
  if h : c.atEnd startPos then
    s.mkEOIError ["Tamarin public name"]
  else if c.get' startPos h == '\'' then
    quotedNameRestFn startPos c (s.setPos (c.next' startPos h))
  else
    s.mkUnexpectedError "Tamarin public name"

private def quotedNameParser : Parser where
  fn := quotedNameFn
  info := {
    firstTokens := .unknown
    collectKinds := (·.insert quotedNameKind)
  }

/-- Parse a frontend term at the context's precedence, intercepting Tamarin's
arbitrary-length single-quoted public names before falling back to the ordinary `tamt`
Pratt parser.  A quoted name is read as a *leading* `tamt` term and then continues
through `tamt`'s own trailing (infix) parsers, so `'g'^x^y` and `'a' ⊕ x` parse exactly
like `"g"^x^y` and `"a" ⊕ x`: same precedence, same (left) associativity. -/
private def tamarinTermFn : ParserFn := fun c s =>
  if c.get s.pos == '\'' then
    let s := quotedNameParser.fn c s
    if s.hasError then
      s
    else
      let s := { s with lhsPrec := maxPrec }
      match getCategory (parserExtension.getState c.env).categories `tamt with
      | some cat => trailingLoop cat.tables c s
      | none => s
  else
    categoryParserFn `tamt c s

/-- A frontend term at precedence `prec` (the analogue of `tamt:prec`). -/
private def tamarinTermAt (prec : Nat) : Parser where
  fn := adaptCacheableContextFn ({ · with prec }) tamarinTermFn
  info := {
    firstTokens := .unknown
    collectKinds := (·.insert quotedNameKind)
  }

@[combinator_formatter tamarinTermAt]
private def tamarinTermAt.formatter (_prec : Nat) : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `tamt

@[combinator_parenthesizer tamarinTermAt]
private def tamarinTermAt.parenthesizer (prec : Nat) : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `tamt prec

/-- A full frontend term (`tamt:0`); the argument positions of the grammar use it. -/
private def tamarinTermParser : Parser := tamarinTermAt 0
/-- Right operands of the left-associative infix operators, and the `let` body. -/
private def tamarinTerm61 : Parser := tamarinTermAt 61
private def tamarinTerm51 : Parser := tamarinTermAt 51
private def tamarinTerm41 : Parser := tamarinTermAt 41
private def tamarinTerm31 : Parser := tamarinTermAt 31
private def tamarinTerm10 : Parser := tamarinTermAt 10

syntax (name := letBind) ident " = " tamarinTermParser : tamletbind   -- one `let` binding (inlined)

syntax:max (name := varT) ident : tamt                       -- variable
syntax:max (name := appT) ident noWs "(" tamarinTermParser,* ")" : tamt -- function application
syntax:max (name := freshT) "~" ident : tamt                 -- fresh variable
-- `$x` has the same surface shape as a syntax-category antiquotation, so Lean's
-- category parser represents it as `tamt.pseudo.antiquot`.  The frontend treats
-- that node as Tamarin's public-variable form in `foldVarsTerm` and `genTerm`.
--
-- In Tamarin `%x` is a *nat-sorted* variable (`builtins: natural-numbers`), which
-- this frontend does not support; accepting it as public would silently mistranslate
-- counter-based models.  The shape is parseable purely so `genTerm` can reject it
-- with an explanation.
syntax:max (name := natT) "%" ident : tamt
syntax:max (name := constT) str : tamt                       -- public constant
syntax:max (name := tupleT) "<" tamarinTermParser,+ ">" : tamt -- tuple → right-nested pair
syntax:max (name := parenT) "(" tamarinTermParser ")" : tamt -- grouping
-- Infix operators of the equational builtins, precedence as in Tamarin 1.10 (tightest
-- first): `^` > `*` > `⊕` > `+`/`++`, each LEFT-associative (`'g'^x^y` is `('g'^x)^y`).
-- The right operand is `tamarinTermAt (p + 1)` rather than `tamt:(p + 1)` so that it,
-- too, may be a single-quoted public name.
syntax:60 (name := expT) tamt:60 " ^ " tamarinTerm61 : tamt   -- exponentiation
syntax:50 (name := multT) tamt:50 " * " tamarinTerm51 : tamt  -- DH exponent product
syntax:40 (name := xorT) tamt:40 " ⊕ " tamarinTerm41 : tamt   -- xor (Tamarin also `XOR`)
syntax:30 (name := munT) tamt:30 " + " tamarinTerm31 : tamt   -- multiset union
syntax:30 (name := munT') tamt:30 " ++ " tamarinTerm31 : tamt -- multiset union (printed form)
syntax:max (name := numT) num : tamt                          -- `1`, the DH unit
syntax:10 (name := letT) "let " ident " = " tamarinTermParser " in " tamarinTerm10 : tamt

syntax (name := factStx) ("!")? ident noWs "(" tamarinTermParser,* ")" : tamfact
syntax (name := actStx) ident noWs "(" tamarinTermParser,* ")" : tamact

/-! A normal Lean token parser consumes trailing whitespace after `]`; at that point
`-->` and `--[` would be swallowed as Lean line comments.  These two parsers therefore
start at the closing `]`, scan Tamarin whitespace themselves, and consume the arrow
before returning to the ordinary Lean parser. -/

private def noActSepKind : SyntaxNodeKind := `tamarinNoActionSeparator
private def actSepKind : SyntaxNodeKind := `tamarinActionSeparator

private partial def skipTamarinWhitespace (c : ParserContext) (pos : String.Pos.Raw) :
    String.Pos.Raw :=
  if h : c.atEnd pos then
    pos
  else if (c.get' pos h).isWhitespace then
    skipTamarinWhitespace c (c.next' pos h)
  else
    pos

private def consumeChars (c : ParserContext) (pos : String.Pos.Raw) :
    List Char → Option String.Pos.Raw
  | [] => some pos
  | expected :: rest =>
      if h : c.atEnd pos then
        none
      else if c.get' pos h == expected then
        consumeChars c (c.next' pos h) rest
      else
        none

private def ruleSeparatorFn (kind : SyntaxNodeKind) (spellings : List (List Char)) :
    ParserFn := fun c s =>
  let startPos := s.pos
  if h : c.atEnd startPos then
    s.mkEOIError ["Tamarin rule separator"]
  else if c.get' startPos h != ']' then
    s.mkUnexpectedError "closing `]` before Tamarin rule arrow"
  else
    let afterClose := c.next' startPos h
    let arrowPos := skipTamarinWhitespace c afterClose
    match spellings.findSome? (consumeChars c arrowPos) with
    | none => s.mkUnexpectedErrorAt "Tamarin rule arrow" arrowPos
    | some stopPos => mkNodeToken kind startPos true c (s.setPos stopPos)

private def noActSeparatorParser : Parser where
  fn := ruleSeparatorFn noActSepKind [['-', '-', '>']]
  info := { firstTokens := .unknown, collectKinds := (·.insert noActSepKind) }

private def actionSeparatorParser : Parser where
  fn := ruleSeparatorFn actSepKind [['-', '-', '[']]
  info := { firstTokens := .unknown, collectKinds := (·.insert actSepKind) }

@[combinator_formatter noActSeparatorParser]
private def noActSeparatorParser.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom noActSepKind

@[combinator_parenthesizer noActSeparatorParser]
private def noActSeparatorParser.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter actionSeparatorParser]
private def actionSeparatorParser.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom actSepKind

@[combinator_parenthesizer actionSeparatorParser]
private def actionSeparatorParser.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

-- The leading Tamarin clause words are soft keywords because `tamrule` and `tamitem`
-- use `behavior := symbol`.  This produces keyword syntax atoms for IDE highlighting
-- without reserving the words globally in ordinary Lean syntax.
syntax (name := ruleNoActStx)
  "rule " ident ":" ("let " tamletbind+ "in ")? "[" tamfact,* noActSeparatorParser "[" tamfact,* "]" : tamrule
syntax (name := ruleActStx)
  "rule " ident ":" ("let " tamletbind+ "in ")? "[" tamfact,* actionSeparatorParser tamact,* "]->" "[" tamfact,* "]" : tamrule

declare_syntax_cat tamfuncdecl
declare_syntax_cat tameq
declare_syntax_cat tamitem (behavior := symbol)

syntax (name := funcDeclStx) ident "/" num : tamfuncdecl        -- `sign/2`
syntax (name := eqStx) tamarinTermParser " = " tamarinTermParser : tameq -- `extract(sign(m,k)) = m`
syntax (name := itemFuncs) "functions" ":" tamfuncdecl,+ : tamitem
syntax (name := itemEqs) "equations" ":" tameq,+ : tamitem
declare_syntax_cat tambuiltin
syntax (name := builtinName) ident ("-" ident)* : tambuiltin    -- `symmetric-encryption`
syntax (name := itemBuiltin) "builtins" ":" tambuiltin,+ : tamitem
syntax (name := itemRule) tamrule : tamitem

@[formatter tamarinQuotedNameT]
private def tamarinQuotedNameT.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom quotedNameKind

@[parenthesizer tamarinQuotedNameT]
private def tamarinQuotedNameT.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

syntax (name := theoryStx) "tamarin_theory " ident tamitem* "end" : command

/-! ## Symbol collection -/

inductive VSort where | msg | fresh | pub
  deriving DecidableEq, Inhabited

structure Tables where
  funArity  : Std.HashMap String Nat := {}
  factInfo  : Std.HashMap String (Nat × Bool) := {}  -- (arity, persistent)
  actArity  : Std.HashMap String Nat := {}
  destructors : Std.HashSet String := {}             -- functions that head a rewrite axiom
  /-- functions that head a ground equation (`verify`): reducible, though not destructors -/
  groundHeads : Std.HashSet String := {}
  funOrder  : Array String := #[]
  factOrder : Array String := #[]
  actOrder  : Array String := #[]
  /-- the builtins named in `builtins:` lines, in order -/
  builtins : Array String := #[]
  /-- the (at most one) EQUATIONAL builtin: `diffie-hellman`, `xor` or `multiset` -/
  theory : Option String := none
  /-- identifiers that are 0-ary builtin symbols (`one`, `DH_neutral`, `zero`) while their
  builtin is active — applications, never rule variables -/
  builtinConsts : Std.HashSet String := {}
  /-- the equations the subterm-convergent builtins contribute, in order (`eqStx` nodes) -/
  builtinEqs : Array Syntax := #[]

abbrev GenM := StateT Tables CommandElabM

/-- The identifiers that denote constants rather than variables: the builtin theory's 0-ary
symbols and every declared nullary function (`true`, `c/0`), as in Tamarin. -/
def Tables.constIdents (t : Tables) : Std.HashSet String :=
  t.funArity.fold (fun acc f n => if n == 0 then acc.insert f else acc) t.builtinConsts

/-- Lean reserved words that cannot be used as bare constructor identifiers; a
function/fact/action symbol colliding with one is `«…»`-quoted in the generated enum. -/
def reservedIdents : Std.HashSet String := Std.HashSet.ofList
  ["true", "false", "end", "in", "let", "fun", "match", "do", "if", "then", "else", "by",
   "have", "show", "from", "with", "at", "where", "deriving", "namespace", "open", "def",
   "theorem", "example", "structure", "inductive", "class", "instance", "mutual", "rec",
   "this", "Type", "Prop", "Sort", "nomatch", "set_option", "variable", "section"]

/-- The constructor identifier for a Tamarin symbol name (`«…»`-quoted if reserved). -/
def ctorId (name : String) : String := if reservedIdents.contains name then s!"«{name}»" else name

def noteFun (name : String) (arity : Nat) : GenM Unit := do
  let t ← get
  unless t.funArity.contains name do
    set { t with funArity := t.funArity.insert name arity, funOrder := t.funOrder.push name }

/-- Declare a function symbol (by a builtin, `functions:` or implicit pairing).  Declaring it
again with the same arity is a no-op, as in Tamarin; with another arity it is an error. -/
def declareFun (name : String) (arity : Nat) (ref : Syntax) : GenM Unit := do
  if let some n := (← get).funArity.get? name then
    unless n == arity do
      throwErrorAt ref "tamarin_theory: conflicting arities for `{name}`: `{name}/{n}` and \
        `{name}/{arity}`"
  else noteFun name arity

def noteFact (name : String) (arity : Nat) (persistent : Bool) (ref : Syntax) : GenM Unit := do
  let t ← get
  match t.factInfo.get? name with
  | some (n, p) =>
      unless n == arity do
        throwErrorAt ref "tamarin_theory: fact `{name}` is used with arity {n} and with \
          arity {arity} (Tamarin's wellformedness check rejects this)"
      unless p == persistent do
        throwErrorAt ref "tamarin_theory: fact `{name}` is used both persistent (`!{name}`) \
          and linear (Tamarin's wellformedness check rejects this)"
  | none =>
      set { t with factInfo := t.factInfo.insert name (arity, persistent),
                   factOrder := t.factOrder.push name }

def noteAct (name : String) (arity : Nat) (ref : Syntax) : GenM Unit := do
  let t ← get
  match t.actArity.get? name with
  | some n =>
      unless n == arity do
        throwErrorAt ref "tamarin_theory: action `{name}` is used with arity {n} and with \
          arity {arity} (Tamarin's wellformedness check rejects this)"
  | none =>
      set { t with actArity := t.actArity.insert name arity, actOrder := t.actOrder.push name }

def noteDestructor (name : String) : GenM Unit :=
  modify fun t => { t with destructors := t.destructors.insert name }

/-! ## Variable-ordering pass (assign metavar ids + sorts) -/

/-- Fold every variable occurrence in a term (in left-to-right order) into `acc`,
tagging its sort; later occurrences upgrade `msg → fresh`/`pub`.  A `let`-bound name
is expanded into its definition rather than counted as a variable. -/
partial def foldVarsTerm (bc : Std.HashSet String) (letMap : Std.HashMap String Syntax)
    (stx : Syntax) (acc : Array (String × VSort)) : Array (String × VSort) :=
  match stx.getKind with
  | ``varT   =>
      let name := stx[0].getId.toString
      match letMap.get? name with
      | some t => foldVarsTerm bc letMap t acc
      | none   => if bc.contains name then acc else acc.push (name, .msg)
  | ``freshT => acc.push (stx[1].getId.toString, .fresh)
  | `tamt.pseudo.antiquot => acc.push (stx[2].getId.toString, .pub)
  | ``constT => acc
  | ``appT   => stx[2].getSepArgs.foldl (fun a s => foldVarsTerm bc letMap s a) acc
  | ``tupleT => stx[1].getSepArgs.foldl (fun a s => foldVarsTerm bc letMap s a) acc
  | ``expT | ``multT | ``xorT | ``munT | ``munT' =>
      foldVarsTerm bc letMap stx[2] (foldVarsTerm bc letMap stx[0] acc)
  | ``parenT => foldVarsTerm bc letMap stx[1] acc
  | ``letT   => foldVarsTerm bc (letMap.insert stx[1].getId.toString stx[3]) stx[5] acc
  | _ => acc

/-- Fact and action names Tamarin reserves for the attacker's knowledge. -/
def reservedFactNames : List String := ["K", "KU", "KD"]

def factArgs (stx : Syntax) : Array Syntax := stx[3].getSepArgs      -- [!]? ident ( args )
def actArgs  (stx : Syntax) : Array Syntax := stx[2].getSepArgs      -- ident ( args )

/-- From a rule's term list, produce the ordered parameter names, their id map, and
their sorts (first-occurrence order; sorts upgraded). -/
def orderVars (bc : Std.HashSet String) (letMap : Std.HashMap String Syntax)
    (terms : Array Syntax) :
    Array String × Std.HashMap String Nat × Std.HashMap String VSort :=
  let occ := terms.foldl (fun a s => foldVarsTerm bc letMap s a) #[]
  Id.run do
    let mut order : Array String := #[]
    let mut idx : Std.HashMap String Nat := {}
    let mut sorts : Std.HashMap String VSort := {}
    for (name, sort) in occ do
      if let some prev := sorts.get? name then
        if prev == .msg && sort != .msg then sorts := sorts.insert name sort
      else
        sorts := sorts.insert name sort
        idx := idx.insert name order.size
        order := order.push name
    return (order, idx, sorts)

/-! ## Code generation (returns Lean source text) -/

/-- An infix node's symbol, its surface operator, and the builtins that enable it. -/
def infixInfo (k : SyntaxNodeKind) : String × String × List String :=
  if k == ``expT then ("exp", "^", ["diffie-hellman"])
  else if k == ``multT then ("mult", "*", ["diffie-hellman"])
  else if k == ``xorT then ("xor", "⊕", ["xor"])
  else ("mun", "+", ["multiset"])

/-- Under an equational builtin, its binary symbols are written infix only (Tamarin
rejects `exp(a, b)`, `mult(a, b)`): the operator to suggest instead, if `f` is one. -/
def infixOnly (theory : Option String) (f : String) : Option String :=
  match theory, f with
  | some "diffie-hellman", "exp" => some "^"
  | some "diffie-hellman", "mult" => some "*"
  | some "xor", "xor" => some "⊕"
  | some "multiset", "mun" => some "+"
  | _, _ => none

partial def genTerm (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  match stx.getKind with
  | ``varT   =>
      let name := stx[0].getId.toString
      match letMap.get? name with
      | some t => genTerm letMap vars t   -- inline the `let` binding
      | none =>
          if (← get).constIdents.contains name then
            return s!".func .{ctorId name} []"   -- `one`, `zero`, `true`, a declared `c/0`
          let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
          return s!".metaVar ⟨{k}⟩"
  | ``freshT =>
      let name := stx[1].getId.toString
      let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
      return s!".metaVar ⟨{k}⟩"
  | ``natT =>
      throwErrorAt stx "tamarin_theory: `%{stx[1].getId}` — in Tamarin `%` marks a \
        nat-sorted variable (`builtins: natural-numbers`), which this frontend does not \
        support.  Public variables are written `$x`, as in Tamarin."
  | `tamt.pseudo.antiquot =>
      let name := stx[2].getId.toString
      let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
      return s!".metaVar ⟨{k}⟩"
  | ``constT =>
      let s := stx[0].isStrLit?.getD ""
      return s!".const {s.quote}"
  | `tamarinQuotedNameT =>
      let raw := stx[0].getAtomVal
      let s := raw.toSlice.drop 1 |>.dropEnd 1 |>.toString
      return s!".const {s.quote}"
  | ``appT =>
      let f := stx[0].getId.toString
      let args := stx[2].getSepArgs
      if let some op := infixOnly (← get).theory f then
        throwErrorAt stx[0] "tamarin_theory: `{f}(…)` is not Tamarin syntax under this builtin; \
          write it infix with `{op}`"
      match (← get).funArity.get? f with
      | none =>
          throwErrorAt stx[0] "tamarin_theory: undeclared function symbol `{f}`; declare it \
            with `functions: {f}/{args.size}` or with the builtin that provides it (Tamarin \
            rejects undeclared symbols)"
      | some n =>
          unless n == args.size do
            throwErrorAt stx[0] "tamarin_theory: `{f}` is declared with arity {n} but applied \
              to {args.size} argument(s)"
      let argStrs ← args.mapM (genTerm letMap vars ·)
      return s!".func .{ctorId f} [{String.intercalate ", " argStrs.toList}]"
  | ``tupleT =>
      let elems := stx[1].getSepArgs
      let rec nest (i : Nat) : GenM String := do
        if i + 1 == elems.size then genTerm letMap vars elems[i]!
        else return s!".func .pair [{← genTerm letMap vars elems[i]!}, {← nest (i + 1)}]"
      nest 0
  | ``expT | ``multT | ``xorT | ``munT | ``munT' =>
      let (sym, op, need) := infixInfo stx.getKind
      unless need.contains ((← get).theory.getD "") do
        throwErrorAt stx[1] "tamarin_theory: infix `{op}` needs `builtins: {" or ".intercalate need}`"
      return s!".func .{sym} [{← genTerm letMap vars stx[0]}, {← genTerm letMap vars stx[2]}]"
  | ``numT =>
      unless stx[0].isNatLit? == some 1 && (← get).theory == some "diffie-hellman" do
        throwErrorAt stx "tamarin_theory: the only numeral is `1`, the unit `one` of \
          `builtins: diffie-hellman`"
      return ".func .one []"
  | ``parenT => genTerm letMap vars stx[1]
  | ``letT =>   -- `let x = t in body`: bind `x → t` and generate the body
      genTerm (letMap.insert stx[1].getId.toString stx[3]) vars stx[5]
  | k => throwError "tamarin_theory: unsupported term (kind {k}): {stx}"

/-- Generate one fact of a rule; `conclusion` says on which side of the rule it stands. -/
def genFact (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (conclusion : Bool) (stx : Syntax) : GenM String := do
  let name := stx[1].getId.toString
  let persistent := stx[0].getArgs.size != 0
  let args := factArgs stx
  if reservedFactNames.contains name then
    throwErrorAt stx[1] "tamarin_theory: `{name}` is a reserved fact name (the attacker's \
      knowledge); a protocol rule may not use it"
  if ["Fr", "In", "Out"].contains name then
    if persistent then
      throwErrorAt stx[1] "tamarin_theory: `{name}` is a linear built-in fact; `!{name}` is \
        not allowed"
    unless args.size == 1 do
      throwErrorAt stx[1] "tamarin_theory: the built-in fact `{name}` takes exactly one \
        argument"
    -- Tamarin's special facts: `Fr` and `In` are consumed, `Out` is produced, never the
    -- other way round (the fresh rule and the network are the attacker's).
    if conclusion && name != "Out" then
      throwErrorAt stx[1] "tamarin_theory: `{name}` in a rule's conclusion; Tamarin allows \
        `{name}` only in premises (its wellformedness check rejects this)"
    if !conclusion && name == "Out" then
      throwErrorAt stx[1] "tamarin_theory: `Out` in a rule's premise; Tamarin allows `Out` \
        only in conclusions (its wellformedness check rejects this)"
  let argStrs ← args.mapM (genTerm letMap vars ·)
  match name with
  | "Fr"  => return s!".Fr ({argStrs[0]!})"
  | "In"  => return s!".In ({argStrs[0]!})"
  | "Out" => return s!".Out ({argStrs[0]!})"
  | _ =>
      noteFact name args.size persistent stx[1]
      return s!".ProtoFact .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

def genAction (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  let name := stx[0].getId.toString
  let args := actArgs stx
  if reservedFactNames.contains name then
    throwErrorAt stx[0] "tamarin_theory: `{name}` is a reserved action name (the attacker's \
      knowledge); a protocol rule may not use it"
  let argStrs ← args.mapM (genTerm letMap vars ·)
  noteAct name args.size stx[0]
  return s!".ProtoAction .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

/-- Collect every node of a given kind in a syntax tree (used to find `let` binds). -/
partial def collectKind (k : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  (if stx.getKind == k then #[stx] else #[]) ++
    stx.getArgs.foldl (fun acc a => acc ++ collectKind k a) #[]

/-- Generate the two `def`s for one rule: `(name, ruleDef, lawfulDef)`.  Child layout
(optional `let` block occupies slot 3): prems @5, acts @7 (action rules), concls @10/@8. -/
def genRule (stx : Syntax) : GenM (String × String × String) := do
  let isAct := stx.getKind == ``ruleActStx
  let name := stx[1].getId.toString
  -- `let name = term`  bindings are inlined (name → its definition's syntax)
  let letMap : Std.HashMap String Syntax := (collectKind ``letBind stx).foldl
    (fun m b => m.insert b[0].getId.toString b[2]) {}
  let prems := stx[5].getSepArgs
  let acts  := if isAct then stx[7].getSepArgs else #[]
  let concls := (if isAct then stx[10] else stx[8]).getSepArgs
  -- assign metavar ids from all term positions (with `let` names expanded)
  let allTerms := (prems.map factArgs).flatten ++ (acts.map actArgs).flatten ++ (concls.map factArgs).flatten
  -- Tamarin reads `x`, `~x` and `$x` as three different variables, and its wellformedness
  -- check rejects a rule that uses one name with two sorts; so does the frontend.
  let consts := (← get).constIdents
  let mut sortOf : Std.HashMap String VSort := {}
  for (x, sort) in allTerms.foldl (fun a s => foldVarsTerm consts letMap s a) #[] do
    if let some prev := sortOf.get? x then
      unless prev == sort do
        let spell : VSort → String := fun
          | .msg => x | .fresh => s!"~{x}" | .pub => s!"${x}"
        throwErrorAt stx[1] "tamarin_theory: rule `{name}` uses `{spell prev}` and `{spell sort}`, \
          which Tamarin reads as two different variables (its wellformedness check rejects \
          this); write the variable with one sort"
    else sortOf := sortOf.insert x sort
  let (order, vars, sorts) := orderVars consts letMap allTerms
  let premStrs ← prems.mapM (genFact letMap vars false ·)
  let actStrs  ← acts.mapM (genAction letMap vars ·)
  let conclStrs ← concls.mapM (genFact letMap vars true ·)
  let params := String.intercalate ", " ((List.range order.size).map (fun k => s!"⟨{k}⟩"))
  let mut sideConds : Array String := #[]
  for name in order, k in [0:order.size] do
    match sorts.get? name with
    | some .fresh => sideConds := sideConds.push s!".isFresh (.metaVar ⟨{k}⟩)"
    | some .pub   => sideConds := sideConds.push s!".isConst (.metaVar ⟨{k}⟩)"
    | _ => pure ()
  let ruleDef := s!"def {name}Rule : GProtocolRule protocolSig where\n" ++
    s!"  name := {name.quote}\n" ++
    s!"  params := [{params}]\n" ++
    s!"  premises := [{String.intercalate ", " premStrs.toList}]\n" ++
    s!"  actions := [{String.intercalate ", " actStrs.toList}]\n" ++
    s!"  conclusions := [{String.intercalate ", " conclStrs.toList}]\n" ++
    s!"  sideConditions := [{String.intercalate ", " sideConds.toList}]"
  -- anonymous constructor, NOT `where rule := …`: the DSL registers `rule` as a
  -- keyword, which would shadow the `GLawfulProtocolRule.rule` field identifier.
  let lawfulDef := s!"def {name} : GLawfulProtocolRule protocolSig := ⟨{name}Rule, .protocol, by rfl⟩"
  return (name, ruleDef, lawfulDef)

/-- The two representable kinds of equation. -/
inductive EqKind where
  /-- `f(args) = x` with `x` a variable of an argument: a destructor axiom. -/
  | destructor
  /-- `f(args) = c` with `c` a declared nullary function: a ground equation. -/
  | ground
  deriving BEq, Inhabited

/-- The nullary function a ground right-hand side names, if it is one: `c` or `c()` for a
declared `c/0` that is neither an argument variable nor a builtin constant. -/
def groundRhs? (argVars : Array String) (rhs : Syntax) : GenM (Option String) := do
  let t ← get
  let isNullary (c : String) : Bool :=
    t.funArity.get? c == some 0 && !t.builtinConsts.contains c
  if rhs.getKind == ``varT then
    let c := rhs[0].getId.toString
    return if !argVars.contains c && isNullary c then some c else none
  else if rhs.getKind == ``appT && rhs[2].getSepArgs.isEmpty then
    let c := rhs[0].getId.toString
    return if isNullary c then some c else none
  else return none

/-- Generate the definition for one equation `f(args) = rhs`: a `GLawfulRewriteRule`
destructor axiom when `rhs` is a variable occurring in an argument (`f` a destructor), or a
plain `GRewriteRule` ground equation when `rhs` is a declared nullary function (see the
module doc).  Any other equation is a hard ERROR — it must be handled explicitly rather than
silently dropped. -/
def genEq (lhs rhs : Syntax) : GenM (EqKind × String × String) := do
  unless lhs.getKind == ``appT do
    throwError "tamarin_theory: equation left-hand side must be a function application `f(…)`{indentD lhs}"
  let f := lhs[0].getId.toString
  let args := lhs[2].getSepArgs
  match (← get).funArity.get? f with
  | none =>
      throwErrorAt lhs[0] "tamarin_theory: undeclared function symbol `{f}` in an equation; \
        declare it with `functions: {f}/{args.size}` (Tamarin rejects undeclared symbols)"
  | some n =>
      unless n == args.size do
        throwErrorAt lhs[0] "tamarin_theory: `{f}` is declared with arity {n} but applied to \
          {args.size} argument(s)"
  let bc := (← get).constIdents
  let argVars := (args.foldl (fun a s => foldVarsTerm bc {} s a) #[]).map (·.1)
  if let some c ← groundRhs? argVars rhs then
    let (_order, vars, _sorts) := orderVars bc {} args
    let argStrs ← args.mapM (genTerm {} vars ·)
    let axName := s!"{f}GroundAxiom"
    let axDef := s!"def {axName} : GRewriteRule protocolSig.toGTermSignature := " ++
      "{ head := ." ++ ctorId f ++ ", args := [" ++ String.intercalate ", " argStrs.toList ++
      "], rhs := .func ." ++ ctorId c ++ " [] }"
    return (.ground, axName, axDef)
  unless rhs.getKind == ``varT && argVars.contains rhs[0].getId.toString do
    throwError "tamarin_theory: equation `{f}(…) = …` is not representable — the framework \
      represents destructor equations whose right-hand side is a variable occurring in an \
      argument, and ground equations whose right-hand side is a declared nullary function \
      (`true/0`). Rewrite it in one of those forms or remove it from the theory (it cannot be \
      silently dropped).{indentD rhs}"
  let (_order, vars, _sorts) := orderVars bc {} args
  let argStrs ← args.mapM (genTerm {} vars ·)
  let rhsStr ← genTerm {} vars rhs
  noteDestructor f
  let axName := s!"{f}Axiom"
  let axDef := s!"def {axName} : GLawfulRewriteRule protocolSig.toGTermSignature := " ++
    "⟨{ head := ." ++ ctorId f ++ ", args := [" ++ String.intercalate ", " argStrs.toList ++
    "], rhs := " ++ rhsStr ++ " }, by rfl⟩"
  return (.destructor, axName, axDef)

/-! ## Signature / registry generation -/

def sanitizeCtors (order : Array String) : String :=
  String.intercalate " " (order.toList.map (fun c => s!"| {ctorId c}"))

/-- A total `field | .c => v | …` clause over an enum's constructors (or a
`nomatch` for an empty enum). -/
def genClauses (field : String) (order : Array String) (valOf : String → String) : String :=
  if order.isEmpty then s!"  {field} := fun x => nomatch x"
  else s!"  {field}" ++ String.intercalate "" (order.toList.map (fun c => s!" | .{ctorId c} => {valOf c}"))

def genSig (t : Tables) : String :=
  let funSyms := String.intercalate ", " (t.funOrder.toList.map (fun c => s!".{ctorId c}"))
  let destrClause :=
    if t.destructors.isEmpty then ""
    else "  isDestructor"
      ++ String.intercalate ""
          ((t.funOrder.toList.filter t.destructors.contains).map (fun c => s!" | .{ctorId c} => true"))
      ++ " | _ => false\n"
  "@[implicit_reducible] def protocolSig : GProtocolSignature where\n" ++
  "  FunSym := Fun\n" ++
  genClauses "funArity" t.funOrder (fun c => toString (t.funArity.getD c 0)) ++ "\n" ++
  genClauses "funName" t.funOrder (fun c => c.quote) ++ "\n" ++
  s!"  funSymbols := [{funSyms}]\n" ++
  destrClause ++
  "  FactSym := Fact\n" ++
  "  ActionSym := Action\n" ++
  genClauses "factArity" t.factOrder (fun c => toString (t.factInfo.getD c (0, false)).1) ++ "\n" ++
  genClauses "actionArity" t.actOrder (fun c => toString (t.actArity.getD c 0)) ++ "\n" ++
  genClauses "persistent" t.factOrder (fun c => toString (t.factInfo.getD c (0, false)).2) ++ "\n" ++
  genClauses "factName" t.factOrder (fun c => c.quote) ++ "\n" ++
  genClauses "actionName" t.actOrder (fun c => c.quote) ++ "\n" ++
  -- PROBE (every-trace-speed): the symbols compared natively by the compiled search, where the
  -- tactics set `tamalean.probe.nativeSymEq` (`Tamalean.Core.Probe.scalarDecEq`: `inferInstance`
  -- for the kernel)
  "  deqFun := Tamalean.Core.Probe.scalarDecEq inferInstance\n" ++
  "  deqFact := Tamalean.Core.Probe.scalarDecEq inferInstance\n" ++
  "  deqAction := Tamalean.Core.Probe.scalarDecEq inferInstance"

def emitCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<tamarin_theory>" with
  | .ok stx => elabCommand stx
  | .error e => throwError "tamarin_theory: could not elaborate generated command:\n{src}\n\nerror: {e}"

/-- Elaborate the generated command `src` if it elaborates without an error, and report whether it
did.  A command that fails leaves no trace: neither its error nor what it added. -/
def tryEmitCmd (src : String) : CommandElabM Bool := do
  let saved ← get
  modify fun s => { s with messages := {} }
  let ok ← try
      emitCmd src
      pure !(← get).messages.hasErrors
    catch _ => pure false
  if ok then modify fun s => { s with messages := saved.messages ++ s.messages }
  else set saved
  return ok

/-! ## The command -/

/-- The hyphenated name of one `builtins:` entry (`symmetric-encryption`). -/
def builtinNameOf (b : Syntax) : String :=
  "-".intercalate (b[0].getId.toString :: b[1].getArgs.toList.map (·[1].getId.toString))

/-- The equational builtins: the symbols each declares (name, arity — in `Fun` order)
and which of them are 0-ary constants written as bare identifiers. -/
def equationalBuiltin : String → Option (List (String × Nat) × List String)
  | "diffie-hellman" =>
      some ([("exp", 2), ("mult", 2), ("inv", 1), ("one", 0), ("DH_neutral", 0)],
            ["one", "DH_neutral"])
  | "xor" => some ([("xor", 2), ("zero", 0)], ["zero"])
  | "multiset" => some ([("mun", 2)], [])
  | _ => none

/-- The *union* symbols of an equational builtin: associative and commutative, with no further
equation.  The attacker takes such a symbol's applications apart by Tamarin's `d_union`
(`AttackerRules.kdUnionRule`), which the builtins with cancellation (`diffie-hellman`, `xor`)
do not have. -/
def unionBuiltin : String → List String
  | "multiset" => ["mun"]
  | _ => []

/-- The model's union symbols, as the generated code names them: `unionSymbols` under a builtin
that has one (`multiset`), the empty list otherwise. -/
def unionSymbolsName (tables : Tables) : String :=
  if ((tables.theory.map unionBuiltin).getD []).isEmpty then "[]" else "unionSymbols"

/-- The symbols of an equational builtin that get the theory-deconstruction rules
`[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(x₁, …, xₙ)]` (`AttackerRules.kdTheoryRule`): every symbol of a
builtin with cancellation (`diffie-hellman`, `xor`), whose deconstruction rules in Tamarin are
variants of these.  A union symbol gets none: Tamarin's intruder rules for multisets are
`d_union` and `c_union` alone (`multisetIntruderRules`,
`lib/theory/src/Theory/Tools/IntruderRules.hs`). -/
def theoryDeconstructed (name : String) : List String :=
  match equationalBuiltin name with
  | some (syms, _) => (syms.map (·.1)).filter fun f => !(unionBuiltin name).contains f
  | none => []

/-- The model's theory-deconstruction symbols, as the generated code names them:
`builtinSymbols` under a builtin that has some (`diffie-hellman`, `xor`), the empty list
otherwise. -/
def theorySymbolsName (tables : Tables) : String :=
  if ((tables.theory.map theoryDeconstructed).getD []).isEmpty then "[]" else "builtinSymbols"

/-- Tamarin 1.10's subterm-convergent builtins: the symbols each declares (in `Fun` order)
and its equations, spelled exactly as Tamarin's `Term.Builtin` modules state them (the
theory `tamarin-prover` prints for a model with these builtins). -/
def signatureBuiltin : String → Option (List (String × Nat) × List String)
  | "hashing" => some ([("h", 1)], [])
  | "symmetric-encryption" =>
      some ([("senc", 2), ("sdec", 2)], ["sdec(senc(m, k), k) = m"])
  | "asymmetric-encryption" =>
      some ([("aenc", 2), ("adec", 2), ("pk", 1)], ["adec(aenc(m, pk(k)), k) = m"])
  | "signing" =>
      some ([("sign", 2), ("verify", 3), ("pk", 1), ("true", 0)],
        ["verify(sign(m, k), m, pk(k)) = true"])
  | "revealing-signing" =>
      some ([("revealSign", 2), ("revealVerify", 3), ("getMessage", 1), ("pk", 1),
          ("true", 0)],
        ["revealVerify(revealSign(m, k), m, pk(k)) = true", "getMessage(revealSign(m, k)) = m"])
  | _ => none

/-- Tamarin's implicit pairing: its symbols and its two equations. -/
def pairingSymbols : List (String × Nat) := [("pair", 2), ("fst", 1), ("snd", 1)]
def pairingEquations : List String := ["fst(<x, y>) = x", "snd(<x, y>) = y"]

/-- The builtin names this frontend accepts, for error messages. -/
def supportedBuiltins : String :=
  "hashing, symmetric-encryption, asymmetric-encryption, signing, revealing-signing, \
    diffie-hellman, xor, multiset"

/-- Forget a syntax tree's source positions (for syntax parsed from generated text, whose
positions would otherwise be read against the file being elaborated). -/
partial def stripPositions : Syntax → Syntax
  | .node _ k args => .node .none k (args.map stripPositions)
  | .atom _ v => .atom .none v
  | .ident _ raw v pre => .ident .none raw v pre
  | .missing => .missing

/-- Parse one equation written in the frontend's surface syntax (a builtin's, or implicit
pairing's) into an `eqStx` node, without source positions. -/
def parseEquation (src : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tameq src "<tamarin_theory builtin>" with
  | .ok stx => return stripPositions stx
  | .error e => throwError "tamarin_theory: could not parse builtin equation `{src}`: {e}"

/-- Each builtin's base **rewrite theory** and its `Composable` proof — what a model's own
`equations:` are layered on top of by `RTheory.withDestructors`.  The AC-only carriers go
through `RTheory.ofAC`, whose normalizer is definitionally the `ofACSpec` one
(`GTheory.ofRTheory_ofAC_normTerm`). -/
def builtinRTheory : Option String → String × String
  | some "diffie-hellman" =>
      ("Tamalean.Theories.DHGroup.rtheory theorySymbols",
       "Tamalean.Theories.DHGroup.rtheory_composable theorySymbols")
  | some "xor" =>
      -- `_root_`: a model block whose namespace shadows `Tamalean.Theories.Xor` (a workaround
      -- once needed when this name was emitted without its two explicit arguments) must not
      -- capture it.
      ("_root_.Tamalean.Theories.Xor.xorTheory .xor .zero",
       "_root_.Tamalean.Theories.Xor.xorTheory_composable _ _")
  | some "multiset" =>
      ("RTheory.ofAC (AC.acSpec₁ .mun)", "AC.ofAC_composable _")
  | _ => ("RTheory.ofAC (AC.ACSpec.empty _)", "AC.ofAC_composable _")

/-- The proof that a registry's normalizer brings no argument-wise head to the root
(`GTheory.KeepsArgwiseRoots`), for its carrier over the rewrite theory `rtheory`: by structure
without an equational builtin (the carrier `GTheory.ofRTheoryCS`), by the theory's gates
otherwise (`RTheory.keepsArgwiseRoots`), which the kernel accepts for multiset union and
rejects for Diffie-Hellman and xor. -/
def rootsProof (theory : Option String) (rtheory : String) : String :=
  if theory.isNone then "Tamalean.Core.GTheory.keepsArgwiseRoots_of_constructorStructural _ rfl"
  else s!"Tamalean.Core.RTheory.keepsArgwiseRoots {rtheory} (by decide +kernel)"

/-- The theory whose constructions can cancel to a pair, for normal construction: the rewrite
theory of the builtin and its layer-atom law, for `diffie-hellman` and `xor`. -/
def normalTheory : Option String → Option (String × String)
  | some "diffie-hellman" =>
      some ("Tamalean.Theories.DHGroup.rtheory theorySymbols",
        "Tamalean.Theories.DHGroup.rtheory_layerAtomsClosed theorySymbols")
  | some "xor" =>
      some ("_root_.Tamalean.Theories.Xor.xorTheory (TSig := protocolSig.toGTermSignature) .xor .zero",
        "_root_.Tamalean.Theories.Xor.xorTheory_layerAtomsClosed (Sig := protocolSig) .xor .zero")
  | _ => none

/-- What the requirements of normal construction are built from, for a model over
Diffie-Hellman or xor: the theory symbols, the carrier's layer-atom law and the proof that it
keeps the other constructors' roots off the layer.  `ground` is the full registry of a model with
ground equations, whose carrier is a ground layer over `baseRtheory`. -/
def normalProofs (theory : Option String) (ground : Bool := false) :
    Option (String × String × String) :=
  (normalTheory theory).map fun (base, law) =>
    if ground then
      (base, "Tamalean.Core.RTheory.withGround_layerAtomsLaw baseRtheory groundRules _ _\n" ++
          s!"      (Tamalean.Core.RTheory.withDestructors_layerAtomsClosed ({base}) destructors _ _\n" ++
          s!"        ({law})) (by decide +kernel)",
        "Tamalean.Core.RTheory.withGround_offLayerRoots baseRtheory groundRules _ _ _ (by decide +kernel)")
    else
      (base, s!"Tamalean.Core.RTheory.withDestructors_layerAtomsLaw ({base}) destructors _ _ ({law})",
        "Tamalean.Core.GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)")

/-- What the criterion of union elements is built from, for a model over `multiset`: its union
symbol, and the proof that it is a union of the registry's carrier (`GTheory.UnionCarrier`),
whose rewrite theory `rtheory` is the multiset theory with the model's destructor equations
layered on it (`RTheory.withDestructors_unionAt`) and normalizes no other constructor's
application to a union (`RTheory.unionRoots`).  `ground` is the full registry of a model with
ground equations, whose carrier is a ground layer over `baseRtheory`
(`RTheory.withGround_unionAt`, `RTheory.withGround_unionRoots`). -/
def unionProofs (theory : Option String) (rtheory : String) (ground : Bool := false) :
    Option (String × String) :=
  match theory with
  | some "multiset" =>
      let layered := "Tamalean.Core.RTheory.withDestructors_unionAt _ destructors _ _ \
        (Tamalean.Theories.Multiset.unionAt _)"
      some ("Fun.mun",
        if ground then
          s!"(Tamalean.Core.RTheory.withGround_unionAt baseRtheory groundRules _ _\n      \
            ({layered})).carrier\n      \
            (Tamalean.Core.RTheory.withGround_unionRoots baseRtheory groundRules _ _ \
            (by decide +kernel) _)"
        else
          s!"({layered}).carrier\n      \
            (Tamalean.Core.RTheory.unionRoots {rtheory} (by decide +kernel) _)")
  | _ => none

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names' requirements
take, for a structural carrier: a model without an equational builtin or ground equations, and
the base registry of a model with ground equations and no builtin.  Over a builtin the carrier is
not structural, the proof does not elaborate, and the model has no fresh names from it; a model
over multiset union has them from `unionLaws`. -/
def structuralLaws : String := "Tamalean.Core.GTheory.ConstructionLaws.of_structural _ rfl"

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names'
requirements take, for the carrier of a model over multiset union, from the union's law `gate`
(`GTheory.UnionGate`): the multiset theory with the model's destructor equations, argument-wise
at every constructor but the union (`GTheory.ConstructionLaws.of_union_argwise`), or, for the full
registry of a model with ground equations (`ground`), a ground layer over it whose right-hand sides
are public constants or nullary constructors (`RTheory.withGround_constructionLaws_union`). -/
def unionLaws (ground : Bool) (gate : String) : String :=
  let opacity := "(by intro f hf hfu; cases f <;> first | rfl | exact absurd hf (by decide) | \
    exact absurd rfl hfu)"
  if ground then
    s!"Tamalean.Core.RTheory.withGround_constructionLaws_union baseRtheory groundRules _ _ {gate}\n" ++
      s!"    {opacity} (by decide)"
  else
    s!"Tamalean.Core.GTheory.ConstructionLaws.of_union_argwise {gate}\n" ++
      s!"    (Tamalean.Core.withDestructors_theory_normFreshSubterm _ _ _ _) {opacity}"

private unsafe def evalStringsImpl (e : Expr) : MetaM (List String) :=
  Meta.evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

/-- Evaluate a `List String` term with the compiled code, for data the frontend reads back. -/
@[implemented_by evalStringsImpl]
private opaque evalStrings (e : Expr) : MetaM (List String)

/-- Elaborate a term the frontend generated, in the model's namespace. -/
private def elabGenerated (src : String) : TermElabM Expr := do
  match Parser.runParserCategory (← getEnv) `term src "<tamarin_theory>" with
  | .ok stx =>
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  | .error err =>
      throwError "tamarin_theory: could not parse generated term:\n{src}\n\nerror: {err}"

/-- **The model's redundancy criteria** (`HasRedundancyCriteria`): the built-in criteria
(`Builtin.criteria`), which affect proof search only.

* For every model over Diffie-Hellman or xor that passes its requirements, normal construction
  (`{registry}NormalConstruction`, from `normal?`: the theory symbols, the carrier's layer-atom
  law and the proof that the carrier keeps the other constructors' roots off the layer, for the
  builtin's rewrite theory with the model's destructors and ground equations, `normalProofs`): no
  construction at a symbol of the theory concludes a pair or another layer atom.  The kernel
  decides the requirements here.
* For every model, pairing, Tamarin's normal-form condition N2, for implicit pairing's `pair`,
  whose projection rules the attacker has from `fst` and `snd` (`{registry}PairingHead`, whose
  requirements the kernel decides once, here).
* For every model that passes their requirements, fresh names, Tamarin's forbidden-`KD`
  condition (`{registry}FreshNames`): the kernel decides the check of the rules here, and `laws`
  proves the carrier's construction laws (`structuralLaws`, or a ground layer's).  A model that
  fails them (one with an equational builtin) is declared without the package.
* For every model, the merges, Tamarin's N5↑ and N5↓.
* For every model that passes its requirements, deconstruction before construction, Tamarin's
  N6 (`{registry}DeconstructionFirst`): the kernel decides the check of the rules here, and the
  carrier's law that it brings no argument-wise head to the root is `split`'s.  A model that fails
  them (one with an equational builtin) is declared without the package, unless its theory has
  normal deduction (below).
* For every model over multiset union that passes its requirements, union elements, Tamarin's
  condition on the `KU` of a union (`{registry}UnionElements`, from `union?`: the union symbol
  and the carrier's law for it, `unionProofs`): the elements of a union are known before it.  The
  criteria are then `Builtin.unionCriteria`, the built-in ones with it on top.  On top of that,
  fresh names when the model passes their requirements with the check reading the union element
  by element (`{registry}FreshNames`, `FreshNames.Requirements.ofUnion`): the union's law
  (`{registry}UnionGate`) and the carrier's construction laws (`unionLaws`, with `ground` for the
  full registry of a model with ground equations).  A model that fails them keeps union elements
  without fresh names; with `tamalean.criteriaInfo` the frontend names the failing rules.
* For every model with normal construction (one over Diffie-Hellman or xor) that passes its
  requirements, deconstruction at the first argument of a commutative symbol
  (`{registry}Commutative`): no step of the deconstruction rule at the second argument of
  `mult` or `⊕`, which does what the rule at the first does.  The criteria are then
  `Builtin.withCommutative`, the built-in ones with it on top, and the evidence is that of the
  built-in ones (`ReductionEvidence.extend`).
* For every such model whose theory has normal deduction and that passes its requirements
  (`deduction?`, which emits them from the names of the model's pairing head, merge facts, normal
  construction and commutative criterion, and returns the criteria, their evidence and its
  certificate as terms; `emitNormalDeduction`, for a model over Diffie-Hellman), the criteria
  are those: `Builtin.deductionCriteria`, with normal deduction right after normal construction,
  and with deconstruction before construction on top (`Builtin.deductionOrderCriteria`).

Every model also registers the checker's evidence for its criteria and the evidence's certificate
(`ReductionEvidenceSound`), whose requirements the kernel decides once too, in named theorems: the
merges of two slots that log one `KU` or conclude one `KD` (`{registry}_mergeFacts`).  `split`
names the model's protocol rules, its theory symbols, its union symbols and the proof that the
registry's normalizer brings no argument-wise head to the root (`GTheory.KeepsArgwiseRoots`):
where the kernel accepts that proof (a model without an equational builtin, one over multiset
union, and a ground layer over one of them), the evidence also has the checker over its
non-redundant traces split a logged `KU` of a pair eagerly (`Builtin.evidence`,
from `{registry}_splitFacts`), and order a deconstruction before a construction when the model
has that package.  Under Diffie-Hellman or xor, where a construction can cancel to a pair, normal
construction gives the same eager splitting (`Builtin.normalEvidence_sound`).  A model with
neither has the merges alone (`Builtin.mergeEvidence`).  With union elements the evidence also
splits a logged `KU` of a union into its elements' (`Builtin.unionEvidence`).

The facts about the registry's rules are not the criteria's: `emitRegistryEvidence` registers
them. -/
def emitRedundancyCriteria (registry : String) (split : String × String × String × String)
    (normal? : Option (String × String × String) := none)
    (union? : Option (String × String) := none)
    (deduction? : String → String → String → String →
      CommandElabM (Option (String × String × String)) := fun _ _ _ _ => pure none)
    (laws : String := structuralLaws) (ground : Bool := false) :
    CommandElabM Unit := do
  let head := s!"{registry}PairingHead"
  emitCmd (s!"def {head} : Tamalean.Core.TransparentHead {registry} :=\n" ++
    "  ⟨.pair, [AttackerRules.kdApply protocolSig fstAxiom, " ++
      "AttackerRules.kdApply protocolSig sndAxiom],\n" ++
    "    Tamalean.Core.AttackerRules.kuApply protocolSig .pair (by decide), by decide +kernel⟩")
  let (ps, thys, unions, roots) := split
  -- Each requirement is tried once its carrier's law elaborates: a model over an equational
  -- builtin fails the law at once, and does not wait for the kernel's check of its rules.
  let lawThen (law : String) (ty : String) (cmd : String) : CommandElabM Bool := do
    if ← tryEmitCmd s!"example : ({registry}).theory.{ty} :=\n  {law}" then tryEmitCmd cmd
    else pure false
  let freshName := s!"{registry}FreshNames"
  let fresh ← lawThen laws "ConstructionLaws"
    (s!"def {freshName} : Tamalean.Core.FreshNames.Requirements {registry} :=\n" ++
      s!"  .ofCheck (by decide +kernel) ({laws})")
  let orderName := s!"{registry}DeconstructionFirst"
  let order ← lawThen roots "KeepsArgwiseRoots"
    (s!"def {orderName} : Tamalean.Core.DeconstructionFirst.Requirements {registry} :=\n" ++
      s!"  ⟨by decide +kernel, {roots}⟩")
  let normalName := s!"{registry}NormalConstruction"
  let normal ← match normal? with
    | some (base, layer, offLayer) => tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"def {normalName} : Tamalean.Core.NormalConstruction.Requirements {registry} :=\n" ++
        s!"  ⟨fun f => !({base}).isOpaque f, ⟨axioms, [{ps}], {thys}, ⟨rfl, by decide +kernel⟩⟩,\n" ++
        s!"    by decide +kernel,\n    {layer},\n    {offLayer}⟩")
    | none => pure false
  let baseOpts := (if fresh then s!" (fresh := some {freshName})" else "") ++
    (if order then s!" (order := some {orderName})" else "")
  let opts := baseOpts ++ (if normal then s!" (normal := some {normalName})" else "")
  let merges := s!"{registry}_mergeFacts"
  emitCmd (s!"theorem {merges} : Tamalean.Core.MergeFacts {registry} :=\n" ++
    "  ⟨by decide +kernel, by decide +kernel⟩")
  let facts := s!"{registry}_splitFacts"
  -- Elaborated synchronously, so that a failed `decide` is caught here rather than reported later.
  -- A model with normal construction fails it (its theory cancels), and does not try.
  let splits ← if normal then pure false else tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"theorem {facts} : Tamalean.Core.SplitFacts {registry} :=\n" ++
    s!"  ⟨⟨axioms, [{ps}], {thys}, {unions}, ⟨rfl, by decide +kernel⟩⟩, by decide +kernel,\n" ++
    s!"    {roots}⟩")
  -- Union elements sit on pairing and the merges alone, which is what a model over a union has.
  let unionName := s!"{registry}UnionElements"
  let union ← match union? with
    | some (u, carrier) =>
        if splits && !fresh && !order then
          tryEmitCmd (s!"set_option Elab.async false in\n" ++
            s!"theorem {unionName} :\n" ++
            s!"    Tamalean.Core.UnionElements.Requirements {registry} [{head}] {u} :=\n" ++
            s!"  ⟨{facts}, by decide, by decide, by decide +kernel, by decide +kernel, " ++
            s!"by decide,\n    {carrier}⟩")
        else pure false
    | none => pure false
  -- Fresh names on top of union elements, with the check of the rules reading the union element by
  -- element, once the union's law and the carrier's construction laws elaborate.
  let unionFresh ← match union? with
    | some (u, carrier) =>
        if union then
          let gate := s!"{registry}UnionGate"
          if ← tryEmitCmd (s!"theorem {gate} : ({registry}).theory.UnionGate {u} :=\n" ++
              s!"  ⟨{carrier}, by decide, by decide⟩") then
            let laws := unionLaws ground gate
            let ok ← lawThen laws "ConstructionLaws" (s!"set_option Elab.async false in\n" ++
              s!"def {freshName} : Tamalean.Core.FreshNames.Requirements {registry} :=\n" ++
              s!"  .ofUnion {u} (by decide +kernel)\n    ({laws})\n    {gate}")
            if !ok && tamalean.criteriaInfo.get (← getOptions) then
              let rules : List String ← do
                try liftTermElabM do evalStrings (← elabGenerated s!"({registry}.rules.filter \
                  fun lr => !(lr.rule.grounded && \
                    lr.rule.argwiseGrounded ({registry}.theory.keptAt (some {u})))).map (·.name)")
                catch _ => pure []
              let quoted := ", ".intercalate (rules.map fun r => s!"`{r}`")
              let why := if rules.isEmpty then "the frontend could not prove its requirements"
                else s!"these of its rules have a variable of a conclusion in no subterm that a \
                  premise has below argument-wise symbols and unions, nor from a side condition: \
                  {quoted}"
              logInfo m!"tamarin_theory: no fresh names for `{registry}`, since {why}. Its \
                redundancy criteria are those without them."
            pure ok
          else pure false
        else pure false
    | none => pure false
  let unionArgs := s!"{registry} [{head}] {(union?.map (·.1)).getD ""} {unionName}"
  let unionFreshOpt := if unionFresh then s!" (some {freshName})" else ""
  -- Deconstruction at the first argument of a commutative symbol sits on the built-in criteria
  -- of a model whose constructions cancel, which is what a model over Diffie-Hellman or xor has.
  let commName := s!"{registry}Commutative"
  let comm ← if normal && !union then
      tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"theorem {commName} : Tamalean.Core.CommutativeDeconstruction.Requirements {registry} :=\n" ++
        "  ⟨by decide +kernel⟩")
    else pure false
  -- Normal deduction sits right after normal construction, under pairing, the merges and the
  -- commutative criterion: the criteria and their evidence are then the hook's.
  let deduction ← if comm then deduction? head merges normalName commName else pure none
  emitCmd (s!"instance : Tamalean.Core.HasRedundancyCriteria {registry} where\n" ++
    (if let some (criteria, _, _) := deduction then s!"  criteria := {criteria}"
      else if union then
        s!"  criteria := Tamalean.Core.Builtin.unionCriteria {unionArgs}{unionFreshOpt}"
      else if comm then
        s!"  criteria := Tamalean.Core.Builtin.withCommutative {registry} [{head}]{opts} " ++
          s!"(hc := {commName})"
      else s!"  criteria := Tamalean.Core.Builtin.criteria {registry} [{head}]{opts}"))
  let (evidence, sound) :=
    if union then
      (s!"Tamalean.Core.Builtin.unionEvidence {unionArgs} {merges}{unionFreshOpt}",
        s!"Tamalean.Core.Builtin.unionEvidence_sound {unionArgs} {merges}{unionFreshOpt}")
    else if splits then
      (s!"Tamalean.Core.Builtin.evidence {registry} [{head}] {merges}{opts}",
        s!"Tamalean.Core.Builtin.evidence_sound {registry} [{head}] {facts} {merges}{opts}")
    else if normal then
      (s!"Tamalean.Core.Builtin.evidence {registry} [{head}] {merges}{opts}",
        s!"Tamalean.Core.Builtin.normalEvidence_sound {registry} [{head}] {normalName} " ++
          s!"{merges}{baseOpts}")
    else
      (s!"Tamalean.Core.Builtin.mergeEvidence {registry} [{head}] {merges}{opts}",
        s!"Tamalean.Core.Builtin.mergeEvidence_sound {registry} [{head}] {merges}{opts}")
  -- The criterion on top enables no reduction: the evidence of the criteria below it extends.
  let (evidence, sound) := if comm then
      (s!"Tamalean.Core.Refutation.Checker.ReductionEvidence.extend (e := {evidence})",
        s!"Tamalean.Core.Refutation.Checker.ReductionEvidence.extend_sound (e := {evidence}) " ++
          s!"(h := {sound})")
    else (evidence, sound)
  let (evidence, sound) := match deduction with
    | some (_, evidence, sound) => (evidence, sound)
    | none => (evidence, sound)
  emitCmd ("instance : Tamalean.Core.Refutation.Checker.ReductionEvidence " ++
    s!"(Tamalean.Core.HasRedundancyCriteria.criteria (registry := {registry})) :=\n  " ++ evidence)
  emitCmd ("instance : Tamalean.Core.Refutation.Checker.ReductionEvidenceSound " ++
    s!"(Tamalean.Core.HasRedundancyCriteria.criteria (registry := {registry})) :=\n  " ++ sound)

/-! ## The model's default sources -/

/-- Evaluate a closed `Bool` through the kernel, which is the evaluation the emitted
`decide +kernel` replays: `some b`, or `none` if the kernel fails or gets stuck. -/
private def kernelBool? (e : Expr) : MetaM (Option Bool) := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v =>
      if v.isConstOf ``Bool.true then return some true
      if v.isConstOf ``Bool.false then return some false
      return none
  | .error _ => return none

/-- **The registry's evidence** (`RegistryEvidence`): the facts about its rules that the checkers
read, decided once here.  Each check (`GRuleRegistry.kdFromOutputsB`, `kuLoggedB`,
`kuConcludedB`, `inOnlyFromSendB`, `frFromFreshB`, `frOnlyFromFrB`) is evaluated by the kernel,
and the instance `{registry}Evidence` records the results as literals
(`RegistryEvidence.decided`), whose side condition `decide +kernel` checks again for the ones that
are `true`.  A check the kernel cannot
evaluate is recorded `false`, which only turns its reductions off.  So no reduction evaluates a
check where a plan is checked, and both checkers, over every trace and over non-redundant traces,
read the same facts. -/
def emitRegistryEvidence (registry : String) : CommandElabM Unit := do
  let checks := ["kdFromOutputsB", "kuLoggedB", "kuConcludedB", "inOnlyFromSendB", "frFromFreshB",
    "frOnlyFromFrB"]
  let values ← checks.mapM fun c => do
    let v? ← liftTermElabM do kernelBool? (← elabGenerated s!"{registry}.{c}")
    pure (v? == some true)
  let lits := " ".intercalate (values.map toString)
  emitCmd (s!"instance {registry}Evidence : Tamalean.Core.RegistryEvidence {registry} :=\n" ++
    s!"  Tamalean.Core.RegistryEvidence.decided {registry} {lits} (by decide +kernel)")

/-- The proof that the carrier of a model over Diffie-Hellman has the accessible-factor law
(`DHGroup.FactorCarrier`), which the requirements of normal deduction take: for the builtin's
rewrite theory with the model's destructor equations, and with its ground equations on top for
the full registry of a model that has some (`ground`).  No other builtin has normal deduction. -/
def deductionCarrier (theory : Option String) (ground : Bool := false) : Option String :=
  match theory with
  | some "diffie-hellman" =>
      some (if ground then "Tamalean.Theories.DHGroup.FactorCarrier.withGround _ _ _ _ _ _ _"
        else "Tamalean.Theories.DHGroup.FactorCarrier.withDestructors _ _ _ _")
  | _ => none

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) of the carrier of a model over
Diffie-Hellman, which fresh names under deconstruction before construction take: the group with
the model's destructor equations (`DHGroup.constructionLaws_withDestructors`), with its ground
equations on top for the full registry of a model that has some (`ground`,
`DHGroup.constructionLaws_withGround`).  The kernel checks the five symbols of the group, the
destructor equations' heads and the ground equations' right-hand sides. -/
def deductionFreshLaws (ground : Bool) : String :=
  if ground then
    "Tamalean.Theories.DHGroup.constructionLaws_withGround _ (by decide) _ _ (by decide) _ _ _       (by decide)"
  else "Tamalean.Theories.DHGroup.constructionLaws_withDestructors _ (by decide) _ _ (by decide)"

/-- **Normal deduction for a model over Diffie-Hellman**, the hook `emitRedundancyCriteria`
calls once the model has normal construction (`normalName`) and the commutative criterion
(`commName`).  It emits the requirements `{registry}NormalDeduction`
(`DHGroup.DeductionRequirements`): normal construction's, the carrier's accessible-factor law
(`deductionCarrier`), and three checks the kernel decides here, once: the multiplication
restriction on every rule of the registry (`DHGroup.multRestrictedB`), that the theory's symbols
are the five of the DH group (`DHGroup.symbolsOkB`), and that every rule that reads `KD` is one
the criterion's elimination covers (`NormalDeduction.readerOkB`).  Elaborated synchronously, so
that a failure is caught here.

When the kernel confirms them, it emits the requirements of deconstruction before construction
on top (`{registry}DeductionOrder`, `DHGroup.DeductionRequirements.order`), whose one check, that
the carrier's commutative symbols are the group's, the kernel decides here.  With it, it emits
the requirements of fresh names in the same criterion (`{registry}DeductionFresh`,
`DHGroup.DeductionRequirements.freshOrder`): fresh names' check of the rules without the part on
the rules that read `KD` (`FreshNames.constructOkB`, which the kernel decides here), and the
carrier's construction laws (`deductionFreshLaws`).  It returns the model's criteria
(`Builtin.deductionOrderFreshCriteria`: normal construction, normal deduction, pairing, the
merges, the commutative criterion, deconstruction before construction with fresh names), the
checker's evidence for them and its certificate, as terms; without fresh names' check, the
criteria without fresh names (`Builtin.deductionOrderCriteria`), and with `tamalean.criteriaInfo`
the frontend logs the rules with a variable of a conclusion in no subterm that a premise has
below argument-wise symbols; without deconstruction before construction, the criteria with
normal deduction alone (`Builtin.deductionCriteria`).  Otherwise the model keeps the criteria
without normal deduction, and with `tamalean.criteriaInfo` the frontend logs why: the rules that
fail the multiplication restriction (`DHGroup.unrestrictedRules`), evaluated by the compiled code,
or the other requirement that fails. -/
def emitNormalDeduction (registry : String) (theory : Option String) (ground : Bool := false)
    (head merges normalName commName : String) :
    CommandElabM (Option (String × String × String)) := do
  let some carrier := deductionCarrier theory ground | return none
  let name := s!"{registry}NormalDeduction"
  let ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"def {name} : Tamalean.Theories.DHGroup.DeductionRequirements {registry} theorySymbols :=\n" ++
    s!"  ⟨{normalName}, ⟨{carrier}, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩")
  if ok then
    let args := s!"{registry} [{head}]"
    let orderName := s!"{registry}DeductionOrder"
    let order ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"def {orderName} : Tamalean.Core.DeductionOrder.Requirements {args} :=\n" ++
      s!"  {name}.order {commName} (by decide +kernel) [{head}]")
    if order then
      -- fresh names in the same criterion, once the carrier's laws elaborate
      let laws := deductionFreshLaws ground
      let constructName := s!"{registry}FreshConstruction"
      let freshName := s!"{registry}DeductionFresh"
      let fresh ← do
        if ← tryEmitCmd s!"example : ({registry}).theory.ConstructionLaws :=\n  {laws}" then
          if ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
              s!"def {constructName} : Tamalean.Core.FreshNames.Construction {registry} :=\n" ++
              s!"  .ofCheck (by decide +kernel) ({laws})") then
            tryEmitCmd (s!"def {freshName} : Tamalean.Core.DeductionOrder.FreshRequirements " ++
              s!"{registry} {orderName}.deduction.deduction :=\n  {name}.freshOrder {constructName}")
          else pure false
        else pure false
      if fresh then
        let fargs := s!"{orderName} {freshName}"
        return some (s!"Tamalean.Core.Builtin.deductionOrderFreshCriteria {args} {fargs}",
          s!"Tamalean.Core.Builtin.deductionOrderFreshEvidence {args} {merges} {fargs}",
          s!"Tamalean.Core.Builtin.deductionOrderFreshEvidence_sound {args} {merges} {fargs}")
      if tamalean.criteriaInfo.get (← getOptions) then
        let rules : List String ← do
          try liftTermElabM do evalStrings (← elabGenerated s!"({registry}.rules.filter \
            fun lr => !(lr.rule.grounded && \
              lr.rule.argwiseGrounded {registry}.theory.argwiseAt)).map (·.name)")
          catch _ => pure []
        let quoted := ", ".intercalate (rules.map fun r => s!"`{r}`")
        let why := if rules.isEmpty then "the frontend could not prove its requirements"
          else s!"these of its rules have a variable of a conclusion in no subterm that a premise \
            has below argument-wise symbols, nor from a side condition: {quoted}"
        logInfo m!"tamarin_theory: no fresh names for `{registry}`, since {why}. Its \
          redundancy criteria are those without them."
      return some (s!"Tamalean.Core.Builtin.deductionOrderCriteria {args} {orderName}",
        s!"Tamalean.Core.Builtin.deductionOrderEvidence {args} {merges} {orderName}",
        s!"Tamalean.Core.Builtin.deductionOrderEvidence_sound {args} {merges} {orderName}")
    let reqs := s!"{name}.requirements {commName}"
    return some (s!"Tamalean.Core.Builtin.deductionCriteria {args} {reqs}",
      s!"Tamalean.Core.Builtin.deductionEvidence {args} {merges} {reqs}",
      s!"Tamalean.Core.Builtin.deductionEvidence_sound {args} {merges} {reqs}")
  if tamalean.criteriaInfo.get (← getOptions) then
    let names (src : String) : CommandElabM (List String) := do
      try liftTermElabM do evalStrings (← elabGenerated src)
      catch _ => pure []
    let quoted (rs : List String) := ", ".intercalate (rs.map fun r => s!"`{r}`")
    let unrestricted ← names
      s!"Tamalean.Theories.DHGroup.unrestrictedRules theorySymbols {registry}"
    let symbols ← names s!"if Tamalean.Theories.DHGroup.symbolsOkB theorySymbols \
      {normalName}.inT then [] else [\"symbols\"]"
    let readers ← names s!"({registry}.rules.filter fun lr => \
      !Tamalean.Core.NormalDeduction.readerOkB {registry} {normalName}.inT lr).map (·.name)"
    let why :=
      if !unrestricted.isEmpty then
        s!"these of its rules fail the multiplication restriction: {quoted unrestricted} \
          (outside the exponents of a conclusion, a product or a variable that no premise \
          exposes and that is no product of terms the attacker knows)"
      else if !symbols.isEmpty then
        "the symbols of its theory are not the five of the DH group alone"
      else if !readers.isEmpty then
        s!"these of its rules read `KD` in a way the criterion's elimination does not cover: \
          {quoted readers}"
      else "the frontend could not prove its requirements"
    logInfo m!"tamarin_theory: no normal deduction for `{registry}`, since {why}. Its \
      redundancy criteria are those without it."
  return none

/-- **The theory's facts for the leaf tactics** (`Leaf.LeafTheory`), for a model over a builtin
with a lemma set for Lean's context, so a leaf in Lean's context gets the theory's lemmas:

* `diffie-hellman`: the carrier is a carrier of the DH group (`DHGroup.DHCarrier`), since its
  rewrite theory is over the DH group (`DHGroup.OverDH`, through the model's destructor and,
  with `ground`, ground layers); `DHGroup.leafTheory`;
* `multiset`: the carrier has the union (`Multiset.MsetCarrier`), since the union is a union of
  its rewrite theory (`RTheory.UnionAt`, through the same layers); `Multiset.leafTheory`;
* `xor`: the carrier has xor (`Xor.XorCarrier`), through the destructor layer; `Xor.leafTheory`.
  (The ground layer keeps xor's bag law too, but that proof is not written: a registry with
  ground equations over xor gets no lemma set.)

Other builtins have none yet. -/
def emitLeafTheory (theory : Option String) (registry : String) (ground : Bool := false) :
    CommandElabM Unit := do
  match theory with
  | some "diffie-hellman" =>
      let base := "(Tamalean.Theories.DHGroup.OverDH.withDestructors \
        (Tamalean.Theories.DHGroup.rtheory_overDH theorySymbols) destructors _ _)"
      let over := if ground
        then s!"(Tamalean.Theories.DHGroup.OverDH.withGround {base} groundRules _ _)" else base
      emitCmd (s!"instance : Tamalean.Core.Refutation.Leaf.LeafTheory {registry} :=\n" ++
        s!"  Tamalean.Theories.DHGroup.leafTheory {registry} .exp .mult .inv .one .DH_neutral\n" ++
        s!"    (Tamalean.Theories.DHGroup.OverDH.dhCarrier {over})")
  | some "multiset" =>
      let base := "(Tamalean.Core.RTheory.withDestructors_unionAt _ destructors _ _ \
        (Tamalean.Theories.Multiset.unionAt _))"
      let unionAt := if ground
        then s!"(Tamalean.Core.RTheory.withGround_unionAt baseRtheory groundRules _ _ {base})"
        else base
      emitCmd (s!"instance : Tamalean.Core.Refutation.Leaf.LeafTheory {registry} :=\n" ++
        s!"  Tamalean.Theories.Multiset.leafTheory {registry} .mun\n" ++
        s!"    (Tamalean.Theories.Multiset.msetCarrier {unionAt})")
  | some "xor" =>
      unless ground do
        emitCmd (s!"instance : Tamalean.Core.Refutation.Leaf.LeafTheory {registry} :=\n" ++
          s!"  Tamalean.Theories.Xor.leafTheory {registry} .xor .zero\n" ++
          "    (Tamalean.Theories.Xor.xorCarrier_withDestructors _ _ destructors _ _)")
  | _ => pure ()

/-- **The model's source tables, as its graph sources**: the table computed with its redundancy
criteria and the table over every trace (`source_table`, `source_table_all_traces`), each with
the entries the kernel decides are in the completeness statements' scope only (decision A), and
each registered as graph sources with its certificate (`SourceEntry.graphSources`:
`DefaultGraphSourcesUnderCriteria` with `CertifiedGraphSourcesOn`, `DefaultGraphSources` with
`CertifiedGraphSources`, from the entries' certificates by `SourceEntry.graphSourcesExtendOn`).
`certify` and `certify_all_traces` read them, before the rules, and read no source refinement
beside them; the step tactics and the search for a trace read the model's `DefaultSources`, the
families derived from the registry where it has them.  With `allTraces` false, for a model with
derived families, only the table with the criteria: `certify_all_traces` keeps the families,
since over every trace, where no criterion closes a case, the table's cases by sending rule
multiply the branches of a search that fails (a dead end of `MinimalPSK` over every trace, a
minute with the families, did not end in twenty with the table).  None over a theory that is
no destructor layer over free constructors (an equational builtin, or ground equations), which
the command refuses, and none where the proof library, which states the certificates, is not
loaded.  The instances have priority `mid`: a model file that registers graph sources of its
own overrides them. -/
def emitSourceTables (registry : String) (allTraces : Bool := true) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains `Tamalean.Core.Refutation.Checker.SourceEntry.graphSourcesExtendOn &&
      env.contains `Tamalean.Core.Refutation.Interactive.sourceTableStx do return
  let structural ← liftTermElabM do
    kernelBool? (← elabGenerated s!"{registry}.theory.constructorStructural")
  unless structural == some true do return
  let ns := "Tamalean.Core.Refutation.Checker"
  let T := s!"{registry}_sourceTable"
  let TAll := s!"{registry}_sourceTableAll"
  let R := s!"(Tamalean.Core.HasRedundancyCriteria.criteria (registry := {registry}))"
  emitCmd s!"source_table {T} for {registry}"
  emitCmd (s!"instance (priority := mid) : {ns}.DefaultGraphSourcesUnderCriteria {registry} :=\n" ++
    s!"  ⟨{ns}.SourceEntry.graphSources {T}, []⟩")
  emitCmd (s!"instance : {ns}.CertifiedGraphSourcesOn {registry} {R}.NonRedundant\n" ++
    s!"    ({ns}.SourceEntry.graphSources {T}) :=\n" ++
    s!"  ⟨{ns}.SourceEntry.graphSourcesExtendOn {registry} [] {R} (by simp) (by simp) " ++
    s!"{T}.checked⟩")
  -- PROBE (pr5-prep, not for a PR): the every-trace tables of options (b) and (c), for every
  -- structural model, which `certify_all_traces` reads under `tamalean.probe.allTraces`
  -- (every-trace-speed: the capped table only under `tamalean.probe.emitCap`, which no
  -- measurement here needs; it costs 5–6 s per model)
  let cap := if tamalean.probe.emitCap.get (← getOptions) then
      [("ProbeGraphSourcesCap", s!"{registry}_sourceTableAllCap",
        "tamalean.probe.sourceTableMaxCases 2")]
    else []
  for (cls, T', opt) in [("ProbeGraphSourcesDepth0", s!"{registry}_sourceTableAll0",
        "tamalean.sourceTableDepth 0"),
      -- every-trace-speed: the shallow unfolding (graph PR 3's first branch), option "shallow"
      ("ProbeGraphSourcesShallow", s!"{registry}_sourceTableAllShallow",
        "tamalean.sourceTableShallow true")] ++ cap do
    emitCmd s!"set_option {opt} in\nsource_table_all_traces {T'} for {registry}"
    emitCmd (s!"instance : {ns}.{cls} {registry} :=\n" ++
      s!"  ⟨{ns}.SourceEntry.graphSources {T'}⟩")
    emitCmd (s!"instance : {ns}.CertifiedGraphSources {registry}\n" ++
      s!"    ({ns}.SourceEntry.graphSources {T'}) :=\n" ++
      s!"  ⟨{ns}.SourceEntry.graphSourcesExtendOn_all {registry} [] (by simp) (by simp) " ++
      s!"{T'}.checked⟩")
  unless allTraces do return
  emitCmd s!"source_table_all_traces {TAll} for {registry}"
  emitCmd (s!"instance (priority := mid) : {ns}.DefaultGraphSources {registry} :=\n" ++
    s!"  ⟨{ns}.SourceEntry.graphSources {TAll}, []⟩")
  emitCmd (s!"instance : {ns}.CertifiedGraphSources {registry}\n" ++
    s!"    ({ns}.SourceEntry.graphSources {TAll}) :=\n" ++
    s!"  ⟨{ns}.SourceEntry.graphSourcesExtendOn_all {registry} [] (by simp) (by simp) " ++
    s!"{TAll}.checked⟩")

/-- **No derived sources for `registry`**, since `why`: register the reason as the registry's
`SourcesDiagnostic`, for `certify`'s reports, and log it if `tamalean.sourcesInfo` is set; and
the model's source tables, where it can have them (`emitSourceTables`). -/
def noDerivedSources (registry why : String) : CommandElabM Unit := do
  emitCmd s!"instance : Tamalean.Core.SourcesDiagnostic {registry} := ⟨{why.quote}⟩"
  if tamalean.sourcesInfo.get (← getOptions) then
    logInfo m!"tamarin_theory: no derived `DefaultSources` for `{registry}`, since {why}. \
      `certify` falls back to the raw sources unless sources are given with `using` or by an \
      instance."
  emitSourceTables registry

/-- Why a model over an equational builtin gets no derived sources: the derivation reads every
`KD` fact as a deconstruction of an output by a destructor equation, which the builtin's
theory-deconstruction rules (`d_exp`, `d_xor`) and union deconstruction (`d_union`) break.
A model over Diffie-Hellman or xor registers sources of its own; a model over multiset union
gets those of the exposure analysis (`emitExposureSources`). -/
def builtinWhy (tables : Tables) : String :=
  s!"the derivation is for models without an equational builtin, and this one has \
    `{tables.theory.getD ""}`"

/-- **The model's default sources** (`DefaultSources`), derived from the registry
(`RegistrySources.derivedDefaultSources`), so that `certify` needs no `using` clause.

The registry's carrier is structural (`GTheory.ofRTheoryCS`), argument-wise at every
constructor.  The frontend computes the anchored heads (`RegistrySources.anchoredHeads`) with
the compiled code and passes them as data, then evaluates the registry checks through the
kernel.  Only if they pass does it emit the instance, after the theorem `<registry>_sourcesCheck`
whose proof `decide +kernel` replays the checks, so the generated code always compiles; and the
sources' certificates from the same theorem: an instance of `CertifiedSources`, proved by
`derivedDefaultSourcesStructural_sound` (they cover every producer of a fact), an instance of
`ExactSources`, proved by `derivedDefaultSourcesStructural_exact` (the derivation each of
their cases records runs), and an instance of `StepRecordingSources`, proved by
`derivedDefaultSourcesStructural_recordsSteps` (each case records the attacker steps of its
derivation in the context), an instance of `DestructorFreeSources`, proved by
`derivedDefaultSourcesStructural_destructorFree` (a case for a fact and a context without
destructors applies none), and an instance of `PrimeFreeSources`, proved by
`derivedDefaultSourcesStructural_primeFree` (a case for a fact and a context whose names have no
prime has none).  Otherwise it registers which
checks fail as the registry's `SourcesDiagnostic` (`noDerivedSources`).  The instance has priority `mid`: a model file that
declares its own `DefaultSources` for the registry, at the default priority, overrides it, as
does a `local instance` in a file that wants other sources.  The sources are proof aids: the
`DefaultSources` instance registers their data, the `CertifiedSources` instance their
certificate, and none changes what a lemma means. -/
def emitDerivedSources (registry ps : String) : CommandElabM Unit := do
  -- Untrusted data: a head the walk rejects makes the kernel check below fail, never unsound.
  let heads : List String ← do
    try
      liftTermElabM do
        evalStrings (← elabGenerated
          s!"(Tamalean.Core.RegistrySources.anchoredHeads {registry} axioms \
            (Tamalean.Core.RegistrySources.constructorArgwise protocolSig)).map protocolSig.funName")
    catch _ => pure []
  let headsSrc :=
    "([" ++ ", ".intercalate (heads.map fun n => s!"Fun.{ctorId n}") ++ "] : List Fun)"
  let args := s!"{registry} axioms {ps} {headsSrc}"
  let check := s!"Tamalean.Core.RegistrySources.structuralCheck {args}"
  let checks := s!"Tamalean.Core.RegistrySources.structuralChecks {args}"
  let build := s!"Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural {args} rfl"
  if (← liftTermElabM do kernelBool? (← elabGenerated check)) == some true then
    let checked := s!"{registry}_sourcesCheck"
    emitCmd s!"theorem {checked} : {check} = true := by decide +kernel"
    emitCmd (s!"instance (priority := mid) : Tamalean.Core.DefaultSources {registry} :=\n" ++
      s!"  ⟨{build} {checked}⟩")
    emitCmd (s!"instance : Tamalean.Core.CertifiedSources ({build} {checked}) :=\n" ++
      s!"  ⟨Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_sound {args} rfl " ++
        s!"{checked}⟩")
    emitCmd (s!"instance : Tamalean.Core.ExactSources ({build} {checked}) :=\n" ++
      s!"  Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_exact {args} rfl " ++
        s!"{checked}")
    emitCmd (s!"instance : Tamalean.Core.StepRecordingSources ({build} {checked}) :=\n" ++
      s!"  Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_recordsSteps {args} " ++
        s!"rfl {checked}")
    emitCmd (s!"instance : Tamalean.Core.DestructorFreeSources ({build} {checked}) :=\n" ++
      s!"  Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_destructorFree {args} " ++
        s!"rfl {checked}")
    emitCmd (s!"instance : Tamalean.Core.PrimeFreeSources ({build} {checked}) :=\n" ++
      s!"  Tamalean.Core.RegistrySources.derivedDefaultSourcesStructural_primeFree {args} " ++
        s!"rfl {checked}")
    emitSourceTables registry (allTraces := false)
  else
    let failed : List String ← do
      try
        liftTermElabM do
          evalStrings (← elabGenerated s!"(({checks}).filter (!·.2)).map (·.1)")
      catch _ => pure []
    noDerivedSources registry <| if failed.isEmpty then
        "the kernel could not evaluate its registry checks"
      else "these registry checks fail: " ++ "; ".intercalate failed

/-! ## The default sources of a model over multiset union -/

mutual
/-- A term pattern as the Lean source the frontend writes for it (`genTerm`'s spelling). -/
partial def patternSrc {TSig : GTermSignature} : GTermPattern TSig → String
  | .metaVar m => s!".metaVar ⟨{m.val}⟩"
  | .fresh n => s!".fresh {n}"
  | .const c => s!".const {c.quote}"
  | .func f ps => s!".func .{ctorId (TSig.funName f)} [{", ".intercalate (patternsSrc ps)}]"

partial def patternsSrc {TSig : GTermSignature} : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => patternSrc p :: patternsSrc ps
end

/-- An entry of an exposure table as Lean source in the model's namespace, where a rule is named
as the theory names it: what the frontend prints the analysis's result with, to emit it as
data. -/
def entrySrc {Sig : GProtocolSignature} (e : Exposure.ExposureEntry Sig) : String :=
  let site := fun (s : GLawfulProtocolRule Sig × Sig.GTermPattern × TermMetaId) =>
    s!"({s.1.rule.name}, {patternSrc s.2.1}, ⟨{s.2.2.val}⟩)"
  s!"⟨{e.rule.rule.name}, [{", ".intercalate (e.sites.map site)}]⟩"

/-- What the exposure analysis of a model over an equational builtin with a union is built from:
the builtin's rewrite theory, whose symbols' positions the open table opens, and, given the proof
that the union symbol is a union of the registry's carrier (`unionProofs`), the proofs of the
carrier's two laws (`Exposure.ExposureLaw`, `Exposure.UnionExposure`), which the theory's package
states for the builtin with any destructor equations.  Only `multiset` has them. -/
def exposureProofs : Option String → Option (String × String × (String → String))
  | some "multiset" =>
      some ("RTheory.ofAC (AC.acSpec₁ Fun.mun)",
        "Tamalean.Theories.Multiset.exposureLaw_withDestructors (Sig := protocolSig) Fun.mun\n    \
          destructors _ _",
        fun carrier =>
          s!"Tamalean.Theories.Multiset.unionExposure\n    ({carrier})\n    destructors")
  | _ => none

/-- **The default sources of a model over multiset union** (`DefaultSources`): the sources of the
exposure analysis (`Exposure.tableSources`), which say through which outputs a fresh name that a
protocol rule drew can reach the attacker, for every `KU` of such a name.  The analysis follows a
name through every rule, the attacker's union deconstruction included
(`Exposure.strictSites` with the model's union symbols).

What the sources rest on is stated in named theorems, each elaborated here: the carrier's two
laws for the open table `<registry>_exposureOpen` (`proofs`, from the theory's package and the
proof `carrier` that the union symbol is a union of the carrier), that the carrier fixes
constants, and the two checks of the registry's fresh names.  The table is the analysis's result
(`Exposure.exposureTable`), computed with the compiled code and emitted as data,
`<registry>_exposureTable`; the kernel re-checks it against the analysis in
`<registry>_exposureTable_valid`, so the data is untrusted.  The instance has priority `mid`, as
the derived sources' has, and its covering certificate is the `CertifiedSources` instance, by
`Exposure.tableSources_sound`.

When a theorem does not elaborate, or the analysis checks for no rule that draws a fresh name,
the registry gets no sources, and the reason is its `SourcesDiagnostic` (`noDerivedSources`). -/
def emitExposureSources (registry unions : String)
    (proofs : String × String × (String → String)) (carrier : String) : CommandElabM Unit := do
  let (base, law, unionLaw) := proofs
  let ns := "Tamalean.Core.Exposure"
  let opn := s!"{registry}_exposureOpen"
  emitCmd (s!"def {opn} : {ns}.OpenTable protocolSig :=\n" ++
    s!"  {ns}.theoryOpen ({base}) destructors")
  let stated : List (String × String × String) :=
    [("exposureLaw", s!"{ns}.ExposureLaw {registry}.theory {opn}", law),
     ("unionExposure", s!"{ns}.UnionExposure {registry}.theory {opn} {unions}", unionLaw carrier),
     ("constsFixed", s!"{ns}.ConstsFixed {registry}.theory",
        s!"fun c => {registry}.theory.atomsFixed.2 c"),
     ("freshPayload", s!"{registry}.freshPayloadCheck = true", "by decide"),
     ("frFromFresh", s!"{registry}.frFromFresh",
        "Tamalean.Core.GRuleRegistry.frFromFresh_of_B (by decide)")]
  for (name, statement, proof) in stated do
    unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"theorem {registry}_{name} : {statement} :=\n  {proof}") do
      noDerivedSources registry s!"the exposure analysis needs `{registry}_{name}`, \
        `{statement}`, which does not check for this model"
      return
  -- Untrusted data: an entry that is not the analysis's makes the kernel check below fail.
  let analysis := s!"{registry}.theory.argwise {opn} {unions} {registry}.rules"
  let entries : List String ← do
    try
      liftTermElabM do
        evalStrings (← elabGenerated
          s!"(({ns}.exposureTable {analysis}).map Tamalean.Core.Frontend.entrySrc : List String)")
    catch _ => pure []
  if entries.isEmpty then
    noDerivedSources registry "the exposure analysis checks for no rule that draws a fresh name"
    return
  let table := s!"{registry}_exposureTable"
  emitCmd (s!"def {table} : List ({ns}.ExposureEntry protocolSig) :=\n  [" ++
    ",\n   ".intercalate entries ++ "]")
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {table}_valid :\n    ({table}).all ({ns}.entryValid {analysis}) = true := by\n" ++
      "  decide +kernel") do
    noDerivedSources registry "the kernel does not confirm the exposure table the frontend \
      computed"
    return
  let args := s!"{registry} {opn} {registry}_exposureLaw {registry}_unionExposure \
    {registry}_constsFixed {registry}_freshPayload {registry}_frFromFresh {table} {table}_valid"
  let source := s!"{registry}_exposureSource"
  emitCmd (s!"def {source} : Tamalean.Core.SourceRefinement {registry} :=\n" ++
    s!"  {ns}.tableSources {args}")
  emitCmd (s!"instance (priority := mid) : Tamalean.Core.DefaultSources {registry} := " ++
    s!"⟨[{source}]⟩")
  emitCmd (s!"instance : Tamalean.Core.CertifiedSources [{source}] :=\n" ++
    s!"  ⟨by simp only [List.mem_singleton, forall_eq]; exact {ns}.tableSources_sound {args}⟩")
  -- The same analysis as a graph source, which `certify` reads in place of the source above: its
  -- carrier collapses no constructor to a name (`GTheory.FreshSafeOnConstructors`), so the step
  -- that logs a name's `KU` is a `coerce`.  Where that does not check, the model keeps the source
  -- above alone.
  let fresh := s!"{registry}_freshSafeOnConstructors"
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {fresh} : {registry}.theory.FreshSafeOnConstructors :=\n" ++
      "  Tamalean.Core.GRuleRegistry.freshSafeOnConstructors_of_ofAC_destructors rfl\n" ++
      "    (fun f => by cases f <;> decide)") do
    return
  let graph := s!"{registry}_exposureGraphSource"
  let ck := "Tamalean.Core.Refutation.Checker"
  emitCmd (s!"def {graph} : {ck}.GraphSource protocolSig :=\n" ++
    s!"  {ns}.graphSource {registry} (fun f => protocolSig.isDestructor f) {table}")
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {graph}_extendsOn : {graph}.ExtendsOn {registry} fun _ => True := by\n" ++
      s!"  intro _ hv hn\n" ++
      s!"  exact {ns}.graphSource_extendsOn {registry} {opn} {registry}_exposureLaw " ++
      s!"{registry}_unionExposure {registry}_constsFixed {registry}_freshPayload " ++
      s!"{registry}_frFromFresh ({ns}.collapseLaw_of_freshSafeOnConstructors {fresh}) " ++
      s!"{table}_valid (fun _ => True) hv hn") do
    return
  emitCmd (s!"instance (priority := mid) : {ck}.DefaultGraphSources {registry} := ⟨[{graph}], []⟩")
  emitCmd (s!"instance : {ck}.CertifiedGraphSources {registry} [{graph}] :=\n" ++
    s!"  ⟨by simp only [List.mem_singleton, forall_eq]; intro _ hv hn; " ++
    s!"exact {graph}_extendsOn hv hn⟩")

/-! ## The requirements of the bridge to the full attacker -/

/-- **No requirements of the bridge to the full attacker for `registry`**, since `why`: register the
reason as the registry's `FullAttackerDiagnostic`, which the tactics' refusal of a lemma stated
against its full attacker repeats. -/
def noFullAttacker (registry why : String) : CommandElabM Unit :=
  emitCmd s!"instance : Tamalean.Core.FullAttackerDiagnostic {registry} := ⟨{why.quote}⟩"

/-- The opacity proof the frontend's carriers take (every destructor symbol is opaque to the
base theory, or every symbol of the theory is no destructor), by cases on the symbols. -/
def opacityProof : String :=
  "(by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))"

/-- **The proofs of the bridge's two laws for the carrier the frontend builds**: that it reads the
destructor equations (`GTheory.DestructorNormal`) and where the attacker's knowledge comes from
(`DestructorConstructions.KUOrigin`), for a model over the equational builtin `theory` (`none`:
without one) and, with `ground`, with a layer of ground equations on top.

* Without a builtin and over multiset union, the theory does not cancel, and the origin is the
  roots' (`KUOrigin.of_roots`), from the carrier's no-cancellation law, whose lemma takes the
  arguments of the `DestructorNormal` lemma: `GTheory.destructorNormal_ofRTheoryCS` /
  `…_withGround`, `…_withDestructors_theory` / `…_withGround_theory`.
* Over xor or Diffie-Hellman the theory cancels, and the origin is the model's normal-construction
  evidence (`KUOrigin.of_normalConstruction`, `{registry}NormalConstruction`), which the frontend
  declares with the redundancy criteria; the laws are the theory's
  (`Tamalean.Theories.Xor.Swap.destructorNormal`, `Tamalean.Theories.DHGroup.Swap.destructorNormal`,
  and their `…_withGround` for a ground layer on top).
* An equational builtin the bridge has no law for: the reason, as an error. -/
def fullAttackerProofs (theory : Option String) (ground : Bool) (registry : String) :
    Except String (String × String) :=
  let roots (normal noCancel args : String) : Except String (String × String) :=
    .ok (s!"Tamalean.Core.GTheory.{normal} {args}",
      s!"fun hok => Tamalean.Core.DestructorConstructions.KUOrigin.of_roots hok\n" ++
        s!"    (Tamalean.Core.GTheory.{noCancel} {args})")
  let cancel (normal : String) : Except String (String × String) :=
    .ok (normal, "fun _ => Tamalean.Core.DestructorConstructions.KUOrigin.of_normalConstruction " ++
      s!"{registry}NormalConstruction")
  let groundArgs := "_ _ _ _ _ _ _ (by decide) (by decide)"
  match theory, ground with
  | none, false => roots "destructorNormal_ofRTheoryCS" "noCancel_ofRTheoryCS"
      s!"_ _ _\n    {opacityProof}"
  | none, true => roots "destructorNormal_withGround" "noCancel_withGround"
      s!"{groundArgs} (fun _ => rfl)"
  | some "multiset", false =>
      roots "destructorNormal_withDestructors_theory" "noCancel_withDestructors_theory"
        s!"_ _ _ _ (by decide)\n    {opacityProof}\n    (RTheory.ofAC_unionAt_of_not_opaque _)"
  | some "multiset", true =>
      roots "destructorNormal_withGround_theory" "noCancel_withGround_theory"
        s!"{groundArgs}\n    {opacityProof}\n    (RTheory.ofAC_unionAt_of_not_opaque _)"
  | some "xor", false =>
      cancel "_root_.Tamalean.Theories.Xor.Swap.destructorNormal _ _ _ _ rfl rfl (by decide)"
  | some "diffie-hellman", false =>
      cancel ("Tamalean.Theories.DHGroup.Swap.destructorNormal _ _ _\n" ++
        s!"    {opacityProof} (by decide)")
  | some "diffie-hellman", true =>
      cancel ("Tamalean.Theories.DHGroup.Swap.destructorNormal_withGround _ _ _\n" ++
        s!"    {opacityProof} (by decide) _ _ _ (by decide)")
  | some "xor", true =>
      cancel ("_root_.Tamalean.Theories.Xor.Swap.destructorNormal_withGround _ _ _ _ rfl rfl " ++
        "(by decide)\n    _ _ _ (by decide)")
  | some other, _ => .error s!"the bridge to the full attacker has no law for the equational \
      builtin `{other}`"

/-- **The requirements of the bridge to the full attacker**
(`DestructorConstructions.Requirements`), as the instance `FullAttackerRequirements` the tactics
find: `{registry}FullAttacker`, with the carrier's laws from `fullAttackerProofs` (`theory`,
`ground`).  Its check (`DestructorConstructions.okB`) is read off the registry's shape, the default
attacker's rules and then protocol rules (`okB_of_default`), and the kernel decides what is left,
which reads the protocol rules and the destructor equations only (`okRestB`).  With
`sameRulesAs`, the check is carried over from that registry's requirements, whose rules are the
same (`okB_of_sameRules`), and only its part that reads the normalizer is decided: a model with
ground equations decides it once, for `baseRegistry`.  A carrier over a cancelling theory takes
the model's normal-construction evidence, which must have been declared.
Elaborated synchronously, so that a failure is caught here; the model then gets the reason as its
`FullAttackerDiagnostic` instead, with the requirements that fail
(`DestructorConstructions.checks`), evaluated by the compiled code.  Returns whether it
declared the instance. -/
def emitFullAttacker (registry : String) (theory : Option String) (ground : Bool := false)
    (sameRulesAs : Option String := none) : CommandElabM Bool := do
  if let .error why := fullAttackerProofs theory ground registry then
    noFullAttacker registry why
    return false
  let .ok (normal, origin) := fullAttackerProofs theory ground registry | return false
  let cancels := theory == some "xor" || theory == some "diffie-hellman"
  let evidence := s!"{registry}NormalConstruction"
  if cancels && !(← getEnv).contains ((← getCurrNamespace) ++ evidence.toName) then
    noFullAttacker registry s!"the model has the equational builtin `{theory.getD ""}`, whose \
      constructions cancel, and the frontend has no normal-construction evidence for it \
      (`{evidence}`), which says where the attacker's knowledge comes from"
    return false
  let name := s!"{registry}FullAttacker"
  -- the check: carried over from a registry with the same rules, or read off the registry's
  -- shape with what is left of it decided by the kernel, or, should that not elaborate, the whole
  -- of it decided by the kernel
  let okProofs := match sameRulesAs with
    | some other => ["Tamalean.Core.DestructorConstructions.okB_of_sameRules " ++
        s!"{other}FullAttacker.ok rfl rfl (by decide +kernel)"]
    | none => ["Tamalean.Core.DestructorConstructions.okB_of_default rfl rfl (by decide +kernel)",
        "by decide +kernel"]
  let mut ok := false
  for okProof in okProofs do
    unless ok do
      ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"def {name} : Tamalean.Core.DestructorConstructions.Requirements {registry} where\n" ++
        "  destructors := destructors\n" ++
        s!"  ok := {okProof}\n" ++
        s!"  normal := {normal}\n" ++
        s!"  origin := {origin}")
  if ok then
    emitCmd s!"instance : Tamalean.Core.FullAttackerRequirements {registry} := ⟨{name}⟩"
    return true
  let failed : List String ← do
    try
      liftTermElabM do
        evalStrings (← elabGenerated s!"((Tamalean.Core.DestructorConstructions.checks \
          {registry} destructors).filter (!·.2)).map (·.1)")
    catch _ => pure []
  noFullAttacker registry <| if failed.isEmpty then
      "the frontend could not prove the model's requirements for the bridge to the full attacker"
    else "the model fails these of its requirements for the bridge to the full attacker: " ++
      "; ".intercalate failed
  return false

/-- The registry's flag that every rule is constructor-only (`GRuleRegistry.constructorOnly`), set
to `true` and proved once, here: the default attacker is constructor-only and the model's rules are
protocol rules (`GRuleRegistry.rules_constructorOnly_of_default_protocol`).  The checker's gates
then read a constant instead of checking every rule's patterns in every proof. -/
def constructorOnlyFields : String :=
  "  constructorOnly := true\n" ++
  "  constructorOnly_sound := fun _ =>\n" ++
  "    Tamalean.Core.GRuleRegistry.rules_constructorOnly_of_default_protocol (by decide)\n"

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names'
requirements take, for the carrier of a model with ground equations: a ground layer over the
model's destructor layer, whose base is argument-wise at every constructor (`opacityProof`) and
whose right-hand sides are public constants or nullary constructors
(`RTheory.withGround_constructionLaws`).  Over a builtin the base is not argument-wise at the
builtin's symbols, the proof does not elaborate, and the model has no fresh names. -/
def groundLaws : String :=
  "Tamalean.Core.RTheory.withGround_constructionLaws baseRtheory groundRules _ _\n" ++
    s!"    {opacityProof} (by decide)"

/-- **A model with ground equations.**  The theory is a stack: the builtin, the model's
destructor equations (`RTheory.withDestructors`) on top of it, and the ground equations
(`RTheory.withGround`) on top of that.  The block emits both ends of the last step.

* `baseRtheory` and `baseRegistry` are the model without its ground equations: exactly the
  theory and registry the block would emit if the ground equations were deleted.
* `rtheory` and `registry` are the model, over the whole theory, and `registry` has the
  same rules.

Each registry gets its `ModuloTheory`, `RegistryEvidence` and `HasRedundancyCriteria` instances.
The ground equations are neither destructors nor `axioms` (so they give no destruction rule), and
their symbols keep their construction rules, as in Tamarin.  Every side condition of the layer is
re-checked by `decide`. -/
def emitGroundModel (tables : Tables) (groundDefs : Array (String × String))
    (attackerRules ruleNames : String) : CommandElabM Unit := do
  for (_, axDef) in groundDefs do emitCmd axDef
  emitCmd ("def groundRules : GroundRules protocolSig.toGTermSignature where\n" ++
    "  rules := [" ++ String.intercalate ", " (groundDefs.toList.map (·.1)) ++ "]\n" ++
    "  rhs_ground := by decide\n" ++
    "  heads_nodup := by decide\n" ++
    "  args_freshFree := by decide")
  let (base, composable) := builtinRTheory tables.theory
  emitCmd ("def destructors : DestructorRules protocolSig.toGTermSignature where\n" ++
    "  rules := axioms.map (·.rule)\n" ++
    "  rhs_var := by decide\n" ++
    "  heads_nodup := by decide\n" ++
    "  args_freshFree := by decide")
  emitCmd ("def baseRtheory : RTheory protocolSig.toGTermSignature :=\n" ++
    s!"  RTheory.withDestructors ({base}) destructors ({composable}) \
      ⟨by decide, by decide⟩")
  let baseTheoryField :=
    if tables.theory.isNone then
      "  theory := GTheory.ofRTheoryCS baseRtheory\n" ++
        "    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))\n"
    else "  theory := GTheory.ofRTheory baseRtheory\n"
  emitCmd ("def rtheory : RTheory protocolSig.toGTermSignature :=\n" ++
    s!"  RTheory.withGround baseRtheory groundRules (withDestructors_alienSubterm _ _ _ _) \
      ⟨by decide, by decide, by decide, by decide⟩")
  emitCmd (s!"def baseRegistry : GRuleRegistry protocolSig where\n" ++
    s!"  rules := {attackerRules} ++ [{ruleNames}]\n" ++ baseTheoryField ++ constructorOnlyFields)
  emitCmd (s!"def registry : GRuleRegistry protocolSig where\n" ++
    s!"  rules := {attackerRules} ++ [{ruleNames}]\n" ++
    "  theory := GTheory.ofRTheory rtheory\n" ++ constructorOnlyFields)
  emitCmd ("instance : Tamalean.Core.ModuloTheory baseRegistry := \
    Tamalean.Core.ModuloTheory.ofCarrier baseRegistry baseRtheory.equations _ rfl \
    (fun s t => (GTheory.ofRTheory_termEq_iff baseRtheory s t).symm) \
    (fun _ => rfl) (fun _ => rfl)")
  emitCmd ("instance : Tamalean.Core.ModuloTheory registry := \
    Tamalean.Core.ModuloTheory.ofCarrier registry rtheory.equations _ rfl \
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm) \
    (fun _ => rfl) (fun _ => rfl)")
  -- where `certify` searches for the trace of a goal over `registry`: the base model, whose
  -- sources the search has; the kernel checks the trace over `registry`
  emitCmd "instance : Tamalean.Core.GroundBase registry baseRegistry := ⟨rfl⟩"
  let thys := theorySymbolsName tables
  let unions := unionSymbolsName tables
  -- the facts about each registry's rules, decided once
  emitRegistryEvidence "baseRegistry"
  emitRegistryEvidence "registry"
  -- the theory's facts for the leaf tactics
  emitLeafTheory tables.theory "baseRegistry"
  emitLeafTheory tables.theory "registry" (ground := true)
  emitRedundancyCriteria "baseRegistry"
    (ruleNames, thys, unions, rootsProof tables.theory "baseRtheory") (normalProofs tables.theory)
    (unionProofs tables.theory "baseRtheory") (emitNormalDeduction "baseRegistry" tables.theory)
  emitRedundancyCriteria "registry" (ruleNames, thys, unions,
    "Tamalean.Core.RTheory.withGround_keepsArgwiseRoots baseRtheory groundRules _ _ \
      (by decide +kernel)") (normalProofs tables.theory (ground := true))
    (unionProofs tables.theory "rtheory" (ground := true))
    (emitNormalDeduction "registry" tables.theory (ground := true)) groundLaws (ground := true)
  -- Default sources, for a model without an equational builtin: `baseRegistry` has the
  -- structural carrier.  `registry`'s carrier normalizes at the ground equations' heads, which
  -- the attacker also constructs, so the derivation, which reads every attacker pattern
  -- argument-wise, does not apply to it.
  if tables.theory.isNone then
    emitDerivedSources "baseRegistry" s!"[{ruleNames}]"
    noDerivedSources "registry" "its ground equations make the carrier normalize at their \
      heads, which the attacker constructs"
  else match exposureProofs tables.theory, unionProofs tables.theory "baseRtheory" with
    -- over multiset union, the exposure analysis: the carrier's laws are stated for the builtin
    -- with destructor equations, which is `baseRegistry`'s carrier
    | some proofs, some (_, carrier) =>
        emitExposureSources "baseRegistry" unions proofs carrier
        noDerivedSources "registry" "the exposure analysis's laws are stated for the builtin \
          with destructor equations, and this carrier has a layer of ground equations on top; \
          `baseRegistry`, the model without them, has the sources"
    | _, _ =>
        noDerivedSources "baseRegistry" (builtinWhy tables)
        noDerivedSources "registry" (builtinWhy tables)
  -- The requirements of the bridge to the full attacker: the model's, over the carrier with the
  -- ground equations, and `baseRegistry`'s.
  let baseOk ← emitFullAttacker "baseRegistry" tables.theory
  discard <| emitFullAttacker "registry" tables.theory (ground := true)
    (sameRulesAs := if baseOk then some "baseRegistry" else none)
  -- The symbol tables and the leaf facts of both registries, evaluated once for the tactics.
  emitCmd "record_registry baseRegistry"
  emitCmd "record_registry registry"

/-- The equations a theory states, in order: its builtins', then its `equations:` items', then
implicit pairing's. -/
def theoryEquations (items : Array Syntax) : GenM (Array Syntax) := do
  let mut eqs := (← get).builtinEqs
  for it in items do
    if it.getKind == ``itemEqs then eqs := eqs ++ it[2].getSepArgs
  for e in pairingEquations do eqs := eqs.push (← parseEquation e)
  return eqs

/-- Read a theory's items (`tamitem` nodes) and emit the model in `namespace nm`: the symbol
enums, the signature, one `GLawfulProtocolRule` per rule, the equations, the registry, its
`ModuloTheory` instance and its redundancy criteria (`HasRedundancyCriteria`).  Returns the symbol
tables, from which the `.spthy` reader states the model's lemmas.  `relocate` turns an error raised
while reading the items into the one that is reported; the `tamarin_theory` command reports it
where it arose. -/
def elabTheory (nm : Name) (items : Array Syntax)
    (relocate : Exception → CommandElabM Exception := pure) : CommandElabM Tables := do
  let gen : GenM (Array (String × String × String) × Array (String × String) ×
      Array (String × String)) := do
    -- Builtins and functions first, then implicit pairing, then rules, then the equations.
    for it in items do
      if it.getKind == ``itemBuiltin then
        for b in it[2].getSepArgs do
          let name := builtinNameOf b
          if let some (syms, eqs) := signatureBuiltin name then
            for (f, n) in syms do declareFun f n b
            let mut eqStxs := #[]
            for e in eqs do eqStxs := eqStxs.push (← parseEquation e)
            modify fun t => { t with builtins := t.builtins.push name
                                     builtinEqs := t.builtinEqs ++ eqStxs }
            continue
          let some (syms, consts) := equationalBuiltin name
            | throwErrorAt b "tamarin_theory: unsupported builtin `{name}` (supported: \
                {supportedBuiltins})"
          if let some prev := (← get).theory then
            if prev == name then continue
            throwErrorAt b "tamarin_theory: builtin `{name}` cannot be combined with \
              `{prev}`: at most one equational builtin per theory (combining their \
              certificates is future work)"
          for (f, n) in syms do declareFun f n b
          let t ← get
          set { t with
            theory := some name
            builtins := t.builtins.push name
            builtinConsts := consts.foldl (fun acc c => acc.insert c) t.builtinConsts }
      else if it.getKind == ``itemFuncs then
        for fd in it[2].getSepArgs do
          declareFun fd[0].getId.toString (fd[2].isNatLit?.getD 0) fd[0]
    -- Implicit pairing: whatever the model did not declare follows its declarations.
    for (f, n) in pairingSymbols do
      if let some m := (← get).funArity.get? f then
        unless m == n do
          throwError "tamarin_theory: `{f}/{m}` conflicts with Tamarin's implicit pairing, \
            which declares `{f}/{n}`"
      else noteFun f n
    let mut ruleDefs : Array (String × String × String) := #[]
    for it in items do
      if it.getKind == ``itemRule then ruleDefs := ruleDefs.push (← genRule it[0])
    let mut axiomDefs : Array (String × String) := #[]
    let mut groundDefs : Array (String × String) := #[]
    -- per head: the kind and the text of its equation, to recognize restatements
    let mut seen : Std.HashMap String (EqKind × String) := {}
    for eq in ← theoryEquations items do
      let (kind, axName, axDef) ← genEq eq[0] eq[2]
      let f := eq[0][0].getId.toString
      if let some (k, d) := seen.get? f then
        -- the same equation again (up to renaming its variables): Tamarin accepts it
        if d == axDef then continue
        -- A ground equation's head must stay a constructor: it cannot also head a
        -- destructor equation.  (Everything else the layer needs is re-checked by `decide`.)
        if k != kind then
          throwErrorAt eq "tamarin_theory: `{f}` heads both a destructor equation and a ground \
            equation; the ground layer needs its heads to be constructors"
        if kind == .ground then
          throwErrorAt eq "tamarin_theory: a second ground equation for `{f}` — at most \
            one ground equation per head symbol is supported"
        throwErrorAt eq "tamarin_theory: a second, different equation for the destructor \
          `{f}` — the destructor layer takes one equation per destructor"
      seen := seen.insert f (kind, axDef)
      if kind == .ground then
        groundDefs := groundDefs.push (axName, axDef)
        modify fun t => { t with groundHeads := t.groundHeads.insert f }
      else axiomDefs := axiomDefs.push (axName, axDef)
    -- Tamalean's protocol rules are constructor-only: a destructor application in a rule
    -- would be a stuck term, which the rule's validity check rejects.  Say so clearly.
    let dests := (← get).destructors
    for it in items do
      if it.getKind == ``itemRule then
        for app in collectKind ``appT it[0] do
          let f := app[0].getId.toString
          if dests.contains f then
            throwErrorAt app[0] "tamarin_theory: rule `{it[0][1].getId}` applies the \
              destructor `{f}`; Tamalean's protocol rules are constructor-only (match the \
              message's structure in a premise instead)"
    return (ruleDefs, axiomDefs, groundDefs)
  let ((ruleDefs, axiomDefs, groundDefs), tables) ←
    try gen.run {} catch ex => throw (← relocate ex)
  emitCmd s!"namespace {nm}"
  emitCmd "open Tamalean.Core"
  emitCmd s!"inductive Fun {sanitizeCtors tables.funOrder} deriving DecidableEq"
  emitCmd s!"inductive Fact {sanitizeCtors tables.factOrder} deriving DecidableEq"
  emitCmd s!"inductive Action {sanitizeCtors tables.actOrder} deriving DecidableEq"
  emitCmd (genSig tables)
  for (_, ruleDef, lawfulDef) in ruleDefs do emitCmd ruleDef; emitCmd lawfulDef
  for (_, axDef) in axiomDefs do emitCmd axDef
  let axiomNames := String.intercalate ", " (axiomDefs.toList.map (·.1))
  emitCmd s!"def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) := [{axiomNames}]"
  let ruleNames := String.intercalate ", " (ruleDefs.toList.map (·.1))
  -- **The builtin's symbols reach the attacker.**  Under a builtin with cancellation
  -- (`diffie-hellman`, `xor`) the default attacker also gets the theory-deconstruction rules
  -- `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(…)]` for its symbols (`AttackerRules.kdTheoryRule`:
  -- Tamarin's `d_exp`/`d_xor`), so the registry passes them to `defaultAttackerRules`.  Under
  -- `multiset` the registry passes the union symbol as a union symbol alone, for the union
  -- deconstruction `[KD (x ++ y)] --> [KD x]` (`AttackerRules.kdUnionRule`: Tamarin's
  -- `d_union`), and gets no theory-deconstruction rule, as in Tamarin.  A model without an
  -- equational builtin passes nothing, and gets neither.
  let builtinSyms : List String := (tables.theory.map theoryDeconstructed).getD []
  let unionSyms : List String := (tables.theory.map unionBuiltin).getD []
  unless builtinSyms.isEmpty do
    emitCmd ("def builtinSymbols : List Fun := [" ++
      String.intercalate ", " (builtinSyms.map (fun c => s!".{ctorId c}")) ++ "]")
  unless unionSyms.isEmpty do
    emitCmd ("def unionSymbols : List Fun := [" ++
      String.intercalate ", " (unionSyms.map (fun c => s!".{ctorId c}")) ++ "]")
  let attackerRules :=
    if unionSyms.isEmpty then
      if builtinSyms.isEmpty then "defaultAttackerRules protocolSig axioms"
      else "defaultAttackerRules protocolSig axioms builtinSymbols"
    else s!"defaultAttackerRules protocolSig axioms {theorySymbolsName tables} unionSymbols"
  if tables.theory == some "diffie-hellman" then
    emitCmd "def theorySymbols : Tamalean.Theories.DHGroup.Symbols \
      protocolSig.toGTermSignature := ⟨.exp, .mult, .inv, .one, .DH_neutral, by decide⟩"
  -- **The model's equational theory.**  A builtin below, the destructor equations (implicit
  -- pairing's, the builtins' and the model's own) layered on top (`RTheory.withDestructors`):
  -- `E` is the union, and one certificate covers it.  Implicit pairing guarantees that there
  -- are destructor equations.
  -- A model with ground equations takes its own path (`emitGroundModel`).
  unless groundDefs.isEmpty do
    emitGroundModel tables groundDefs attackerRules ruleNames
    emitCmd s!"end {nm}"
    return tables
  let (base, composable) := builtinRTheory tables.theory
  emitCmd ("def destructors : DestructorRules protocolSig.toGTermSignature where\n" ++
    "  rules := axioms.map (·.rule)\n" ++
    "  rhs_var := by decide\n" ++
    "  heads_nodup := by decide\n" ++
    "  args_freshFree := by decide")
  emitCmd ("def rtheory : RTheory protocolSig.toGTermSignature :=\n" ++
    s!"  RTheory.withDestructors ({base}) destructors ({composable}) \
      ⟨by decide, by decide⟩")
  -- With no equational builtin the combined normalizer is *structural*: it fixes the
  -- atoms and is argument-wise at every non-destructor symbol.  That is what keeps the
  -- checker's reduction gates sharp (`ConstructorLaws.lean`).  Over a builtin the base
  -- is deliberately non-argwise (at `exp`/`mult`/`xor`), so the plain carrier is used
  -- and those models keep the conditional reductions they already had.
  let theoryField :=
    if tables.theory.isNone then
      "  theory := GTheory.ofRTheoryCS rtheory\n" ++
        "    (by intro f hf; cases f <;> first | rfl | exact absurd hf (by decide))\n"
    else "  theory := GTheory.ofRTheory rtheory\n"
  emitCmd (s!"def registry : GRuleRegistry protocolSig where\n" ++
    s!"  rules := {attackerRules} ++ [{ruleNames}]\n" ++ theoryField ++ constructorOnlyFields)
  -- What this model's theorems are about: the equations, with the proof that the
  -- registry's normalizer decides exactly them.  `tamarinProperty` states
  -- `ModuloTheory.Holds registry.withDestructorConstructions φ`, whose instance is this one's
  -- (the full registry has the registry's theory), so without it there is no statement.
  emitCmd "instance : Tamalean.Core.ModuloTheory registry := \
    Tamalean.Core.ModuloTheory.ofCarrier registry rtheory.equations _ rfl \
    (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm) \
    (fun _ => rfl) (fun _ => rfl)"
  -- The facts about its rules that the checkers read, decided once.
  emitRegistryEvidence "registry"
  -- The theory's facts for the leaf tactics.
  emitLeafTheory tables.theory "registry"
  -- Its redundancy criteria, for proof search.
  emitRedundancyCriteria "registry"
    (ruleNames, theorySymbolsName tables,
      unionSymbolsName tables, rootsProof tables.theory "rtheory") (normalProofs tables.theory)
    (unionProofs tables.theory "rtheory") (emitNormalDeduction "registry" tables.theory)
  -- Its default sources: derived from the registry, for a model without an equational builtin;
  -- the exposure analysis's, for a model over multiset union.
  if tables.theory.isNone then emitDerivedSources "registry" s!"[{ruleNames}]"
  else match exposureProofs tables.theory, unionProofs tables.theory "rtheory" with
    | some proofs, some (_, carrier) =>
        emitExposureSources "registry" (unionSymbolsName tables) proofs carrier
    | _, _ => noDerivedSources "registry" (builtinWhy tables)
  -- The requirements of the bridge to its full attacker, for the tactics.
  discard <| emitFullAttacker "registry" tables.theory
  -- The registry's symbol tables and leaf facts, evaluated once for the tactics.
  emitCmd "record_registry registry"
  emitCmd s!"end {nm}"
  return tables

elab_rules : command
  | `(command| tamarin_theory $nm:ident $items:tamitem* end) => do
      discard <| elabTheory nm.getId (items.map (·.raw))

end Tamalean.Core.Frontend
