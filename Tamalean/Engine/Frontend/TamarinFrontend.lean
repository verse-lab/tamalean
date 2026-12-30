module

public import Tamalean.Engine.Normalized.Carrier
public import Tamalean.Engine.Syntax.Attacker
public import Tamalean.Engine.Normalized.LawfulCarrier
public import Tamalean.Engine.Proof.Checker.RedundancyPairing
public import Tamalean.Engine.Theory.DestructorLayer
public import Tamalean.Engine.Theory.Spine
public import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Normalized.DestructorFree
public import Tamalean.Engine.Theory.DestructorConservative
public import Tamalean.Engine.Proof.Invariants.TheoryExposure
public import Tamalean.Engine.Tactics.RegistryRecord
public import Tamalean.Engine.Tactics.KernelRegistry
public import Tamalean.Engine.Proof.Invariants.ExposureKernelForm
public import Tamalean.Engine.Frontend.TheorySummary
public import Tamalean.Engine.SplitAttacker.Sharing
public import Tamalean.Spec.Model
public meta import Tamalean.Engine.Frontend.TheorySummary
public meta import Tamalean.Spec.Model
public meta import Tamalean.Engine.Normalized.Carrier
public meta import Tamalean.Engine.Syntax.Attacker
public meta import Tamalean.Engine.Normalized.LawfulCarrier
public meta import Tamalean.Engine.Proof.Checker.RedundancyPairing
public meta import Tamalean.Engine.Theory.DestructorLayer
public meta import Tamalean.Engine.Theory.Spine
public meta import Tamalean.Engine.Theory.NormalizationSpec
public meta import Tamalean.Engine.Normalized.DestructorFree
public meta import Tamalean.Engine.Theory.DestructorConservative
public meta import Tamalean.Engine.Proof.Invariants.TheoryExposure
public meta import Tamalean.Engine.Tactics.RegistryRecord
public meta import Tamalean.Engine.Tactics.KernelRegistry

/-!
# Embedded Tamarin frontend: `tamarin_theory … end`

A command that accepts near-verbatim Tamarin rule syntax and *generates* the Lean
protocol definition this framework expects: the `Fact`/`Action` enums and their `FA`, the
model's theories (`theories`: pairing, the supplied theories, the builtins, and the model's own
`functions:` and `equations:` as `Theories.ConstructorSystem.theory`), its signature
(`modelSig := Model.sig theories FA`, a constant `ModelFun.«f»` per symbol), its numbered twin
(`protocolSig`, over the positions of the model's symbols, a constant `Fun.«f»` per symbol), one
`GProtocolRule`/`GLawfulProtocolRule` per rule over each, the model (`def model : DYModel FA`:
its theories, its rules and its restrictions), and the registry the checker and the search run on,
the twin's split attacker, `abbrev registry := SplitAttacker.registry images
protocolRules` at the images of the model's theories renamed to positions, written as a literal
(`defaultAttackerRules … ++ protocolRules`),
with its equations (`ModuloTheory`, the model's),
its normalizer (`RegistryCarrier`) and the proof that it is faithful to them (`LawfulCarrier`),
the facts about its rules that the proofs read, proved once from its shape
(`emitRegistryFacts`), the laws of its carrier that the completeness proofs read and that hold whatever its builtin
(`emitCarrierLaws`), its redundancy criteria and its graph sources: where the registry's theory is a destructor layer over
free constructors, even with ground equations, the model's source table and the table of its
premise goals (Tamarin's sources of protocol facts), each with its criteria and over every trace,
which every tactic reads (`emitSourceTables`); over Diffie–Hellman or xor, the two tables with its
criteria, whose normal deduction ends the chains; over every trace, after the tables, the graph
sources of the exposure analysis, of fresh names and of protocol symbols, for every model over a
theory with a layer-atom law (`emitTheoryExposureSource`), and for a model over multiset union,
that source with its union (`emitExposureSources`).  Every model that
meets them also
gets the requirements of the bridge from its textbook attacker, decided by the kernel, as the
instance the tactics find (`emitTextbook`: a `TextbookRequirements` instance); any other gets the
reason as a `TextbookDiagnostic` instance.  Then the model's bridges (`emitModelBridges`:
`model_holds_iff`, `model_sat_iff`), and last, it records the symbol tables of the registry and
the facts every leaf over its criteria gets (`record_registry`), so that the tactics evaluate them
once per model and not once per goal.  The model's lemmas are its statements, against the textbook
attacker, written in Lean or read by the `.spthy` reader (`model.Holds φ`, `model.Sat φ`).  The
tactics take them to the twin's textbook registry through the model's bridges, numbered
(`ModuloTheory.HoldsUnder registry.textbook restrictions (formula numbering φ)`), and from there
to the registry's attacker through the bridge from the textbook attacker, with these
requirements.

Surface conventions:
* public constants use Tamarin single quotes — `'g'`, `'alice'` — or Lean double quotes; as in
  Tamarin, the blanks after the opening quote are skipped (`' a'` is `'a'`), and `''` is an error;
* `~x` fresh variable, `$x` public variable, `x` message variable.  Tamarin's indexed variables
  (`x.1`, the variable `x` with index `1`; `x.0` is `x`) are an error here, since Lean reads `x.1`
  as `x` followed by `.1`; the `.spthy` reader (`tamarin_theory_file`) reads them as Tamarin does;
* `<a, b, c>` tuple (right-nested `pair`), `f(a, b)` application, `a ^ b` exponentiation,
  `let x = t in u` (inlined), and a rule's `let` block, applied as Tamarin applies it (`LetMap`:
  a binding sees only the bindings before it);
* facts `Fr(t)`, `In(t)`, `Out(t)`, in any capitalization as in Tamarin (`OUT(t)` is `Out(t)`),
  `!Persistent(a, b)`, `Linear(a, b)`;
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
  A symbol two builtins share (`pk`, `true`) is one symbol.  Each builtin is its theory in the
  specification (`Tamalean/Spec/Model/Theories/`); the equational builtins are base theories with
  a certified carrier in `Tamalean.Metatheory.Theories`:
  - `diffie-hellman` — Tamarin's FULL DH theory, `Tamalean.Metatheory.Theories.DHGroup.theory`
    (symbols `exp/2`, `mult/2`, `inv/1`, `one/0`, `DH_neutral/0`; surface `a ^ b`,
    `a * b`, `inv(a)`, `one` or the literal `1`, `DH_neutral`);
  - `xor` — `Tamalean.Metatheory.Theories.Xor.theory` (`a ⊕ b`, `zero`; Tamarin's alternative
    spelling `XOR` is not supported here, since it would have to become a global Lean token,
    but the `.spthy` reader accepts it);
  - `multiset` — `Tamalean.Metatheory.Theories.Multiset.theory` (`a + b`, or the printed form `a ++ b`);
  - `diffie-hellman-additive` — Diffie–Hellman with addition in the exponent (no Tamarin builtin)
    and a product of group elements: the module of group elements over the ring of exponents,
    without inverses of exponents, `Tamalean.Spec.Theories.DHModule.theory` (symbols `add/2`,
    `neg/1`, `DH_zero/0`, `mult/2`, `one/0`, `exp/2`, `DH_neutral/0`, `gmult/2`; surface
    `add(a, b)`, `-a` or `neg(a)`, `DH_zero`, `a * b`, `one` or `1`, `a ^ b`, `DH_neutral`,
    and `a · b` or `gmult(a, b)` for the product of group elements).  The addition of exponents
    has no infix operator: `+` is multiset union only, and an error without `builtins: multiset`,
    which cannot be combined with this builtin.  `·` is no Tamarin token, so the product of group
    elements cannot be read as anything Tamarin writes.  `-` is prefix only, and
    binds tighter than `*` and looser than `^`; Lean reads `--` as a comment, so a double negation
    is written `-(-a)`;
  - `additive-homomorphic-encryption` — additively homomorphic public-key encryption (no Tamarin
    builtin), `Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory` (symbols `henc/2`,
    `hdec/2`, `hpk/1`, the ciphertext group `hadd/2`, `hneg/1`, `hzero/0` and the plaintext group
    `padd/2`, `pneg/1`, `pzero/0`, written as applications only;
    `hadd(henc(x, k), henc(y, k)) = henc(padd(x, y), k)`, `hdec(henc(x, hpk(y)), y) = x`).
  Infix precedence follows Tamarin 1.10, tightest first: `^` > `*` (and `·`) > `⊕` > `+`/`++`, all
  left-associative (`'g'^x^y` is `('g'^x)^y`).  An infix operator without its builtin, the
  function-call spelling of a builtin's infix symbol (`exp(a, b)`), more than one base theory
  (combining certificates is future work), and any other builtin name are errors.  While a builtin is active its 0-ary symbols (`one`, `DH_neutral`, `zero`, `DH_zero`,
  `hzero`, `pzero`) are constants, never rule variables;
* **a model over `diffie-hellman-additive`** gets what a model over `diffie-hellman` gets, as far as
  it applies: the module's symbols, its carrier with the model's destructor and ground equations
  on top, the `ModuloTheory` instance, the theory-deconstruction rules for the eight symbols, and
  the exposure analysis's sources of fresh names and protocol symbols over every trace, certified
  from the module's layer-atom law.  It gets the built-in criteria from the module's closures, with
  the checks the kernel decides here (`emitModuleCriteria`), so `certify` proves its lemmas over the
  traces they keep; where a check fails, its table's exempt slice (`emitTheoryParts`; its theory
  passes none of the kernel's checks, as its table parts proved once say, `TableParts`); no source
  table (the chains of the theory's deconstructions do not end over every trace); no tables of
  variants at the module's symbols (the carrier records none, so the search compares normal forms
  once they are closed); and no facts for the leaf tactics.
  It gets the bridge from the textbook attacker, with the generic law of the swap of stuck terms
  of a composable theory (`GTheory.destructorNormal_of_swapAtEach`) and normal construction's
  requirements, which come with the criteria, or, where a check of the criteria fails, the
  frontend declares for the bridge alone (`emitTextbook`), so its lemmas are stated against the
  textbook attacker, as every model's are;
* **a model over `additive-homomorphic-encryption`** gets what a model over
  `diffie-hellman-additive` gets where a check of its criteria fails, from its own table, but for
  the criteria: its table, one theory with a group whose atoms merge, gets its slices as a theory
  the model supplies does (below), so the model gets the built-in criteria; and it gets the tables
  of variants that table records at `henc`, `hdec` and `hadd` (`SymbolNormalizer.variants`),
  without the theorems about them that completeness reads (`emitCarrierLaws`);
* **a theory the model supplies**, `tamarin_theory NAME with_theories [T] … end`: `T` is a
  `Tamalean.Spec.Theory`, one of the model's theories.  A layer's equations join the model's own;
  any other `T` is the model's base theory, and the frontend finds its engine implementation
  (`TheoryImpl T S`) and normalizer (`NormalizedEquationalTheory S`) by instance.  The model gets `T`'s carrier with the model's destructor and
  ground equations on top, the theory-deconstruction rules for `T`'s symbols, the exposure
  analysis's sources over every trace (from `T`'s layer-atom law), and the bridge from the textbook
  attacker (with `T`'s swap law); at the associative and commutative symbol `T` names for the leaf
  tactics (`leafUnion?`), if any, the leaf tactics' facts for it.  Each theory of `T`'s table gets
  the slice of the check it passes (non-cancelling, cancelling, group, extracting), or else the
  exempt slice, and the model the slices' union (`emitTheoryParts`): the built-in criteria, or with
  an exempt theory those up to the commutative criterion (an info says so); where a theory of the
  table gets no slice, none (an info says so), and `certify_all_traces` proves its lemmas over every
  trace.  A table that is one theory with a group whose atoms merge, such as homomorphic encryption
  over groups, gets the group below, the merged group and the other symbols, with its rule over
  them where one extracts over the group (`Slice.over`): its first such group only, and a rule
  over it only as decryption's two rules (`SymbolNormalizer.overShape`); otherwise, or where a
  declaration of their slices fails, the exempt slice.  The parts and their checks are `T`'s, proved once with `T`, where it has them (a
  `TableParts T` instance), and else decided for the model.  It gets no source table, and the tables
  of variants `T`'s rewrite theory records (for a theory described per symbol, at the symbols its
  table rewrites at the root by rules and at its sums with a unit and no group,
  `SymbolNormalizer.variants`), without the theorems about them that completeness reads
  (`emitCarrierLaws`).  A base theory, builtin or supplied, whose table has an entry that gives its
  symbol no search moves is rejected (`checkTableMoves`).  Not supported yet: a second base theory
  beside `T`, and a base theory `T` with attacker rules;
* `functions: f/1, g/2` declares symbols (and fixes their order); `equations: d(c(x)) = x`
  declares destructor axioms — the framework represents exactly the subterm-convergent
  ones, and a non-representable equation is a hard error rather than a silent drop.
  A sort marker on a variable of an equation (`f(g($x, y)) = y`) is an error too: Tamarin applies
  such an equation only where the variable is a name of that sort, and the framework's equations
  carry no sorts, so dropping the marker would make the equation hold for every message there.
  An equation whose right-hand side is **ground**, a declared nullary function
  (`verify(sign(m, k), pk(k)) = true`, or `true()`), is also accepted.  Tamarin
  treats such an equation as an equation only: its symbols stay attacker constructors
  (`c_verify`, `c_true`), and a ground public right-hand side gives no deconstruction rule.
  So it is neither a destructor nor an entry of `axioms`.  It joins the destructor equations
  in the one layer of the model's equations (`DestructorRules.addGround`,
  `RTheory.withDestructors`, `DestructorLayer.lean`), and the block emits the one registry,
  `registry`, over the whole theory, as Tamarin has one theory with all of a model's equations.
  An equation that restates one already in the theory (the same equation up to renaming of
  its variables, e.g. a builtin's) is accepted and not repeated, as Tamarin accepts it.  A
  second, different equation for the same head is an error: the layer takes one equation per
  head.  Theories share constructors only: a symbol that one theory defines (a head of its
  equations, or any symbol of an equational builtin) occurs in no other theory's equations
  (`SplitAttacker.SharesOnlyConstructors`);
* **implicit pairing.**  As in Tamarin, every model has `pair/2`, `fst/1`, `snd/1` and the
  equations `fst(<x, y>) = x`, `snd(<x, y>) = y`, without declaring them: pairing
  (`Theories.Pairing.theory`) is the first of its theories, so its symbols, its equations and the
  attacker's rules from them come first.  `<a, b, c>` is `pair(a, pair(b, c))`.  A model may
  still declare them and restate the equations (Tamarin accepts that too).  Declaring one of the
  symbols with another arity, or another equation for `fst`/`snd`, is an error.  So every model's
  theory is a destructor layer (`RTheory.withDestructors`) over its base theory's rewrite theory
  (or the empty one);
* **declared symbols only.**  As in Tamarin, every function symbol a rule or an equation
  applies must be declared (by a theory: a builtin, a supplied one, `functions:` or implicit
  pairing), with its
  arity: an undeclared symbol would otherwise enter the signature with no equations, and so
  silently weaken the attacker (`senc` without `sdec`).  A declared nullary function (`true`,
  `c/0`) written as a bare identifier is that constant, never a rule variable, as in Tamarin.
  In an equation, a bare identifier spelled like a symbol of non-zero arity is a variable, as
  in Tamarin, with a warning;
* **wellformedness.**  Several of the rule checks of Tamarin's wellformedness check are
  errors here: a fact or action used with two arities, a fact used both persistent and
  linear, a variable used with two sorts in one rule (`n` and `~n` are two variables in
  Tamarin), `Fr` or `In` in a conclusion or `Out` in a premise, the reserved names `K`, and
  `KU`, `KD`, `Ded` in any capitalization, in a rule, and `Out`, `In` or `Fr` as an action.  A
  builtin's function name (`inv`, `exp`, `one`, …) or infix operator in an equation is an error,
  as in Tamarin.  A rule that applies a destructor symbol (`sdec`, `fst`) is rejected too,
  because the engine's protocol rules are constructor-only (Tamarin accepts it, and so does
  rule validity: the engine checks it, `SplitAttacker.registry`).  Two of its rule checks are
  warnings, as in Tamarin: an `Fr` premise whose term is no variable, and a variable of a rule's
  actions or conclusions that no premise binds, a public one excepted (`rule 'Leak' has unbound
  variables: ~x`, Tamarin's `unboundCheck`).  Such a variable takes any value of its sort, in
  Tamarin as here.

A variable's *sort marker* is what generates the rule's side conditions: `~x` yields
`.isFresh`, `$x` yields `.isConst`, a bare `x` yields neither.  Metavariable ids are
assigned by first occurrence, scanning premises, then actions, then conclusions.

The front-end is trusted for what a model means: everything it emits is re-checked
(`GProtocolRule.valid` by `rfl`) exactly as a hand-written protocol would be, which says that a
rule is well formed, not that it is the theory's.  Generated names live in `namespace <Name>`,
and the Lean constructors are named *exactly* as the theory names them (`Fact.St_R_1`,
`Action.Running`) — the one spelling the tactics, `visualize` and the panel all print.
When the model has a base theory (an equational builtin or a supplied theory), its certified
rewrite theory is the base of the model's theory, and the layers' equations (pairing's, the
subterm builtins' and the model's own) lie on it (`RTheory.withDestructors`); the framework then
normalizes rule projections and query boundaries without protocol-specific calls to the
normalizer.  The split attacker gives the base theory's symbols Tamarin's theory-deconstruction
rules (`AttackerRules.kdTheoryRule`) and its union symbols the union deconstruction `d_union`
(`AttackerRules.kdUnionRule`); the frontend emits the former as `builtinSymbols`
(`SplitAttacker.deconstructed`), and `theorySymbols` names the base theory's symbols as its engine
implementation takes them (`TheoryImpl.symbolsIn`).  The frontend only generates
that text, so core does not import the theory library: a module using an equational builtin must
itself import the theory module (`Tamalean.Metatheory.Theories.DHGroup`, `.DH`, `.Xor`,
`.Multiset`, `.DHModule` or `.AdditiveHomomorphicEncryption`).

The Tamarin clause words `rule`, `builtins`, `functions`, and `equations` are parsed as
soft keywords.  They therefore receive keyword highlighting inside this DSL without being
reserved globally; in particular, `rule` remains usable as an ordinary Lean field name.

A model's names stay its names in Lean, Lean keywords among them: the generated commands write
every name of the model `«…»`-quoted (`ctorId`), so that a rule `repeat` is the definition
`NAME.«repeat»`, which Lean code names quoted, as the DSL does (`rule «repeat»: …`).

`Tamalean/Examples/Minimal/MinimalPSK.lean` is the worked example: the whole running
protocol, and everything downstream of it, is generated by this command.
`Tamalean/Engine/Frontend/TamarinFile.lean` reads a `.spthy` file into the same elaborator
(`tamarin_theory_file`).
-/

public meta section

open Tamalean.Spec

/-- **Why a model over multiset union has no fresh names**, off by default.  Such a model keeps
its own criteria (union elements), with fresh names when the kernel confirms their requirements.
With `set_option tamalean.criteriaInfo true`, the frontend logs as an info when they fail, with
the rules that fail them; by default it logs nothing.  (A model that fails a requirement of the
built-in criteria gets an error, whatever the option.) -/
register_option tamalean.criteriaInfo : Bool := {
  defValue := false
  descr := "the tamarin_theory frontend logs an info for every registry over multiset union \
    that gets no fresh names, with the rules that fail their requirements"
}

namespace Tamalean.Engine.Frontend

open Lean Lean.Parser Lean.Elab Lean.Elab.Command
open Tamalean.Engine.Refutation.Interactive (evalStrings)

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
def tamarinTermAt (prec : Nat) : Parser where
  fn := adaptCacheableContextFn ({ · with prec }) tamarinTermFn
  info := {
    firstTokens := .unknown
    collectKinds := (·.insert quotedNameKind)
  }

@[combinator_formatter tamarinTermAt]
def tamarinTermAt.formatter (_prec : Nat) : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter `tamt

@[combinator_parenthesizer tamarinTermAt]
def tamarinTermAt.parenthesizer (prec : Nat) : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer `tamt prec

/-- A full frontend term (`tamt:0`); the argument positions of the grammar use it. -/
def tamarinTermParser : Parser := tamarinTermAt 0
/-- Right operands of the left-associative infix operators, and the `let` body. -/
def tamarinTerm61 : Parser := tamarinTermAt 61
def tamarinTerm55 : Parser := tamarinTermAt 55
def tamarinTerm51 : Parser := tamarinTermAt 51
def tamarinTerm41 : Parser := tamarinTermAt 41
def tamarinTerm31 : Parser := tamarinTermAt 31
def tamarinTerm10 : Parser := tamarinTermAt 10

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
-- The module's own operators (`builtins: diffie-hellman-additive`): the product of group elements
-- `a · b` (`gmult`), at the level of `*`, and the additive inverse of an exponent `-a` (`neg`),
-- which binds tighter than `*` and looser than `^` (`-x * y` is `(-x) * y`, `-x^y` is `-(x^y)`).
-- Tamarin has neither: `·` is no Tamarin token, and Tamarin has no `-` in a term.
syntax:50 (name := gmultT) tamt:50 " · " tamarinTerm51 : tamt -- product of group elements
syntax:55 (name := negT) "-" tamarinTerm55 : tamt             -- additive inverse of an exponent
-- Tamarin's indexed variable `x.1` (`indexedIdentifier` in `Theory/Text/Parser/Token.hs`) is the
-- variable `x` with index `1`, and `x.0` is `x`.  Lean reads `x.1` as `x` followed by `.1`, so
-- this frontend cannot read it as Tamarin does: the shape is parseable only so that `genRule` and
-- `genEq` reject it with an explanation.  The `.spthy` reader reads it as Tamarin does.
syntax:max (name := indexedT) tamt:max noWs "." noWs num : tamt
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

def noActSeparatorParser : Parser where
  fn := ruleSeparatorFn noActSepKind [['-', '-', '>']]
  info := { firstTokens := .unknown, collectKinds := (·.insert noActSepKind) }

def actionSeparatorParser : Parser where
  fn := ruleSeparatorFn actSepKind [['-', '-', '[']]
  info := { firstTokens := .unknown, collectKinds := (·.insert actSepKind) }

@[combinator_formatter noActSeparatorParser]
def noActSeparatorParser.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom noActSepKind

@[combinator_parenthesizer noActSeparatorParser]
def noActSeparatorParser.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

@[combinator_formatter actionSeparatorParser]
def actionSeparatorParser.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom actSepKind

@[combinator_parenthesizer actionSeparatorParser]
def actionSeparatorParser.parenthesizer : PrettyPrinter.Parenthesizer :=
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
def tamarinQuotedNameT.formatter : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.visitAtom quotedNameKind

@[parenthesizer tamarinQuotedNameT]
def tamarinQuotedNameT.parenthesizer : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

/-- `with_theories [T]`: the theory the model supplies itself, a `NormalizedEquationalTheory`
instance; one, as for equational builtins. -/
syntax withTheoriesClause := &" with_theories " "[" ident,* "]"

syntax (name := theoryStx) "tamarin_theory " ident (withTheoriesClause)? tamitem* "end" : command

/-! ## Symbol collection -/

inductive VSort where | msg | fresh | pub
  deriving DecidableEq, Inhabited

/-- **What the frontend reads off a theory** (`theorySummary`): its declarations, whether it is a
layer, its equations in the surface syntax, the symbols that get the theory deconstructions and the
names of its attacker rules. -/
structure TheoryInfo where
  decls : Array (String × Nat) := #[]
  layer : Bool := false
  equations : Array String := #[]
  deconstructed : Array String := #[]
  rules : Array String := #[]
  deriving Inhabited

/-- Read `theorySummary`'s lines back. -/
def TheoryInfo.ofLines (ls : List String) : TheoryInfo := Id.run do
  let mut t : TheoryInfo := {}
  for l in ls do
    let (tag, rest) := match l.splitOn " " with
      | tag :: rest => (tag, " ".intercalate rest)
      | [] => ("", "")
    match tag with
    | "decl" =>
        let ws := rest.splitOn " "
        let d := (" ".intercalate ws.dropLast, (ws.getLast?.bind (·.toNat?)).getD 0)
        t := { t with decls := t.decls.push d }
    | "layer" => t := { t with layer := true }
    | "eq" => t := { t with equations := t.equations.push rest }
    | "deconstructed" => t := { t with deconstructed := t.deconstructed.push rest }
    | "rule" => t := { t with rules := t.rules.push rest }
    | _ => pure ()
  return t

/-- **A theory the model supplies** (`with_theories`) that is a base theory: its constant (a
`Tamalean.Spec.Theory`), the structure of symbols its engine implementation names
(`TheoryImpl`), and what the frontend reads off it. -/
structure SuppliedInfo where
  theory : Name
  symbols : Name
  info : TheoryInfo
  deriving Inhabited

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
  /-- the builtins named in `builtins:` lines, in order, each once -/
  builtins : Array String := #[]
  /-- the model's theories, as the generated code names them, in the order of its theory list -/
  theoryList : Array String := #[]
  /-- per theory of the list: how messages name it, and whether it is a layer -/
  theoryLabels : Array (String × Bool) := #[]
  /-- the (at most one) base theory: a builtin's name (`diffie-hellman`, `xor`, `multiset`,
  `diffie-hellman-additive`, `additive-homomorphic-encryption`), or the constant of a theory the
  model supplies -/
  theory : Option String := none
  /-- the theory the model supplies, where it is the base theory -/
  supplied : Option SuppliedInfo := none
  /-- the base theory's constant, as the generated code names it -/
  baseConst : Option String := none
  /-- the base theory's declarations' names -/
  baseDecls : Array String := #[]
  /-- the base theory's symbols that get the theory deconstructions -/
  deconstructed : Array String := #[]
  /-- the layers' equations, in the order of the theory list (`eqStx` nodes) -/
  builtinEqs : Array Syntax := #[]
  /-- the model's own declarations (`functions:`), each once, in order -/
  ownDecls : Array String := #[]
  /-- how a term names the function symbol `f`: the model's constant `Fun.«f»`, or, for its own
  theory's equations, the declaration in that theory (`genEq`) -/
  symSrc : String → String := fun f => s!"Fun.«{f}»"
  /-- the symbols named so far (`symRef`) -/
  usedSyms : Array String := #[]
  /-- How a warning about the model is logged, given the syntax it is about: there, for
  `tamarin_theory`; with the file's line and column, for the `.spthy` reader, whose syntax has
  the file's positions (`elabTheory`). -/
  warnAt : Syntax → MessageData → CommandElabM Unit := fun stx msg => logWarningAt stx msg

abbrev GenM := StateT Tables CommandElabM

/-- The identifiers that denote constants rather than variables: every declared nullary function
(`true`, `zero`, `c/0`), as in Tamarin. -/
def Tables.constIdents (t : Tables) : Std.HashSet String :=
  t.funArity.fold (fun acc f n => if n == 0 then acc.insert f else acc) {}

/-- **A Tamarin name as a Lean identifier**, `«…»`-quoted.  Lean reads a quoted name as one
identifier whatever it spells, so a name that is a keyword is one too: Lean's own (`end`, `fun`,
`at`, `repeat`), and those every import declares, which a list fixed here could not know (every
tactic's name is one, Mathlib's `trace` and `ring` among them).  The generated commands write
every name a model gives so: its theory, symbols, facts, actions, rules, lemmas and
restrictions. -/
def ctorId (name : String) : String := s!"«{name}»"

/-- **The name an identifier of a model spells**, as the model writes it.  `Name.toString` would
quote one that is no Lean identifier (`5G_AV` would be `«5G_AV»`), and the generated commands
quote every name themselves (`ctorId`). -/
def idName (stx : Syntax) : String := stx.getId.toString (escape := false)

/-- The base theory, as messages name it. -/
def Tables.baseName (t : Tables) : String :=
  match t.supplied, t.theory with
  | some info, _ => s!"the theory `{info.theory}`"
  | none, some b => s!"`builtins: {b}`"
  | none, none => "no theory"

/-- How the term being generated names the function symbol `f` (`Tables.symSrc`); `f` is noted
as used. -/
def symRef (f : String) : GenM String := do
  modify fun t => { t with usedSyms := t.usedSyms.push f }
  return (← get).symSrc f

/-- Run `k` with the symbols named as the model's constants, `ModelFun.«f»`: for the model's
rules, restrictions and lemmas, over its own signature (`modelSig`). -/
def asModel {α : Type} (k : GenM α) : GenM α := do
  let t ← get
  set { t with symSrc := fun f => s!"ModelFun.{ctorId f}" }
  try k finally modify fun t' => { t' with symSrc := t.symSrc }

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

/-- **A rule's `let` bindings, applied as Tamarin applies them.**  Tamarin reads a `let` block as
one substitution, the composition of its bindings in which the last one applies first
(`letBlock`, `lib/theory/src/Theory/Text/Parser/Let.hs:28–35`; `compose`,
`lib/term/src/Term/Substitution/SubstVFree.hs:189–192`).  So the term of a binding sees only the
bindings before it: a name it uses that only a later binding, or the binding itself, defines
stays a variable of the rule, and a later binding of a name replaces an earlier one from there on
(`let x = 'a' x = h(x)` binds `x` to `h('a')`).  `visible` is how many of the bindings the term
being read sees. -/
structure LetMap where
  binds : Array (String × Syntax) := #[]
  visible : Nat := 0
  deriving Inhabited

namespace LetMap

/-- A block's bindings, in their order. -/
def ofArray (binds : Array (String × Syntax)) : LetMap := { binds, visible := binds.size }

/-- The term `name` stands for, and the bindings that term sees: the last visible binding of
`name`, if any. -/
def get? (m : LetMap) (name : String) : Option (Syntax × LetMap) := Id.run do
  let mut j := m.visible
  while j > 0 do
    j := j - 1
    if m.binds[j]!.1 == name then return some (m.binds[j]!.2, { m with visible := j })
  return none

/-- The bindings with `name = t` after the visible ones, for the body of a term-level
`let name = t in body`. -/
def insert (m : LetMap) (name : String) (t : Syntax) : LetMap :=
  ofArray ((m.binds.extract 0 m.visible).push (name, t))

end LetMap

/-- Fold every variable occurrence in a term (in left-to-right order) into `acc`,
tagging its sort; later occurrences upgrade `msg → fresh`/`pub`.  A `let`-bound name
is expanded into its definition rather than counted as a variable. -/
partial def foldVarsTerm (bc : Std.HashSet String) (letMap : LetMap)
    (stx : Syntax) (acc : Array (String × VSort)) : Array (String × VSort) :=
  match stx.getKind with
  | ``varT   =>
      let name := idName stx[0]
      match letMap.get? name with
      | some (t, m) => foldVarsTerm bc m t acc
      | none   => if bc.contains name then acc else acc.push (name, .msg)
  | ``freshT => acc.push (idName stx[1], .fresh)
  | `tamt.pseudo.antiquot => acc.push (idName stx[2], .pub)
  | ``constT => acc
  | ``appT   => stx[2].getSepArgs.foldl (fun a s => foldVarsTerm bc letMap s a) acc
  | ``tupleT => stx[1].getSepArgs.foldl (fun a s => foldVarsTerm bc letMap s a) acc
  | ``expT | ``multT | ``xorT | ``munT | ``munT' | ``gmultT =>
      foldVarsTerm bc letMap stx[2] (foldVarsTerm bc letMap stx[0] acc)
  | ``negT => foldVarsTerm bc letMap stx[1] acc
  | ``parenT => foldVarsTerm bc letMap stx[1] acc
  | ``letT   => foldVarsTerm bc (letMap.insert (idName stx[1]) stx[3]) stx[5] acc
  | _ => acc

/-- **The built-in fact a fact name denotes**, as Tamarin's parser reads it: whatever its
capitalization, `Out`, `In` and `Fr` are the network and fresh facts, and `KU`, `KD` and `Ded` the
attacker's (`mkProtoFact`, `lib/theory/src/Theory/Text/Parser/Fact.hs:56–62`, which compares
`map toUpper` of the name).  So `OUT(t)` is the network fact `Out(t)`, not a protocol fact. -/
def builtinFactName? (name : String) : Option String :=
  match name.toUpper with
  | "OUT" => some "Out"
  | "IN" => some "In"
  | "FR" => some "Fr"
  | "KU" => some "KU"
  | "KD" => some "KD"
  | "DED" => some "Ded"
  | _ => none

/-- **Fact and action names a protocol rule may not use**: the attacker's facts `KU`, `KD` and
`Ded` in any capitalization (`builtinFactName?`), and its action `K`, which Tamarin spells exactly
so (`isKLogFact`, `lib/theory/src/Theory/Model/Fact.hs:349–350`).  Tamarin's wellformedness check
reports them in a rule (`reservedFactNameRules'`, `lib/theory/src/Theory/Tools/Wellformedness.hs:606–626`);
`Ded` is a fact of Tamarin's construction rules that no protocol rule logs here. -/
def reservedFactName (name : String) : Bool :=
  name == "K" || ["KU", "KD", "Ded"].contains ((builtinFactName? name).getD "")

def factArgs (stx : Syntax) : Array Syntax := stx[3].getSepArgs      -- [!]? ident ( args )
def actArgs  (stx : Syntax) : Array Syntax := stx[2].getSepArgs      -- ident ( args )

/-- From a rule's term list, produce the ordered parameter names, their id map, and
their sorts (first-occurrence order; sorts upgraded). -/
def orderVars (bc : Std.HashSet String) (letMap : LetMap)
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

/-- The class every base theory is read through, a builtin or one the model supplies, as
generated code names it: its rewrite theory and laws at the model's symbols `theorySymbols`. -/
def theoryClass : String := "Tamalean.Metatheory.Theories.NormalizedEquationalTheory"

/-- The model's interpretation of its theories renamed to positions, as generated code names it
(`emitNumbered`). -/
def modelInterp : String := "interpretation"

/-- The theories' images that the model's split attacker is over, as generated code names them:
the images under `interpretation`, as a literal (`emitNumbered`). -/
def modelImages : String := "images"

/-- The model's split registry, as generated code names it. -/
def splitRegistry : String :=
  s!"Tamalean.Metatheory.SplitAttacker.registry {modelImages} protocolRules"

/-- **The builtins**: each Tamarin builtin's name and the specification's theory of it, as the
generated code names it and as a value (`Tamalean/Spec/Model/Theories/`). -/
def builtinTheories : List (String × Name × Tamalean.Spec.Theory) :=
  [("hashing", ``Tamalean.Spec.Theories.Hashing.theory, Tamalean.Spec.Theories.Hashing.theory),
   ("symmetric-encryption", ``Tamalean.Spec.Theories.SymmetricEncryption.theory,
      Tamalean.Spec.Theories.SymmetricEncryption.theory),
   ("asymmetric-encryption", ``Tamalean.Spec.Theories.AsymmetricEncryption.theory,
      Tamalean.Spec.Theories.AsymmetricEncryption.theory),
   ("signing", ``Tamalean.Spec.Theories.Signing.theory, Tamalean.Spec.Theories.Signing.theory),
   ("revealing-signing", ``Tamalean.Spec.Theories.RevealingSigning.theory,
      Tamalean.Spec.Theories.RevealingSigning.theory),
   ("diffie-hellman", ``Tamalean.Spec.Theories.DHGroup.theory,
      Tamalean.Spec.Theories.DHGroup.theory),
   ("xor", ``Tamalean.Spec.Theories.Xor.theory, Tamalean.Spec.Theories.Xor.theory),
   ("multiset", ``Tamalean.Spec.Theories.Multiset.theory, Tamalean.Spec.Theories.Multiset.theory),
   ("diffie-hellman-additive", ``Tamalean.Spec.Theories.DHModule.theory,
      Tamalean.Spec.Theories.DHModule.theory),
   ("additive-homomorphic-encryption",
      ``Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory,
      Tamalean.Spec.Theories.AdditiveHomomorphicEncryption.theory)]

/-- Whether the base theory is one the model supplies (`with_theories`): no builtin's name. -/
def suppliedTheory? (theory : Option String) : Bool :=
  match theory with
  | some t => !builtinTheories.any (·.1 == t)
  | none => false

/-- Whether the base theory has none of the builtins' own criteria packages: the module
(`diffie-hellman-additive`), additively homomorphic encryption (`additive-homomorphic-encryption`),
and a theory the model supplies. -/
def withoutPackage (theory : Option String) : Bool :=
  theory == some "diffie-hellman-additive" || theory == some "additive-homomorphic-encryption" ||
    suppliedTheory? theory

/-- **An equational builtin's notation**: its name in `builtins:`, its operators: each one's syntax
node, the symbol it writes and its text, and the symbols written with their operator only (Tamarin
rejects `exp(a, b)`, `mult(a, b)`).  Its symbols are its theory's (`builtinTheories`). -/
structure EquationalBuiltin where
  name : String
  operators : List (SyntaxNodeKind × String × String) := []
  infixOnly : List String := []

/-- **The equational builtins.**  `^` and `*` are exponentiation and the product of exponents under
both Diffie–Hellman builtins.  `+` is multiset union only: the module's addition has no infix
operator, and is written `add(a, b)`; its `neg` and `gmult` may also be written as applications
(`neg(a)`, `gmult(a, b)`), which is how a `.spthy` file writes them. -/
def equationalBuiltins : List EquationalBuiltin := [
  { name := "diffie-hellman", operators := [(``expT, "exp", "^"), (``multT, "mult", "*")]
    infixOnly := ["exp", "mult"] },
  { name := "xor", operators := [(``xorT, "xor", "⊕")], infixOnly := ["xor"] },
  { name := "multiset", operators := [(``munT, "mun", "+"), (``munT', "mun", "+")]
    infixOnly := ["mun"] },
  { name := "diffie-hellman-additive"
    operators := [(``expT, "exp", "^"), (``multT, "mult", "*"), (``gmultT, "gmult", "·"),
      (``negT, "neg", "-")]
    infixOnly := ["exp", "mult"] }]

/-- The equational builtin of this name. -/
def equationalBuiltinOf? (name : String) : Option EquationalBuiltin :=
  equationalBuiltins.find? (·.name == name)

/-- **An operator means one symbol**: builtins that share an operator's node write the same symbol
with it, since a model may combine builtins. -/
def operatorsOk (bs : List EquationalBuiltin) : Bool :=
  let ns := bs.flatMap (·.operators)
  ns.all fun (k, f, op) => ns.all fun (k', f', op') => k != k' || (f == f' && op == op')

#guard operatorsOk equationalBuiltins

/-- An operator node's symbol, its text, and the builtins that enable it. -/
def infixInfo (k : SyntaxNodeKind) : String × String × List String :=
  let bs := equationalBuiltins.filter (·.operators.any (·.1 == k))
  match bs.head?.bind (·.operators.find? (·.1 == k)) with
  | some (_, f, op) => (f, op, bs.map (·.name))
  | none => ("", "", [])

/-- Under an equational builtin, a symbol that is written with its operator only: the operator to
suggest instead, if `f` is one. -/
def infixOnly (theory : Option String) (f : String) : Option String := do
  let b ← equationalBuiltinOf? (← theory)
  guard (b.infixOnly.contains f)
  let (_, _, op) ← b.operators.find? (·.2.1 == f)
  return op

/-- Collect every node of a given kind in a syntax tree (used to find `let` binds). -/
partial def collectKind (k : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  (if stx.getKind == k then #[stx] else #[]) ++
    stx.getArgs.foldl (fun acc a => acc ++ collectKind k a) #[]

/-- Reject an indexed variable `x.N` (an `indexedT` node).  Tamarin reads it as the variable `x`
with index `N`, and `x.0` as `x` (`indexedIdentifier`,
`lib/theory/src/Theory/Text/Parser/Token.hs:403–406`); Lean reads `x.1` as `x` followed by `.1`,
so this frontend cannot read it so, and says where the file reader does. -/
def rejectIndexed {α : Type} (stx : Syntax) : GenM α :=
  throwErrorAt stx "tamarin_theory: `{(stx.reprint.getD "").trimAscii}`: indexed variables are \
    not supported in `tamarin_theory` (Tamarin reads `x.N` as the variable `x` with index `N`, \
    and `x.0` as `x`; `tamarin_theory_file` reads them so); name the variable without an index"

/-- Reject a sort marker on a variable of an equation (`~x`, `$x`).  Tamarin reads one
(`equations` reads both sides with `llitNoPub`, whose `msgvar` takes a fresh, public or nat
sort: `lib/theory/src/Theory/Text/Parser/Signature.hs:246`, `Term.hs:56–57`, `Token.hs:448`),
and the equation then applies only where that variable is a name of that sort.  Tamalean's
equations (`GRewriteRule`) carry no sorts: dropping the marker would make the equation, and so the
attacker, apply to every message there. -/
def rejectSortedEquationVars (stx : Syntax) : GenM Unit := do
  for n in collectKind ``freshT stx ++ collectKind `tamt.pseudo.antiquot stx do
    let (marker, x, sort) := if n.getKind == ``freshT then ("~", n[1].getId, "fresh")
      else ("$", n[2].getId, "public")
    throwErrorAt n "tamarin_theory: `{marker}{x}` in an equation: sorted equation variables are \
      not supported.  Tamarin applies the equation only where `{x}` is a {sort} name, but \
      Tamalean's equations carry no sorts, so it would hold for every message in its place"

/-- The function names Tamarin reserves for its builtins (`reservedBuiltins`,
`lib/theory/src/Theory/Text/Parser/Term.hs:73–84`). -/
def reservedBuiltinNames : List String :=
  ["mun", "one", "exp", "mult", "inv", "pmult", "em", "zero", "xor"]

/-- Reject a builtin's symbol in an equation, as Tamarin does: a name of `reservedBuiltinNames`,
applied or not, is an error there ("is a reserved function name for builtins", `naryOpApp` and
`binaryAlgApp`, `lib/theory/src/Theory/Text/Parser/Term.hs:87–91, 111–115`), whether or not the
builtin is declared, and its infix operators `^`, `*`, `⊕` and `+` are not read in an equation
(`multterm`, `xorterm`, `msetterm`, the same file, 184–206). -/
def rejectBuiltinInEquation (stx : Syntax) : GenM Unit := do
  for n in collectKind ``appT stx ++ collectKind ``varT stx do
    let f := idName n[0]
    if reservedBuiltinNames.contains f then
      throwErrorAt n[0] "tamarin_theory: `{f}` in an equation: it is a reserved function name for \
        builtins, which Tamarin rejects in an equation"
  for k in ((equationalBuiltins.flatMap (·.operators)).map (·.1)).eraseDups.erase ``negT do
    if let some n := (collectKind k stx)[0]? then
      let (sym, op, _) := infixInfo k
      throwErrorAt n[1] "tamarin_theory: `{op}` in an equation: `{sym}` is a builtin's symbol, \
        which Tamarin does not read in an equation"
  if let some n := (collectKind ``negT stx)[0]? then
    throwErrorAt n[0] "tamarin_theory: `-` in an equation: `neg` is a builtin's symbol, which an \
      equation does not mention"

/-- Warn about a bare identifier in an equation spelled like a function symbol of non-zero arity.
It is a variable, as in Tamarin, since an application needs parentheses. -/
def warnSymbolAsVariable (stx : Syntax) : GenM Unit := do
  for n in collectKind ``varT stx do
    let f := idName n[0]
    if let some k := (← get).funArity.get? f then
      if k > 0 then
        logWarningAt n[0] m!"tamarin_theory: `{f}` in an equation is read as a variable, but \
          `{f}/{k}` is a function symbol; rename the variable, or apply the symbol as `{f}(…)`"

partial def genTerm (letMap : LetMap) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  match stx.getKind with
  | ``varT   =>
      let name := idName stx[0]
      match letMap.get? name with
      | some (t, m) => genTerm m vars t   -- inline the `let` binding
      | none =>
          if (← get).constIdents.contains name then
            return s!".func {← symRef name} []"   -- `one`, `zero`, `true`, a declared `c/0`
          let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
          return s!".metaVar ⟨{k}⟩"
  | ``freshT =>
      let name := idName stx[1]
      let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
      return s!".metaVar ⟨{k}⟩"
  | ``natT =>
      throwErrorAt stx "tamarin_theory: `%{stx[1].getId}` — in Tamarin `%` marks a \
        nat-sorted variable (`builtins: natural-numbers`), which this frontend does not \
        support.  Public variables are written `$x`, as in Tamarin."
  | `tamt.pseudo.antiquot =>
      let name := idName stx[2]
      let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
      return s!".metaVar ⟨{k}⟩"
  | ``constT =>
      let s := stx[0].isStrLit?.getD ""
      return s!".const {s.quote}"
  | `tamarinQuotedNameT =>
      let raw := stx[0].getAtomVal
      -- Tamarin skips the white space after the opening quote, and a name has at least one
      -- character (`singleQuotedString`, `lib/theory/src/Theory/Text/Parser/Token.hs:459–460`)
      let s := (raw.toSlice.drop 1 |>.dropEnd 1 |>.toString).trimAsciiStart.toString
      if s.isEmpty then
        throwErrorAt stx "tamarin_theory: an empty public name `{raw}`: Tamarin's names have at \
          least one character"
      if s.startsWith "//" || s.startsWith "/*" then
        throwErrorAt stx "tamarin_theory: a comment at the start of the public name `{raw}`: \
          Tamarin skips it, which `tamarin_theory` does not; remove the comment"
      return s!".const {s.quote}"
  | ``appT =>
      let f := idName stx[0]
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
      return s!".func {← symRef f} [{String.intercalate ", " argStrs.toList}]"
  | ``tupleT =>
      let elems := stx[1].getSepArgs
      let rec nest (i : Nat) : GenM String := do
        if i + 1 == elems.size then genTerm letMap vars elems[i]!
        else return s!".func {← symRef "pair"} [{← genTerm letMap vars elems[i]!}, \
          {← nest (i + 1)}]"
      nest 0
  | ``expT | ``multT | ``xorT | ``munT | ``munT' | ``gmultT | ``negT =>
      let (sym, op, need) := infixInfo stx.getKind
      unless need.contains ((← get).theory.getD "") do
        if sym == "mun" && (← get).theory == some "diffie-hellman-additive" then
          throwErrorAt stx[1] "tamarin_theory: infix `{op}` is multiset union and needs \
            `builtins: multiset`; under `builtins: diffie-hellman-additive` the addition of \
            exponents is written `add(a, b)`"
        let fix := if stx.getKind == ``negT then "prefix" else "infix"
        throwErrorAt (if stx.getKind == ``negT then stx[0] else stx[1])
          "tamarin_theory: {fix} `{op}` needs `builtins: {" or ".intercalate need}`"
      if stx.getKind == ``negT then
        return s!".func {← symRef sym} [{← genTerm letMap vars stx[1]}]"
      return s!".func {← symRef sym} [{← genTerm letMap vars stx[0]}, \
        {← genTerm letMap vars stx[2]}]"
  | ``numT =>
      let ones := (builtinTheories.filter (·.2.2.decls.contains ⟨"one", 0⟩)).map (·.1)
      unless stx[0].isNatLit? == some 1 && ones.contains ((← get).theory.getD "") do
        throwErrorAt stx s!"tamarin_theory: the only numeral is `1`, the unit `one` of \
          {" and ".intercalate (ones.map (s!"`builtins: {·}`"))}"
      return s!".func {← symRef "one"} []"
  | ``parenT => genTerm letMap vars stx[1]
  | ``letT =>   -- `let x = t in body`: bind `x → t` and generate the body
      genTerm (letMap.insert (idName stx[1]) stx[3]) vars stx[5]
  | ``indexedT => rejectIndexed stx
  | k => throwError "tamarin_theory: unsupported term (kind {k}): {stx}"

/-- What the term of an `Fr` fact is, after its `let` bindings and parentheses: a message or a
fresh variable, which Tamarin's wellformedness check asks (`freshFactArguments`,
`Theory/Tools/Wellformedness.hs`); a public variable or a name; or an application, a declared
constant (`one`, `c/0`) among them. -/
inductive FrTerm where
  | variable
  | atom
  | application
  deriving Inhabited

/-- `FrTerm` of a term, `bc` the identifiers that denote constants. -/
partial def frTerm (bc : Std.HashSet String) (letMap : LetMap)
    (stx : Syntax) : FrTerm :=
  match stx.getKind with
  | ``varT =>
      let name := idName stx[0]
      match letMap.get? name with
      | some (t, m) => frTerm bc m t
      | none => if bc.contains name then .application else .variable
  | ``freshT | ``indexedT => .variable
  | `tamt.pseudo.antiquot | ``constT | `tamarinQuotedNameT => .atom
  | ``parenT => frTerm bc letMap stx[1]
  | ``letT => frTerm bc (letMap.insert (idName stx[1]) stx[3]) stx[5]
  | _ => .application

/-- **Tamarin's wellformedness check on the term of an `Fr` premise**, as a warning: "Fr facts
must only use a fresh- or a msg-variable" (`freshFactArguments`,
`Theory/Tools/Wellformedness.hs`).  Where the term is an application, the model is outside the
completeness statements over a theory whose constructors have equations, whose scope asks that
every `Fr` take a name or a variable (`ModelScope.frTakesAtom`): a node in normal form then takes
a fresh name the search and the check may read apart.  That is all the scope asks for normal form:
it asks nothing of how a lemma writes its terms, whose seed the tactics write in normal form
before the search (`Ctx.toNormal`). -/
def warnFrTerm (rule : String) (letMap : LetMap) (stx : Syntax) : GenM Unit := do
  unless builtinFactName? (idName stx[1]) == some "Fr" do return
  let args := factArgs stx
  unless args.size == 1 do return
  let shown := (stx.reprint.getD "").trimAscii.toString
  match frTerm (← get).constIdents letMap args[0]! with
  | .variable => pure ()
  | .atom =>
      (← get).warnAt stx m!"tamarin_theory: rule `{rule}`: Fr facts must only use a fresh- or a \
        msg-variable (Tamarin's wellformedness check): {shown}"
  | .application =>
      (← get).warnAt stx m!"tamarin_theory: rule `{rule}`: Fr facts must only use a fresh- or a \
        msg-variable (Tamarin's wellformedness check): {shown}. Over a theory whose \
        constructors have equations, a model with such a rule is outside the completeness \
        statements"

/-- Generate one fact of a rule; `conclusion` says on which side of the rule it stands. -/
def genFact (letMap : LetMap) (vars : Std.HashMap String Nat)
    (conclusion : Bool) (stx : Syntax) : GenM String := do
  let name := idName stx[1]
  let persistent := stx[0].getArgs.size != 0
  let args := factArgs stx
  if reservedFactName name then
    throwErrorAt stx[1] "tamarin_theory: `{name}` is a reserved fact name (the attacker's \
      knowledge); a protocol rule may not use it"
  -- `Fr`, `In` and `Out` in any capitalization (`builtinFactName?`)
  let builtin := builtinFactName? name
  if let some b := builtin then
    if persistent then
      throwErrorAt stx[1] "tamarin_theory: `{name}` is the linear built-in fact `{b}`; `!{name}` \
        is not allowed"
    unless args.size == 1 do
      throwErrorAt stx[1] "tamarin_theory: the built-in fact `{name}` takes exactly one \
        argument"
    -- Tamarin's special facts: `Fr` and `In` are consumed, `Out` is produced, never the
    -- other way round (the fresh rule and the network are the attacker's).
    if conclusion && b != "Out" then
      throwErrorAt stx[1] "tamarin_theory: `{name}` in a rule's conclusion; Tamarin allows \
        `{b}` only in premises (its wellformedness check rejects this)"
    if !conclusion && b == "Out" then
      throwErrorAt stx[1] "tamarin_theory: `{name}` in a rule's premise; Tamarin allows `Out` \
        only in conclusions (its wellformedness check rejects this)"
  let argStrs ← args.mapM (genTerm letMap vars ·)
  match builtin with
  | some "Fr"  => return s!".Fr ({argStrs[0]!})"
  | some "In"  => return s!".In ({argStrs[0]!})"
  | some "Out" => return s!".Out ({argStrs[0]!})"
  | _ =>
      noteFact name args.size persistent stx[1]
      return s!".ProtoFact .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

def genAction (letMap : LetMap) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  let name := idName stx[0]
  let args := actArgs stx
  if reservedFactName name then
    throwErrorAt stx[0] "tamarin_theory: `{name}` is a reserved action name (the attacker's \
      knowledge); a protocol rule may not use it"
  -- Tamarin reads `Out`, `In` and `Fr` as its built-in facts in an action too, and its
  -- wellformedness check reports them there (`reservedFactNameRules'`)
  if let some b := builtinFactName? name then
    throwErrorAt stx[0] "tamarin_theory: `{name}` is Tamarin's built-in fact `{b}`, which a \
      rule may not log as an action (its wellformedness check reports this)"
  let argStrs ← args.mapM (genTerm letMap vars ·)
  noteAct name args.size stx[0]
  return s!".ProtoAction .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

/-- Generate the `def`s for one rule: its identifier, the rule and the lawful rule over the
positions (`protocolSig`, which the engine runs on), and the model's two (`modelSig`, in the
namespace `ModelRule`).  Child layout (optional `let` block occupies slot 3): prems @5, acts @7
(action rules), concls @10/@8. -/
def genRule (stx : Syntax) : GenM (String × Array String × Array String) := do
  let isAct := stx.getKind == ``ruleActStx
  let name := idName stx[1]
  -- the `let` bindings, inlined as Tamarin applies them (`LetMap`)
  let letMap := LetMap.ofArray <|
    (collectKind ``letBind stx).map fun b => (idName b[0], b[2])
  let prems := stx[5].getSepArgs
  let acts  := if isAct then stx[7].getSepArgs else #[]
  let concls := (if isAct then stx[10] else stx[8]).getSepArgs
  -- assign metavar ids from all term positions (with `let` names expanded)
  let allTerms := (prems.map factArgs).flatten ++ (acts.map actArgs).flatten ++ (concls.map factArgs).flatten
  if let some n := (allTerms.flatMap (collectKind ``indexedT ·))[0]? then rejectIndexed n
  -- Tamarin reads `x`, `~x` and `$x` as three different variables, and its wellformedness
  -- check rejects a rule that uses one name with two sorts; so does the frontend.
  let consts := (← get).constIdents
  let spell (x : String) : VSort → String := fun
    | .msg => x | .fresh => s!"~{x}" | .pub => s!"${x}"
  let mut sortOf : Std.HashMap String VSort := {}
  for (x, sort) in allTerms.foldl (fun a s => foldVarsTerm consts letMap s a) #[] do
    if let some prev := sortOf.get? x then
      unless prev == sort do
        throwErrorAt stx[1] "tamarin_theory: rule `{name}` uses `{spell x prev}` and \
          `{spell x sort}`, which Tamarin reads as two different variables (its wellformedness \
          check rejects this); write the variable with one sort"
    else sortOf := sortOf.insert x sort
  -- Tamarin's wellformedness check warns about the variables of a rule's actions and
  -- conclusions that no premise binds, public ones excepted (`unboundCheck`,
  -- `lib/theory/src/Theory/Tools/Wellformedness.hs:569–596`), and accepts the rule; so does the
  -- frontend.  Such a variable takes any value of its sort, in Tamarin as here.
  let premVars := ((prems.map factArgs).flatten.foldl
    (fun a s => foldVarsTerm consts letMap s a) #[]).map (·.1)
  let mut unbound : Array String := #[]
  for (x, sort) in ((acts.map actArgs).flatten ++ (concls.map factArgs).flatten).foldl
      (fun a s => foldVarsTerm consts letMap s a) #[] do
    unless sort == .pub || premVars.contains x || unbound.contains (spell x sort) do
      unbound := unbound.push (spell x sort)
  unless unbound.isEmpty do
    (← get).warnAt stx[1] m!"tamarin_theory: rule `{name}` has unbound variables: \
      {", ".intercalate unbound.toList} (Tamarin's wellformedness check reports them: they occur \
      in an action or a conclusion of the rule, and in none of its premises)"
  let (order, vars, sorts) := orderVars consts letMap allTerms
  for p in prems do warnFrTerm name letMap p
  let gen : GenM (Array String × Array String × Array String) := do
    return (← prems.mapM (genFact letMap vars false ·), ← acts.mapM (genAction letMap vars ·),
      ← concls.mapM (genFact letMap vars true ·))
  let params := String.intercalate ", " ((List.range order.size).map (fun k => s!"⟨{k}⟩"))
  let mut sideConds : Array String := #[]
  for name in order, k in [0:order.size] do
    match sorts.get? name with
    | some .fresh => sideConds := sideConds.push s!".isFresh (.metaVar ⟨{k}⟩)"
    | some .pub   => sideConds := sideConds.push s!".isConst (.metaVar ⟨{k}⟩)"
    | _ => pure ()
  -- quoted, as every name: a rule `5G_R` is `«5G_R»`, its rule `«5G_RRule»`
  let ruleDef (ns sig : String) (strs : Array String × Array String × Array String) :=
    let (premStrs, actStrs, conclStrs) := strs
    s!"def {ns}{ctorId (name ++ "Rule")} : GProtocolRule {sig} where\n" ++
    s!"  name := {name.quote}\n" ++
    s!"  params := [{params}]\n" ++
    s!"  premises := [{String.intercalate ", " premStrs.toList}]\n" ++
    s!"  actions := [{String.intercalate ", " actStrs.toList}]\n" ++
    s!"  conclusions := [{String.intercalate ", " conclStrs.toList}]\n" ++
    s!"  sideConditions := [{String.intercalate ", " sideConds.toList}]"
  -- anonymous constructor, NOT `where rule := …`: the DSL registers `rule` as a
  -- keyword, which would shadow the `GLawfulProtocolRule.rule` field identifier.
  -- The rule's validity (`rule.valid .protocol = true`) is decided by the kernel
  -- (`decide +kernel`), not by the structure's default `by rfl`: `rfl` evaluates `valid` with
  -- the elaborator's definitional equality, whose recursion grows with the rule's terms, and a
  -- rule with deeply nested messages took it past Lean's `maxRecDepth` (ARPKI's `Reg_Ver_A2`,
  -- `Tamalean/Test/Spthy/DeepRule.lean`).  The kernel evaluates the same closed Boolean without
  -- that limit; the statement and its axioms are the same.
  let lawfulDef (ns sig : String) :=
    s!"def {ns}{ctorId name} : GLawfulProtocolRule {sig} := \
      ⟨{ns}{ctorId (name ++ "Rule")}, .protocol, by decide +kernel⟩"
  return (ctorId name, #[ruleDef "" "protocolSig" (← gen), lawfulDef "" "protocolSig"],
    #[ruleDef "ModelRule." "modelSig" (← asModel gen), lawfulDef "ModelRule." "modelSig"])

/-- The two representable kinds of equation. -/
inductive EqKind where
  /-- `f(args) = x` with `x` a variable of an argument: a destructor axiom. -/
  | destructor
  /-- `f(args) = c` with `c` a declared nullary function: a ground equation. -/
  | ground
  deriving BEq, Inhabited

/-- The nullary function a ground right-hand side names, if it is one: `c` or `c()` for a
declared `c/0` that is neither an argument variable nor the base theory's. -/
def groundRhs? (argVars : Array String) (rhs : Syntax) : GenM (Option String) := do
  let t ← get
  let isNullary (c : String) : Bool :=
    t.funArity.get? c == some 0 && !t.baseDecls.contains c
  if rhs.getKind == ``varT then
    let c := idName rhs[0]
    return if !argVars.contains c && isNullary c then some c else none
  else if rhs.getKind == ``appT && rhs[2].getSepArgs.isEmpty then
    let c := idName rhs[0]
    return if isNullary c then some c else none
  else return none

/-- Run `k` with the symbols named as the model's own theory declares them
(`Theories.ConstructorSystem.theory`): `Decl.sym ⟨"f", n⟩`, its membership by position
(`kernel_mem`). -/
def asOwnTheory {α : Type} (k : GenM α) : GenM α := do
  let t ← get
  let ar := t.funArity
  set { t with symSrc := fun f =>
    s!"(Tamalean.Spec.Decl.sym ⟨{f.quote}, {ar.getD f 0}⟩ (by kernel_mem))" }
  try k finally modify fun t' => { t' with symSrc := t.symSrc }

/-- Generate the definition for one equation `f(args) = rhs`: a `GRewriteRule` destructor axiom
when `rhs` is a variable occurring in an argument (`f` a destructor, and the axiom valid for the
destructors the engine infers, which `elabTheory` checks), or a
plain `GRewriteRule` ground equation when `rhs` is a declared nullary function (see the
module doc).  Any other equation is a hard ERROR — it must be handled explicitly rather than
silently dropped.  Last, the equation as the model's own theory lists it, the pair
`(f(args), rhs)` over that theory's declarations (`asOwnTheory`). -/
def genEq (lhs rhs : Syntax) : GenM (EqKind × String × String × String) := do
  for side in [lhs, rhs] do
    if let some n := (collectKind ``indexedT side)[0]? then rejectIndexed n
    rejectSortedEquationVars side
    rejectBuiltinInEquation side
    warnSymbolAsVariable side
  unless lhs.getKind == ``appT do
    throwError "tamarin_theory: equation left-hand side must be a function application `f(…)`{indentD lhs}"
  let f := idName lhs[0]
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
  let (_order, vars, _sorts) := orderVars bc {} args
  let argsOf : GenM String := do
    return String.intercalate ", " (← args.mapM (genTerm {} vars ·)).toList
  if let some c ← groundRhs? argVars rhs then
    let axName := ctorId s!"{f}GroundAxiom"
    let axDef := s!"def {axName} : GRewriteRule protocolSig.toGTermSignature := " ++
      "{ head := " ++ (← symRef f) ++ ", args := [" ++ (← argsOf) ++
      "], rhs := .func " ++ (← symRef c) ++ " [] }"
    let pair ← asOwnTheory do
      return "(.func " ++ (← symRef f) ++ " [" ++ (← argsOf) ++ "], .func " ++ (← symRef c) ++
        " [])"
    return (.ground, axName, axDef, pair)
  unless rhs.getKind == ``varT && argVars.contains (idName rhs[0]) do
    throwError "tamarin_theory: equation `{f}(…) = …` is not representable — the framework \
      represents destructor equations whose right-hand side is a variable occurring in an \
      argument, and ground equations whose right-hand side is a declared nullary function \
      (`true/0`). Rewrite it in one of those forms or remove it from the theory (it cannot be \
      silently dropped).{indentD rhs}"
  let rhsStr ← genTerm {} vars rhs
  noteDestructor f
  let axName := ctorId s!"{f}Axiom"
  let axDef := s!"def {axName} : GRewriteRule protocolSig.toGTermSignature := " ++
    "{ head := " ++ (← symRef f) ++ ", args := [" ++ (← argsOf) ++ "], rhs := " ++ rhsStr ++ " }"
  let pair ← asOwnTheory do
    return "(.func " ++ (← symRef f) ++ " [" ++ (← argsOf) ++ "], " ++ rhsStr ++ ")"
  return (.destructor, axName, axDef, pair)

/-! ## Signature / registry generation -/

def sanitizeCtors (order : Array String) : String :=
  String.intercalate " " (order.toList.map (fun c => s!"| {ctorId c}"))

/-- A total `field | .c => v | …` clause over an enum's constructors (or a
`nomatch` for an empty enum). -/
def genClauses (field : String) (order : Array String) (valOf : String → String) : String :=
  if order.isEmpty then s!"  {field} := fun x => nomatch x"
  else s!"  {field}" ++ String.intercalate "" (order.toList.map (fun c => s!" | .{ctorId c} => {valOf c}"))

/-- The model's facts and actions (`FASig`), over the enumerations `Fact` and `Action`, unfolding
as `Model.sig` does.  Its function symbols are its theories' declarations. -/
def genFA (t : Tables) : String :=
  "@[implicit_reducible] def FA : Tamalean.Spec.FASig where\n" ++
  "  FactSym := Fact\n" ++
  genClauses "factArity" t.factOrder (fun c => toString (t.factInfo.getD c (0, false)).1) ++ "\n" ++
  genClauses "persistent" t.factOrder (fun c => toString (t.factInfo.getD c (0, false)).2) ++ "\n" ++
  genClauses "factName" t.factOrder (fun c => c.quote) ++ "\n" ++
  "  ActionSym := Action\n" ++
  genClauses "actionArity" t.actOrder (fun c => toString (t.actArity.getD c 0)) ++ "\n" ++
  genClauses "actionName" t.actOrder (fun c => c.quote)

/-- **Hygiene for the variables the generated code binds.**  Where generated code binds a variable
over the model's symbols (`Fun`), it writes the variable `_gen.x`, a name the generated code
reserves for this.  Before the code is elaborated, each `_gen.x` becomes `x` with a fresh macro
scope, as in a syntax quotation.  No name of the model then captures the variable, and Lean's
linter of variables named like constructors skips it.  With a plain `fun f`, a model with a symbol
`f` got the warning "Local variable 'f' resembles constructor", which fails a build with
`--wfail`. -/
def hygienic [Monad m] [MonadQuotation m] (stx : Syntax) : m Syntax :=
  withFreshMacroScope <| stx.replaceM fun
    | .ident info raw (.str (.str .anonymous "_gen") x) _ =>
        return some (.ident info raw (← MonadQuotation.addMacroScope (.mkSimple x)) [])
    | _ => return none

def emitCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<tamarin_theory>" with
  | .ok stx => elabCommand (← hygienic stx)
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
  "-".intercalate (idName b[0] :: b[1].getArgs.toList.map (idName ·[1]))

/-- Pairing, which every model has, as in Tamarin. -/
def pairingTheory : Name × Tamalean.Spec.Theory :=
  (``Tamalean.Spec.Theories.Pairing.theory, Tamalean.Spec.Theories.Pairing.theory)

/-- The builtin of a name. -/
def builtinTheory? (name : String) : Option (Name × Tamalean.Spec.Theory) :=
  (builtinTheories.find? (·.1 == name)).map (·.2)

/-- The builtin names this frontend accepts, for error messages. -/
def supportedBuiltins : String := ", ".intercalate (builtinTheories.map (·.1))

/-- The model's theory-deconstruction symbols, as the generated code names them:
`builtinSymbols` under a base theory that has some, the empty list otherwise. -/
def theorySymbolsName (tables : Tables) : String :=
  if tables.deconstructed.isEmpty then "[]" else "builtinSymbols"

/-- Forget a syntax tree's source positions (for syntax parsed from generated text, whose
positions would otherwise be read against the file being elaborated). -/
partial def stripPositions : Syntax → Syntax
  | .node _ k args => .node .none k (args.map stripPositions)
  | .atom _ v => .atom .none v
  | .ident _ raw v pre => .ident .none raw v pre
  | .missing => .missing

/-- Parse one equation written in the frontend's surface syntax (a theory's, `theorySummary`)
into an `eqStx` node, without source positions. -/
def parseEquation (src : String) : CommandElabM Syntax := do
  match Parser.runParserCategory (← getEnv) `tameq src "<tamarin_theory builtin>" with
  | .ok stx => return stripPositions stx
  | .error e => throwError "tamarin_theory: could not parse a theory's equation `{src}`: {e}"

/-- **The model's equations and its normalizer**, after the registry: the instance of
`ModuloTheory registry`, the model's split registry's (the model's equations and its theories'
union symbols), the instance of `RegistryCarrier registry` (the normalizer `carrier` the prover
computes with), and the instance of `LawfulCarrier registry` (the proof that the normalizer decides
exactly the equations, transported along `registry.theory = carrier` by `rfl`).  The certificate
is over the normalizer's rewrite theory `rtheory`, whose list is the base theory's equations, then
the model's destructor equations, then its ground ones; given the kind check `model_wellKinded`,
a normalizer for that list is one for the model's (`SplitAttacker.isNormalizingFor_equations`),
whatever the order the model lists its equations in, once the base theory's equations prove what
the model's base theory `base`'s prove: `NormalizedEquationalTheory.equationalEq_builtin_equations`,
by its engine implementation (`TheoryImpl`); without a base theory both lists are empty.  The
statements read the model's only. -/
def emitModelTheory (carrier : String) (base : Option String) :
    CommandElabM Unit := do
  let baseMem := match base with
    | some c => s!"images_interpretation ▸ \
        {theoryClass}.equationalEq_builtin_equations (T := {c}) {modelInterp} rfl"
    | none => "fun _ _ => .rfl"
  emitCmd ("instance : Tamalean.Engine.ModuloTheory registry :=\n" ++
    s!"  inferInstanceAs (Tamalean.Engine.ModuloTheory ({splitRegistry}))")
  emitCmd s!"instance : Tamalean.Engine.RegistryCarrier registry :=\n  ⟨{carrier}⟩"
  emitCmd s!"instance : Tamalean.Engine.LawfulCarrier registry := \
    Tamalean.Engine.LawfulCarrier.ofCarrier registry _ rfl \
    (Tamalean.Metatheory.SplitAttacker.isNormalizingFor_equations {modelImages} model_wellKinded \
      ({baseMem}) (fun s t => (GTheory.ofRTheory_termEq_iff rtheory s t).symm)) \
    (fun _ => rfl) (fun _ => rfl)"
  -- the registry as a literal, which the kernel's plan checks read in place of the computation
  -- of the attacker's rules (`kernel_registry`, `Tactics/KernelRegistry.lean`); where it fails,
  -- the checks read the registry as it is defined
  discard <| tryEmitCmd "kernel_registry registry"

/-- The base theory's **rewrite theory** and its `Composable` proof, what a model's own
`equations:` are layered on by `RTheory.withDestructors`: a base theory's, builtin or supplied,
through its `theoryClass` instance at `theorySymbols`; without one, the empty AC theory
(`RTheory.ofAC`), whose normalizer is definitionally the AC normalizer
(`GTheory.ofRTheory_ofAC_normTerm`). -/
def baseRTheory (theory : Option String) : String × String :=
  if theory.isSome then
    (s!"{theoryClass}.rtheory theorySymbols", s!"{theoryClass}.composable theorySymbols")
  else ("RTheory.ofAC (AC.ACSpec.empty _)", "AC.ofAC_composable _")

/-- The base theory's rewrite theory and its layer-atom law (`LayerAtomsClosed`), as
`baseRTheory` names it: the class's, or the empty AC theory's (`AC.ofAC_layerAtomsClosed`). -/
def baseLayerLaw (theory : Option String) : String × String :=
  if theory.isSome then
    (s!"{theoryClass}.rtheory theorySymbols", s!"{theoryClass}.layerAtomsClosed theorySymbols")
  else ("RTheory.ofAC (AC.ACSpec.empty _)",
    "Tamalean.Metatheory.AC.ofAC_layerAtomsClosed (AC.ACSpec.empty _)")

/-- The proof that a registry's normalizer brings no argument-wise head to the root
(`GTheory.KeepsArgwiseRoots`), for its carrier over the rewrite theory `rtheory`: by structure
without an equational builtin (the carrier `GTheory.ofRTheoryCS`), by the theory's gates
otherwise (`RTheory.keepsArgwiseRoots`), which the kernel accepts for multiset union and
rejects for Diffie-Hellman and xor. -/
def rootsProof (theory : Option String) (rtheory : String) : String :=
  if theory.isNone then "Tamalean.Engine.GTheory.keepsArgwiseRoots_of_constructorStructural _ rfl"
  else s!"Tamalean.Engine.RTheory.keepsArgwiseRoots {rtheory} (by decide +kernel)"

/-- The rules of the model's layer of equations: its destructor equations (`destructors`), and with
`ground` its ground equations too (`equationRules`). -/
def layerRules (ground : Bool) : String := if ground then "equationRules" else "destructors"

/-- What the requirements of normal construction are built from, over the rewrite theory `base`
with its layer-atom law `law`: the theory symbols, the carrier's layer-atom law and the proof that
it keeps the other constructors' roots off the layer, with ground equations in the layer too where
`ground` (`normalProofs`). -/
def normalProofsOf (base law : String) (ground : Bool) : String × String × String :=
  (base, s!"Tamalean.Engine.RTheory.withDestructors_layerAtomsLaw ({base}) {layerRules ground} _ _ \
      ({law})",
    if ground then
      s!"Tamalean.Engine.RTheory.withDestructors_offLayerRoots ({base}) equationRules _ _ _ \
        (by decide +kernel)"
    else "Tamalean.Engine.GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel)")

/-- What the requirements of normal construction are built from, for a model over
Diffie-Hellman or xor: the theory symbols, the carrier's layer-atom law and the proof that it
keeps the other constructors' roots off the layer.  `ground` is the registry of a model with
ground equations, whose carrier is the layer of all its equations (`equationRules`), where a ground
rule's head is not argument-wise (`RTheory.withDestructors_offLayerRoots`). -/
def normalProofs (theory : Option String) (ground : Bool := false) :
    Option (String × String × String) :=
  if theory == some "diffie-hellman" || theory == some "xor" then
    let (base, law) := baseLayerLaw theory
    some (normalProofsOf base law ground)
  else none

/-- What the criterion of union elements is built from, for a model over `multiset`: its union
symbol, and the proof that it is a union of the registry's carrier (`GTheory.UnionCarrier`),
whose rewrite theory `rtheory` is the multiset theory with the model's destructor equations
layered on it (`RTheory.withDestructors_unionAt`) and normalizes no other constructor's
application to a union (`RTheory.unionRoots`).  `ground` is the registry of a model with
ground equations, whose carrier is the layer of all its equations, where a ground rule's head
normalizes to itself or to a constant (`RTheory.withDestructors_unionRoots`). -/
def unionProofs (theory : Option String) (rtheory : String) (ground : Bool := false) :
    Option (String × String) :=
  match theory with
  | some "multiset" =>
      let layered := s!"Tamalean.Engine.RTheory.withDestructors_unionAt _ {layerRules ground} _ _ \
        (Tamalean.Metatheory.Theories.Multiset.unionAt _)"
      some ("Fun.mun",
        if ground then
          s!"({layered}).carrier\n      \
            (Tamalean.Engine.RTheory.withDestructors_unionRoots _ equationRules _ _ \
            (by decide +kernel) _)"
        else
          s!"({layered}).carrier\n      \
            (Tamalean.Engine.RTheory.unionRoots {rtheory} (by decide +kernel) _)")
  | _ => none

/-- **The model's bridges**, after its registry: the theorems that take a lemma of the model
(`model.Holds φ`, `model.Sat ψ`) to the numbered statement the tactics prove, over the textbook
registry of the twin's split registry (`registry.textbook`), under the twin's restrictions
(`HoldsUnder`, `SatUnder`) where the theory has any, for a closed formula.  They are
`SplitAttacker.holds_iff_numbered` and `sat_iff_numbered` at the model: its restrictions are closed
(by the kernel).  The tactics rewrite a lemma of the model with them first (`ModelBridge.lean`). -/
def emitModelBridges (restricted : Bool) : CommandElabM Unit := do
  let textbook := "(Tamalean.Engine.GRuleRegistry.textbook registry)"
  for (name, lhs, thm, under) in [("model_holds_iff", "Holds", "holds_iff_numbered", "holdsUnder_iff"),
      ("model_sat_iff", "Sat", "sat_iff_numbered", "satUnder_iff")] do
    let (stmt, args, nil) := if restricted then
        (s!"Tamalean.Engine.ModuloTheory.{lhs}Under {textbook} restrictions",
          "restrictions_eq (by decide +kernel)", "")
      else (s!"Tamalean.Engine.ModuloTheory.{lhs} {textbook}",
        "(Φ := []) rfl (by simp)",
        s!" |>.trans (Tamalean.Engine.ModuloTheory.{under} [] _)")
    emitCmd (s!"theorem {name} \{φ : Tamalean.Spec.TraceFormula modelSig}\n" ++
      "    (hφ : ((Tamalean.Metatheory.SymbolRenaming.formula numbering φ).toNNF true).closed = \
        true) :\n" ++
      s!"    model.{lhs} φ ↔ {stmt} (Tamalean.Metatheory.SymbolRenaming.formula numbering φ) :=\n" ++
      s!"  Tamalean.Metatheory.SplitAttacker.{thm} model symbols_eq images_eq protocolRules_eq \
        {args} hφ{nil}")

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names' requirements
take, for a structural carrier: a model without an equational builtin or ground equations.  Over
a builtin the carrier is
not structural, the proof does not elaborate, and the model has no fresh names from it; a model
over multiset union has them from `unionLaws`. -/
def structuralLaws : String := "Tamalean.Engine.GTheory.ConstructionLaws.of_structural _ rfl"

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names' requirements
take, for the carrier of a model over multiset union, from the union's law `gate`
(`GTheory.UnionGate`): the multiset theory with the model's destructor equations, argument-wise at
every constructor but the union (`GTheory.ConstructionLaws.of_union_argwise`), or, for the registry
with destructor constructions of a model with ground equations (`ground`), the layer of all its
equations, whose ground right-hand sides are public constants or nullary constructors
(`RTheory.withDestructors_constructionLaws_union`). -/
def unionLaws (ground : Bool) (gate : String) : String :=
  let opacity := "(Tamalean.Spec.GTermSignature.forall_of_funSymbols (by decide +kernel))"
  if ground then
    s!"Tamalean.Engine.RTheory.withDestructors_constructionLaws_union _ equationRules _ _ {gate}\n" ++
      s!"    {opacity} (by decide)"
  else
    s!"Tamalean.Engine.GTheory.ConstructionLaws.of_union_argwise {gate}\n" ++
      s!"    (Tamalean.Metatheory.withDestructors_theory_normFreshSubterm _ _ _ _) {opacity}"

/-- Elaborate a term the frontend generated, in the model's namespace. -/
private def elabGenerated (src : String) : TermElabM Expr := do
  match Parser.runParserCategory (← getEnv) `term src "<tamarin_theory>" with
  | .ok stx =>
      let e ← Term.elabTerm (← hygienic stx) none
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
  | .error err =>
      throwError "tamarin_theory: could not parse generated term:\n{src}\n\nerror: {err}"

/-- Evaluate a closed `Bool` through the kernel, which is the evaluation the emitted
`decide +kernel` replays: `some b`, or `none` if the kernel fails or gets stuck. -/
private def kernelBool? (e : Expr) : MetaM (Option Bool) := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok v =>
      if v.isConstOf ``Bool.true then return some true
      if v.isConstOf ``Bool.false then return some false
      return none
  | .error _ => return none

/-- **Why a registry has no fresh names**: the rules with a variable of a conclusion in no
subterm that a premise has below the symbols of the gate `gate`, nor from a side condition; or,
where there is none, that the frontend could not prove the carrier's construction laws. -/
def freshWhy (registry gate : String) : CommandElabM String := do
  let rules : List String ← do
    try liftTermElabM do evalStrings (← elabGenerated s!"({registry}.rules.filter \
      fun lr => !(lr.rule.grounded && lr.rule.argwiseGrounded {gate})).map (·.name)")
    catch _ => pure []
  let quoted := ", ".intercalate (rules.map fun r => s!"`{r}`")
  return if rules.isEmpty then "fresh names' requirements: the frontend could not prove the \
      carrier's construction laws"
    else s!"fresh names' requirements: these of its rules have a variable of a conclusion in no \
      subterm that a premise has below argument-wise symbols, nor from a side condition: {quoted}"

/-- **Why a model without theory symbols does not get the built-in criteria**: the first of their
requirements that fails (`DeductionOrder.Requirements.ofEmpty`,
`DeductionOrder.FreshRequirements.ofConstruction`), with the rules that fail it.  The registry's
shape is none: every registry the frontend builds has it (`{registry}_split`). -/
def builtinWhy (registry roots laws : String) : CommandElabM String := do
  let names (src : String) : CommandElabM (List String) := do
    try liftTermElabM do evalStrings (← elabGenerated src)
    catch _ => pure []
  let quoted (rs : List String) := ", ".intercalate (rs.map fun r => s!"`{r}`")
  let ok ← liftTermElabM do kernelBool? (← elabGenerated
    s!"Tamalean.Metatheory.NormalConstruction.okB {registry} (fun _ => false)")
  unless ok == some true do
    return "normal construction's check: the registry has no `coerce`, or a rule other than `fr` \
      concludes `Fr`"
  unless ← tryEmitCmd s!"example : ({registry}).theory.KeepsArgwiseRoots :=\n  {roots}" do
    return "the carrier's law that keeps argument-wise roots, which the frontend could not prove"
  let readers ← names s!"({registry}.rules.filter fun lr => \
    !Tamalean.Metatheory.NormalDeduction.readerOkB {registry} (fun _ => false) lr).map (·.name)"
  unless readers.isEmpty do
    return s!"normal deduction's requirements: these of its rules read `KD` in a way the \
      criterion's elimination does not cover: {quoted readers}"
  let comm ← liftTermElabM do kernelBool? (← elabGenerated
    s!"({registry}).theory.commutative.isEmpty")
  unless comm == some true do
    return "its carrier records a commutative symbol"
  unless ← tryEmitCmd s!"example : ({registry}).theory.ConstructionLaws :=\n  {laws}" do
    return "fresh names' requirements: the frontend could not prove the carrier's construction laws"
  freshWhy registry s!"{registry}.theory.argwiseAt"

/-- **The requirements of normal construction** (`{registry}NormalConstruction`), from what
`normalProofs` (or `normalProofsOf`) gives: the theory symbols of the rewrite theory `base`, the
registry's shape, the kernel's check, the carrier's layer-atom law and the proof that the carrier
keeps the other constructors' roots off the layer.  Elaborated synchronously; returns whether it
was declared. -/
def emitNormalConstruction (registry : String) (proofs : String × String × String) :
    CommandElabM Bool :=
  let (base, layer, offLayer) := proofs
  tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"def {registry}NormalConstruction : Tamalean.Metatheory.NormalConstruction.Requirements \
      {registry} :=\n" ++
    s!"  ⟨Tamalean.Engine.RTheory.theorySymbol ({base}), ⟨_, _, _, {registry}_split⟩,\n" ++
    s!"    by decide +kernel,\n    {layer},\n    {offLayer}⟩")

/-- The pairing head of the registry (`{registry}PairingHead`): the pair, with its two projections,
whose rules the kernel checks against the registry's split. -/
def pairingHeadCmd (registry : String) : String :=
  s!"def {registry}PairingHead : Tamalean.Engine.TransparentHead {registry} :=\n" ++
    "  ⟨Fun.pair, [AttackerRules.kdApply protocolSig ⟨fstAxiom, rfl⟩, " ++
      "AttackerRules.kdApply protocolSig ⟨sndAxiom, rfl⟩],\n" ++
    "    Tamalean.Engine.AttackerRules.kuApply protocolSig Fun.pair (by decide),\n" ++
    s!"    Tamalean.Engine.TransparentHead.okB_of_split {registry}_split (by decide +kernel)⟩"

/-- **The model's redundancy criteria** (`HasRedundancyCriteria`): the one set of built-in
criteria every model gets (`Builtin.criteria`), which affect proof search
only, with the model's theory: normal construction, normal deduction, pairing, the merges, the
commutative criterion, and deconstruction before construction with fresh names.  A theory's
criteria never apply on a model without its symbols (`Builtin.nonRedundant_iff_empty`).
Returns whether the model has criteria.

* **Over Diffie-Hellman or xor**: normal construction (`{registry}NormalConstruction`, from
  `normal?`: the theory symbols, the carrier's layer-atom law and the proof that the carrier keeps
  the other constructors' roots off the layer, `normalProofs`), the commutative criterion
  (`{registry}Commutative`), and normal deduction with deconstruction before construction and
  fresh names on top (`deduction?`: `emitNormalDeduction`, which returns the criteria, their
  evidence and its certificate as terms, or the requirement that fails).
* **Without theory symbols**: the same criteria with the theory that has none, where the kernel
  confirms the checks their proofs read: the registry is the default attacker followed by its
  rules, normal construction's check of it, the carrier keeps argument-wise roots (`split`'s
  proof), its rules that read `KD` are ones the elimination covers, it has no commutative symbol
  (`{registry}DeductionOrder`, `DeductionOrder.Requirements.ofEmpty`), and fresh names' construction
  check with the carrier's construction laws (`{registry}FreshConstruction`, `laws`).  Where the
  kernel confirms that every deconstruction rule concludes an open subterm of what it reads
  (`chainSubtermsB`), the requirements carry the table of heads that opens every position, for
  the impossible-chain closer (`DeductionOrder.Requirements.withChains`, `ChainHeads.ofSubterms`).
* **Over multiset union, the one exception**: one element out and union elements
  (`{registry}UnionElements`, from `union?`), Tamarin's chain step at a union and its condition on
  the `KU` of a union, on pairing and the merges (`Builtin.unionCriteria`; the requirements include
  the check that only `coerce` and the union deconstruction read `KD` of a union, and
  the construction rule at the union), with fresh names on top where the model passes their
  requirements
  with the check reading the union element by element (`{registry}FreshNames`,
  `FreshNames.Requirements.ofUnion`, the union's law `{registry}UnionGate` and `unionLaws`).
  Deconstruction before construction is not proved under a union, so such a model does not get
  the built-in criteria; the frontend says so in an info.  With `tamalean.criteriaInfo` it names
  the rules that keep such a model from fresh names.

A model that fails a requirement of its criteria gets an error naming the requirement and the
rules that fail it, and is declared without criteria: `certify` refuses its lemmas, and
`certify_all_traces` proves them over every trace.

Every model registers the checker's evidence for its criteria and the evidence's certificate
(`ReductionEvidenceSound`); the merges' part, that two slots log one `KU` or conclude one `KD`,
holds of every registry of the default attacker's shape, in a named theorem
(`{registry}_mergeFacts`, `MergeFacts.ofSplit`).  For a model over a union, eager splitting of a
pair and of a union reads `{registry}_splitFacts` (`Builtin.unionEvidence`).

The facts about the registry's rules are not the criteria's: `emitRegistryFacts` registers them,
the registry's shape (`{registry}_split`) among them, which the requirements here read; `roots` is
the proof of the carrier's law that keeps argument-wise roots. -/
def emitRedundancyCriteria (registry : String) (roots : String)
    (normal? : Option (String × String × String) := none)
    (union? : Option (String × String) := none)
    (deduction? : String → String → String → String →
      CommandElabM (Except String (String × String × String)) :=
        fun _ _ _ _ => pure (.error "normal deduction's requirements: its theory has none"))
    (laws : String := structuralLaws) (ground : Bool := false) :
    CommandElabM Bool := do
  let head := s!"{registry}PairingHead"
  emitCmd (pairingHeadCmd registry)
  let split := s!"⟨_, _, _, {registry}_split⟩"
  -- Each requirement is tried once its carrier's law elaborates: a model over an equational
  -- builtin fails the law at once, and does not wait for the kernel's check of its rules.
  let lawThen (law : String) (ty : String) (cmd : String) : CommandElabM Bool := do
    if ← tryEmitCmd s!"example : ({registry}).theory.{ty} :=\n  {law}" then tryEmitCmd cmd
    else pure false
  let freshName := s!"{registry}FreshNames"
  let fresh ← lawThen laws "ConstructionLaws"
    (s!"def {freshName} : Tamalean.Metatheory.FreshNames.Requirements {registry} :=\n" ++
      s!"  .ofCheck (by decide +kernel) ({laws})")
  let orderName := s!"{registry}DeconstructionFirst"
  let order ← lawThen roots "KeepsArgwiseRoots"
    (s!"def {orderName} : Tamalean.Metatheory.DeconstructionFirst.Requirements {registry} :=\n" ++
      s!"  ⟨by decide +kernel, {roots}⟩")
  let normalName := s!"{registry}NormalConstruction"
  let normal ← match normal? with
    | some proofs => emitNormalConstruction registry proofs
    | none => pure false
  let merges := s!"{registry}_mergeFacts"
  emitCmd s!"theorem {merges} : Tamalean.Metatheory.MergeFacts {registry} := .ofSplit {registry}_split"
  let facts := s!"{registry}_splitFacts"
  -- Elaborated synchronously, so that a failed `decide` is caught here rather than reported later.
  -- A model with normal construction fails it (its theory cancels), and does not try.
  let splits ← if normal then pure false else tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"theorem {facts} : Tamalean.Metatheory.SplitFacts {registry} :=\n" ++
    s!"  ⟨⟨_, _, _, _, {registry}_split⟩, by decide +kernel,\n" ++
    s!"    {roots}⟩")
  -- One element out and union elements sit on pairing and the merges alone, which is what a model
  -- over a union has.
  let unionName := s!"{registry}UnionElements"
  let union ← match union? with
    | some (u, carrier) =>
        if splits && !fresh && !order then
          tryEmitCmd (s!"set_option Elab.async false in\n" ++
            s!"theorem {unionName} :\n" ++
            s!"    Tamalean.Metatheory.UnionElements.Requirements {registry} [{head}] {u} :=\n" ++
            s!"  ⟨{facts}, by decide, by decide, by decide +kernel, by decide +kernel, " ++
            s!"by decide,\n    {carrier}, by decide +kernel, by decide +kernel⟩")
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
              s!"def {freshName} : Tamalean.Metatheory.FreshNames.Requirements {registry} :=\n" ++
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
        s!"theorem {commName} : Tamalean.Metatheory.CommutativeDeconstruction.Requirements {registry} :=\n" ++
        "  ⟨by decide +kernel⟩")
    else pure false
  -- Without theory symbols, the built-in criteria with the theory that has none: the checks
  -- their proofs read, which the kernel decides here, once the carrier's roots law elaborates,
  -- and fresh names' construction check, once the carrier's construction laws elaborate.
  let requirementsName := s!"{registry}DeductionOrder"
  let constructName := s!"{registry}FreshConstruction"
  -- With the table that opens every position and its chain law where the kernel confirms that
  -- every deconstruction rule concludes an open subterm (`chainSubtermsB`), for the
  -- impossible-chain closer; without, where it does not.
  let emptyCmd (chains : Bool) : String :=
    s!"set_option Elab.async false in\n" ++
      s!"def {requirementsName} : Tamalean.Metatheory.DeductionOrder.Requirements {registry} [{head}] :=\n" ++
      s!"  (Tamalean.Metatheory.DeductionOrder.Requirements.ofEmpty _ {split}\n" ++
      s!"    (by decide +kernel) ({roots}) (by decide +kernel) " ++
      s!"(by decide +kernel))" ++
      (if chains then "\n    |>.withChains (.ofSubterms (by decide +kernel))" else "")
  let builtin ← if !normal && union?.isNone then
      let reqs ← do
        if ← lawThen roots "KeepsArgwiseRoots" (emptyCmd true) then pure true
        else lawThen roots "KeepsArgwiseRoots" (emptyCmd false)
      if reqs then
        lawThen laws "ConstructionLaws" (s!"set_option Elab.async false in\n" ++
          s!"def {constructName} : Tamalean.Metatheory.FreshNames.Construction {registry} :=\n" ++
          s!"  .ofCheck (by decide +kernel) ({laws})")
      else pure false
    else pure false
  -- The model's criteria, their evidence and its certificate: the built-in criteria, or, for a
  -- model over multiset union, the one exception, one element out and union elements; or why the
  -- model gets none.
  let chosen : Except String (String × String × String) ← do
    if union?.isSome then
      if union then
        logInfo m!"tamarin_theory: `{registry}` is over multiset union: its redundancy criteria \
          are one element out and union elements{if unionFresh then " with fresh names" else ""}, \
          pairing and the merges, not the built-in ones, until deconstruction before construction \
          is proved under a union"
        pure (.ok (s!"Tamalean.Metatheory.Builtin.unionCriteria {unionArgs}{unionFreshOpt}",
          s!"Tamalean.Metatheory.Builtin.unionEvidence {unionArgs} {merges}{unionFreshOpt}",
          s!"Tamalean.Metatheory.Builtin.unionEvidence_sound {unionArgs} {merges}{unionFreshOpt}"))
      else pure (.error "the requirements of one element out and union elements, which the \
        frontend could not prove")
    else if normal?.isSome then
      if !normal then
        pure (.error "normal construction's requirements, which the frontend could not prove")
      else if !comm then
        pure (.error "the commutative criterion's requirements: a symbol the carrier records as \
          commutative is no constructor with two arguments and its deconstruction rule at the \
          first")
      -- normal deduction sits right after normal construction, under pairing, the merges and
      -- the commutative criterion, with deconstruction before construction and fresh names on
      -- top: the hook's criteria
      else deduction? head merges normalName commName
    else if builtin then
      let args := s!"{registry} [{head}] {requirementsName} (.ofConstruction {constructName})"
      let eargs := s!"{registry} [{head}] {merges} {requirementsName} (.ofConstruction {constructName})"
      pure (.ok (s!"Tamalean.Metatheory.Builtin.criteria {args}",
        s!"Tamalean.Metatheory.Builtin.evidence {eargs}",
        s!"Tamalean.Metatheory.Builtin.evidence_sound {eargs}"))
    else pure (.error (← builtinWhy registry roots laws))
  match chosen with
  | .error why =>
      logError m!"tamarin_theory: the built-in redundancy criteria do not apply to `{registry}`: \
        {why}.  Every model gets the one set of built-in criteria, so this one is declared \
        without criteria: `certify` refuses its lemmas, and `certify_all_traces` proves them \
        over every trace."
      return false
  | .ok (criteria, evidence, sound) =>
      emitCmd (s!"instance : Tamalean.Metatheory.HasRedundancyCriteria {registry} where\n" ++
        s!"  criteria := {criteria}")
      emitCmd ("instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidence " ++
        s!"(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := {registry})) :=\n  " ++
          evidence)
      emitCmd ("instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound " ++
        s!"(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := {registry})) :=\n  " ++
          sound)
      return true

/-- **Why a model gets no redundancy criteria by design**, where its theory has no criteria package
of its own (`withoutPackage`) and its table's slices give none (`emitTheoryParts`): an info rather
than an error, since the model's lemmas are proved over every trace. -/
def noCriteriaWhy (registry : String) (theory : Option String) : Option String :=
  if withoutPackage theory then
    let supplied := if suppliedTheory? theory then ", a theory the model supplies," else ""
    some s!"tamarin_theory: `{registry}` is over `{theory.getD ""}`{supplied} whose table's \
      slices give the model no redundancy criteria: it is declared without criteria, so `certify` \
      refuses its all-traces lemmas, and `certify_all_traces` proves them over every trace, with \
      the sources of the exposure analysis."
  else none

/-- What the kernel's checks prove of a theory of a table, as the frontend reads it off the table's
parts (`SymbolNormalizer.TablePart`): the check's name and its symbols, `none` where its entries
are no primitives of it. -/
abbrev PartKind := Option (String × List String)

/-- The symbols `names` as a selector the generated code reads. -/
def symbolsSel (names : List String) : String :=
  s!"(fun f : protocolSig.FunSym => ([{", ".intercalate (names.map (s!"Fun.{ctorId ·}"))}] : \
    List protocolSig.FunSym).contains f)"

/-- The parts `src` in words, which the frontend reads back (`readPart`): each part's symbols, `|`,
then its check's name and symbols. -/
def partsWords (src : String) : String :=
  let n := "protocolSig.funName"
  s!"({src}).map fun p => \" \".intercalate (p.syms.map {n}) ++ \"|\" ++ \" \".intercalate \
    (match p.kind with | none => [\"none\"] | some .nonCancelling => [\"nonCancelling\"] \
    | some (.cancelling op u) => [\"cancelling\", {n} op, {n} u] \
    | some (.group op i u) => [\"group\", {n} op, {n} i, {n} u] \
    | some (.extracting d) => [\"extracting\", {n} d] | some .exempt => [\"exempt\"])"

/-- A part, read back from its words (`partsWords`). -/
def readPart (words : String) : List String × PartKind :=
  let (syms, kind) := match words.splitOn "|" with
    | [s, k] => (s, k)
    | _ => (words, "none")
  let names := (syms.splitOn " ").filter (!·.isEmpty)
  match (kind.splitOn " ").filter (!·.isEmpty) with
  | k :: args => (names, if k == "none" then none else some (k, args))
  | [] => (names, none)

/-- A part as a literal the generated code reads. -/
def partSrc (names : List String) (kind : PartKind) : String :=
  let kind := match kind with
    | none => "none"
    | some (k, args) => s!"some (.{k}{String.join (args.map (s!" Fun.{ctorId ·}"))})"
  s!"⟨[{", ".intercalate (names.map (s!"Fun.{ctorId ·}"))}], {kind}⟩"

/-- Whether the kernel reduces the generated `Bool` `src` to `true`. -/
def kernelCheck (src : String) : CommandElabM Bool := do
  try liftTermElabM do Term.withoutErrToSorry do
      return (← kernelBool? (← elabGenerated src)) == some true
  catch _ => return false

/-- **A table that is one theory with a group whose atoms merge**: its rule at `d` extracts over
the group (`over`, with the symbols `[d, op, i, u, C, h, hi, e]` of `SymbolNormalizer.overShape`,
`C`'s arity `n` and position `j`, and the other symbols, which cancel at most to an argument), or
no rule is over it (`merged`, with the symbols `[op, i, u, C, h, hi, e]` of
`SymbolNormalizer.mergedShape`). -/
inductive MergedKind where
  | over (syms : List String) (n j : Nat) (rest : List String)
  | merged (syms : List String) (n j : Nat) (rest : List String)

/-- The symbols the table's `shape` proposes (`SymbolNormalizer.overShape`, `SymbolNormalizer.mergedShape`),
with `C`'s arity and position. -/
def evalShape (table shape : String) : CommandElabM (Option (List String × Nat × Nat)) := do
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let l ← try liftTermElabM do Term.withoutErrToSorry do evalStrings (← elabGenerated
      s!"(({ps}.{shape} {table}).map fun (l, n, j) => \
        l.map protocolSig.funName ++ [toString n, toString j]).getD []")
    catch _ => return none
  match l.reverse with
  | j :: n :: syms => return (do pure (syms.reverse, ← n.toNat?, ← j.toNat?))
  | _ => return none

/-- The kernel's checks of a group at `op`, `i`, `u` whose atoms `C` merge over the group at `h`,
`hi`, `e` (`mergedAtB`), with the other symbols `rest` a part that cancels at most to an
argument. -/
def mergedChecks (table : String) (op i u C h hi e : String) (n j : Nat) (rest : List String) :
    List String :=
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let f (s : String) := s!"Fun.{ctorId s}"
  let sel := symbolsSel rest
  [s!"{ps}.mergedAtB {table} {f op} {f i} {f u} {f C} {n} {j} {f h} {f hi} {f e}",
    s!"{ps}.partOkB {table} {sel} && {ps}.nonCancellingB ({ps}.restrict {table} {sel})"]

/-- **A theory of the table `table` at the symbols `names` whose rule extracts over a group whose
atoms merge**: `SymbolNormalizer.overShape` proposes the symbols, and the kernel decides `mergedChecks`
and the rule (`overAtB`). -/
def overKind (table : String) (names : List String) : CommandElabM (Option MergedKind) := do
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let some ([d, op, i, u, C, h, hi, e], n, j) ← evalShape table "overShape" | return none
  let syms := [d, op, i, u, C, h, hi, e]
  unless syms.all names.contains do return none
  let rest := names.filter (!syms.contains ·)
  let f (s : String) := s!"Fun.{ctorId s}"
  let checks := mergedChecks table op i u C h hi e n j rest ++ [
    s!"match {table}.lookup {f d} with\n" ++
      "  | some (.root (.rules [(.func _ (.func _ ps :: qs), .metaVar x),\n" ++
      "      (.func _ (_ :: qs'), _)])) =>\n" ++
      s!"    {ps}.overAtB {table} {f d} {f C} {f u} {f e} ps qs qs' x {f op} {f i} {n} {j} {f h} \
        {f hi}\n  | _ => false"]
  for c in checks do
    unless ← kernelCheck c do return none
  return some (.over syms n j rest)

/-- **A theory of the table `table` at the symbols `names` with a group whose atoms merge and no
rule over it**: `SymbolNormalizer.mergedShape` proposes the symbols, and the kernel decides
`mergedChecks`. -/
def mergedKind (table : String) (names : List String) : CommandElabM (Option MergedKind) := do
  let some ([op, i, u, C, h, hi, e], n, j) ← evalShape table "mergedShape" | return none
  let syms := [op, i, u, C, h, hi, e]
  unless syms.all names.contains do return none
  let rest := names.filter (!syms.contains ·)
  for c in mergedChecks table op i u C h hi e n j rest do
    unless ← kernelCheck c do return none
  return some (.merged syms n j rest)

/-- **Why a theory of the table `table` at the symbols `names` passes no check**: its entries that
are no primitive of it, or else those that cancel beyond an argument. -/
def partWhy (table : String) (names : List String) : CommandElabM String := do
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let part := s!"({ps}.restrict {table} {symbolsSel names})"
  let failing (test : String) : CommandElabM (List String) := do
    try liftTermElabM do Term.withoutErrToSorry do evalStrings (← elabGenerated
        s!"({part}.entries.filter fun e => !{test} {part} e.1 e.2).map (protocolSig.funName ·.1)")
    catch _ => pure []
  let quoted (fs : List String) := ", ".intercalate (fs.map fun f => s!"`{f}`")
  let unknown ← failing s!"{ps}.recognizedB"
  unless unknown.isEmpty do
    return s!"its entries at {quoted unknown} are no primitive of it the kernel's check recognizes"
  let cancelling ← failing s!"{ps}.entryOkB"
  return s!"its entries at {quoted cancelling} cancel beyond an argument, it is not xor's \
    cancelling entry nor a group without a merge, and none of its rules extracts an argument"

/-- **The slices of a group whose atoms merge**, with the prefix `pre`: the group below
(`Group.PlainLocal`), the other symbols `rest`, which cancel at most to an argument
(`NonCancelling.slice`), if any, and the merged group (`Group.MergedLocal`), each fact decided by
the kernel; `{pre}Below` unites the first two, `{pre}Base` all three. -/
def mergedCmds (registry pre : String) (layer carrier split heads T : String)
    (op i u C h hi e : String) (n j : Nat) (rest : List String) : Array String :=
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let thy := "Tamalean.Metatheory.Theories"
  let f (s : String) := s!"Fun.{ctorId s}"
  let keys := s!"(Tamalean.Engine.SymbolNormalizer.inLayer ({ps}.restrict {T} {pre}Keys))"
  let slice := s!"Tamalean.Metatheory.Slice {registry} {heads}"
  let disj := s!"({ps}.disjoint_of_check (by decide +kernel))"
  let cipher := s!"({pre}CipherFacts.slice {heads})"
  let low := #[
    s!"theorem {pre}LowFacts : {thy}.Group.PlainLocal {registry} {f h} {f hi} {f e} :=\n" ++
      s!"  {thy}.Group.PlainLocal.ofCheck\n" ++
      s!"    ({theoryClass}.groupCarrier theorySymbols {layer} _ (op := {f h}) (i := {f hi}) \
        (u := {f e})\n      (by decide +kernel))\n" ++
      s!"    (by decide +kernel) {split} (by decide) (by decide) (by decide)"]
  let keysOff := #[
    s!"theorem {pre}KeysOff : ({registry}).theory.OffLayerArgument {keys} :=\n" ++
      s!"  {carrier}.partOffLayer {pre}Keys (by decide +kernel) (by decide +kernel)"]
  let cipherFacts := #[
    s!"theorem {pre}CipherFacts :\n" ++
      s!"    {thy}.Group.MergedLocal {registry} {f op} {f i} {f u} {f C} {n} {j} {f h} {f hi} \
        {f e} :=\n" ++
      s!"  .ofCheck ({theoryClass}.mergedCarrier theorySymbols {layer} _\n" ++
      "    (by decide +kernel))\n" ++
      s!"    (by decide +kernel) {split} (by decide) (by decide) (by decide) (by decide)\n" ++
      "    (by decide) (by decide) (by decide)",
    s!"def {pre}Low : {slice} := {thy}.Group.slice {pre}LowFacts {heads}"]
  let base := #[s!"def {pre}Base : {slice} := {pre}Below.union {cipher} {disj}"]
  if rest.isEmpty then
    low ++ cipherFacts ++ #[s!"def {pre}Below : {slice} := {pre}Low"] ++ base
  else
    #[s!"abbrev {pre}Keys : protocolSig.FunSym → Bool :=\n  {symbolsSel rest}"] ++ low ++ keysOff ++
      cipherFacts ++ #[
      s!"def {pre}KeysSlice : {slice} :=\n" ++
        s!"  {thy}.NonCancelling.slice {keys} (by decide +kernel) {split} {pre}KeysOff {heads}",
      s!"def {pre}Below : {slice} := {pre}Low.union {pre}KeysSlice {disj}"] ++ base

/-- **The slices below a rule that extracts over a group whose atoms merge**, as `Slice.over`
takes them, for the part `k`: `mergedCmds`, with their closures on any run (`Slice.unionRun`) and
the rule's laws over them (`NormalizedEquationalTheory.overLaws`). -/
def overCmds (registry : String) (k : Nat) (T layer carrier split heads : String)
    (d op i u C h hi e : String) (n j : Nat) (rest : List String) : Array String :=
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let thy := "Tamalean.Metatheory.Theories"
  let f (s : String) := s!"Fun.{ctorId s}"
  let pre := s!"{registry}Over{k}"
  let keys := s!"(Tamalean.Engine.SymbolNormalizer.inLayer ({ps}.restrict {T} {pre}Keys))"
  let disj := s!"({ps}.disjoint_of_check (by decide +kernel))"
  let cipher := s!"({pre}CipherFacts.slice {heads})"
  let belowRun := if rest.isEmpty then s!"({pre}LowFacts.runClosure {heads})" else
    s!"({pre}Low.unionRun {pre}KeysSlice {disj} ({pre}LowFacts.runClosure {heads})\n" ++
      s!"      ({thy}.NonCancelling.checkedRunClosure {keys} (by decide +kernel) {split} \
        {pre}KeysOff\n        {heads}))"
  mergedCmds registry pre layer carrier split heads T op i u C h hi e n j rest ++ #[
    s!"def {pre}Run : Tamalean.Metatheory.RunClosure {registry} {pre}Base.tests {heads} :=\n" ++
      s!"  {pre}Below.unionRun {cipher} {disj}\n" ++
      s!"    {belowRun}\n" ++
      s!"    ({pre}CipherFacts.runClosure {heads})",
    s!"def {pre}Laws : {thy}.Extracting.OverLaws ({registry}).theory {pre}Base.tests {f d} :=\n" ++
      s!"  {theoryClass}.overLaws theorySymbols {layer} _ (op := {f op}) (i := {f i}) \
        (u := {f u})\n" ++
      s!"    (C := {f C}) (n := {n}) (j := {j}) (h := {f h}) (hi := {f hi}) (e := {f e}) \
        (Bp := {pre}Below.tests)\n" ++
      s!"    (by decide +kernel) rfl (by decide +kernel) {pre}Below.onLayer (by decide +kernel)"]

/-- **The built-in criteria over a theory with no package (`over`) whose normalizer is a table's**,
from its table's theories' slices (`Slice.union`).  The parts are the base theory `base`'s, proved
once with the theory (`TableParts`) and cited (`TableParts.okOf`), where it has them, and else the
table's (`SymbolNormalizer.parts`), which the kernel checks for the model.  Each part gets the
slice of the check it passes, with its layer-atom law from the part's (`TableCarrier.partLayer`);
the exempt parts get the exempt slice, and the model the criteria up to the commutative criterion,
with an info that names them and says why; so does a table that is one theory whose entries are no
primitives of it, with the table's law (`NormalizedEquationalTheory.tableLayer`), unless it has a
group whose atoms merge: then that group's slices (`mergedCmds`), with the rule over them where one
extracts over the group (`overCmds`, `Slice.over`).  Where a declaration fails, nothing is
declared: `.error` with the group's symbols if the table has such a group (with them as `failed`,
the group is skipped and the info names it), else `.ok none`; `.ok (some false)` where a theory
of several has entries that are no primitives of it, with an info that says why. -/
def emitTheoryPartsWith (registry : String) (ground : Bool) (over : String) (base : Option String)
    (failed : Option (List String)) : CommandElabM (Except (List String) (Option Bool)) := do
  let ps := "Tamalean.Metatheory.Theories.SymbolNormalizer"
  let tp := "Tamalean.Metatheory.Theories.TableParts"
  let table := s!"({theoryClass}.table theorySymbols)"
  let T := s!"{registry}Table"
  let saved ← get
  -- the base theory's parts, proved once, renamed into the model's symbols
  let embedding := s!"{registry}Embedding"
  let cited ← match base with
    | some c =>
        if ← tryEmitCmd s!"example := {tp}.parts (T := {c})" then
          tryEmitCmd s!"def {embedding} := {modelInterp}.map (T := {c}) (by simp [theories])"
        else pure false
    | none => pure false
  let c := base.getD ""
  let src := if cited then s!"({tp}.parts (T := {c})).map ({ps}.TablePart.rename {embedding}.fn)"
    else s!"{ps}.parts {table}"
  let parts ← try liftTermElabM do Term.withoutErrToSorry do
      return (← evalStrings (← elabGenerated (partsWords src))).map readPart
    catch _ => set saved; return .ok none
  let said := if cited then s!", as `{c}`'s table parts say (`TableParts`)" else ""
  let quote (names : List String) := ", ".intercalate (names.map fun f => s!"`{f}`")
  -- a table that is one theory whose entries are no primitives of it: exempt, by its own law
  let whole := match parts with
    | [(_, none)] => true
    | _ => false
  -- such a table with a group whose atoms merge: that group's slices, with the rule over them
  -- where one extracts over the group
  let merged ← match failed, whole, parts with
    | none, true, [(names, _)] => do
        if let some k ← overKind table names then pure (some k) else mergedKind table names
    | _, _, _ => pure none
  unless whole do
    if let some (names, _) := parts.find? (·.2.isNone) then
      let why ← partWhy table names
      set saved
      logInfo m!"tamarin_theory: `{registry}` is over {over} whose theory at {quote names} has no \
        slice{said}: {why}.  The model is declared without criteria, so `certify` refuses its \
        all-traces lemmas, and `certify_all_traces` proves them over every trace."
      return .ok (some false)
  let isExempt (kind : PartKind) := whole || kind == some ("exempt", [])
  let mut whys : Array (String × String) := #[]
  for (names, kind) in parts do
    if isExempt kind && merged.isNone then
      let why ← partWhy table names
      let why := match failed with
        | some syms => s!"{why}; its group whose atoms merge, at {quote syms}, passes the \
            kernel's checks of its entries, and a declaration of its slices fails"
        | none => why
      whys := whys.push (quote names, why)
  let layer := layerRules ground
  let carrier := s!"({theoryClass}.tableCarrier theorySymbols {layer} _)"
  -- the layer test as the engine's closure, which the search runs natively
  let layerTest := "Tamalean.Engine.SymbolNormalizer.inLayer"
  let heads := s!"[{registry}PairingHead]"
  let split := s!"⟨_, _, _, {registry}_split⟩"
  -- with ground equations, a ground rule's head is not argument-wise
  let roots := if ground then
      s!"(Tamalean.Engine.RTheory.withDestructors_offLayerRoots ({theoryClass}.rtheory \
        theorySymbols) equationRules _ _ _ (by decide +kernel))"
    else "(Tamalean.Engine.GTheory.offLayerRoots_of_argwise _ _ (by decide +kernel))"
  let commName := s!"{registry}Commutative"
  let mut cmds : Array String := #[
    s!"abbrev {T} : Tamalean.Engine.SymbolNormalizer protocolSig.toGTermSignature :=\n" ++
      s!"  {theoryClass}.table theorySymbols",
    pairingHeadCmd registry,
    s!"theorem {commName} : Tamalean.Metatheory.CommutativeDeconstruction.Requirements \
      {registry} :=\n  ⟨by decide +kernel⟩"]
  -- the parts as literals, with their checks: cited where the theory has them, else decided
  let indices := List.range parts.length
  unless whole do
    let ty := s!"{ps}.TablePart protocolSig.toGTermSignature"
    cmds := cmds ++ (parts.zip indices).toArray.map fun ((names, kind), k) =>
      s!"def {registry}TablePart{k} : {ty} :=\n  {partSrc names kind}"
    let ok := if cited then s!"{tp}.okOf (T := {c}) {embedding} (by kernel_rfl) (by kernel_rfl)"
      else "by decide +kernel"
    cmds := cmds ++ #[
      s!"abbrev {registry}TableParts : List ({ty}) :=\n  \
        [{", ".intercalate (indices.map (s!"{registry}TablePart{·}"))}]",
      s!"theorem {registry}TablePartsOk : ∀ p ∈ {registry}TableParts, p.okB {T} = true :=\n  {ok}"]
    cmds := cmds ++ indices.toArray.map fun k =>
      let mem := (List.range k).foldl (init := "(List.Mem.head _)") fun acc _ =>
        s!"(List.Mem.tail _ {acc})"
      s!"theorem {registry}TablePartOk{k} : {registry}TablePart{k}.okB {T} = true :=\n  \
        {registry}TablePartsOk _ {mem}"
  for ((names, kind), k) in parts.zip indices do
    let sel := s!"{registry}Part{k}"
    let part := s!"({layerTest} ({ps}.restrict {T} {sel}))"
    let okK := s!"{registry}TablePartOk{k}"
    let partOk := s!"({ps}.TablePart.partOk {okK} rfl)"
    let law := if whole then s!"{theoryClass}.tableLayer theorySymbols {layer} _"
      else s!"{carrier}.partLayer {sel} {partOk}"
    let fn (f : String) := s!"Fun.{ctorId f}"
    if let some (.over [d, op, i, u, C, h, hi, e] n j rest) := merged then
      cmds := cmds ++ overCmds registry k T layer carrier split heads d op i u C h hi e n j rest
    if let some (.merged [op, i, u, C, h, hi, e] n j rest) := merged then
      cmds := cmds ++ mergedCmds registry s!"{registry}Merged{k}" layer carrier split heads T op i u
        C h hi e n j rest
    let slice := match merged with
      | some (.over ..) =>
          s!"{registry}Over{k}Base.over {registry}Over{k}Run ({registry}Over{k}Base.order.get rfl)\n" ++
            s!"    {registry}Over{k}Laws (by decide) (by decide +kernel) {split} {roots}"
      | some (.merged ..) => s!"{registry}Merged{k}Base"
      | none => match kind, whole with
        | some ("nonCancelling", []), false =>
            s!"Tamalean.Metatheory.Theories.NonCancelling.slice {part} (by decide +kernel) {split}\n" ++
              s!"    ({carrier}.partOffLayer {sel} {partOk} ({ps}.TablePart.nonCancelling {okK} \
                rfl)) {heads}"
        | some ("cancelling", [op, u]), false =>
            "Tamalean.Metatheory.Theories.Xor.slice " ++
              "(Tamalean.Metatheory.Theories.Xor.PatternLocal.ofCheck\n" ++
              s!"    (registry := {registry}) (inJ := {layerTest} {T})\n" ++
              s!"    ({theoryClass}.cancelCarrier theorySymbols {layer} _ \
                (op := {fn op}) (u := {fn u}) ({ps}.TablePart.cancelAt {okK} rfl))\n" ++
              s!"    (by decide +kernel) {split} (by decide) (by decide) {roots}\n" ++
              s!"    (by decide +kernel) (by decide +kernel)) {heads}"
        | some ("group", [op, i, u]), false =>
            "Tamalean.Metatheory.Theories.Group.slice " ++
              s!"(Tamalean.Metatheory.Theories.Group.PlainLocal.ofCheck (registry := {registry})\n" ++
              s!"    ({theoryClass}.groupCarrier theorySymbols {layer} _ \
                (op := {fn op}) (i := {fn i}) (u := {fn u}) ({ps}.TablePart.groupAt {okK} rfl))\n" ++
              s!"    (by decide +kernel) {split} (by decide) (by decide) (by decide)) {heads}"
        | some ("extracting", [d]), false =>
            s!"Tamalean.Metatheory.Theories.Extracting.slice (registry := {registry})\n" ++
              s!"    ({carrier}.partExtracting {sel} {partOk} {fn d} \
                ({ps}.TablePart.extracting {okK} rfl))\n" ++
              s!"    (by decide) (by decide +kernel) {split} (inJ := {layerTest} {T})\n" ++
              s!"    (fun _ h => {ps}.layer_restrict h) {roots} {heads}"
        | _, _ =>
            s!"Tamalean.Metatheory.Theories.Exempt.slice (registry := {registry})\n" ++
              s!"    (inE := {if whole then s!"{layerTest} {T}" else part}) (by decide +kernel) \
                {split} {commName}\n" ++
              s!"    ({ps}.layerAtomsLaw_of_check ({law}) (by decide +kernel)) {heads}"
    let selSrc := if whole then symbolsSel names else s!"{registry}TablePart{k}.sel"
    cmds := cmds ++ #[
      s!"abbrev {sel} : protocolSig.FunSym → Bool :=\n  {selSrc}",
      s!"def {registry}Slice{k} : Tamalean.Metatheory.Slice {registry} {heads} :=\n  {slice}",
      s!"theorem {registry}Layer{k} :\n" ++
        s!"    ({registry}).theory.LayerAtomsLaw {registry}Slice{k}.tests.inT :=\n" ++
        s!"  {ps}.layerAtomsLaw_of_check ({law})\n" ++
        "    (by decide +kernel)"]
  let slices := indices.tail.foldl (init := s!"{registry}Slice0") fun acc k =>
    s!"({acc}).union {registry}Slice{k} ({ps}.disjoint_of_check (by decide +kernel))"
  let layers := indices.tail.foldl (init := s!"{registry}Layer0") fun acc k =>
    s!"({acc}).union {registry}Layer{k}"
  let name := s!"{registry}Slices"
  let laws := s!"{registry}ConstructionLaws"
  let merges := s!"{registry}_mergeFacts"
  let args := s!"{registry}Facts ({name}.order.get rfl) (by decide +kernel)\n" ++
    s!"    (.ofCheck (by decide +kernel) {laws})"
  let criteria := "(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := " ++
    s!"{registry}))"
  cmds := cmds ++ #[
    s!"def {name} : Tamalean.Metatheory.Slice {registry} {heads} :=\n  {slices}",
    s!"theorem {registry}Facts : Tamalean.Metatheory.Slice.Facts {registry} \
        {name}.tests.inT where\n" ++
      s!"  split := {split}\n  ok := by decide +kernel\n  layer := {layers}\n" ++
      s!"  roots := {roots}\n  readers := by decide +kernel\n  commutative := {commName}",
    s!"theorem {merges} : Tamalean.Metatheory.MergeFacts {registry} := .ofSplit {registry}_split"]
  -- with an exempt theory, no order closure: the criteria up to the commutative criterion
  let instances (crit ev sound : String) : Array String := #[
    s!"instance : Tamalean.Metatheory.HasRedundancyCriteria {registry} where\n  criteria := {crit}",
    s!"instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidence {criteria} :=\n  {ev}",
    s!"instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound {criteria} :=\n" ++
      s!"  {sound}"]
  if !whys.isEmpty then
    cmds := cmds ++ instances s!"{name}.deductionCriteria {registry}Facts"
      s!"{name}.deductionEvidence {registry}Facts {merges}"
      s!"{name}.deductionEvidence_sound {registry}Facts {merges}"
  else
    -- every entry keeps every closed property: the theory's fact where it has it, else decided
    let keepsCited ← if cited then
        try liftTermElabM do Term.withoutErrToSorry do
          return (← evalStrings (← elabGenerated
            s!"if {tp}.keeps (T := {c}) then [\"true\"] else []")) == ["true"]
        catch _ => pure false
      else pure false
    let keeps := if keepsCited then s!"{tp}.keepsOf (T := {c}) {embedding} (by kernel_rfl) rfl"
      else "by decide +kernel"
    cmds := cmds ++ #[
      s!"theorem {registry}Keeps : {ps}.keepsB {T} = true :=\n  {keeps}",
      s!"theorem {laws} : ({registry}).theory.ConstructionLaws :=\n" ++
      s!"  {theoryClass}.constructionLaws theorySymbols {layer} _ {registry}Keeps\n" ++
      "    (by decide +kernel) (by decide)"] ++
      instances s!"{name}.criteria {args}" s!"{name}.evidence {args} {merges}"
        s!"{name}.evidence_sound {args} {merges}"
  for src in cmds do
    unless ← tryEmitCmd ("set_option Elab.async false in\n" ++ src) do
      set saved
      return match merged with
        | some (.over syms ..) | some (.merged syms ..) => .error syms
        | none => .ok none
  let kept := if parts.length > 1 then "; the other theories keep their slices" else ""
  for (quoted, why) in whys do
    logInfo m!"tamarin_theory: `{registry}` is over {over} whose theory at \
      {quoted} passes none of the kernel's checks (non-cancelling, cancelling, group, \
      extracting){said}: {why}.  It gets the exempt slice, with its layer-atom law alone and no \
      order closure, so the model's criteria stop at deconstruction at the first argument of a \
      commutative symbol (`Slice.deductionCriteria`){kept}."
  return .ok (some true)

/-- **The built-in criteria over a theory with no package whose normalizer is a table's**
(`emitTheoryPartsWith`): where a declaration of a group whose atoms merge fails, the exempt slice,
as where the group fails its checks, with an info that says so. -/
def emitTheoryParts (registry : String) (ground : Bool) (over : String) (base : Option String) :
    CommandElabM (Option Bool) := do
  match ← emitTheoryPartsWith registry ground over base none with
  | .ok r => return r
  | .error syms =>
      match ← emitTheoryPartsWith registry ground over base (some syms) with
      | .ok r => return r
      | .error _ => return none

/-- **The built-in criteria over the module** (`DHModule.DeductionRequirements`): normal
construction from the module's layer-atom law, the requirements by the checks the kernel decides
here, the carrier's module and construction laws, and the check that the theory's symbols are the
module's (`DeductionRequirements.symbolsOkB`); the criteria are the generic ones from the module's
closures (`DeductionRequirements.criteriaOfCheck`).  Where a declaration fails, what it proves,
with nothing declared. -/
def emitModuleCriteria (registry : String) (ground : Bool) : CommandElabM (Option String) := do
  let base := s!"{theoryClass}.rtheory theorySymbols"
  let law := s!"{theoryClass}.layerAtomsClosed theorySymbols"
  let saved ← get
  let normal := s!"{registry}NormalConstruction"
  unless (← getEnv).contains ((← getCurrNamespace) ++ normal.toName) do
    unless ← emitNormalConstruction registry (normalProofsOf base law ground) do
      set saved
      return some "normal construction's requirements"
  let dm := "Tamalean.Metatheory.Theories.DHModule"
  let layer := layerRules ground
  let req := s!"{registry}ModuleRequirements"
  let carrier := s!"{registry}ModuleCarrier"
  let laws := s!"{registry}ConstructionLaws"
  let merges := s!"{registry}_mergeFacts"
  let args := s!"{carrier} [{registry}PairingHead] (by decide +kernel) {laws}"
  let criteria := "(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := " ++
    s!"{registry}))"
  let cmds := #[
    (pairingHeadCmd registry, "the pairing head's requirements"),
    (s!"theorem {merges} : Tamalean.Metatheory.MergeFacts {registry} := .ofSplit {registry}_split",
      "the merges' facts"),
    (s!"def {req} : {dm}.DeductionRequirements {registry} theorySymbols :=\n" ++
      s!"  ⟨{normal}, by decide +kernel, by decide +kernel, ⟨by decide +kernel⟩, by decide +kernel,\n" ++
      "    by decide +kernel⟩",
      "the checks of the criteria's requirements (`DHModule.DeductionRequirements`)"),
    (s!"theorem {carrier} : {dm}.FullCarrier ({registry}).theory theorySymbols :=\n" ++
      s!"  ⟨_, rfl, ({dm}.table_overAll theorySymbols).withDestructors _ _ _⟩",
      "that the carrier computes the module (`DHModule.FullCarrier`)"),
    (s!"theorem {laws} : ({registry}).theory.ConstructionLaws :=\n" ++
      s!"  {dm}.constructionLaws_withDestructors theorySymbols (by decide) {layer} _ (by decide)",
      "the carrier's construction laws"),
    (s!"instance : Tamalean.Metatheory.HasRedundancyCriteria {registry} where\n" ++
      s!"  criteria := {req}.criteriaOfCheck {args}",
      "that the theory's symbols are the module's (`DeductionRequirements.symbolsOkB`)"),
    (s!"instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidence {criteria} :=\n" ++
      s!"  {req}.evidenceOfCheck {args} {merges}", "the criteria's evidence"),
    (s!"instance : Tamalean.Metatheory.Refutation.Checker.ReductionEvidenceSound {criteria} :=\n" ++
      s!"  {req}.evidenceOfCheck_sound {args} {merges}", "the criteria's evidence")]
  for (src, what) in cmds do
    unless ← tryEmitCmd ("set_option Elab.async false in\n" ++ src) do
      set saved
      return some what
  return none

/-- **The model's redundancy criteria, or why it has none by design** (`noCriteriaWhy`, logged as
an info): `emitRedundancyCriteria`'s result, `false` for a model without criteria.  A model over
the module gets the module's own (`emitModuleCriteria`); one over a theory without a criteria
package of its own (`withoutPackage`: additively homomorphic encryption, a theory it supplies, or
the module where a check of its criteria fails, which an info says) gets them from its table's
theories' slices
(`emitTheoryParts`), the base theory `base`'s where it has them proved once. -/
def emitCriteriaOrWhy (registry : String) (theory base : Option String)
    (emit : CommandElabM Bool) (ground : Bool := false) : CommandElabM Bool := do
  if theory == some "diffie-hellman-additive" then
    let some what ← emitModuleCriteria registry ground | return true
    logInfo m!"tamarin_theory: `{registry}` is over `diffie-hellman-additive`, but the frontend \
      could not prove {what} for the module's own criteria (`emitModuleCriteria`).  It gets its \
      table's slices instead."
  if withoutPackage theory then
    let over := if suppliedTheory? theory then "a theory the model supplies"
      else s!"`{theory.getD ""}`"
    if let some ok ← emitTheoryParts registry ground over base then return ok
  if let some why := noCriteriaWhy registry theory then
    logInfo m!"{why}"
    return false
  emit

/-! ## The model's default sources -/

/-- **The facts about the registry's rules, proved once**: the registry is the default attacker
followed by the model's rules, each of protocol role and constructor-only (`{registry}_split`,
`KnowledgeInvariant.ProtocolSplit`), which the kernel confirms once, and every other fact about the
registry's rules that the proofs read follows from it by a lemma proved once for every such
registry, with no decision of its own:

* **the scope's facts** (`{registry}_facts`, `RegistryFacts.ofSplit`), what the completeness
  statements' scope asks of the registry (`ModelScope`), all from the split: that the side
  conditions of the model's rules are sort conditions on variables, as the frontend writes them
  (`~x` and `$x`), is part of the validity each rule passed where it was declared;
* **the registry's evidence** (`{registry}Evidence`, `RegistryEvidence.ofSplit`), the facts the
  checkers read, as literals: `true` for the five that every such registry has, and the kernel's
  value for the one about the rules that conclude `KD` (a destructor equation with a ground
  right-hand side gives a rule outside it), or the check itself where the kernel cannot evaluate
  it; so no reduction evaluates a check where a plan is checked, and both checkers, over every
  trace and over non-redundant traces, read the same facts.  It is the checks' own record
  (`{registry}Evidence_eq`, `RegistryEvidence.ofSplit_eq_ofChecks`), which the completeness
  statements read.

The merges' facts, the pairing head's requirements on the attacker's rules and the criteria's
requirements read the split too (`emitRedundancyCriteria`). -/
def emitRegistryFacts (registry ps thys : String) : CommandElabM Unit := do
  let split := s!"{registry}_split"
  emitCmd (s!"theorem {split} :\n" ++
    s!"    Tamalean.Engine.KnowledgeInvariant.ProtocolSplit {registry} axioms [{ps}] {thys}\n" ++
    s!"      (Tamalean.Metatheory.SplitAttacker.unionSymbols {modelImages}) :=\n" ++
    s!"  Tamalean.Metatheory.SplitAttacker.protocolSplit {modelImages} protocol_wf " ++
      "(by decide +kernel)")
  emitCmd (s!"theorem {registry}_facts : Tamalean.Metatheory.RegistryFacts {registry} :=\n" ++
    s!"  .ofSplit {split}")
  let kd? ← liftTermElabM do kernelBool? (← elabGenerated s!"{registry}.kdFromOutputsB")
  let (kd, hkd) := match kd? with
    | some b => (toString b, "(by decide +kernel)")
    | none => (s!"{registry}.kdFromOutputsB", "rfl")
  emitCmd (s!"instance {registry}Evidence : Tamalean.Engine.RegistryEvidence {registry} :=\n" ++
    s!"  Tamalean.Engine.RegistryEvidence.ofSplit {split} {kd} {hkd}")
  emitCmd (s!"theorem {registry}Evidence_eq :\n" ++
    s!"    {registry}Evidence = Tamalean.Engine.RegistryEvidence.ofChecks {registry} :=\n" ++
    s!"  Tamalean.Engine.RegistryEvidence.ofSplit_eq_ofChecks {split} _ _")

/-- The proof that the carrier of a model over Diffie-Hellman has the accessible-factor law
(`DHGroup.FactorCarrier`), which the requirements of normal deduction take: for the builtin's
rewrite theory with the model's equations, its ground ones among them for the registry of a
model that has some.  No other builtin has normal deduction. -/
def deductionCarrier (theory : Option String) : Option String :=
  match theory with
  | some "diffie-hellman" => some "Tamalean.Metatheory.Theories.DHGroup.FactorCarrier.withDestructors _ _ _ _"
  | _ => none

/-- The proof that the carrier of a model over Diffie-Hellman has the law of the DH table of
heads (`HeadTable.Law`), which the impossible-chain closer takes
(`DHGroup.DeductionRequirements.chainHeads`): for the builtin's rewrite theory with the model's
destructor equations, its ground equations among them (`DHGroup.headsLaw_withDestructors`). -/
def deductionHeadsLaw (_ground : Bool) : String :=
  "Tamalean.Metatheory.Theories.DHGroup.headsLaw_withDestructors _ _ _ _"

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) of the carrier of a model over
Diffie-Hellman, which fresh names under deconstruction before construction take: the group with
the model's equations (`DHGroup.constructionLaws_withDestructors`), its ground ones among them for
the registry of a model that has some.  The kernel checks the five symbols of the group and
that the right-hand sides at constructors are ground (`DestructorRules.rhsConstructorB`). -/
def deductionFreshLaws : String :=
  "Tamalean.Metatheory.Theories.DHGroup.constructionLaws_withDestructors _ (by decide) _ _ (by decide)"

/-- **Fresh names' requirements for a model with normal deduction**, on top of the requirements
of deconstruction before construction `orderName`, whose first pass builds a term without a fresh
name from public names: once the carrier's construction laws `laws` elaborate, it emits the
check of the rules (`{registry}FreshConstruction`: `FreshNames.Construction.ofCheck`, whose
`FreshNames.constructOkB` the kernel decides here) and the requirements
(`{registry}DeductionFresh`: `freshOf` applied to the check, `DeductionOrder.FreshRequirements`).
Where they do not elaborate, it returns why: the rules with a variable of a conclusion in no
subterm that a premise has below argument-wise symbols. -/
def emitDeductionFresh (registry orderName laws freshOf : String) :
    CommandElabM (Except String Unit) := do
  let constructName := s!"{registry}FreshConstruction"
  let freshName := s!"{registry}DeductionFresh"
  let fresh ← do
    if ← tryEmitCmd s!"example : ({registry}).theory.ConstructionLaws :=\n  {laws}" then
      if ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
          s!"def {constructName} : Tamalean.Metatheory.FreshNames.Construction {registry} :=\n" ++
          s!"  .ofCheck (by decide +kernel) ({laws})") then
        tryEmitCmd (s!"def {freshName} : Tamalean.Metatheory.DeductionOrder.FreshRequirements " ++
          s!"{registry} {orderName}.deduction.deduction :=\n  {freshOf} {constructName}")
      else pure false
    else pure false
  if fresh then return .ok ()
  return .error (← freshWhy registry s!"{registry}.theory.argwiseAt")

/-- **Normal deduction for a model over xor**, which `emitNormalDeduction` hands such a model:
it emits the requirements `{registry}NormalDeduction` (`Xor.DeductionRequirements`): normal
construction's (`normalName`), the carrier's laws (`Xor.deductionCarrier_withDestructors`), and
two checks the kernel decides here, once: that the theory's symbols are `⊕` and `zero`
(`Xor.symbolsOkB`), and that every rule that reads `KD` is one the criterion's elimination covers
(`NormalDeduction.readerOkB`).  Elaborated synchronously, so that a failure is caught here.

When the kernel confirms them, it emits the requirements of deconstruction before construction
on top (`{registry}DeductionOrder`, `Xor.DeductionRequirements.order`), whose one check, that the
carrier's commutative symbols are xor's, the kernel decides here, and with them those of fresh
names in the same criterion (`emitDeductionFresh`, with the carrier's construction laws
`Xor.constructionLaws_withDestructors` and `Xor.DeductionRequirements.freshOrder`), as for a
model over Diffie-Hellman.  It returns the model's criteria, the built-in ones
(`Builtin.criteria`: normal construction, normal deduction, pairing, the
merges, the commutative criterion, deconstruction before construction with fresh names), the
checker's evidence for them and its certificate, as terms; or the requirement that fails, and the
rules that fail it.  The carrier's laws are proved for xor with any layer of equations, so for the
layer of the model's destructor equations, and with `ground`, for the registry of a model
with ground equations (`builtins: xor, signing`), for the layer of all its equations
(`layerRules`); the construction laws ask that a ground equation's right-hand side be a public
constant or a nullary constructor (`DestructorRules.rhsConstructorB`), which the kernel checks. -/
def emitXorNormalDeduction (registry : String) (ground : Bool) (head merges normalName commName :
    String) : CommandElabM (Except String (String × String × String)) := do
  let name := s!"{registry}NormalDeduction"
  let ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"def {name} : Tamalean.Metatheory.Theories.Xor.DeductionRequirements {registry} Fun.xor Fun.zero :=\n" ++
    s!"  ⟨{normalName}, Tamalean.Metatheory.Theories.Xor.deductionCarrier_withDestructors _ _ " ++
    s!"{layerRules ground} _ _,\n    by decide +kernel, by decide +kernel⟩")
  if ok then
    let args := s!"{registry} [{head}]"
    -- deconstruction before construction on top, whose one check, that the carrier's
    -- commutative symbols are xor's, the kernel decides here
    let orderName := s!"{registry}DeductionOrder"
    let order ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"def {orderName} : Tamalean.Metatheory.DeductionOrder.Requirements {args} :=\n" ++
      s!"  {name}.order [{head}] {commName} (by decide +kernel)")
    unless order do
      return .error "deconstruction before construction's requirements: the carrier's \
        commutative symbols are not xor's"
    -- fresh names in the same criterion, once the carrier's laws elaborate
    match ← emitDeductionFresh registry orderName
        "Tamalean.Metatheory.Theories.Xor.constructionLaws_withDestructors (by decide) _ _ _ (by decide)"
        s!"{name}.freshOrder" with
    | .error why => return .error why
    | .ok () =>
        let fargs := s!"{orderName} {registry}DeductionFresh"
        return .ok (s!"Tamalean.Metatheory.Builtin.criteria {args} {fargs}",
          s!"Tamalean.Metatheory.Builtin.evidence {args} {merges} {fargs}",
          s!"Tamalean.Metatheory.Builtin.evidence_sound {args} {merges} {fargs}")
  let names (src : String) : CommandElabM (List String) := do
    try liftTermElabM do evalStrings (← elabGenerated src)
    catch _ => pure []
  let quoted (rs : List String) := ", ".intercalate (rs.map fun r => s!"`{r}`")
  let symbols ← names s!"if Tamalean.Metatheory.Theories.Xor.symbolsOkB (Sig := protocolSig) Fun.xor Fun.zero \
    {normalName}.inT then [] else [\"symbols\"]"
  let readers ← names s!"({registry}.rules.filter fun lr => \
    !Tamalean.Metatheory.NormalDeduction.readerOkB {registry} {normalName}.inT lr).map (·.name)"
  return .error <|
    if !symbols.isEmpty then "normal deduction's requirements: the symbols of its theory are not \
      `⊕` and `zero` alone"
    else if !readers.isEmpty then
      s!"normal deduction's requirements: these of its rules read `KD` in a way the criterion's \
        elimination does not cover: {quoted readers}"
    else "normal deduction's requirements, which the frontend could not prove"

/-- **Normal deduction for a model over Diffie-Hellman or xor**, the hook `emitRedundancyCriteria`
calls once the model has normal construction (`normalName`) and the commutative criterion
(`commName`); a model over xor gets `emitXorNormalDeduction`.  For one over Diffie-Hellman it
emits the requirements `{registry}NormalDeduction` (`DHGroup.DeductionRequirements`): normal
construction's, the carrier's accessible-factor law (`deductionCarrier`), and three checks the
kernel decides here, once: the multiplication restriction on every rule of the registry
(`DHGroup.multRestrictedB`), that the theory's symbols are the five of the DH group
(`DHGroup.symbolsOkB`), and that every rule that reads `KD` is one the criterion's elimination
covers (`NormalDeduction.readerOkB`).  Elaborated synchronously, so that a failure is caught here.

When the kernel confirms them, it emits the requirements of deconstruction before construction
on top (`{registry}DeductionOrder`, `DHGroup.DeductionRequirements.order`), whose one check, that
the carrier's commutative symbols are the group's, the kernel decides here; with the DH table of
heads for the impossible-chain closer where the kernel confirms its check of the destructions
(`DHGroup.chainReadersB`) and the carrier's law of the table elaborates
(`DHGroup.DeductionRequirements.chainHeads`, `deductionHeadsLaw`), and without it otherwise.  With it, it emits
the requirements of fresh names in the same criterion (`{registry}DeductionFresh`,
`DHGroup.DeductionRequirements.freshOrder`): fresh names' check of the rules without the part on
the rules that read `KD` (`FreshNames.constructOkB`, which the kernel decides here), and the
carrier's construction laws (`deductionFreshLaws`).  It returns the model's criteria, the
built-in ones (`Builtin.criteria`), the checker's evidence for them and its
certificate, as terms; or the requirement that fails, and the rules that fail it: those that fail
the multiplication restriction (`DHGroup.unrestrictedRules`), evaluated by the compiled code, or
those of the other requirement that fails. -/
def emitNormalDeduction (registry : String) (theory : Option String) (ground : Bool := false)
    (head merges normalName commName : String) :
    CommandElabM (Except String (String × String × String)) := do
  if theory == some "xor" then
    return ← emitXorNormalDeduction registry ground head merges normalName commName
  let some carrier := deductionCarrier theory
    | return .error "normal deduction's requirements: its theory has no normal deduction"
  let name := s!"{registry}NormalDeduction"
  let ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"def {name} : Tamalean.Metatheory.Theories.DHGroup.DeductionRequirements {registry} theorySymbols :=\n" ++
    s!"  ⟨{normalName}, ⟨{carrier}, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩")
  if ok then
    let args := s!"{registry} [{head}]"
    let orderName := s!"{registry}DeductionOrder"
    -- with the table of heads and its chain law where the kernel confirms the destructions'
    -- check, for the impossible-chain closer; without, where it does not
    let orderCmd (chains : Bool) : String :=
      s!"set_option Elab.async false in\n" ++
        s!"def {orderName} : Tamalean.Metatheory.DeductionOrder.Requirements {args} :=\n" ++
        s!"  ({name}.order {commName} (by decide +kernel) [{head}])" ++
        (if chains then s!".withChains\n    ({name}.chainHeads (by decide +kernel) " ++
          s!"({deductionHeadsLaw ground}))" else "")
    let order ← do
      if ← tryEmitCmd (orderCmd true) then pure true else tryEmitCmd (orderCmd false)
    unless order do
      return .error "deconstruction before construction's requirements: the carrier's \
        commutative symbols are not the group's"
    -- fresh names in the same criterion, once the carrier's laws elaborate
    match ← emitDeductionFresh registry orderName deductionFreshLaws
        s!"{name}.freshOrder" with
    | .error why => return .error why
    | .ok () =>
        let fargs := s!"{orderName} {registry}DeductionFresh"
        return .ok (s!"Tamalean.Metatheory.Builtin.criteria {args} {fargs}",
          s!"Tamalean.Metatheory.Builtin.evidence {args} {merges} {fargs}",
          s!"Tamalean.Metatheory.Builtin.evidence_sound {args} {merges} {fargs}")
  let names (src : String) : CommandElabM (List String) := do
    try liftTermElabM do evalStrings (← elabGenerated src)
    catch _ => pure []
  let quoted (rs : List String) := ", ".intercalate (rs.map fun r => s!"`{r}`")
  let unrestricted ← names
    s!"Tamalean.Metatheory.Theories.DHGroup.unrestrictedRules theorySymbols {registry}"
  let symbols ← names s!"if Tamalean.Metatheory.Theories.DHGroup.symbolsOkB theorySymbols \
    {normalName}.inT then [] else [\"symbols\"]"
  let readers ← names s!"({registry}.rules.filter fun lr => \
    !Tamalean.Metatheory.NormalDeduction.readerOkB {registry} {normalName}.inT lr).map (·.name)"
  return .error <|
    if !unrestricted.isEmpty then
      s!"normal deduction's requirements: these of its rules fail the multiplication \
        restriction: {quoted unrestricted} (outside the exponents of a conclusion, a product or a \
        variable that no premise exposes and that is no product of terms the attacker knows)"
    else if !symbols.isEmpty then
      "normal deduction's requirements: the symbols of its theory are not the five of the DH \
        group alone"
    else if !readers.isEmpty then
      s!"normal deduction's requirements: these of its rules read `KD` in a way the criterion's \
        elimination does not cover: {quoted readers}"
    else "normal deduction's requirements, which the frontend could not prove"

/-- **The theory's facts for the leaf tactics** (`Leaf.LeafTheory`), for a model over a theory
with a lemma set for Lean's context, so a leaf in Lean's context gets the theory's lemmas:

* `diffie-hellman`: the carrier is a carrier of the DH group (`DHGroup.DHCarrier`), since its
  rewrite theory is over the DH group (`DHGroup.OverDH`, through the layer of the model's
  equations, with `ground` its ground ones among them); `DHGroup.leafTheory`;
* `xor`: the carrier has xor (`Xor.XorCarrier`), through the same layer
  (`Xor.xorCarrier_withDestructors`); `Xor.leafTheory`;
* a theory whose table has a union (`NormalizedEquationalTheory.leafUnion?`), `multiset` among
  them: the carrier has the union (`Multiset.MsetCarrier`), since it is a union of the rewrite
  theory (`RTheory.UnionAt`, through the same layer); `Multiset.leafTheory`.

Other theories have none. -/
def emitLeafTheory (theory : Option String) (registry : String) (ground : Bool := false) :
    CommandElabM Unit := do
  match theory with
  | some "diffie-hellman" =>
      let over := s!"(Tamalean.Metatheory.Theories.DHGroup.OverDH.withDestructors \
        (Tamalean.Metatheory.Theories.DHGroup.rtheory_overDH theorySymbols) {layerRules ground} _ _)"
      emitCmd (s!"instance : Tamalean.Metatheory.Refutation.Leaf.LeafTheory {registry} :=\n" ++
        s!"  Tamalean.Metatheory.Theories.DHGroup.leafTheory {registry} Fun.exp Fun.mult Fun.inv Fun.one Fun.DH_neutral\n" ++
        s!"    (Tamalean.Metatheory.Theories.DHGroup.OverDH.dhCarrier {over})")
  | some "xor" =>
      emitCmd (s!"instance : Tamalean.Metatheory.Refutation.Leaf.LeafTheory {registry} :=\n" ++
        s!"  Tamalean.Metatheory.Theories.Xor.leafTheory {registry} Fun.xor Fun.zero\n" ++
        s!"    (Tamalean.Metatheory.Theories.Xor.xorCarrier_withDestructors _ _ {layerRules ground} _ _)")
  | some _ =>
      let some u := (← liftTermElabM do evalStrings (← elabGenerated
          s!"(({theoryClass}.leafUnion? theorySymbols).map protocolSig.funName).toList"))[0]?
        | return
      let unionAt := s!"(Tamalean.Engine.RTheory.withDestructors_unionAt _ {layerRules ground} _ _ \
        ({theoryClass}.leafUnion_unionAt theorySymbols Fun.{ctorId u} rfl))"
      emitCmd (s!"instance : Tamalean.Metatheory.Refutation.Leaf.LeafTheory {registry} :=\n" ++
        s!"  Tamalean.Metatheory.Theories.Multiset.leafTheory {registry} Fun.{ctorId u}\n" ++
        s!"    (Tamalean.Metatheory.Theories.Multiset.msetCarrier {unionAt})")
  | none => pure ()

/-- **The laws of a model's carrier that hold whatever its builtin**, as theorems the
completeness proofs read in place of the carrier (`CarrierFacts`), for the registry over the
rewrite theory of `theory` with the layer of equations `layer`:

* `{registry}_tableLaws` (`TableLaws`): the carrier's tables of variants say what an application
  is, as they are consequences of the equations of the carrier's rewrite theory
  (`TableLaws.of_soundModulo`, `RTheory.withDestructors_variants_soundModulo`): Diffie–Hellman's
  table of exponentiation (`DHGroup.rtheory_variants_soundModulo`), the tables of the ground
  equations' heads, and no other; their patterns pass the shape tests, which the kernel decides;
  and their argument patterns are as the closer of irreducible applications reads them, by
  construction (`TablesArgsNormal.withDestructors`): the builtin's tables have them so
  (`DHGroup.rtheory_caseArgs`, `RTheory.caseArgs_of_nil`), and the kernel decides that the
  ground equations' argument patterns are closed or mention no head of a ground right-hand side
  (`DestructorRules.groundArgsB`).  Where that proof does not elaborate, the kernel decides the
  law itself (`TablesArgsNormal.of_decide`).
* `{registry}_searchFacts` (`SearchFacts`): the carrier's shape law, over the layer
  (`RTheory.withDestructors_shapeLaw`: the builtin's symbols and its groups' operations are no
  destructors, and every equation's head is a destructor or its right-hand side is kept), or over
  a structural carrier (`GTheory.ShapeLaw.of_structural`).
* `{registry}_generic` (`Normalization.Generic`): the carrier is generic, since the equations
  mention no name (`ModuloTheory.generic`).
* `{registry}_namesKept` (`GTheory.NamesKept`): normalizing a term without destructors invents no
  name, since the builtin's rewriting keeps the atoms (`RTheory.Composable`) and no ground
  right-hand side of the layer is a public name (`RTheory.withDestructors_namesKept`), or since
  the carrier is structural (`GTheory.NamesKept.of_structural`).
* `{registry}_tableHeads` (`GTheory.TableHeadsKept`): the carrier keeps a normal application
  under renaming at the head of every normal-form pattern of its tables, since the equations
  mention no name and no ground right-hand side of the layer is a public name: Diffie–Hellman's
  table is at `exp` (`DHGroup.withDestructors_tableHeadsKept`), the ground equations' at their
  heads (`RTheory.withDestructors_tableHeadsKept_of_nil` for a builtin without a table); or since
  the carrier has no table (`GTheory.TableHeadsKept.of_nil`).
* `{registry}_tableHeadsTabled` (`GTheory.TableHeadsTabled`): every head of a normal-form pattern
  of the carrier's tables has a table at that number of arguments, by construction, with no
  computation on the model: Diffie–Hellman's table is headed by `exp`
  (`DHGroup.withDestructors_tableHeadsTabled`), the ground equations' by their heads
  (`RTheory.withDestructors_tableHeadsTabled`, `_of_nil` for a builtin without a table); or the
  carrier has no table (`GTheory.TableHeadsTabled.of_nil`).

Each is emitted where it elaborates; a model whose proof fails does not get the theorem. -/
def emitCarrierLaws (registry : String) (theory : Option String) (layer : String) :
    CommandElabM Unit := do
  let (base, _) := baseRTheory theory
  let base := s!"({base} : RTheory protocolSig.toGTermSignature)"
  let baseTables := match theory with
    | some "diffie-hellman" => "Tamalean.Metatheory.Theories.DHGroup.rtheory_variants_soundModulo theorySymbols"
    | _ => "Tamalean.Engine.RTheory.variants_soundModulo_of_nil _ rfl"
  let baseArgs := match theory with
    | some "diffie-hellman" => "Tamalean.Metatheory.Theories.DHGroup.rtheory_caseArgs theorySymbols"
    | _ => "Tamalean.Engine.RTheory.caseArgs_of_nil _ rfl"
  let tableLaws (argsNormal : String) := s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_tableLaws : Tamalean.Metatheory.Refutation.Search.TableLaws {registry} :=
" ++
    s!"  .of_soundModulo _ (Tamalean.Engine.RTheory.rNorm_isNormalizingFor rtheory)
" ++
    s!"    (Tamalean.Engine.RTheory.withDestructors_variants_soundModulo ({base}) {layer} _ _
" ++
    s!"      ({baseTables}))
" ++
    s!"    (by decide +kernel)
" ++
    s!"    ({argsNormal})"
  unless ← tryEmitCmd (tableLaws <|
      s!"Tamalean.Metatheory.Refutation.Search.TablesArgsNormal.withDestructors ({base}) {layer} _ _
" ++
      s!"      rfl rfl rfl ({baseArgs}) (by decide +kernel)") do
    discard <| tryEmitCmd (tableLaws
      "Tamalean.Metatheory.Refutation.Search.TablesArgsNormal.of_decide (by decide +kernel)")
  let searchFacts := s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_searchFacts : Tamalean.Metatheory.Refutation.Search.SearchFacts {registry} :=
"
  unless ← tryEmitCmd (searchFacts ++
      s!"  ⟨Tamalean.Engine.RTheory.withDestructors_shapeLaw ({base}) {layer} _ _
" ++
      "    (Tamalean.Spec.GTermSignature.forall_of_funSymbols (by decide +kernel)) (by decide)
" ++
      "    (by decide)⟩") do
    discard <| tryEmitCmd (searchFacts ++ "  .of_structural rfl rfl")
  discard <| tryEmitCmd (s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_generic :
" ++
    s!"    Tamalean.Engine.Normalization.Generic ({registry}).theory.normTerm :=
" ++
    s!"  Tamalean.Engine.ModuloTheory.generic {registry} (by decide +kernel)")
  let namesKept := s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_namesKept : Tamalean.Engine.GTheory.NamesKept ({registry}).theory :=
"
  unless ← tryEmitCmd (namesKept ++
      s!"  Tamalean.Engine.RTheory.withDestructors_namesKept ({base}) {layer} _ _ (by decide)") do
    discard <| tryEmitCmd (namesKept ++ "  .of_structural rfl")
  let tableHeads := s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_tableHeads : Tamalean.Engine.GTheory.TableHeadsKept ({registry}).theory :=
"
  let tableHeadsProof := match theory with
    | some "diffie-hellman" =>
        s!"  Tamalean.Metatheory.Theories.DHGroup.withDestructors_tableHeadsKept theorySymbols {layer} _ _
" ++
        "    (by decide +kernel) (by decide)"
    | _ =>
        s!"  Tamalean.Engine.RTheory.withDestructors_tableHeadsKept_of_nil ({base}) {layer} _ _
" ++
        "    (by decide +kernel) (by decide) rfl"
  unless ← tryEmitCmd (tableHeads ++ tableHeadsProof) do
    discard <| tryEmitCmd (tableHeads ++ "  .of_nil rfl")
  let tabled := s!"set_option Elab.async false in
" ++
    s!"theorem {registry}_tableHeadsTabled :
" ++
    s!"    Tamalean.Engine.GTheory.TableHeadsTabled ({registry}).theory :=
"
  let tabledProof := match theory with
    | some "diffie-hellman" =>
        s!"  Tamalean.Metatheory.Theories.DHGroup.withDestructors_tableHeadsTabled theorySymbols {layer} _ _"
    | _ =>
        s!"  Tamalean.Engine.RTheory.withDestructors_tableHeadsTabled_of_nil ({base}) {layer} _ _ rfl"
  unless ← tryEmitCmd (tabled ++ tabledProof) do
    discard <| tryEmitCmd (tabled ++ "  .of_nil rfl")

/-- **What the progress cases at the ground equations' heads read of the carrier**, emitted for the
registry of a model with ground equations as `{registry}_groundHeads` (`GroundHeads`), where its
proof elaborates: the layer of the model's equations over the builtin's rewrite theory has it
for every base whose normalizing constructor makes no application heavier
(`GroundHeads.of_addGroundB`), with the base's heads its symbols at which it is not argument-wise.
The rest is decided by the kernel: the destructor equations are at destructors with variable
right-hand sides, and the ground rules pass `GroundHeads.rulesB`.  The base's law is each
builtin's own: free constructors keep every application (`GroundHeads.of_addGroundB_free`, no
heads of the base), the Diffie–Hellman group's is `DHGroup.rtheory_noHeavier`; xor and multiset
union have none proved yet, and their models do not get the theorem. -/
def emitGroundHeads (theory : Option String) : CommandElabM Unit := do
  let (base, _) := baseRTheory theory
  let base := s!"({base} : RTheory protocolSig.toGTermSignature)"
  let stmt (heads : String) := s!"set_option Elab.async false in
" ++
    s!"theorem registry_groundHeads :
" ++
    s!"    Tamalean.Metatheory.Refutation.Search.GroundHeads registry.theory groundRules {heads} :=
"
  match theory with
  | none =>
      discard <| tryEmitCmd (stmt "fun _ => false" ++
        "  Tamalean.Metatheory.Refutation.Search.GroundHeads.of_addGroundB_free _ destructors groundRules
" ++
        "    _ _ _ (fun _ _ => rfl) (fun _ => rfl) (by decide +kernel) (by decide +kernel)
" ++
        "    (by decide +kernel)")
  | some "diffie-hellman" =>
      discard <| tryEmitCmd (stmt s!"fun _gen.f => !{base}.isOpaque _gen.f" ++
        "  Tamalean.Metatheory.Refutation.Search.GroundHeads.of_addGroundB _ destructors groundRules
" ++
        "    _ _ _ (Tamalean.Metatheory.Theories.DHGroup.rtheory_noHeavier theorySymbols) (by decide +kernel)
" ++
        "    (by decide +kernel) (fun _ h => Bool.not_eq_eq_eq_not.mpr h) (by decide +kernel)")
  | _ => pure ()

/-- **The model's source tables, as its graph sources**: under the model's redundancy criteria and
over every trace, a source table and a table of premise goals each (`source_table`,
`source_table … premises`, `source_table_all_traces`, `source_table_all_traces … premises`), each
pair registered as graph sources of their goals' kinds (`SourceEntry.graphSources` followed by
`SourceEntry.graphSourcesWithPremises`; with the data of their cases written out by
`source_case_data`, which the checker reads, `SourceEntry.graphSourcesD`) with its certificate: `DefaultGraphSourcesUnderCriteria`
with `CertifiedGraphSourcesOn` and `DefaultGraphSources` with `CertifiedGraphSources`, from the
entries' certificates (`SourceEntry.graphSourcesExtendOn`,
`SourceEntry.graphSourcesWithPremisesExtendOn`, and their counterparts over every trace).  Every
tactic reads them, before the rules: `certify`, the step tactics, the plans by hand and the search
for a trace the first pair, `certify_all_traces` the second.  The unfolding computes all four
alike, with the premise depth of `tamalean.sourceTableDepth` (default `0`: until Tamarin's loop
breakers, as Tamarin's sources).

**The tables of premise goals** are Tamarin's sources of protocol facts, which Tamarin computes for
every theory (`protoGoals`, `Theory/Constraint/Solver/Sources.hs:404-407`) and applies at a premise
(`applySource`, `Sources.hs:341-345`): one entry per premise of a rule that is a protocol fact,
whose goal is the rule's node and whose cases are the steps that conclude the fact, with their own
premises solved.  A premise goal has no chain of deconstruction rules, so every model that gets a
source table gets the table of its premise goals beside it, whatever its carrier.

**Which models get which pair.**  Both where the model's theory is a destructor layer over free
constructors, with ground equations (`builtins: signing`) or without, as ground equations bring no
deconstruction rule; the test is the command's, on the model's own theory
(`GTheory.structuralOrGroundLayerB`).  Over an equational builtin with normal deduction among the
model's criteria (`deduction`: Diffie–Hellman and xor, with or without ground equations), the pair
with the criteria only: normal deduction's forbidden patterns end the chains of the theory's own
deconstruction rules, and over every trace no criterion ends them, so the command refuses that
source table.  A model over multiset union, whose criteria are union elements without normal
deduction, gets neither (its graph source is the exposure analysis, `emitExposureSources`); nor
does a model the proof library, which states the certificates, is not loaded for.

**The sources of fresh names and protocol symbols over every trace.**  `exposure` lists the
model's exposure analysis as graph sources over every trace with their certificates
(`emitTheoryExposureSource`), for a model whose theory has a layer-atom law: Diffie–Hellman, xor,
or no equational builtin.  They end the model's graph sources over every trace, after the pair
where the model has one, so a goal both answer, such as the `KU` of a fresh name that a protocol
rule drew, takes the table's entry, and the analysis answers where no entry applies; over
Diffie–Hellman and xor they are the model's graph sources over every trace.  Under the criteria
the model's sources stay the pair: the completeness statements about a `.spthy` lemma are about
the data with the two tables (`builtinData`).

**The completeness scope.**  Every table keeps its entries outside the scope, each marked in its
documentation, as certified sources the search uses.  A completeness statement about a model whose
source table has one takes the table of its entries in the scope (`SourceEntry.scopeB`,
`ModelScope.graphSources`), with the carrier's certificate modulo its gaps (`CarrierGaps`) where
the carrier is outside the scope too.  The statements admit a premise entry as a premise source
where the kernel decides it is in the scope (`SourceEntry.premiseScopeB`, `PremiseTableScope`,
`GraphScope.ofTables`), and the statement about a `.spthy` lemma is about the data with the source
table and the table of premise goals under the criteria (`builtinData`), as MinimalPSK's
(`Test/Search/Completeness.lean`), NSLPK3's (`Test/Sources/PremiseEntries.lean`) and WireGuard's
(`Examples/Native/WireGuard/Completeness.lean`) are.

The instances have priority `mid`: a model file that registers graph sources of its own overrides
them. -/
def emitSourceTables (registry : String) (underCriteria := true)
    (deduction := false) (exposure : List (String × String) := []) : CommandElabM Unit := do
  let env ← getEnv
  let ns := "Tamalean.Engine.Refutation.Checker"
  let nsMeta := "Tamalean.Metatheory.Refutation.Checker"
  -- the model's graph sources over every trace, each part with its certificate
  let mut allTraces : List (String × String) := []
  if env.contains `Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesExtendOn &&
      env.contains `Tamalean.Engine.Refutation.Interactive.sourceTableStx then
    let layer ← liftTermElabM do
      kernelBool? (← elabGenerated
        s!"Tamalean.Engine.GTheory.structuralOrGroundLayerB {registry}.theory")
    let layer := layer == some true
    -- a source table and a table of premise goals, as graph sources of their goals' kinds
    let sources (T TP : String) :=
      s!"({ns}.SourceEntry.graphSources {T} ++ {ns}.SourceEntry.graphSourcesWithPremises {TP})"
    -- the data of the two tables' cases written out (`source_case_data`), where the proof library
    -- is loaded and they encode: the sources then read them (`SourceEntry.graphSourcesD`)
    let withData (T TP : String) : CommandElabM Bool := do
      unless (← getEnv).contains
          `Tamalean.Engine.Refutation.Checker.SourceEntry.graphSourcesD_extendsOn_of do
        return false
      let mut ok := true
      for X in [T, TP] do
        ok := ok && (← tryEmitCmd (s!"source_case_data {X} for {registry} :=\n" ++
          s!"  {ns}.SourceEntry.caseDataOf {X} (List.map {ns}.SourceEntry.cases {X})"))
        ok := ok && (← getEnv).contains ((← getCurrNamespace) ++ (X ++ "_data_eq").toName)
      return ok
    let sourcesD (T TP : String) :=
      s!"({ns}.SourceEntry.graphSourcesD false {T} (List.map {ns}.SourceEntry.cases {T}) " ++
      s!"{T}_data {T}_data_eq ++\n    {ns}.SourceEntry.graphSourcesD true {TP} " ++
      s!"(List.map {ns}.SourceEntry.cases {TP}) {TP}_data {TP}_data_eq)"
    -- the pair under the model's criteria, where it has criteria
    if underCriteria && (layer || deduction) then
      let T := s!"{registry}_sourceTable"
      let TP := s!"{registry}_premiseTable"
      let R := s!"(Tamalean.Metatheory.HasRedundancyCriteria.criteria (registry := {registry}))"
      emitCmd s!"source_table {T} for {registry}"
      emitCmd s!"source_table {TP} for {registry} premises"
      let data ← withData T TP
      let S := if data then sourcesD T TP else sources T TP
      let wrap (c : String) (premises : Bool) : String :=
        if !data then c
        else if premises then s!"{ns}.SourceEntry.graphSourcesD_extendsOn_premises ({c})"
        else s!"{ns}.SourceEntry.graphSourcesD_extendsOn_of ({c})"
      emitCmd (s!"instance (priority := mid) : {ns}.DefaultGraphSourcesUnderCriteria {registry} :=\n" ++
        s!"  ⟨{S}⟩")
      emitCmd (s!"instance : {nsMeta}.CertifiedGraphSourcesOn {registry} {R}.NonRedundant\n" ++
        s!"    {S} :=\n" ++
        s!"  ⟨{ns}.GraphSource.extendsOn_append\n" ++
        s!"    ({wrap s!"{ns}.SourceEntry.graphSourcesExtendOn {registry} {R} {T}.checked" false})\n" ++
        s!"    ({wrap s!"{ns}.SourceEntry.graphSourcesWithPremisesExtendOn {registry} {R} {TP}.checked" true})⟩")
    -- the pair over every trace, over a destructor layer over free constructors only (with ground
    -- equations or without)
    if layer then
      let T := s!"{registry}_sourceTableAll"
      let TP := s!"{registry}_premiseTableAll"
      emitCmd s!"source_table_all_traces {T} for {registry}"
      emitCmd s!"source_table_all_traces {TP} for {registry} premises"
      let data ← withData T TP
      let wrap (c : String) (premises : Bool) : String :=
        if !data then c
        else if premises then s!"{ns}.SourceEntry.graphSourcesD_extendsOn_premises ({c})"
        else s!"{ns}.SourceEntry.graphSourcesD_extendsOn_of ({c})"
      allTraces := [(if data then sourcesD T TP else sources T TP,
        s!"{ns}.GraphSource.extendsOn_append\n" ++
        s!"    ({wrap s!"{ns}.SourceEntry.graphSourcesExtendOn_all {registry} {T}.checked" false})\n" ++
        s!"    ({wrap s!"{ns}.SourceEntry.graphSourcesWithPremisesExtendOn_all {registry} {TP}.checked" true})")]
  -- the sources of fresh names and of protocol symbols over every trace, after the tables
  allTraces := allTraces ++ exposure
  -- the parts in order, `S₁ ++ (S₂ ++ …)`, with their certificates
  let some (S, h) := allTraces.foldr (init := none) fun (s, p) acc => match acc with
      | none => some (s, p)
      | some (s', p') =>
          some (s!"{s} ++ ({s'})", s!"{ns}.GraphSource.extendsOn_append\n  ({p})\n  ({p'})")
    | return
  emitCmd s!"instance (priority := mid) : {ns}.DefaultGraphSources {registry} :=\n  ⟨{S}⟩"
  emitCmd s!"instance : {nsMeta}.CertifiedGraphSources {registry}\n    ({S}) :=\n  ⟨{h}⟩"

/-! ## The default sources of a model over multiset union -/

mutual
/-- A term pattern as the Lean source the frontend writes for it (`genTerm`'s spelling). -/
partial def patternSrc {TSig : GTermSignature} : GTermPattern TSig → String
  | .metaVar m => s!".metaVar ⟨{m.val}⟩"
  | .fresh n => s!".fresh {n}"
  | .const c => s!".const {c.quote}"
  | .func f ps => s!".func Fun.{ctorId (TSig.funName f)} [{", ".intercalate (patternsSrc ps)}]"

partial def patternsSrc {TSig : GTermSignature} : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => patternSrc p :: patternsSrc ps
end

/-- An entry of an exposure table as Lean source in the model's namespace, where a rule is named
as the theory names it, quoted as `genRule` names its definition (`ctorId`: a rule named `fun`
is `«fun»`): what the frontend prints the analysis's result with, to emit it as data. -/
def entrySrc {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
    (e : Exposure.ExposureEntry Sig) : String :=
  let site := fun (s : GLawfulProtocolRule Sig × Exposure.Site Sig) =>
    let place := match s.2 with
      | .mvar m => s!".mvar ⟨{m.val}⟩"
      | .out q => s!".out ({patternSrc q})"
      | .ku q => s!".ku ({patternSrc q})"
    -- A construction rule of the attacker is no definition of the model: name it by its symbol.
    let rule := match s.2 with
      | .ku (.func f _) =>
          if s.1 = AttackerRules.kuApplyLawful Sig f then
            s!"(Tamalean.Engine.AttackerRules.kuApplyLawful protocolSig \
              Fun.{ctorId (Sig.funName f)})"
          else ctorId s.1.rule.name
      | _ => ctorId s.1.rule.name
    s!"({rule}, {place})"
  let target := match e.target with
    | .name R => s!".name {ctorId R.rule.name}"
    | .head f => s!".head Fun.{ctorId (Sig.funName f)}"
  s!"⟨{target}, [{", ".intercalate (e.sites.map site)}]⟩"

/-- The protocol fact positions an entry's analysis followed (`Exposure.cleanPositions`) as Lean
source in the model's namespace, each fact symbol as `genFA` names its constructor. -/
def followedSrc {Sig : GProtocolSignature} (P : List (Sig.FactSym × Nat)) : String :=
  s!"[{", ".intercalate (P.map fun (s, j) => s!"(.{ctorId (Sig.factName s)}, {j})")}]"

/-- Consecutive pairs: `[a, b, c, d]` is `[(a, b), (c, d)]`. -/
def pairsOf : List String → List (String × String)
  | a :: b :: rest => (a, b) :: pairsOf rest
  | _ => []

/-- **A model's exposure table, emitted as data with its check.**  The compiled code runs the
analysis once (`call`: `Exposure.exposureAnalysis` of `analysis`, its arguments
`argw opn unions rules`, for the table of names, or `Exposure.headAnalysis` for the table of
protocol symbols); the frontend emits its entries, `<registry>_<kind>Table`, and the protocol fact
positions each entry's analysis followed, `<registry>_<kind>Followed`, both as untrusted data, and
the theorem that the table is the analysis's, `<registry>_<kind>Table_valid`
(`Exposure.TableValid`).  The
kernel checks it entry by entry at the given positions (`Exposure.tableValidAt`, by
`decide +kernel`): the cover check passes with them followed, which needs them closed, and the
entry's sites are the terminal ones.  It does not compute the positions again: they are a
greatest fixpoint, which the compiled code computes by iteration, and the proofs need them closed
only.  On WireGuard's model that saves most of the kernel's time.

Returns the table's name; `none` where the analysis has no entry or the check does not
elaborate. -/
def emitExposureTable (registry analysis : String) (call : Option String := none)
    (kind := "exposure") : CommandElabM (Option String) := do
  let ns := "Tamalean.Engine.Exposure"
  let call := call.getD s!"{ns}.exposureAnalysis {analysis}"
  -- Untrusted data: an entry or a list of positions that is not the analysis's makes the kernel
  -- check below fail.
  let entries : List (String × String) ← do
    try
      liftTermElabM do
        pairsOf <$> evalStrings (← elabGenerated
          (s!"(({call}).flatMap (fun e => " ++
            "[Tamalean.Engine.Frontend.entrySrc e.1, Tamalean.Engine.Frontend.followedSrc e.2]) : " ++
            "List String)"))
    catch _ => pure []
  if entries.isEmpty then return none
  let table := s!"{registry}_{kind}Table"
  let followed := s!"{registry}_{kind}Followed"
  emitCmd (s!"def {table} : List ({ns}.ExposureEntry protocolSig) :=\n  [" ++
    ",\n   ".intercalate (entries.map (·.1)) ++ "]")
  emitCmd (s!"def {followed} : List (List (protocolSig.FactSym × Nat)) :=\n  [" ++
    ",\n   ".intercalate (entries.map (·.2)) ++ "]")
  -- the check by the kernel form of `Exposure.tableValidAt` where it was made
  -- (`ExposureKernelForm.lean`), on the registry's literal
  let byKernel := if (← getEnv).contains
      (((`Tamalean.Engine.KFU).str (``Tamalean.Engine.Exposure.tableValidAt).toString).str "eqc") then
      "kernel_form_decide" else "decide +kernel"
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {table}_valid : {ns}.TableValid {analysis} {table} :=\n" ++
      s!"  {ns}.TableValid.of_tableValidAt (Ps := {followed}) (by {byKernel})") do
    return none
  return some table

/-- What the exposure analysis of a model over an equational builtin with a union is built from:
the builtin's rewrite theory, whose symbols' positions the open table opens, and, given the proof
that the union symbol is a union of the registry's carrier (`unionProofs`), the proofs of the
carrier's two laws (`Exposure.ExposureLaw`, `Exposure.UnionExposure`), which the theory's package
states for the builtin with any layer of equations, `layer`: the model's destructor equations
(`destructors`), or with its ground equations too (`equationRules`, `layerRules`).  Only
`multiset` has them. -/
def exposureProofs (theory : Option String) (layer : String) :
    Option (String × String × (String → String)) :=
  match theory with
  | some "multiset" =>
      some (s!"{theoryClass}.rtheory theorySymbols",
        s!"Tamalean.Metatheory.Theories.Multiset.exposureLaw_withDestructors (Sig := protocolSig) Fun.mun\n    \
          {layer} _ _",
        fun carrier =>
          s!"Tamalean.Metatheory.Theories.Multiset.unionExposure\n    ({carrier})\n    {layer}")
  | _ => none

/-- **The graph source of a model over multiset union** (`DefaultGraphSources`): the exposure
analysis (`Exposure.graphSource`), which says through which outputs a fresh name that a protocol
rule drew can reach the attacker, for every `KU` of such a name.  The analysis follows a name
through every rule, the attacker's union deconstruction included (`Exposure.strictSites` with the
model's union symbols).

What the sources rest on is stated in named theorems, each elaborated here: the carrier's two
laws for the open table `<registry>_exposureOpen` (`proofs`, from the theory's package and the
proof `carrier` that the union symbol is a union of the carrier), the law at the heads the
analysis reads as argument-wise, `<registry>_exposureArgwise` (`Exposure.groundArgwise`: the
carrier's, and the head of a ground equation that the table closes), that the carrier fixes
constants, and the two checks of the registry's fresh names.  The table is the analysis's result,
computed with the compiled code and emitted as data with the positions it followed, which the
kernel checks in `<registry>_exposureTable_valid` (`emitExposureTable`), so the data is
untrusted.  The graph source needs one more
theorem, that the carrier collapses no constructor to a name (`GTheory.FreshSafeOnConstructors`),
so that the step that logs a name's `KU` is a `coerce`; its instance has priority `mid`, and its
certificate is the `CertifiedGraphSources` instance, by `Exposure.graphSource_extendsOn`.

`layer` names the carrier's layer of equations: `destructors`, or `equationRules` for the model
with ground equations, whose ground equations the open table and the reading take from it.

When a theorem does not elaborate, or the analysis checks for no rule that draws a fresh name,
the registry gets no source. -/
def emitExposureSources (registry unions : String)
    (proofs : String × String × (String → String)) (carrier : String)
    (layer : String := layerRules false) : CommandElabM Unit := do
  let (base, law, unionLaw) := proofs
  let ns := "Tamalean.Engine.Exposure"
  let nsMeta := "Tamalean.Metatheory.Exposure"
  let opn := s!"{registry}_exposureOpen"
  let argw := s!"{registry}_exposureArgwise"
  emitCmd (s!"def {opn} : {ns}.OpenTable protocolSig :=\n" ++
    s!"  {ns}.theoryOpen ({base}) {layer}")
  emitCmd (s!"def {argw} : protocolSig.FunSym → Bool :=\n" ++
    s!"  {ns}.groundArgwise ({base}) {layer} {registry}.theory.argwise")
  let stated : List (String × String × String) :=
    [("exposureLaw", s!"{ns}.ExposureLaw {registry}.theory {opn}", law),
     ("argwiseExposure", s!"{ns}.ArgwiseExposure {registry}.theory {argw} {opn}",
        s!"{nsMeta}.argwiseExposure_groundArgwise _ {layer} _ _"),
     ("unionExposure", s!"{ns}.UnionExposure {registry}.theory {opn} {unions}", unionLaw carrier),
     ("constsFixed", s!"{ns}.ConstsFixed {registry}.theory",
        s!"fun c => {registry}.theory.atomsFixed.2 c"),
     ("freshPayload", s!"{registry}.freshPayloadCheck = true", "by decide"),
     ("frFromFresh", s!"{registry}.frFromFresh",
        "Tamalean.Engine.GRuleRegistry.frFromFresh_of_B (by decide)")]
  for (name, statement, proof) in stated do
    unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"theorem {registry}_{name} : {statement} :=\n  {proof}") do
      return
  let some table ← emitExposureTable registry s!"{argw} {opn} {unions} {registry}.rules"
    | return
  -- The analysis as a graph source, which the tactics read: its carrier collapses no
  -- constructor to a name (`GTheory.FreshSafeOnConstructors`), so the step that logs a name's `KU`
  -- is a `coerce`.  Where that does not check, the model has no source.
  let fresh := s!"{registry}_freshSafeOnConstructors"
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {fresh} : {registry}.theory.FreshSafeOnConstructors :=\n" ++
      "  Tamalean.Engine.GRuleRegistry.freshSafeOnConstructors_of_destructors rfl\n" ++
      "    (fun f _ => Tamalean.Metatheory.Theories.SymbolNormalizer.top_not_fresh_of_acOnly \
        (by decide) f)\n" ++
      "    (Tamalean.Spec.GTermSignature.forall_of_funSymbols (by decide +kernel))") do
    return
  let graph := s!"{registry}_exposureGraphSource"
  let ck := "Tamalean.Engine.Refutation.Checker"
  let ckMeta := "Tamalean.Metatheory.Refutation.Checker"
  emitCmd (s!"def {graph} : {ck}.GraphSource protocolSig :=\n" ++
    s!"  {ns}.graphSource {registry} destructors.isDestructor {table}")
  unless ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
      s!"theorem {graph}_extendsOn : {graph}.ExtendsOn {registry} fun _ => True := by\n" ++
      s!"  intro _ hv hn\n" ++
      s!"  exact {nsMeta}.graphSource_extendsOn {registry} {opn} {registry}_exposureLaw " ++
      s!"{registry}_argwiseExposure " ++
      s!"{registry}_unionExposure {registry}_constsFixed {registry}_freshPayload " ++
      s!"{registry}_frFromFresh ({nsMeta}.collapseLaw_of_freshSafeOnConstructors {fresh}) " ++
      s!"{table}_valid (fun _ => True) hv hn") do
    return
  emitCmd (s!"instance (priority := mid) : {ck}.DefaultGraphSources {registry} := ⟨[{graph}]⟩")
  emitCmd (s!"instance : {ckMeta}.CertifiedGraphSources {registry} [{graph}] :=\n" ++
    s!"  ⟨by simp only [List.mem_singleton, forall_eq]; intro _ hv hn; " ++
    s!"exact {graph}_extendsOn hv hn⟩")

/-- **The sources of fresh names and of protocol symbols over every trace, for a model over a
theory with a layer-atom law** (`baseLayerLaw`: every base theory but multiset union, or none):
the exposure analysis as graph sources, which say through which outputs a value can reach the
attacker.  Its open table is `theoryOpen` of the theory `base` and the model's layer of equations
`layer` (`<registry>_exposureOpen`), the heads it reads as argument-wise are `groundArgwise`'s
(`<registry>_exposureArgwise`), and the model has no union symbol.

* **Fresh names** (`Exposure.theoryGraphSource`, `<registry>_exposureGraphSource`): for every
  `KU` of a fresh name that a protocol rule drew, from the table of names.
* **Protocol symbols** (`Exposure.theoryHeadSources`, `<registry>_headSources`): for every symbol
  of at least one argument at which the carrier is argument-wise, but `pair`, the `KU` of its
  applications, `KU(f(?0, …, ?k-1))`, from the table of symbols.  A signature `sign(m, k)` has as
  sites the rules that output one and the attacker's construction.

Each source reads the data of its cases, written out with the table (`source_case_data`,
`Exposure.theoryGraphSourceD`, `Exposure.theoryHeadSourcesD`), where the proof library is loaded.
Each table is the analysis's result, computed with the compiled code and emitted as data with the
positions it followed, which the kernel checks in `<registry>_<kind>Table_valid`
(`emitExposureTable`), so the data is untrusted; that the table of symbols lists only symbols at
which the carrier is argument-wise is checked by `decide` (`<registry>_headTable_argwise`).  The
sources are certified over every trace from the theory's layer-atom law `law` alone
(`Exposure.graphSource_extendsOn_theoryNorm`, `Exposure.headGraphSources_extendsOn_theoryNorm`):
their cases include the constructions of the symbols at which the carrier can collapse an
application (Diffie–Hellman's `inv(inv(~n)) = ~n`), so the model's carrier needs no law of its
own.  Tamarin precomputes these sources once per theory, `KU` of a fresh name and of an
application of every function symbol of at least one argument but its implicit `pair` and `inv`
(`absMsgFacts` in `precomputeSources`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs`
lines 391–449).

Returns the sources and their certificates, which the model's graph sources over every trace end
with (`emitSourceTables`); none where a declaration does not elaborate or the analysis has no
entry. -/
def emitTheoryExposureSource (registry base law layer : String) :
    CommandElabM (List (String × String)) := do
  unless (← getEnv).contains `Tamalean.Metatheory.Exposure.headGraphSources_extendsOn_theoryNorm do
    return []
  let ns := "Tamalean.Engine.Exposure"
  let nsMeta := "Tamalean.Metatheory.Exposure"
  let opn := s!"{registry}_exposureOpen"
  let argw := s!"{registry}_exposureArgwise"
  unless ← tryEmitCmd (s!"def {opn} : {ns}.OpenTable protocolSig :=\n" ++
      s!"  {ns}.theoryOpen ({base}) {layer}") do
    return []
  unless ← tryEmitCmd (s!"def {argw} : protocolSig.FunSym → Bool :=\n" ++
      s!"  {ns}.groundArgwise ({base}) {layer} {registry}.theory.argwise") do
    return []
  let ck := "Tamalean.Engine.Refutation.Checker"
  let mut parts : List (String × String) := []
  -- the source of fresh names
  -- the data of the cases of a table of the analysis written out (`source_case_data`), where the
  -- proof library is loaded and they encode: the sources then read them
  let withData (table spec : String) : CommandElabM Bool := do
    unless (← getEnv).contains `Tamalean.Metatheory.Refutation.Checker.Exposure.headSourcesD_extendsOn do
      return false
    let ok ← tryEmitCmd s!"source_case_data {table} for {registry} :=\n  {spec}"
    return ok && (← getEnv).contains ((← getCurrNamespace) ++ (table ++ "_data_eq").toName)
  if let some table ← emitExposureTable registry s!"{argw} {opn} [] {registry}.rules" then
    let graph := s!"{registry}_exposureGraphSource"
    let data ← withData table s!"{ns}.theoryNameData {registry} ({base}) {layer} {table}"
    emitCmd (s!"def {graph} : {ck}.GraphSource protocolSig :=\n" ++
      (if data then
        s!"  {ns}.theoryGraphSourceD {registry} ({base}) {layer} {table} {table}_data {table}_data_eq"
      else s!"  {ns}.theoryGraphSource {registry} ({base}) {layer} {table}"))
    if ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"theorem {graph}_extendsOn : {graph}.ExtendsOn {registry} fun _ => True :=\n" ++
        s!"  {ck}.GraphSource.ExtendsOn.congr " ++
        s!"(g := {ns}.theoryGraphSource {registry} ({base}) {layer} {table}) (by\n" ++
        s!"  intro _ hv hn\n" ++
        s!"  exact {nsMeta}.graphSource_extendsOn_theoryNorm {registry} ({base}) {layer} _ _ " ++
        "rfl rfl\n" ++
        s!"    ({law}) (by decide) (Tamalean.Engine.GRuleRegistry.frFromFresh_of_B (by decide))\n" ++
        s!"    {table}_valid (fun _ => True) hv hn) rfl rfl") then
      parts := parts ++ [(s!"[{graph}]", s!"List.forall_mem_singleton.mpr {graph}_extendsOn")]
  -- the sources of the protocol symbols at which the carrier is argument-wise, of at least one
  -- argument, but `pair` (Tamarin's `absMsgFacts`, which leaves out its implicit `pair`)
  let keep := s!"fun _gen.f => Tamalean.Engine.destrOpaque ({base}) {layer} _gen.f && " ++
    "protocolSig.funArity _gen.f != 0 && protocolSig.funName _gen.f != \"pair\""
  if let some heads ← emitExposureTable registry s!"{argw} {opn} [] {registry}.rules"
      (call := s!"{ns}.headAnalysis {argw} {opn} [] {registry}.rules ({keep})") (kind := "head")
  then
    let sources := s!"{registry}_headSources"
    if ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"theorem {heads}_argwise : " ++
        s!"{ns}.headsArgwiseB (Tamalean.Engine.destrOpaque ({base}) {layer}) {heads} = true := " ++
        "by decide") then
      let data ← withData heads s!"{ns}.theoryHeadData {registry} ({base}) {layer} {heads}"
      emitCmd (s!"def {sources} : List ({ck}.GraphSource protocolSig) :=\n" ++
        (if data then
          s!"  {ns}.theoryHeadSourcesD {registry} ({base}) {layer} {heads} {heads}_data " ++
            s!"{heads}_data_eq"
        else s!"  {ns}.theoryHeadSources {registry} ({base}) {layer} {heads}"))
      let cert := s!"{nsMeta}.headGraphSources_extendsOn_theoryNorm {registry} ({base}) {layer} _ _ " ++
          "rfl rfl\n" ++
          s!"    ({law}) (by decide) {heads}_argwise {heads}_valid _"
      if ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
          s!"theorem {sources}_extendsOn :\n" ++
          s!"    ∀ g ∈ {sources}, g.ExtendsOn {registry} fun _ => True :=\n" ++
          (if data then
            s!"  Tamalean.Metatheory.Refutation.Checker.Exposure.headSourcesD_extendsOn ({cert})"
          else s!"  {cert}")) then
        parts := parts ++ [(sources, s!"{sources}_extendsOn")]
  return parts

/-! ## The requirements of the bridge from the textbook attacker -/

/-- **No requirements of the bridge from the textbook attacker for `registry`**, since `why`:
register the reason as the registry's `TextbookDiagnostic`, which the tactics' refusal of a lemma
stated against its textbook attacker repeats. -/
def noTextbook (registry why : String) : CommandElabM Unit :=
  emitCmd s!"instance : Tamalean.Metatheory.TextbookDiagnostic {registry} := ⟨{why.quote}⟩"

/-- The opacity proof the frontend's carriers take (every destructor symbol is opaque to the
base theory, or every symbol of the theory is no destructor), decided on the symbols. -/
def opacityProof : String :=
  "(Tamalean.Spec.GTermSignature.forall_of_funSymbols (by decide +kernel))"

/-- **The proofs of the two laws of the swap of stuck terms for the carrier the frontend builds**:
that it reads the destructor equations (`GTheory.DestructorNormal`) and where the attacker's
knowledge comes from (`DestructorConstructions.KUOrigin`), for a model over the equational builtin
`theory` (`none`: without one) and, with `ground`, with ground equations in the layer too.

* Without a builtin and over multiset union, the theory does not cancel, and the origin is the
  roots' (`KUOrigin.of_roots`), from the carrier's no-cancellation law, whose lemma takes the
  arguments of the `DestructorNormal` lemma: `GTheory.destructorNormal_ofRTheoryCS` /
  `…_addGround`, `…_withDestructors_theory` / `…_addGround_theory`.
* Over xor, Diffie-Hellman or the module the theory cancels, and the origin is the model's
  normal-construction evidence (`KUOrigin.of_normalConstruction`, `{registry}NormalConstruction`),
  which the frontend declares with the redundancy criteria, and where they do not bring it, on its
  own (`emitTextbook`); the laws are the generic ones from the theory's swap law
  (`GTheory.destructorNormal_of_swapAtEach`, `…_addGround_of_swapAtEach`).
* An equational builtin the bridge has no law for: the reason, as an error. -/
def destructorLawProofs (theory : Option String) (ground : Bool) (registry : String) :
    Except String (String × String) :=
  let roots (normal noCancel args : String) : Except String (String × String) :=
    .ok (s!"Tamalean.Engine.GTheory.{normal} {args}",
      s!"fun hok => Tamalean.Metatheory.DestructorConstructions.KUOrigin.of_roots hok\n" ++
        s!"    (Tamalean.Engine.GTheory.{noCancel} {args})")
  let cancel (normal : String) : Except String (String × String) :=
    .ok (normal, "fun _ => Tamalean.Metatheory.DestructorConstructions.KUOrigin.of_normalConstruction " ++
      s!"{registry}NormalConstruction")
  let groundArgs := "_ _ _ _ _ _ (by decide) (by decide)"
  let swapAt (composable : String) : Bool → Except String (String × String)
    | false => cancel ("Tamalean.Engine.GTheory.destructorNormal_of_swapAtEach _ _ _ _\n" ++
        s!"    {opacityProof} (by decide) ({composable}).swapAtEach")
    | true => cancel ("Tamalean.Engine.GTheory.destructorNormal_addGround_of_swapAtEach _ _ _ _ _ _\n" ++
        s!"    {opacityProof} (by decide) (by decide) ({composable}).swapAtEach")
  match theory, ground with
  | none, false => roots "destructorNormal_ofRTheoryCS" "noCancel_ofRTheoryCS"
      s!"_ _ _\n    {opacityProof}"
  | none, true => roots "destructorNormal_addGround" "noCancel_addGround"
      s!"{groundArgs} (fun _ => rfl)"
  | some "multiset", false =>
      roots "destructorNormal_withDestructors_theory" "noCancel_withDestructors_theory"
        s!"_ _ _ _ (by decide)\n    {opacityProof}\n    (Tamalean.Metatheory.Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))"
  | some "multiset", true =>
      roots "destructorNormal_addGround_theory" "noCancel_addGround_theory"
        s!"{groundArgs}\n    {opacityProof}\n    (Tamalean.Metatheory.Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))"
  | some "xor", ground | some "diffie-hellman", ground =>
      swapAt s!"{theoryClass}.composable theorySymbols" ground
  | some other, ground =>
      if withoutPackage (some other) then
        cancel (if ground then
            s!"{theoryClass}.destructorNormal_addGround theorySymbols destructors groundRules \
              _ _ _\n    {opacityProof} (by decide) (by decide)"
          else s!"Tamalean.Engine.GTheory.destructorNormal_of_swapAtEach \
            ({theoryClass}.rtheory theorySymbols) destructors _ _\n    {opacityProof} \
            (by decide) ({theoryClass}.swapAtEach theorySymbols)")
      else .error s!"the swap of stuck terms has no law for the equational builtin `{other}`"

/-- **The requirements of the swap of stuck terms** (`DestructorConstructions.Requirements`), the
bridge's internal step from the split attacker with a construction rule for every destructor to
the registry's: `{registry}DestructorConstructions`, with the carrier's laws from
`destructorLawProofs` (`theory`, `ground`).  Its check (`DestructorConstructions.okB`) is read off
the registry's shape, the default attacker's rules and then protocol rules (`okB_of_default`),
and the kernel decides what is left, which reads the protocol rules and the destructor equations
only (`okRestB`).  A carrier over a cancelling theory takes the model's normal-construction
evidence, which must have been declared.  Elaborated synchronously, so that a failure is caught
here; then the requirements that fail (`DestructorConstructions.checks`), evaluated by the
compiled code, are the reason.  Returns `none` where it declared the requirements, else the
reason it did not. -/
def emitDestructorConstructions (registry : String) (theory : Option String) (ground : Bool) :
    CommandElabM (Option String) := do
  let .ok (normal, origin) := destructorLawProofs theory ground registry
    | return (match destructorLawProofs theory ground registry with
        | .error why => some why
        | .ok _ => some "no proofs")
  let cancels := theory == some "xor" || theory == some "diffie-hellman" || withoutPackage theory
  let evidence := s!"{registry}NormalConstruction"
  if cancels && !(← getEnv).contains ((← getCurrNamespace) ++ evidence.toName) then
    let what := if suppliedTheory? theory then s!"the theory `{theory.getD ""}`"
      else s!"the equational builtin `{theory.getD ""}`"
    return some s!"the model has {what}, whose \
      constructions cancel, and the frontend has no normal-construction evidence for it \
      (`{evidence}`), which says where the attacker's knowledge comes from"
  let name := s!"{registry}DestructorConstructions"
  -- the check: read off the registry's shape with what is left of it decided by the kernel, or,
  -- should that not elaborate, the whole of it decided by the kernel
  let okProofs := ["Tamalean.Metatheory.DestructorConstructions.okB_of_default rfl rfl (by decide +kernel)",
    "by decide +kernel"]
  let mut ok := false
  for okProof in okProofs do
    unless ok do
      ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
        s!"def {name} : Tamalean.Metatheory.DestructorConstructions.Requirements {registry} where\n" ++
        "  destructors := destructors\n" ++
        s!"  ok := {okProof}\n" ++
        s!"  normal := {normal}\n" ++
        s!"  origin := {origin}")
  if ok then return none
  let failed : List String ← do
    try
      liftTermElabM do
        evalStrings (← elabGenerated s!"((Tamalean.Metatheory.DestructorConstructions.checks \
          {registry} destructors).filter (!·.2)).map (·.1)")
    catch _ => pure []
  return some (if failed.isEmpty then
      "the frontend could not prove the requirements of the swap of stuck terms"
    else "the model fails these of the requirements of the swap of stuck terms: " ++
      "; ".intercalate failed)

/-- The proof that the carrier of a model over multiset union does not cancel
(`GTheory.NoCancel`), with ground equations in the layer too (`ground`), as `destructorLawProofs`
gives it to the origin of the attacker's knowledge; `none` for another theory. -/
def unionNoCancelProof (theory : Option String) (ground : Bool) : Option String :=
  let groundArgs := "_ _ _ _ _ _ (by decide) (by decide)"
  match theory, ground with
  | some "multiset", false => some ("Tamalean.Engine.GTheory.noCancel_withDestructors_theory \
      _ _ _ _ (by decide) " ++ opacityProof ++ " (Tamalean.Metatheory.Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))")
  | some "multiset", true => some (s!"Tamalean.Engine.GTheory.noCancel_addGround_theory \
      {groundArgs} " ++ opacityProof ++ " (Tamalean.Metatheory.Theories.SymbolNormalizer.unionAt_of_acOnly _ (by decide))")
  | _, _ => none

/-- **The requirements of the bridge from the textbook attacker** (`TextbookRequirements`), as the
instance the tactics find: `{registry}Textbook`, with the kernel's check of the model's rules
(`TextbookAttacker.okB`), the union laws (`TextbookAttacker.UnionLaws`: no union, decided by the
kernel, or over multiset union the laws, from the carrier's lemmas the swap of stuck terms reads
too), and the requirements of the swap of stuck terms (`emitDestructorConstructions`).  Elaborated
synchronously, so that a failure is caught here; the model then gets the reason as its
`TextbookDiagnostic` instead.

A model over a theory without a criteria package of its own gets no normal-construction evidence
with its table's slices (`emitTheoryParts`), only with the module's criteria where their checks
pass (`emitModuleCriteria`); the origin of the attacker's knowledge reads it, so where it is
missing it is declared here, on its own, from the theory's layer-atom law
(`emitNormalConstruction`, `normalProofsOf`). -/
def emitTextbook (registry : String) (theory : Option String) (ground : Bool) :
    CommandElabM Unit := do
  if withoutPackage theory then
    let (base, law) := baseLayerLaw theory
    unless (← getEnv).contains ((← getCurrNamespace) ++ s!"{registry}NormalConstruction".toName) do
      discard <| emitNormalConstruction registry (normalProofsOf base law ground)
  if let some why ← emitDestructorConstructions registry theory ground then
    noTextbook registry s!"the bridge's swap of stuck terms has no requirements: {why}"
    return
  let unions ← match theory, unionProofs theory "rtheory" ground,
      unionNoCancelProof theory ground with
    | some "multiset", some (head, carrier), some noCancel =>
        -- the carrier's proof on one line, in a tactic block written on one line
        let carrier := " ".intercalate ((carrier.splitOn "\n").map (·.trimAscii.toString))
        pure (s!"Or.inr ⟨destructors, by decide +kernel,\n" ++
          s!"    {registry}DestructorConstructions.normal,\n" ++
          s!"    fun _ hu => by rw [show Tamalean.Engine.ModuloTheory.unionSymbols {registry} = \
            [{head}] by decide +kernel, List.mem_singleton] at hu; subst hu; exact {carrier},\n" ++
          s!"    {noCancel}⟩")
    | some "multiset", _, _ =>
        noTextbook registry "the frontend has no proof of the union laws for this carrier"
        return
    | _, _, _ => pure "Or.inl (by decide +kernel)"
  let ok ← tryEmitCmd (s!"set_option Elab.async false in\n" ++
    s!"instance {registry}Textbook : Tamalean.Metatheory.TextbookRequirements {registry} where\n" ++
    s!"  ok := Tamalean.Metatheory.SplitAttacker.okB_registry {modelImages} protocol_wf\n" ++
    s!"  unions := {unions}\n" ++
    s!"  requirements := {registry}DestructorConstructions")
  unless ok do
    noTextbook registry "the frontend could not prove the model's requirements for the bridge \
      from the textbook attacker: the check of its rules (`TextbookAttacker.okB`) or its union \
      laws (`TextbookAttacker.UnionLaws`)"

/-- **The twin the engine runs on**: the model's symbols in the order of its signature's list
(`symbols`, which the kernel checks against it), the signature over their positions
(`protocolSig`), the renaming to positions (`numbering`), the model's interpretation of its
theories renamed by it (`interpretation`) and the theories' images under it as a literal
(`images`), which rename back to the model's (`images_eq`, by the kernel).  `Fun` is the type of
the positions and `Fun.«f»` the position of `f`, as which messages print it (`delabTwinPosition`). -/
def emitNumbered : CommandElabM Unit := do
  let names ← liftTermElabM do
    evalStrings (← elabGenerated "modelSig.funSymbols.map modelSig.funName")
  emitCmd ("def symbols : List ModelFun := [" ++
    ", ".intercalate (names.map (s!"ModelFun.{ctorId ·}")) ++ "]")
  emitCmd "theorem symbols_eq : symbols = modelSig.funSymbols := by kernel_rfl"
  emitCmd "abbrev protocolSig : GProtocolSignature := Tamalean.Engine.numberedSig modelSig symbols"
  emitCmd ("abbrev numbering : SigMap modelSig protocolSig :=\n" ++
    "  Tamalean.Metatheory.SymbolRenaming.toNumbered symbols\n" ++
    "    (Tamalean.Metatheory.SymbolRenaming.mem_of_eq_funSymbols symbols_eq)")
  emitCmd ("abbrev interpretation : Tamalean.Engine.Interpretation theories protocolSig :=\n" ++
    "  (Tamalean.Engine.Interpretation.embed theories FA).rename numbering")
  emitCmd ("def images : List (Tamalean.Metatheory.SplitAttacker.TheoryImage protocolSig) :=\n" ++
    "  kernel_literal% Tamalean.Metatheory.SplitAttacker.images interpretation")
  emitCmd ("theorem images_eq : Tamalean.Metatheory.SplitAttacker.images\n" ++
    "    (Tamalean.Engine.Interpretation.embed theories FA) =\n" ++
    "    images.map (·.rename (Tamalean.Metatheory.SymbolRenaming.ofNumbered symbols)) := \
      by kernel_rfl")
  emitCmd "abbrev Fun : Type := protocolSig.FunSym"
  emitCmd "namespace Fun"
  for f in names, k in [0:names.length] do
    emitCmd s!"abbrev {ctorId f} : Fun := Fin.mk {k} (by decide)"
  emitCmd "end Fun"

open PrettyPrinter.Delaborator SubExpr in
/-- **A position of a generated model's twin prints as the model's constant** `NS.Fun.«f»`: the
position `k` below `List.length NS.symbols` (`emitNumbered`), `f` the name of the symbol there. -/
@[delab app.Fin.mk]
def delabTwinPosition : Delab := do
  let_expr Fin.mk n k _ := ← getExpr | failure
  let some k := k.nat? <|> k.rawNatLit? | failure
  let_expr List.length _ l := n.consumeMData | failure
  let .const c _ := l.consumeMData | failure
  let some v := ((← getEnv).find? c).bind (·.value?) | failure
  let mut rest := v
  for _ in [0:k] do
    let_expr List.cons _ _ tl := rest | failure
    rest := tl
  let_expr List.cons _ sym _ := rest | failure
  let .lit (.strVal f) ← (try Meta.whnfD (← Meta.mkAppOptM ``GTermSignature.funName #[none, sym])
    catch _ => failure) | failure
  let fc := (c.getPrefix.str "Fun").str f
  unless (← getEnv).contains fc do failure
  return mkIdent (← unresolveNameGlobal fc)

/-- The codes of the theories of the list (`SplitAttacker.Coded`): a builtin's position in
`SplitAttacker.builtins`, read off its definition, or `none`. -/
def theoryCodes (theoryList : Array String) : CommandElabM String := do
  let some v := ((← getEnv).find? ``Tamalean.Engine.SplitAttacker.builtins).bind (·.value?)
    | throwError "tamarin_theory: `SplitAttacker.builtins` has no definition"
  let order := ((v.listLit?.map (·.2)).getD []).filterMap (·.constName?) |>.map toString
  let code (t : String) : String := match order.idxOf? t with
    | some i => s!"some {i}"
    | none => "none"
  return "[" ++ ", ".intercalate (theoryList.toList.map code) ++ "]"

/-- **The model.**  `model` is what the theory states: its theories (`theories`), its protocol
rules and its restrictions, against the Dolev–Yao attacker (`DYModel`), with its well-formedness
decided by the kernel.  It is reducible, so that the instances over `protocolSig` serve the split
attacker's statements over the twin of `Model.sig model.theories FA`.  The twin's rules
(`protocolRules`) and restrictions rename back to the model's (`protocolRules_eq`,
`restrictions_eq`, by the kernel).  `images` are the images under `interpretation`
(`images_interpretation`).  `model_sharing` and `model_layersOk` are the conditions under which
its equations form the destructor layer (`emitDestructors`): from the theories' `codes`
(`model_codes`), the kernel decides the pairs and the checks that involve a theory other than a
builtin. -/
def emitModel (ruleNames : Array String) (restricted : Bool) (codes : String) :
    CommandElabM Unit := do
  let names (ns : String) := ", ".intercalate (ruleNames.toList.map (ns ++ ·))
  emitCmd ("@[reducible] def model : Tamalean.Spec.DYModel FA where\n" ++
    "  theories := theories\n" ++
    s!"  protocolRules := [{names "ModelRule."}]\n" ++
    (if restricted then "  restrictions := modelRestrictions\n" else "") ++
    "  signature_wf := by decide +kernel\n" ++
    "  equations_wf := by decide +kernel\n" ++
    "  restrictions_wf := by decide +kernel\n" ++
    "  protocol_wf := by decide +kernel")
  -- the twin's rules and restrictions, which rename back to the model's (by the kernel)
  let ofNumbered := "(Tamalean.Metatheory.SymbolRenaming.ofNumbered symbols)"
  emitCmd s!"def protocolRules : List (GLawfulProtocolRule protocolSig) := [{names ""}]"
  emitCmd ("theorem protocolRules_eq :\n" ++
    s!"    model.protocolRules = protocolRules.map (·.rename {ofNumbered}) := by kernel_rfl")
  if restricted then
    emitCmd ("theorem restrictions_eq : model.restrictions =\n" ++
      s!"    restrictions.map (Tamalean.Metatheory.SymbolRenaming.formula {ofNumbered}) := \
        by kernel_rfl")
  emitCmd ("theorem protocol_wf : protocolRules.all (fun lr => decide (lr.role = .protocol)) = \
    true :=\n  Tamalean.Metatheory.SplitAttacker.protocol_wf_numbered model protocolRules_eq")
  emitCmd ("theorem images_interpretation : " ++
    s!"Tamalean.Metatheory.SplitAttacker.images {modelInterp} = {modelImages} :=\n" ++
    "  Tamalean.Metatheory.SplitAttacker.images_numberedInterp model symbols_eq images_eq")
  emitCmd ("theorem model_codes : (theories.zip " ++ codes ++ ").map " ++
    "Tamalean.Engine.SplitAttacker.Coded.theory = theories := by kernel_rfl")
  emitCmd ("theorem model_sharing :\n" ++
    "    Tamalean.Engine.SplitAttacker.SharesOnlyConstructors theories :=\n" ++
    "  Tamalean.Engine.SplitAttacker.sharesOnlyConstructors_of_coded model_codes\n" ++
    "    (by decide +kernel)")
  emitCmd ("theorem model_layersOk : Tamalean.Engine.SplitAttacker.LayersOk theories :=\n" ++
    "  Tamalean.Engine.SplitAttacker.layersOk_of_coded model_codes (by decide +kernel)")

/-- The arguments under which the model's layers come from sharing
(`SplitAttacker.destructorsOf`): its images, the numbering's left inverse, and the conditions. -/
def sharingArgs : String :=
  "images_interpretation (Tamalean.Metatheory.SymbolRenaming.ofNumbered_toNumbered _) " ++
    "model_sharing model_layersOk"

/-- **The destructors, from the theory.**  The model's destructor equations and their layer
(`destructors`, from the theories' images by `SplitAttacker.destructorsOf`), an instance, from
which the engine reads the destructors (`Destructors`, `DestructorRules.instDestructors`): the
heads of the layer's equations.  The signature does not name them.  The equations are valid rewrite
rules for these destructors (`GRewriteRule.valid`, by `rfl`), and the attacker's deconstruction
rules are theirs (`axioms`).  Every equation of a layer is a destructor equation or a ground one
(`model_wellKinded`), by sharing and the layers' checks.  The registry, emitted later, is the
twin's split attacker, `SplitAttacker.registry` at `images` and the twin's rules: the default
attacker's rules for the model's destructor equations, theory symbols and union symbols, then the
protocol rules, with its flag that every rule is constructor-only: the engine's check of the
model's rules against the destructors it infers from the model's theory
(`SplitAttacker.protocolConstructorOnly`), which rule validity does not ask. -/
def emitDestructors (axiomDefs : Array (String × String)) : CommandElabM Unit := do
  for (_, axDef) in axiomDefs do emitCmd axDef
  let axiomNames := String.intercalate ", " (axiomDefs.toList.map (·.1))
  emitCmd ("instance destructors : DestructorRules protocolSig.toGTermSignature :=\n" ++
    s!"  Tamalean.Metatheory.SplitAttacker.destructorsOf {sharingArgs} [{axiomNames}]")
  let lawfulAxioms := String.intercalate ", " (axiomDefs.toList.map fun (n, _) => s!"⟨{n}, rfl⟩")
  emitCmd s!"def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) := [{lawfulAxioms}]"
  emitCmd ("theorem model_wellKinded : " ++
    s!"Tamalean.Metatheory.SplitAttacker.wellKinded {modelImages} = true :=\n" ++
    s!"  Tamalean.Metatheory.SplitAttacker.wellKinded_of_layers {sharingArgs}\n" ++
    "    Tamalean.Metatheory.SplitAttacker.destructorsOf_rules")

/-- The proof that the layer `sub` names leaves the base rewrite theory alone (`DisjointFrom`):
from sharing and the layers' checks, given the kernel's check over the twin's symbols that the
base moves only base theories' symbols. -/
def disjointProof (sub : String) : String :=
  s!"(Tamalean.Metatheory.SplitAttacker.disjointFrom_of_layers {sharingArgs}\n" ++
    s!"      Tamalean.Metatheory.SplitAttacker.{sub}\n" ++
    "      (Tamalean.Metatheory.SplitAttacker.movesOnlyBase_of_check\n" ++
    "        (Tamalean.Metatheory.SymbolRenaming.ofNumbered_toNumbered _) (by decide +kernel)))"

/-- The proof of the construction laws (`GTheory.ConstructionLaws`) that fresh names'
requirements take, for the carrier of a model with ground equations: the layer of all its
equations over a base argument-wise at every constructor (`opacityProof`), whose right-hand sides
at constructors are public constants or nullary constructors
(`RTheory.withDestructors_constructionLaws`).  Over a builtin the base is not argument-wise at the
builtin's symbols, the proof does not elaborate, and the model has no fresh names. -/
def groundLaws : String :=
  "Tamalean.Engine.RTheory.withDestructors_constructionLaws _ equationRules _ _\n" ++
    s!"    {opacityProof} (by decide)"

/-- **A model with ground equations.**  The theory is the builtin with all the model's equations
in one layer (`RTheory.withDestructors`): its destructor equations (`destructors`) and its ground
ones (`groundRules`), together `equationRules`, as Tamarin has one class of subterm-convergent
equations.  `rtheory` and `registry` are the model, over the whole theory; there is no second
model without the ground equations, as Tamarin has one theory with all of a model's equations.

The registry gets its `ModuloTheory`, `RegistryEvidence` and `HasRedundancyCriteria` instances.
The ground equations are neither destructors nor `axioms` (so they give no destruction rule), and
their symbols keep their construction rules, as in Tamarin.  Every side condition of the layer is
given by sharing and the layers' checks. -/
def emitGroundModel (tables : Tables) (groundDefs : Array (String × String))
    (ruleNames : String) (restricted : Bool) : CommandElabM Unit := do
  for (_, axDef) in groundDefs do emitCmd axDef
  emitCmd ("def groundRules : GroundRules protocolSig.toGTermSignature :=\n" ++
    s!"  Tamalean.Metatheory.SplitAttacker.groundRulesOf {sharingArgs} [" ++
    String.intercalate ", " (groundDefs.toList.map (·.1)) ++ "]")
  let (base, composable) := baseRTheory tables.theory
  emitCmd ("abbrev equationRules : DestructorRules protocolSig.toGTermSignature :=\n" ++
    "  destructors.addGround groundRules Tamalean.Metatheory.SplitAttacker.heads_of_layers")
  emitCmd ("def rtheory : RTheory protocolSig.toGTermSignature :=\n" ++
    s!"  RTheory.withDestructors ({base}) equationRules ({composable})\n    " ++
    disjointProof "addGround_sub")
  emitCmd s!"abbrev registry : GRuleRegistry protocolSig := {splitRegistry}"
  emitModelTheory "GTheory.ofRTheory rtheory" tables.baseConst
  let thys := theorySymbolsName tables
  -- the facts about the registry's rules, proved once from its shape
  emitRegistryFacts "registry" ruleNames thys
  -- the theory's facts for the leaf tactics
  emitLeafTheory tables.theory "registry" (ground := true)
  -- the laws of the carrier that the completeness proofs read
  emitCarrierLaws "registry" tables.theory (layerRules true)
  -- what the progress cases at the ground equations' heads read of the carrier
  emitGroundHeads tables.theory
  let criteria ← emitCriteriaOrWhy "registry" tables.theory tables.baseConst (ground := true) <|
    emitRedundancyCriteria "registry"
    "Tamalean.Engine.RTheory.withDestructors_keepsArgwiseRoots _ equationRules _ _ \
      (by decide +kernel)" (normalProofs tables.theory (ground := true))
    (unionProofs tables.theory "rtheory" (ground := true))
    (emitNormalDeduction "registry" tables.theory (ground := true)) groundLaws (ground := true)
  -- Graph sources: the source table and the table of premise goals, for a model without an
  -- equational builtin, whose carrier is a destructor layer with ground equations (the ground
  -- equations bring no deconstruction rule, so the chains are its destructor equations'), and
  -- the tables with the criteria over Diffie–Hellman or xor, where normal deduction ends the
  -- chains; over every trace, the exposure analysis after them, over a theory with a layer-atom
  -- law, and over multiset union, the exposure analysis with its union; each over the layer of all
  -- the model's equations.
  let deduction := (normalProofs tables.theory).isSome
  -- the theory the source of fresh names rests on, with its layer-atom law
  -- (`Exposure.graphSource_extendsOn_theoryNorm`); multiset union's analysis is the one with its
  -- union (`exposureProofs`)
  let exposure ← if tables.theory == some "multiset" then pure [] else
    let (base, law) := baseLayerLaw tables.theory
    emitTheoryExposureSource "registry" base law (layerRules true)
  emitSourceTables "registry" (underCriteria := criteria) (deduction := deduction)
    (exposure := exposure)
  if let (some proofs, some (head, carrier)) :=
      (exposureProofs tables.theory (layerRules true),
        unionProofs tables.theory "rtheory" (ground := true)) then
    emitExposureSources "registry" s!"[{head}]" proofs carrier (layer := layerRules true)
  -- The requirements of the bridge from the textbook attacker, over the carrier with the ground
  -- equations.
  emitTextbook "registry" tables.theory (ground := true)
  -- The model's bridges, from its lemmas to the statements the tactics prove.
  emitModelBridges restricted
  -- The symbol tables and the leaf facts, evaluated once for the tactics.
  emitCmd "record_registry registry"

/-- The equations a theory states, in order: its layers', in the order of its theory list
(`Tables.builtinEqs`), then its `equations:` items'.  A restatement among the items comes after
the equation it restates and is dropped (`elabTheory`). -/
def theoryEquations (items : Array Syntax) : GenM (Array Syntax) := do
  let mut eqs := (← get).builtinEqs
  for it in items do
    if it.getKind == ``itemEqs then eqs := eqs ++ it[2].getSepArgs
  return eqs

/-- **A theory the model supplies** (`with_theories [T]`): `T` is a constant of type
`Tamalean.Spec.Theory`, which the model's theory list holds as it is; the frontend reads it by
evaluating `theorySummary`.  Of a base theory it also reads the structure of symbols `S` of its
engine implementation (`TheoryImpl T S`), at which it finds the normalizer
(`NormalizedEquationalTheory S`).  A base theory with attacker rules is not supported yet. -/
def readSupplied (T : Syntax) : CommandElabM (Name × TheoryInfo × Option Name) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo T
  unless (← getConstInfo n).type.isConstOf ``Tamalean.Spec.Theory do
    throwErrorAt T "tamarin_theory: `{n}` is not a theory: `with_theories` takes constants of \
      type `Tamalean.Spec.Theory`"
  let info := TheoryInfo.ofLines (← liftTermElabM do
    evalStrings (← elabGenerated s!"Tamalean.Engine.Frontend.theorySummary {n}"))
  if info.layer then return (n, info, none)
  unless info.rules.isEmpty do
    throwErrorAt T "tamarin_theory: `{n}` has attacker rules, which a theory the model supplies \
      may not have yet"
  let S? ← liftTermElabM do
    try
      let e ← Term.withoutErrToSorry <| elabGenerated s!"Tamalean.Engine.TheoryImpl.symbolsIn \
        (T := {n}) (Tamalean.Spec.Theory.embed (theories := [{n}]) Tamalean.Spec.FASig.none \
          (List.mem_singleton_self _))"
      return (← Meta.whnfR (← Meta.inferType e)).getAppFn.constName?
    catch _ => return none
  let some S := S? | throwErrorAt T "tamarin_theory: `{n}` has no engine implementation: \
    declare an instance of `Tamalean.Engine.TheoryImpl {n} S`, as the builtins have \
    (`Tamalean/Engine/Theory/Builtins.lean`)"
  let found ← liftTermElabM do
    try
      discard <| Term.withoutErrToSorry <| elabGenerated s!"(inferInstance : {theoryClass} {S})"
      return true
    catch _ => return false
  unless found do
    throwErrorAt T "tamarin_theory: `{n}` has no normalizer: declare an instance of \
      `{theoryClass} {S}`"
  return (n, info, some S)

/-- **A base theory's table gives each of its symbols search moves**, or the model is rejected at
`ref`, naming each entry that gives none and why (`SymbolNormalizer.withoutMoves`).  The moves are
computed from the entries alone, so the table is read at the theory's own signature. -/
def checkTableMoves (c : Name) (ref : Syntax) : CommandElabM Unit := do
  let sig := s!"(Tamalean.Spec.Model.sig [{c}] Tamalean.Spec.FASig.none)"
  let S := s!"(Tamalean.Engine.TheoryImpl.symbolsIn (T := {c}) (Tamalean.Spec.Theory.embed \
    (theories := [{c}]) Tamalean.Spec.FASig.none (List.mem_singleton_self _)))"
  let missing ← liftTermElabM do evalStrings (← elabGenerated
    s!"Tamalean.Engine.SymbolNormalizer.withoutMoves ({theoryClass}.table {S}) {sig}.funName")
  unless missing.isEmpty do
    throwErrorAt ref "tamarin_theory: the table of `{c}` gives these symbols no search moves: \
      {"; ".intercalate missing}.  Every entry of a table must give its symbol search moves, a \
      group's record or a table of variants computed from the entry."

/-- Emit `theorySymbols`: the base theory `c`'s symbols as its engine implementation takes them
(`TheoryImpl.symbolsIn`), each symbol field the model's constant `Fun.«f»`. -/
def emitTheorySymbols (c : String) : CommandElabM Unit := do
  let src := s!"Tamalean.Engine.TheoryImpl.symbolsIn (T := {c}) \
    ({modelInterp}.map (T := {c}) (by simp [theories]))"
  let (S, fields) ← liftTermElabM do
    let e ← elabGenerated src
    let some S := (← Meta.whnfR (← Meta.inferType e)).getAppFn.constName?
      | throwError "tamarin_theory: the symbols of `{c}` are not a structure"
    let funSym ← elabGenerated "protocolSig.FunSym"
    let mut fields := #[]
    for f in getStructureFieldsFlattened (← getEnv) S (includeSubobjectFields := false) do
      if ← Meta.isDefEq (← Meta.inferType (← Meta.mkProjection e f)) funSym then
        fields := fields.push f
    let names ← evalStrings (← elabGenerated ("[" ++ ", ".intercalate
      (fields.toList.map fun f => s!"protocolSig.funName ({src}).{f}") ++ "]"))
    return (S, fields.toList.zip names)
  emitCmd (s!"def theorySymbols : {S} protocolSig.toGTermSignature :=\n  \{ {src} with " ++
    ", ".intercalate (fields.map fun (f, n) => s!"{f} := Fun.{ctorId n}") ++ " }")

/-- **Constructor sharing and the layers' own checks** (`SplitAttacker.SharesOnlyConstructors`,
`SplitAttacker.LayersOk`), which the model's proofs decide: evaluated on the theory list, for a
message that names the symbol and the theories. -/
def checkSharing : GenM Unit := do
  let t ← get
  let ts := "[" ++ ", ".intercalate t.theoryList.toList ++ "]"
  let eval (fn : String) : GenM (List String) := liftTermElabM do
    evalStrings (← elabGenerated s!"Tamalean.Engine.SplitAttacker.{fn} {ts}")
  let label (i : String) : String × Bool := t.theoryLabels.getD i.toNat! ("a theory", true)
  if let [f, i, j] := ((← eval "sharingClashes").headD "").splitOn " " then
    let (li, layerI) := label i
    let (lj, layerJ) := label j
    let defined := if layerI then s!"heads an equation of {li}" else s!"is a symbol of {li}"
    let occurs := if layerJ then s!"occurs in an equation of {lj}" else s!"is a symbol of {lj}"
    throwError "tamarin_theory: `{f}` {defined} and {occurs}; theories may share constructors, \
      but not a symbol that one of them defines"
  match ((← eval "layerProblems").headD "").splitOn " " with
  | ["twice", f, i] => throwError "tamarin_theory: two equations for `{f}` in {(label i).1}; \
      the destructor layer takes one equation per head symbol"
  | ["below", f, i] => throwError "tamarin_theory: `{f}` heads an equation of {(label i).1} and \
      occurs below the root of one of its equations"
  | ["rule", i] => throwError "tamarin_theory: the equations of {(label i).1} are not rules of the \
      destructor layer"
  | _ => pure ()

/-- Read a theory's items (`tamitem` nodes) and emit the model in `namespace nm`: its facts and
actions, its theory list and signature, one constant per function symbol, one
`GLawfulProtocolRule` per rule, the equations, the model (`emitModel`), then the registry and what
the tactics read of it.  `relocate` turns an error raised while the items are read into the error
to report (the `.spthy` reader gives it the file's line and column); `warnAt` logs a warning
about the items; `restrictions` emits the model's restrictions, after its rules and before the
model, and says whether it did; `theories` are the theories the model supplies
(`with_theories`). -/
def elabTheory (nm : Name) (items : Array Syntax)
    (relocate : Exception → CommandElabM Exception := pure)
    (warnAt : Syntax → MessageData → CommandElabM Unit := fun stx msg => logWarningAt stx msg)
    (restrictions : Tables → CommandElabM Bool := fun _ => pure false)
    (theories : Array Syntax := #[]) :
    CommandElabM Tables := do
  let supplied ← theories.mapM readSupplied
  let gen : GenM (Array (String × Array String × Array String) × Array (String × String) ×
      Array (String × String) × Array String) := do
    -- **The theory list**: pairing, which every model has, as in Tamarin; the theories the model
    -- supplies and its builtins, each once; then its own `functions:` and `equations:`.  A theory's
    -- declarations are the model's, its layer's equations are read as the model's own are, and
    -- there is at most one base theory.
    let addTheory (label : String) (c : Name) (info : TheoryInfo) (ref : Syntax)
        (base : String) (S? : Option Name := none) : GenM Unit := do
      unless info.layer do
        if (← get).theory.isSome then
          throwErrorAt ref "tamarin_theory: {label} cannot be combined with \
            {(← get).baseName}: at most one equational theory per model (combining their \
            certificates is future work)"
      for (f, n) in info.decls do declareFun f n ref
      if info.layer then
        let mut eqs := #[]
        for e in info.equations do eqs := eqs.push (← parseEquation e)
        modify fun t => { t with builtinEqs := t.builtinEqs ++ eqs }
      else
        checkTableMoves c ref
        modify fun t => { t with
          theory := some base, baseConst := some c.toString
          supplied := S?.map fun S => { theory := c, symbols := S, info }
          baseDecls := info.decls.map (·.1)
          deconstructed := info.deconstructed }
      modify fun t => { t with theoryList := t.theoryList.push c.toString
                               theoryLabels := t.theoryLabels.push (label, info.layer) }
    addTheory "pairing" pairingTheory.1 (.ofLines (theorySummary pairingTheory.2)) .missing ""
    for T in theories, (c, info, S?) in supplied do
      if (← get).theoryList.contains c.toString then continue
      addTheory s!"the theory the model supplies, `{c}`" c info T c.toString S?
    for it in items do
      if it.getKind == ``itemBuiltin then
        for b in it[2].getSepArgs do
          let name := builtinNameOf b
          let some (c, T) := builtinTheory? name
            | throwErrorAt b "tamarin_theory: unsupported builtin `{name}` (supported: \
                {supportedBuiltins})"
          if (← get).builtins.contains name then continue
          addTheory s!"builtin `{name}`" c (.ofLines (theorySummary T)) b name
          modify fun t => { t with builtins := t.builtins.push name }
      else if it.getKind == ``itemFuncs then
        for fd in it[2].getSepArgs do
          let f := idName fd[0]
          declareFun f (fd[2].isNatLit?.getD 0) fd[0]
          unless (← get).ownDecls.contains f do
            modify fun t => { t with ownDecls := t.ownDecls.push f }
    let mut ruleDefs : Array (String × Array String × Array String) := #[]
    for it in items do
      if it.getKind == ``itemRule then ruleDefs := ruleDefs.push (← genRule it[0])
    let mut axiomDefs : Array (String × String) := #[]
    let mut groundDefs : Array (String × String) := #[]
    -- the model's own equations, each once, as its own theory lists them
    let mut own : Array String := #[]
    -- per head: the text of its equations, to recognize restatements
    let mut seen : Std.HashMap String (Array String) := {}
    let layerCount := (← get).builtinEqs.size
    let eqs ← theoryEquations items
    for eq in eqs, idx in [0:eqs.size] do
      modify fun t => { t with usedSyms := #[] }
      let (kind, axName, axDef, pair) ← genEq eq[0] eq[2]
      let f := idName eq[0][0]
      -- the same equation again (up to renaming its variables): Tamarin accepts it
      if (seen.getD f #[]).contains axDef then continue
      seen := seen.insert f ((seen.getD f #[]).push axDef)
      if idx ≥ layerCount then
        own := own.push pair
        -- the symbols of the model's own equations are its own theory's too
        for g in (← get).usedSyms do
          unless (← get).ownDecls.contains g do
            modify fun t => { t with ownDecls := t.ownDecls.push g }
      if kind == .ground then
        groundDefs := groundDefs.push (axName, axDef)
        modify fun t => { t with groundHeads := t.groundHeads.insert f }
      else axiomDefs := axiomDefs.push (axName, axDef)
    -- Tamalean's protocol rules are constructor-only: a destructor application in a rule
    -- would be a stuck term, which the engine's check of the registry rejects
    -- (`SplitAttacker.registry`); rule validity admits it, as Tamarin does.  Say so clearly.
    let dests := (← get).destructors
    for it in items do
      if it.getKind == ``itemRule then
        for app in collectKind ``appT it[0] do
          let f := idName app[0]
          if dests.contains f then
            throwErrorAt app[0] "tamarin_theory: rule `{it[0][1].getId}` applies the \
              destructor `{f}`; Tamalean's protocol rules are constructor-only (match the \
              message's structure in a premise instead)"
    -- the model's own theory, unless it declares nothing
    let t ← get
    unless t.ownDecls.isEmpty do
      let decls := ", ".intercalate
        (t.ownDecls.toList.map fun f => s!"⟨{f.quote}, {t.funArity.getD f 0}⟩")
      let ownTheory := s!"Tamalean.Spec.Theories.ConstructorSystem.theory [{decls}]\n      [" ++
        ", ".intercalate own.toList ++ "]"
      set { t with theoryList := t.theoryList.push ownTheory
                   theoryLabels := t.theoryLabels.push ("the model's own theory", true) }
    checkSharing
    return (ruleDefs, axiomDefs, groundDefs, own)
  let ((ruleDefs, axiomDefs, groundDefs, _), tables) ←
    try gen.run { warnAt } catch ex => throw (← relocate ex)
  emitCmd s!"namespace {nm}"
  emitCmd "open Tamalean.Metatheory Tamalean.Engine Tamalean.Spec"
  emitCmd s!"inductive Fact {sanitizeCtors tables.factOrder} deriving DecidableEq"
  emitCmd s!"inductive Action {sanitizeCtors tables.actOrder} deriving DecidableEq"
  emitCmd (genFA tables)
  -- **The theories and the signature**: a function symbol is a declaration of the model's
  -- theories, with a proof (`Model.sig`); `ModelFun` is their type and `ModelFun.«f»` the symbol
  -- `f`, its proof by position (`kernel_mem`).  The engine runs on the twin over their positions
  -- (`emitNumbered`).
  emitCmd ("def theories : List Tamalean.Spec.Theory :=\n  [" ++
    ",\n    ".intercalate tables.theoryList.toList ++ "]")
  emitCmd "abbrev modelSig : GProtocolSignature := Tamalean.Spec.Model.sig theories FA"
  emitCmd "abbrev ModelFun : Type := modelSig.FunSym"
  emitCmd "namespace ModelFun"
  for f in tables.funOrder do
    emitCmd s!"abbrev {ctorId f} : ModelFun := \
      ⟨⟨{f.quote}, {tables.funArity.getD f 0}⟩, by kernel_mem⟩"
  emitCmd "end ModelFun"
  emitNumbered
  for (_, twin, own) in ruleDefs do
    for c in own do emitCmd c
    for c in twin do emitCmd c
  let ruleNames := String.intercalate ", " (ruleDefs.toList.map (·.1))
  let ruleIds := ruleDefs.map (·.1)
  -- **The base theory's symbols reach the attacker.**  Under a base theory with cancellation
  -- (`diffie-hellman`, `xor`) the default attacker also gets the theory-deconstruction rules
  -- `[KD xᵢ, KU xⱼ (j ≠ i)] --> [KD f(…)]` for its symbols (`AttackerRules.kdTheoryRule`:
  -- Tamarin's `d_exp`/`d_xor`).  A union symbol (`multiset`'s) gets the union deconstruction
  -- `[KD (x ++ y)] --> [KD x]` (`AttackerRules.kdUnionRule`: Tamarin's `d_union`) and no
  -- theory-deconstruction rule, as in Tamarin.  The registry computes them from the model's
  -- theories (`SplitAttacker.theorySymbols`, `unionSymbols`); `builtinSymbols` names the former
  -- for the registry's facts (`emitRegistryFacts`), and `theorySymbols` names the base theory's
  -- symbols as its engine implementation takes them (`emitTheorySymbols`).
  unless tables.deconstructed.isEmpty do
    emitCmd ("def builtinSymbols : List Fun := [" ++
      String.intercalate ", " (tables.deconstructed.toList.map (s!"Fun.{ctorId ·}")) ++ "]")
  if let some c := tables.baseConst then emitTheorySymbols c
  -- **The model's equational theory.**  The base theory below, the layers' equations (implicit
  -- pairing's, the builtins' and the model's own) on top (`RTheory.withDestructors`): `E` is the
  -- union, and one certificate covers it.  Pairing guarantees that there are destructor
  -- equations.  The theory's restrictions, then the model.
  let restricted ← restrictions tables
  emitModel ruleIds restricted (← theoryCodes tables.theoryList)
  emitDestructors axiomDefs
  -- A model with ground equations takes its own path (`emitGroundModel`).
  unless groundDefs.isEmpty do
    emitGroundModel tables groundDefs ruleNames restricted
    emitCmd s!"end {nm}"
    return tables
  let (base, composable) := baseRTheory tables.theory
  emitCmd ("def rtheory : RTheory protocolSig.toGTermSignature :=\n" ++
    s!"  RTheory.withDestructors ({base}) destructors ({composable})\n    " ++
    disjointProof "destructorsOf_sub")
  -- With no base theory the combined normalizer is *structural*: it fixes the atoms and is
  -- argument-wise at every non-destructor symbol.  That is what keeps the checker's reduction
  -- gates sharp (`ConstructorLaws.lean`).  Over a base theory the base is deliberately
  -- non-argwise (at `exp`/`mult`/`xor`), so the plain carrier is used and those models keep the
  -- conditional reductions they already had.
  let carrier :=
    if tables.theory.isNone then s!"GTheory.ofRTheoryCS rtheory\n    {opacityProof}"
    else "GTheory.ofRTheory rtheory"
  emitCmd s!"abbrev registry : GRuleRegistry protocolSig := {splitRegistry}"
  -- What this model's theorems are about: the equations.  The model's bridges take a lemma to
  -- `ModuloTheory.Holds registry.textbook φ`, whose instance is this one's (the textbook registry
  -- has the registry's equations), so without it there is no statement.
  -- Beside them, the normalizer the prover uses, and the proof that it decides the equations.
  emitModelTheory carrier tables.baseConst
  -- The facts about its rules that the proofs read, proved once from its shape.
  emitRegistryFacts "registry" ruleNames (theorySymbolsName tables)
  -- The theory's facts for the leaf tactics.
  emitLeafTheory tables.theory "registry"
  -- The laws of its carrier that the completeness proofs read.
  emitCarrierLaws "registry" tables.theory (layerRules false)
  -- Its redundancy criteria, for proof search.
  let criteria ← emitCriteriaOrWhy "registry" tables.theory tables.baseConst <|
    emitRedundancyCriteria "registry"
    (rootsProof tables.theory "rtheory") (normalProofs tables.theory)
    (unionProofs tables.theory "rtheory") (emitNormalDeduction "registry" tables.theory)
  -- Its graph sources: its source tables, where its theory is a destructor layer over free
  -- constructors; the table with its criteria over Diffie–Hellman or xor, where normal deduction
  -- ends the chains; over every trace, the exposure analysis's after them, over a theory with a
  -- layer-atom law (Diffie–Hellman, xor, none); the exposure analysis's with its union, for a model
  -- over multiset union.
  -- the theory the source of fresh names rests on, with its layer-atom law
  -- (`Exposure.graphSource_extendsOn_theoryNorm`); multiset union's analysis is the one with its
  -- union (`exposureProofs`)
  let exposure ← if tables.theory == some "multiset" then pure [] else
    let (base, law) := baseLayerLaw tables.theory
    emitTheoryExposureSource "registry" base law (layerRules false)
  emitSourceTables "registry" (underCriteria := criteria)
    (deduction := (normalProofs tables.theory).isSome) (exposure := exposure)
  if let (some proofs, some (head, carrier)) :=
      (exposureProofs tables.theory (layerRules false), unionProofs tables.theory "rtheory") then
    emitExposureSources "registry" s!"[{head}]" proofs carrier
  -- The requirements of the bridge from its textbook attacker, for the tactics.
  emitTextbook "registry" tables.theory (ground := false)
  -- The model's bridges, from its lemmas to the statements the tactics prove.
  emitModelBridges restricted
  -- The registry's symbol tables and leaf facts, evaluated once for the tactics.
  emitCmd "record_registry registry"
  emitCmd s!"end {nm}"
  return tables

elab_rules : command
  | `(command| tamarin_theory $nm:ident $[$w:withTheoriesClause]? $items:tamitem* end) => do
      discard <| elabTheory nm.getId (items.map (·.raw))
        (theories := (w.map (·.raw[2].getSepArgs)).getD #[])

end Tamalean.Engine.Frontend
