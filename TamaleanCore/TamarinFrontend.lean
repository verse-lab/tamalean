import TamaleanCore.Registry
import TamaleanCore.Attacker

/-!
# Embedded Tamarin frontend: `tamarin_theory … end`

A command that accepts near-verbatim Tamarin rule syntax and *generates* the Lean
protocol definition this framework expects: the `Fun`/`Fact`/`Action` symbol enums,
the `GProtocolSignature`, one `GProtocolRule`/`GLawfulProtocolRule` per rule, and the
`GRuleRegistry` (`defaultAttackerRules … ++ protocolRules`).

Lexical conventions (small deviations from `.spthy`, because `'` clashes with Lean):
* public constants use double quotes — `"g"`, `"1"` (Tamarin `'g'`, `'1'`);
* `~x` fresh variable, `$x` public variable, `x` message variable — as in Tamarin;
* `<a, b, c>` tuple (right-nested `pair`), `f(a, b)` application, `a ^ b` exponentiation;
* facts `Fr(t)`, `In(t)`, `Out(t)`, `!Persistent(a, b)`, `Linear(a, b)`;
* `rule Name: [prems] --[acts]-> [concls]` (or `-->` for no action facts).

Untrusted front-end: everything it emits is re-checked (`GProtocolRule.valid` by `rfl`)
exactly as a hand-written protocol would be.  Generated names live in `namespace <Name>`.

Slice status: terms/facts/actions/rules with fresh/pub/msg vars, tuples, application,
and exponentiation.  `let … in`, `functions:`/`equations:` headers, and destructor
axioms are not yet parsed (assumed: every symbol appears in a rule, no destructors).
-/

namespace TamaleanCore.Frontend

open Lean Lean.Elab Lean.Elab.Command

/-! ## Surface grammar -/

declare_syntax_cat tamt
declare_syntax_cat tamfact
declare_syntax_cat tamact
declare_syntax_cat tamrule
declare_syntax_cat tamletbind

syntax (name := letBind) ident " = " tamt : tamletbind   -- one `let` binding (inlined)

syntax:max (name := varT) ident : tamt                       -- variable
syntax:max (name := appT) ident noWs "(" tamt,* ")" : tamt   -- function application
syntax:max (name := freshT) "~" ident : tamt                 -- fresh variable
syntax:max (name := pubT) "%" ident : tamt                   -- public variable ($x in Tamarin;
                                                             -- `$` is Lean's antiquotation marker)
syntax:max (name := constT) str : tamt                       -- public constant
syntax:max (name := tupleT) "<" tamt,+ ">" : tamt            -- tuple → right-nested pair
syntax:60 (name := expT) tamt:61 " ^ " tamt:60 : tamt        -- exponentiation
syntax:10 (name := letT) "let " ident " = " tamt " in " tamt:10 : tamt  -- local `let` (inlined)

syntax (name := factStx) ("!")? ident noWs "(" tamt,* ")" : tamfact
syntax (name := actStx) ident noWs "(" tamt,* ")" : tamact

-- Arrows deviate from Tamarin's `-->` / `--[…]->`: a leading `--` starts a Lean
-- line comment, so we use `==>` (no action facts) and `-[…]->` (with action facts).
syntax (name := ruleNoActStx)
  "rule " ident ":" ("let " tamletbind+ "in ")? "[" tamfact,* "]" "==>" "[" tamfact,* "]" : tamrule
syntax (name := ruleActStx)
  "rule " ident ":" ("let " tamletbind+ "in ")? "[" tamfact,* "]" "-[" tamact,* "]->" "[" tamfact,* "]" : tamrule

declare_syntax_cat tamfuncdecl
declare_syntax_cat tameq
declare_syntax_cat tamitem

syntax (name := funcDeclStx) ident "/" num : tamfuncdecl        -- `sign/2`
syntax (name := eqStx) tamt " = " tamt : tameq                  -- `extract(sign(m,k)) = m`
syntax (name := itemFuncs) "functions:" tamfuncdecl,+ : tamitem
syntax (name := itemEqs) "equations:" tameq,+ : tamitem
syntax (name := itemRule) tamrule : tamitem

syntax (name := theoryStx) "tamarin_theory " ident tamitem* "end" : command

/-! ## Symbol collection -/

inductive VSort where | msg | fresh | pub
  deriving DecidableEq, Inhabited

structure Tables where
  funArity  : Std.HashMap String Nat := {}
  factInfo  : Std.HashMap String (Nat × Bool) := {}  -- (arity, persistent)
  actArity  : Std.HashMap String Nat := {}
  destructors : Std.HashSet String := {}             -- functions that head a rewrite axiom
  funOrder  : Array String := #[]
  factOrder : Array String := #[]
  actOrder  : Array String := #[]

abbrev GenM := StateT Tables CommandElabM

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

def noteFact (name : String) (arity : Nat) (persistent : Bool) : GenM Unit := do
  let t ← get
  match t.factInfo.get? name with
  | some (_, p) =>
      if persistent && !p then set { t with factInfo := t.factInfo.insert name (arity, true) }
  | none =>
      set { t with factInfo := t.factInfo.insert name (arity, persistent),
                   factOrder := t.factOrder.push name }

def noteAct (name : String) (arity : Nat) : GenM Unit := do
  let t ← get
  unless t.actArity.contains name do
    set { t with actArity := t.actArity.insert name arity, actOrder := t.actOrder.push name }

def noteDestructor (name : String) : GenM Unit :=
  modify fun t => { t with destructors := t.destructors.insert name }

/-! ## Variable-ordering pass (assign metavar ids + sorts) -/

/-- Fold every variable occurrence in a term (in left-to-right order) into `acc`,
tagging its sort; later occurrences upgrade `msg → fresh`/`pub`.  A `let`-bound name
is expanded into its definition rather than counted as a variable. -/
partial def foldVarsTerm (letMap : Std.HashMap String Syntax) (stx : Syntax)
    (acc : Array (String × VSort)) : Array (String × VSort) :=
  match stx.getKind with
  | ``varT   =>
      let name := stx[0].getId.toString
      match letMap.get? name with
      | some t => foldVarsTerm letMap t acc
      | none   => acc.push (name, .msg)
  | ``freshT => acc.push (stx[1].getId.toString, .fresh)
  | ``pubT   => acc.push (stx[1].getId.toString, .pub)
  | ``constT => acc
  | ``appT   => stx[2].getSepArgs.foldl (fun a s => foldVarsTerm letMap s a) acc
  | ``tupleT => stx[1].getSepArgs.foldl (fun a s => foldVarsTerm letMap s a) acc
  | ``expT   => foldVarsTerm letMap stx[2] (foldVarsTerm letMap stx[0] acc)
  | ``letT   => foldVarsTerm (letMap.insert stx[1].getId.toString stx[3]) stx[5] acc
  | _ => acc

def factArgs (stx : Syntax) : Array Syntax := stx[3].getSepArgs      -- [!]? ident ( args )
def actArgs  (stx : Syntax) : Array Syntax := stx[2].getSepArgs      -- ident ( args )

/-- From a rule's term list, produce the ordered parameter names, their id map, and
their sorts (first-occurrence order; sorts upgraded). -/
def orderVars (letMap : Std.HashMap String Syntax) (terms : Array Syntax) :
    Array String × Std.HashMap String Nat × Std.HashMap String VSort :=
  let occ := terms.foldl (fun a s => foldVarsTerm letMap s a) #[]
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

partial def genTerm (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  match stx.getKind with
  | ``varT   =>
      let name := stx[0].getId.toString
      match letMap.get? name with
      | some t => genTerm letMap vars t   -- inline the `let` binding
      | none =>
          let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
          return s!".metaVar ⟨{k}⟩"
  | ``freshT | ``pubT =>
      let name := stx[1].getId.toString
      let some k := vars.get? name | throwError "tamarin_theory: variable `{name}` not in scope"
      return s!".metaVar ⟨{k}⟩"
  | ``constT =>
      let s := stx[0].isStrLit?.getD ""
      return s!".concrete (.const {s.quote})"
  | ``appT =>
      let f := stx[0].getId.toString
      let args := stx[2].getSepArgs
      let argStrs ← args.mapM (genTerm letMap vars ·)
      noteFun f args.size
      return s!".func .{ctorId f} [{String.intercalate ", " argStrs.toList}]"
  | ``tupleT =>
      let elems := stx[1].getSepArgs
      noteFun "pair" 2
      let rec nest (i : Nat) : GenM String := do
        if i + 1 == elems.size then genTerm letMap vars elems[i]!
        else return s!".func .pair [{← genTerm letMap vars elems[i]!}, {← nest (i + 1)}]"
      nest 0
  | ``expT =>
      noteFun "exp" 2
      return s!".func .exp [{← genTerm letMap vars stx[0]}, {← genTerm letMap vars stx[2]}]"
  | ``letT =>   -- `let x = t in body`: bind `x → t` and generate the body
      genTerm (letMap.insert stx[1].getId.toString stx[3]) vars stx[5]
  | k => throwError "tamarin_theory: unsupported term (kind {k}): {stx}"

def genFact (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  let name := stx[1].getId.toString
  let persistent := stx[0].getArgs.size != 0
  let args := factArgs stx
  let argStrs ← args.mapM (genTerm letMap vars ·)
  match name with
  | "Fr"  => return s!".Fr ({argStrs[0]!})"
  | "In"  => return s!".In ({argStrs[0]!})"
  | "Out" => return s!".Out ({argStrs[0]!})"
  | _ =>
      noteFact name args.size persistent
      return s!".ProtoFact .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

def genAction (letMap : Std.HashMap String Syntax) (vars : Std.HashMap String Nat)
    (stx : Syntax) : GenM String := do
  let name := stx[0].getId.toString
  let args := actArgs stx
  let argStrs ← args.mapM (genTerm letMap vars ·)
  noteAct name args.size
  return s!".ProtoAction .{ctorId name} [{String.intercalate ", " argStrs.toList}]"

/-- Collect every node of a given kind in a syntax tree (used to find `let` binds). -/
partial def collectKind (k : SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  (if stx.getKind == k then #[stx] else #[]) ++
    stx.getArgs.foldl (fun acc a => acc ++ collectKind k a) #[]

/-- Generate the two `def`s for one rule: `(name, ruleDef, lawfulDef)`.  Child layout
(optional `let` block occupies slot 3): prems @5, acts @8 (action rules), concls @11/@9. -/
def genRule (stx : Syntax) : GenM (String × String × String) := do
  let isAct := stx.getKind == ``ruleActStx
  let name := stx[1].getId.toString
  -- `let name = term`  bindings are inlined (name → its definition's syntax)
  let letMap : Std.HashMap String Syntax := (collectKind ``letBind stx).foldl
    (fun m b => m.insert b[0].getId.toString b[2]) {}
  let prems := stx[5].getSepArgs
  let acts  := if isAct then stx[8].getSepArgs else #[]
  let concls := (if isAct then stx[11] else stx[9]).getSepArgs
  -- assign metavar ids from all term positions (with `let` names expanded)
  let allTerms := (prems.map factArgs).flatten ++ (acts.map actArgs).flatten ++ (concls.map factArgs).flatten
  let (order, vars, sorts) := orderVars letMap allTerms
  let premStrs ← prems.mapM (genFact letMap vars ·)
  let actStrs  ← acts.mapM (genAction letMap vars ·)
  let conclStrs ← concls.mapM (genFact letMap vars ·)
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

/-- Generate a `GLawfulRewriteRule` for one equation `f(args) = rhs`.  The framework's
only representable equational form is a subterm-convergent destructor rule: `rhs` a
variable occurring in an argument, `f` a destructor.  A non-representable equation
(e.g. `verify(sign(m,k), pk(k)) = true`) is a hard ERROR — it must be handled
explicitly rather than silently dropped. -/
def genEq (lhs rhs : Syntax) : GenM (String × String) := do
  unless lhs.getKind == ``appT do
    throwError "tamarin_theory: equation left-hand side must be a function application `f(…)`{indentD lhs}"
  let f := lhs[0].getId.toString
  let args := lhs[2].getSepArgs
  let argVars := (args.foldl (fun a s => foldVarsTerm {} s a) #[]).map (·.1)
  unless rhs.getKind == ``varT && argVars.contains rhs[0].getId.toString do
    throwError "tamarin_theory: equation `{f}(…) = …` is not subterm-convergent — the framework \
      only represents destructor equations whose right-hand side is a variable occurring in an \
      argument. Rewrite it in that form or remove it from the theory (it cannot be silently \
      dropped).{indentD rhs}"
  let (_order, vars, _sorts) := orderVars {} args
  let argStrs ← args.mapM (genTerm {} vars ·)
  let rhsStr ← genTerm {} vars rhs
  noteFun f args.size
  noteDestructor f
  let axName := s!"{f}Axiom"
  let axDef := s!"def {axName} : GLawfulRewriteRule protocolSig.toGTermSignature := " ++
    "⟨{ head := ." ++ ctorId f ++ ", args := [" ++ String.intercalate ", " argStrs.toList ++
    "], rhs := " ++ rhsStr ++ " }, by rfl⟩"
  return (axName, axDef)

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
  "def protocolSig : GProtocolSignature where\n" ++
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
  genClauses "actionName" t.actOrder (fun c => c.quote)

def emitCmd (src : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command src "<tamarin_theory>" with
  | .ok stx => elabCommand stx
  | .error e => throwError "tamarin_theory: could not elaborate generated command:\n{src}\n\nerror: {e}"

/-! ## The command -/

elab_rules : command
  | `(command| tamarin_theory $nm:ident $items:tamitem* end) => do
      let gen : GenM (Array (String × String × String) × Array (String × String)) := do
        -- `functions:` first (declared arities), then rules, then `equations:` → axioms
        for it in items do
          if it.raw.getKind == ``itemFuncs then
            for fd in it.raw[1].getSepArgs do
              noteFun fd[0].getId.toString (fd[2].isNatLit?.getD 0)
        let mut ruleDefs : Array (String × String × String) := #[]
        for it in items do
          if it.raw.getKind == ``itemRule then ruleDefs := ruleDefs.push (← genRule it.raw[0])
        let mut axiomDefs : Array (String × String) := #[]
        for it in items do
          if it.raw.getKind == ``itemEqs then
            for eq in it.raw[1].getSepArgs do
              axiomDefs := axiomDefs.push (← genEq eq[0] eq[2])
        return (ruleDefs, axiomDefs)
      let ((ruleDefs, axiomDefs), tables) ← gen.run {}
      emitCmd s!"namespace {nm.getId}"
      emitCmd "open TamaleanCore"
      emitCmd s!"inductive Fun {sanitizeCtors tables.funOrder} deriving DecidableEq"
      emitCmd s!"inductive Fact {sanitizeCtors tables.factOrder} deriving DecidableEq"
      emitCmd s!"inductive Action {sanitizeCtors tables.actOrder} deriving DecidableEq"
      emitCmd (genSig tables)
      for (_, ruleDef, lawfulDef) in ruleDefs do emitCmd ruleDef; emitCmd lawfulDef
      for (_, axDef) in axiomDefs do emitCmd axDef
      let axiomNames := String.intercalate ", " (axiomDefs.toList.map (·.1))
      emitCmd s!"def axioms : List (GLawfulRewriteRule protocolSig.toGTermSignature) := [{axiomNames}]"
      let ruleNames := String.intercalate ", " (ruleDefs.toList.map (·.1))
      emitCmd (s!"def registry : GRuleRegistry protocolSig where\n" ++
        s!"  rules := defaultAttackerRules protocolSig axioms ++ [{ruleNames}]")
      emitCmd s!"end {nm.getId}"

end TamaleanCore.Frontend
