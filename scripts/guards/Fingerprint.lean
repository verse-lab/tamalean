import Tamalean.Core
import Tamalean.Theories
import Tamalean.Examples.Minimal
import Tamalean.Examples.DH
import Tamalean.Examples.Xor
import Tamalean.Examples.Spthy
import Lean.Compiler.IR.EmitUtil

/-!
# Regression fingerprint of the built tree

Run from the repository root, after a full `lake build`:

    FP_OUT=fp.tsv lake env lean scripts/guards/Fingerprint.lean

and compare two runs with `python3 scripts/guards/compare.py old.tsv new.tsv`.  It writes one
line per constant of the engine and the proof library and of every library that depends on
them, and one line per compiled declaration the plan search and the models' registries run:

* `C name lib kind type value norm-type norm-value axioms`: hashes of the constant's type and,
  for a definition, a theorem (its proof term) or an opaque constant, its value; the same hashes
  after renaming Mathlib's `Multiset`, `Finset` and `Set` constants to the names of the proof
  library's former counterparts (`normName`), and with the auxiliary constants Lean generates
  and may share between the declarations of one module (a matcher `….match_<n>`, an abstracted
  proof `…._proof_<n>`, an auxiliary lemma `<module>._auxLemma.<n>`) named after their own type
  and value (`canonAux`);
  and the axioms the constant depends on, as a bit mask (see `axBit`), which are the axioms
  `#print axioms` lists (`axiomMasks`).
* `I name module ir canon weak`: a hash of the compiled (IR) body of every declaration reachable
  from the search's entry points and from every registry, source list and lemma list the models
  define; the same hash with every call of a compiler specialization replaced by that
  specialization's own hash; and that hash taken after `weaken`.  The compiler shares a
  specialization such as `List.elem._at_.M.f.spec_0` with every later module, named after the
  module that created it first, so the name changes with the imports while the code does not;
  and it numbers variables in the order it created them, which the imports can change too
  (`weaken`).  Specializations get lines of their own, marked `S`.
* `X module`: every module the compiled code of the search itself (without the visualizer and
  the models) comes from, under the name it has in the tree fingerprinted (no table applies).

A few names embed the module they were made in: a `private` declaration and its auxiliary
constants (`_private.<module>.0.<name>`), a hygienic name (`x._@.<module>…`, among them the
universe parameter of an inductive type's auxiliary constructions), an auxiliary lemma
(`<module>._auxLemma.<n>`) and a syntax auxiliary (`_aux_<module>___…`, the dots written `_`);
and a syntax declaration quotes the names of the parsers it calls.  To compare two trees whose
modules have different names, give the new tree's run a table of new and old module names, one
tab-separated pair per line (`#` starts a comment):

    FP_OUT=fp.tsv FP_MODULE_MAP=map.tsv lake env lean scripts/guards/Fingerprint.lean

Every name, hash and module the run writes then uses the old tree's module names.  A pair that
renames a library root (`NewRoot.X` and `OldRoot.X`) renames the namespace too: a name whose
root is `NewRoot` is written with `OldRoot`.  `python3 scripts/restructure/move.py --fp-map
map.tsv` writes the table for the moves that script makes.  A declaration that was `private`
and no longer is gets its old name from a second table, `FP_NAME_MAP` (new full name, old full
name), which also renames the auxiliary constants named after it.  A third table,
`FP_PREFIX_MAP`, renames prefixes of module and declaration names alike (new prefix, old
prefix, such as `Tamalean.Core` and `TamaleanCore`, after the one-root rename moved every
library under `Tamalean`; `move.py --fp-prefixes` writes it), in names and in string literals,
where a derived `Repr` instance and the frontend's emitted text hold full names.  What no table
maps: the number of a
hygiene context (`_@.<module>.<n>._hygCtx`) that Lean derives from source text the rename
changed, and the order in which the compiler numbers a declaration's specializations (which
`compare.py` already reads up to their names).

The file is a script, not a library module: no library imports it, so it never slows a build.
-/

open Lean

namespace TamaleanGuards

/-- The libraries fingerprinted, by the prefix of their modules. -/
def libs : List Name :=
  [`Tamalean.Engine, `Tamalean.Core, `Tamalean.Theories, `Tamalean.Examples.Minimal,
    `Tamalean.Examples.DH, `Tamalean.Examples.Xor, `Tamalean.Examples.Spthy]

/-- The libraries whose definitions are no models: the engine and the proof library. -/
def coreLibs : List Name := [`Tamalean.Engine, `Tamalean.Core]

/-- The library of module `m`: the entry of `libs` that is a prefix of it. -/
def libOf? (m : Name) : Option Name := libs.find? (·.isPrefixOf m)

/-- New module names to old ones (`FP_MODULE_MAP`), and renamed prefixes (`FP_PREFIX_MAP`, and
the library roots `FP_MODULE_MAP` renames). -/
structure ModuleMap where
  mods : Std.HashMap Name Name := {}
  /-- New prefixes of module and declaration names, with the old ones, longest first. -/
  prefixes : Array (Name × Name) := #[]
  /-- `mods` as text, for the names in IR bodies. -/
  modText : Std.HashMap String String := {}
  /-- `mods` with dots written `_`, as in a syntax auxiliary's name `_aux_<module>___…`. -/
  auxText : Std.HashMap String String := {}
  /-- `prefixes` as text: `(new, old)` pairs to replace at the start of a name in an IR body. -/
  rootText : Array (String × String) := #[]
  /-- Declarations renamed apart from their module (`FP_NAME_MAP`): new full name to old. -/
  names : Std.HashMap Name Name := {}
  /-- `names` as text, longest first. -/
  nameText : Array (String × String) := #[]

def ModuleMap.isEmpty (mm : ModuleMap) : Bool :=
  mm.mods.isEmpty && mm.names.isEmpty && mm.prefixes.isEmpty

/-- A name written with dots; a component of digits is a number (`_private.M.0.x`). -/
def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun n c =>
    if !c.isEmpty && c.all Char.isDigit then .num n c.toNat! else .str n c

/-- The tab-separated pairs of a table file named by environment variable `var`. -/
def readPairs (var : String) : IO (Array (String × String)) := do
  let some path ← IO.getEnv var | return #[]
  let mut out := #[]
  for line in ← IO.FS.lines path do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn "\t" with
    | [new, old] => out := out.push (new, old)
    | _ => throw <| IO.userError s!"{var}: not a pair: {line}"
  return out

def readModuleMap : IO ModuleMap := do
  let mut mods : Std.HashMap Name Name := {}
  let mut roots : Std.HashMap Name Name := {}
  for (new, old) in ← readPairs "FP_MODULE_MAP" do
    let (new, old) := (new.toName, old.toName)
    if new == old then continue
    mods := mods.insert new old
    if new.getRoot != old.getRoot then roots := roots.insert new.getRoot old.getRoot
  let mut pairs := roots.toArray
  for (new, old) in ← readPairs "FP_PREFIX_MAP" do
    pairs := pairs.push (new.toName, old.toName)
  let prefixes := pairs.qsort fun a b => a.1.getNumParts > b.1.getNumParts
  let modText := mods.fold (init := {}) fun m new old => m.insert new.toString old.toString
  let mangle := fun (n : Name) => n.toString.replace "." "_"
  let auxText := mods.fold (init := {}) fun m new old => m.insert (mangle new) (mangle old)
  let mut rootText : Array (String × String) := #[]
  for (new, old) in prefixes do
    for pre in [" ", "(", "[", "{", ",", "\n", ".0.", "_at_."] do
      rootText := rootText.push (s!"{pre}{new}.", s!"{pre}{old}.")
  let mut names : Std.HashMap Name Name := {}
  for (new, old) in ← readPairs "FP_NAME_MAP" do
    names := names.insert (parseName new) (parseName old)
  let nameText := (names.toList.map fun (n, o) => (n.toString, o.toString)).toArray.qsort
    fun a b => a.1.length > b.1.length
  return { mods, prefixes, modText, auxText, rootText, names, nameText }

/-- A name's components, root first. -/
def comps (n : Name) : List Name := n.components

/-- The name with components `cs`, built with the constructors: `Name.append` would read a
component `_hyg` as a macro scope. -/
def ofComps (cs : List Name) : Name :=
  cs.foldl (init := .anonymous) fun
    | acc, .str _ s => .str acc s
    | acc, .num _ k => .num acc k
    | acc, .anonymous => acc

/-- The components of `cs` with the first renamed prefix they start with replaced by the old
one, and the rest; `none` if they start with no renamed prefix. -/
def ModuleMap.splitPrefix? (mm : ModuleMap) (cs : List Name) : Option (List Name × List Name) :=
  mm.prefixes.findSome? fun (new, old) =>
    let ncs := comps new
    if cs.take ncs.length == ncs then some (comps old, cs.drop ncs.length) else none

def ModuleMap.oldModule (mm : ModuleMap) (m : Name) : Name :=
  match mm.mods.get? m with
  | some old => old
  | none => match mm.splitPrefix? (comps m) with
    | some (old, rest) => ofComps (old ++ rest)
    | none => m

/-- The longest prefix of `cs` made of string components that is a mapped module, mapped, and
the rest. -/
def ModuleMap.modPrefix (mm : ModuleMap) (cs : List Name) : List Name :=
  -- a hygienic name made in a quotation reads `_@._internal.<n>.<module>…`
  let (pre, cs) := match cs with
    | c :: k :: rest => if c == `_internal && k.isNum then ([c, k], rest) else ([], cs)
    | _ => ([], cs)
  let strs := cs.takeWhile fun c => c.isStr && c != `_hyg && c != `_hygCtx
  let rec go : Nat → List Name
    | 0 => pre ++ cs
    | k + 1 =>
      let m := ofComps (strs.take (k + 1))
      if mm.mods.contains m || (mm.splitPrefix? (comps m)).isSome then
        pre ++ comps (mm.oldModule m) ++ cs.drop (k + 1)
      else go k
  go strs.length

/-- A syntax auxiliary's component `_aux_<module>___<rest>`, with the old module, and with the
old prefixes in `<rest>`, which names the syntax kind (`elabRules_<kind>_1`), dots written `_`. -/
def ModuleMap.oldAux (mm : ModuleMap) (s : String) : String :=
  match (s.drop 5).toString.splitOn "___" with
  | m :: rest@(_ :: _) =>
    if s.startsWith "_aux_" then
      let mangle := fun (n : Name) => n.toString.replace "." "_"
      let old? := (mm.auxText.get? m).orElse fun _ => mm.prefixes.findSome? fun (new, old) =>
        if m == mangle new || m.startsWith (mangle new ++ "_") then
          some (mangle old ++ (m.drop (mangle new).length).toString)
        else none
      let rest' := mm.prefixes.foldl (init := "___".intercalate rest) fun r (new, old) =>
        r.replace s!"_{mangle new}_" s!"_{mangle old}_"
      match old? with
      | some old => "_aux_" ++ "___".intercalate [old, rest']
      | none => if rest' == "___".intercalate rest then s else "_aux_" ++ "___".intercalate [m, rest']
    else s
  | _ => s

/-- The old tree's name for `n`: the module a private, hygienic, auxiliary-lemma or syntax
auxiliary name embeds (`_private.<module>.0.x`, `x._@.<module>…`, `<module>._auxLemma.<n>`,
`_aux_<module>___…`), and the renamed roots. -/
partial def ModuleMap.oldName (mm : ModuleMap) (n : Name) : Name :=
  if mm.isEmpty then n else
    let cs := comps n
    -- a declaration that was private: its old name, and the names of its auxiliary constants
    let renamed := (List.range cs.length).reverse.findSome? fun k =>
      (mm.names.get? (ofComps (cs.take (k + 1)))).map fun old => ofComps (comps old ++ cs.drop (k + 1))
    if let some old := renamed then old else
    match cs.findIdx? (· == `_auxLemma) with
    | some k => ofComps (comps (mm.oldModule (ofComps (cs.take k))) ++ cs.drop k)
    | none => ofComps (decl true cs)
where
  /-- The components of a name; `start`: they begin a declaration name (at the start of the
  name, after a private prefix, or naming where a specialization was made), whose root is
  renamed. -/
  decl (start : Bool) : List Name → List Name
    | [] => []
    | c :: cs =>
      if c == `_private then
        -- `_private.<module>.0.<name>`
        let m := cs.takeWhile (·.isStr)
        match cs.drop m.length with
        | k :: rest => c :: comps (mm.oldModule (ofComps m)) ++ k :: decl true rest
        | [] => c :: cs
      else if c == .str .anonymous "_@" then c :: mm.modPrefix cs
      else if c == `_at_ then c :: decl true cs
      else
        match (if start then mm.splitPrefix? (c :: cs) else none) with
        | some (old, rest) => old ++ decl false rest
        | none =>
          let c := match c with
            | .str .anonymous s => if s.startsWith "_aux_" then .str .anonymous (mm.oldAux s) else c
            | _ => c
          c :: decl false cs

/-- `seg`, the text after a `_private.` or `_@.`, with the new module it starts with replaced by
the old one.  The module is followed by `0` (a private name), by `_hyg` or `_hygCtx`, or by a
number (a hygienic name); a hygienic name made in a quotation first reads `_internal.<n>`. -/
def ModuleMap.oldModuleAt (mm : ModuleMap) (seg : String) : String :=
  let parts := seg.splitOn "."
  let (keep, parts) := match parts with
    | "_internal" :: k :: rest =>
      if k.all Char.isDigit then (["_internal", k], rest) else ([], parts)
    | _ => ([], parts)
  let ends := fun (p : String) =>
    p == "_hyg" || p == "_hygCtx" || (!p.isEmpty && p.all Char.isDigit)
  let rec go : Nat → String
    | 0 => seg
    | k + 1 =>
      let m := ".".intercalate (parts.take (k + 1))
      let old? := (mm.modText.get? m).orElse fun _ =>
        (mm.splitPrefix? (comps m.toName)).map fun (old, rest) => (ofComps (old ++ rest)).toString
      match old?, parts[k + 1]? with
      | some old, some next =>
        if ends next then ".".intercalate (keep ++ old :: parts.drop (k + 1)) else go k
      | _, _ => go k
  go (min (parts.length - 1) 8)

/-- `s` with every occurrence of the name `new` that stands alone (no name character before it,
none but a `.` after it) replaced by `old`. -/
def replaceName (s new old : String) : String :=
  let nameChar := fun (c : Char) => c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!'
  match s.splitOn new with
  | [] => s
  | first :: rest => Id.run do
    let mut out := first
    let mut prev := first
    for part in rest do
      let before := prev.back
      let after := part.front
      let alone := (prev.isEmpty || !(nameChar before || before == '.')) &&
        (part.isEmpty || !nameChar after)
      out := out ++ (if alone then old else new) ++ part
      prev := part
    return out

/-- A string with every name under a renamed prefix written with the old prefix: a derived
`Repr` instance prints its constructors' full names, and the frontend emits names as text. -/
def ModuleMap.oldStr (mm : ModuleMap) (s : String) : String :=
  mm.prefixes.foldl (init := s) fun s (new, old) =>
    replaceName (s.replace s!"_root_.{new}." s!"_root_.{old}.") new.toString old.toString

/-- An IR body with the old tree's module names, and the renamed roots. -/
def ModuleMap.oldText (mm : ModuleMap) (s : String) : String := Id.run do
  if mm.isEmpty then return s
  let mut s := s
  for (new, old) in mm.nameText do
    s := replaceName s new old
  for marker in ["_private.", "_@."] do
    match s.splitOn marker with
    | first :: rest@(_ :: _) =>
      s := first ++ String.join (rest.map fun seg => marker ++ mm.oldModuleAt seg)
    | _ => pure ()
  match s.splitOn "_aux_" with
  | first :: rest@(_ :: _) =>
    s := first ++ String.join (rest.map fun seg => mm.oldAux ("_aux_" ++ seg))
  | _ => pure ()
  for (new, old) in mm.rootText do
    s := s.replace new old
  -- the names left: in string literals, and at the start of a line
  return mm.oldStr s

def modOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

/-- Mathlib's multiset, finite-set and set API, renamed into `Tamalean.Core`, so a statement
over Mathlib's types and the same statement over the proof library's own `Multiset`, `Finset`
and `Set` (which it had while it imported no Mathlib, up to the commit that removed
`TamaleanCore/Prelude/Collections.lean`) get the same hash.  Mathlib's `Set.ofPred`, which
`{x | p x}` means, was `setOf` there (and is the constant Mathlib's deprecated `setOf` names). -/
def normName (env : Environment) (n : Name) : Name :=
  if (modOf env n).getRoot == `Mathlib && n == `Set.ofPred then `Tamalean.Core.setOf
  else if (modOf env n).getRoot == `Mathlib &&
      [`Multiset, `Finset, `Set, `setOf].contains n.getRoot then
    `Tamalean.Core ++ n
  else n

def hex (h : UInt64) : String := String.ofList (Nat.toDigits 16 h.toNat)

/-- `l` with every universe parameter renamed by `f`. -/
def mapLevel (f : Name → Name) : Level → Level
  | .param n => .param (f n)
  | .succ l => .succ (mapLevel f l)
  | .max a b => .max (mapLevel f a) (mapLevel f b)
  | .imax a b => .imax (mapLevel f a) (mapLevel f b)
  | l => l

/-- The number a `Nat` literal denotes, as `ToExpr Nat` writes it. -/
def natLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- The name `e` quotes, if it is a name written with literals: `Name.anonymous`, and
`Name.mkStr` and `Name.mkNum` (or the constructors `Name.str` and `Name.num`, then `true`), or
`Name.mkStr1`…`Name.mkStr8`. -/
partial def quotedName? (e : Expr) : Option (Name × Bool) := do
  let some c := e.getAppFn.constName? | none
  let args := e.getAppArgs
  if c == ``Name.anonymous && args.isEmpty then return (.anonymous, false)
  if (c == ``Name.mkStr || c == ``Name.str) && args.size == 2 then
    let .lit (.strVal s) := args[1]! | none
    return (.str (← quotedName? args[0]!).1 s, c == ``Name.str)
  if (c == ``Name.mkNum || c == ``Name.num) && args.size == 2 then
    return (.num (← quotedName? args[0]!).1 (← natLit? args[1]!), c == ``Name.num)
  if c == Name.str ``Name s!"mkStr{args.size}" && 1 ≤ args.size && args.size ≤ 8 then
    let n ← args.foldlM (init := Name.anonymous) fun n a => do
      let .lit (.strVal s) := a | none
      return .str n s
    return (n, false)
  none

/-- `n` quoted as `quotedName?` reads it: with `Name.mkStr1`…`Name.mkStr8` if its at most eight
components are strings, else with `Name.mkStr` and `Name.mkNum`, or with the constructors. -/
def quoteName (ctors : Bool) (n : Name) : Expr :=
  let cs := n.components
  if !ctors && cs.all (·.isStr) && 1 ≤ cs.length && cs.length ≤ 8 then
    mkAppN (mkConst (Name.str ``Name s!"mkStr{cs.length}"))
      (cs.toArray.map fun c => mkStrLit (c.getString!))
  else go n
where
  go : Name → Expr
    | .anonymous => mkConst ``Name.anonymous
    | .str p s => mkApp2 (mkConst (if ctors then ``Name.str else ``Name.mkStr)) (go p) (mkStrLit s)
    | .num p k => mkApp2 (mkConst (if ctors then ``Name.num else ``Name.mkNum)) (go p) (mkNatLit k)

/-- `e` with every constant renamed by `f`, every structure projection, universe parameter
and quoted name by `g`, and every string literal by `str`.  A universe parameter an inductive
type's auxiliary constructions introduce is a hygienic name, `v._@.<module>…`, and a syntax
declaration quotes the names of the parsers it calls, private ones included. -/
partial def mapExpr (f g : Name → Name) (e : Expr) (str : String → String := id) : Expr :=
  e.replace fun
    | .const n ls => some (.const (f n) (ls.map (mapLevel g)))
    | .sort l => some (.sort (mapLevel g l))
    | .proj s i b => some (.proj (g s) i (mapExpr f g b str))
    | e@(.app ..) => match quotedName? e with
      | some (n, ctors) => let n' := g n; if n' == n then none else some (quoteName ctors n')
      | none => none
    | .lit (.strVal s) => let s' := str s; if s' == s then none else some (.lit (.strVal s'))
    | _ => none

/-- `e` with the old tree's names. -/
def rawExpr (mm : ModuleMap) (e : Expr) : Expr :=
  if mm.isEmpty then e else mapExpr mm.oldName mm.oldName e mm.oldStr

/-- An auxiliary constant Lean generates for a declaration, which a module may share between its
declarations, number in the order it made them, or make on demand where it is first needed: a
matcher (`….match_<n>`) and its equations and splitter, an abstracted proof (`…._proof_<n>`),
a `simp` lemma (`…._simp_<n>…`), an equation lemma (`….eq_<n>`, `….eq_def`), an auxiliary
lemma (`<module>._auxLemma.<n>`), a sparse case analysis (`…._sparseCasesOn_<n>`, which matchers
and splitters use).  Splitting a module renames such a constant, or makes it in
another module, while its content stays. -/
def isAux (n : Name) : Bool :=
  let digits := fun (s : String) => !s.isEmpty && s.all Char.isDigit
  let numbered := fun (s pre : String) =>
    s.startsWith pre && ((s.drop pre.length).toString.splitOn "_").all digits
  n.components.any fun
    | .str _ s => numbered s "match_" || numbered s "_proof_" || numbered s "proof_" ||
        numbered s "_simp_" || numbered s "eq_" || s == "eq_def" || s == "splitter" ||
        s == "_auxLemma" || numbered s "_sparseCasesOn_"
    | _ => false

/-- An auxiliary constant named after its type and value, as the old tree names them, with the
auxiliary constants they mention named the same way (to depth `fuel`). -/
def canonAux (mm : ModuleMap) (env : Environment) : Nat → Name → Name
  | 0, n => mm.oldName n
  | fuel + 1, n =>
    match env.find? n with
    | some ci =>
      let canon := fun (e : Expr) =>
        mapExpr (fun m => if isAux m && m != n then canonAux mm env fuel m else mm.oldName m)
          mm.oldName e mm.oldStr
      let v := (ci.value? (allowOpaque := true)).getD (.sort .zero)
      .str .anonymous s!"aux#{hex (mixHash (hash (canon ci.type)) (hash (canon v)))}"
    | none => mm.oldName n

/-- `e` with the old tree's names, Mathlib's collection API renamed into `Tamalean.Core`, and
auxiliary constants named after their type and value (`canonAux`). -/
def normExpr (mm : ModuleMap) (env : Environment) (e : Expr) : Expr :=
  mapExpr (fun n => if isAux n then canonAux mm env 3 n else mm.oldName (normName env n))
    mm.oldName e mm.oldStr

/-- One bit per axiom of interest; anything else sets bit 64. -/
def axBit : Name → Nat
  | ``Classical.choice => 1 | ``propext => 2 | ``Quot.sound => 4
  | ``sorryAx => 8 | ``Lean.ofReduceBool => 16 | ``Lean.trustCompiler => 32
  | ``Lean.ofReduceNat => 128 | _ => 64

/-- The constants whose axioms count as `n`'s, as Lean's `CollectAxioms.collect` follows them:
those in the type (of an axiom too) and the value (of a definition, a theorem or an opaque
constant), and an inductive type's constructors. -/
def axEdges (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | some (.quotInfo _) | none => #[]

/-- The axiom masks of every constant reachable from `roots` along `axEdges`: the axioms of
everything a constant reaches.  Constants refer to each other in cycles (an inductive type and
its constructors), so the masks are those of the strongly connected components, found by
Tarjan's algorithm (iteratively: the dependency chains are deep); a memo that returned a
default for a constant still being visited would make the result depend on the visiting order.
-/
def axiomMasks (env : Environment) (roots : Array Name) : Std.HashMap Name Nat := Id.run do
  let own := fun (n : Name) => match env.find? n with
    | some (.axiomInfo _) => axBit n
    | _ => 0
  let mut index : Std.HashMap Name Nat := {}
  let mut low : Std.HashMap Name Nat := {}
  let mut acc : Std.HashMap Name Nat := {}
  let mut onStack : NameSet := {}
  let mut stack : Array Name := #[]
  let mut res : Std.HashMap Name Nat := {}
  let mut next := 0
  for root in roots do
    if index.contains root then continue
    -- frames: a constant and the index of its next edge
    index := index.insert root next; low := low.insert root next; next := next + 1
    acc := acc.insert root (own root); stack := stack.push root; onStack := onStack.insert root
    let mut frames : Array (Name × Array Name × Nat) := #[(root, axEdges env root, 0)]
    while !frames.isEmpty do
      let (v, es, i) := frames.back!
      if i < es.size then
        frames := frames.set! (frames.size - 1) (v, es, i + 1)
        let w := es[i]!
        if let some m := res[w]? then
          acc := acc.insert v (acc.getD v 0 ||| m)
        else if !index.contains w then
          index := index.insert w next; low := low.insert w next; next := next + 1
          acc := acc.insert w (own w); stack := stack.push w; onStack := onStack.insert w
          frames := frames.push (w, axEdges env w, 0)
        else if onStack.contains w then
          low := low.insert v (min (low.getD v 0) (index.getD w 0))
      else
        frames := frames.pop
        if low.getD v 0 == index.getD v 0 then
          -- `v` roots a component: its members are the stack above it
          let mut members : Array Name := #[]
          let mut mask := 0
          let mut done := false
          while !done do
            match stack.back? with
            | none => done := true
            | some m =>
              stack := stack.pop
              onStack := onStack.erase m
              members := members.push m
              mask := mask ||| acc.getD m 0
              done := m == v
          for m in members do
            res := res.insert m mask
        if !frames.isEmpty then
          let u := frames.back!.1
          low := low.insert u (min (low.getD u 0) (low.getD v 0))
          if let some m := res[v]? then
            acc := acc.insert u (acc.getD u 0 ||| m)
  return res

partial def irClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    match stack with
    | [] => break
    | n :: rest =>
      stack := rest
      if seen.contains n then continue
      seen := seen.insert n
      if let some d := IR.findEnvDecl env n then
        for m in (IR.collectUsedDecls env [d]).toList do
          unless seen.contains m do stack := m :: stack
  return seen

/-- A compiler specialization, whose name records where it was first needed. -/
def isSpec (n : Name) : Bool := (n.toString.splitOn "._at_.").length > 1

/-- Sort the parameters of a join point's header line, `block_ (x_ : obj) (x_ : u8) :=`. -/
def sortParams (l : String) : String :=
  if l.startsWith "block_" then
    match l.splitOn " :=" with
    | [pre, post] =>
      match pre.splitOn " (" with
      | hd :: ps =>
        hd ++ String.join ((ps.toArray.qsort (· < ·)).toList.map (" (" ++ ·)) ++ " :=" ++ post
      | [] => l
    | _ => l
  else l

/-- Drop the numbers of IR variables (`x_12`) and join points (`block_3`), and sort the lines
and each join point's parameters: the compiler numbers variables, orders join-point parameters
and places reference-count instructions in the order in which it happened to create them, which
can change with the imports even when the code does not. -/
def weaken (body : String) : String :=
  let strip (sep : String) (s : String) : String :=
    match s.splitOn sep with
    | [] => s
    | p :: ps =>
      sep.intercalate (p :: ps.map fun q => String.ofList (q.toList.dropWhile Char.isDigit))
  let lines := (body.splitOn "\n").map fun l =>
    sortParams (strip "block_" (strip "x_" l)).trimAscii.toString
  "\n".intercalate (lines.toArray.qsort (· < ·)).toList

/-- Hashes of a declaration's IR, with each specialization it calls (or is) replaced by the
specialization's own hash: exactly, and after `weaken`. -/
partial def canonIR (mm : ModuleMap) (env : Environment) (n : Name) :
    StateM (Std.HashMap Name (UInt64 × UInt64)) (UInt64 × UInt64) := do
  if let some h := (← get).get? n then return h
  modify (·.insert n (0, 0))
  let h ← match IR.findEnvDecl env n with
    | none => pure (hash (mm.oldName n).toString, hash (mm.oldName n).toString)
    | some d => do
      let mut body := toString (format d)
      let mut weak := body
      let specs := (IR.collectUsedDecls env [d]).toList.filter isSpec
      let specs := specs.toArray.qsort (fun a b => a.toString.length > b.toString.length)
      for u in specs do
        let (hu, wu) ← if u == n then pure (0, 0) else canonIR mm env u
        body := body.replace u.toString s!"SPEC{hu}"
        weak := weak.replace u.toString s!"SPEC{wu}"
      pure (hash (mm.oldText body), hash (weaken (mm.oldText weak)))
  modify (·.insert n h)
  return h

/-- The entry points of the plan search (whole plans, single steps, and the reports of dead
ends), the checker and lemma seeding.  The names are not checked when the script is compiled,
and those a tree does not have are skipped, so that the same script fingerprints a tree from
before a rename (`stuckReason` became `pickFailure`) for comparison. -/
def searchRoots : List Name :=
  [`Tamalean.Core.Refutation.Search.synthPlanReport,
    `Tamalean.Core.Refutation.Search.synthPlanData,
    `Tamalean.Core.Refutation.Search.synthPlanE,
    `Tamalean.Core.Refutation.Search.acceptedMoves,
    `Tamalean.Core.Refutation.Search.stuckReason,
    `Tamalean.Core.Refutation.Search.pickFailure,
    `Tamalean.Core.Refutation.Search.nodeStep,
    `Tamalean.Core.Refutation.Search.nodeReport,
    `Tamalean.Core.Refutation.Search.nodeDeadEnd?,
    `Tamalean.Core.Refutation.Search.closingPlanData,
    `Tamalean.Core.Refutation.Search.outlineData,
    `Tamalean.Core.Refutation.Checker.checkPlan,
    `Tamalean.Core.ReusableLemma.seededIn]

/-- The entry points of the visualizer, which also imports ProofWidgets. -/
def visualizerRoots : List Name :=
  [`Tamalean.Core.Refutation.Interactive.Visualize.nextSteps,
    `Tamalean.Core.Refutation.Interactive.Visualize.renderPanel,
    `Tamalean.Core.Refutation.Interactive.Visualize.renderForWidget]

/-- The head constant of a type's conclusion, looking through `List`. -/
def resultHead (ty : Expr) : Name :=
  let b := ty.getForallBody
  let b := if b.isAppOfArity ``List 1 then b.appArg! else b
  b.getAppFn.constName?.getD .anonymous

/-- Registries, source and lemma lists, and their `Default…` instances. -/
def modelHeads : List Name :=
  [``Tamalean.Core.GRuleRegistry, ``Tamalean.Core.DefaultSources, ``Tamalean.Core.DefaultLemmas,
    ``Tamalean.Core.SourceRefinement, ``Tamalean.Core.ReusableLemma]

run_meta do
  let env ← getEnv
  let out := (← IO.getEnv "FP_OUT").getD "fingerprint.tsv"
  let mm ← readModuleMap
  let mut lines : Array String := #[]
  let mut modelRoots : List Name := []
  let fingerprinted := env.constants.toList.filter fun (n, _) => (libOf? (modOf env n)).isSome
  let masks := axiomMasks env (fingerprinted.map (·.1)).toArray
  for (n, ci) in fingerprinted do
    let some lib := libOf? (modOf env n) | continue
    let lib' := mm.oldModule lib
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "ax"
      | .opaqueInfo _ => "opaque" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let (vh, vn) := match ci.value? (allowOpaque := true) with
      | some v => (hex (hash (rawExpr mm v)), hex (hash (normExpr mm env v)))
      | none => ("-", "-")
    let ax := masks.getD n 0
    let (th, tn) := (hex (hash (rawExpr mm ci.type)), hex (hash (normExpr mm env ci.type)))
    lines := lines.push s!"C\t{mm.oldName n}\t{lib'}\t{kind}\t{th}\t{vh}\t{tn}\t{vn}\t{ax}"
    if !coreLibs.contains lib && ci matches .defnInfo _ &&
        modelHeads.contains (resultHead ci.type) then
      modelRoots := n :: modelRoots
  let present := fun (ns : List Name) => ns.filter env.contains
  let seen := irClosure env (present searchRoots ++ present visualizerRoots ++ modelRoots)
  let mut mods : NameSet := {}
  let mut cst : Std.HashMap Name (UInt64 × UInt64) := {}
  for n in seen.toList do
    let body := match IR.findEnvDecl env n with
      | some d => mm.oldText (toString (format d))
      | none => "<none>"
    let ((c, w), cst') := (canonIR mm env n).run cst
    cst := cst'
    let tag := if isSpec n then "S" else "I"
    lines := lines.push
      s!"{tag}\t{mm.oldName n}\t{mm.oldModule (modOf env n)}\t{hex (hash body)}\t{hex c}\t{hex w}"
  for n in (irClosure env (present searchRoots)).toList do
    mods := mods.insert (modOf env n)
  for m in mods.toList do
    lines := lines.push s!"X\t{m}"
  IO.FS.writeFile out (String.intercalate "\n" (lines.qsort (· < ·)).toList ++ "\n")
  IO.println s!"{lines.size} lines; {modelRoots.length} model roots; IR closure {seen.size}"

end TamaleanGuards
