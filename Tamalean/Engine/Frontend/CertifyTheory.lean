module

public import Tamalean.Engine.Frontend.TamarinFile
public import Tamalean.Engine.Tactics.RefutationInteractive
public import Lean.Meta.Tactic.TryThis
public meta import Tamalean.Engine.Frontend.TamarinFile
public meta import Tamalean.Engine.Tactics.RefutationInteractive
public meta import Lean.Meta.Tactic.TryThis

/-!
# The lemmas of a `.spthy` file, proved as Tamarin proves the file: `certify_theory`

`certify_theory NAME` proves the lemmas of the theory `NAME` that `tamarin_theory_file` read, as
`tamarin-prover --prove` proves them: each by `certify`, by induction where Tamarin uses
induction, with the lemmas Tamarin reuses, and the lemmas other than the `[sources]` lemmas with
the table those refine.  It shows what it does, and does only that: it offers the commands as
"Try this", and elaborates exactly those commands, in the namespace `NAME.Proofs`:

```
namespace NAME.Proofs
theorem s : Lemmas.s := by certify by_induction
source_table with [s]
theorem l₁ : Lemmas.l₁ := by certify by_induction
theorem l₂ : Lemmas.l₂ := by certify with [Lemmas.l₁]
end NAME.Proofs
```

**What it follows.**  The `[sources]` lemmas stated over every trace come first, in the order of
the file, each by induction, as Tamarin proves them; then the table they refine, `source_table
with` their theorems, as Tamarin refines its sources with them for the other lemmas (`closeTheory`,
`lib/theory/src/CloseRule.hs`).  The other lemmas follow in the order of the file: by induction
where the lemma has `[use_induction]` and is stated over every trace; with the `[reuse]` lemmas
before it that Tamarin reuses in its proof (the list `NAME.Lemmas.l.reused`, with `hide_lemma`
taken into account, a `[sources]` lemma reusing only `[sources]` lemmas), written out as a list of
statements, each taken with the theorem that proves it.  A lemma the reader restates (`restating`,
`restating_non_redundant`) reuses nothing: it has no such list.  In a model with restrictions the
`[sources]` lemmas are stated under them, and `source_table with` makes of them a table under
those restrictions.  Where the table is there already, its line is a comment.

**A lemma it does not prove has no theorem.**  Each `theorem` command is elaborated once, with
`Elab.async` off, and its theorem kept only where it proves the lemma: the command logged no error,
and the proof has no `sorry` that Lean's error recovery put in place of a failed one
(`declareIfProved`).  Otherwise the command is undone, and one error names the lemma and its
outcome, as Tamarin reports a falsified or an unfinished lemma: `attack found` (with the trace),
`no trace` or `no verdict`, followed by `certify`'s error.  A later command that names such a
lemma finds no theorem for it, which is its own error.

**A selection**, as Tamarin's `--prove=l`: `certify_theory NAME only [l₁, l₂]` proves the lemmas
it names and what they need: the lemmas they reuse, and, for a lemma that is no `[sources]` lemma,
the `[sources]` lemmas and their table, each unless a theorem proves it already.

`certify_theory NAME n` gives every `certify` the fuel `n`.  With `tamalean.timing`, each
`certify` and the table report their outcome and time, and the commands run one after the other
(`Elab.async` off), so that each time is that of its command alone.  The model's guidance to Tamarin's search
is not used: each `certify` ranks by the model's `DefaultHeuristic`; a ranking that ports the
guidance is given by editing the commands (`ranked_by h`).
-/

public meta section

namespace Tamalean.Core.Frontend.Spthy

open Lean Lean.Elab Lean.Elab.Command

/-- `certify_theory NAME [fuel] [only [l, …]]` — prove the lemmas of the theory `NAME` that
`tamarin_theory_file` read, as Tamarin proves its file: the `[sources]` lemmas by induction, the
table they refine (`source_table with`), then every other lemma in the order of the file, by
induction where it has `[use_induction]`, with the lemmas Tamarin reuses written out (`with
[Lemmas.a, …]`).  It offers the commands as "Try this" and elaborates exactly those, in the
namespace `NAME.Proofs`.  `fuel` is every `certify`'s fuel; `only [l, …]` proves the lemmas named
and the ones they need that no theorem proves yet.  See `Tamalean/Engine/Frontend/CertifyTheory.lean`. -/
syntax (name := certifyTheoryStx) "certify_theory " ident (ppSpace num)?
  (&" only" " [" ident,* "]")? : command

/-- A name as a command writes it: as it is, or in `«»` where it is no identifier or is a token. -/
def identText (env : Environment) (s : String) : String :=
  let tokens := Parser.getTokenTable env
  (Name.mkSimple s).toStringWithToken (isToken := fun t => (tokens.find? t).isSome)

/-- The theory `id` names from the namespace `ns`: `p ++ id` for the longest prefix `p` of `ns`
where `tamarin_theory_file` read one. -/
def theoryNamed? (env : Environment) (ns id : Name) : Option TheoryInfo := Id.run do
  let read := theoryInfoExt.getState env
  let mut p := ns
  for _ in [0:ns.getNumParts + 1] do
    if let some t := read.find? (p ++ id) then return some t
    p := p.getPrefix
  return none

/-- A command `certify_theory` elaborates: its text, and the lemma whose theorem it declares,
for a `theorem`. -/
structure TheoryCommand where
  text : String
  lemma? : Option String := none

/-- **The commands `certify_theory` elaborates**, in order, for the theory `thy` from the
namespace `ns`: the lemmas `wanted`, the table where `table` (else a comment, `tableNote`), and the
names of the theorems that prove the `[sources]` lemmas it takes (`sourceThms`). -/
def certifyTheoryCommands (env : Environment) (ns : Name) (thy : TheoryInfo) (fuel? : Option Nat)
    (wanted : Std.HashSet String) (table : Bool) (tableNote? : Option String)
    (sourceThms : Array String) : Array TheoryCommand := Id.run do
  let id := identText env
  -- the namespace of the proofs, and the statements' names from it
  let (proofs, lemmas) :=
    if ns.isPrefixOf thy.name && ns != thy.name then
      (s!"{thy.name.replacePrefix ns .anonymous}.Proofs", "Lemmas")
    else if ns == thy.name then ("Proofs", "Lemmas")
    else (s!"{thy.name}.Proofs", s!"_root_.{thy.name}.Lemmas")
  let theoremOf (l : LemmaInfo) : TheoryCommand :=
    let ind := !l.existsTrace && (l.sources || l.useInduction)
    let reused := (l.reused.getD #[]).toList
    { text := s!"theorem {id l.name} : {lemmas}.{id l.name} := by\n  certify" ++
        (if ind then " by_induction" else "") ++
        (match fuel? with | some n => s!" {n}" | none => "") ++
        (if reused.isEmpty then ""
         else s!" with [{", ".intercalate (reused.map (s!"{lemmas}.{id ·}"))}]")
      lemma? := some l.name }
  let isSource (l : LemmaInfo) := l.sources && !l.existsTrace
  let mut out : Array TheoryCommand := #[{ text := s!"namespace {proofs}" }]
  for l in thy.lemmas do
    if wanted.contains l.name && isSource l then out := out.push (theoremOf l)
  if table then
    out := out.push { text := s!"source_table with [{", ".intercalate sourceThms.toList}]" }
  else if let some note := tableNote? then
    out := out.push { text := note }
  for l in thy.lemmas do
    if wanted.contains l.name && !isSource l then out := out.push (theoremOf l)
  out.push { text := s!"end {proofs}" }

/-- `stx` with every position replaced by `info`'s, so that its messages are at the command. -/
partial def withInfo (info : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node info k (args.map (withInfo info))
  | .atom _ v => .atom info v
  | .ident _ raw n pre => .ident info raw n pre
  | .missing => .missing

/-- **The `theorem` command `stx` of the lemma `l`, kept only where it proves the lemma.**  The
command is elaborated once, with `Elab.async` off, so that its proof and its errors are there when
it is done.  Where it logged no error and its theorem's proof has no `sorry` that Lean's error
recovery put in place of a failed proof, the theorem stays.  Otherwise the environment is set back
to what it was before the command, so that no theorem is named after the lemma, and the command's
errors give way to one error that names the lemma and the outcome of the first error
(`Interactive.failureOutcome`: `attack found`, `no trace` or `no verdict`), followed by the errors
themselves, an attack's trace among them; its other messages stay.  A `sorry` the user asked for,
under `tamalean.check "none"`, is no failure: the theorem stays, and Lean warns that it uses
`sorry`, as for `certify` alone. -/
def declareIfProved (l : String) (stx : Syntax) : CommandElabM Unit := do
  let env₀ ← getEnv
  let log₀ := (← get).messages
  withScope (fun sc => { sc with opts := Elab.async.set sc.opts false }) do
    try elabCommand stx catch e => logException e
  let new := (← get).messages.unreported.toList.drop log₀.unreported.size
  let errors := new.filter (·.severity == .error)
  let env ← getEnv
  let thm := (← getCurrNamespace) ++ Name.mkSimple l
  let proof? := (env.find? thm <|> env.find? (mkPrivateName env thm)).bind
    (·.value? (allowOpaque := true))
  if errors.isEmpty && proof?.any (!·.hasSyntheticSorry) then return
  setEnv env₀
  modify fun st => { st with messages := { st.messages with
    unreported := new.foldl (fun a m => if m.severity == .error then a else a.push m)
      log₀.unreported } }
  let details := if errors.isEmpty then m!"the command declared no theorem `{thm}`"
    else MessageData.joinSep (errors.map (·.data)) "\n"
  -- the outcome, read off the first error, `certify`'s own
  let first ← ((errors.head?.map (·.data)).getD m!"").toString
  logError m!"certify_theory: `{l}` is not proved \
    ({Tamalean.Core.Refutation.Interactive.failureOutcome first}), and no theorem is declared \
    for it:\n{details}"

/-- The theorem that proves the statement `stmt`, if one does (`Interactive.theoremProving?`). -/
def provedBy? (stmt : Name) : CommandElabM (Option Name) := do
  unless (← getEnv).contains stmt do return none
  liftTermElabM <| Tamalean.Core.Refutation.Interactive.theoremProving? (mkConst stmt)

elab_rules : command
  | `(command| certify_theory $T:ident $[$fuel?:num]? $[only [$only?,*]]?) => do
      let env ← getEnv
      let ns ← getCurrNamespace
      let some thy := theoryNamed? env ns T.getId
        | let read := ((theoryInfoExt.getState env).toList.map (s!"`{·.1}`")).toArray.qsort
            (· < ·) |>.toList
          throwError "certify_theory: no theory `{T.getId}` that `tamarin_theory_file` read \
            (here or in an imported module){if read.isEmpty then "" else
              s!"; the theories read: {", ".intercalate read}"}"
      if thy.lemmas.isEmpty then
        throwError "certify_theory: the theory `{thy.name}` has no lemma"
      let byName : Std.HashMap String LemmaInfo :=
        thy.lemmas.foldl (fun m l => m.insert l.name l) {}
      let stmt (l : String) : Name := thy.name ++ `Lemmas ++ Name.mkSimple l
      -- the lemmas asked for
      let asked : Array String ← match only? with
        | none => pure (thy.lemmas.map (·.name))
        | some ls => ls.getElems.mapM fun l => do
            let n := l.getId.toString (escape := false)
            unless byName.contains n do
              throwErrorAt l "certify_theory: the theory `{thy.name}` has no lemma `{n}`; its \
                lemmas: {", ".intercalate (thy.lemmas.map (s!"`{·.name}`")).toList}"
            pure n
      let isSource (l : LemmaInfo) := l.sources && !l.existsTrace
      let sources := thy.lemmas.filter isSource
      -- the table the `[sources]` lemmas refine: wanted for a lemma that is none of them
      let tableName := (thy.name ++ `registry).appendAfter "_refinedTable"
      let tableWanted := !sources.isEmpty && asked.any (fun l => !(byName.get? l |>.any isSource))
      let (table, tableNote?) :=
        if !tableWanted then (false, none)
        else if env.contains tableName then
          let shown := if ns.isPrefixOf tableName then tableName.replacePrefix ns .anonymous
            else tableName
          (false, some s!"-- the table the `[sources]` lemmas refine is there already: \
            `{shown}`")
        else (true, none)
      -- what the lemmas asked for need: the `[sources]` lemmas for the table, and the lemmas
      -- each reuses, each unless a theorem proves it already
      let mut wanted : Std.HashSet String := asked.foldl (·.insert ·) {}
      let mut todo := asked.toList ++ (if table then (sources.map (·.name)).toList else [])
      let mut sourceThms : Array String := #[]
      while true do
        let l :: rest := todo | break
        todo := rest
        if wanted.contains l && !asked.contains l then continue
        if !asked.contains l then
          if (← provedBy? (stmt l)).isSome then continue
          wanted := wanted.insert l
        if let some info := byName.get? l then
          todo := (info.reused.getD #[]).toList ++ todo
      if table then
        for s in sources do
          if wanted.contains s.name then
            sourceThms := sourceThms.push (identText env s.name)
          else if let some thm ← provedBy? (stmt s.name) then
            sourceThms := sourceThms.push s!"_root_.{thm}"
      let cmds := certifyTheoryCommands env ns thy (fuel?.map (·.getNat)) wanted table tableNote?
        sourceThms
      let ref ← getRef
      liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion ref
        { suggestion := .string ("\n".intercalate (cmds.map (·.text)).toList) }
      -- exactly those commands, each in turn; an error is logged, and the next one runs.  A
      -- `theorem` is kept only where it proves its lemma (`declareIfProved`).  Under
      -- `tamalean.timing` they run one after the other (`Elab.async` off), so that each line
      -- gives the time of its command alone
      let timed := match Tamalean.Timing.wanted (← getOptions) with
        | .ok w => w.any
        | .error _ => false
      let info := SourceInfo.fromRef ref
      withScope (fun sc => if timed then { sc with opts := Elab.async.set sc.opts false } else sc) do
        for c in cmds do
          if c.text.startsWith "--" then continue
          match Parser.runParserCategory (← getEnv) `command c.text "<certify_theory>" with
          | .error e =>
            throwError "certify_theory: could not read the command\n{c.text}\nerror: {e}"
          | .ok stx =>
            match c.lemma? with
            | some l => declareIfProved l (withInfo info stx)
            | none =>
              try elabCommand (withInfo info stx)
              catch e => logException e

end Tamalean.Core.Frontend.Spthy
