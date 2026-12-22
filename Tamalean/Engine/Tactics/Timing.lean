module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# The time and the outcome of each command: `tamalean.timing`

With `set_option tamalean.timing "text"`, each of `tamarin_theory_file`, `certify`,
`certify_all_traces` and `source_table` logs one line when it is done: what it worked on, its
outcome, the milliseconds it took, and the declaration it made where it names it only when done
(`declaration`: the table of `source_table with [...]`).  With `"json"` the line is one JSON
object, for a script.

```
certify: `Tamalean.Examples.DH.Proofs.ni_agreement_init`: proved in 812 ms
{"command":"certify","lemma":"ni_agreement_init","ms":812,"name":"Tamalean.Examples.DH.Proofs.ni_agreement_init","outcome":"proved"}
```

**What the time is.**  `certify` and `certify_all_traces` count everything they do: the search,
the plan's checks, and the kernel's check of the whole proof, which the option makes before the
line is written (the goal is closed by an auxiliary theorem the kernel checks at once, with the
same plan; `Interactive.withTiming`).  `source_table` and `tamarin_theory_file` make the kernel
check each declaration they add before the next (`Elab.async` off for the command), so that their
time is the whole work too.  Lean elaborates the theorems of a file in parallel where it can
(`Elab.async`); for times measured one command at a time, set `Elab.async false` as well.  The
option `tamalean.timePhases` splits the time of each search into its phases.

**The outcomes.**  `certify` and `certify_all_traces`: `proved`; `attack found` (an all-traces
lemma is false: the kernel checked a trace that violates it); `no trace` (an exists-trace lemma is
false: the search proved that no trace satisfies it); `no verdict` (any other failure, with the
first line of its error).  `source_table`: `made` or `failed`.  `tamarin_theory_file`: `read` or
`rejected`.

**Following a long run.**  Lake passes on what a module prints only when the module is done.  With
`set_option tamalean.timingFile "path"` (or `lake lean F.lean -- -Dtamalean.timingFile=path`) each
line is also appended to that file as soon as it is known, in the form `tamalean.timing` gives
(`"json"` where that option is not set), and so is a line when a command starts (`"event":
"start"`), with the same `name` as its line when done, so that a script can pair the two, follow
the run, and stop a command that runs too long.

For measurements only: what is proved is the same with the option and without it.
-/

public meta section

/-- **The line each command logs when it is done** (`Tamalean.Engine.Timing`): `""` (the default),
none; `"text"`, one line for a person; `"json"`, one JSON object per line, for a script. -/
register_option tamalean.timing : String := {
  defValue := ""
  descr := "tamarin_theory_file, certify, certify_all_traces and source_table log their \
    outcome and time when they are done: \"text\" for a person, \"json\" for a script (empty: \
    nothing)"
}

/-- **A file the timing lines are appended to at once** (`Tamalean.Engine.Timing`), with a line when a
command starts, so that a script can follow a run while Lean runs; empty (the default): none. -/
register_option tamalean.timingFile : String := {
  defValue := ""
  descr := "a file each timing line is appended to as soon as it is known, and a line when a \
    command starts (with tamalean.timing's form, \"json\" where it is not set)"
}

namespace Tamalean.Engine.Timing

open Lean Lean.Elab Lean.Elab.Command

/-- The two forms of a line. -/
inductive Form where
  | text | json
  deriving BEq, Inhabited

/-- The form `tamalean.timing` names, `none` where it is not set; an error for another value. -/
def form? (opts : Options) : Except String (Option Form) :=
  match tamalean.timing.get opts with
  | "" => .ok none
  | "text" => .ok (some .text)
  | "json" => .ok (some .json)
  | other => .error s!"tamalean.timing: no form \"{other}\"; the forms are \"text\" (for a \
      person) and \"json\" (for a script)"

/-- **One line**: the command, what it worked on (`name`: a declaration, a table, a file), the
declaration it made where `name` is another, the lemma whose statement a proof proves, where it is
one of a `.spthy` file's (`NAME.Lemmas.l`), the outcome, the milliseconds, and the first line of
the error where it failed. -/
structure Line where
  command : String
  name : String
  declaration? : Option String := none
  lemma? : Option String := none
  outcome : String
  ms : Nat
  message? : Option String := none
  /-- The milliseconds of the searches the command ran, where it reports them
  (`tamalean.timePhases`): the part of `ms` that is search, failed searches included. -/
  searchMs? : Option Nat := none
  deriving Inhabited

/-- The line for a person. -/
def Line.text (l : Line) : String :=
  s!"{l.command}: `{l.name}`" ++
    (match l.declaration? with | some d => s!" (declaration `{d}`)" | none => "") ++
    s!": {l.outcome} in {l.ms} ms" ++
    match l.message? with
    | some m => s!": {m}"
    | none => ""

/-- The line for a script: one JSON object. -/
def Line.json (l : Line) : String :=
  (Json.mkObj <|
    [("command", toJson l.command), ("name", toJson l.name)] ++
    (match l.declaration? with | some d => [("declaration", toJson d)] | none => []) ++
    (match l.lemma? with | some x => [("lemma", toJson x)] | none => []) ++
    [("outcome", toJson l.outcome), ("ms", toJson l.ms)] ++
    (match l.searchMs? with | some n => [("search_ms", toJson n)] | none => []) ++
    (match l.message? with | some m => [("message", toJson m)] | none => [])).compress

/-- The line that a command starts, for the file: in the form `form`. -/
def startLine (form : Form) (command name : String) (lemma? : Option String := none) : String :=
  match form with
  | .text => s!"{command}: `{name}`: started"
  | .json => (Json.mkObj <|
      [("command", toJson command), ("name", toJson name)] ++
      (match lemma? with | some x => [("lemma", toJson x)] | none => []) ++
      [("event", toJson "start")]).compress

/-- Append `line` to the file `path`, at once. -/
def append (path : String) (line : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn line
  h.flush

/-- What the options ask for: the form of the line logged (none: no line), and the file, with the
form of its lines. -/
structure Wanted where
  logged? : Option Form
  file? : Option (String × Form)

/-- What the options `opts` ask for; an error for an unknown form. -/
def wanted (opts : Options) : Except String Wanted := do
  let f? ← form? opts
  let path := tamalean.timingFile.get opts
  return { logged? := f?, file? := if path.isEmpty then none else some (path, f?.getD .json) }

/-- Whether the options ask for any timing. -/
def Wanted.any (w : Wanted) : Bool := w.logged?.isSome || w.file?.isSome

/-- The first line of `s`, at most 300 characters. -/
def firstLine (s : String) : String :=
  let l := ((s.splitOn "\n").headD "").trimAscii.toString
  if l.length ≤ 300 then l else (l.take 300).toString ++ " …"

/-- **Report a line**: log it (`log`, in the form asked for), and append it to the file. -/
def report [Monad m] [MonadLiftT IO m] (w : Wanted) (l : Line) (log : String → m Unit) :
    m Unit := do
  if let some f := w.logged? then
    log (if f == .json then l.json else l.text)
  if let some (path, f) := w.file? then
    (append path (if f == .json then l.json else l.text) : IO Unit)

/-- **Report that a command starts**, in the file only. -/
def reportStart [Monad m] [MonadLiftT IO m] (w : Wanted) (command name : String)
    (lemma? : Option String := none) : m Unit := do
  if let some (path, f) := w.file? then
    (append path (startLine f command name lemma?) : IO Unit)

/-- Run the command elaborator `k` with `Elab.async` off, so that the kernel checks each
declaration it adds before the next, and with the timing options off, so that the commands `k`
elaborates (the tables `tamarin_theory_file` makes) write no lines of their own; set the options
back afterwards. -/
def withSync (k : CommandElabM α) : CommandElabM α := do
  let before := (← getScope).opts
  let names := [Elab.async.name, tamalean.timing.name, tamalean.timingFile.name]
  modifyScope fun sc => { sc with
    opts := tamalean.timingFile.set (tamalean.timing.set (Elab.async.set sc.opts false) "") "" }
  try k
  finally
    let restore (o : Options) (n : Name) : Options :=
      match before.find? n with
      | some v => o.insert n v
      | none => o.erase n
    modifyScope fun sc => { sc with opts := names.foldl restore sc.opts }

/-- **A command, timed** (`tamalean.timing`): `k` run with `Elab.async` off, and one line when it
is done: `ok` as its outcome, or `failed` where it logged an error or threw one (which is thrown
on), with the first line of the first error.  `name` names what the command works on, in both
lines; `k` may return the declaration it made, which the end line gives where its name differs. -/
def timedCommand (command name : String) (ok failed : String)
    (k : CommandElabM (Option String)) : CommandElabM Unit := do
  let w ← match wanted (← getOptions) with
    | .ok w => pure w
    | .error e => throwError e
  unless w.any do
    discard k
    return
  reportStart w command name
  let n₀ := (← get).messages.unreported.size
  let t₀ ← IO.monoMsNow
  -- the first error `k` logged, if any
  let firstError : CommandElabM (Option String) := do
    let new := (← get).messages.unreported.toList.drop n₀
    match new.find? (·.severity == .error) with
    | some m => return some (firstLine (← m.data.toString))
    | none => return none
  try
    let name' ← withSync k
    let ms := (← IO.monoMsNow) - t₀
    let err? ← firstError
    report w { command, name, declaration? := name'.filter (· != name),
               outcome := if err?.isSome then failed else ok, ms, message? := err? } (logInfo ·)
  catch e =>
    let ms := (← IO.monoMsNow) - t₀
    let err? ← firstError
    let msg ← match err? with
      | some m => pure m
      | none => pure (firstLine (← e.toMessageData.toString))
    report w { command, name, outcome := failed, ms, message? := some msg } (logInfo ·)
    throw e

end Tamalean.Engine.Timing
