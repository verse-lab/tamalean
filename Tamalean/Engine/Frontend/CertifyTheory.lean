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
those restrictions.

**A lemma it does not prove is a failed theorem**, as a `theorem` written by hand: `certify`'s
error says why (an attack, with its trace; no trace; or no verdict), and Lean's error recovery
declares the theorem with `sorry`.  A later lemma that reuses it is still proved, with it, as
Tamarin reuses a `[reuse]` lemma whatever the outcome of its proof (`gatherReusableLemmas`,
`lib/theory/src/CloseRule.hs`); that later theorem depends on `sorryAx`, which `#print axioms`
shows.

`certify_theory NAME n` gives every `certify` the fuel `n`.  With `tamalean.timing`, each
`certify` and the table report their outcome and time, and the commands run one after the other
(`Elab.async` off), so that each time is that of its command alone.  The model's guidance to Tamarin's search
is not used: each `certify` ranks by the model's `DefaultHeuristic`; a ranking that ports the
guidance is given by editing the commands (`ranked_by h`).
-/

public meta section

namespace Tamalean.Engine.Frontend.Spthy

open Lean Lean.Elab Lean.Elab.Command

/-- `certify_theory NAME [fuel]` — prove the lemmas of the theory `NAME` that
`tamarin_theory_file` read, as Tamarin proves its file: the `[sources]` lemmas by induction, the
table they refine (`source_table with`), then every other lemma in the order of the file, by
induction where it has `[use_induction]`, with the lemmas Tamarin reuses written out (`with
[Lemmas.a, …]`).  It offers the commands as "Try this" and elaborates exactly those, in the
namespace `NAME.Proofs`.  `fuel` is every `certify`'s fuel.  See
`Tamalean/Engine/Frontend/CertifyTheory.lean`. -/
syntax (name := certifyTheoryStx) "certify_theory " ident (ppSpace num)? : command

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

/-- **The commands `certify_theory` elaborates**, in order, for the theory `thy` from the
namespace `ns`: the `[sources]` lemmas, the table they refine where another lemma needs it, and
the other lemmas. -/
def certifyTheoryCommands (env : Environment) (ns : Name) (thy : TheoryInfo) (fuel? : Option Nat) :
    Array String := Id.run do
  let id := identText env
  -- the namespace of the proofs, and the statements' names from it
  let (proofs, lemmas) :=
    if ns.isPrefixOf thy.name && ns != thy.name then
      (s!"{thy.name.replacePrefix ns .anonymous}.Proofs", "Lemmas")
    else if ns == thy.name then ("Proofs", "Lemmas")
    else (s!"{thy.name}.Proofs", s!"_root_.{thy.name}.Lemmas")
  let theoremOf (l : LemmaInfo) : String :=
    let ind := !l.existsTrace && (l.sources || l.useInduction)
    let reused := (l.reused.getD #[]).toList
    s!"theorem {id l.name} : {lemmas}.{id l.name} := by\n  certify" ++
      (if ind then " by_induction" else "") ++
      (match fuel? with | some n => s!" {n}" | none => "") ++
      (if reused.isEmpty then ""
       else s!" with [{", ".intercalate (reused.map (s!"{lemmas}.{id ·}"))}]")
  let isSource (l : LemmaInfo) := l.sources && !l.existsTrace
  let (sources, others) := thy.lemmas.partition isSource
  let mut out := #[s!"namespace {proofs}"]
  out := out ++ sources.map theoremOf
  if !sources.isEmpty && !others.isEmpty then
    out := out.push s!"source_table with [{", ".intercalate (sources.map (id ·.name)).toList}]"
  out := out ++ others.map theoremOf
  out.push s!"end {proofs}"

/-- `stx` with every position replaced by `info`'s, so that its messages are at the command. -/
partial def withInfo (info : SourceInfo) : Syntax → Syntax
  | .node _ k args => .node info k (args.map (withInfo info))
  | .atom _ v => .atom info v
  | .ident _ raw n pre => .ident info raw n pre
  | .missing => .missing

elab_rules : command
  | `(command| certify_theory $T:ident $[$fuel?:num]?) => do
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
      let cmds := certifyTheoryCommands env ns thy (fuel?.map (·.getNat))
      let ref ← getRef
      liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion ref
        { suggestion := .string ("\n".intercalate cmds.toList) }
      -- exactly those commands, each in turn; an error is logged, and the next one runs.  Under
      -- `tamalean.timing` they run one after the other (`Elab.async` off), so that each line
      -- gives the time of its command alone
      let timed := match Tamalean.Engine.Timing.wanted (← getOptions) with
        | .ok w => w.any
        | .error _ => false
      let info := SourceInfo.fromRef ref
      withScope (fun sc => if timed then { sc with opts := Elab.async.set sc.opts false } else sc) do
        for c in cmds do
          match Parser.runParserCategory (← getEnv) `command c "<certify_theory>" with
          | .error e => throwError "certify_theory: could not read the command\n{c}\nerror: {e}"
          | .ok stx =>
            try elabCommand (withInfo info stx)
            catch e => logException e

end Tamalean.Engine.Frontend.Spthy
