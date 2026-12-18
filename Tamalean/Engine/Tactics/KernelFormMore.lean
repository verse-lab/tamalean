module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public import Tamalean.Engine.Tactics.KernelFormUsing
public meta import Tamalean.Engine.Tactics.KernelFormUsing

/-!
# Kernel forms beside the checker's: `kernel_form_more … using …`

`kernel_form … using …` (`KernelFormUsing.lean`) copies a definition and everything it reaches.
Run a second time on a definition whose cone meets the checker's (`LeafPlanKernelFormUsing.lean`),
it would copy again what the checker's form already copied, under the same names.
`kernel_form_more f … using thm …` makes the copies of `f`, … and of what they reach that has no
copy yet, and takes every copy already made (`Tamalean.Engine.KFU.c`, with its equation
`Tamalean.Engine.KFU.c.eqc : @copy = @c`) as a twin: a new copy calls the old one, by the same
congruence that makes a copy call a twin.  The twins of `using` take precedence over copies.

`kernelFormOf e` does the same to a closed term at a use: it replaces each constant of `e` that has
a copy (or a twin among `coreTwins`) and proves `e' = e`, which a command proving `lhs = rhs` by
evaluation uses to have the kernel evaluate `e'` instead (`SourceTables.lean`'s equations of a
table's case data).

Nothing is trusted: every copy and every equation is a declaration the kernel checks.
-/

public meta section

namespace Tamalean.Engine.KernelForm

open Lean Elab Command Meta

/-- The copies already made, as twins: `c ↦ (Tamalean.Engine.KFU.c, Tamalean.Engine.KFU.c.eqc)`. -/
def existingCopies (env : Environment) : Std.HashMap Name (Name × Name) := Id.run do
  let mut m : Std.HashMap Name (Name × Name) := {}
  for (n, _) in env.constants.toList do
    if let .str (.str p orig) "eqc" := n then
      if p == `Tamalean.Engine.KFU then
        m := m.insert orig.toName (kfuName orig.toName, n)
  return m

/-- The twin and the theorem of each `@twin = @original` of `lems`. -/
def twinsOf (lems : Array Name) : MetaM (Std.HashMap Name (Name × Name)) := do
  let mut repl : Std.HashMap Name (Name × Name) := {}
  for ln in lems do
    let some (_, a, b) := (← getConstInfo ln).type.eq?
      | throwError "kernel_form: `{ln}` is not an equation"
    let (.const twin _, .const orig _) := (a, b)
      | throwError "kernel_form: `{ln}` is not `@twin = @original`"
    repl := repl.insert orig (twin, ln)
  return repl

/-- **`e` with the constants of `repl` and of `cone` replaced**, each where the term stays well
typed with a variable in its place, and the proof `e' = e`, by one congruence for each constant
replaced (from its theorem, or for a copy of `cone` from `kfuEqcName`); `none` for the proof where
nothing is replaced.  `self` is not replaced (a definition's own name in its body). -/
def replaceConsts (repl : Std.HashMap Name (Name × Name)) (cone : Std.HashSet Name)
    (self : Name) (p : Expr) : MetaM (Expr × Option Expr × Nat × Nat) := do
  let mut e := p
  let mut proof? : Option Expr := none
  let mut kept := 0
  let mut replaced := 0
  for (n, ls) in constsOf p do
    let target? : Option (Name × Name) :=
      if let some (twin, lem) := repl[n]? then some (twin, lem)
      else if cone.contains n && n != self then some (kfuName n, kfuEqcName n) else none
    let some (target, lem) := target? | continue
    let ci ← getConstInfo n
    let ty := ci.type.instantiateLevelParams ci.levelParams ls
    let motive ← withLocalDeclD `x ty fun x => do
      mkLambdaFVars #[x] (e.replace fun s => if s == .const n ls then some x else none)
    let ok := match Kernel.check (← getEnv) {} motive with
      | .ok (.forallE _ _ b _) => !b.hasLooseBVars
      | _ => false
    let h? ← if ok then (try some <$> mkCongrArg motive (mkConst lem ls) catch _ => pure none)
      else pure none
    let some h := h?
      | kept := kept + 1
        continue
    replaced := replaced + 1
    e := e.replace fun s => if s == .const n ls then some (.const target ls) else none
    proof? := some (← match proof? with
      | none => pure h
      | some pr => mkEqTrans h pr)
  return (e, proof?, replaced, kept)

/-- `kernel_form_more f g … using thm …`: `kernel_form … using …`, with every copy already made
(`existingCopies`) taken as a twin, so that only what has no copy yet is copied; a root with a
copy already is skipped. -/
elab "kernel_form_more " ids:ident+ " using " lems:ident+ : command => liftTermElabM do
  let env ← getEnv
  let lemNames ← lems.mapM fun l => realizeGlobalConstNoOverloadWithInfo l
  let mut repl := existingCopies env
  for (orig, tw) in (← twinsOf lemNames).toList do
    repl := repl.insert orig tw
  let roots ← ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let (_, st) := (roots.forM fun c => discard <| visitU env repl c).run {}
  let cone : Std.HashSet Name := st.order.foldl (fun s c => s.insert c) {}
  let mut cache : Std.HashMap Expr Expr := {}
  let mut kept := 0
  let mut replaced := 0
  for d in st.order do
    let some (.defnInfo di) := env.find? d | continue
    let us := di.levelParams.map mkLevelParam
    let (p, cache') := (pe env di.value).run cache
    cache := cache'
    let (e, proof?, r, k) ← replaceConsts repl cone d p
    replaced := replaced + r
    kept := kept + k
    let decl := Declaration.defnDecl {
      name := kfuName d, levelParams := di.levelParams, type := di.type, value := e,
      hints := .regular (getMaxHeight (← getEnv) e + 1), safety := .safe, all := [kfuName d] }
    withExporting <| addDecl decl (forceExpose := true)
    let stmt ← mkEq (mkConst (kfuName d) us) (mkConst d us)
    let proof ← match proof? with
      | none => mkEqRefl (mkConst d us)
      | some pr => pure pr
    withExporting <| addDecl (.thmDecl {
      name := kfuEqcName d, levelParams := di.levelParams, type := stmt,
      value := ← mkExpectedTypeHint proof stmt })
  logInfo m!"kernel_form_more: {st.order.size} definitions copied; {replaced} constants replaced \
    by a twin or a copy, {kept} kept where the body is not well typed with a variable in their \
    place"

/-- The twins of the core library's list functions (`KernelLists.lean`), by their theorems. -/
def coreTwinLemmas : List Name :=
  [`Tamalean.Engine.K.append_eq, `Tamalean.Engine.K.map_eq, `Tamalean.Engine.K.filter_eq,
    `Tamalean.Engine.K.filterMap_eq, `Tamalean.Engine.K.flatMap_eq, `Tamalean.Engine.K.flatten_eq,
    `Tamalean.Engine.K.foldr_eq, `Tamalean.Engine.K.any_eq, `Tamalean.Engine.K.all_eq]

/-- **A closed term with its constants replaced by their copies** (`existingCopies`, where a copy
was made: `kernel_form`, `kernel_form_more`), a registry by its literal (`r.kernelLit`, with
`r.kernelLit_eq`, `kernel_registry`), or by their core twins (`coreTwinLemmas`), and the proof
`e' = e`; `none` where nothing is replaced.  A command proving an equation by evaluation has the
kernel evaluate `e'` and turns the result into one about `e` by the proof. -/
def kernelFormOf (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let env ← getEnv
  let mut repl : Std.HashMap Name (Name × Name) := {}
  for (n, _) in constsOf e do
    if env.contains (kfuEqcName n) then
      repl := repl.insert n (kfuName n, kfuEqcName n)
    else if env.contains (n ++ `kernelLit_eq) then
      repl := repl.insert n (n ++ `kernelLit, n ++ `kernelLit_eq)
  for (orig, tw) in (← twinsOf ((coreTwinLemmas.filter env.contains).toArray)).toList do
    repl := repl.insert orig tw
  let (e', proof?, _, _) ← replaceConsts repl {} .anonymous e
  return proof?.map (e', ·)

/-- `kernel_form_decide` proves an equation `a = b` whose `b` is a value (`… = true`) by the
kernel's evaluation of the kernel form of `a` (`kernelFormOf`: its constants' copies, the
registry's literal, the core twins), turned into the equation about `a` by the copies' proved
equations; where `a` has nothing to replace, or the goal is no equation, `decide +kernel`, and so
with `tamalean.kernelPrecompute false`.  The frontend states the exposure tables' checks with it
(`emitExposureTable`). -/
syntax (name := kernelFormDecide) "kernel_form_decide" : tactic

open Lean.Elab.Tactic in
@[tactic kernelFormDecide] def evalKernelFormDecide : Tactic := fun _ => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let precompute := tamalean.kernelPrecompute.get (← getOptions)
  if let (some (_, a, b), true) := (ty.eq?, precompute) then
    if !a.hasFVar && !a.hasMVar then
      if let some (a', h) ← kernelFormOf a then
        let h₁ ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq a' b)
        g.assign (← mkEqTrans (← mkEqSymm h) h₁)
        replaceMainGoal []
        return
  evalTactic (← `(tactic| decide +kernel))

end Tamalean.Engine.KernelForm
