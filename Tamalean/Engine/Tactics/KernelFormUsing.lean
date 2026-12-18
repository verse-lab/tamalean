module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public import Tamalean.Engine.Tactics.KernelForm
public meta import Tamalean.Engine.Tactics.KernelForm

/-!
# Kernel forms with twins: `kernel_form … using …`

A body partially evaluated by the kernel's own rules (`KernelForm.pe`, `KernelForm.lean`) is
definitionally the original.  A function written anew for the kernel (a twin:
a loop by the recursor in place of one compiled from structural recursion, a `Bool` equality in
place of a derived `DecidableEq`) is equal to its original by a theorem, not by definition.

`kernel_form f … using thm …` takes such theorems, each `@twin = @original`, and makes the copies
call the twins: the copy of a definition `c` is the partial evaluation of `c`'s body with each
original replaced by its twin, and each definition it uses by that definition's copy.  The copy is
then equal to `c` by a proof the command builds and the kernel checks: one congruence for each
constant replaced, from the theorem of that constant (`(kfuName c).eqc : @copy = @c`), and the
partial evaluation by `rfl`.  A constant is replaced in a body only where the body is well typed
with a variable in its place (the kernel checks that motive); elsewhere the body keeps the
original constant, which is always sound, and the command counts those.

Nothing is trusted: every copy and every equation is a declaration the kernel checks.
-/

public meta section

namespace Tamalean.Engine.KernelForm

open Lean Elab Command Meta

/-- The name of the copy of `c` that calls the twins. -/
def kfuName (c : Name) : Name := (`Tamalean.Engine.KFU).str c.toString

/-- The name of the equation of the copy of `c` with `c`, as constants: `@copy = @c`. -/
def kfuEqcName (c : Name) : Name := (kfuName c).str "eqc"

/-- The name of the equation of the copy of the root `c` with `c`, argument by argument. -/
def kfuEqName (c : Name) : Name := (kfuName c).str "eq"

/-- **Whether the copy of `c` differs from `c`**: `c` has a twin (`repl`), or is a definition that
uses an auxiliary definition, a constant with a twin, or a definition whose copy differs.  Such a
definition is put in `Walk.order`, after those it uses. -/
partial def visitU (env : Environment) (repl : Std.HashMap Name (Name × Name)) (c : Name) :
    StateM Walk Bool := do
  if repl.contains c then return true
  if let some b := (← get).dep[c]? then return b
  if auxiliary env c then
    modify fun s => { s with dep := s.dep.insert c true }
    if let some (.defnInfo d) := env.find? c then
      for u in d.value.getUsedConstants do
        discard <| visitU env repl u
    return true
  match (if c.getRoot != `Nat then env.find? c else none) with
  | some (.defnInfo d) =>
      modify fun s => { s with dep := s.dep.insert c false }
      if d.safety != .safe then return false
      let mut b := false
      for u in d.value.getUsedConstants ++ d.type.getUsedConstants do
        if (← visitU env repl u) then b := true
      modify fun s => { s with dep := s.dep.insert c b, order := if b then s.order.push c else s.order }
      return b
  | _ =>
      modify fun s => { s with dep := s.dep.insert c false }
      return false

/-- The constants of `e` with their universe levels, each once, in the order met. -/
partial def collectConsts (e : Expr) :
    StateM (Std.HashSet Expr × Array (Name × List Level)) Unit := do
  if (← get).1.contains e then return
  modify fun (seen, acc) => (seen.insert e, acc)
  match e with
  | .const n ls => modify fun (seen, acc) => (seen, if acc.contains (n, ls) then acc else acc.push (n, ls))
  | .app f a => collectConsts f; collectConsts a
  | .lam _ t b _ | .forallE _ t b _ => collectConsts t; collectConsts b
  | .letE _ t v b _ => collectConsts t; collectConsts v; collectConsts b
  | .mdata _ b | .proj _ _ b => collectConsts b
  | _ => return

/-- The constants of `e` with their universe levels (`collectConsts`). -/
def constsOf (e : Expr) : Array (Name × List Level) := ((collectConsts e).run ({}, #[])).2.2

/-- `kernel_form f g … using thm …`: the copies of `f`, `g`, … and of what they reach
(`kfuName`), calling the twins of the theorems `thm : @twin = @original`, each with its equation
(`kfuEqcName`), and for each root the equation argument by argument (`kfuEqName`). -/
elab "kernel_form " ids:ident+ " using " lems:ident+ : command => liftTermElabM do
  let env ← getEnv
  let mut repl : Std.HashMap Name (Name × Name) := {}
  for l in lems do
    let ln ← realizeGlobalConstNoOverloadWithInfo l
    let some (_, a, b) := (← getConstInfo ln).type.eq?
      | throwError "kernel_form: `{ln}` is not an equation"
    let (.const twin _, .const orig _) := (a, b)
      | throwError "kernel_form: `{ln}` is not `@twin = @original`"
    repl := repl.insert orig (twin, ln)
  let roots ← ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let (_, st) := (roots.forM fun c => discard <| visitU env repl c).run {}
  let cone : Std.HashSet Name := st.order.foldl (fun s c => s.insert c) {}
  let mut cache : Std.HashMap Expr Expr := {}
  let mut kept := 0
  let mut keptBy : Std.HashMap Name Nat := {}
  let mut replaced := 0
  for d in st.order do
    let some (.defnInfo di) := env.find? d | continue
    let us := di.levelParams.map mkLevelParam
    let (p, cache') := (pe env di.value).run cache
    cache := cache'
    -- one congruence for each constant with a twin or a copy
    let mut e := p
    let mut proof? : Option Expr := none
    for (n, ls) in constsOf p do
      let target? : Option (Name × Name) :=
        if let some (twin, lem) := repl[n]? then some (twin, lem)
        else if cone.contains n && n != d then some (kfuName n, kfuEqcName n) else none
      let some (target, lem) := target? | continue
      let ci ← getConstInfo n
      let ty := ci.type.instantiateLevelParams ci.levelParams ls
      let motive ← withLocalDeclD `x ty fun x => do
        mkLambdaFVars #[x] (e.replace fun s => if s == .const n ls then some x else none)
      -- the body with a variable in the constant's place must be well typed, at the type of
      -- the body with the constant
      let ok := match Kernel.check (← getEnv) {} motive with
        | .ok (.forallE _ _ b _) => !b.hasLooseBVars
        | _ => false
      let h? ← if ok then (try some <$> mkCongrArg motive (mkConst lem ls) catch _ => pure none)
        else pure none
      let some h := h?
        | kept := kept + 1
          keptBy := keptBy.insert n (keptBy.getD n 0 + 1)
          continue
      replaced := replaced + 1
      e := e.replace fun s => if s == .const n ls then some (.const target ls) else none
      proof? := some (← match proof? with
        | none => pure h
        | some pr => mkEqTrans h pr)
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
  for c in roots do
    unless cone.contains c do
      throwError "kernel_form: `{c}` is its own kernel form"
    let ci ← getConstInfo c
    let us := ci.levelParams.map mkLevelParam
    let (type, value) ← forallTelescope ci.type fun xs _ => do
      let a := mkAppN (mkConst (kfuName c) us) xs
      let b := mkAppN (mkConst c us) xs
      let mut pr := mkConst (kfuEqcName c) us
      for x in xs do
        pr ← mkCongrFun pr x
      return (← mkForallFVars xs (← mkEq a b), ← mkLambdaFVars xs pr)
    withExporting <| addDecl (.thmDecl {
      name := kfuEqName c, levelParams := ci.levelParams, type, value })
  let most := (keptBy.toArray.qsort fun a b => a.2 > b.2).toList.take 12
  logInfo m!"kernel_form: {st.order.size} definitions copied; {replaced} constants replaced by a \
    twin or a copy, {kept} kept where the body is not well typed with a variable in their place \
    (most often: {most})"

end Tamalean.Engine.KernelForm
