module

public import Lean.Elab.Command
public meta import Lean.Elab.Command
public meta import Lean.Meta.Match.MatcherInfo

/-!
# Kernel forms: the checker's definitions as the kernel evaluates them fastest

The kernel checks a plan by evaluating the checker.  A function compiled from structural recursion
is `T.brecOn x f._f`: each step of the kernel's evaluation unfolds `brecOn`, its `go`, the
functional `f._f`, a matcher and `T.casesOn` before it reaches the recursor, and a `match` alone
unfolds a matcher and `casesOn`.  The same function with those auxiliary definitions unfolded and
simplified away is one application of the recursor whose cases are the function's own, and the
kernel evaluates it in a fraction of the steps.

`kernel_form f g …` makes that copy of `f`, `g`, … and of every definition they reach
(`KernelForm.kfName`): each copy's body is the original's, **partially evaluated by the kernel's
own rules** (`KernelForm.pe`): the auxiliary definitions unfolded (matchers, `casesOn`, `brecOn`,
the functionals `._f`), beta, the recursor applied to a constructor, a projection of a
constructor.  So a copy is definitionally its original, and the command proves it for each root,
by `rfl` (`kfName f ++ eq`): the kernel checks every copy as it checks any definition, and the
equation.  Nothing is trusted: a wrong copy would not type check, or the equation would not hold.

The copies are for the kernel only.  They apply recursors, which compiled code cannot run, and are
not compiled; a tactic states the kernel's evaluation on the copy and turns the result into the
original's by the equation.

The definitions under `Nat` are never copied: the kernel computes `Nat.add`, `Nat.beq`,
`Nat.div`, … on literals by their names.
-/

public meta section

namespace Tamalean.Engine.KernelForm

open Lean Elab Command Meta

/-- An auxiliary definition that a function written with the recursor would not go through: a
matcher, `casesOn`, a case analysis with a default branch (`_sparseCasesOn`), `brecOn` and its
`go`, and the functional of a structural recursion (`f._f`). -/
def auxiliary (env : Environment) (n : Name) : Bool :=
  Lean.Meta.isMatcherCore env n || isCasesOnRecursor env n
    || (n.isStr && (n.getString!.splitOn "_sparseCasesOn_").length > 1)
    || (n.toString.splitOn "brecOn").length > 1
    || (n.isStr && n.getString! == "_f")

/-- A recursor applied to a constructor: the constructor's case. -/
def iota? (env : Environment) (f : Expr) (args : Array Expr) : Option Expr :=
  match f with
  | .const n ls =>
    match env.find? n with
    | some (.recInfo r) =>
        let majorIdx := r.numParams + r.numMotives + r.numMinors + r.numIndices
        if majorIdx < args.size then
          let major := args[majorIdx]!
          match major.getAppFn with
          | .const cn _ =>
            match env.find? cn, r.rules.find? (·.ctor == cn) with
            | some (.ctorInfo c), some rule =>
                let rhs := rule.rhs.instantiateLevelParams r.levelParams ls
                let fields := major.getAppArgs.extract c.numParams major.getAppNumArgs
                let e := rhs.beta (args.extract 0 (r.numParams + r.numMotives + r.numMinors) ++ fields)
                some (mkAppN e (args.extract (majorIdx + 1) args.size)).headBeta
            | _, _ => none
          | _ => none
        else none
    | _ => none
  | _ => none

/-- Field `i` of a constructor application. -/
def field? (env : Environment) (i : Nat) (b : Expr) : Option Expr :=
  match b.getAppFn with
  | .const cn _ =>
    match env.find? cn with
    | some (.ctorInfo c) =>
        if c.numParams + i < b.getAppNumArgs then some b.getAppArgs[c.numParams + i]! else none
    | _ => none
  | _ => none

/-- **Partial evaluation by the kernel's own rules**: the auxiliary definitions unfolded
(`auxiliary`), beta, the recursor on a constructor (`iota?`), the projection of a constructor.
What is left of a function compiled from structural recursion is one application of the recursor
whose cases are the function's.  The result is definitionally the term. -/
partial def pe (env : Environment) (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app .. =>
        let f ← pe env e.getAppFn
        let args ← e.getAppArgs.mapM (pe env)
        if f.isLambda then pe env (f.beta args)
        else match f with
        | .const n ls =>
            if auxiliary env n then
              match env.find? n with
              | some (.defnInfo d) =>
                  pe env ((d.value.instantiateLevelParams d.levelParams ls).beta args)
              | _ => pure (mkAppN f args)
            else if let some r := iota? env f args then pe env r
            else match env.getProjectionFnInfo? n with
              | some info =>
                  if info.numParams < args.size then
                    match field? env info.i args[info.numParams]! with
                    | some v => pe env (mkAppN v (args.extract (info.numParams + 1) args.size))
                    | none => pure (mkAppN f args)
                  else pure (mkAppN f args)
              | none => pure (mkAppN f args)
        | _ => pure (mkAppN f args)
    | .lam n t b bi => pure (.lam n t (← pe env b) bi)
    | .letE n t v b nd => pure (.letE n t (← pe env v) (← pe env b) nd)
    | .mdata d b => pure (.mdata d (← pe env b))
    | .proj s i b =>
        let b ← pe env b
        match field? env i b with
        | some v => pure v
        | none => pure (.proj s i b)
    | _ => pure e
  modify (·.insert e r)
  return r

/-- The definitions to copy, in the order of their dependencies, and what is known of each
constant visited: whether a copy of it differs from it. -/
structure Walk where
  dep : Std.HashMap Name Bool := {}
  order : Array Name := #[]

/-- **Whether the kernel form of `c` differs from `c`**: `c` is a definition that uses an auxiliary
definition, or a definition whose form differs.  Such a definition is put in `Walk.order`, after
those it uses. -/
partial def visit (env : Environment) (c : Name) : StateM Walk Bool := do
  if let some b := (← get).dep[c]? then return b
  if auxiliary env c then
    -- its body goes into the copies of its callers: what it uses is copied
    modify fun s => { s with dep := s.dep.insert c true }
    if let some (.defnInfo d) := env.find? c then
      for u in d.value.getUsedConstants do
        discard <| visit env u
    return true
  match (if c.getRoot != `Nat then env.find? c else none) with
  | some (.defnInfo d) =>
      modify fun s => { s with dep := s.dep.insert c false }
      if d.safety != .safe then return false
      let mut b := false
      for u in d.value.getUsedConstants ++ d.type.getUsedConstants do
        if (← visit env u) then b := true
      modify fun s => { s with dep := s.dep.insert c b, order := if b then s.order.push c else s.order }
      return b
  | _ =>
      modify fun s => { s with dep := s.dep.insert c false }
      return false

/-- **The name of the kernel form of `c`**: one component under `Tamalean.Engine.KF`, so that the copy of
a private definition has a name of its own too. -/
def kfName (c : Name) : Name := (`Tamalean.Engine.KF).str c.toString

/-- The name of the equation of the kernel form of the root `c` with `c`. -/
def kfEqName (c : Name) : Name := (kfName c).str "eq"

/-- `kernel_form f g …`: the kernel forms of `f`, `g`, … and of every definition they reach
(`kfName`), each checked by the kernel, and for each root the equation
`∀ xs, kfName f xs = f xs`, by `rfl` (`kfEqName`). -/
elab "kernel_form " ids:ident+ : command => liftTermElabM do
  let env ← getEnv
  let roots ← ids.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let (_, st) := (roots.forM fun c => discard <| visit env c).run {}
  let cone : Std.HashSet Name := st.order.foldl (fun s c => s.insert c) {}
  let ren := fun (e : Expr) => e.replace fun e => match e with
    | .const n ls => if cone.contains n then some (.const (kfName n) ls) else none
    | _ => none
  let mut cache : Std.HashMap Expr Expr := {}
  for d in st.order do
    let some (.defnInfo di) := env.find? d | continue
    let (v, cache') := (pe env di.value).run cache
    cache := cache'
    let value := ren v
    let decl := Declaration.defnDecl {
      name := kfName d, levelParams := di.levelParams, type := ren di.type, value,
      hints := .regular (getMaxHeight (← getEnv) value + 1), safety := .safe, all := [kfName d] }
    withExporting <| addDecl decl (forceExpose := true)
  for c in roots do
    unless cone.contains c do
      throwError "kernel_form: `{c}` is its own kernel form"
    let ci ← getConstInfo c
    let us := ci.levelParams.map mkLevelParam
    let (type, value) ← forallTelescope ci.type fun xs _ => do
      let a := mkAppN (mkConst (kfName c) us) xs
      let b := mkAppN (mkConst c us) xs
      return (← mkForallFVars xs (← mkEq a b), ← mkLambdaFVars xs (← mkEqRefl b))
    withExporting <| addDecl (.thmDecl {
      name := kfEqName c, levelParams := ci.levelParams, type, value })

end Tamalean.Engine.KernelForm
