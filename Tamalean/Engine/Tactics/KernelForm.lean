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

Here is that simplification: a body **partially evaluated by the kernel's own rules**
(`KernelForm.pe`): the auxiliary definitions unfolded (matchers, `casesOn`, `brecOn`, the
functionals `._f`), beta, the recursor applied to a constructor, a projection of a constructor,
which is definitionally the body.  `kernel_form f g … using thm …` (`KernelFormUsing.lean`)
copies `f`, `g`, … and every definition they reach with their bodies so simplified, calling the
twins written for the kernel, and proves each copy equal to its original; `kernel_form_more`
(`KernelFormMore.lean`) copies what has no copy yet.  Nothing is trusted: the kernel checks every
copy as it checks any definition, and every equation.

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

end Tamalean.Engine.KernelForm
