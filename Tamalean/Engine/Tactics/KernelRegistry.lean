module

public import Lean.Elab.Command
public import Lean.Elab.Tactic.Basic
public import Tamalean.Engine.Proof.Checker.RegistryAlong
public import Tamalean.Engine.Tactics.RegistryRecord
public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Tamalean.Engine.Proof.Checker.RegistryAlong
public meta import Tamalean.Engine.Tactics.RegistryRecord

/-!
# A model's registry as a literal, once: `kernel_registry`

A model's registry is a computation: `SplitAttacker.registry ts ps` computes the split attacker's
rules from the model's equations and symbols.  The kernel evaluates it again in every declaration
that reads a rule (its caches last one declaration): every piece of every plan, every entry of a
source table.  On WireGuard that is more each time than a short plan costs.

`kernel_registry r`, for a registry `r` that is a constant, writes it once as a literal:

* `r.kernelLit`, the registry with its rules evaluated to constructors (`deepNorm`: the kernel
  evaluates each part to its head constructor, strings are computed by compiled code and written
  as literals; proofs, types and functions are kept as they are);
* `r.kernelLit_eq : r.kernelLit = r`, by `rfl`: the kernel checks it once, by evaluating `r`.

Nothing is trusted: a wrong literal would not type check, or its equation would not hold.  The
tactics then check a plan on the literal (`Interactive.evalEqProof`, unless
`tamalean.kernelPrecompute` is off), with the model's normalizer and evidence carried along the
equation, and turn the verdict into the checker's on `r` by `checkLeafPlanFrom_along` and its
companions (`Proof/Checker/RegistryAlong.lean`), without evaluating `r`.  The frontend writes the
line for every model it reads, after the model's instances; a model written by hand may write it
too.  The command writes the literal under either value of the option.
-/

public meta section

namespace Tamalean.Engine.KernelRegistry

open Lean Elab Command Meta


/-- The name of the literal of the registry `r`. -/
def litName (r : Name) : Name := r ++ `kernelLit

/-- The name of the equation `r.kernelLit = r`. -/
def litEqName (r : Name) : Name := r ++ `kernelLit_eq

/-- **The value of a closed term, written with constructors**: the kernel evaluates the term to its
head constructor (`Kernel.whnf`), and each of the constructor's fields is written so in turn; a
string is computed by compiled code (`Refutation.Interactive.evalStrings`, by which the frontend
reads names back) and written as a literal.  Proofs, types and what does not evaluate to a
constructor (a function) are kept as they are, except that a position `Fin.mk n k h` with `k` a
literal gets the proof that the kernel decides by comparing two numbers.  With `hoist`, a proof
that is a constructor's field becomes an auxiliary theorem stated over the literal.  A subterm met
again is written once.  The result is definitionally the term, which the kernel checks where it is
used. -/
partial def deepNormWith (cache : IO.Ref (Std.HashMap Expr Expr)) (e : Expr)
    (hoist := false) : MetaM Expr := do
  if e.isLit then return e
  if let some r := (← cache.get)[e]? then return r
  let r ← do
    let ty ← inferType e
    if ← isProp ty then return e
    let tyW ← whnfD ty
    if tyW.isSort then return e
    if tyW.isConstOf ``String then
      return match ← Refutation.Interactive.evalStrings (← mkListLit (mkConst ``String) [e]) with
        | [s] => mkStrLit s
        | _ => e
    match Kernel.whnf (← getEnv) {} e with
    | .error _ => throwError "kernel_registry: the kernel does not evaluate{indentExpr e}"
    | .ok e' =>
      if e'.isLit then return e'
      let .const c _ := e'.getAppFn | return e'
      let some (.ctorInfo ci) := (← getEnv).find? c | return e'
      let args := e'.getAppArgs
      if c == ``Fin.mk && args.size == 3 then
        let k ← deepNormWith cache args[1]! hoist
        if k.isRawNatLit then
          let lt ← mkAppM ``LT.lt #[k, args[0]!]
          let inst ← synthInstance (mkApp (mkConst ``Decidable) lt)
          return mkApp3 e'.getAppFn args[0]! k
            (mkApp3 (mkConst ``of_decide_eq_true) lt inst (← mkEqRefl (mkConst ``Bool.true)))
      let mut out := args.extract 0 ci.numParams
      let mut fty ← inferType (mkAppN e'.getAppFn out)
      for a in args.extract ci.numParams args.size do
        let .forallE _ dom body _ ← whnfD fty | throwError "kernel_registry: not a constructor"
        let a' ← if hoist && (← isProp dom) then mkAuxTheorem dom a else deepNormWith cache a hoist
        out := out.push a'
        fty := body.instantiate1 a'
      pure (mkAppN e'.getAppFn out)
  cache.modify (·.insert e r)
  return r

@[inherit_doc deepNormWith]
def deepNorm (e : Expr) : MetaM Expr := do
  deepNormWith (← IO.mkRef {}) e

/-- `kernel_literal% e`: the closed term `e` written with constructors (`deepNorm`), its proofs
auxiliary theorems stated over the literal, so that checking a term that reads the literal does not
evaluate `e`. -/
elab "kernel_literal% " e:term : term <= ty => do
  let e ← Term.elabTermEnsuringType e ty
  Term.synthesizeSyntheticMVarsNoPostponing
  deepNormWith (← IO.mkRef {}) (← instantiateMVars e) (hoist := true)

/-- `kernel_registry r`: the registry `r` written as a literal, `r.kernelLit`, and the equation
`r.kernelLit = r` (`r.kernelLit_eq`), which the kernel checks by evaluating `r` once.  With
`tamalean.timing`, the line logs its time. -/
elab "kernel_registry " r:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo r
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do
    throwError "kernel_registry: `{n}` has universe parameters"
  let t₀ ← IO.monoMsNow
  let lit ← deepNorm (mkConst n)
  let t₁ ← IO.monoMsNow
  withExporting <| addDecl (.defnDecl {
    name := litName n, levelParams := [], type := ci.type, value := lit
    hints := .regular (getMaxHeight (← getEnv) lit + 1), safety := .safe, all := [litName n] })
    (forceExpose := true)
  let t₂ ← IO.monoMsNow
  let stmt ← mkEq (mkConst (litName n)) (mkConst n)
  withExporting <| addDecl (.thmDecl {
    name := litEqName n, levelParams := [], type := stmt, value := ← mkEqRefl (mkConst n) })
  let t₃ ← IO.monoMsNow
  if ((← getOptions).get `tamalean.timing "" : String) != "" then
    logInfo m!"kernel_registry {n}: written in {t₁ - t₀} ms, checked in {t₂ - t₁} ms, its \
      equation in {t₃ - t₂} ms"

/-- `kernel_rfl` closes `a = b` by `rfl`, which the kernel alone checks: the elaborator does not
evaluate the two sides. -/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let some (_, a, b) := (← whnfR (← g.getType)).eq? | throwError "kernel_rfl: not an equation"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
  return []

/-- `kernel_mem` closes `a ∈ l`, for a list `l`, by `List.getElem_mem` at the first position of
`a` in `l`, found by evaluating `l`; the kernel alone checks that the entry there is `a`, without
deciding equality of the entries. -/
elab "kernel_mem" : tactic => Elab.Tactic.liftMetaTactic fun g => do
  let ty ← instantiateMVars (← g.getType)
  let_expr Membership.mem _ _ _ l a := ty | throwError "kernel_mem: not a membership{indentExpr ty}"
  let mut rest := l
  let mut i := 0
  repeat
    let .ok r := Kernel.whnf (← getEnv) {} rest | break
    let_expr List.cons _ hd tl := r | break
    if ← withNewMCtxDepth (isDefEq hd a) then
      let lt ← mkAppM ``LT.lt #[mkNatLit i, ← mkAppM ``List.length #[l]]
      g.assign (← mkExpectedTypeHint (← mkAppM ``List.getElem_mem #[← mkDecideProof lt]) ty)
      return []
    rest := tl
    i := i + 1
  throwError "kernel_mem: no entry of{indentExpr l}\nis{indentExpr a}"

end Tamalean.Engine.KernelRegistry
