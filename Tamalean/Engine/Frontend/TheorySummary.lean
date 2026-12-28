module

public import Tamalean.Engine.SplitAttacker.Theory

/-!
# What the frontend reads off a theory

The frontend reads every theory of a model as lines of text (`theorySummary`), a builtin's and a
theory the model supplies alike: the builtins' by calling this, a supplied theory's by evaluating
it.  A layer's equations come back in the frontend's surface syntax, which reads them as it reads
a model's own.
-/

@[expose] public section

namespace Tamalean.Engine.Frontend

open Tamalean.Spec

section
variable {TSig : GTermSignature}

mutual
/-- A pattern in the frontend's surface syntax, every name `«…»`-quoted and the variable `k`
written `«?k»`, which no model declares. -/
def patternSurface : GTermPattern TSig → String
  | .metaVar x => s!"«?{x.val}»"
  | .fresh n => s!"~«?{n}»"
  | .const s => s!"'{s}'"
  | .func f args => s!"«{TSig.funName f}»({", ".intercalate (patternsSurface args)})"

/-- `patternSurface` on each pattern. -/
def patternsSurface : List (GTermPattern TSig) → List String
  | [] => []
  | p :: ps => patternSurface p :: patternsSurface ps
end

end

/-- **What the frontend reads off a theory**, a line each: `decl NAME ARITY` per declaration,
`layer` if it is a layer, `eq LHS = RHS` per equation, `deconstructed NAME` and `union NAME` per
such symbol (`SplitAttacker.deconstructed`, `unionSymbolsOf`), and `rule NAME` per attacker
rule. -/
def theorySummary (T : Theory) : List String :=
  T.decls.map (fun d => s!"decl {d.name} {d.arity}") ++
  (if SplitAttacker.isLayer T then ["layer"] else []) ++
  T.equations.map (fun e => s!"eq {patternSurface e.1} = {patternSurface e.2}") ++
  (SplitAttacker.deconstructed T).map (fun f => s!"deconstructed {f.1.name}") ++
  (SplitAttacker.unionSymbolsOf T).map (fun f => s!"union {f.1.name}") ++
  T.attackerRules.map (fun r => s!"rule {r.rule.name}")

end Tamalean.Engine.Frontend

/-- A property of every function symbol, decided on `funSymbols`: the generated proofs prove one
so over a model's symbols, which are declarations with a proof. -/
theorem Tamalean.Spec.GTermSignature.forall_of_funSymbols {TSig : Tamalean.Spec.GTermSignature}
    {p : TSig.FunSym → Prop} [DecidablePred p]
    (h : TSig.funSymbols.all (fun f => decide (p f)) = true) (f : TSig.FunSym) : p f :=
  of_decide_eq_true (List.all_eq_true.1 h f (TSig.funSymbols_complete f))
