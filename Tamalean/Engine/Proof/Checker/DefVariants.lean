module

public import Tamalean.Engine.Proof.Constraints.Irreducible
public import Tamalean.Engine.Proof.Checker.SolveFor

/-!
# The variants of a term whose normal form a constraint asks for

A context may define a metavariable as an application of a symbol with a table of variants
(`GTheory.variants`): `?x = exp('g', ~a·?y)`, say.  Two constraints ask what the normal
form of such a term is:

* a **sort condition**: `~x` is a fresh name, from a `Fr` premise, and is equated with the end
  of a chain of deconstruction steps; or the condition is on the application itself, where a
  source case instantiates a rule's fresh parameter with it;
* a **normal-form condition** whose pattern mentions `?x`: `irreducible (exp(?x, ?z))`, where a
  split on the variants of an exponentiation named an argument whose instance need not be a
  normal form (`variantSubst`).

Tamarin does not meet the question: its terms are normal forms, its unification is sorted, and its
solver rejects a chain whose end cannot be what it is unified with (`hasImpossibleChain`,
`Theory/Constraint/Solver/Contradictions.hs`).

The split of `Reduction.variants` answers it, one case per variant, and keeps the equation it
splits.  For a definition that is what must not stay: every reader of a context resolves a
metavariable by its oldest definition (`ctxDefs`), so `?x` would still be read as the application,
and the equation of the variant's result with `?x`, which says what `?x` is, through it.

Two reductions take the split to what asks:

* `Reduction.defVariants x t` **replaces the definition** (`checkDefVariantsReduction`): where
  the context has the equation of `?x` with `t`, in either orientation, and `t` resolves, by the
  definitions of the context without that equation, to an application `f(args)` of a symbol with a
  table, one case per variant that is not pruned
  (`variantPruned`), with the equations of `args` with the variant's argument patterns, its side
  equations, its normal-form conditions and the equation of its result with `?x`; and without
  the definition.  After it `?x` is defined by the variant's result: by an irreducible
  application, by a part of an argument, or by a constant.
* `Reduction.sortVariants c` **replaces the sort condition** (`checkSortVariantsReduction`):
  where the context has the condition `c` on a term that resolves to such an application, one
  case per variant, with the same equations and normal-form conditions, and the condition on the
  variant's result; and without `c`.

**What they need of the table** is its covering law (`SymbolVariants.Cover`), as `variants` does:
the cases cover every solution, and a case that states less is realized where one that states
more is.  The constraint is dropped, not derived back: that a case implies it is a property of a
table whose cases are instances of the theory's equations, as Diffie–Hellman's are, and the law
does not ask for it.  Under a table without it a case would say less than the context, never
more.

Nothing here is about a theory: the table is the carrier's record.

The proofs about these definitions are in `DefVariantsSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **What the case of a variant adds**, for the definition of `?x` as `f(args)`, with new
metavariables from `k` on: the equations of the arguments with the variant's argument patterns
(those that are not one pattern on both sides), its side equations, its normal-form patterns, and
the equation of its result with `?x`. -/
def defVariantAdded (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern) (x : TermMetaId)
    (c : Variant Sig.toGTermSignature) : Ctx Sig :=
  let θ := variantSubst T k c.args args
  ((args.zip (c.args.map (·.subst θ))).filter fun ap => !decide (ap.1 = ap.2)).map
      (fun ap => Constraint.eqTerm ap.1 ap.2)
    ++ c.eqs.map (fun e => Constraint.eqTerm (e.1.subst θ) (e.2.subst θ))
    ++ c.normal.map (fun p => Constraint.irreducible (p.subst θ))
    ++ [Constraint.eqTerm (c.result.subst θ) (.metaVar x)]

/-- **The case of a variant**, for the definition of `?x` as `f(args)` in a context whose other
constraints are `rest`: what it adds (`defVariantAdded`), in normal form, in front of `rest`. -/
def defVariantBranch (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern) (x : TermMetaId)
    (c : Variant Sig.toGTermSignature) (next : Supply) (rest : Ctx Sig) : Supply × Ctx Sig :=
  next.case T (defVariantAdded T k args x c) rest

/-- **The `defVariants x t` reduction**: the context has the equation of `?x` with `t`, in either
orientation, and `t` resolves to an application `f(args)` of a symbol with a table of variants in
the carrier (`GTheory.variants`): one case per variant that is not pruned (`variantPruned`), the
context with the equation replaced by the case of the variant (`defVariantBranch`).  `t` is
resolved by the definitions of the context **without the equation the case drops**: the case keeps
everything that resolves it, so it says what the context says, where the table's cases are
instances of the theory's equations.  Resolved by the equation itself, `t = ?y` with `?x` defined
already would read `?y` as `?x`'s value, through the definition `?y ↦ ?x` that the equation
`?x = ?y` gives, and the case, which keeps `?x`'s definition and not that equation, would no longer
relate `?y` to `?x`.  The new metavariables are from the context's supply, and above the resolved
application's, as those of `variants t ?x` are. -/
def checkDefVariantsReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  let r : Sig.GTermPattern := .metaVar x
  if ctx.any (isEquationOf t r) then
    let rest := ctx.filter fun c => !isEquationOf t r c
    let defs := ctxDefs registry.theory rest
    let n := defs.length + 1
    match resolveN defs n t with
    | .func f args =>
        match variantsOf registry.theory f args.length with
        | some V =>
            let atoms := closeUnderDefs defs n (atomMetas ctx)
            let k := max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas))
            some ((V.cases.filter fun c => !variantPruned registry.theory atoms args c).map
              fun c => defVariantBranch registry.theory k args x c next rest)
        | none => none
    | _ => none
  else none

/-- The sort condition `c`, on the pattern `q`. -/
def sortOn (c : GTermCondition Sig.toGTermSignature) (q : Sig.GTermPattern) :
    GTermCondition Sig.toGTermSignature :=
  match c with
  | .isFresh _ => .isFresh q
  | .isConst _ => .isConst q

/-- **What the case of a variant adds**, for the sort condition `c` on `f(args)`, with new
metavariables from `k` on: the equations of the arguments with the variant's argument patterns
(those that are not one pattern on both sides), its side equations, its normal-form patterns, and
the condition on its result. -/
def sortVariantAdded (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern)
    (c : GTermCondition Sig.toGTermSignature) (v : Variant Sig.toGTermSignature) : Ctx Sig :=
  let θ := variantSubst T k v.args args
  ((args.zip (v.args.map (·.subst θ))).filter fun ap => !decide (ap.1 = ap.2)).map
      (fun ap => Constraint.eqTerm ap.1 ap.2)
    ++ v.eqs.map (fun e => Constraint.eqTerm (e.1.subst θ) (e.2.subst θ))
    ++ v.normal.map (fun p => Constraint.irreducible (p.subst θ))
    ++ [Constraint.termCondition (sortOn c (v.result.subst θ))]

/-- **The case of a variant**, for the sort condition `c` on `f(args)` in a context whose other
constraints are `rest`: what it adds (`sortVariantAdded`), in normal form, in front of `rest`. -/
def sortVariantBranch (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern)
    (c : GTermCondition Sig.toGTermSignature) (v : Variant Sig.toGTermSignature) (next : Supply)
    (rest : Ctx Sig) : Supply × Ctx Sig :=
  next.case T (sortVariantAdded T k args c v) rest

/-- **The `sortVariants c` reduction**: the context has the sort condition `c`, on a term that
resolves to an application `f(args)` of a symbol with a table of variants in the carrier
(`GTheory.variants`), its table for sort conditions where it has one (`sortTableOf`): one case per
variant that is not pruned (`variantPruned`), the context with the condition replaced by the case
of the variant (`sortVariantBranch`).  The new metavariables are from the context's supply, and
above the resolved application's. -/
def checkSortVariantsReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (c : GTermCondition Sig.toGTermSignature) : Option (List (Supply × Ctx Sig)) :=
  let t := condPattern c
  if ctx.contains (Constraint.termCondition c) then
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    match resolveN defs n t with
    | .func f args =>
        match sortTableOf registry.theory f args.length with
        | some V =>
            let atoms := closeUnderDefs defs n (atomMetas ctx)
            let k := max next.term (metaCeil (args.flatMap (·.metas) ++ t.metas))
            let rest := ctx.filter fun d => !(d == Constraint.termCondition c)
            some ((V.cases.filter fun v => !variantPruned registry.theory atoms args v).map
              fun v => sortVariantBranch registry.theory k args c v next rest)
        | none => none
    | _ => none
  else none

end Tamalean.Engine.Refutation.Checker
