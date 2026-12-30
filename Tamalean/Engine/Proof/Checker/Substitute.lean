module

public import Tamalean.Engine.Proof.Constraints.Irreducible
public import Tamalean.Engine.Normalized.FormulaInst

/-!
# Substituting a definition

The checker keeps the equations of a context.  One of them may define a metavariable: `?x = t`,
with `?x` not in `t`.  Every reader of a context resolves such definitions when it looks
(`ctxDefs`, `resolveN`, `OpenEquality.lean`), and until then the context mentions `?x` wherever
it did.  Tamarin keeps the solved equations as a substitution of its equation store and applies
it to the rest of the constraint system (`substSystem`,
`Theory/Constraint/Solver/Reduction.hs`): to the nodes, the edges, the orderings, the formulas,
the lemmas and the goals, a goal keeping its status (`substGoals`); its simplifier does so before
anything else (`simplifySystem`, `Simplify.hs`).

`Reduction.substitute x t` is that step, for one definition (`checkSubstituteReduction`): where
the context has the equation of `?x` with `t`, in either orientation, and `?x` does not occur in
`t`, its one case is the context with `?x` replaced by `t` in every other constraint
(`Constraint.substitute`).  **The defining equation goes where nothing else reads `?x`**
(`dropDefinition`), as Tamarin keeps no equation for a variable it has substituted: a solution of
the case gives `?x` the value of `t`, and is then one of the context.  Where something still reads
`?x` (a normal-form condition or a formula the substitution leaves as it is, below), the equation
stays, and the case says what the context says, of the same valuation.  An equation the context has only below
symbols at which the carrier normalizes argument-wise (one of `ctxEqPairs`, which is where the
context's definitions are read from) is a definition too; the case then states it, in front.

It needs nothing of the theory.  Every constraint is read up to the normalizer, and a pattern in
which a metavariable is replaced by a pattern of the same value up to the normalizer keeps its
value up to the normalizer (`GTheory.normFunc_congr`).  A constraint that is left as it is holds
as it did.  Three kinds of constraint are, or may be, left as they are:

* **the defining equation** itself, in either orientation;
* **the normal-form condition** `irreducible p`, which is about the pattern as written: the
  instance of `p` under the normal forms of the valuation's values.  `?x` is replaced in it only
  when the instance of `t` under normal forms is a normal form (`evalNormal`): then that instance
  is the normal form of `?x`'s value, and the two patterns have one instance.  Modulo
  Diffie–Hellman, `irreducible (exp(?x, ?y))` next to `?x = exp('g', ?z)` is left as it is.  The
  condition up to the arrangement of AC factors (`irreducibleAC p`) reads the same instance, and
  is treated alike;
* **a formula in which the replacement would be captured**: `?x` free below a binder of a
  variable of `t` (`NNFFormula.captureFree`).  It is left as it is, and not a reason to reject
  the reduction: a context's formulas bind variables of their own, and one clash should not keep
  `?x` in every fact and node of the context.  Such a formula reads `?x`, so the defining equation
  stays, and a reader that resolves definitions still reads the formula as it did.

Constraints that name no term (`edge`, `chain`) are untouched: an edge or a chain is
two positions of two nodes' rules, and a premise it solves is that position under the substituted instance
(`Node.subst`).

The proofs about these definitions are in `SubstituteSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- **The substitution of `t` for `?x`**: every other metavariable stands for itself. -/
def substAt (x : TermMetaId) (t : Sig.GTermPattern) : TermMetaId → Sig.GTermPattern :=
  fun m => if m = x then t else .metaVar m

/-- The formula is the equation of `?x` with `t`, in either orientation. -/
def definesAt (x : TermMetaId) (t : Sig.GTermPattern) : NNFFormula Sig → Bool
  | .atom true (.mEq a b) =>
      (decide (a = .metaVar x) && decide (b = t)) || (decide (a = t) && decide (b = .metaVar x))
  | _ => false

/-- **A formula with `?x` replaced by `t`**; the defining equation itself, and a formula in which
the replacement would be captured by a binder (`NNFFormula.captureFree`), are left as they
are. -/
def substFormula (x : TermMetaId) (t : Sig.GTermPattern) (φ : NNFFormula Sig) : NNFFormula Sig :=
  if definesAt x t φ then φ
  else if φ.captureFree (substAt x t) id then φ.subst (substAt x t) id else φ

/-- **A constraint with `?x` replaced by `t`**, in every pattern it has: a fact's, a sort
condition's, a chain's two terms, a node's instance, and a formula's (`substFormula`, which
leaves the defining equation and a capturing formula as they are).  A normal-form condition has
`?x` replaced only when the instance of `t` under normal forms is a normal form (`evalNormal`).
An edge, a chain by positions, a step's rule and a last position name no term. -/
def Constraint.substitute (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Constraint Sig → Constraint Sig
  | .formula φ => .formula (substFormula x t φ)
  | .solved φ => .solved (substFormula x t φ)
  | .termCondition c => .termCondition (c.subst (substAt x t))
  | .node s n => .node s (n.subst (substAt x t))
  | .edge s k u l => .edge s k u l
  | .chain s k u l => .chain s k u l
  | .last s => .last s
  | .irreducible p =>
      if evalNormal T t then .irreducible (p.subst (substAt x t)) else .irreducible p
  | .irreducibleAC p =>
      if evalNormal T t then .irreducibleAC (p.subst (substAt x t)) else .irreducibleAC p

/-- **A formula with `?x` replaced by `t`, or `none` where `substFormula` leaves it as it is**: the
defining equation, and a formula in which the replacement would be captured. -/
def substFormula? (x : TermMetaId) (t : Sig.GTermPattern) (φ : NNFFormula Sig) :
    Option (NNFFormula Sig) :=
  if definesAt x t φ then none
  else if φ.captureFree (substAt x t) id then some (φ.subst (substAt x t) id) else none

/-- **A constraint with `?x` replaced by `t`, or `none` where `Constraint.substitute` leaves it as
it is**: the defining equation, a formula in which the replacement would be captured, a
normal-form condition where the instance of `t` need not be a normal form, and an edge and a
chain and a last position, which name no term. -/
def Constraint.substitute? (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Constraint Sig → Option (Constraint Sig)
  | .formula φ => (substFormula? x t φ).map .formula
  | .solved φ => (substFormula? x t φ).map .solved
  | .termCondition c => some (.termCondition (c.subst (substAt x t)))
  | .node s n => some (.node s (n.subst (substAt x t)))
  | .edge _ _ _ _ | .chain _ _ _ _ | .last _ => none
  | .irreducible p =>
      if evalNormal T t then some (.irreducible (p.subst (substAt x t))) else none
  | .irreducibleAC p =>
      if evalNormal T t then some (.irreducibleAC (p.subst (substAt x t))) else none

/-- **`?x` occurs in a pattern the substitution rewrites**: a formula's, a sort condition's, one
of a node's instance, a normal-form condition's. -/
def Constraint.mentions (x : TermMetaId) : Constraint Sig → Bool
  | .formula φ | .solved φ => φ.termMetas.contains x
  | .termCondition c => c.metas.contains x
  | .node _ n => n.inst.any (·.metas.contains x)
  | .edge _ _ _ _ | .chain _ _ _ _ | .last _ => false
  | .irreducible p | .irreducibleAC p => p.metas.contains x

/-- **A constraint with `?x` replaced by `t`, as the checker writes it**: `Constraint.substitute`,
in normal form (`Constraint.toNormal`) where that changes the constraint, as Tamarin keeps the terms
of its constraint systems normal after it applies a substitution.  A constraint that does not
mention `?x` (`Constraint.mentions`) stays as written, over every carrier, before anything else is
looked at; so does one the substitution leaves as it is, which it reports
(`Constraint.substitute?`) rather than the checker comparing the result with the constraint.  Over
a carrier whose constructors have no equations, the substitution as it is. -/
def Constraint.substituteNormal (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Constraint Sig :=
  if !c.mentions x then c
  else match c.substitute? T x t with
    | none => c
    | some c' => if T.constructorStructural then c' else c'.toNormal T

/-- **The constraint is the equation of `?x` with `t`**, in either orientation. -/
@[nospecialize]
def isSubstEquation (x : TermMetaId) (t : Sig.GTermPattern) (c : Constraint Sig) : Bool :=
  decide (c = Constraint.eqTerm (.metaVar x) t) || decide (c = Constraint.eqTerm t (.metaVar x))

/-- **`?x` is among the metavariables the constraint's meaning reads** (`Constraint.termMetas`):
`Constraint.mentions`, but at a node, whose meaning reads the pattern of every parameter of its
rule, and a parameter beyond the instance stands for itself (`Node.σ`). -/
def Constraint.reads (x : TermMetaId) : Constraint Sig → Bool
  | .node _ n => n.rule.rule.params.any fun m => (n.σ m).metas.contains x
  | c => c.mentions x

/-- **The context without the defining equation of `?x`, where nothing else reads `?x`**: every
copy of the equation of `?x` with `t`, in either orientation, is dropped when no other constraint
reads `?x` (`Constraint.reads`); otherwise the context stays as it is.  A solution of what remains
gives `?x` the value of `t`, which mentions no `?x`, and so is one of the context.  Tamarin keeps
no equation for a variable it has substituted: its equation store holds the substitution apart,
and each proof step ends by dropping it (`cleanup`, `Theory/Constraint/Solver/ProofMethod.hs`). -/
def dropDefinition (x : TermMetaId) (t : Sig.GTermPattern) (C : Ctx Sig) : Ctx Sig :=
  if C.any (fun c => !isSubstEquation x t c && c.reads x) then C
  else C.filter fun c => !isSubstEquation x t c

/-- **`Constraint.reads` of a constraint that does not mention `?x`** (`Constraint.mentions`):
only a node can read it then, through a parameter beyond its instance, which stands for itself
(`Node.σ`).  Looking at its rule's parameters only, it reads no pattern. -/
def Constraint.readsBeyond (x : TermMetaId) : Constraint Sig → Bool
  | .node _ n => n.rule.rule.params.any fun m => decide (n.inst.length ≤ m.val) && x == m
  | _ => false

/-- **A constraint that mentions `?x`, with `?x` replaced by `t`, as the checker writes it**:
`Constraint.substituteNormal` past its test of `Constraint.mentions`. -/
def Constraint.substituteMentioned (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Constraint Sig :=
  match c.substitute? T x t with
  | none => c
  | some c' => if T.constructorStructural then c' else c'.toNormal T

/-- **The context with `?x` replaced by `t`, in one pass**: the substituted context (`ctx.map
(Constraint.substituteNormal T x t)`), the same without the defining equation, and whether some
constraint of it but the equation reads `?x` (`substitutePass_eq`).  Each constraint is asked once
whether it mentions `?x`: one that does not is left as it is, is not the equation, and reads
`?x` only beyond a node's instance (`Constraint.readsBeyond`); only one that does is substituted,
compared with the equation and read again. -/
def substitutePass (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) :
    Ctx Sig → Ctx Sig × Ctx Sig × Bool
  | [] => ([], [], false)
  | c :: cs =>
      match substitutePass T x t cs with
      | (m, f, r) =>
          if c.mentions x then
            let c' := c.substituteMentioned T x t
            let e := isSubstEquation x t c'
            (c' :: m, if e then f else c' :: f, (!e && c'.reads x) || r)
          else (c :: m, c :: f, c.readsBeyond x || r)

/-- **The case of a substitution, `F` in front of the context with `?x` replaced by `t`, without
the defining equation where nothing else reads `?x`**: `dropDefinition x t (F ++ ctx.map
(Constraint.substituteNormal T x t))` (`substituteCase_eq`), with the context's part computed in
one pass (`substitutePass`).  This is what the checker evaluates for each substitution of a
plan. -/
def substituteCase (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern) (F ctx : Ctx Sig) :
    Ctx Sig :=
  match substitutePass T x t ctx with
  | (m, f, r) =>
      if F.any (fun c => !isSubstEquation x t c && c.reads x) || r then F ++ m
      else F.filter (fun c => !isSubstEquation x t c) ++ f

/-- **The constraint has the equation of `?x` with `t` below symbols at which the carrier
normalizes argument-wise**, in either orientation (`ctxEqPairs`). -/
def hasSubstEquationBelow (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (c : Constraint Sig) : Bool :=
  (ctxEqPairs T [c]).any fun e => decide (e = (.metaVar x, t)) || decide (e = (t, .metaVar x))

/-- **The `substitute x t` reduction**: `?x` does not occur in `t`, and the context has the
equation of `?x` with `t`, in either orientation.  One case: the context with `?x` replaced by
`t` in every other constraint, each that changes in normal form (`Constraint.substituteNormal`).
The equation is one the context records, which stays where it is; or one it has below symbols at
which the carrier normalizes argument-wise (`ctxEqPairs`), which the case then states in
front.  Either way the equation then goes where no other constraint of the case reads `?x`
(`dropDefinition`, computed as `substituteCase`).  The case has no name the
context lacks, but those of `t` where the case states the equation, so its supply is the
context's, raised above the equation's names there.

Each of the two is looked for first at the position `pos` the plan names, and through the context
only where that position does not hold it: a plan the search writes names the position, and one
written by hand need not.  So the position changes how long the check takes, never its result
(`checkSubstituteReduction_pos`). -/
def checkSubstituteReduction (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (next : Supply) (ctx : Ctx Sig)
    (x : TermMetaId) (t : Sig.GTermPattern) (pos : Nat := 0) : Option (List (Supply × Ctx Sig)) :=
  if t.metas.contains x then none
  -- the equation itself: where the plan says it is, else anywhere in the context
  else if (ctx[pos]?.any (isSubstEquation x t) || ctx.any (isSubstEquation x t)) then
    some [(next, substituteCase registry.theory x t [] ctx)]
  -- the equation below argument-wise symbols: where the plan says it is, else anywhere
  else if (ctx[pos]?.any (hasSubstEquationBelow registry.theory x t)
      || ctx.any (hasSubstEquationBelow registry.theory x t)) then
    some [(next.over [Constraint.eqTerm (.metaVar x) t],
      substituteCase registry.theory x t
        ([Constraint.eqTerm (.metaVar x) t].map (Constraint.toNormal registry.theory)) ctx)]
  else none

end Tamalean.Engine.Refutation.Checker
