import Tamalean.Engine.Proof.Constraints.AtomDistinct

/-!
# Irreducible applications, and the variants of an exponentiation

Tamarin solves an equation modulo Diffie–Hellman in two steps: the rule instances it adds are
variants, normal forms by its condition N1, and the equations between normal forms are solved
modulo AC.  Here the semantics normalizes, so a pattern's instance is a normal form only when a
branch says so: `Constraint.irreducible p`.  Two checked reductions read it, and one test of the
search.

* **The variants of an exponentiation** (`checkExpVariantsReduction`, the reduction
  `expVariants l r`).  The equation `l = r` of the context, whose side `l` resolves to
  `exp(b, e)`, splits on the five ways the carrier normalizes `exp(b, e)` (`ExpCases`):
  1. `e = one`, and then `b = r`;
  2. `b = DH-neutral`, and then `DH-neutral = r`;
  3. `b = exp(?B, ?E)` with `exp(?B, ?E)` irreducible, and the product `?E·e` is `one`: the
     tower collapses, `?B = r`;
  4. `b = exp(?B, ?E)` with `exp(?B, ?E)` irreducible, `?F = ?E·e`, and `exp(?B, ?F)` is
     irreducible and equals `r`;
  5. `exp(b, e)` is irreducible (an argument whose instance need not be a normal form is named
     by a new metavariable first).
  The cases cover every solution: that is the carrier's law (`GTheory.expSyms`,
  `ExpVariants.cases`).  The kernel never checks that a case is satisfiable.  A case that the
  sorts rule out is not produced: the first when `e` is an atom, the second to the fourth when
  `b` is.  These are Tamarin's variants of `exp` with the normal-form condition, as a case split
  (`DHGroup.canon_expTop`).
* **Decomposition** (`checkIrreducibleEqReduction`, the reduction `irreducibleEq l r p q`).  An
  equation `l = r` whose sides denote the irreducible applications `p` and `q` of one symbol:
  the normal forms of the two sides are `p`'s and `q`'s instances, so their arguments are
  equal.  At any symbol, with no law of the theory.  Two patterns denote the same term when they
  are one pattern after the context's definitions are substituted, or the open comparison
  identifies them (`sameValue`), which needs the carrier's open-comparison law.
* **The search's test** (`irreducibleClash`).  An irreducible application of `f` that the
  context equates with a term whose normal form is never an application of `f` (a fresh name, a
  pair, another irreducible application, `one` or `DH-neutral`); and an irreducible
  exponentiation whose exponent is `one`, or whose base is `DH-neutral` or an irreducible
  exponentiation, which a normal form never has.  It is the search's judgement that a leaf is
  closed: the kernel does not evaluate it, and a leaf it closes is closed in Lean's context,
  where an irreducible pattern is the hypothesis that its instance is its own normal form
  (`Leaf.realC`), constructor applications with different heads differ, and the
  Diffie–Hellman group's lemma set has the rest (`Theories/DHGroup/Leaves.lean`).

The proofs about the two reductions are in `IrreducibleSound.lean`.
-/

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Reading irreducibility off a context -/

/-- The patterns the context says are irreducible. -/
def irreducibles (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .irreducible p => some p
    | _ => none

/-- The head symbol of a pattern, if it is an application. -/
def patHead : Sig.GTermPattern → Option Sig.FunSym
  | .func f _ => some f
  | _ => none

/-- `p` and `q` denote one term modulo the theory under every valuation: they are one pattern,
or they have one head and the open comparison identifies them. -/
def sameValue (T : GTheory Sig) (p q : Sig.GTermPattern) : Bool :=
  decide (p = q) || (decide (patHead p = patHead q) && openEq T p q)

/-! ## The search's test -/

/-- **The irreducibility test of the search**, a disjunct of its leaf closer (`checkCloserT`).
With the context's definitions substituted (`ctxDefs`), and patterns compared as they stand:

* an irreducible application is what a sort condition of the context says is a fresh or a public
  name;
* an irreducible application of `f` is a side of an equation of the context whose other side
  never normalizes to an application of `f`: its shape rules that out, given the metavariables
  the context pins to atoms (`mayBeHeaded`), or it is an irreducible application of another
  symbol, or it is `one` or `DH-neutral`;
* an irreducible exponentiation has the exponent `one`, the base `DH-neutral`, or a base that is
  an irreducible exponentiation.

Untrusted: the kernel does not evaluate it.  A leaf it closes is closed in Lean's context. -/
def irreducibleClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let irrs := irreducibles ctx
  !irrs.isEmpty &&
    let T := registry.theory
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    let res := resolveN defs n
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let rirrs := irrs.map res
    -- a constant of the exponentiation's theory, which is its own normal form
    let expConst : Sig.GTermPattern → Option Sig.FunSym := fun t => match T.expSyms, t with
      | some S, .func c [] => if c = S.one ∨ c = S.neutral then some c else none
      | _, _ => none
    -- the normal form of `t`'s value is never an application of `f`
    let never : Sig.FunSym → Sig.GTermPattern → Bool := fun f t =>
      !mayBeHeaded T atoms f t
        || rirrs.any (fun q => match q with
            | .func g _ => !decide (g = f) && decide (t = q)
            | _ => false)
        || (match expConst t with
            | some c => !decide (c = f)
            | none => false)
    rirrs.any fun p => match p with
      | .func f args =>
          (sortConds ctx).any (fun c => decide (res (condPattern c) = p))
            || (ctxEqPairs T ctx).any (fun e =>
                (decide (res e.1 = p) && never f (res e.2))
                  || (decide (res e.2 = p) && never f (res e.1)))
            || (match T.expSyms, args with
                | some S, [b, e] =>
                    decide (f = S.exp) &&
                      (decide (e = .func S.one []) || decide (b = .func S.neutral [])
                        || rirrs.any (fun q => match q with
                            | .func g [_, _] => decide (g = S.exp) && decide (b = q)
                            | _ => false))
                | _, _ => false)
      | _ => false

/-! ## Decomposition -/

/-- **The `irreducibleEq l r p q` reduction**: the context's equation `l = r` (split along
argument-wise heads, `ctxEqPairs`), whose sides denote the same terms as the irreducible
applications `p` and `q` of one symbol, with as many arguments (`sameValue`, after
substituting the definitions): one case, with the equations of their arguments. -/
def checkIrreducibleEqReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (l r p q : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  if registry.theory.openSubst
      && (ctxEqPairs registry.theory ctx).any (fun e => decide (e = (l, r)))
      && ctx.contains (.irreducible p) && ctx.contains (.irreducible q) then
    match p, q with
    | .func f as, .func g bs =>
        let defs := ctxDefs registry.theory ctx
        let res := resolveN defs (defs.length + 1)
        if decide (f = g) && as.length == bs.length
            && sameValue registry.theory (res l) (res p)
            && sameValue registry.theory (res r) (res q) then
          some [(as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2) ++ ctx]
        else none
    | _, _ => none
  else none

/-! ## The variants of an exponentiation -/

mutual

/-- A pattern whose instance under a valuation of normal forms is a normal form: a
metavariable, a concrete normal form, or an application at an argument-wise symbol of such
patterns. -/
def evalNormal (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | .concrete t => decide (T.normTerm t = t)
  | .func f args => T.argwise f && evalNormalList T args

/-- `evalNormal` on a list of patterns. -/
def evalNormalList (T : GTheory Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => evalNormal T p && evalNormalList T ps

end

/-- A pattern whose value always normalizes to an atom: a concrete atom, under the
open-comparison law (whose carriers fix atoms), or a metavariable of `atoms`, which the
context's sort conditions pin to an atom. -/
def atomPattern (T : GTheory Sig) (atoms : List TermMetaId) : Sig.GTermPattern → Bool
  | .metaVar m => atoms.contains m
  | .concrete (.fresh _) => T.openSubst
  | .concrete (.const _) => T.openSubst
  | _ => false

/-- **The cases of the variants of `exp(b, e)`**, for the equation `exp(b, e) = r` of `ctx`,
with new metavariables from `k` on (see the module documentation).  The first case is left out
when `e` is an atom, the second to the fourth when `b` is. -/
def expVariantBranches (T : GTheory Sig) (S : ExpSymbols Sig.toGTermSignature)
    (atoms : List TermMetaId) (k : Nat) (b e r : Sig.GTermPattern) (ctx : Ctx Sig) :
    List (Ctx Sig) :=
  let B : Sig.GTermPattern := .metaVar ⟨k⟩
  let E : Sig.GTermPattern := .metaVar ⟨k + 1⟩
  let F : Sig.GTermPattern := .metaVar ⟨k + 2⟩
  let one : Sig.GTermPattern := .func S.one []
  let neutral : Sig.GTermPattern := .func S.neutral []
  let expP : Sig.GTermPattern → Sig.GTermPattern → Sig.GTermPattern :=
    fun x y => .func S.exp [x, y]
  let multP : Sig.GTermPattern → Sig.GTermPattern → Sig.GTermPattern :=
    fun x y => .func S.mult [x, y]
  -- the fifth case names an argument whose instance need not be a normal form
  let b' : Sig.GTermPattern := if evalNormal T b then b else .metaVar ⟨k + 3⟩
  let e' : Sig.GTermPattern := if evalNormal T e then e else .metaVar ⟨k + 4⟩
  (if atomPattern T atoms e then [] else
    [[Constraint.eqTerm e one, Constraint.eqTerm b r] ++ ctx])
  ++ (if atomPattern T atoms b then [] else
    [[Constraint.eqTerm b neutral, Constraint.eqTerm neutral r] ++ ctx,
     [Constraint.eqTerm b (expP B E), .irreducible (expP B E), Constraint.eqTerm (multP E e) one,
       Constraint.eqTerm B r] ++ ctx,
     [Constraint.eqTerm b (expP B E), .irreducible (expP B E), Constraint.eqTerm F (multP E e),
       .irreducible (expP B F), Constraint.eqTerm (expP B F) r] ++ ctx])
  ++ [(.irreducible (expP b' e') ::
        ((if evalNormal T b then [] else [Constraint.eqTerm b' b])
          ++ (if evalNormal T e then [] else [Constraint.eqTerm e' e]))) ++ ctx]

/-- **The `expVariants l r` reduction**: the context's equation `l = r` or `r = l` (split along
argument-wise heads, `ctxEqPairs`), whose side `l` resolves to `exp(b, e)` under a carrier
that records its symbols of exponentiation (`GTheory.expSyms`), split on the variants of
`exp(b, e)` (`expVariantBranches`).  The new metavariables are above the context's and the
resolved side's. -/
def checkExpVariantsReduction (registry : GRuleRegistry Sig) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Option (List (Ctx Sig)) :=
  match registry.theory.expSyms with
  | none => none
  | some S =>
    if (ctxEqPairs registry.theory ctx).any
        (fun e => decide (e = (l, r)) || decide (e = (r, l))) then
      let defs := ctxDefs registry.theory ctx
      let n := defs.length + 1
      match resolveN defs n l with
      | .func g [b, e] =>
          if g = S.exp then
            some (expVariantBranches registry.theory S (closeUnderDefs defs n (atomMetas ctx))
              (max (ctxTermCeil ctx) (metaCeil (b.metas ++ e.metas ++ r.metas))) b e r ctx)
          else none
      | _ => none
    else none

end Tamalean.Core.Refutation.Checker
