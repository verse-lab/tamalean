module

import Tamalean.Engine.Proof.Constraints.AtomDistinct
public import Tamalean.Engine.Proof.Constraints.Constraint
public import Tamalean.Engine.Proof.Constraints.SortedClash

/-!
# Irreducible applications, and the variants of a symbol

Tamarin solves an equation modulo an equational theory in two steps: the rule instances it adds
are variants, normal forms by its condition N1, and the equations between normal forms are solved
modulo AC.  Here the semantics normalizes, so a pattern's instance is a normal form only when a
branch says so: `Constraint.irreducible p`, or `Constraint.irreducibleAC p` where the instance is
a normal form only up to the arrangement of the factors of the theory's AC symbols, as Tamarin's
N1 reads it (a product of two normal forms in which nothing cancels).  Two checked reductions read
the first, the closer by heads reads both, and so does one test of the search.  None of them
knows a theory: what a symbol's variants are is the carrier's table (`GTheory.variants`,
`SymbolVariants`; Diffie–Hellman's `exp` has one, `Tamalean.Theories.DHGroup.expVariants`).

* **The variants of an application** (`checkVariantsReduction`, the reduction `variants l r`).
  The equation between `l` and `r` of the context, whose side `l` resolves to `f(a₁, …, aₙ)`
  with `f` in the carrier's table, splits into one case per variant of `f`; so does an
  application where it stands, with `r` the application itself (`variants l l`), which needs no
  equation.  A case instantiates the variant's metavariables (`variantSubst`) and adds
  - the equations `aᵢ = pᵢ` of the arguments with the variant's argument patterns;
  - the variant's side equations;
  - `irreducible p` for each of its normal-form patterns;
  - the equation of its result with `r`.
  A metavariable of the variant that is an argument pattern by itself is instantiated by the
  argument, with no equation, when the argument's instance is a normal form whenever the
  valuation's values are (`evalNormal`); otherwise by a new metavariable, which names the
  argument.  The cases cover every solution: that is the carrier's law
  (`SymbolVariants.Cover`).  The kernel never checks that a case is satisfiable.  A case is left
  out when an equation of its arguments cannot hold (`variantPruned`): the two sides clash by
  the theory's clash test, or the variant's pattern has a head the argument never has, by its
  sort or its own head (`mayBeHeaded`).
* **Decomposition** (`checkIrreducibleEqReduction`, the reduction `irreducibleEq l r p q`).  An
  equation `l = r` whose sides denote the irreducible applications `p` and `q` of one symbol:
  the normal forms of the two sides are `p`'s and `q`'s instances, so their arguments are
  equal.  At any symbol, with no law of the theory.  Two patterns denote the same term when they
  are one pattern after the context's definitions are substituted, or the open comparison
  identifies them (`sameValue`), which needs the carrier's open-comparison law.
* **The search's test** (`irreducibleClash`).  An irreducible application of `f` that the
  context equates with a term whose normal form is never an application of `f` (a fresh name, a
  pair, another irreducible application, a closed term with another normal form); and an
  irreducible application whose arguments are those of a variant that rewrites it.  The kernel
  evaluates it as a reflected closer (`NamedCloser.irreducible`), sound by the carrier's laws of
  its tables, the covering law's companion that a case that does not keep the application
  rewrites it among them (`SymbolVariants.Rewrites`).  It reads a condition up to the
  arrangement of AC factors only through the closer by heads, and a condition only on an
  application (`irreducibleApps`): one on a metavariable says nothing of the term the context's
  definitions make it.
* **The reflected closer by heads** (`irreducibleHead`).  The part of that test which compares
  heads and sorts: an irreducible application of `f` equated with an argument-wise application
  of another symbol, a constant whose normal form has another head (`true()`), a name the
  context sorts, a name, or another irreducible application of another symbol.  An application
  irreducible up to the arrangement of AC factors counts as one of its symbol too: its normal
  form is its canonical arrangement, which keeps the head.  It normalizes constants only, so the
  kernel evaluates it cheaply (`NamedCloser.irreducibleHead`), and a leaf it closes needs no
  proof in Lean's context.
* **The reflected closer on a sorted application with a table** (`variantSortClash`): a sort
  condition on an application of a symbol each of whose variants has a result with a head, such
  as a ground equation's head (`verify(?s, ?m, pk(?k))` normalizes to `true()` or to itself).

The proofs about the two reductions and the closer are in `IrreducibleSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-! ## Reading irreducibility off a context -/

/-- The patterns the context says are irreducible. -/
def irreducibles (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .irreducible p => some p
    | _ => none

/-- **The applications the context says are irreducible**: the patterns of its normal-form
conditions that are applications.  A condition on a metavariable or a name says nothing (the
instance under normal values is a normal form whatever the value), so the tests that read an
irreducible pattern after the context's definitions, which may make a metavariable an
application, read only these (`irreducibleClash`, `groupConflict`). -/
def irreducibleApps (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .irreducible (.func f args) => some (.func f args)
    | _ => none

/-- The patterns the context says are irreducible up to the arrangement of AC factors
(`Constraint.irreducibleAC`). -/
def acIrreducibles (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .irreducibleAC p => some p
    | _ => none

/-- **The patterns whose normal forms keep their head**: those the context says are irreducible,
strictly or up to the arrangement of AC factors.  The normal form of an application among them is
an application of its symbol: its own instance, or its canonical arrangement
(`GTheory.acCanon`, which keeps the head of an application). -/
def headedPatterns (ctx : Ctx Sig) : List Sig.GTermPattern :=
  ctx.filterMap fun c => match c with
    | .irreducible p | .irreducibleAC p => some p
    | _ => none

/-- The head symbol of a pattern, if it is an application. -/
def patHead : Sig.GTermPattern → Option Sig.FunSym
  | .func f _ => some f
  | _ => none

/-- `p` and `q` denote one term modulo the theory under every valuation: they are one pattern,
or they have one head and the open comparison identifies them. -/
def sameValue (T : GTheory Sig) (p q : Sig.GTermPattern) : Bool :=
  decide (p = q) || (decide (patHead p = patHead q) && openEq T p q)

/-- The carrier's table of variants for `f` applied to `n` arguments, if it has one. -/
def variantsOf (T : GTheory Sig) (f : Sig.FunSym) (n : Nat) :
    Option (SymbolVariants Sig.toGTermSignature) :=
  T.variants.find? fun V => decide (V.sym = f) && V.arity == n

/-- The carrier's table for `f` at `n` arguments, if it has one the search splits more than
equations on (`SymbolVariants.equationsOnly`). -/
def splitVariantsOf (T : GTheory Sig) (f : Sig.FunSym) (n : Nat) :
    Option (SymbolVariants Sig.toGTermSignature) :=
  (variantsOf T f n).filter (!·.equationsOnly)

/-! ## The reflected closer by heads -/

/-- **The irreducible applications of a context, after its definitions**: for each pattern the
context says is irreducible, strictly or up to the arrangement of AC factors (`headedPatterns`),
and that is an application, its symbol, and the pattern with the definitions `res` substituted,
which keeps that symbol at its root. -/
def irreducibleHeads (res : Sig.GTermPattern → Sig.GTermPattern) (ctx : Ctx Sig) :
    List (Sig.FunSym × Sig.GTermPattern) :=
  (headedPatterns ctx).filterMap fun p => match p with
    | .func f _ => some (f, res p)
    | _ => none

/-- **What the closer knows of the head of a pattern's normal forms**, by heads and sorts alone:
`some none` where every normal form is an atom (a pattern a sort condition is on, among `sorted`,
or a name, which the normalizer fixes); `some (some g)` where every normal form is an
application of `g` (one of the irreducible applications `irrs`, or an application of a symbol
at which the normalizer is argument-wise); the head of its normal form, for a constant (a
nullary application, as a ground equation's right-hand side `true()`); `none` where it does not
know.  It normalizes constants only. -/
def knownHead (T : GTheory Sig) (irrs : List (Sig.FunSym × Sig.GTermPattern))
    (sorted : List Sig.GTermPattern) (q : Sig.GTermPattern) : Option (Option Sig.FunSym) :=
  if sorted.contains q then some none else
  match irrs.find? (fun fp => decide (fp.2 = q)) with
  | some fp => some (some fp.1)
  | none =>
      match q with
      | .func g args =>
          if T.argwise g then some (some g)
          else if args.isEmpty then some (headOf (T.normTerm (.func g [])))
          else none
      | .fresh _ | .const _ => some none
      | .metaVar _ => none

/-- The normal forms of `q` are no application of `f`, by what the closer knows of their head
(`knownHead`). -/
def headedOtherThan (T : GTheory Sig) (irrs : List (Sig.FunSym × Sig.GTermPattern))
    (sorted : List Sig.GTermPattern) (f : Sig.FunSym) (q : Sig.GTermPattern) : Bool :=
  match knownHead T irrs sorted q with
  | some (some g) => !decide (g = f)
  | some none => true
  | none => false

/-- **The reflected closer by heads** (`NamedCloser.irreducibleHead`).  An irreducible
application of `f` (`Constraint.irreducible`) is its own normal form, an application of `f`; one
irreducible up to the arrangement of AC factors (`Constraint.irreducibleAC`) has its canonical
arrangement for its normal form, an application of `f` too (`GTheory.acCanon` keeps the head).
The closer refutes a context, read after its definitions (`ctxDefs`), in which such an
application

* is what a sort condition says is a fresh or a public name; or
* is a side of an equation (`ctxEqPairs`) whose other side's normal forms are no application of
  `f` by their head (`knownHead`): an application of another symbol at which the normalizer is
  argument-wise, a constant whose normal form has another head, a name the context sorts, a name,
  or another irreducible application of another symbol.

It decides by heads and sorts, and normalizes constants only: the part of the search's test
`irreducibleClash` that compares heads, which the kernel evaluates (`irreducibleHead_sound`). -/
def irreducibleHead (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  if (headedPatterns ctx).isEmpty then false else
  let T := registry.theory
  let defs := ctxDefs T ctx
  let res := resolveN defs (defs.length + 1)
  let irrs := irreducibleHeads res ctx
  let sorted := (sortConds ctx).map fun c => res (condPattern c)
  irrs.any fun fp =>
    sorted.contains fp.2 ||
      (ctxEqPairs T ctx).any fun e =>
        (decide (res e.1 = fp.2) && headedOtherThan T irrs sorted fp.1 (res e.2)) ||
          (decide (res e.2 = fp.2) && headedOtherThan T irrs sorted fp.1 (res e.1))

/-! ## The search's test -/

/-- **The arguments are those of a variant that rewrites the application**: the argument
patterns of a variant of `f` that does not keep the application (`Variant.keepsApplication`)
match `args` as they stand, and where such a pattern is a normal-form pattern of the variant,
the argument is one of the irreducible patterns `irrs`. -/
def rewritingVariant (T : GTheory Sig) (irrs : List Sig.GTermPattern) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : Bool :=
  match variantsOf T f args.length with
  | none => false
  | some V => V.cases.any fun c =>
      !c.keepsApplication f && (matchTermPatList c.args args []).isSome
        && (c.args.zip args).all fun pa => !c.normal.contains pa.1 || irrs.contains pa.2

/-- **The irreducibility test of the search**, a disjunct of its leaf closer (`checkCloserT`).
With the context's definitions substituted (`ctxDefs`), and patterns compared as they stand:

* an irreducible application is what a sort condition of the context says is a fresh or a public
  name;
* an irreducible application of `f` is a side of an equation of the context whose other side
  never normalizes to an application of `f`: its shape rules that out, given the metavariables
  the context pins to atoms (`mayBeHeaded`), or it is an irreducible application of another
  symbol, or a closed term whose normal form is none;
* the arguments of an irreducible application are those of a variant that rewrites it
  (`rewritingVariant`);
* where the context says an application is irreducible up to the arrangement of AC factors
  (`Constraint.irreducibleAC`), the closer by heads refutes it (`irreducibleHead`): that
  condition is read by heads only, by the closer the kernel evaluates.

The kernel evaluates it as the reflected closer `NamedCloser.irreducible`, on a leaf no earlier
closer closes, the closer by heads among them (`Search.leafHint`); it is sound by the laws of the
carrier's tables (`irreducibleClash_sound`). -/
def irreducibleClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  (!(acIrreducibles ctx).isEmpty && irreducibleHead registry ctx) ||
  let irrs := irreducibleApps ctx
  !irrs.isEmpty &&
    let T := registry.theory
    let defs := ctxDefs T ctx
    let n := defs.length + 1
    let res := resolveN defs n
    let atoms := closeUnderDefs defs n (atomMetas ctx)
    let rirrs := irrs.map res
    -- the normal form of `t`'s value is never an application of `f`
    let never : Sig.FunSym → Sig.GTermPattern → Bool := fun f t =>
      !mayBeHeaded T atoms f t
        || rirrs.any (fun q => match q with
            | .func g _ => !decide (g = f) && decide (t = q)
            | _ => false)
        || (t.metas.isEmpty
            && !decide (headOf (T.normTerm (t.eval fun _ => .const "")) = some f))
    rirrs.any fun p => match p with
      | .func f args =>
          (sortConds ctx).any (fun c => decide (res (condPattern c) = p))
            || (ctxEqPairs T ctx).any (fun e =>
                (decide (res e.1 = p) && never f (res e.2))
                  || (decide (res e.2 = p) && never f (res e.1)))
            || rewritingVariant T rirrs f args
      | _ => false

/-! ## Decomposition -/

/-- **The `irreducibleEq l r p q` reduction**: the context's equation `l = r` (split along
argument-wise heads, `ctxEqPairs`), whose sides denote the same terms as the irreducible
applications `p` and `q` of one symbol, with as many arguments (`sameValue`, after
substituting the definitions): one case, with the equations of their arguments. -/
def checkIrreducibleEqReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (l r p q : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  if (ctxEqPairs registry.theory ctx).any (fun e => decide (e = (l, r)))
      && ctx.contains (.irreducible p) && ctx.contains (.irreducible q) then
    match p, q with
    | .func f as, .func g bs =>
        let defs := ctxDefs registry.theory ctx
        let res := resolveN defs (defs.length + 1)
        if decide (f = g) && as.length == bs.length
            && sameValue registry.theory (res l) (res p)
            && sameValue registry.theory (res r) (res q) then
          some [next.case ((as.zip bs).map (fun e => Constraint.eqTerm e.1 e.2)) ctx]
        else none
    | _, _ => none
  else none

/-! ## The variants of an application -/

mutual

/-- A pattern whose instance under a valuation of normal forms is a normal form: a
metavariable, a name, or an application at an argument-wise symbol of such patterns. -/
def evalNormal (T : GTheory Sig) : Sig.GTermPattern → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f args => T.argwise f && evalNormalList T args

/-- `evalNormal` on a list of patterns. -/
def evalNormalList (T : GTheory Sig) : List Sig.GTermPattern → Bool
  | [] => true
  | p :: ps => evalNormal T p && evalNormalList T ps

end

/-- **The substitution a split instantiates a variant with**, for the argument patterns `cargs`
of the variant and the arguments `args`: a metavariable that is an argument pattern by itself,
at an argument whose instance is a normal form under normal-form values (`evalNormal`), is that
argument; every other one is a new metavariable, from `k` on. -/
def variantSubst (T : GTheory Sig) (k : Nat) (cargs args : List Sig.GTermPattern)
    (m : TermMetaId) : Sig.GTermPattern :=
  match (cargs.zip args).find? fun pa => decide (pa.1 = .metaVar m) && evalNormal T pa.2 with
  | some pa => pa.2
  | none => .metaVar ⟨k + m.val⟩

/-- **The head the normal form of a variant's argument pattern has**, when it surely has one: the
pattern's own head when the carrier normalizes argument-wise there or the pattern is a
normal-form pattern of the variant, and the head of its normal form when it is closed.  A name
is its own normal form, with no head. -/
def variantArgHead (T : GTheory Sig) (c : Variant Sig.toGTermSignature) :
    Sig.GTermPattern → Option Sig.FunSym
  | .func g as =>
      if T.argwise g || c.normal.contains (.func g as) then some g
      else if (GTermPattern.func g as).metas.isEmpty then
        headOf (T.normTerm ((GTermPattern.func g as).eval fun _ => .const ""))
      else none
  | .fresh _ | .const _ | .metaVar _ => none

/-- **A variant no solution reaches**: an equation of an argument with the variant's argument
pattern cannot hold.  The two clash by the theory's clash test, or the pattern's normal form has
a head (`variantArgHead`) that the argument's never has, given the metavariables `atoms` the
context pins to atoms (`mayBeHeaded`). -/
def variantPruned (T : GTheory Sig) (atoms : List TermMetaId) (args : List Sig.GTermPattern)
    (c : Variant Sig.toGTermSignature) : Bool :=
  (args.zip c.args).any fun ap =>
    T.clashTerm ap.1 ap.2 ||
      match variantArgHead T c ap.2 with
      | some g => !mayBeHeaded T atoms g ap.1
      | none => false

/-- **The table leaves the application `f(args)` one case, its own**: of the cases of `f`'s
table, the arguments prune every one but one (`variantPruned`, with the metavariables `atoms`
the context pins to atoms), which keeps the application (`Variant.keepsApplication`), with the
arguments themselves for its argument patterns and no side equation.  Its split would add
`irreducible (f(args))` and nothing else: what the sorts of its arguments say already.
`'g'^~x`, with `~x` a fresh name. -/
def oneCase (T : GTheory Sig) (atoms : List TermMetaId) (f : Sig.FunSym)
    (args : List Sig.GTermPattern) : Bool :=
  match variantsOf T f args.length with
  | none => false
  | some V =>
      match V.cases.filter fun c => !variantPruned T atoms args c with
      | [c] =>
          let θ := variantSubst T (metaCeil (args.flatMap (·.metas))) c.args args
          c.keepsApplication f && c.eqs.isEmpty && decide (c.args.map (·.subst θ) = args)
      | _ => false

/-- **The case of a variant**, for the equation of `side = f(args)` with `r` in `ctx`, with new
metavariables from `k` on: the equations of the arguments with the variant's argument patterns
(those that are not one pattern on both sides), its side equations, its normal-form patterns,
and the equation of its result with `r` (unless the result is `side` itself). -/
def variantBranch (T : GTheory Sig) (k : Nat) (args : List Sig.GTermPattern)
    (side r : Sig.GTermPattern) (c : Variant Sig.toGTermSignature) (next : Supply)
    (ctx : Ctx Sig) : Supply × Ctx Sig :=
  let θ := variantSubst T k c.args args
  next.case
    (((args.zip (c.args.map (·.subst θ))).filter fun ap => !decide (ap.1 = ap.2)).map
        (fun ap => Constraint.eqTerm ap.1 ap.2)
      ++ c.eqs.map (fun e => Constraint.eqTerm (e.1.subst θ) (e.2.subst θ))
      ++ c.normal.map (fun p => Constraint.irreducible (p.subst θ))
      ++ (if c.result.subst θ = side then [] else [Constraint.eqTerm (c.result.subst θ) r]))
    ctx

/-- **The `variants l r` reduction**: the context's equation between `l` and `r`, in either
order (split along argument-wise heads, `ctxEqPairs`), or `r` is `l` itself, the application
split where it stands; whose side `l` resolves to an application `f(args)` of a symbol with a
table of variants in the carrier (`GTheory.variants`): one case per variant that is not pruned
(`variantBranch`, `variantPruned`).  The new metavariables are from the context's supply, and
above the resolved side's. -/
def checkVariantsReduction (registry : GRuleRegistry Sig) (next : Supply) (ctx : Ctx Sig)
    (l r : Sig.GTermPattern) : Option (List (Supply × Ctx Sig)) :=
  if decide (l = r) || (ctxEqPairs registry.theory ctx).any
      (fun e => decide (e = (l, r)) || decide (e = (r, l))) then
    let defs := ctxDefs registry.theory ctx
    let n := defs.length + 1
    match resolveN defs n l with
    | .func f args =>
        match variantsOf registry.theory f args.length with
        | some V =>
            let atoms := closeUnderDefs defs n (atomMetas ctx)
            let k := max next.term (metaCeil (args.flatMap (·.metas) ++ r.metas))
            some ((V.cases.filter fun c => !variantPruned registry.theory atoms args c).map
              fun c => variantBranch registry.theory k args (.func f args) r c next ctx)
        | none => none
    | _ => none
  else none

/-! ## The reflected closer on a sorted application with a table -/

/-- **A sort condition on an application every variant of which has a head**
(`NamedCloser.variantSort`): after the context's definitions, the condition is on an application
`f(args)` of a symbol with a table of variants in the carrier, and the result of every case has a
head its normal form surely has (`variantArgHead`).  By the table's law the normal form of the
application is that of a case's result, an application: no name.  The head of a ground equation
is such a symbol: `verify(?s, ?m, pk(?k))` normalizes to `true()` or to itself, which the case
marks irreducible (`GroundRules.ruleVariants`).  It normalizes closed results only, so the
kernel evaluates it cheaply (`variantSortClash_sound`). -/
def variantSortClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let T := registry.theory
  let defs := ctxDefs T ctx
  (sortConds ctx).any fun c => match resolveN defs (defs.length + 1) (condPattern c) with
    | .func f args =>
        match variantsOf T f args.length with
        | some V => V.cases.all fun v => (variantArgHead T v v.result).isSome
        | none => false
    | _ => false

end Tamalean.Core.Refutation.Checker
