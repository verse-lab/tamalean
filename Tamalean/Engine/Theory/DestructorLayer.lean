module

public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Theory.NormalizationSpec
public import Tamalean.Engine.Theory.DestructorMatch
public import Tamalean.Engine.Syntax.Rewrite

/-!
# The equation layer: a certified theory plus the model's own equations

A Tamarin model declares `builtins:` and its own `functions:`/`equations:`.  Its equational
theory is the **union**: the builtin's equations and the model's own, which Tamarin admits in one
class, subterm-convergent (`rRuleToCtxtStRule`, `lib/term/src/Term/SubtermRule.hs`): the
right-hand side is a subterm of the left-hand side, `d(c(x⃗), …) = xᵢ`, or a ground term,
`verify(sign(m, k), m, pk(k)) = true`.  This module combines a certified rewrite theory `R` (the
builtin; `RTheory.ofAC ACSpec.empty` when there is none) with a list of such rules `D` over symbols
foreign to `R`, into one certified rewrite theory `R.withDestructors D`.  The rules' right-hand
sides are a variable of an argument pattern or a public ground term (a quoted constant or a
nullary application).  Only the first kind gives the attacker a deconstruction rule (the
`frees rhs /= []` guard of `destructionRules`, `lib/theory/src/Theory/Tools/IntruderRules.hs`);
the attacker is built from the variable rules alone.

The combined constructor `destrTop` is bottom-up like everything else: at a rule head it matches
the rule's constructor patterns against the (already canonical) arguments and returns the
right-hand side's instance; everywhere else it is `R.top`.  Its certificate for
`R.equations ++ D.equations` follows **generically** from `R`'s certificate and three structural
facts about `R`, bundled as `RTheory.Composable`:

* `topCanon` — `R.top` sends canonical arguments to a canonical result (every certified
  theory proves this on the way to `output_normal`);
* `alien_subterm` — a symbol *of the theory* never manufactures foreign structure: every
  subterm of `R.top f args` that is an atom or foreign-headed is a subterm of an argument;
* `equations_inTheory` — `R`'s equations mention only `R`'s own symbols.

The proof's spine: a rule's result is a subterm of an argument, or a ground right-hand side,
which is canonical and never the application it replaced (`match_result_cases`); canonical terms
of the combination are canonical for `R` (`canon_c_to_r`), and conversely an `R`-canonical term
all of whose foreign subterms are combination-canonical is combination-canonical
(`canon_r_to_c`).  With those, every obligation reduces to `R`'s.

Gates.  The argument-wise gate `destrOpaque` is `R`'s minus the rule heads **and minus the
ground right-hand sides' heads**: `verify(sign(m,k),m,pk(k))` normalizes to `true`, which lies
in no argument, so `true` must count as "in the theory" for the alien-head law.  The shape gate
`destrShapeSafe` drops only the rule heads: a right-hand-side head keeps its head and arity.

The proofs about these definitions are in `DestructorLayerSound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine

open Tamalean.Engine.Normalization

variable {TSig : GTermSignature}

/-! ## The rules -/

/-- `d(args) → x` with `x` a variable of some argument: checked as a `Bool`. -/
def GRewriteRule.rhsIsArgVar (r : GRewriteRule TSig) : Bool :=
  match r.rhs with
  | .metaVar x => decide (x ∈ GTerm.metasList r.args)
  | _ => false

/-- The right-hand sides the layer admits: a variable of an argument pattern, or a public ground
term (`GRewriteRule.publicGround`). -/
def GRewriteRule.rhsAdmitted (r : GRewriteRule TSig) : Bool :=
  r.rhsIsArgVar || GRewriteRule.publicGround r.rhs

/-- The head of a pattern, if it is an application. -/
def GRewriteRule.rhsHead? : GTermPattern TSig → Option TSig.FunSym
  | .func c _ => some c
  | _ => none

/-- The rules of the layer: right-hand sides are argument variables or public ground terms, at
most one rule per head, and no fresh name in a left-hand side. -/
structure DestructorRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_admitted : ∀ r ∈ rules, r.rhsAdmitted = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)
  /-- no left-hand side mentions a fresh name (Tamarin's equations never do) -/
  args_freshFree : ∀ r ∈ rules, GTerm.freshFreeList r.args = true

/-! A model's layer of destructor equations is an instance (`destructors`, which the frontend
declares), and the engine reads the model's destructors from it (`DestructorRules.isDestructor`):
the heads of its equations.  A layer built from others (`addGround`) is no instance. -/

attribute [class] DestructorRules

/- Nor to a model's layer of destructor equations (`Destructors`, `RegistryCarrier`). -/
attribute [nospecialize] DestructorRules

/-- A model's equations whose right-hand side is a public ground term, such as
`verify(sign(m, k), m, pk(k)) = true`: at most one per head, and no fresh name in a left-hand
side.  They join the model's destructor equations in one layer (`DestructorRules.addGround`); the
search's progress cases name them as a list of their own. -/
structure GroundRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_ground : ∀ r ∈ rules, GRewriteRule.publicGround r.rhs = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)
  /-- no left-hand side mentions a fresh name (Tamarin's equations never do) -/
  args_freshFree : ∀ r ∈ rules, GTerm.freshFreeList r.args = true

namespace DestructorRules

variable (D : DestructorRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  D.rules.find? (fun r => r.head = f)

/-- `f` is the head of a ground rule's right-hand side. -/
def isRhsHead (f : TSig.FunSym) : Bool :=
  D.rules.any fun r => decide (GRewriteRule.rhsHead? r.rhs = some f)

/-- `isRhsHead`'s compiled code: it compares the heads as symbols, where `Option`'s comparison
builds a closure over the signature at each rule. -/
def isRhsHeadImpl (f : TSig.FunSym) : Bool :=
  D.rules.any fun r => match r.rhs with
    | .func c _ => decide (c = f)
    | _ => false

@[csimp] theorem isRhsHead_eq_impl : @isRhsHead = @isRhsHeadImpl := by
  funext TSig D f
  simp only [isRhsHead, isRhsHeadImpl]
  congr 1; funext r
  cases r.rhs <;> simp [GRewriteRule.rhsHead?]

/-- **`f` is a destructor of the layer**: it heads one of its destructor equations, `f(args) = x`
with `x` a variable of an argument (`GRewriteRule.rhsIsArgVar`).  The head of a ground equation
(`verify`) is reducible, and no destructor.  A model's destructors are those of its layer of
destructor equations, the frontend's `destructors` (its instance of `Destructors`): the engine
infers them from the model's theory, and the signature does not name them.  Not inlined: a model
hands the search this closure of compiled code (`SearchCompiled`). -/
@[noinline] def isDestructor (f : TSig.FunSym) : Bool :=
  D.rules.any fun r => decide (r.head = f) && r.rhsIsArgVar

/-- **A model's destructors are its destructor equations' heads**: those of its layer of destructor
equations, its instance of `DestructorRules`. -/
instance instDestructors [D : DestructorRules TSig] : Destructors TSig :=
  ⟨D.isDestructor⟩

/-- The rules read as equations. -/
def equations : Equations TSig :=
  D.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

/-- The rules whose right-hand side is a public ground term. -/
def groundRules : List (GRewriteRule TSig) :=
  D.rules.filter fun r => GRewriteRule.publicGround r.rhs

end DestructorRules

namespace GroundRules

variable (G : GroundRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  G.rules.find? (fun r => r.head = f)

/-- `f` is the head of a ground rule. -/
def hasRule (f : TSig.FunSym) : Bool := (G.ruleFor f).isSome

/-- `f` is the head of some rule's (ground) right-hand side. -/
def isRhsHead (f : TSig.FunSym) : Bool :=
  G.rules.any fun r => decide (GRewriteRule.rhsHead? r.rhs = some f)

/-- The rules read as equations. -/
def equations : Equations TSig :=
  G.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

end GroundRules

/-- **The model's equations, in one layer**: its destructor equations followed by its ground
ones, whose heads differ. -/
@[instance_reducible] def DestructorRules.addGround (D : DestructorRules TSig) (G : GroundRules TSig)
    (h : (D.rules ++ G.rules).Pairwise (fun a b => a.head ≠ b.head)) : DestructorRules TSig where
  rules := D.rules ++ G.rules
  rhs_admitted r hr := by
    rcases List.mem_append.mp hr with hr | hr
    · exact D.rhs_admitted r hr
    · simp [GRewriteRule.rhsAdmitted, G.rhs_ground r hr]
  heads_nodup := h
  args_freshFree r hr := by
    rcases List.mem_append.mp hr with hr | hr
    · exact D.args_freshFree r hr
    · exact G.args_freshFree r hr

/-! ## The tables of the ground rules' heads -/

/-- The application of `f` to the metavariables `?0`, …, `?(n-1)`. -/
def GroundRules.bareApp (f : TSig.FunSym) (n : Nat) : GTermPattern TSig :=
  .func f ((List.range n).map fun i => .metaVar ⟨i⟩)

/-- **The variants of a ground rule's head**, two cases: the application reduces by the rule (the
rule's argument patterns, and its right-hand side for the result), or it is a normal form (the
application to `?0`, …, its own normal form, is the result).  The search splits only equations on
it (`SymbolVariants.equationsOnly`). -/
def GroundRules.ruleVariants (r : GRewriteRule TSig) : SymbolVariants TSig where
  sym := r.head
  arity := r.args.length
  cases := [{ args := r.args, result := r.rhs },
    { args := (List.range r.args.length).map fun i => .metaVar ⟨i⟩,
      normal := [bareApp r.head r.args.length], result := bareApp r.head r.args.length }]
  equationsOnly := true

/-- The tables of variants of the ground rules' heads. -/
def GroundRules.variants (G : GroundRules TSig) : List (SymbolVariants TSig) :=
  G.rules.map GroundRules.ruleVariants

/-- The tables of variants of the layer's ground rules' heads (`RTheory.topVariants`). -/
def DestructorRules.groundVariants (D : DestructorRules TSig) : List (SymbolVariants TSig) :=
  D.groundRules.map GroundRules.ruleVariants

/-! ## Avoiding a set of heads -/

mutual

/-- No application in the pattern is headed by one of `heads`. -/
def patAvoids (heads : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f ps => !heads f && patAvoidsList heads ps

def patAvoidsList (heads : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patAvoids heads p && patAvoidsList heads ps

end

/-! ## Symbol discipline -/

/-! `patInTheory`, every application in a pattern is headed by a symbol of the theory, is in
`Variants.lean`, below the carrier. -/

mutual

/-- Every application in the pattern is headed by a symbol foreign to the theory and
without a destructor rule (a constructor). -/
def patConstructor (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    GTermPattern TSig → Bool
  | .metaVar _ | .fresh _ | .const _ => true
  | .func f ps => isOpaque f && !hasRule f && patConstructorList isOpaque hasRule ps

def patConstructorList (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patConstructor isOpaque hasRule p && patConstructorList isOpaque hasRule ps

end

/-! ## The combined constructor -/

/-- At a rule head whose argument patterns match, the right-hand side's instance; otherwise
`R.top`. -/
def destrTop (R : RTheory TSig) (D : DestructorRules TSig) : NormConstructor TSig :=
  fun f args =>
    match D.ruleFor f with
    | some r =>
        match dmatchList r.args args [] with
        | some σ => r.rhs.eval (DBind.toVal σ)
        | none => R.top f args
    | none => R.top f args

section Layer

variable (R : RTheory TSig) (D : DestructorRules TSig)

/-! ## The remaining `RTheory` obligations -/

/-- The combined argument-wise gate: `R`'s, minus the rule heads and minus the ground
right-hand sides' heads (a ground result lies in no argument). -/
@[noinline] def destrOpaque (f : TSig.FunSym) : Bool :=
  R.isOpaque f && !(D.ruleFor f).isSome && !D.isRhsHead f

/-- The combined shape gate: `R`'s, minus the rule heads. -/
@[noinline] def destrShapeSafe (f : TSig.FunSym) : Bool := R.shapeSafe f && !(D.ruleFor f).isSome

/-- The combined torsion-free groups: `R`'s, whose operation and unit head no rule. -/
@[noinline] def destrTorsionFree (G : SymbolGroup TSig) : Bool :=
  R.torsionFree G && (D.ruleFor G.op).isNone && (D.ruleFor G.unit).isNone

end Layer

end Tamalean.Engine
