import Tamalean.Engine.Theory.RTheory
import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Engine.Theory.DestructorMatch
import Tamalean.Engine.Syntax.Rewrite

/-!
# The destructor layer: a certified theory plus the model's own equations

A Tamarin model declares `builtins:` and its own `functions:`/`equations:`.  Its equational
theory is the **union**: the builtin's equations and the model's destructor equations
`d(c(x⃗), …) = xᵢ`.  This module combines a certified rewrite theory `R` (the builtin;
`RTheory.ofAC ACSpec.empty` when there is none) with a list of destructor rules `D` over
symbols foreign to `R`, into one certified rewrite theory `R.withDestructors D`.

The combined constructor `destrTop` is bottom-up like everything else: at a destructor head
it matches the rule's constructor patterns against the (already canonical) arguments and
projects; everywhere else it is `R.top`.  Its certificate for `R.equations ++ D.equations`
follows **generically** from `R`'s certificate and three structural facts about `R`, bundled
as `RTheory.Composable`:

* `topCanon` — `R.top` sends canonical arguments to a canonical result (every certified
  theory proves this on the way to `output_normal`);
* `alien_subterm` — a symbol *of the theory* never manufactures foreign structure: every
  subterm of `R.top f args` that is an atom or foreign-headed is a subterm of an argument;
* `equations_inTheory` — `R`'s equations mention only `R`'s own symbols.

The proof's spine: canonical terms of the combination are canonical for `R`
(`canon_c_to_r`), and conversely an `R`-canonical term all of whose foreign subterms are
combination-canonical is combination-canonical (`canon_r_to_c`).  With those, every
obligation reduces to `R`'s.

The proofs about these definitions are in `DestructorLayerSound.lean`.
-/

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-! ## Destructor rules -/

/-- `d(args) → x` with `x` a variable of some argument: checked as a `Bool`. -/
def GRewriteRule.rhsIsArgVar (r : GRewriteRule TSig) : Bool :=
  match r.rhs with
  | .metaVar x => decide (x ∈ GTermPattern.metasList r.args)
  | _ => false

/-- A set of destructor rules: right-hand sides are argument variables, and at most one
rule per destructor. -/
structure DestructorRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_var : ∀ r ∈ rules, r.rhsIsArgVar = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)

namespace DestructorRules

variable (D : DestructorRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  D.rules.find? (fun r => r.head = f)

/-- The rules read as equations. -/
def equations : Equations TSig :=
  D.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

end DestructorRules

/-! ## Symbol discipline -/

mutual

/-- Every application in the pattern is headed by a symbol of the theory, and there are
no concrete subterms. -/
def patInTheory (isOpaque : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete _ => false
  | .func f ps => !isOpaque f && patInTheoryList isOpaque ps

def patInTheoryList (isOpaque : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patInTheory isOpaque p && patInTheoryList isOpaque ps

end

mutual

/-- Every application in the pattern is headed by a symbol foreign to the theory and
without a destructor rule (a constructor), and concrete subterms are atoms. -/
def patConstructor (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete (.const _) => true
  | .concrete (.fresh _) => true
  | .concrete (.func _ _) => false
  | .func f ps => isOpaque f && !hasRule f && patConstructorList isOpaque hasRule ps

def patConstructorList (isOpaque : TSig.FunSym → Bool) (hasRule : TSig.FunSym → Bool) :
    List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => patConstructor isOpaque hasRule p && patConstructorList isOpaque hasRule ps

end

/-! ## The combined constructor -/

/-- At a destructor head with a matching rule, project; otherwise `R.top`. -/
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

/-- The combined gates: `R`'s, minus the destructor heads. -/
def destrOpaque (f : TSig.FunSym) : Bool := R.isOpaque f && !(D.ruleFor f).isSome

def destrShapeSafe (f : TSig.FunSym) : Bool := R.shapeSafe f && !(D.ruleFor f).isSome

end Layer

end Tamalean.Core
