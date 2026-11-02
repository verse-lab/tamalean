module

import Tamalean.Engine.Theory.DestructorLayer
import Tamalean.Engine.Theory.Spine
public import Tamalean.Engine.Theory.NormalizationSpec
import Tamalean.Engine.Theory.FreshSubterm
public import Tamalean.Engine.Theory.RTheory
public import Tamalean.Engine.Syntax.Rewrite
public import Tamalean.Engine.Theory.DestructorMatch

/-!
# The ground layer: equations whose right-hand side is a public constant

Tamarin accepts a subterm-convergent equation whose right-hand side is **ground**, the
canonical example being signature verification

    verify(sign(m, k), pk(k)) = true.

It treats such an equation as an equation *only*: the symbols stay attacker constructors
(`c_verify`, `c_true`) and, in trace mode, a ground public right-hand side produces **no**
deconstruction rule (`IntruderRules.hs`, the `frees rhs /= []` guard of `destructionRules`).
The destructor layer (`DestructorLayer.lean`) cannot host such a rule: its spine lemma
`match_result_subterm` says a rule's result is a subterm of an argument, which is false for
`true`.

This module adds the equations as a **new top layer** over any certified rewrite theory `B`
(in practice a builtin together with the model's destructors, `RTheory.withDestructors`), and
certifies the union `B.equations ++ G.equations` with a single `NormalizerCert`, generically
in `B`.  The combined constructor `groundTop B G` is bottom-up like every other: at a head
with a ground rule whose argument patterns match the (already canonical) arguments it returns
the ground right-hand side; everywhere else it is `B.top`.

What the layer needs from `B` is `RTheory.AlienSubterm`: `TopCanon B.top`, and the alien-head
law **for canonical arguments** — at a symbol of `B`'s theory, a subterm of `B.top f args` that
is an atom or opaque-headed lies in an argument.  Every `Composable` theory has it
(`Composable.toAlienSubterm`), and so does every `withDestructors` carrier
(`withDestructors_alienSubterm`); the canonical-arguments hypothesis is what makes the
destructor case provable (an unmatched destructor head is inert only on canonical arguments).

What the layer needs from the rules is `GroundRules.DisjointFrom G B`, all of it decidable:

* the heads are `B`-opaque (`B` never rewrites at them);
* argument patterns and right-hand sides are built from `B`-opaque symbols without a ground
  rule, and atoms (constructor patterns);
* `B`'s equations never mention a ground-rule head (`patAvoids`), so `B`'s own equalities
  are computed identically by the combination
  (`norm_g_eq_norm_b`).

The proof's spine is the destructor layer's, with one change of invariant: a term is canonical
for the combination iff it is canonical for `B` and has no ground redex
(`canon_g_to_b`, `canon_b_to_g`).  A ground result is itself canonical (its head is a
`B`-opaque symbol without a rule, applied to nothing), and `B.top` never creates a redex
because ground-rule heads are `B`-opaque and hence alien to `B`'s theory.

Gates.  The argument-wise gate `groundOpaque` is `B`'s minus the ground-rule heads **and minus
the right-hand-side heads**: `verify(sign(m,k),pk(k))` normalizes to `true`, which lies in no
argument, so `true` must count as "in the theory" for the alien-head law
(`withGround_opaque_occurs`).  The shape gate `groundShapeSafe` drops only the ground-rule
heads: a right-hand-side head keeps its head and arity, so the clash test stays sharp at it.

The proofs about these definitions are in `GroundLayerSound.lean`.
-/

@[expose] public section

namespace Tamalean.Core

open Normalization

variable {TSig : GTermSignature}

/-! ## Ground rules -/

/-- A set of ground rules: right-hand sides are public ground terms (a quoted constant or a
nullary application), at most one rule per head, and no fresh name in a left-hand side. -/
structure GroundRules (TSig : GTermSignature) where
  rules : List (GRewriteRule TSig)
  rhs_ground : ∀ r ∈ rules, GRewriteRule.publicGround r.rhs = true
  heads_nodup : rules.Pairwise (fun a b => a.head ≠ b.head)
  /-- no left-hand side mentions a fresh name (Tamarin's equations never do) -/
  args_freshFree : ∀ r ∈ rules, GTermPattern.freshFreeList r.args = true

namespace GroundRules

/-- The head of a pattern, if it is an application. -/
def rhsHead? : GTermPattern TSig → Option TSig.FunSym
  | .func c _ => some c
  | _ => none

variable (G : GroundRules TSig)

/-- The rule for head `f`, if any. -/
def ruleFor (f : TSig.FunSym) : Option (GRewriteRule TSig) :=
  G.rules.find? (fun r => r.head = f)

/-- `f` is the head of a ground rule. -/
def hasRule (f : TSig.FunSym) : Bool := (G.ruleFor f).isSome

/-- `f` is the head of some rule's (ground) right-hand side. -/
def isRhsHead (f : TSig.FunSym) : Bool :=
  G.rules.any fun r => decide (rhsHead? r.rhs = some f)

/-- The rules read as equations. -/
def equations : Equations TSig :=
  G.rules.map fun r => ((.func r.head r.args : GTermPattern TSig), r.rhs)

/-- The application of `f` to the metavariables `?0`, …, `?(n-1)`. -/
def bareApp (f : TSig.FunSym) (n : Nat) : GTermPattern TSig :=
  .func f ((List.range n).map fun i => .metaVar ⟨i⟩)

/-- **The variants of a rule's head**, two cases: the application reduces by the rule (the rule's
argument patterns, and its right-hand side for the result), or it is a normal form (the
application to `?0`, …, its own normal form, is the result).  The search splits only equations on
it (`SymbolVariants.equationsOnly`). -/
def ruleVariants (r : GRewriteRule TSig) : SymbolVariants TSig where
  sym := r.head
  arity := r.args.length
  cases := [{ args := r.args, result := r.rhs },
    { args := (List.range r.args.length).map fun i => .metaVar ⟨i⟩,
      normal := [bareApp r.head r.args.length], result := bareApp r.head r.args.length }]
  equationsOnly := true

/-- The tables of variants of the rules' heads (`RTheory.topVariants`). -/
def variants : List (SymbolVariants TSig) := G.rules.map ruleVariants

end GroundRules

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

/-! ## The combined constructor -/

/-- At a head with a ground rule whose arguments match, the ground right-hand side; otherwise
`B.top`. -/
def groundTop (B : RTheory TSig) (G : GroundRules TSig) : NormConstructor TSig :=
  fun f args =>
    match G.ruleFor f with
    | some r =>
        match dmatchList r.args args [] with
        | some _ => r.rhs.eval (fun _ => .const "")
        | none => B.top f args
    | none => B.top f args

section Layer

variable (B : RTheory TSig) (G : GroundRules TSig)

/-! ## The remaining `RTheory` obligations -/

/-- The combined argument-wise gate: `B`'s, minus the ground-rule heads and minus the
right-hand-side heads (a ground result lies in no argument). -/
def groundOpaque (f : TSig.FunSym) : Bool :=
  B.isOpaque f && !G.hasRule f && !G.isRhsHead f

/-- The combined shape gate: `B`'s, minus the ground-rule heads. -/
def groundShapeSafe (f : TSig.FunSym) : Bool :=
  B.shapeSafe f && !G.hasRule f

end Layer

end Tamalean.Core
