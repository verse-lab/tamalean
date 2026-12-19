module

public import Tamalean.Engine.Proof.Constraints.TimeGuard

/-!
# The time-guard closer, checked from a witness

The time-guard closer (`timeGuardClash`) looks for an observed action and a time-guarded
universal negative of the same action, `∀ #j. ¬A @ #j ∨ ¬(#j < #i)`, whose slot the context
orders before the guard's bound.  It tries every guard with every observation, and reads the
ordering and the definitions off the whole of what it is given.

A **witness** (`TimeGuardWitness`) names the guard and the observation by their positions, the
constraints that order the observation before the guard's bound, and the equations the comparison
of the two actions reads.  The checker (`timeGuardW`) takes the guard and the observation apart
and runs the closer's own tests (`before`, `ctxDefs`, `actOpenEq`) on the constraints the witness
names for each: the ordering reads no equation of terms, and the definitions read no ordering.
It is sound by the lemmas the closer's soundness is proved from (`timeGuardW_sound`, in
`TimeGuardWitnessSound.lean`).
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The constraints of `ctx` at the positions `ps`, in their order (`Ctx.atPositions`, which is
defined above the plan checker). -/
def Ctx.pickAt (ctx : Ctx Sig) (ps : List Nat) : Ctx Sig :=
  ps.filterMap (ctx[·]?)

/-- **A witness of the time-guard closer**: the positions of the guard and of the observed action
in the context, of the constraints that order the observation's slot before the guard's bound
(orderings, time equalities, adjacencies, and edges and chains, which order their ends), and of
the equations that the comparison of the two actions reads. -/
structure TimeGuardWitness where
  guard : Nat
  obs : Nat
  order : List Nat := []
  eqs : List Nat := []
  deriving DecidableEq, Repr, Inhabited

/-- **An observed action meets a time-guarded universal negative of the same action before the
guard's bound, by the witness `w`**: the constraint at `w.guard` is a guard of the action `A`
with the bound `#i` (`timeGuards`), the one at `w.obs` an observation of `B` at `#s`, the
constraints at `w.order`, expanded, order `#s` before `#i` (`before`), and `B` and `A` are one
action after the definitions of the equations at `w.eqs` (`actOpenEq`). -/
def timeGuardW (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (w : TimeGuardWitness) : Bool :=
  match ctx[w.guard]?, ctx[w.obs]? with
  | some g, some (.formula (.atom true (.action B s))) =>
      match timeGuards [g] with
      | (A, i) :: _ =>
          before (ctx.pickAt w.order).expand s i &&
            (let defs := ctxDefs registry.theory (ctx.pickAt w.eqs)
             actOpenEq registry.theory defs (defs.length + 1) B A)
      | [] => false
  | _, _ => false

/-! ## The definitions named too

`timeGuardW` still builds the definitions of the equations it is given (`ctxDefs`: each equation
oriented, tested for a cycle against the definitions before it) and substitutes them into the two
actions round after round, each round compared with the one before (`resolveN`).  The search has
the definitions already.  `timeGuardWD` is given them: each named by the position of its equation,
which of the equations that one gives below argument-wise symbols (`alignArgwise`), and which side
is the metavariable (`DefAt`), in an order in which each reads only the ones before it.  The
checker substitutes into each definition the ones before it, once (`defsAt`), and the result into
the two actions, once (`actOpenEqBy`). -/

/-- **A definition a witness names**: the equation at position `pos` of the context, the `k`-th
of the equations it gives below argument-wise symbols (`alignArgwise`; the equation itself is the
first), read as the definition of the metavariable on its left, or with `flip` on its right. -/
structure DefAt where
  pos : Nat
  k : Nat := 0
  flip : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The definition `d` names in the context: the metavariable and the term it is defined as. -/
def defAt? (T : GTheory Sig) (ctx : Ctx Sig) (d : DefAt) :
    Option (TermMetaId × Sig.GTermPattern) :=
  match ctx[d.pos]? with
  | some (.formula (.atom true (.mEq a b))) =>
      match (alignArgwise T.argwise alignDepth a b)[d.k]? with
      | some e =>
          if d.flip then
            match e.2 with
            | .metaVar m => some (m, e.1)
            | _ => none
          else
            match e.1 with
            | .metaVar m => some (m, e.2)
            | _ => none
      | none => none
  | _ => none

/-- **The definitions the witness names, each with those before it substituted**, the last
first, after `acc`; `none` where a name holds no definition. -/
def defsAt (T : GTheory Sig) (ctx : Ctx Sig) :
    List DefAt → List (TermMetaId × Sig.GTermPattern) →
      Option (List (TermMetaId × Sig.GTermPattern))
  | [], acc => some acc
  | d :: ds, acc =>
      match defAt? T ctx d with
      | some mt => defsAt T ctx ds ((mt.1, mt.2.subst (defsSubst acc)) :: acc)
      | none => none

/-- `actOpenEq` with the two actions' arguments read through `r`: two action patterns of one
constructor, every pair of arguments equal modulo the theory (`openEq`) after `r`. -/
def actOpenEqBy (T : GTheory Sig) (r : Sig.GTermPattern → Sig.GTermPattern)
    (A B : GActionPattern Sig) : Bool :=
  match A, B with
  | .Fresh a, .Fresh b => openEq T (r a) (r b)
  | .K a, .K b => openEq T (r a) (r b)
  | .KU a, .KU b => openEq T (r a) (r b)
  | .ProtoAction x as, .ProtoAction y bs =>
      decide (x = y) && as.length == bs.length &&
        (as.zip bs).all fun ab => openEq T (r ab.1) (r ab.2)
  | _, _ => false

/-- **A witness of the time-guard closer that names the definitions**: as `TimeGuardWitness`,
with the definitions the comparison of the two actions reads in place of the equations. -/
structure TimeGuardWitnessD where
  guard : Nat
  obs : Nat
  order : List Nat := []
  defs : List DefAt := []
  deriving DecidableEq, Repr, Inhabited

/-- **The time-guard closer by a witness that names the definitions**: as `timeGuardW`, with the
two actions compared after one substitution of the definitions the witness names (`defsAt`). -/
def timeGuardWD (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (w : TimeGuardWitnessD) : Bool :=
  match ctx[w.guard]?, ctx[w.obs]? with
  | some g, some (.formula (.atom true (.action B s))) =>
      match timeGuards [g] with
      | (A, i) :: _ =>
          before (ctx.pickAt w.order).expand s i &&
            match defsAt registry.theory ctx w.defs [] with
            | some σ => actOpenEqBy registry.theory (fun p => p.subst (defsSubst σ)) B A
            | none => false
      | [] => false
  | _, _ => false

end Tamalean.Engine.Refutation.Checker
