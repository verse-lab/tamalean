module

public import Tamalean.Engine.Proof.Constraints.TimeGuardWitness

/-!
# Two open terms compared lazily, and the time-guard closer by it

`actOpenEq` compares two actions by substituting the context's definitions into every argument
until nothing changes (`resolveN`) and normalizing the results (`openEq`).  On WireGuard's
time-guard leaves the two actions have three arguments: two are one metavariable, and the third
is, after the definitions, a term of 79 symbols on either side, built from definitions of 37
symbols each.  The kernel builds those terms, compares each round of the substitution with the
one before, and normalizes them.

`lazyEq` compares the two terms from the top and reads a definition only where a metavariable
stands in the way: two terms with one function symbol are compared argument by argument
(congruence, `GTheory.normFunc_congr`), a metavariable is replaced by its definition, and only
where two terms with one symbol differ in their arguments (a symbol the theory permutes the
arguments of, say) are the two subterms resolved and normalized (`openEq`).  The definitions are
those a witness names (`DefAt`), as the equations of the context give them, each without the ones
before it substituted: a lookup reads one, as deep as the comparison goes.

`timeGuardWL` is the time-guard closer by a witness (`TimeGuardWitnessD`), with the two actions
compared by `lazyEq`; `openContraWL` is the open-equality closer (`openContra`) with the
definitions named by a witness and the comparisons by `lazyEq`.  Soundness:
`TimeGuardLazySound.lean`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation.Checker

open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The definitions a witness names (`defAt?`), as the context gives them: none substituted into
another. -/
def defsRaw (T : GTheory Sig) (ctx : Ctx Sig) :
    List DefAt → Option (List (TermMetaId × Sig.GTermPattern))
  | [] => some []
  | d :: ds =>
      match defAt? T ctx d, defsRaw T ctx ds with
      | some mt, some r => some (mt :: r)
      | _, _ => none

/-- The definition of `x` among `defs`, the first. -/
def lookupDef (defs : List (TermMetaId × Sig.GTermPattern)) (x : TermMetaId) :
    Option Sig.GTermPattern :=
  (defs.find? fun d => d.1 == x).map (·.2)

/-- **Two open terms with one value wherever the definitions `defs` hold**, compared from the
top, at most `n` steps deep: one metavariable; a metavariable replaced by its definition; one
function symbol, the arguments pairwise.  Where two terms have one symbol the theory does not
normalize argument-wise (`GTheory.argwise`) and their arguments do not compare so, the two
subterms are resolved and normalized (`openEq`), if `fb` allows; below such a symbol it does not,
so the normalization is done once, at the outermost one. -/
def lazyEq (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (fb : Bool) :
    Nat → Sig.GTermPattern → Sig.GTermPattern → Bool
  | 0, _, _ => false
  | n + 1, .metaVar x, .metaVar y =>
      decide (x = y) ||
        match lookupDef defs x with
        | some t => lazyEq T defs fb n t (.metaVar y)
        | none =>
            match lookupDef defs y with
            | some t => lazyEq T defs fb n (.metaVar x) t
            | none => false
  | n + 1, .metaVar x, q =>
      match lookupDef defs x with
      | some t => lazyEq T defs fb n t q
      | none => false
  | n + 1, p, .metaVar y =>
      match lookupDef defs y with
      | some t => lazyEq T defs fb n p t
      | none => false
  | n + 1, .func f as, .func g bs =>
      if T.argwise f then
        decide (f = g) && as.length == bs.length &&
          (as.zip bs).all fun ab => lazyEq T defs fb n ab.1 ab.2
      else
        (decide (f = g) && as.length == bs.length &&
            (as.zip bs).all fun ab => lazyEq T defs false n ab.1 ab.2) ||
          (fb && openEq T (resolveN defs (defs.length + 1) (.func f as))
            (resolveN defs (defs.length + 1) (.func g bs)))
  | _ + 1, p, q => decide (p = q)

/-- `actOpenEq` with the arguments compared by `lazyEq`. -/
def actLazyEq (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (A B : GActionPattern Sig) : Bool :=
  match A, B with
  | .Fresh a, .Fresh b => lazyEq T defs true n a b
  | .K a, .K b => lazyEq T defs true n a b
  | .KU a, .KU b => lazyEq T defs true n a b
  | .ProtoAction x as, .ProtoAction y bs =>
      decide (x = y) && as.length == bs.length &&
        (as.zip bs).all fun ab => lazyEq T defs true n ab.1 ab.2
  | _, _ => false

/-- How deep `lazyEq` goes for a time guard. -/
def lazyDepth : Nat := 200

/-- **The time-guard closer by a witness, the actions compared lazily**: as `timeGuardWD`, with
the two actions compared by `lazyEq` on the definitions the witness names, as the context gives
them (`defsRaw`). -/
def timeGuardWL (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (w : TimeGuardWitnessD) : Bool :=
  match ctx[w.guard]?, ctx[w.obs]? with
  | some g, some (.formula (.atom true (.action B s))) =>
      match timeGuards [g] with
      | (A, i) :: _ =>
          before (ctx.pickAt w.order).expand s i &&
            match defsRaw registry.theory ctx w.defs with
            | some defs => actLazyEq registry.theory defs lazyDepth B A
            | none => false
      | [] => false
  | _, _ => false

/-- **The open-equality closer, by the definitions `ds` names, compared lazily**: as
`openContra` (the three contradiction shapes, `openContraWith`), with the definitions those the
witness names, as the context gives them (`defsRaw`), and the comparisons by `lazyEq`. -/
def openContraWL (registry : GRuleRegistry Sig) [RegistryCarrier registry] (ctx : Ctx Sig)
    (ds : List DefAt) : Bool :=
  match defsRaw registry.theory ctx ds with
  | none => false
  | some defs =>
      let T := registry.theory
      ((obsActions ctx).any fun o => (univNegActions ctx).any fun An =>
          sameHead o.1 An && actLazyEq T defs lazyDepth o.1 An)
      || ((obsActions ctx).any fun o => (negActions ctx).any fun ng =>
          sameHead o.1 ng.1 && sameSlot ctx o.2 ng.2 && actLazyEq T defs lazyDepth o.1 ng.1)
      || ((negEqs ctx).any fun ab => lazyEq T defs true lazyDepth ab.1 ab.2)

end Tamalean.Engine.Refutation.Checker
