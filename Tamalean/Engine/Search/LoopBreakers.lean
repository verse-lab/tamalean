module

public import Tamalean.Engine.Search.SearchGoals

/-!
# Tamarin's loop breakers

Tamarin's premise solving relation and its loop breakers (`Theory/Tools/LoopBreakers.hs`),
read by the ranking (`TamarinRanking`, which orders a loop breaker's premise as Tamarin does) and
by the unfolding of a source table (`Search.PremiseBound`, `Engine/Search/SourceUnfold.lean`),
which stops at a loop breaker where its premise depth is `0`, as Tamarin's precomputation of its
sources does (`safeGoal` in `solveAllSafeGoals`, `Theory/Constraint/Solver/Sources.hs:156`).

**Every cycle of the relation has a loop breaker on it.**  The depth-first search
(`findBreakers`) marks a premise a loop breaker where the relation leads from it to a premise on
the search's stack, itself included, and does not go on from it.  Without the edges out of the
loop breakers the relation is the graph the search walked, in which no edge leads from a premise
to one on the stack it was visited with: a graph without back edges, so without a cycle.  The
fuel, the relation's length and one, is never reached: every premise on the stack has an edge out
of it.  The relation is an over-approximation (`unifiable`: two patterns may be equal past the
fuel, at a symbol the carrier does not split, and at a pair it does not tell apart), so a premise
solved in a case leads, by the relation, to every premise of its producer.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Engine.Refutation

open Tamalean.Engine Tamalean.Engine.Refutation.Checker Tamalean.Engine.Refutation.Search

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace TamarinRanking

/-! ## Loop breakers

Tamarin's premise solving relation (`premSolvingRelAC`, `Theory/Tools/LoopBreakers.hs`) relates
premise `p` of a rule `R` to every premise of a rule `S` one of whose conclusions unifies with
`p`: solving `p` by `S` opens `S`'s premises.  Its loop breakers are the premises a greedy
depth-first search over it finds closing a cycle (`dfsLoopBreakers`, `Data/DAG/Simple.hs`), in
the order of the relation's list: `S` outermost, then `R`, then `p`, then `S`'s premises. -/

/-- A substitution of the unifier: each bound metavariable with its pattern. -/
abbrev USubst (Sig : GProtocolSignature) := List (TermMetaId × Sig.GTermPattern)

/-- The pattern `p` with its top-level binding in `σ` followed. -/
def walk (σ : USubst Sig) : Nat → Sig.GTermPattern → Sig.GTermPattern
  | 0, p => p
  | n + 1, .metaVar x => match σ.lookup x with
      | some q => walk σ n q
      | none => .metaVar x
  | _, p => p

/-- **Two patterns may be equal modulo the theory `T`**, under the bindings `σ` found so far,
as Tamarin's unification of a conclusion with a premise asks (`unifiableLNFacts`): the equations
`eqs` are solved one by one, a metavariable bound to the pattern it faces, two applications of a
symbol at which the carrier normalizes argument-wise compared argument by argument, two names
compared by name; a metavariable of sort fresh (`fresh`) faces a fresh name or a metavariable, one
of sort public (`pub`) a public name or a metavariable.  A pair the carrier does not tell apart
(`GTheory.clashTerm`) and that no rule above decides, such as two exponentiations under
Diffie–Hellman, may be equal.  `none` where they cannot; past the fuel, they may. -/
def unifiable (T : GTheory Sig) (fresh pub : TermMetaId → Bool) :
    Nat → List (Sig.GTermPattern × Sig.GTermPattern) → USubst Sig → Option (USubst Sig)
  | 0, _, σ => some σ
  | _, [], σ => some σ
  | fuel + 1, (a, b) :: eqs, σ =>
      let a := walk σ (σ.length + 1) a
      let b := walk σ (σ.length + 1) b
      let sortOk := fun (x : TermMetaId) (q : Sig.GTermPattern) => match q with
        | .metaVar y => !(fresh x && pub y) && !(pub x && fresh y)
        | .fresh _ => !pub x
        | .const _ => !fresh x
        | .func _ _ => !fresh x && !pub x
      let bind := fun (x : TermMetaId) (q : Sig.GTermPattern) =>
        if !sortOk x q then none
        else match q with
          | .metaVar y =>
              -- the sorted one stays: the other is bound to it
              if (fresh y || pub y) && !(fresh x || pub x) then
                unifiable T fresh pub fuel eqs ((x, q) :: σ)
              else unifiable T fresh pub fuel eqs ((y, .metaVar x) :: σ)
          | _ =>
              if q.metas.contains x then
                if T.clashTerm (.metaVar x) q then none else unifiable T fresh pub fuel eqs σ
              else unifiable T fresh pub fuel eqs ((x, q) :: σ)
      if a == b then unifiable T fresh pub fuel eqs σ
      else match a, b with
        | .metaVar x, q => bind x q
        | q, .metaVar x => bind x q
        | .func f xs, .func g ys =>
            if f == g && T.splitsAt f then
              if xs.length == ys.length then unifiable T fresh pub fuel (xs.zip ys ++ eqs) σ
              else none
            else if T.clashTerm (.func f xs) (.func g ys) then none
            else unifiable T fresh pub fuel eqs σ
        | p, q => if T.clashTerm p q then none else unifiable T fresh pub fuel eqs σ

/-- The rule's metavariables of sort fresh and of sort public, after the renaming `ren`. -/
def sortsOf (lr : GLawfulProtocolRule Sig) (ren : TermMetaId → TermMetaId) :
    List TermMetaId × List TermMetaId :=
  lr.rule.sideConditions.foldr (init := ([], [])) fun c (fs, ps) => match c with
    | .isFresh (.metaVar m) => (ren m :: fs, ps)
    | .isConst (.metaVar m) => (fs, ren m :: ps)
    | _ => (fs, ps)

/-- **A conclusion of the rule `S` may supply the premise `P` of the rule `R`**: a protocol fact
of one symbol, whose arguments may be equal (`unifiable`), the two rules' metavariables apart. -/
def suppliesPremise (T : GTheory Sig) (S R : GLawfulProtocolRule Sig) (P : GFactPattern Sig) :
    Bool :=
  let off := (R.rule.metas.map (·.val)).foldl max 0 + 1
  let ren := fun (m : TermMetaId) => (⟨m.val + off⟩ : TermMetaId)
  let (fS, pS) := sortsOf S ren
  let (fR, pR) := sortsOf R id
  let fresh := fun m => fS.contains m || fR.contains m
  let pub := fun m => pS.contains m || pR.contains m
  S.rule.conclusions.any fun C => match C.subst (fun m => .metaVar (ren m)), P with
    | .ProtoFact s as, .ProtoFact t bs =>
        s == t && as.length == bs.length &&
          (unifiable T fresh pub (as.length * 64 + 64) (as.zip bs) []).isSome
    | _, _ => false

/-- **Tamarin's premise solving relation** over the registry's protocol rules, as a list in
Tamarin's order: premise `p` of `R` (by `R`'s name) to every premise of `S`, where a conclusion
of `S` may supply `p` (`premSolvingRelAC`). -/
def premiseRelation (registry : GRuleRegistry Sig)
    [RegistryCarrier registry] : List ((String × Nat) × (String × Nat)) :=
  let rules := registry.rules.filter (·.role == .protocol)
  rules.flatMap fun S => rules.flatMap fun R =>
    R.rule.premises.zipIdx.flatMap fun (P, p) =>
      if suppliesPremise registry.theory S R P then
        S.rule.premises.zipIdx.map fun (_, q) => ((R.name, p), (S.name, q))
      else []

/-- The premises the relation relates `x` to, in its order (`image`). -/
def image (rel : List ((String × Nat) × (String × Nat))) (x : String × Nat) :
    List (String × Nat) :=
  rel.filterMap fun (a, b) => if a == x then some b else none

/-- The depth-first search of `dfsLoopBreakers` from `x`, with its parents `parents`, and the
premises visited and the loop breakers found so far: `x` is a loop breaker where the relation
leads from it back to a parent or to itself, and else the search goes on into each premise it
leads to that is not visited yet. -/
def findBreakers (rel : List ((String × Nat) × (String × Nat))) :
    Nat → List (String × Nat) → String × Nat → List (String × Nat) × List (String × Nat) →
      List (String × Nat) × List (String × Nat)
  | 0, _, _, st => st
  | fuel + 1, parents, x, (vis, brk) =>
      let vis := x :: vis
      let parents := x :: parents
      let ys := image rel x
      if ys.any parents.contains then (vis, brk ++ [x])
      else ys.foldl (init := (vis, brk)) fun st y =>
        if st.1.contains y then st else findBreakers rel fuel parents y st

/-- **The loop breakers of the registry's protocol rules**, Tamarin's (`useAutoLoopBreakersAC`):
each a rule's name and the position of one of its premises. -/
def loopBreakers (registry : GRuleRegistry Sig) [RegistryCarrier registry] : List (String × Nat) :=
  let rel := premiseRelation registry
  let n := rel.length + 1
  (rel.foldl (init := (([] : List (String × Nat)), ([] : List (String × Nat))))
    fun st (x, _) => if st.1.contains x then st else findBreakers rel n [] x st).2

end TamarinRanking

end Tamalean.Engine.Refutation
