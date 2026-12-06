module

public import Tamalean.Engine.Search.Goals

/-!
# Injective facts and the contradiction to their instances

Tamarin closes a constraint system in which an edge carries an injective fact `f(t,…)` from a
conclusion at `#i` to a premise at `#k`, and a node `#j` between them has an `f(t,…)` among its
premises or conclusions (`nonInjectiveFactInstances`,
`lib/theory/src/Theory/Constraint/Solver/Contradictions.hs:171-210`): `#j` would have to be merged with
`#k` (or `#i`), against the order.  Which facts are injective it computes once per theory
(`simpleInjectiveFactInstances`, `lib/theory/src/Theory/Tools/InjectiveFactInstances.hs:100`, from
`CloseRule.hs:454`).

Here the same knowledge is a lineage chain (`LinearCollision.lean`): a chain from a fact down to the
`Fr` of one of its arguments says that two steps consuming instances of the fact with the same value
there are one step (`chainConsumersCollide`).  The table (`injectiveFacts`) keeps, for each linear fact
the rules conclude and each argument position, the shape of the fact (`auList`: what all its
conclusions share) where the lineage search (`factChainToFrFast`) finds such a chain.  The
contradiction (`injectivePlans`) is a plan of the existing checked reduction `consumerCollide` on two
premises taken from the state with the same nonce, whose case the leaf test closes: the checker checks
the chain at each use, so the table is a pre-filter only and carries no proof obligation.
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- The variables of an anti-unification: each pair of differing subterms with its variable. -/
abbrev AUStore (Sig : GProtocolSignature) := List ((Sig.GTermPattern × Sig.GTermPattern) × Nat)

/-- The variable of a pair of differing subterms: the one it has, or the next, from `k`. -/
def auVar (t u : Sig.GTermPattern) (st : AUStore Sig) (k : Nat) :
    Sig.GTermPattern × AUStore Sig × Nat :=
  match st.find? (·.1 == (t, u)) with
  | some (_, v) => (.metaVar ⟨v⟩, st, k)
  | none => (.metaVar ⟨k⟩, st ++ [((t, u), k)], k + 1)

mutual
/-- The anti-unifier of two term patterns: what they share, one variable for each pair of subterms
where they differ, the variables numbered from `k`. -/
def auTerm : Sig.GTermPattern → Sig.GTermPattern → AUStore Sig → Nat →
    Sig.GTermPattern × AUStore Sig × Nat
  | .func f as, .func g bs, st, k =>
      if f = g ∧ as.length = bs.length then
        let r := auList as bs st k; (.func f r.1, r.2.1, r.2.2)
      else auVar (.func f as) (.func g bs) st k
  | .fresh n, .fresh m, st, k =>
      if n = m then (.fresh n, st, k) else auVar (.fresh n) (.fresh m) st k
  | .const c, .const d, st, k =>
      if c = d then (.const c, st, k) else auVar (.const c) (.const d) st k
  | t, u, st, k => auVar t u st k
/-- The anti-unifier of two lists of term patterns, position by position. -/
def auList : List Sig.GTermPattern → List Sig.GTermPattern → AUStore Sig → Nat →
    List Sig.GTermPattern × AUStore Sig × Nat
  | a :: as, b :: bs, st, k =>
      let r := auTerm a b st k; let rs := auList as bs r.2.1 r.2.2; (r.1 :: rs.1, rs.2)
  | _, _, st, k => ([], st, k)
end

/-- One past the largest parameter of the registry's rules: a chase names a rule's undetermined
parameters from its offset up, below the offset and this. -/
def registryParamCeil (registry : GRuleRegistry Sig) : Nat :=
  registry.rules.foldl (fun k lr => max k (Node.paramCeil lr)) 0

/-- **The injective facts of a registry**, our counterpart of Tamarin's
`simpleInjectiveFactInstances`: each linear protocol fact `f` a rule concludes, with an argument
position `p` and the arguments of its top: the anti-unifier of all the conclusions of `f`, a
metavariable `?0` at `p`, every other metavariable its own from `1 + registryParamCeil registry` up,
kept where the lineage search finds a chain from the top down to `Fr ?0`.  Tamarin asks for the first
argument only and for a lineage of one level (or `Fr`); this asks for any position and any depth, and
for producing conclusions the top matches (the lineage check's cover). -/
def injectiveFacts (registry : GRuleRegistry Sig) :
    List (Sig.FactSym × Nat × List Sig.GTermPattern) :=
  let concls := registry.rules.flatMap fun lr => lr.rule.conclusions.filterMap fun F =>
    match F with
    | .ProtoFact f args => if F.isLinear then some (f, args) else none
    | _ => none
  let heads := (concls.map fun (f, args) => (f, args.length)).eraseDups
  let base := 1 + registryParamCeil registry
  heads.flatMap fun (f, n) =>
    match (concls.filter fun (g, args) => g == f && args.length == n).map (·.2) with
    | [] => []
    | a :: rest =>
      -- what the conclusions share, its variables numbered from `base` consistently
      let shape := (auList (rest.foldl (fun acc b => (auList acc b [] base).1) a)
        (rest.foldl (fun acc b => (auList acc b [] base).1) a) [] base).1
      (List.range n).filterMap fun p =>
        match shape[p]? with
        | some (GTermPattern.metaVar v) =>
            let args := shape.map fun t =>
              t.subst fun x => if x = v then .metaVar ⟨0⟩ else .metaVar x
            match factChainToFrFast registry (.ProtoFact f args) 1 8 with
            | some (0, _) => some (f, p, args)
            | _ => none
        | _ => none

/-- The top of an injective fact at a context whose supply is at `off`: its nonce `?0` the
metavariable `m`, every other metavariable `?i` moved to `?(off + i)`, above the names a chase
gives. -/
def injectiveTopAt (f : Sig.FactSym) (args : List Sig.GTermPattern) (m off : Nat) :
    GFactPattern Sig :=
  (GFactPattern.ProtoFact f args).subst fun x =>
    if x.val = 0 then .metaVar ⟨m⟩ else .metaVar ⟨off + x.val⟩

/-- The classes after `a` in the order `less` (pairs of classes): breadth first, each round the
successors of the last round's new classes, at most `fuel` rounds. -/
def orderReach (less : List (Nat × Nat)) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | fuel + 1, frontier, seen =>
      let step := (frontier.flatMap fun a =>
        less.filterMap fun (x, b) => if x == a && !seen.contains b then some b else none).eraseDups
      if step.isEmpty then seen else orderReach less fuel step (seen ++ step)

/-- **The plans of the contradiction to injective fact instances** at `ctx`, whose supply is
`next`, for the injective facts `inj` (`injectiveFacts`): for each injective fact and nonce such
that two premises taken from the state at two slots the context orders (by its orderings and its
edges, between the classes of its slot equations: Tamarin's `i < j < k`) are instances of the fact
with that metavariable at its position, the collision of their steps through the fact's chain
(`consumerCollide`), followed by the close of its case, which the order then refutes.  Untrusted:
the checker checks each. -/
def injectivePlans (registry : GRuleRegistry Sig)
    (inj : List (Sig.FactSym × Nat × List Sig.GTermPattern)) (next : Supply) (ctx : Ctx Sig) :
    List (Plan Sig) :=
  if inj.isEmpty then [] else
  let prems := ctx.flatMap fun c => match c with
    | .node s n => n.consumed.filterMap fun F => match F with
        | .ProtoFact f args => if F.isLinear then some (f, args, s) else none
        | _ => none
    | _ => []
  let off := next.term
  -- the context's order between the classes of its slots: its orderings and its edges
  let cls := slotClasses ctx
  let rep := fun (s : TimeMetaId) => classRep cls s.val
  let less := classOrderings ctx ++ ctx.filterMap fun c => match c with
    | .edge s _ t _ => some (rep s, rep t)
    | _ => none
  let after := fun (a : Nat) => orderReach less (less.length + 1) [a] []
  let ordered := fun (s t : TimeMetaId) =>
    (after (rep s)).contains (rep t) || (after (rep t)).contains (rep s)
  let cands := (prems.flatMap fun (f, args, s) =>
    (inj.filter fun e => e.1 == f && e.2.2.length == args.length).filterMap fun (_, p, targs) =>
      match args[p]? with
      | some (.metaVar m) =>
          if prems.any fun (g, bs, t) =>
              t ≠ s && g == f && bs.length == args.length && bs[p]? == args[p]? && ordered s t
          then some (f, targs, m) else none
      | _ => none).eraseDups
  cands.filterMap fun (f, targs, m) =>
    let top := injectiveTopAt f targs m.val off
    match factChainToFrFast registry top off 8 with
    | some (mval, tail) =>
        if mval = m.val then
          some (.reduce (.consumerCollide (.metaVar m) (top :: buildChainF registry off top tail) off)
            [.close .contra])
        else none
    | none => none

end Tamalean.Core.Refutation.Search
