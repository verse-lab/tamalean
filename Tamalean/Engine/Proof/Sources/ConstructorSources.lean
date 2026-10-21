import Tamalean.Engine.Proof.Sources.KeyedExtraction

/-!
# `KU` of a constructor application

Tamarin never solves `KU(<a, b>)` by coercion.  Its normal-form condition N2 forbids a coerce
rule that concludes a pair (or an inverse, or a product: `illegalCoerce` in
`Theory.Constraint.Solver.Goals`), so a `KD` of a pair is always taken apart, and
`insertAction` (`Theory.Constraint.Solver.Reduction`) splits the action `KU(<a, b>)` into
`KU(a)` and `KU(b)` at earlier nodes.  For every other constructor `f`, Tamarin's precomputed
sources for `KU(f(…))` are the construction rule `c_f` and the coercion of a `KD(f(…))` that a
chain of deconstructions extracted from a protocol output.

Tamalean's traces are not restricted to normal form.  `coerce` has no side condition, so the
attacker may lift `KD(<a, b>)` to `KU(<a, b>)` without ever deducing `a` or `b`: the trace then
logs the action `KU(<a, b>)` and no `KU(a)`.  (A lemma such as
`KU(<a, b>) @ #i ==> Ex #j. KU(a) @ #j`, true in Tamarin, is false here.)  A sound split of
`KU(<a, b>)` therefore keeps the coercion case, for pairs too.  It is made finite the way
Tamarin makes it finite for the other constructors: the `KD` is traced back to the protocol
output it was extracted from, with the keys the extraction needed (`kd_keyed_above_of_out_law`), and
the extraction path to a position of the output's pattern (`chain_collectSub`).

`compoundKUCases` for `KU(f(t₁, …, tₙ))`, `f` a constructor, lists

* **construct**: `KU(t₁), …, KU(tₙ)` before, and the step of `c_f` that builds the term —
  Tamarin's `c_f`, and for a pair its split;
* **extracted**: for every protocol output `Out(o)` and every position `p` of `o` that the
  attacker's deconstructions reach (through a destructor's carrier, collecting the keys it
  demands), unless `p` clashes with the query: `Out(o')` and `KU` of every key before, where
  `o'` is `o` with each variable of `p` bound to the query's subterm at the same place
  (`alignBind`), and every other variable fresh.  Where the query has a variable facing
  structure of `p`, the bindings do not make `p` the query, and the case carries the equation
  between the two (`positionEq`): without it the case would also stand for instances at which
  the output does not contain the queried term.

Each case records its derivation (`FactSourceCase.derivation`): the construction, or the
extraction along the position's path and the lift of the position; an extracted case records the
extraction's steps too (`FactSourceCase.concluded`).

Positions at a variable of the output are skipped: the protocol's atomicity oracle says they
hold atoms (`subAtomicOK`), and an atom is not a constructor application.  When no output
reaches a position that could be the query, only the construction case is left — Tamarin's
split, exactly.

`compoundKUSchemas` instantiates the source once per constructor symbol of the signature, as a
last resort for the plan search (`SourceRefinement.lastResort`).  That rank has no counterpart in
Tamarin, which never ranks a `KU` of a pair at all: `insertAction` splits it on insertion and
`openGoals` never offers it as a goal (and the ranking by constructibility, `smartRanking`'s
`ProbablyConstructible`, is switched off once a formula has `KU` guards).  It compensates for
the extracted cases, which for a pair are branches Tamarin never explores: taken only where
nothing else applies, they cost a search that succeeds without them nothing.

The proofs about these definitions are in `ConstructorSourcesSound.lean`.
-/

namespace Tamalean.Core.DerivedSources.Keyed

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## The full collecting walk

`collectPos` collects the variable positions the moves reach; a compound query can also be a
compound position, so `collectSub` collects every position: the pattern itself and, below the
arguments some move selects, their positions, each with the key patterns crossed to reach it
and its path (`Reached`). -/

mutual

/-- Every position of a pattern the moves reach, with the key patterns crossed to reach it and
its path. -/
def collectSub (moves : List (KeyedMove Sig)) :
    Sig.GTermPattern → List (Reached Sig Sig.GTermPattern)
  | .metaVar x => [⟨.metaVar x, [], []⟩]
  | .fresh n => [⟨.fresh n, [], []⟩]
  | .const c => [⟨.const c, [], []⟩]
  | .func g args => ⟨.func g args, [], []⟩ :: collectSubArgs moves g args.length args 0 args

/-- The argument walk: descend only into positions some move selects, prefixing that move's
keys (the parent's arguments at `keyIdxs`) and the move itself. -/
def collectSubArgs (moves : List (KeyedMove Sig)) (g : Sig.FunSym) (n : Nat)
    (all : List Sig.GTermPattern) :
    Nat → List Sig.GTermPattern → List (Reached Sig Sig.GTermPattern)
  | _, [] => []
  | i, a :: as =>
      (moves.zipIdx.filter (fun m => decide (m.1.head = g) && decide (m.1.arity = n)
          && decide (m.1.index = i))).flatMap
        (fun m => (collectSub moves a).map
          (fun q => ⟨q.1, m.1.keyIdxs.filterMap (fun j => all[j]?) ++ q.2, (m.2, i) :: q.path⟩))
      ++ collectSubArgs moves g n all (i + 1) as

end

/-! ## The cases -/

/-- Is the pattern a variable? -/
def isVarPos : Sig.GTermPattern → Bool
  | .metaVar _ => true
  | _ => false

mutual

/-- Bindings for the variables of `p`, read off the query `t` where the two have the same
shape: a variable of `p` is bound to the subterm of `t` at its place (its first occurrence
wins), and where the shapes differ — a variable of `t` facing structure of `p`, say — nothing
is bound.  Unlike matching it never fails; each binding is an equation the evaluations satisfy
whenever `p` and `t` evaluate alike (`alignBind_eval`). -/
def alignBind : Sig.GTermPattern → Sig.GTermPattern → Bindings Sig → Bindings Sig
  | .metaVar x, t, σ => if (σ.lookup x).isSome then σ else (x, t) :: σ
  | .fresh _, _, σ | .const _, _, σ => σ
  | .func f ps, .func g ts, σ =>
      if f = g ∧ ps.length = ts.length then alignBindList ps ts σ else σ
  | .func _ _, .metaVar _, σ | .func _ _, .fresh _, σ | .func _ _, .const _, σ => σ

/-- `alignBind`, argument by argument. -/
def alignBindList :
    List Sig.GTermPattern → List Sig.GTermPattern → Bindings Sig → Bindings Sig
  | p :: ps, t :: ts, σ => alignBindList ps ts (alignBind p t σ)
  | [], _, σ => σ
  | _ :: _, [], σ => σ

end

/-- The bindings linking a reached position `p` to the query `t`: `alignBind`'s, kept when they
mention only the query's variables (so they are context variables). -/
def positionBind (p t : Sig.GTermPattern) : Bindings Sig :=
  (alignBind p t []).filter fun b => b.2.metas.all (· ∈ t.metas)

/-- The substitution of a case: the output's variables the bindings bind take their bound
patterns, every other variable a fresh one above the ceiling. -/
def linkSubst (σ : Bindings Sig) (ceil : Nat) : TermMetaId → Sig.GTermPattern :=
  fun id => if (σ.lookup id).isSome then σ.toSubst id else .metaVar ⟨id.val + ceil⟩

/-- The equation of a case between a reached position `p`, under the case's substitution, and
the query `t`: none where they are the same pattern. -/
def positionEq (p t : Sig.GTermPattern) : List (Sig.GTermPattern × Sig.GTermPattern) :=
  if p = t then [] else [(p, t)]

/-- The case one reached position `q` of an output `op` contributes for the query `t`: none at a
variable (an atom) or at a position that clashes with `t`; otherwise the output and the keys,
linked to `t` through `positionBind`, the equation of the position and `t` (`positionEq`), the
derivation: the extraction along the position's path, with the registry's rules (`rules`,
`moveRules`), and the lift; and the extraction's steps (`pathSteps`). -/
def positionCase (rules : List Nat) (op t : Sig.GTermPattern) (ceil : Nat)
    (q : Reached Sig Sig.GTermPattern) : Option (FactSourceCase Sig) :=
  if isVarPos q.1 || q.1.clash t then none
  else
    some { description := "extracted from an output"
           ingredientFacts :=
             .Out (op.subst (linkSubst (positionBind q.1 t) ceil))
               :: q.2.map (fun k => .KU (k.subst (linkSubst (positionBind q.1 t) ceil)))
           equations := positionEq (q.1.subst (linkSubst (positionBind q.1 t) ceil)) t
           derivation := some (.extractLift (rulePath rules q.path))
           concluded := pathSteps (op.subst (linkSubst (positionBind q.1 t) ceil))
             (rulePath rules q.path) }

/-- **The extracted cases** of a compound query `t`: one per output position that could be
`t`. -/
def compoundKDCases (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (t : Sig.GTermPattern) (next : Supply) : List (FactSourceCase Sig) :=
  let rules := moveRules registry axioms
  registry.rules.flatMap fun lr =>
    lr.rule.conclusions.flatMap fun fp =>
      match fp with
      | .Out op =>
          (collectSub (keyedMovesOf (Sig := Sig) axioms) op).filterMap
            (positionCase rules op t next.term)
      | _ => []

/-- **The cases of `KU(f(args))`**: constructed from the arguments, by the step of `ku_f`
(`AttackerRules.kuApplyLawful`), or extracted. -/
def compoundKUCases (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (f : Sig.FunSym) (args : List Sig.GTermPattern) (next : Supply) :
    List (FactSourceCase Sig) :=
  { description := "construct", ingredientFacts := args.map GFactPattern.KU,
    derivation := some .construct, built := some ⟨AttackerRules.kuApplyLawful Sig f, args⟩ }
    :: compoundKDCases registry axioms (.func f args) next

/-- A variable position carries the atomicity flag; other positions pass. -/
def varAtomic (atomic : TermMetaId → Bool) : Sig.GTermPattern → Bool
  | .metaVar x => atomic x
  | _ => true

/-- Every variable position the full walk reaches in a registry output carries the atomicity
flag. -/
def subAtomicOK (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature))
    (atomic : GProtocolRule Sig → TermMetaId → Bool) : Bool :=
  registry.rules.all fun lr =>
    lr.rule.conclusions.all fun fp =>
      match fp with
      | .Out op =>
          (collectSub (keyedMovesOf (Sig := Sig) axioms) op).all fun q =>
            varAtomic (atomic lr.rule) q.1
      | _ => true

/-! ## The refinement, under the pattern-local gate -/

/-- The pattern `f(?0, …, ?n-1)` of a symbol of arity `n`. -/
def symbolPattern (f : Sig.FunSym) : Sig.GTermPattern :=
  .func f ((List.range (Sig.funArity f)).map fun i => .metaVar ⟨i⟩)

end Tamalean.Core.DerivedSources.Keyed
