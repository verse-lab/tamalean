module

public import Tamalean.Engine.Search.Driver

/-!
# Tamarin's smart ranking, as a heuristic

Tamarin's default heuristic (`--heuristic=s`, `SmartRanking False`; `smartRanking` in
`Theory/Constraint/Solver/ProofMethod.hs`) orders the open goals of a constraint system by four
stable sorts, the last one deciding first:
1. by age, the oldest goal first (`goalNrRanking`);
2. by class, the first that holds (`sortDecisionTree solveFirst`): chain goals; disjunctions;
   goals on a fact named `F_…`; premises of protocol facts that are no loop breakers; actions but
   `KU`; the other premises (`KD`, loop breakers); the `KU` of a private function; the `KU` of a
   fresh value; splits of at most three cases; the `KU` of a symbol whose precomputed source has
   one case; the `KU` of a signature; the `KU` of `exp(_, mult(…))`; every other goal but a
   larger split; the larger splits;
3. goals on a fact named `L_…` last (`notSolveLast`);
4. by usefulness (`sortOnUsefulness`): useful goals; then loop breakers and the `KU` of a term with
   no fresh value (probably constructible); then the `KU` of a term with public names only, or
   one that a pair or an inverse in a sent message holds (currently deducible).

`Heuristic.tamarinSmart` gives a move the key (usefulness, last, class, age) of the goal it
answers.  A move with no goal in Tamarin (a conjunction, an existential, an instance, a fresh
premise) is simplification there, and comes first.  Where a candidate lacks what Tamarin reads,
the key approximates it:
* every protocol premise counts as useful: the candidates do not say which are loop breakers;
* a split's size is its cases after the checker prunes the closed ones;
* a `KU` of an application with one case stands for a one-case source;
* no function is private (the frontend has no private functions), and a fact is first or last by
  its name only (the frontend drops the annotations `[+]` and `[-]`);
* a message counts as sent wherever its step is: Tamarin also asks that it not be after the goal;
* a goal with no step (a disjunction, a split) has the leaf's next slot as its age.

The search ranks only the moves of one tier, and puts first those that close the leaf at once
(`Search.orderMoves`); Tamarin ranks every open goal and looks ahead at none.
-/

@[expose] public section

namespace Tamalean.Core.Refutation

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

namespace TamarinRanking

/-- The term of the `KU` goal the move `r` answers at `ctx`: the `KU` whose origin it finds, or
the term of a `KU` or an `In` premise it solves (Tamarin turns either into a `KU` goal at once,
`exploitPrems`). -/
def kuTerm? (ctx : Ctx Sig) : Reduction Sig → Option Sig.GTermPattern
  | .solveAction _ (.KU p) => some p
  | .solvePremise t l =>
      let F? : Option (GFactPattern Sig) :=
        (nodesAt ctx t).findSome? fun (n : Checker.Node Sig) => n.premise? l
      match F? with
      | some (.KU p) | some (.In p) => some p
      | _ => none
  | _ => none

/-- Every leaf of `p` (a name or a metavariable) satisfies `leaf`. -/
def allLeaves (leaf : Sig.GTermPattern → Bool) : Sig.GTermPattern → Bool
  | .func _ args => args.attach.all fun ⟨a, _⟩ => allLeaves leaf a
  | p => leaf p

/-- The terms the attacker reads off `t` by unpairing and inverting (Tamarin's
`toplevelTerms`). -/
def topParts : Sig.GTermPattern → List Sig.GTermPattern
  | .func f args =>
      if Sig.funName f == "pair" || Sig.funName f == "inv" then
        .func f args :: args.attach.flatMap fun ⟨a, _⟩ => topParts a
      else [.func f args]
  | t => [t]

/-- `φ` has a guard on `KU`, roughly: a negated `KU` atom (`hasKUGuards`). -/
def guardsKU : NNFFormula Sig → Bool
  | .atom false (.action (.KU _) _) => true
  | .and a b | .or a b => guardsKU a || guardsKU b
  | .allM _ _ a | .exM _ _ a | .allT _ a | .exT _ a => guardsKU a
  | _ => false

/-- **The class of the goal a candidate answers** in Tamarin's decision tree (`solveFirst`),
`0` for a move Tamarin's simplifier takes; `ku` is the term of its `KU` goal, if it answers one,
and `fresh` tells a fresh value. -/
def goalClass (fresh : Sig.GTermPattern → Bool) (ku : Option Sig.GTermPattern)
    (c : Candidate Sig) : Nat :=
  match ku with
  | some p =>
      if fresh p then 8
      else match p with
        | .func f args =>
            if c.cases == 1 then 10
            else if Sig.funName f == "sign" then 11
            else match args with
              | [_, .func g _] => if Sig.funName f == "exp" && Sig.funName g == "mult" then 12 else 13
              | _ => 13
        | _ => 13
  | none => match c.view with
    | .chain | .premise "Out" .. => 1
    | .disjunction => match c.move with
      | .decomposeFormula (.or ..) => 2
      | _ => 0
    | .premise f .. =>
        if f.startsWith "F_" then 3 else if f == "Fr" then 0 else if f == "AuthOut" then 6 else 4
    | .action f _ => if f.startsWith "F_" then 3 else 5
    | .kd _ => 6
    | .split => if c.cases ≤ 3 then 9 else 14
    | _ => 0

/-- `1` for a goal on a fact named `L_…`, which Tamarin solves last. -/
def solveLast : GoalView → Nat
  | .premise f .. | .action f _ => if f.startsWith "L_" then 1 else 0
  | _ => 0

end TamarinRanking

open TamarinRanking in
/-- **Tamarin's smart ranking** (`--heuristic=s`, its default), as the candidates allow: each move
keyed by the usefulness, the last-ness, the class and the age of the goal it answers. -/
def Heuristic.tamarinSmart (registry : GRuleRegistry Sig) : Heuristic Sig :=
  { name := "Tamarin's smart ranking"
    keys := some fun info cs =>
      let rc := readCtx info.ctx
      let defs := ctxDefs registry.theory rc
      let n := defs.length + 1
      let res := resolveN defs n
      let metas := freshMetasR defs n rc
      let fresh := fun (p : Sig.GTermPattern) => match p with
        | .fresh _ => true
        | .metaVar m => metas.contains m
        | _ => false
      let pub := fun (p : Sig.GTermPattern) => match p with
        | .fresh _ | .metaVar _ => false
        | _ => true
      let kuGuards := rc.any fun c => match c with
        | .formula φ => guardsKU φ
        | _ => false
      let sent := rc.flatMap fun c => match c with
        | .node _ nd => nd.conclusions.flatMap fun F => match F with
          | .Out t | .KD t => topParts (res t)
          | _ => []
        | _ => []
      cs.map fun (c : Candidate Sig) =>
        let ku := (kuTerm? info.ctx c.move).map res
        let useful : Nat := match ku with
          | some p =>
              if kuGuards then 0
              else if allLeaves pub p || sent.contains p then 2
              else if allLeaves (!fresh ·) p then 1
              else 0
          | none => 0
        [-(useful : Int), -(solveLast c.view : Int), -(goalClass fresh ku c : Int),
          -(c.age : Int)] }

end Tamalean.Core.Refutation
