import Tamalean.Engine.Proof.Sources.KeyedExtraction
import Tamalean.Engine.Proof.Constraints.OpenEquality
import Tamalean.Engine.Proof.Sources.GraphSources
import Tamalean.Engine.Proof.Checker.Exploit

/-!
# Extraction through a symbol of the equational theory

In a model with an equational builtin the attacker takes a message apart with the theory's
deconstruction rules too (`AttackerRules.kdTheoryRule`).  From

    rule R: [ Fr(~s), Fr(~t), Fr(~m) ] --[ Secret(~s) ]-> [ Out(<~s, ~t> ⊕ ~m), Out(~m) ]

he receives `<~s, ~t> ⊕ ~m`, cancels `~m` with `d_xor_0`, `[KD x, KU y] --> [KD x ⊕ y]`, and
projects `~s`.  This file writes that down as source cases of `KU(~s)` that record their
derivation (`DerivationShape.extractLiftModulo`), so that a trace can be built from a leaf they
solved (`SolvedForm.build`).

**The moves.**  The walk of an output's pattern takes the destructors' moves (`KeyedMove`, from
the equations, as the derived sources do) and the moves through a symbol of the theory
(`TheoryMove`).  A move through a theory symbol is data of the theory: which of the theory's
deconstruction rules it is a step of, and what cancels the other arguments.  For xor that is the
sibling itself (`Tamalean.Theories.Xor.cancelMoves`).

**The cases** (`ownOutputCases`) are read off the context.  A name `t` that an honest step took
from `Fr` (`honestFreshSlotRule?`) is in the outputs of that step, which the context records
(`conclusionAt`).  For every output and every place of `t` in it that the moves reach, the case
is the output and `KU` of every key crossed, with the path as its derivation.  Its patterns are
the context's own, with the sorts the context gives them: the equation the chase of the output
leaves is then one between fresh names, which the search splits.

**They do not cover.**  The attacker can also cancel `~m` without ever knowing it: from
`KU(<~s, ~t> ⊕ ~m)` and `KD(~m)`, with `d_xor_1`.  And a name can leave through another step's
output.  So these cases are put in front of a covering source's own
(`SourceRefinement.withCases`), which keeps its certificate: a proof still refutes the covering
cases, and a trace is built from a leaf that one of these solved.

**As cases of a graph source** (`ownOutputGraphCases`), the derivation is steps: the step that
took the name, the receipt of its output, and the chain from the receipt to the `coerce` that
logs `KU(~s)`, which the search unfolds along the deconstruction rules.  They go in front of a
covering graph source's own (`GraphSource.withCases`), which keeps its certificate the same way.
-/

namespace Tamalean.Core.TheoryExtraction

open Tamalean.Core Tamalean.Core.DerivedSources.Keyed Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **A move through a symbol of the equational theory**: from `KD` of an application of `head`
to `arity` arguments to `KD` of its argument `index`, by one step of `rule`, a deconstruction
rule of the theory (`AttackerRules.kdTheoryRule`).  The rule's `KD` premise is the application,
and its `KU` premises are `keys`: patterns over `?0, …, ?(arity - 1)`, the arguments, for what
cancels the other arguments.  Nothing checks a move: a derivation that takes it is checked at
the instance (`Derivation.moduloD?`). -/
structure TheoryMove (Sig : GProtocolSignature) where
  head : Sig.FunSym
  arity : Nat
  index : Nat
  rule : GProtocolRule Sig
  keys : List Sig.GTermPattern

/-- **A move crossed on the way to a position**: its rule in the registry, the argument it
selects, and, for a move through a symbol of the theory, the keys it names: their indices among
the keys crossed to reach the position. -/
structure Crossed where
  rule : Nat
  arg : Nat
  keys : Option (List Nat)

/-- **A place of a pattern the walk reaches**: the key patterns crossed to reach it, outermost
first, and the moves crossed. -/
structure Place (Sig : GProtocolSignature) where
  keys : List Sig.GTermPattern
  path : List Crossed

section Walk

variable (dmoves : List (KeyedMove Sig × Nat)) (tmoves : List (TheoryMove Sig × Nat))
  (t : Sig.GTermPattern)

mutual

/-- **The places of `t` in a pattern that the moves reach**, `n` keys having been crossed above:
the destructors' moves (`dmoves`, each with its rule in the registry), whose keys are arguments
of the application they cross, and the moves through a symbol of the theory (`tmoves`), whose
keys are their patterns at the application's arguments. -/
def places : Nat → Sig.GTermPattern → List (Place Sig)
  | _, .metaVar x => if GTermPattern.metaVar x = t then [⟨[], []⟩] else []
  | _, .fresh n => if GTermPattern.fresh n = t then [⟨[], []⟩] else []
  | _, .const c => if GTermPattern.const c = t then [⟨[], []⟩] else []
  | n, .func g args =>
      if GTermPattern.func g args = t then [⟨[], []⟩]
      else placesArgs g args.length args n 0 args

/-- The argument walk: below the arguments some move selects, with that move's keys and the move
in front. -/
def placesArgs (g : Sig.FunSym) (k : Nat) (all : List Sig.GTermPattern) :
    Nat → Nat → List Sig.GTermPattern → List (Place Sig)
  | _, _, [] => []
  | n, i, a :: as =>
      ((dmoves.filter fun m => decide (m.1.head = g) && decide (m.1.arity = k)
          && decide (m.1.index = i)).flatMap fun m =>
        let keys := m.1.keyIdxs.filterMap fun j => all[j]?
        (places (n + keys.length) a).map fun q => ⟨keys ++ q.keys, ⟨m.2, i, none⟩ :: q.path⟩)
      ++ ((tmoves.filter fun m => decide (m.1.head = g) && decide (m.1.arity = k)
          && decide (m.1.index = i)).flatMap fun m =>
        let keys := m.1.keys.map (·.subst fun x => all.getD x.val (.metaVar x))
        (places (n + keys.length) a).map fun q =>
          ⟨keys ++ q.keys, ⟨m.2, i, some (List.range' n keys.length)⟩ :: q.path⟩)
      ++ placesArgs g k all n (i + 1) as

end

end Walk

/-- The derivation of a place: the extraction along its path and the lift.  A path that crosses
no symbol of the theory is one of `DerivationShape.extractLift`. -/
def shapeOf (path : List Crossed) : DerivationShape :=
  if path.all (·.keys.isNone) then .extractLift (path.map fun c => (c.rule, c.arg))
  else .extractLiftModulo (path.map fun c => (c.rule, c.keys.getD []))

/-- **The cases of `KU(t)` extracted from the outputs of the step that took `Fr t`**, as the
context records that step: for every `Out o` it concluded and every place of `t` in `o` that the
moves reach, the output and `KU` of every key crossed, with the derivation along the path
(`shapeOf`).  None when the context pins `t` to no honest step.

The context may record the step more than once, under the names of several instances it has
identified since.  So the patterns are read after the context's definitions (`ctxDefs`): the
step's outputs are those recorded at every slot that takes `Fr` of the name `t` resolves to.

The cases do not cover `KU(t)`: see the module's introduction. -/
def ownOutputCases (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (moves : List (TheoryMove Sig))
    (t : Sig.GTermPattern) (ctx : Ctx Sig) : List (FactSourceCase Sig) :=
  match honestFreshSlotRule? t ctx with
  | none => []
  | some (_, R) =>
      let defs := ctxDefs registry.theory ctx
      let res := resolveN defs (defs.length + 1)
      let name := res t
      let slots := ctx.filterMap fun c => match c with
        | .frPremise t' s => if res t' = name then some s else none
        | _ => none
      let outputs := (ctx.filterMap fun c => match c with
        | .conclusionAt (.Out o) s => if slots.contains s then some (res o) else none
        | _ => none).eraseDups
      let dmoves := (keyedMovesOf (Sig := Sig) axioms).zip (moveRules registry axioms)
      let tmoves := moves.filterMap fun m =>
        (registry.rules.findIdx? fun r => decide (r.rule = m.rule)).map (m, ·)
      outputs.flatMap fun o =>
        (places dmoves tmoves name 0 o).map fun q =>
          { description := s!"extracted from the output of {R.rule.name}"
            ingredientFacts := .Out o :: q.keys.map .KU
            derivation := some (shapeOf q.path) }

/-- `ownOutputCases` for the query a schema of pattern `KU(?0)` resolves with the matcher
substitution `σ` (`Exposure.kuSources`): what `SourceRefinement.withCases` takes. -/
def ownOutputCasesKU (registry : GRuleRegistry Sig)
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (moves : List (TheoryMove Sig))
    (σ : Bindings Sig) (ctx : Ctx Sig) : List (FactSourceCase Sig) :=
  ownOutputCases registry axioms moves
    ((GTermPattern.metaVar ⟨0⟩ : Sig.GTermPattern).subst σ.toSubst) ctx

/-! ## As cases of a graph source

The same cases as parts of a constraint graph, for a graph source of `KU(?0)` logged at `#0`
(`GraphSource.withCases`): the derivation as steps.  The step of the name's rule `R` is a node of
its own at `#1`, the name `?0` at the parameter of `R`'s `Fr` premise that the context's step
took it with, every other parameter new; the search identifies it with the context's step, which
takes the same name (`freshUnique`, then `nodeEq`).  Its output is received at `#2` (a node of
`irecv`, with the edge from the output), and the chain from the receipt's `KD` to the `KD`
premise of a `coerce` at `#0`, which the search unfolds along the moves, the theory's
deconstruction rules included (`chainStep`), is the extraction. -/

/-- **The extraction of `KU(?0)` from the outputs of the step that took `Fr` of the use's term
`t`**, as cases of a graph source: for every output `Out p` of that step's rule through which the
moves reach the name (`places`), the `coerce` at `#0`, the rule's node at `#1` (its premises
exploited from `#3`), the receipt at `#2` with the edge from the output, and the chain from the
receipt to the `coerce`.  None where the context's source view pins `t` to no honest step, or the
step's node has `t` at no `Fr` premise.  They do not cover (see the module's introduction). -/
def ownOutputGraphCases (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (moves : List (TheoryMove Sig))
    (t : Sig.GTermPattern) (ctx : Ctx Sig) : List (Ctx Sig) :=
  match honestFreshSlotRule? t ctx.sourceView with
  | none => []
  | some (s, R) =>
    match (nodesAt ctx s).head? with
    | none => []
    | some n =>
      match R.rule.premises.findSome? (fun F => match F with
          | .Fr (.metaVar x) => if n.σ x = t then some x else none
          | _ => none) with
      | none => []
      | some x =>
        let σ : TermMetaId → Sig.GTermPattern :=
          fun y => if y = x then .metaVar ⟨0⟩ else .metaVar ⟨1 + y.val⟩
        let dmoves := (keyedMovesOf (Sig := Sig) axioms).zip (moveRules registry axioms)
        let tmoves := moves.filterMap fun m =>
          (registry.rules.findIdx? fun r => decide (r.rule = m.rule)).map (m, ·)
        R.rule.conclusions.zipIdx.filterMap fun (F, k) => match F with
          | .Out p =>
              if (places dmoves tmoves (.metaVar x) 0 p).isEmpty then none
              else
                let lift := Node.ofSubst (AttackerRules.coerce Sig) fun _ => .metaVar ⟨0⟩
                let o := p.subst σ
                some (nodeBody lift ⟨0⟩ ++ withExploit registry (nodeBody (Node.ofSubst R σ) ⟨1⟩) 3 ++
                  nodeBody (Node.ofSubst (AttackerRules.irecv Sig) fun _ => o) ⟨2⟩ ++
                  [.conclusionAt (.KD o) ⟨2⟩, .edge ⟨1⟩ k ⟨2⟩ 0, .chain ⟨2⟩ 0 ⟨0⟩ 0])
          | _ => none

/-- `ownOutputGraphCases` at the use's term for `?0`: what `GraphSource.withCases` takes for a
graph source of `KU(?0)` (`Exposure.graphSource`). -/
def ownOutputGraphCasesKU (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (axioms : List (GLawfulRewriteRule Sig.toGTermSignature)) (moves : List (TheoryMove Sig))
    (u : EntryUse Sig) (ctx : Ctx Sig) : List (Ctx Sig) :=
  ownOutputGraphCases registry axioms moves (u.termOf ⟨0⟩) ctx

end Tamalean.Core.TheoryExtraction
