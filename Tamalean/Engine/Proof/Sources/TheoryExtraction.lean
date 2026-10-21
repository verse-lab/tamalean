import Tamalean.Engine.Proof.Sources.KeyedExtraction
import Tamalean.Engine.Proof.Constraints.OpenEquality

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

end Tamalean.Core.TheoryExtraction
