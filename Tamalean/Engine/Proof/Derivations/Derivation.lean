import Tamalean.Engine.Normalized.Witness
import Tamalean.Engine.Search.Knowledge
import Tamalean.Engine.Proof.Checker.RedundancyChecker
import Tamalean.Engine.Proof.Checker.RedundancyPairing
import Tamalean.Engine.Theory.DestructorMatch
import Tamalean.Engine.Theory.FreshSubst

/-!
# Running a recorded derivation on an instance

A source case names the derivation it stands for (`FactSourceCase.derivation`, a
`DerivationShape`): how the attacker gets the queried fact from the case's ingredient facts.
`DerivationShape.steps` runs a shape **on an instance**: the queried fact and the ingredient
facts, ground, and what the attacker knows there (`Knowledge`).  It returns the attacker's steps
as witness steps (`Witness.StepD`), which the witness check replays.

The derivation is computed from the instance and not stored in the case, because the same case
stands for different steps at different instances, and which of them is redundant depends on the
instance.  This shows in **the lift** from `KD t` to `KU t` (`liftKU`, `Knowledge.lean`):

* a term without a fresh name is built from public names, with `pub` and the construction
  rules (`publicKU`), and its `KD` is not used: Tamarin rejects a `KD` of such a term
  (`RedundancyFresh.lean`);
* an application of a transparent head (a pair) is taken apart and rebuilt, each component
  projected and lifted in turn, or built from public names if it has no fresh name: Tamarin's
  normal form has no `coerce` of a pair (`RedundancyPairing.lean`);
* anything else, a ciphertext or a fresh name, is coerced.

**What the attacker knows** makes one derivation continue another.  A `KU` or a `KD` the steps so
far concluded is not concluded again, since two steps concluding one attacker fact are redundant
(the merges, `CriteriaData.kuUnique` and `kdUnique`): an extraction resumes at the deepest
position of its path whose `KD` is known, and a construction skips the parts whose `KU` is
known.  Where the criteria order deconstruction before construction (`CriteriaData.kdBeforeKu`),
an extraction that would conclude `KD u` for a `u` whose `KU` is known has no non-redundant
derivation of this shape: the result is `none`.

**Fresh names.**  The lift never concludes `KD` of a term without a fresh name: building such a
term from public names is a derivation under every criterion.  An extraction to `KD t` does, when
`t` has no fresh name, and where the criteria include the fresh-names criterion
(`CriteriaData.freshNames`) no trace they keep has that step.  There the extraction becomes the
construction of `KU t` from public names: `KD t` is not derived, and whatever would lift it finds
its `KU` known.

`steps` checks what it emits at the instance: the rule a path names must take `KD` of the
current term to `KD` of the argument it selects, with its other premises among the ingredient
facts.  So a result `some steps` never depends on the path being the right one, and a registry
without the rule a shape needs (`coerce`, `pub`, `irecv`, a construction or a projection rule)
gives `none`.

**Modulo the equations.**  In a model with an equational builtin a path may cross a symbol of
the theory: the attacker receives `<~s, ~t> ⊕ ~m`, cancels `~m`, which he knows, and projects.
The cancellation is a step of the theory's deconstruction rule (`AttackerRules.kdTheoryRule`:
`d_xor_0` is `[KD x, KU y] --> [KD x ⊕ y]`), with the current term for `x` and a key for `y`.
The term it reaches is no argument of the current term: it is what the rule concludes at the
instance, after normalization.  The shapes `extractModulo` and `extractLiftModulo` have such
paths (`moduloD?`): a step names its rule and the keys that are its `KU` premises.  Everything
else is as for `extract` and `extractLift`: the receipt, the resumption at a known `KD`, the
lift.

This file is data: the steps, for the search and the tactics.  That the steps run and meet the
criteria on single steps is the cases' certificate, in the proof library.
-/

namespace Tamalean.Core

open Tamalean.Core.Witness Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

namespace Derivation

/-- One piece after another. -/
def Piece.andThen (p : Option (Piece Sig)) (next : Knowledge Sig → Option (Piece Sig)) :
    Option (Piece Sig) :=
  match p with
  | some (s₁, K₁) =>
      match next K₁ with
      | some (s₂, K₂) => some (s₁ ++ s₂, K₂)
      | none => none
  | none => none

/-! ## The steps, one rule each

Each is the witness step of one attacker rule, found in the registry.  The steps the lift
takes (`coerceD?`, `pubD?`, `kuD?`, `projD?`) are in `Knowledge.lean`. -/

section Steps

variable (registry : GRuleRegistry Sig)

/-- `irecv o`: from `Out o` to `KD o`. -/
def irecvD? (o : Sig.GTerm) : Option (StepD Sig) :=
  (registry.rules.findIdx? fun r => decide (r = AttackerRules.irecv Sig)).map (⟨·, [o]⟩)

/-- The term of a `KD` fact pattern. -/
def kdPat? : GFactPattern Sig → Option Sig.GTermPattern
  | .KD p => some p
  | _ => none

/-- The values of the parameters `⟨0⟩, ⟨1⟩, …` under a matcher's bindings. -/
def valsOf (σ : DBind Sig.toGTermSignature) : List Sig.GTerm :=
  (List.range (σ.foldl (fun n b => max n (b.1.val + 1)) 0)).map fun k => σ.toVal ⟨k⟩

/-- **One deconstruction step of a path**: rule `r` of the registry, taking `KD cur` to `KD` of
argument `i` of `cur`, which is returned with the step.  The rule's one `KD` premise is matched
against `cur`; the step is checked at this instance: the rule logs nothing, its side conditions
hold, it concludes `KD` of the argument and nothing else, and its other premises are among
`avail`. -/
def deconD? (avail : List (GFact Sig)) (r i : Nat) (cur : Sig.GTerm) :
    Option (StepD Sig × Sig.GTerm) :=
  match registry.rules[r]?, cur with
  | some rule, .func _ args =>
      match rule.rule.premises.filterMap kdPat?, args[i]? with
      | [carrier], some next =>
          match dmatch carrier cur [] with
          | some σ =>
              let st : StepD Sig := ⟨r, valsOf σ⟩
              if rule.rule.actions.isEmpty
                  && rule.rule.sideConditions.all (condB registry.theory st.valuation)
                  && decide (conclusionsOf registry.theory rule st.valuation = [.KD next])
                  && (premisesOf registry.theory rule st.valuation).all
                    (fun P => decide (P = .KD cur) || avail.contains P)
              then some (st, next) else none
          | none => none
      | _, _ => none
  | _, _ => none

/-- The term of a `KU` fact pattern. -/
def kuPat? : GFactPattern Sig → Option Sig.GTermPattern
  | .KU p => some p
  | _ => none

/-- The term of a `KU` fact. -/
def kuTerm? : GFact Sig → Option Sig.GTerm
  | .KU t => some t
  | _ => none

/-- **One deconstruction step of a path modulo the equations**: rule `r` of the registry, from
`KD cur`, with the facts of `avail` at `keys` as its `KU` premises, in the rule's order.  The
rule's one `KD` premise is matched against `cur`, and its `KU` premises against the keys: that
is the instance, and the term it concludes `KD` of is returned with the step.  For
`d_xor_0`, `[KD x, KU y] --> [KD x ⊕ y]`, it is `cur ⊕ key`, normalized: `cur` without the
summands of `key`.  The step is checked at this instance as `deconD?` checks its own: every key
is a `KU` of `avail`, the rule logs nothing, its side conditions hold, it concludes that `KD`
and nothing else, and its other premises are among `avail`. -/
def moduloD? (avail : List (GFact Sig)) (r : Nat) (keys : List Nat) (cur : Sig.GTerm) :
    Option (StepD Sig × Sig.GTerm) :=
  match registry.rules[r]? with
  | some rule =>
      match rule.rule.premises.filterMap kdPat? with
      | [carrier] =>
          let named := keys.filterMap fun k => avail[k]?.bind kuTerm?
          let bound := ((rule.rule.premises.filterMap kuPat?).zip named).foldl
            (fun σ? pk => σ?.bind (dmatch pk.1 pk.2)) (dmatch carrier cur [])
          match bound with
          | some σ =>
              let st : StepD Sig := ⟨r, valsOf σ⟩
              match conclusionsOf registry.theory rule st.valuation with
              | [.KD next] =>
                  if named.length == keys.length
                      && rule.rule.actions.isEmpty
                      && rule.rule.sideConditions.all (condB registry.theory st.valuation)
                      && (premisesOf registry.theory rule st.valuation).all
                        (fun P => decide (P = .KD cur) || avail.contains P)
                  then some (st, next) else none
              | _ => none
          | none => none
      | _ => none
  | none => none

end Steps

/-! ## The extraction -/

section Extract

variable (registry : GRuleRegistry Sig)

/-- The deconstruction steps of a path from `cur`, each with the term it concludes `KD` of. -/
def chain? (avail : List (GFact Sig)) :
    Sig.GTerm → List (Nat × Nat) → Option (List (StepD Sig × Sig.GTerm))
  | _, [] => some []
  | cur, (r, i) :: rest =>
      match deconD? registry avail r i cur with
      | some (st, next) => (chain? avail next rest).map ((st, next) :: ·)
      | none => none

/-- The steps that remain after the deepest position whose `KD` is known. -/
def resume (K : Knowledge Sig) : List (StepD Sig × Sig.GTerm) → List (StepD Sig × Sig.GTerm)
  | [] => []
  | x :: xs =>
      if xs.any (fun y => K.kd.contains y.2) then resume K xs
      else if K.kd.contains x.2 then xs else x :: xs

/-- Emit the steps.  Where deconstruction comes before construction (`ordered`), a step that
would conclude `KD u` for a `u` whose `KU` is known is not emitted: there is no derivation. -/
def emit (ordered : Bool) : List (StepD Sig × Sig.GTerm) → Knowledge Sig → Option (Piece Sig)
  | [], K => some ([], K)
  | (st, u) :: rest, K =>
      if ordered && K.ku.contains u then none
      else
        match emit ordered rest (K.addKD u) with
        | some (steps, K') => some (st :: steps, K')
        | none => none

/-- **The extraction**: from `Out o` to `KD` of the position `path` reaches, which must be
`target`: `irecv`, then the path's deconstruction steps, from the deepest position whose `KD`
is known. -/
def extractKD (ordered : Bool) (avail : List (GFact Sig)) (o : Sig.GTerm)
    (path : List (Nat × Nat)) (target : Sig.GTerm) (K : Knowledge Sig) : Option (Piece Sig) :=
  match irecvD? registry o, chain? registry avail o path with
  | some st, some steps =>
      let all := (st, o) :: steps
      if (all.getLast?.map (·.2)) = some target then emit ordered (resume K all) K else none
  | _, _ => none

/-- The deconstruction steps of a path modulo the equations from `cur` (`moduloD?`), each with
the term it concludes `KD` of. -/
def chainModulo? (avail : List (GFact Sig)) :
    Sig.GTerm → List (Nat × List Nat) → Option (List (StepD Sig × Sig.GTerm))
  | _, [] => some []
  | cur, (r, keys) :: rest =>
      match moduloD? registry avail r keys cur with
      | some (st, next) => (chainModulo? avail next rest).map ((st, next) :: ·)
      | none => none

/-- **The extraction modulo the equations**: `extractKD` along a path that may cross a symbol
of the theory (`chainModulo?`). -/
def extractKDModulo (ordered : Bool) (avail : List (GFact Sig)) (o : Sig.GTerm)
    (path : List (Nat × List Nat)) (target : Sig.GTerm) (K : Knowledge Sig) :
    Option (Piece Sig) :=
  match irecvD? registry o, chainModulo? registry avail o path with
  | some st, some steps =>
      let all := (st, o) :: steps
      if (all.getLast?.map (·.2)) = some target then emit ordered (resume K all) K else none
  | _, _ => none

end Extract

end Derivation

open Derivation in
/-- **A derivation run on an instance**, with what the attacker knows after it: the queried fact
and the ingredient facts, ground, and what the attacker knows before.  `none`: the facts do not
have the shape's form, the registry lacks a rule the shape needs, a step the path names is not
the deconstruction it stands for at this instance, or there is no non-redundant derivation of
this shape.  An extraction to `KD` of a term without a fresh name, under the fresh-names
criterion, gives the construction of its `KU` instead.  The shapes modulo the equations differ
from `extract` and `extractLift` in the steps of their paths alone (`extractKDModulo`). -/
def DerivationShape.run (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (known : Knowledge Sig) :
    DerivationShape → GFact Sig → List (GFact Sig) → Option (Piece Sig)
  | .construct, .KU (.func f args), ingredients =>
      if known.ku.contains (.func f args) then some ([], known)
      else if ingredients = args.map GFact.KU then
        (kuD? registry f args).map fun st => ([st], known.addKU (.func f args))
      else none
  | .lift, .KU t, .KD t' :: _ =>
      if t' = t then liftKU registry D.transparent t known else none
  | .extract path, .KD t, .Out o :: keys =>
      -- no `KD` of a term without a fresh name: its `KU`, from public names
      if D.freshNames && t.freshFree then publicKU registry t known
      else extractKD registry D.kdBeforeKu keys o path t known
  | .extractLift path, .KU t, .Out o :: keys =>
      if known.ku.contains t then some ([], known)
      else if t.freshFree then publicKU registry t known
      else
        Piece.andThen (extractKD registry D.kdBeforeKu keys o path t known)
          (liftKU registry D.transparent t)
  | .extractModulo path, .KD t, .Out o :: keys =>
      if D.freshNames && t.freshFree then publicKU registry t known
      else extractKDModulo registry D.kdBeforeKu keys o path t known
  | .extractLiftModulo path, .KU t, .Out o :: keys =>
      if known.ku.contains t then some ([], known)
      else if t.freshFree then publicKU registry t known
      else
        Piece.andThen (extractKDModulo registry D.kdBeforeKu keys o path t known)
          (liftKU registry D.transparent t)
  | _, _, _ => none

/-- **The steps of a case's derivation at an instance**: the queried fact and the ingredient
facts, ground, and what the attacker knows there.  `none`: no non-redundant derivation of this
shape (`DerivationShape.run`). -/
def DerivationShape.steps (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (known : Knowledge Sig) (d : DerivationShape) (fact : GFact Sig)
    (ingredients : List (GFact Sig)) : Option (List (StepD Sig)) :=
  (d.run registry D known fact ingredients).map (·.1)

/-- The steps of a case's derivation of the queried fact `F` at the instance `tv`; `none` also
for a case that records no derivation. -/
def FactSourceCase.stepsAt (registry : GRuleRegistry Sig) (D : CriteriaData Sig)
    (known : Knowledge Sig) (F : GFactPattern Sig) (c : FactSourceCase Sig)
    (tv : Sig.TermValuation) : Option (List (StepD Sig)) :=
  c.derivation.bind fun d =>
    d.steps registry D known (F.evalT registry.theory tv)
      (c.ingredientFacts.map (·.evalT registry.theory tv))

end Tamalean.Core
