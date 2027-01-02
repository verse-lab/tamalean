module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Multiset
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Multiset
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The union deconstruction gap, closed: Tamarin's attack on `secret_s`, kernel-checked

`spthy/union_gap.spthy`, read as written:

    theory UnionGap
    begin
    builtins: multiset
    rule R:
      [ Fr(~s) ]
    --[ Secret(~s) ]->
      [ Out(~s ++ 'a') ]
    lemma secret_s:
      "All s #i. Secret(s)@i ==> not (Ex #j. K(s)@j)"
    end

Tamarin 1.10 **falsifies** `secret_s` (`falsified - found trace (3 steps)`): the attacker
receives `~s ++ 'a'` and takes `~s` out of the union.

Taking it out is a rule of its own.  The message theory Tamarin shows for this file has, for
the union,

    rule (modulo AC) c_union:
       [ !KU( x ), !KU( y ) ] --[ !KU( (x++y) ) ]-> [ !KU( (x++y) ) ]
    rule (modulo AC) d_union:
       [ !KD( (x++y) ) ] --> [ !KD( x ) ]

(`multisetIntruderRules`, `lib/theory/src/Theory/Tools/IntruderRules.hs`).  Without `d_union`
the attacker only builds unions (`ku_mun`), so `KD(~s)` is underivable from `KD(~s ++ 'a')`: the
attack below is no trace, and `secret_s` is true (`UnionGapBefore` proves it over the model's
rules without `d_union`), a lemma Tamarin refutes.  The default attacker of a multiset model has
both rules, and no other rule at the union: `c_union` is the union's construction rule `ku_mun`,
and `d_union` is `AttackerRules.kdUnionRule` at `mun`, named `d_mun`.  `secret_s_attack` checks
the attack as a 6-step witness (`witness`):

    fr ~s, R,
    irecv (~s ++ 'a'),
    d_mun : [KD(~s ++ 'a')] --> [KD(~s)]
    coerce ~s, isend ~s   -- K(~s)

What is checked here:

* the attacker's rules of the generated registry against Tamarin's message theory, rule for
  rule, as a pinned listing;
* that the one rule takes every non-empty proper sub-multiset out of a union, as Tamarin's rule
  does modulo AC: the six of a three-element union, by evaluation, and the general statement
  (`Tamalean.Metatheory.Theories.Multiset.kdUnionStep_submultiset`) at this model's equations;
* the attack, by hand and by `certify`, whose chain step at the union takes one element out, as
  Tamarin's does;
* what a multiset model declares besides: its redundancy criteria, pairing, the merges and union
  elements, and the checker's evidence for them (with a ground equation too), and its registry
  has the shape the producer classifications and the induction over attacker knowledge are
  stated for;
* the exposure analysis, which follows the union deconstruction with the model's union symbol
  and names `R`'s output as the place where `~s` reaches the attacker, and rejects the model
  without it; its sources are the model's default sources, which the frontend registers, with a
  ground equation too;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Attacker

tamarin_theory_file "../Spthy/spthy/union_gap.spthy"

namespace UnionGap

open Tamalean.Metatheory Tamalean.Engine Tamalean.Engine.Refutation.Interactive

/-! ## The attacker's rules -/

/-- The builtin's one symbol reaches the attacker as a union symbol, and as no theory symbol:
the registry has no theory-deconstruction rule (`AttackerRules.kdTheoryRule`). -/
example : SplitAttacker.unionSymbols images = [Fun.mun] := rfl

/-- The multiset theory names the same symbol (`theorySymbols`), and its rule takes it apart: the
textbook attacker's union symbol. -/
example : ModuloTheory.unionSymbols registry = [Fun.mun] ∧ theorySymbols.mun = Fun.mun :=
  ⟨by decide +kernel, rfl⟩
example : registry.rules =
    defaultAttackerRules protocolSig axioms [] [Fun.mun] ++ [R] := rfl

/-- The attacker's rules, against the message theory Tamarin shows for the file.  Its
construction rules `c_pair`, `coerce`, `pub`, `fresh` and `c_union` are `ku_pair`, `coerce`,
`pub`, `gen_fresh` and `ku_mun`, and its deconstruction rules `d_0_fst`, `d_0_snd` and `d_union`
are `kd_fst`, `kd_snd` and `d_mun`.  Tamalean's attacker has no construction rule for a
destructor (Tamarin's `c_fst`, `c_snd`).  The other three are not in Tamarin's message theory:
its fresh rule and its two network rules. -/
example : (registry.rules.filter (·.role == .attacker)).map (·.name) =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv",
     "ku_pair", "ku_mun", "kd_fst", "kd_snd", "d_mun"] := by decide

/-- **The attacker's rules, rule for rule.**  Tamarin's message theory for the file
(`tamarin-prover` 1.10.0, interactive mode) lists, modulo AC,

    c_pair:   [ !KU( x ), !KU( x.1 ) ] --[ !KU( <x, x.1> ) ]-> [ !KU( <x, x.1> ) ]
    coerce:   [ !KD( x ) ] --[ !KU( x ) ]-> [ !KU( x ) ]
    pub:      [ ] --[ !KU( $x ) ]-> [ !KU( $x ) ]
    fresh:    [ Fr( ~x ) ] --[ !KU( ~x ) ]-> [ !KU( ~x ) ]
    c_union:  [ !KU( x ), !KU( y ) ] --[ !KU( (x++y) ) ]-> [ !KU( (x++y) ) ]
    d_0_fst:  [ !KD( <x.1, x.2> ) ] --> [ !KD( x.1 ) ]
    d_0_snd:  [ !KD( <x.1, x.2> ) ] --> [ !KD( x.2 ) ]
    d_union:  [ !KD( (x++y) ) ] --> [ !KD( x ) ]

and `c_fst`, `c_snd`.  Its `$x` is the side condition of `pub`, and its `~x` the sort of the
name `fr` generates. -/
example : (registry.rules.filter (·.role == .attacker)).map (toString ·.rule) =
    ["fr: [] --[FreshBuiltin(?0)]-> [Fr(?0)]",
     "coerce: [KD(?0)] --[KU(?0)]-> [KU(?0)]",
     "pub: [] --[KU(?0)]-> [KU(?0)]",
     "gen_fresh: [Fr(?0)] --[KU(?0)]-> [KU(?0)]",
     "isend: [KU(?0)] --[K(?0)]-> [In(?0)]",
     "irecv: [Out(?0)] --[]-> [KD(?0)]",
     "ku_pair: [KU(?0), KU(?1)] --[KU(pair(?0, ?1))]-> [KU(pair(?0, ?1))]",
     "ku_mun: [KU(?0), KU(?1)] --[KU(mun(?0, ?1))]-> [KU(mun(?0, ?1))]",
     "kd_fst: [KD(pair(?0, ?1))] --[]-> [KD(?0)]",
     "kd_snd: [KD(pair(?0, ?1))] --[]-> [KD(?1)]",
     "d_mun: [KD(mun(?0, ?1))] --[]-> [KD(?0)]"] := by decide +kernel

example : (registry.rules.filter (·.role == .attacker)).map
      (fun r => (r.name, r.rule.sideConditions.map toString)) =
    [("fr", ["isFresh(?0)"]), ("coerce", []), ("pub", ["isConst(?0)"]), ("gen_fresh", []),
     ("isend", []), ("irecv", []), ("ku_pair", []), ("ku_mun", []),
     ("kd_fst", []), ("kd_snd", []), ("d_mun", [])] := by decide +kernel

/-- Does the pattern apply the union symbol? -/
def mentionsUnion : protocolSig.GTermPattern → Bool
  | .func f _ => f == Fun.mun
  | _ => false

/-- The term of an attacker fact pattern. -/
def factTerm : GFactPattern protocolSig → Option protocolSig.GTermPattern
  | .KU t | .KD t => some t
  | _ => none

/-- An attacker rule at the union symbol: a premise or a conclusion is `KU` or `KD` of a
union. -/
def unionRule (r : GLawfulProtocolRule protocolSig) : Bool :=
  r.role == .attacker &&
    (r.rule.premises ++ r.rule.conclusions).any fun F => ((factTerm F).map mentionsUnion).getD false

/-- **The attacker's rules at the union symbol**: Tamarin's two, and no other. -/
example : (registry.rules.filter unionRule).map (toString ·.rule) =
    ["ku_mun: [KU(?0), KU(?1)] --[KU(mun(?0, ?1))]-> [KU(mun(?0, ?1))]",
     "d_mun: [KD(mun(?0, ?1))] --[]-> [KD(?0)]"] := by decide +kernel

/-!
Against Tamarin's two rules:

* `ku_mun` is `c_union`, `[KU(x), KU(y)] --[KU(x ++ y)]-> [KU(x ++ y)]`: the same rule;
* `d_mun` is `d_union`, `[KD(x ++ y)] --> [KD(x)]`: the same rule, with the same instances modulo
  AC (below).

The union symbol has no theory-deconstruction rule (`AttackerRules.kdTheoryRule`,
`[KD(x), KU(y)] --> [KD(x ++ y)]` and its twin for the other argument), which the symbols of
Diffie-Hellman and xor have: Tamarin has no such rule for a union.
-/

/-- No rule of the registry is a theory-deconstruction rule. -/
example : AttackerRules.kdTheoryRules protocolSig ([] : List Fun) = [] := rfl

/-- `d_mun` is `[KD (x₀ ++ x₁)] --> [KD x₀]`, with no action label. -/
example : AttackerRules.kdUnionRule protocolSig Fun.mun =
    { name := "d_mun", params := [⟨0⟩, ⟨1⟩]
      premises := [.KD (.func Fun.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩])]
      actions := []
      conclusions := [.KD (.metaVar ⟨0⟩)] } := by decide

def isKD : GFactPattern protocolSig → Bool
  | .KD _ => true
  | _ => false

/-- The rules concluding `KD`: `irecv`, the two projections and the union deconstruction. -/
example : (registry.rules.filter (fun r => r.rule.conclusions.any isKD)).map (·.rule.name)
    = ["irecv", "kd_fst", "kd_snd", "d_mun"] := by decide

/-- Without the union symbol nothing takes a union apart. -/
example : ((defaultAttackerRules protocolSig axioms).filter
      (fun r => r.rule.conclusions.any isKD)).map (·.rule.name)
    = ["irecv", "kd_fst", "kd_snd"] := by decide

/-- A model without the multiset builtin passes no union symbol, and has no such rule. -/
example : AttackerRules.kdUnionRules protocolSig [] = [] := rfl

/-! ## Every sub-multiset, by the one rule -/

namespace Splits

abbrev Term := protocolSig.GTerm
abbrev N : Term → Term := registry.theory.normTerm

private def a : Term := .fresh 1
private def b : Term := .fresh 2
private def c : Term := .fresh 3
private def un (x y : Term) : Term := .func Fun.mun [x, y]

/-- What `d_mun` reads at the valuation `x`, `y`… -/
private def reads (x y : Term) : List (GFact protocolSig) :=
  (AttackerRules.kdUnionRule protocolSig Fun.mun).premises.map
    (·.evalT registry.theory (AttackerRules.unionVal x y))

/-- …and what it concludes. -/
private def concludes (x y : Term) : List (GFact protocolSig) :=
  (AttackerRules.kdUnionRule protocolSig Fun.mun).conclusions.map
    (·.evalT registry.theory (AttackerRules.unionVal x y))

/-- The union `a ++ b ++ c`, as the registry normalizes it. -/
private def U : Term := N (un (un a b) c)

/-- From `KD(a ++ b ++ c)` the rule concludes each of the three elements… -/
example : reads a (un b c) = [.KD U] ∧ concludes a (un b c) = [.KD a] := by decide +kernel
example : reads b (un a c) = [.KD U] ∧ concludes b (un a c) = [.KD b] := by decide +kernel
example : reads c (un a b) = [.KD U] ∧ concludes c (un a b) = [.KD c] := by decide +kernel

/-- …and each of the three two-element sub-multisets: the six non-empty proper sub-multisets,
which are the instances of Tamarin's `d_union` at this premise. -/
example : reads (un a b) c = [.KD U] ∧ concludes (un a b) c = [.KD (N (un a b))] := by
  decide +kernel
example : reads (un a c) b = [.KD U] ∧ concludes (un a c) b = [.KD (N (un a c))] := by
  decide +kernel
example : reads (un b c) a = [.KD U] ∧ concludes (un b c) a = [.KD (N (un b c))] := by
  decide +kernel

/-- However the parts are written: the instance at `c ++ a`, `b` is the one at `a ++ c`, `b`. -/
example : reads (un c a) b = reads (un a c) b ∧ concludes (un c a) b = concludes (un a c) b := by
  decide +kernel

/-- The model's equations contain the union's, so the general statement applies to it. -/
theorem unionEquations :
    (AC.acSpec₁ Fun.mun).equations ⊆ ModuloTheory.equations registry := by
  decide

/-- **Every non-empty proper sub-multiset**, for this model: for the elements `l` of a union,
split in any order into non-empty `xs` and `ys`, a step of `d_mun` reads `KD` of the union of
`l` and concludes `KD` of the union of `xs`. -/
example {l xs ys : List Term} (hxs : xs ≠ []) (hys : ys ≠ []) (hperm : l.Perm (xs ++ ys)) :
    (AttackerRules.kdUnionStep registry Fun.mun rfl rfl (AC.comb Fun.mun xs)
        (AC.comb Fun.mun ys)).premise = {GFact.KD (N (AC.comb Fun.mun l))} ∧
      (AttackerRules.kdUnionStep registry Fun.mun rfl rfl (AC.comb Fun.mun xs)
        (AC.comb Fun.mun ys)).conclusion = {GFact.KD (N (AC.comb Fun.mun xs))} :=
  Tamalean.Metatheory.Theories.Multiset.kdUnionStep_submultiset unionEquations hxs hys hperm

end Splits

/-! ## The lemma -/

/-- The file's lemma, as the reader states it. -/
example : Lemmas.secret_s =
    model.Holds (tamarinFormula
      All s #i.
        Secret(s) @ #i ==> not (Ex #j. K(s) @ #j)) := rfl

/-! ## The attack trace -/

namespace Attack

abbrev Term := protocolSig.GTerm

def sT : Term := .fresh 0
def aT : Term := .const "a"

/-- The output, `~s ++ 'a'`, as the registry normalizes it. -/
def C : Term := registry.theory.normTerm (.func Fun.mun [sT, aT])

/-- **The attack**, the six steps of the module doc. -/
def attack : List (Witness.StepD protocolSig) := Witness.ofNamed registry
  [("fr", [sT]), ("R", [sT]),
   ("irecv", [C]),
   ("d_mun", [sT, aT]),
   ("coerce", [sT]), ("isend", [sT])]

/-- The attack without the union deconstruction: the old attacker's trace stops at the `coerce`,
for want of `KD(~s)`. -/
def attackWithout : List (Witness.StepD protocolSig) := attack.eraseIdx 3

end Attack

/-- **`secret_s` is false** (modulo multiset union with the pair projections), as Tamarin reports.
The witness uses the attacker's union deconstruction `d_mun`; without it this trace does not
exist. -/
theorem secret_s_attack : ¬ Lemmas.secret_s := by
  witness Attack.attack

/--
error: witness: the trace is no attack: step 3 (coerce) cannot fire: its premise KD(~0) is not in the state
-/
#guard_msgs in
example : ¬ Lemmas.secret_s := by
  witness Attack.attackWithout

/-- So nothing proves the lemma. -/
example (h : Lemmas.secret_s) : False := secret_s_attack h

/-!
**`certify` finds the attack.**  The model's graph source is the exposure analysis's (below),
whose one case for the attacker's `KU(~s)` is a `coerce` of `~s` whose `KD` premise is open, with
the step of `R` that sent `~s ++ 'a'` before it.  The search solves the premise by a chain from a
received output, `~s ++ 'a'`, whose step at the union takes one element out, as Tamarin's chain
step at a union does (`solveChain`, `mkDUnionRule args`,
`lib/theory/src/Theory/Constraint/Solver/Goals.hs`:306-318): one case per element, `~s` and
`'a'`, each a `d_mun` step whose premise is the received union and whose conclusion is the
element.  The case that takes `~s` out ends at the `coerce`, and the leaf is the attack above,
which the kernel checks.  The chain step has these cases over the model's non-redundant traces,
where the union deconstruction concludes an element (one element out).
-/

/--
error: certify: the lemma is false: the search found an attack, and the kernel checked that it is a trace of the model that violates the lemma
attack trace (6 steps; ~n is a fresh name, $c a public name):
  0. fr: [] --[FreshBuiltin(~0)]-> [Fr(~0)]
  1. R: [Fr(~0)] --[Secret(~0)]-> [Out(mun(~0, $a))]
  2. irecv: [Out(mun(~0, $a))] --[]-> [KD(mun(~0, $a))]
  3. d_mun: [KD(mun(~0, $a))] --[]-> [KD(~0)]
  4. coerce: [KD(~0)] --[KU(~0)]-> [KU(~0)]
  5. isend: [KU(~0)] --[K(~0)]-> [In(~0)]
-/
#guard_msgs in
example : Lemmas.secret_s := by
  certify

/-- **`certify` proves `secret_s` false**, by that trace. -/
theorem secret_s_false : ¬ Lemmas.secret_s := by
  certify

/-! ## What else a multiset model declares -/

/-- The model's redundancy criteria: pairing and the merges (no deconstruction before
construction: the union deconstruction reads a union, at which the normalizer is not argument-wise),
then one element out, Tamarin's chain step at a union, and union elements, Tamarin's condition on
the `KU` of a union (`Tamalean.Test.Redundancy.UnionElements`), then fresh names, Tamarin's
forbidden `KD`.  The forbidden patterns are pairing's `illegalCoerce` and fresh names' `kdFresh`:
Tamarin has none for a union… -/
example : (HasRedundancyCriteria.criteria (registry := registry)).patterns.map (·.name) =
    ["illegalCoerce", "kdFresh"] := rfl

example (dt : GDetailedTrace protocolSig) :
    (HasRedundancyCriteria.criteria (registry := registry)).NonRedundant dt ↔
      pairingCriterion registry [registryPairingHead] dt ∧ MergedBy GFact.isKU dt ∧
        MergedBy GFact.isKD dt ∧ OneElementOut Fun.mun dt ∧
          Refutation.Checker.ElementsFirst Fun.mun dt ∧ freshNamesCriterion dt :=
  Builtin.nonRedundant_iff_unionFresh

/-- …and the checker's evidence splits a logged pair eagerly, as before (the union
deconstruction concludes `KD` and logs nothing, so the steps that log `KU` are the ones they
were, `registry_splitFacts`), and a logged union into its elements. -/
example : Refutation.Checker.ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := registry)) = [(Fun.pair, 2)] := by decide

example : Refutation.Checker.ReductionEvidence.unions
    (R := HasRedundancyCriteria.criteria (registry := registry)) = [Fun.mun] := by decide

/-- The merges' requirement holds of the new rule: it concludes one `KD` and logs nothing. -/
example : registry.kdDerivesB = true := by decide

/-- The registry is variable-originating and constructor-only, fresh names come from `fr` alone,
and it has the shape the producer classifications and the induction over attacker knowledge are
stated for. -/
example : registry.Grounded :=
  GRuleRegistry.grounded_of_default (protoRules := [R]) rfl (by decide) (by decide)
example : registry.frFromFreshB = true := by decide
example : registry.freshPayloadCheck = true := by decide
example : KnowledgeInvariant.ProtocolSplit registry axioms [R] [] [Fun.mun] :=
  ⟨rfl, by decide⟩

/-- **The requirements of normal construction allow a union symbol in the registry**: they hold of
this one, with no symbol as the theory's.  The union is not argument-wise; the layer of the model's
equations keeps its root, as it lands at itself (`RTheory.withDestructors_offLayerRoots`). -/
example : NormalConstruction.Requirements registry where
  inT _ := false
  split := ⟨_, _, _, _, registry_split⟩
  ok := NormalConstruction.okB_empty (by decide) (by decide)
  layer _ hg := absurd hg (by simp)
  roots := RTheory.withDestructors_offLayerRoots _ destructors _ _ _ (by decide +kernel)

example : protocolSig.funSymbols.all
    (fun g => protocolSig.isDestructor g || registry.theory.argwise g) = false := by decide +kernel

/-! ## The exposure analysis

`ExposureCover` derives where an honest name can reach the attacker, from the rules and two laws
of the carrier, which the multiset theory's package states for it with any destructor equations
(`Tamalean.Metatheory.Theories.Multiset.exposureLaw_withDestructors`, `unionExposure`).  It follows a name
from a rule's conclusion back into a premise through argument-wise heads and, for the union
symbols it is given, through a union (`Exposure.strictSites`): what a sub-multiset exposes, the
multiset exposes.  With the model's union symbol the `x` that `d_mun` concludes is a site of its
premise `KD(x ++ y)`, the check passes on every rule, and the analysis names `R`'s output as the
one place where `~s` reaches the attacker.  Without it the site is neither a back-edge nor an
output's, and the analysis rejects the model, as it must: it has no law to follow the rule by.
-/

/-- The open positions of the model's carrier: both arguments of the union, and those the pair
projections reach. -/
def unionOpen : Exposure.OpenTable protocolSig :=
  Exposure.theoryOpen (Tamalean.Metatheory.Theories.Multiset.rtheory Fun.mun) destructors

example : (unionOpen Fun.mun 0 2, unionOpen Fun.mun 1 2, unionOpen Fun.pair 0 2,
    unionOpen Fun.pair 1 2) = (true, true, true, true) := by decide

/-- The carrier's two laws: normalizing never invents exposure, and a union exposes what a part
of it exposes. -/
example : Exposure.ExposureLaw registry.theory unionOpen :=
  Tamalean.Metatheory.Theories.Multiset.exposureLaw_withDestructors (Sig := protocolSig) Fun.mun
    destructors _ _

example : Exposure.UnionExposure registry.theory unionOpen [Fun.mun] :=
  Tamalean.Metatheory.Theories.Multiset.unionExposure registryUnionElements.carrier destructors

/-- `x ++ y`, the pattern of the premise of `d_mun`. -/
private def unionPattern : protocolSig.GTermPattern :=
  .func Fun.mun [.metaVar ⟨0⟩, .metaVar ⟨1⟩]

/-- With the union symbol, both parts of `x ++ y` pass their exposure up to it… -/
example : Exposure.strictSites registry.theory.argwise unionOpen [Fun.mun] unionPattern =
    [⟨0⟩, ⟨1⟩] := by decide

/-- …without it, neither does, as far as the analysis knows… -/
example : Exposure.strictSites registry.theory.argwise unionOpen [] unionPattern = [] := by
  decide

/-- …and an application of the union symbol to another number of arguments is no union. -/
example : Exposure.strictSites registry.theory.argwise unionOpen [Fun.mun]
    (.func Fun.mun [.metaVar ⟨0⟩]) = [] := by decide

/-- **With the union symbol the check passes on every rule**, and the analysis names `R`'s
output as the place where `~s` reaches the attacker… -/
example : (Exposure.exposureTable registry.theory.argwise unionOpen [Fun.mun]
      registry.rules).map (fun e => (e.target.isName R, e.sites.map (·.1.name))) =
    [(true, ["R"])] := by
  decide

/-- …as it does over the model's rules without the union deconstruction. -/
example : (Exposure.exposureTable registry.theory.argwise unionOpen []
      (defaultAttackerRules protocolSig axioms ++ [R])).map
      (fun e => (e.target.isName R, e.sites.map (·.1.name))) = [(true, ["R"])] := by decide

/-- **Without the union symbol the check fails**, at the union deconstruction alone… -/
example : (registry.rules.filter fun r => !Exposure.ruleCheck registry.theory.argwise unionOpen []
      (Exposure.cleanPositions registry.theory.argwise unionOpen [] (.name R) registry.rules)
      (.name R) r).map
      (·.name) = ["d_mun"] := by decide

/-- …so the analysis has no entry for `R`. -/
example : (Exposure.exposureTable registry.theory.argwise unionOpen [] registry.rules).length =
    0 := by
  decide

/-- **The frontend states the analysis's source**, with the table as data: `~s` reaches the
attacker through `R`'s output `~s ++ 'a'`. -/
example : registry_exposureOpen = unionOpen := rfl

example : registry_exposureTable =
    [⟨.name R, [(R, .mvar ⟨0⟩)]⟩] := rfl

example : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  inferInstance

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Attacker.UnionGap.secret_s_attack' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret_s_attack

/--
info: 'Tamalean.Test.Attacker.UnionGap.secret_s_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms secret_s_false

/--
info: 'Tamalean.Metatheory.AttackerRules.kdUnionStep_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AttackerRules.kdUnionStep_instance

/--
info: 'Tamalean.Metatheory.AttackerRules.kdUnionStep_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AttackerRules.kdUnionStep_transition

/--
info: 'Tamalean.Metatheory.Theories.Multiset.kdUnionStep_submultiset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.Multiset.kdUnionStep_submultiset

/--
info: 'Tamalean.Metatheory.KnowledgeInvariant.knowledge_induction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms KnowledgeInvariant.knowledge_induction

end UnionGap

/-! ## With a ground equation

A multiset model with a ground equation (`signing`'s `verify(sign(m, k), m, pk(k)) = true`) has
the union deconstruction, splits a logged pair, and a logged union, eagerly, and has the exposure
analysis's source. -/

open Tamalean.Engine.Frontend in
tamarin_theory UnionGround
builtins: multiset, signing
rule S:
  [ Fr(~k), Fr(~m) ]
  -->
  [ Out(sign(~m, ~k) ++ pk(~k)) ]
end

namespace UnionGround

open Tamalean.Metatheory Tamalean.Engine

example : registry.names =
    ["fr", "coerce", "pub", "gen_fresh", "isend", "irecv", "ku_pair", "ku_mun", "ku_sign",
     "ku_verify", "ku_pk", "ku_true", "kd_fst", "kd_snd", "d_mun", "S"] := by decide +kernel

example : Refutation.Checker.ReductionEvidence.transparent
    (R := HasRedundancyCriteria.criteria (registry := registry)) = [(Fun.pair, 2)] := by decide

example : Refutation.Checker.ReductionEvidence.unions
    (R := HasRedundancyCriteria.criteria (registry := registry)) = [Fun.mun] := by decide

example : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  inferInstance

example : registry_exposureTable.map (·.target.isName S) = [true] := by decide

end UnionGround

end Tamalean.Test.Attacker
