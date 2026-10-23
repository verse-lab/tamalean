import Tamalean.Test.Sources.DerivedFamilies
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Core.Proof.Checker.RedundancyBuiltin

/-!
# Recorded derivations, run on instances

Every case of MinimalPSK's derived sources names the derivation it stands for
(`FactSourceCase.derivation`), and `DerivationShape.steps` runs a derivation on an instance
(`Derivation.lean`).  For each of the five families of derived sources, on the run of an
initiator whose key is revealed, this file pins down:

* the shape each case records, with the registry's rules on its path, and the equation of an
  extracted case whose position is not the query;
* the steps of the derivation at an instance, by the names of their rules;
* that the steps replay (`Witness.replayD`) after the protocol steps that give the ingredient
  facts, and end in a state that holds the queried fact.

The steps have the form the model's redundancy criteria ask for: a received ciphertext is
coerced; a received pair is projected and rebuilt, its public component built from a public
name; what the attacker knows is not derived again; and no `KD` is concluded after its `KU`.
-/

namespace Tamalean.Test.Sources.Derivations

open Tamalean.Core Tamalean.Core.DerivedSources Tamalean.Core.DerivedSources.Keyed
open Tamalean.Core.Refutation.Checker Tamalean.Core.RegistrySources Tamalean.Core.Witness
open Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern

private abbrev S := protocolSig

/-! ## The setting -/

/-- MinimalPSK's criteria, as the frontend declares them. -/
private abbrev criteria : RedundancyCriteria registry := HasRedundancyCriteria.criteria

/-- What a derivation reads from them: `pair` is transparent, and deconstruction comes before
construction. -/
example : criteria.checkerData.transparent = [(.pair, 2)] ∧
    criteria.checkerData.kdBeforeKu = true := by decide +kernel

private def A : Term := .const "A"
private def B : Term := .const "B"
private def one : Term := .const "1"
private def psk : Term := .fresh 0
private def sid : Term := .fresh 1
private def n : Term := .fresh 3

/-- The payload of the first message, `<'1', ~n>`. -/
private def payload : Term := pairT one n

/-- The first message, `senc(<'1', ~n>, ~psk)`. -/
private def m1 : Term := sencT payload psk

/-- An initiator sends its first message, and its key is revealed: the state then holds
`Out(m1)` and `Out(~psk)`. -/
private def setup : List (StepD S) := Witness.ofNamed registry
  [("fr", [psk]), ("registerPsk", [psk, A, B]),
   ("fr", [sid]), ("initA", [sid, A, B, psk]),
   ("fr", [n]), ("i1Send", [A, sid, B, psk, n]),
   ("revealPsk", [A, B, psk])]

/-- The valuation sending `?k` to the `k`-th term. -/
private def val (l : List Term) : S.TermValuation := fun id => l.getD id.val (.const "")

/-- The cases the model's default sources give the query `F` in the context `ctx`. -/
private def casesOf (F : GFactPattern S) (ctx : Ctx S) : List (FactSourceCase S) :=
  ((registry.resolveSources DefaultSources.sources F).refined.bind
    (·.alternatives (Supply.ofCtx ctx) ctx)).getD []

/-- The steps of the `i`-th case of the query `F` at the instance `tv`, with nothing known. -/
private def stepsOf (F : GFactPattern S) (ctx : Ctx S) (i : Nat) (tv : List Term)
    (known : Knowledge S := {}) : Option (List (StepD S)) :=
  (casesOf F ctx)[i]?.bind (·.stepsAt registry criteria.checkerData known F (val tv))

/-- The names of the steps' rules. -/
private def names (steps : Option (List (StepD S))) : Option (List String) :=
  steps.map (·.map fun st => (registry.rules[st.rule]?.map (·.name)).getD "?")

/-- A shape, with the names of the rules on its path. -/
private def shape : Option DerivationShape → Option (String × List (String × Nat))
  | none => none
  | some .construct => some ("construct", [])
  | some .lift => some ("lift", [])
  | some (.extract p) => some ("extract", p.map fun s => (registry.names[s.1]?.getD "?", s.2))
  | some (.extractLift p) =>
      some ("extractLift", p.map fun s => (registry.names[s.1]?.getD "?", s.2))
  | some (.extractModulo _) | some (.extractLiftModulo _) => some ("modulo", [])

/-- The steps replay after `pre`, and the state then holds `fact`. -/
private def runsTo (pre : List (StepD S)) (steps : Option (List (StepD S)))
    (fact : GFact S) : Bool :=
  match steps with
  | some steps =>
      match replayD registry (pre ++ steps) with
      | some s => s.persistent.contains fact || s.linear.contains fact
      | none => false
  | none => false

/-- A context in which `?2` is the nonce of a node of `i1Send`, with the queried fact, as a source
reads it (`Ctx.sourceView`). -/
private def nonceCtx (F : GFactPattern S) : Ctx S :=
  Ctx.sourceView [.node ⟨3⟩ ⟨i1Send, [mv 0, mv 5, mv 1, mv 7, mv 2]⟩, .factInState F ⟨4⟩]

/-- A context in which `?7` is the key of a node of `registerPsk`, with the queried fact, as a
source reads it. -/
private def pskCtx (F : GFactPattern S) : Ctx S :=
  Ctx.sourceView [.node ⟨5⟩ ⟨registerPsk, [mv 7, mv 20, mv 21]⟩, .factInState F ⟨6⟩]

/-! ## The atomic `KU` and `KD` of an honest fresh name

`KD(~n)` was received in an output, or extracted from the first message under its key: `irecv`,
then `kd_sdec` and `kd_snd`.  The same cases answer `KU(~n)`, with the lift, which for a name is
a `coerce`.  The revealed key has the received case alone. -/

example : (casesOf (.KD (mv 2)) (nonceCtx (.KD (mv 2)))).map (shape ·.derivation) =
    [some ("extract", []), some ("extract", [("kd_sdec", 0), ("kd_snd", 1)])] := by decide +kernel

example : (casesOf (.KU (mv 2)) (nonceCtx (.KU (mv 2)))).map (shape ·.derivation) =
    [some ("extractLift", []), some ("extractLift", [("kd_sdec", 0), ("kd_snd", 1)])] := by
  decide +kernel

example : (casesOf (.KU (mv 7)) (pskCtx (.KU (mv 7)))).map (shape ·.derivation) =
    [some ("extractLift", [])] := by decide +kernel

/-- `KU(~psk)`, received in the output of `revealPsk`: `irecv`, `coerce`. -/
private def kuPsk : Option (List (StepD S)) :=
  stepsOf (.KU (mv 7)) (pskCtx (.KU (mv 7))) 0 (List.replicate 7 A ++ [psk])

example : names kuPsk = some ["irecv", "coerce"] := by decide +kernel
example : runsTo setup kuPsk (.KU psk) = true := by decide +kernel

/-- The trace so far: the setup, and the attacker learning the key. -/
private def withKey : List (StepD S) := setup ++ kuPsk.getD []

/-- `KD(~n)`, extracted from the first message under the key the attacker knows. -/
private def kdNonce : Option (List (StepD S)) :=
  stepsOf (.KD (mv 2)) (nonceCtx (.KD (mv 2))) 1 [A, A, n, A, A, A, A, psk]

example : names kdNonce = some ["irecv", "kd_sdec", "kd_snd"] := by decide +kernel
example : runsTo withKey kdNonce (.KD n) = true := by decide +kernel

/-- `KU(~n)`, by the same extraction and a `coerce`. -/
private def kuNonce : Option (List (StepD S)) :=
  stepsOf (.KU (mv 2)) (nonceCtx (.KU (mv 2))) 1 [A, A, n, A, A, A, A, psk]

example : names kuNonce = some ["irecv", "kd_sdec", "kd_snd", "coerce"] := by decide +kernel
example : runsTo withKey kuNonce (.KU n) = true := by decide +kernel

/-- Without the key among the ingredient facts the extraction has no step `kd_sdec`. -/
example : (DerivationShape.extract [(12, 0), (11, 1)]).steps registry criteria.checkerData {}
    (.KD n) [.Out m1] = none := by decide +kernel

/-- A path that names the wrong rule is no derivation: `kd_snd` does not take the ciphertext
apart. -/
example : (DerivationShape.extract [(11, 0), (11, 1)]).steps registry criteria.checkerData {}
    (.KD n) [.Out m1, .KU psk] = none := by decide +kernel

/-! ## An extraction to a term without a fresh name

MinimalPSK's criteria include the fresh-names criterion (`CriteriaData.freshNames`): no step
concludes `KD` of a term without a fresh name.  Under it an extraction to such a term, here the
tag `'1'` of the first message, is the construction of the term's `KU` from public names.
Without it, it is the extraction. -/

example : criteria.checkerData.freshNames = true := by decide +kernel

example : names ((DerivationShape.extract [(12, 0), (10, 0)]).steps registry criteria.checkerData
    {} (.KD one) [.Out m1, .KU psk]) = some ["pub"] := by decide +kernel

example : names ((DerivationShape.extract [(12, 0), (10, 0)]).steps registry
    { criteria.checkerData with freshNames := false } {} (.KD one) [.Out m1, .KU psk]) =
    some ["irecv", "kd_sdec", "kd_fst"] := by decide +kernel

/-! ## The anchored sources of the ciphertext

`KD(senc(<'1', t>, k))` is received (`irecv`).  `KU(senc(m, k))` is received and lifted, which
for a ciphertext is a `coerce`, or constructed (`ku_senc`). -/

example : (casesOf (.KD (sencP (pairP (constP "1") (mv 4)) (mv 3))) []).map
    (shape ·.derivation) = [some ("extract", [])] := by decide +kernel

example : (casesOf (.KU (sencP (mv 0) (mv 1))) []).map (shape ·.derivation) =
    [some ("extractLift", []), some ("construct", [])] := by decide +kernel

private def kdCipher : Option (List (StepD S)) :=
  stepsOf (.KD (sencP (pairP (constP "1") (mv 4)) (mv 3))) [] 0 [A, A, A, psk, n]

example : names kdCipher = some ["irecv"] := by decide +kernel
example : runsTo setup kdCipher (.KD m1) = true := by decide +kernel

private def kuCipher : Option (List (StepD S)) :=
  stepsOf (.KU (sencP (mv 0) (mv 1))) [] 0 [payload, psk]

/-- A received ciphertext is coerced. -/
example : names kuCipher = some ["irecv", "coerce"] := by decide +kernel
example : runsTo setup kuCipher (.KU m1) = true := by decide +kernel

/-! ## `KU` of a constructor application

`KU(<'1', ?2>)` is constructed, or it is the payload the attacker decrypts out of a first
message.  The lift of the decrypted pair is not a `coerce`: the public component `'1'` is built
with `pub`, the nonce is projected (`kd_snd`) and coerced, and the pair is rebuilt
(`ku_pair`). -/

private def pairCtx : Ctx S := [.factInState (.KU (pairP (constP "1") (mv 2))) ⟨4⟩]

example : (casesOf (.KU (pairP (constP "1") (mv 2))) pairCtx).map (shape ·.derivation) =
    [some ("construct", []), some ("extractLift", [("kd_sdec", 0)])] := by decide +kernel

/-- The received payload: projected and rebuilt, not coerced. -/
private def kuPayload : Option (List (StepD S)) :=
  stepsOf (.KU (pairP (constP "1") (mv 2))) pairCtx 1 [A, A, n, A, A, A, psk]

example : names kuPayload =
    some ["irecv", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair"] := by decide +kernel
example : runsTo withKey kuPayload (.KU payload) = true := by decide +kernel

/-- The constructed case is one `ku_pair`, from `KU('1')` and `KU(~n)`, which the trace has after
the derivation above. -/
private def kuPayloadBuilt : Option (List (StepD S)) :=
  stepsOf (.KU (pairP (constP "1") (mv 2))) pairCtx 0 [A, A, n]

example : names kuPayloadBuilt = some ["ku_pair"] := by decide +kernel

/-- The ciphertext, constructed from the payload and the key. -/
private def kuCipherBuilt : Option (List (StepD S)) :=
  stepsOf (.KU (sencP (mv 0) (mv 1))) [] 1 [payload, psk]

example : names kuCipherBuilt = some ["ku_senc"] := by decide +kernel
example : runsTo (withKey ++ kuPayload.getD []) kuCipherBuilt (.KU m1) = true := by
  decide +kernel

/-! ### The equation of an extracted case

Where the query is the position, as above, the case states no equation.  For `KU(<?1, ?2>)` the
tag of either message faces the query's variable `?1`: the case then states that the position
is the query, and the checker materializes the equation with the facts. -/

private def anyPairCtx : Ctx S := [.factInState (.KU (pairP (mv 1) (mv 2))) ⟨4⟩]

example : (casesOf (.KU (pairP (constP "1") (mv 2))) pairCtx).map (·.equations) = [[], []] := by
  decide +kernel

example : (casesOf (.KU (pairP (mv 1) (mv 2))) anyPairCtx).map (·.equations) =
    [[], [(pairP (constP "1") (mv 2), pairP (mv 1) (mv 2))],
     [(pairP (constP "2") (hashP (mv 7)), pairP (mv 1) (mv 2))]] := by decide +kernel

example : ((casesOf (.KU (pairP (mv 1) (mv 2))) anyPairCtx)[1]?.map
      (·.materialize ⟨4⟩ (ctxSlotCeil anyPairCtx) anyPairCtx)).bind (·.head?) =
    some (Constraint.eqTerm (pairP (constP "1") (mv 2)) (pairP (mv 1) (mv 2))) := by
  decide +kernel

/-! ## The lift, branch by branch

The atomic `KU` source of an honest fresh name has one case, the lift of its `KD`
(`honestFreshKUAlternatives`).  The lift depends on the instance. -/

example : ((AtomicSources.honestFreshKUAlternatives (mv 2) (nonceCtx (.KU (mv 2)))).getD []).map
    (shape ·.derivation) = [some ("lift", [])] := by decide +kernel

private def lift (t : Term) (known : Knowledge S := {}) : Option (List String) :=
  names (DerivationShape.lift.steps registry criteria.checkerData known (.KU t) [.KD t])

/-- A name is coerced, and so is a ciphertext. -/
example : lift n = some ["coerce"] := by decide +kernel
example : lift m1 = some ["coerce"] := by decide +kernel
example : runsTo (withKey ++ kdNonce.getD [])
    (DerivationShape.lift.steps registry criteria.checkerData {} (.KU n) [.KD n]) (.KU n)
    = true := by decide +kernel

/-- A pair is projected and rebuilt. -/
example : lift payload = some ["pub", "kd_snd", "coerce", "ku_pair"] := by decide +kernel
example : lift (pairT n psk) = some ["kd_fst", "coerce", "kd_snd", "coerce", "ku_pair"] := by
  decide +kernel

/-- A term without a fresh name is built from public names, and its `KD` is not used. -/
example : lift (hashT (pairT one A)) = some ["pub", "pub", "ku_pair", "ku_h"] := by
  decide +kernel

/-! ## What the attacker knows

A derivation continues the trace so far: what is known is not derived again, and a `KD` is not
concluded after its `KU`. -/

/-- With `KU(~n)` known, the pair's lift neither projects nor coerces it. -/
example : lift payload { ku := [n] } = some ["pub", "ku_pair"] := by decide +kernel

/-- A known fact has the empty derivation. -/
example : lift payload { ku := [payload] } = some [] := by decide +kernel

/-- The extraction resumes at the deepest position whose `KD` is known. -/
example : names ((DerivationShape.extract [(12, 0), (11, 1)]).steps registry criteria.checkerData
    { kd := [payload] } (.KD n) [.Out m1, .KU psk]) = some ["kd_snd"] := by decide +kernel

/-- With `KU(~n)` known and `KD(~n)` not, the extraction of `KD(~n)` would put a deconstruction
after the construction of the same term: there is no derivation of this shape. -/
example : (DerivationShape.extract [(12, 0), (11, 1)]).steps registry criteria.checkerData
    { ku := [n] } (.KD n) [.Out m1, .KU psk] = none := by decide +kernel

/-- One trace, three derivations in turn, each continuing from what the ones before concluded:
`KU(~psk)`; `KU(<'1', ~n>)`, which receives the ciphertext; and `KU(m1)` by the received case,
which is then the `coerce` alone, since `KD(m1)` is known and `Out(m1)` consumed. -/
private def threaded : Option (List (StepD S) × Knowledge S) :=
  let D := criteria.checkerData
  ((DerivationShape.extractLift []).run registry D {} (.KU psk) [.Out psk]).bind fun p₁ =>
  ((DerivationShape.extractLift [(12, 0)]).run registry D p₁.2 (.KU payload)
      [.Out m1, .KU psk]).bind fun p₂ =>
  ((DerivationShape.extractLift []).run registry D p₂.2 (.KU m1) [.Out m1]).map fun p₃ =>
    (p₁.1 ++ p₂.1 ++ p₃.1, p₃.2)

example : names (threaded.map (·.1)) = some ["irecv", "coerce",
    "irecv", "kd_sdec", "pub", "kd_snd", "coerce", "ku_pair", "coerce"] := by decide +kernel
example : runsTo setup (threaded.map (·.1)) (.KU m1) = true := by decide +kernel
example : threaded.map (·.2.ku) = some [m1, payload, n, one, psk] := by decide +kernel
example : threaded.map (·.2.kd) = some [n, payload, m1, psk] := by decide +kernel

/-! ## A case without a derivation

A case that names no derivation is flagged where the cases are shown, and has no steps.  It is
no error: the case still covers its fact. -/

private def bare : FactSourceCase S := { description := "learned", ingredientFacts := [.KD (mv 0)] }

example : bare.stepsAt registry criteria.checkerData {} (.KU (mv 0)) (val [n]) = none := by
  decide +kernel

/--
info: ["learned: KD(?0) (no recorded derivation)", "received (anchored, flat): Out(senc(?0, ?1))",
  "construct: KU(?0) ∧ KU(?1)"]
-/
#guard_msgs in
#eval (bare :: casesOf (.KU (sencP (mv 0) (mv 1))) []).map (·.toString)

end Tamalean.Test.Sources.Derivations
