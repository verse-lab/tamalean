module

public import Tamalean.Metatheory
public import Tamalean.Metatheory.Theories.Multiset
public import Tamalean.Metatheory.Theories.Xor
public import Tamalean.Engine.Tactics.RefutationInteractive
meta import Tamalean.Metatheory
meta import Tamalean.Metatheory.Theories.Multiset
meta import Tamalean.Metatheory.Theories.Xor
meta import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Metatheory.Theories
meta import Tamalean.Metatheory.Theories

/-!
# The default sources of a model over multiset union

The frontend gives a model under `builtins: multiset` the source of the exposure analysis
(`Exposure.graphSource`, `emitExposureSources`): for the `KU` of a fresh name that a protocol
rule drew, the outputs through which the name can reach the attacker.  The analysis follows a
name through every rule, the attacker's union deconstruction `[KD(x ++ y)] --> [KD(x)]`
included, by the converse of the carrier's exposure law at the union
(`Exposure.UnionExposure`, `Tamalean/Metatheory/Theories/Multiset/Exposure.lean`).

The models are `spthy/multiset_secrecy.spthy` and `spthy/multiset_forward.spthy`, read as
written.  `tamarin-prover` 1.10.0 on them:

    multiset_secrecy:  key_secret (all-traces): verified (2 steps)
                       hashed_secret (all-traces): verified (2 steps)
                       secret_s (all-traces): verified (4 steps)
    multiset_forward:  key_secret (all-traces): verified (2 steps)

What is checked here:

* what the frontend registers: the open table, the carrier's two laws, the table of the analysis
  as data with the kernel's check of it, the graph source and its certificate;
* `key_secret` and `hashed_secret`, proved by bare `certify`: a key that only encrypts, and a
  name sent only inside a hashed multiset, have no output through which they reach the attacker;
* `secret_s`, which Tamarin verifies, the name sent inside a multiset encrypted under a secret
  key, proved by bare `certify` too.  The analysis names that output, since a decryption brings
  the name out, and does not ask for the key; but as a graph source its case is a `coerce` with
  its `KD` premise open, and the step of `Send` before it, so the search follows the
  deconstruction from the output and asks for the key, as Tamarin does;
* a protocol rule that takes a union apart (`Forward`): with the model's union symbol its output
  is a back-edge to its input, and the key's secrecy is proved; without, it would be an output
  through which every name can reach the attacker;
* that the analysis still rejects what it must: without the union symbol the check fails at the
  union deconstruction, and xor has no such law, so its symbol is no union symbol;
* a multiset model with a ground equation: both the model and the model without the equation
  have the sources, with the same table, since the analysis reads the head of a ground equation
  whose positions are closed as argument-wise; two secrecy lemmas over the model, by bare
  `certify`;
* the proofs' axioms.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Test.Sources

tamarin_theory_file "../Spthy/spthy/multiset_secrecy.spthy"

namespace MultisetSecrecy

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure
  Tamalean.Engine.Refutation.Interactive

/-! ## What the frontend registers -/

/-- The exposure source, a graph source of `KU` actions, refines the `KU` of a fresh name that a
protocol rule drew… -/
example : registry_exposureGraphSource =
    Exposure.graphSource registry (fun f => protocolSig.isDestructor f) registry_exposureTable :=
  rfl

/-- …with its certificate. -/
example : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  inferInstance

/-- The open positions: both arguments of the union, the message of an encryption, which
`sdec` projects, and both components of a pair; the key of an encryption and the argument of a
hash are closed. -/
example : registry_exposureOpen =
    theoryOpen (Tamalean.Metatheory.Theories.Multiset.rtheory Fun.mun) destructors := rfl

example :
    [registry_exposureOpen Fun.mun 0 2, registry_exposureOpen Fun.mun 1 2,
      registry_exposureOpen Fun.senc 0 2, registry_exposureOpen Fun.pair 0 2,
      registry_exposureOpen Fun.pair 1 2] = [true, true, true, true, true] ∧
    [registry_exposureOpen Fun.senc 1 2, registry_exposureOpen Fun.h 0 1] = [false, false] := by
  decide

/-- The carrier's two laws, from the multiset theory's package. -/
example : ExposureLaw registry.theory registry_exposureOpen := registry_exposureLaw
example : UnionExposure registry.theory registry_exposureOpen [Fun.mun] :=
  registry_unionExposure

/-- **The table**, as the frontend printed it: a key drawn by `Key` and a name drawn by `Hash`
reach the attacker through no output; a name drawn by `Send` through `Send`'s output, at the
position of `~s`. -/
example : registry_exposureTable =
    [⟨.name Key, []⟩, ⟨.name Send, [(Send, .mvar ⟨0⟩)]⟩, ⟨.name Hash, []⟩] := rfl

/-- The heads the analysis reads as argument-wise: the carrier's, and the head of a ground
equation the open table closes, of which this model has none… -/
example : registry_exposureArgwise =
    groundArgwise (Tamalean.Metatheory.Theories.Multiset.rtheory Fun.mun) destructors registry.theory.argwise := rfl

example : ∀ f, registry_exposureArgwise f = registry.theory.argwise f :=
  GTermSignature.forall_of_funSymbols
    (p := fun f => registry_exposureArgwise f = registry.theory.argwise f) (by decide +kernel)

/-- …with the law the analysis takes at them. -/
example : ArgwiseExposure registry.theory registry_exposureArgwise registry_exposureOpen :=
  registry_argwiseExposure

/-- The table is the analysis's, which the kernel checked when the model was read, at the
positions the analysis followed, which the frontend emitted with it… -/
example : TableValid registry_exposureArgwise registry_exposureOpen [Fun.mun] registry.rules
    registry_exposureTable := registry_exposureTable_valid

example : tableValidAt registry_exposureArgwise registry_exposureOpen [Fun.mun] registry.rules
    registry_exposureTable registry_exposureFollowed = true := by decide +kernel

/-- …which are the clean positions the analysis computes… -/
example : registry_exposureFollowed = registry_exposureTable.map (fun e =>
    cleanPositions registry_exposureArgwise registry_exposureOpen [Fun.mun] e.target
      registry.rules) := by decide +kernel

/-- …and the analysis's own computation gives the table. -/
example : (exposureTable registry_exposureArgwise registry_exposureOpen [Fun.mun]
      registry.rules).map (fun e => ([Key, Send, Hash].map e.target.isName, e.sites)) =
    registry_exposureTable.map (fun e => ([Key, Send, Hash].map e.target.isName, e.sites)) := by
  decide +kernel

/-! ## Secrecy -/

/-- **The key is secret**: `Key` draws it, `Send` only encrypts under it, and the key of an
encryption is no open position.  The table has no output for it, so its `KU` has no case. -/
theorem key_secret : Lemmas.key_secret := by
  certify

/-- **A name sent only inside a hashed multiset is secret**: `h(~n ++ 'a')` hides the union. -/
theorem hashed_secret : Lemmas.hashed_secret := by
  certify

/--
info: certify: plan of 4 nodes, no leaf, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
example : Lemmas.key_secret := by
  certify

/-- **A name sent only under a secret key is secret**: `secret_s`, which Tamarin verifies, the
name sent only as `senc(~s ++ 'a', k)`.  The exposure analysis is of the positions a
deconstruction can bring to the root, and the message of an encryption is one, so its one case
for `KU(~s)` is that `Send` sent the encryption: as a graph source, a `coerce` of `~s` whose
`KD` premise is open, and the step of `Send` before it.  The search solves the premise by a
chain from a received output, which reaches `~s` only through the decryption, whose key `k`
stays secret.  The fact-form source this restates said only that `Send` sent it, which no
trace could be built from, and `certify` stopped there. -/
theorem secret_s : Lemmas.secret_s := by
  certify

end MultisetSecrecy

/-! ## A protocol rule that takes a union apart -/

tamarin_theory_file "../Spthy/spthy/multiset_forward.spthy"

namespace MultisetForward

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure
  Tamalean.Engine.Refutation.Interactive

/-- `Forward` is `[In(x ++ y)] --> [Out(x)]`.  With the model's union symbol, the `x` it sends is
a site of what it received: a back-edge, as at the attacker's union deconstruction… -/
example : classify registry.theory.argwise registry_exposureOpen [Fun.mun] [] (.name Key) Forward
    ⟨0⟩ = .backEdge := by decide

/-- …and without it, the output would be one through which any name can reach the attacker. -/
example : classify registry.theory.argwise registry_exposureOpen [] [] (.name Key) Forward ⟨0⟩
    = .terminal := by decide

/-- So the key, which `Key` sends under a hash only, reaches the attacker through no output. -/
example : registry_exposureTable = [⟨.name Key, []⟩] := rfl

/-- **The key is secret**, which Tamarin verifies: what `Forward` sends, the attacker sent. -/
theorem key_secret : Lemmas.key_secret := by
  certify

end MultisetForward

/-! ## What the analysis rejects -/

namespace MultisetSecrecy

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure

/-- **Without the union symbol the check fails**, at the union deconstruction alone, for every
rule that draws a name… -/
example : [Key, Send, Hash].map (fun Rs =>
    (registry.rules.filter fun r => !ruleCheck registry.theory.argwise registry_exposureOpen []
      (cleanPositions registry.theory.argwise registry_exposureOpen [] (.name Rs) registry.rules)
        (.name Rs) r).map
      (·.name)) = [["d_mun"], ["d_mun"], ["d_mun"]] := by decide +kernel

/-- …so the analysis has no entry, and gives the model no source. -/
example : exposureTable registry.theory.argwise registry_exposureOpen [] registry.rules = [] := by
  decide +kernel

end MultisetSecrecy

/-!
The check follows a union at the symbols it is given, and what makes that sound is the law the
sources take for them (`UnionExposure`).  A symbol with cancellation has no such law: under xor,
`~n ⊕ ~n` is `zero`, which exposes nothing, while `~n` exposes itself.
-/

open Tamalean.Engine.Frontend in
tamarin_theory XorNoUnion
builtins: xor
rule R:
  [ Fr(~n) ]
  -->
  [ Out(~n ⊕ 'a') ]
end

namespace XorNoUnion

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure

/-- The open positions of the model's carrier: both arguments of xor among them. -/
def xorOpen : OpenTable protocolSig :=
  theoryOpen (Tamalean.Metatheory.Theories.Xor.rtheory (TSig := protocolSig.toGTermSignature) Fun.xor
    Fun.zero) destructors

example : xorOpen Fun.xor 0 2 = true ∧ xorOpen Fun.xor 1 2 = true := by decide

/-- **xor is no union**: the converse law fails for it. -/
theorem xor_noUnion : ¬ UnionExposure registry.theory xorOpen [Fun.xor] := by
  intro h
  have := h Fun.xor (by simp) 0 (.fresh 0) (.fresh 0) (.inl (by decide +kernel))
  revert this
  decide +kernel

end XorNoUnion

/-! ## With a ground equation

A multiset model with a ground equation (`signing`'s `verify(sign(m, k), m, pk(k)) = true`) has
its carrier the multiset theory with its destructor and ground equations in one layer
(`equationRules`), and the exposure source over that carrier.

The model's carrier is not argument-wise at `verify`, which the ground equation rewrites, so the
analysis would open every position of `verify`.  But no position of `verify` is open, and the
normal form of a `verify` application exposes no name whether the equation applies (`true`) or
not (the application itself).  So the analysis reads `verify` as argument-wise with its positions
closed (`Exposure.groundArgwise`, `Exposure.argwiseExposure_groundArgwise`), as it reads a
constructor. -/

open Tamalean.Engine.Frontend in
tamarin_theory GroundUnion
builtins: multiset, signing
rule S:
  [ Fr(~k), Fr(~m) ]
  --[ Signed(~k) ]->
  [ Out(sign(~m, ~k) ++ pk(~k)) ]

rule V:
  [ Fr(~n) ]
  --[ Checked(~n) ]->
  [ Out(verify(~n, 'a', pk('b'))) ]
end

namespace GroundUnion

open Tamalean.Metatheory Tamalean.Engine Tamalean.Metatheory.Exposure Tamalean.Engine.Exposure
  Tamalean.Engine.Refutation.Interactive

/-- The model has the source, with its certificate. -/
example : Refutation.Checker.CertifiedGraphSources registry [registry_exposureGraphSource] :=
  inferInstance

/-- The model's open table is that of its layer with the ground equation, which opens what the
layer without it opens: a ground equation projects nothing. -/
example : registry_exposureOpen =
    theoryOpen (Tamalean.Metatheory.Theories.Multiset.rtheory Fun.mun) equationRules := rfl

example : [registry_exposureOpen Fun.verify 0 3, registry_exposureOpen Fun.verify 1 3,
    registry_exposureOpen Fun.verify 2 3] = [false, false, false] := by decide

/-- `verify` is no argument-wise head of the model's carrier, but the analysis reads it as one… -/
example : [registry.theory.argwise Fun.verify, registry_exposureArgwise Fun.verify] =
    [false, true] := by decide

/-- …by the law of the reading, which the model's carrier has. -/
example : ArgwiseExposure registry.theory registry_exposureArgwise registry_exposureOpen :=
  registry_argwiseExposure

/-- `S` and `V` draw names, and none reaches the attacker through an output: a signature hides
its message (`signing` has no equation that extracts it), `pk` its key, and `verify` all its
arguments. -/
example : registry_exposureTable.map (fun e => ([S, V].map e.target.isName, e.sites.map (·.2))) =
    [([true, false], []), ([false, true], [])] := by decide

/-- Reading the carrier's argument-wise heads alone, the analysis would open `verify`'s positions,
and `V`'s output would be one through which `~n` reaches the attacker. -/
example : (exposureTable registry.theory.argwise registry_exposureOpen [Fun.mun]
      registry.rules).map (fun e => ([S, V].map e.target.isName, e.sites.map (·.2))) =
    [([true, false], []), ([false, true], [.mvar ⟨0⟩])] := by decide +kernel

/-- **The signing key is secret**, over the model, by bare `certify`: the model's source has no
output for it, so its `KU` has no case. -/
theorem key_secret :
    model.Holds (tamarinFormula All k #i. Signed(k) @ #i ==> not (Ex #j. K(k) @ #j)) := by
  certify

/-- **A name sent only under `verify` is secret**, over the model, the same way. -/
theorem n_secret :
    model.Holds (tamarinFormula All n #i. Checked(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify

/--
info: certify: plan of 4 nodes, no leaf, 0 eager splits, 0 merges, checked over non-redundant traces
---
info: certify: census: solveAction 3, openExistsAction 1; 0 substitute steps right after a source case or table entry; 0 nodes below a fresh name's source, 0 of them below a freshUnique at its case
-/
#guard_msgs in
set_option tamalean.certifyStats true in
example : model.Holds (tamarinFormula All n #i. Checked(n) @ #i ==> not (Ex #j. K(n) @ #j)) := by
  certify

end GroundUnion

/-! ## Axioms -/

/--
info: 'Tamalean.Test.Sources.MultisetSecrecy.key_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MultisetSecrecy.key_secret

/--
info: 'Tamalean.Test.Sources.MultisetSecrecy.hashed_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MultisetSecrecy.hashed_secret

/--
info: 'Tamalean.Test.Sources.MultisetSecrecy.secret_s' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MultisetSecrecy.secret_s

/--
info: 'Tamalean.Test.Sources.MultisetForward.key_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MultisetForward.key_secret

/--
info: 'Tamalean.Test.Sources.GroundUnion.key_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GroundUnion.key_secret

/--
info: 'Tamalean.Test.Sources.GroundUnion.n_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GroundUnion.n_secret

/--
info: 'Tamalean.Metatheory.Exposure.argwiseExposure_groundArgwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Exposure.argwiseExposure_groundArgwise

/--
info: 'Tamalean.Metatheory.Exposure.strictSites_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Exposure.strictSites_sound

/--
info: 'Tamalean.Metatheory.Exposure.graphSource_extendsOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Exposure.graphSource_extendsOn

/--
info: 'Tamalean.Engine.GTheory.UnionCarrier.unionExposure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Engine.GTheory.UnionCarrier.unionExposure

/--
info: 'Tamalean.Metatheory.Theories.Multiset.unionExposure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Metatheory.Theories.Multiset.unionExposure

/--
info: 'Tamalean.Test.Sources.MultisetSecrecy.registry_exposureTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MultisetSecrecy.registry_exposureTable_valid

end Tamalean.Test.Sources
