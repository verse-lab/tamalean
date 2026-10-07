import Tamalean.Core
import Tamalean.Theories.Multiset
import Tamalean.Theories.Xor
import Tamalean.Engine.Tactics.RefutationInteractive

/-!
# The default sources of a model over multiset union

The frontend gives a model under `builtins: multiset` the sources of the exposure analysis
(`Exposure.tableSources`, `emitExposureSources`): for the `KU` of a fresh name that a protocol
rule drew, the outputs through which the name can reach the attacker.  The analysis follows a
name through every rule, the attacker's union deconstruction `[KD(x ++ y)] --> [KD(x)]`
included, by the converse of the carrier's exposure law at the union
(`Exposure.UnionExposure`, `Tamalean/Theories/Multiset/Exposure.lean`).

The models are `spthy/multiset_secrecy.spthy` and `spthy/multiset_forward.spthy`, read as
written.  `tamarin-prover` 1.10.0 on them:

    multiset_secrecy:  key_secret (all-traces): verified (2 steps)
                       hashed_secret (all-traces): verified (2 steps)
                       secret_s (all-traces): verified (4 steps)
    multiset_forward:  key_secret (all-traces): verified (2 steps)

What is checked here:

* what the frontend registers: the open table, the carrier's two laws, the table of the analysis
  as data with the kernel's check of it, the default sources and their covering certificate;
* `key_secret` and `hashed_secret`, proved by bare `certify`: a key that only encrypts, and a
  name sent only inside a hashed multiset, have no output through which they reach the attacker;
* `secret_s`, which Tamarin verifies and `certify` does not prove: the name is sent inside a
  multiset encrypted under a secret key.  The analysis names that output, since a decryption
  brings the name out, and does not ask for the key.  A source that follows the deconstruction
  under the key is what the derived sources of a model without an equational builtin have
  (`KeyedExtraction`), and those are stated for a carrier without union deconstruction;
* a protocol rule that takes a union apart (`Forward`): with the model's union symbol its output
  is a back-edge to its input, and the key's secrecy is proved; without, it would be an output
  through which every name can reach the attacker;
* that the analysis still rejects what it must: without the union symbol the check fails at the
  union deconstruction, and xor has no such law, so its symbol is no union symbol;
* a multiset model with a ground equation: the model without it has the sources;
* the proofs' axioms.
-/

namespace Tamalean.Test.Sources

tamarin_theory_file "../Spthy/spthy/multiset_secrecy.spthy"

namespace MultisetSecrecy

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Interactive

/-! ## What the frontend registers -/

/-- The default sources are the one exposure source, which matches every `KU` fact and refines
the `KU` of a fresh name that a protocol rule drew… -/
example : DefaultSources.sources (registry := registry) = [registry_exposureSource] := rfl

example : registry_exposureSource =
    tableSources registry registry_exposureOpen registry_exposureLaw registry_unionExposure
      registry_constsFixed registry_freshPayload registry_frFromFresh registry_exposureTable
      registry_exposureTable_valid := rfl

/-- …with their covering certificate. -/
example : CertifiedSources [registry_exposureSource] := inferInstance

/-- The open positions: both arguments of the union, the message of an encryption, which
`sdec` projects, and both components of a pair; the key of an encryption and the argument of a
hash are closed. -/
example : registry_exposureOpen =
    theoryOpen (RTheory.ofAC (AC.acSpec₁ Fun.mun)) destructors := rfl

example :
    [registry_exposureOpen Fun.mun 0 2, registry_exposureOpen Fun.mun 1 2,
      registry_exposureOpen Fun.senc 0 2, registry_exposureOpen Fun.pair 0 2,
      registry_exposureOpen Fun.pair 1 2] = [true, true, true, true, true] ∧
    [registry_exposureOpen Fun.senc 1 2, registry_exposureOpen Fun.h 0 1] = [false, false] := by
  decide

/-- The carrier's two laws, from the multiset theory's package. -/
example : ExposureLaw registry.theory registry_exposureOpen := registry_exposureLaw
example : UnionExposure registry.theory registry_exposureOpen unionSymbols :=
  registry_unionExposure

/-- **The table**, as the frontend printed it: a key drawn by `Key` and a name drawn by `Hash`
reach the attacker through no output; a name drawn by `Send` through `Send`'s output, at the
position of `~s`. -/
example : registry_exposureTable =
    [⟨Key, []⟩,
     ⟨Send, [(Send, .func .senc [.func .mun [.metaVar ⟨0⟩, .concrete (.const "a")],
        .metaVar ⟨1⟩], ⟨0⟩)]⟩,
     ⟨Hash, []⟩] := rfl

/-- It is the analysis's, which the kernel checked when the model was read… -/
example : registry_exposureTable.all
    (entryValid registry.theory.argwise registry_exposureOpen unionSymbols registry.rules) =
      true := registry_exposureTable_valid

/-- …and the analysis's own computation gives it. -/
example : (exposureTable registry.theory.argwise registry_exposureOpen unionSymbols
      registry.rules).map (fun e => (e.rule, e.sites)) =
    registry_exposureTable.map (fun e => (e.rule, e.sites)) := by decide +kernel

/-! ## Secrecy -/

set_option maxRecDepth 8000 in
/-- **The key is secret**: `Key` draws it, `Send` only encrypts under it, and the key of an
encryption is no open position.  The table has no output for it, so its `KU` has no case. -/
theorem key_secret : Lemmas.key_secret := by
  certify

set_option maxRecDepth 8000 in
/-- **A name sent only inside a hashed multiset is secret**: `h(~n ++ 'a')` hides the union. -/
theorem hashed_secret : Lemmas.hashed_secret := by
  certify

/--
info: certify: plan of 4 nodes, no leaf, 0 eager splits, 0 merges, checked over non-redundant traces
-/
#guard_msgs in
set_option maxRecDepth 8000 in
set_option tamalean.certifyStats true in
example : Lemmas.key_secret := by
  certify

/-!
`secret_s` is true, and Tamarin verifies it: the name is sent only as
`senc(~s ++ 'a', k)` under a key that stays secret.  `certify` does not prove it.  The exposure
analysis is of the positions a deconstruction can bring to the root, and the message of an
encryption is one, so its one case for `KU(~s)` is that `Send` sent the encryption; it does not
ask for the key.  Nothing contradicts that case, and no trace can be built from it either: the
case records no derivation.  So the search ends with the leaf that has that case, whose other
goal the chase bound withholds, and the report names the case: the leaf is not solved, since
the attacker's `KU(~s)` is solved there only by a case that records no derivation.
-/

/--
error: certify: unverifiable: KU(~?0) at #2 was solved by the case "Send outputs it" of the source refinement for KU(?0) (#1 of the 1 in use), which records no derivation
  no trace can be built from this leaf, and it is no attack
attack extraction: no trace could be built from this leaf: the step at #2 (isend): unverifiable: KU(~0) at #2 was solved by the source case "Send outputs it", which records no derivation
-/
#guard_msgs (substring := true) in
set_option maxRecDepth 8000 in
example : Lemmas.secret_s := by
  certify

end MultisetSecrecy

/-! ## A protocol rule that takes a union apart -/

tamarin_theory_file "../Spthy/spthy/multiset_forward.spthy"

namespace MultisetForward

open Tamalean.Core Tamalean.Core.Exposure Tamalean.Core.Refutation.Interactive

/-- `Forward` is `[In(x ++ y)] --> [Out(x)]`.  With the model's union symbol, the `x` it sends is
a site of what it received: a back-edge, as at the attacker's union deconstruction… -/
example : classify registry.theory.argwise registry_exposureOpen unionSymbols [] Key Forward ⟨0⟩
    = .backEdge := by decide

/-- …and without it, the output would be one through which any name can reach the attacker. -/
example : classify registry.theory.argwise registry_exposureOpen [] [] Key Forward ⟨0⟩
    = .terminal := by decide

/-- So the key, which `Key` sends under a hash only, reaches the attacker through no output. -/
example : registry_exposureTable = [⟨Key, []⟩] := rfl

set_option maxRecDepth 8000 in
/-- **The key is secret**, which Tamarin verifies: what `Forward` sends, the attacker sent. -/
theorem key_secret : Lemmas.key_secret := by
  certify

end MultisetForward

/-! ## What the analysis rejects -/

namespace MultisetSecrecy

open Tamalean.Core Tamalean.Core.Exposure

/-- **Without the union symbol the check fails**, at the union deconstruction alone, for every
rule that draws a name… -/
example : [Key, Send, Hash].map (fun Rs =>
    (registry.rules.filter fun r => !ruleCheck registry.theory.argwise registry_exposureOpen []
      (cleanPositions registry.theory.argwise registry_exposureOpen [] Rs registry.rules) Rs r).map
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

open Tamalean.Core.Frontend in
tamarin_theory XorNoUnion
builtins: xor
rule R:
  [ Fr(~n) ]
  -->
  [ Out(~n ⊕ 'a') ]
end

namespace XorNoUnion

open Tamalean.Core Tamalean.Core.Exposure

/-- The open positions of the model's carrier: both arguments of xor among them. -/
def xorOpen : OpenTable protocolSig :=
  theoryOpen (Tamalean.Theories.Xor.xorTheory (TSig := protocolSig.toGTermSignature) Fun.xor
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
two registries with the same rules.  The carrier's laws are stated for the builtin with
destructor equations, which is the carrier of the model without its ground equations: that
registry has the sources, and the other records why it has none. -/

open Tamalean.Core.Frontend in
tamarin_theory GroundUnion
builtins: multiset, signing
rule S:
  [ Fr(~k), Fr(~m) ]
  --[ Signed(~k) ]->
  [ Out(sign(~m, ~k) ++ pk(~k)) ]
end

namespace GroundUnion

open Tamalean.Core Tamalean.Core.Exposure

example : DefaultSources.sources (registry := baseRegistry) = [baseRegistry_exposureSource] := rfl

example : CertifiedSources [baseRegistry_exposureSource] := inferInstance

/-- `S` draws two names, and neither reaches the attacker through an output: a signature hides
its message (`signing` has no equation that extracts it) and `pk` its key. -/
example : baseRegistry_exposureTable.map (fun e => (e.rule.name, e.sites.map (·.2.2))) =
    [("S", [])] := by decide

example : DefaultSources.sources (registry := registry) = [] := rfl

example : SourcesDiagnostic.why (registry := registry) =
    "the exposure analysis's laws are stated for the builtin with destructor equations, and this \
      carrier has a layer of ground equations on top; `baseRegistry`, the model without them, \
      has the sources" := rfl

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
info: 'Tamalean.Test.Sources.MultisetForward.key_secret' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MultisetForward.key_secret

/--
info: 'Tamalean.Core.Exposure.strictSites_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Exposure.strictSites_sound

/--
info: 'Tamalean.Core.Exposure.tableSources_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.Exposure.tableSources_sound

/--
info: 'Tamalean.Core.GTheory.UnionCarrier.unionExposure' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Core.GTheory.UnionCarrier.unionExposure

/--
info: 'Tamalean.Theories.Multiset.unionExposure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tamalean.Theories.Multiset.unionExposure

/--
info: 'Tamalean.Test.Sources.MultisetSecrecy.registry_exposureTable_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MultisetSecrecy.registry_exposureTable_valid

end Tamalean.Test.Sources
