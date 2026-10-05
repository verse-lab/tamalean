import Tamalean.Core
import Tamalean.Core.Normalized.Origination
import Tamalean.Engine.Tactics.Tactic
import Tamalean.Examples.Minimal.Pattern

/-!
# MinimalPSK: the registry and its equational carrier

Facts about MinimalPSK's generated registry that the source lemmas and the certified proofs use:
the registry as an explicit rule list (`registry_rules`), the carrier's properties
(`theory_opaque`, `theory_constructorStructural`, `normTerm_destructorFree`), `simp` lemmas for
its normalizer, and `psk_sources`, the registry scan behind the hand-proved source lemmas.
It also states nonce secrecy (`nonceSecrecyProperty`), which the certified proofs, the tutorial
and the tests prove.
The protocol's security lemmas are proved by `certify` in `CertifiedProofs.lean`.
-/

namespace Tamalean.Examples.Minimal.Properties

open Tamalean.Core Tamalean.Examples.Minimal.MinimalPSK Tamalean.Examples.Minimal.Pattern

/-- The registry, as an explicit list of its 21 rules (the generated
construction/destruction rules unfolded). -/
lemma registry_rules :
    registry.rules =
      [AttackerRules.fr protocolSig, AttackerRules.coerce protocolSig,
       AttackerRules.pub protocolSig, AttackerRules.genFresh protocolSig,
       AttackerRules.isend protocolSig, AttackerRules.irecv protocolSig,
       AttackerRules.iequality protocolSig,
       ⟨AttackerRules.kuApplyRule protocolSig .h, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .h rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .senc, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .senc rfl⟩,
       ⟨AttackerRules.kuApplyRule protocolSig .pair, .attacker,
        AttackerRules.kuApplyRule_valid protocolSig .pair rfl⟩,
       AttackerRules.kdApply protocolSig fstAxiom,
       AttackerRules.kdApply protocolSig sndAxiom,
       AttackerRules.kdApply protocolSig sdecAxiom,
       registerPsk, revealPsk, initA, initB, i1Send, r1Receive, b2Send,
       a2Receive] := rfl

/-! ## The registry's equational carrier

MinimalPSK's `equations:` are no longer only attacker rewrite rules: they are folded into
the registry's equational theory (`RTheory.withDestructors` over the empty base), so the
carrier is `GTheory.ofRTheoryCS rtheory _`, not `GTheory.free`.  Two consequences run
through everything below:

* `sdec(senc(m, k), k)` really does normalize to `m`, so normalization is *not* the
  identity;
* but the carrier is `constructorStructural`: it fixes both kinds of atom and descends
  argument-wise through every constructor, hence *is* the identity on destructor-free
  terms — and every term a trace ever exhibits is destructor-free.

The `@[simp]` block below is that structural law, spelled out at MinimalPSK's own symbols.
Each equation holds by `rfl` (the normalizer computes past a constructor head), which is
what lets the registry scans below run exactly as they did under the free theory, with
`normTerm` pushed down to the valuation's leaves instead of vanishing. -/

lemma theory_opaque :
    ∀ f : protocolSig.FunSym, protocolSig.isDestructor f = false → rtheory.isOpaque f = true := by
  intro f hf
  cases f <;> first | rfl | exact absurd hf (by decide)

@[simp] lemma registry_theory :
    registry.theory = GTheory.ofRTheoryCS rtheory theory_opaque := rfl

/-- The carrier's normalizer is structural: `GTheory.ConstructorStructural`, hence the
identity on every destructor-free term. -/
lemma theory_constructorStructural : registry.theory.ConstructorStructural :=
  GTheory.ofRTheoryCS_structural rtheory theory_opaque

theorem normTerm_destructorFree {t : Term} (ht : t.constructorOnly = true) :
    registry.theory.normTerm t = t :=
  GTheory.ConstructorStructural.normTerm_id _ theory_constructorStructural t ht

section Normalizer

/-- After `registry_theory` and the core's `GTheory.ofRTheoryCS_normTerm`, the normalizer
`simp` is left with.  Written out rather than abbreviated so the equations below are
literally in `simp`-normal form. -/
local macro "NT" : term => `(GTheory.ofRTheory rtheory)

-- The atoms are fixed …
@[simp] lemma normTerm_const (c : String) :
    (NT).normTerm (.const c) = .const c := rfl
@[simp] lemma normTerm_fresh (k : Nat) :
    (NT).normTerm (.fresh k) = .fresh k := rfl

-- … and the normalizer descends argument-wise through each of the three constructors.
@[simp] lemma normTerm_pair (a b : Term) :
    (NT).normTerm (.func .pair [a, b]) = .func .pair [(NT).normTerm a, (NT).normTerm b] := rfl
@[simp] lemma normTerm_senc (m k : Term) :
    (NT).normTerm (.func .senc [m, k]) = .func .senc [(NT).normTerm m, (NT).normTerm k] := rfl
@[simp] lemma normTerm_h (a : Term) :
    (NT).normTerm (.func .h [a]) = .func .h [(NT).normTerm a] := rfl

-- Facts and actions normalize term-wise.
@[simp] lemma normFact_In (t : Term) : (NT).normFact (.In t) = .In ((NT).normTerm t) := rfl
@[simp] lemma normFact_Out (t : Term) : (NT).normFact (.Out t) = .Out ((NT).normTerm t) := rfl
@[simp] lemma normFact_Fr (t : Term) : (NT).normFact (.Fr t) = .Fr ((NT).normTerm t) := rfl
@[simp] lemma normFact_KD (t : Term) : (NT).normFact (.KD t) = .KD ((NT).normTerm t) := rfl
@[simp] lemma normFact_KU (t : Term) : (NT).normFact (.KU t) = .KU ((NT).normTerm t) := rfl
@[simp] lemma normFact_ProtoFact (s : Fact) (args : List Term) :
    (NT).normFact (.ProtoFact s args) = .ProtoFact s (args.map (NT).normTerm) := rfl

@[simp] lemma normAction_Fresh (t : Term) :
    (NT).normAction (.Fresh t) = .Fresh ((NT).normTerm t) := rfl
@[simp] lemma normAction_K (t : Term) : (NT).normAction (.K t) = .K ((NT).normTerm t) := rfl
@[simp] lemma normAction_KU (t : Term) : (NT).normAction (.KU t) = .KU ((NT).normTerm t) := rfl
@[simp] lemma normAction_ProtoAction (a : Action) (args : List Term) :
    (NT).normAction (.ProtoAction a args) = .ProtoAction a (args.map (NT).normTerm) := rfl

/-! The same normalizer has three spellings — the carrier's field, the rewrite theory's
`rNorm`, and the raw `Normalization.norm` that unification produces when it reduces a
normalized action to whnf.  These pull the other two back to the carrier's. -/

lemma rNorm_eq (t : Term) : rtheory.rNorm t = (NT).normTerm t := rfl

lemma normTop_eq (t : Term) : Normalization.norm rtheory.top t = (NT).normTerm t := rfl

end Normalizer

/-- Registry scan with this protocol's rule definitions in the simp set. -/
macro "psk_sources " hmem:ident htheory:ident hpat:ident : tactic =>
  `(tactic| tamarin_sources registry_rules $hmem $htheory $hpat
      [AttackerRules.fr, AttackerRules.coerce, AttackerRules.pub,
       AttackerRules.genFresh, AttackerRules.isend, AttackerRules.irecv,
       AttackerRules.iequality, AttackerRules.kuApplyRule, AttackerRules.kdApply,
       AttackerRules.kdApplyRule, AttackerRules.x, fstAxiom, sndAxiom, sdecAxiom,
       registerPsk, registerPskRule, revealPsk, revealPskRule, initA, initARule,
       initB, initBRule, i1Send, i1SendRule, r1Receive, r1ReceiveRule,
       b2Send, b2SendRule, a2Receive, a2ReceiveRule,
       registry_theory, GActionPattern.eval, GFactPattern.eval, mv, pairP, sencP,
       hashP, constP])

/-- The first secrecy target for the refutation checker.  It deliberately uses
the protocol's actual compromise signal: learning a secret nonce is permitted
only when some `Reveal(X)` occurred. -/
def nonceSecrecyWoHonestyProperty : Prop :=
  tamarinProperty
    All A B s #i.
    Secret(A, B, s) @ #i
      ==> not (Ex #j. K(s) @ #j)
        | (Ex X #r. Reveal(X) @ #r)

/-- The stronger original `minimal.spthy` escape remains representable; after
the simple secrecy theorem it additionally needs to connect the revealed agent
to an `Honest` action at the secret event. -/
def nonceSecrecyProperty : Prop :=
  tamarinProperty
    All A B s #i.
    Secret(A, B, s) @ #i
      ==> not (Ex #j. K(s) @ #j)
        | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i)

end Tamalean.Examples.Minimal.Properties
