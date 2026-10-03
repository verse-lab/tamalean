import Tamalean.Engine.Proof.Checker.Refutation
import Tamalean.Engine.Tactics.RefutationTactic
import Tamalean.Engine.Tactics.RefutationInteractive
import Tamalean.Core.Proof.Checker.RefutationCheckerSound
import Tamalean.Core.Proof.Sources.ConsumeBridgeSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Proof.Sources.SourceSetsSound
import Tamalean.Core
import Tamalean.Examples.Minimal.Pattern
import Tamalean.Examples.Minimal.Properties
import Tamalean.Examples.Minimal.NonceSources

/-!
# Hand-written refutation plans, replayed against the existing Tamarin lemmas

This validates the refutation framework (`Tamalean.Core.Refutation`) end-to-end, first on
`register_fresh_unique`, the depth-0 collision.  We (a) write the `Plan` value the solver would emit, and (b) *replay*
it by hand — applying each reduction's verified lemma and closing with `contra` —
showing the reduction/closer vocabulary composes into a real proof.  The interpreter
tactic will later mechanise exactly this replay.

`Register(a,b,n)@i & Register(c,d,n)@j ⟹ #i = #j`.  Negated: adds `#i ≠ #j` as a
hypothesis.
Plan: `consumes` on each `Register` (each emitter — only `registerPsk` — consumes
`Fr n`), `freshUnique n` (both consume the same `Fr n`, so the steps coincide),
then `contra` (`#i = #j` vs `#i ≠ #j`).
-/

namespace Tamalean.Examples.Minimal.RefutationPlans

open Tamalean.Core Tamalean.Core.Refutation.Checker Tamalean.Examples.Minimal.MinimalPSK
  Tamalean.Examples.Minimal.Pattern Tamalean.Examples.Minimal.NonceSources

/- Every bare `check`/`check_open` in this file replays a plan that was synthesized against
**raw sources** (`[]` refinements).  Bare tactics resolve the registry's `DefaultSources`
instance, and the frontend registers derived sources for every model (`MinimalPSK.lean`), so
this file restores the raw sources locally, at a priority above the frontend's.  The tripwire
`rfl` checks that the bare tactics below see them. -/
local instance (priority := high) : DefaultSources registry := ⟨[]⟩

example : (Tamalean.Core.DefaultSources.sources : List (SourceRefinement registry)) = [] := rfl

/-- `Register(a,b,n)` as a pattern, `a=?0, b=?1, n=?2`. -/
def regQ_ab : GActionPattern protocolSig := .ProtoAction .Register [mv 0, mv 1, mv 2]

/-- `Register(c,d,n)` as a pattern, sharing `n=?2`, with `c=?3, d=?4`. -/
def regQ_cd : GActionPattern protocolSig := .ProtoAction .Register [mv 3, mv 4, mv 2]

/-- The refutation **plan** for `register_fresh_unique` (the solver's target output).
Linear: two `consumes` reductions surfacing `Fr n ∈ premise` at `i` and `j`, then
`freshUnique` adding `#i = #j`, then `contra`. -/
def registerPlan : Refutation.Plan protocolSig :=
  .reduce (.consumes regQ_ab (.Fr (mv 2)) 3)
    [.reduce (.consumes regQ_cd (.Fr (mv 2)) 5)
      [.reduce (.freshUnique (mv 2)) []]]

/-- **Replaying `registerPlan` by hand** through the framework's verified
reduction/closer lemmas — `actionConsumesFactCS_sound` (the `consumes` reduction),
`fresh_consumed_unique` (the `freshUnique` reduction), `omega`-via-`exact` (the
`contra` closer). No new infrastructure: the refutation vocabulary alone proves it.

MinimalPSK's carrier folds the model's `equations:` in, so normalization is not the
identity and the *legacy* identity-gated bridge no longer applies; the theory-aware
`actionConsumesFactCS_sound` does (same scan, the conditional law in place of the flag).
The consumed fact it surfaces is the normalized one, `Fr(normTerm n)` — all a collapsing
carrier pins — which is exactly what `fresh_consumed_unique` needs, at that term. -/
theorem register_fresh_unique_refute :
    tamarinCheckerProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  intro a b c d n i j dt htr hfu hAnd
  obtain ⟨hi, hj⟩ := hAnd
  set qv : protocolSig.TermValuation := fun id => [a, b, n, c, d].getD id.val (.const "")
    with hqv
  -- view the two observations as `regQ_*.eval qv`
  have hAi : regQ_ab.eval qv = GAction.ProtoAction Action.Register [a, b, n] := by
    simp [regQ_ab, GActionPattern.eval, GTermPattern.eval, mv, qv]
  have hAj : regQ_cd.eval qv = GAction.ProtoAction Action.Register [c, d, n] := by
    simp [regQ_cd, GActionPattern.eval, GTermPattern.eval, mv, qv]
  rw [← hAi] at hi
  rw [← hAj] at hj
  -- the checker's own reading of an observation *is* `evalT` of the query pattern
  have hi' : dt.actionAtIdx (regQ_ab.evalT registry.theory qv) i := hi
  have hj' : dt.actionAtIdx (regQ_cd.evalT registry.theory qv) j := hj
  -- `consumes` ×2 : each `Register` emitter consumes `Fr n` (linear)
  have hci := actionConsumesFactCS_sound registry (A := regQ_ab) (L := .Fr (mv 2)) (off := 3)
    (by decide) (by decide) (by decide) htr qv hi'
  have hcj := actionConsumesFactCS_sound registry (A := regQ_cd) (L := .Fr (mv 2)) (off := 5)
    (by decide) (by decide) (by decide) htr qv hj'
  rw [GFactPattern.evalT_freshVal registry.theory (by decide)] at hci
  rw [GFactPattern.evalT_freshVal registry.theory (by decide)] at hcj
  have hFr : (GFactPattern.Fr (mv 2)).evalT registry.theory
      (fun m => registry.theory.normTerm (qv m))
      = GFact.Fr (registry.theory.normTerm n) := by
    simp [GFactPattern.evalT, GFactPattern.eval, mv, qv, GTheory.normTerm_idempotent]
  rw [hFr] at hci hcj
  -- `freshUnique` : both consume the same `Fr n`, so the steps coincide → `#i = #j`
  -- (`contra` would refute `#i ≠ #j`; here the goal is the equality directly)
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  exact fresh_consumed_unique hwf htr hfu hi'.1 hj'.1 hci hcj

/-!
The **same** collision lemma, this time via the **structural** `checkPlan` /
`checkPlan_sound` (recursion on the `Plan` datatype) replaying the *existing*
`registerPlan` value unchanged.  We negate the goal (`by_contra`), seed the
constraint context with the two observations and the index disequality, realise it
with a single `env` mapping slot `0 ↦ i`, `1 ↦ j`, and let `checkPlan_sound` —
fed `registerPlan` and the `by decide`-rechecked acceptance — derive `False`.
-/
set_option maxRecDepth 8000 in
theorem register_fresh_unique_check :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  check registerPlan

/-!
## A reachability lemma: `running_implies_fresh`

Where `registerPlan` was a *collision* (linear `consumes` ×2 + `freshUnique` +
`contra`), this is the other shape — **reachability** `A@i ⟹ Ex #j. C@j`.  `Fresh(n)` is
MinimalPSK's own action: `i1Send`, the only rule logging `Running("R", "I", …)`, logs
`Fresh(~n)` in the same step, as `I_1_send` does in `minimal.spthy`.  The stored plans that
chased the consumed `Fr n` back to the attacker's `fr` were about the built-in `Fresh` action
that `fr` logs, not about this one, so the lemmas of this section are proved by `certify`.
-/

/-- The `Running("R","I",⟨⟨I,R⟩,n⟩)` antecedent as a pattern, `I=?0, R=?1, n=?2`. -/
def runningQ : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The negated reachability consequent as a pattern: `Fresh(n)`, sharing `n=?2`. -/
def freshC : GActionPattern protocolSig := .ProtoAction .Fresh [mv 2]

set_option maxRecDepth 8000 in
theorem running_implies_fresh_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify

/-!
## Disjunctive consequents

`certify` reflects the whole disjunction and seeds its negated NNF, a conjunction of
the negated disjuncts, in either order. -/

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex #k. Finish() @ #k) := by
  certify

set_option maxRecDepth 8000 in
theorem running_implies_finish_or_fresh_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #k. Finish() @ #k) | (Ex #j. Fresh(n) @ #j) := by
  certify

/-!
## Message-quantified escape and the `nonce_secrecy` formula shape

The escape used by the security lemmas, `Ex X #r. Reveal(X)@r & Honest(X)@i`.  Negating it
changes both existentials to universals and its conjunction to a disjunction of negative
atoms.
-/

private def revealAtEscape : NNFFormula protocolSig :=
  .atom false (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)

private def honestAtAntecedent : NNFFormula protocolSig :=
  .atom false (.action (.ProtoAction .Honest [mv 3]) ⟨0⟩)

private def noRevealHonestEscape : NNFFormula protocolSig :=
  .allM .msg ⟨3⟩ (.allT ⟨1⟩ (.or revealAtEscape honestAtAntecedent))

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_reveal_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j)
          | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify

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

private def nonceKnowledge : NNFFormula protocolSig :=
  .exT ⟨1⟩ (.atom true (.action (.K (mv 2)) ⟨1⟩))

private def noRevealEscape : NNFFormula protocolSig :=
  .allM .msg ⟨3⟩
    (.allT ⟨1⟩ (.atom false
      (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)))

private def nonceSecrecyConsequent : TraceFormula protocolSig :=
  .or
    (.neg (.exT ⟨1⟩ (.action (.K (mv 2)) ⟨1⟩)))
    (.exM .msg ⟨3⟩ (.exT ⟨1⟩
      (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)))

example : nonceSecrecyConsequent.toNNF false =
    .and nonceKnowledge noRevealEscape := by
  rfl

/-!
## Checked nonce secrecy via AND--OR sources

The supplied plan follows protocol provenance explicitly.  The only transitive
attacker step hidden behind a source lemma is the cyclic KD chase.  For an
honestly fresh value `t`, construction knowledge first reduces to `KD(t)`.  Its
two sources are the explicit input case `Out(t)` and the conjunctive destruction
case `Out(senc(<1,t>,k))` plus `KU(k)`.  The responder's accepted first
ciphertext similarly splits into `KD(cipher)` versus attacker construction.
-/

/-- The antecedent action, sharing the secret nonce `?2` with the knowledge query. -/
def secretQ : GActionPattern protocolSig :=
  .ProtoAction .Secret [mv 0, mv 1, mv 2]

private def nonceKQ : GActionPattern protocolSig := .K (mv 2)
private def nonceKUQ : GFactPattern protocolSig := .KU (mv 2)

/-- An `Out(t)` source for an honestly fresh atom has three raw protocol
producers.  Compromise contradicts the no-reveal formula; both honest outputs
are constructor-shaped and contradict freshness. -/
private def closeFreshInputPlan (t : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out t)) []

/-- Close knowledge of a value whose honest freshness consumption is already
present.  `KU(t)` first reduces to `KD(t)`.  The direct `Out(t)` input case is
handled explicitly; the only destructor case carries `t` in a first ciphertext
and also requires `KU(key)`.  Chasing that registered key once more reaches an
`i1Send` freshness consumption of the same value, so `freshUnique` equates it
with the registration step and the distinct rule identities contradict. -/
private def closeFreshKnowledgePlan
    (t key I sid R _nextKey : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU t))
    [.reduce (.producer (.KD t))
      [closeFreshInputPlan t,
       .reduce (.producer (.Out (firstCipherP t key)))
        [.reduce (.producer (.ProtoFact .Setup_I [I, sid, R, key]))
          [.reduce (.producer (.ProtoFact .Psk [I, R, key]))
            [.reduce (.producer (.KU key))
              -- psk KD: single deconstruction-complete source (network output)
              [.reduce (.producer (.KD key))
                [closeFreshInputPlan key]]]]]]]

/-! `actionOrigin secretQ` freshens the hidden session identifier and PSK to
`?5` and `?7`: `?3` belongs to the quantified no-reveal formula, so the current
context ceiling is four and rule parameters are shifted by that offset. -/

private def responderStateQ : GFactPattern protocolSig :=
  .ProtoFact .St_R_1 [mv 0, mv 5, mv 1, mv 7, mv 2]

private def responderSetupQ : GFactPattern protocolSig :=
  .ProtoFact .Setup_R [mv 0, mv 5, mv 1, mv 7]

private def responderPskQ : GFactPattern protocolSig :=
  .ProtoFact .Psk [mv 1, mv 0, mv 7]

private def acceptedFirstCipher : protocolSig.GTermPattern :=
  firstCipherP (mv 2) (mv 7)

private def initiatorStateQ : GFactPattern protocolSig :=
  .ProtoFact .St_I_1 [mv 0, mv 5, mv 1, mv 7, mv 2]

/-- Weak-property psk-knowledge closer: the psk is only ever a key, so its `KD`
has a single deconstruction-complete source.  Unlike `closeFreshKnowledgePlan`
(which is instantiated at a nonce, whose `KD` still splits), this variant is
instantiated at the psk. -/
private def closePskKnowledgeWeakPlan (key : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [.reduce (.producer (.KD key))
      [closeFreshInputPlan key]]

/-- Responder `Secret`: recover the accepted input and registered PSK, then
split construction of the accepted ciphertext into honest replay versus
attacker construction. -/
private def responderNonceSecrecyPlan : Refutation.Plan protocolSig :=
  .reduce (.producer responderStateQ)
    [.reduce (.producer responderSetupQ)
      [.reduce (.producer responderPskQ)
        [.reduce (.producer (.In acceptedFirstCipher))
          [.reduce (.producer (.KU acceptedFirstCipher))
            [-- Coercion: `KD(cipher)` reduces to its exact network output;
             -- the honest replay branch exposes `Fr(s)` and, via `premiseAt`,
             -- pins the extraction key to the replayed sender's psk `?7`.
             .reduce (.producer (.KD acceptedFirstCipher))
              [.reduce (.producer (.Out acceptedFirstCipher))
                [closeFreshKnowledgePlan
                  (mv 2) (mv 7) (mv 8) (mv 9) (mv 10) (mv 14)]],
             -- Attacker construction: `KU(s)` is already present; the new
             -- obligation is the registered session key `KU(?7)`.
             closePskKnowledgeWeakPlan (mv 7)]]]]]

/-- Initiator `Secret`: producing `StI1` directly exposes the nonce's honest
freshness consumption; its `premiseAt` view pins the extraction key to the
session psk `?7`, whose registration is then chased through the initiator's
own setup. -/
private def initiatorNonceSecrecyPlan : Refutation.Plan protocolSig :=
  .reduce (.producer initiatorStateQ)
    [closeFreshKnowledgePlan
      (mv 2) (mv 7) (mv 0) (mv 5) (mv 1) (mv 11)]

/-- Refutation of the negated exact property:
decompose `K(s) ∧ no-Reveal`, open the knowledge witness, convert its `K`
observation to reachable `KU`, then follow the supplied AND--OR source cases. -/
def nonceSecrecyWoHonestyPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and nonceKnowledge noRevealEscape))
    [.reduce (.openExistsAction nonceKnowledge)
      [.reduce (.consumes nonceKQ nonceKUQ 4)
        [.reduce (.actionOrigin secretQ)
          [responderNonceSecrecyPlan, initiatorNonceSecrecyPlan]]]]

def nonceSecrecySeed : Ctx protocolSig :=
  [.observed secretQ ⟨0⟩,
   .formula (.and nonceKnowledge noRevealEscape)]

/-- Kernel computation checks both AND--OR refinements and the explicit plan
which consumes their fact-only cases. -/
example :
    checkPlan registry minimalPSKSources nonceSecrecySeed nonceSecrecyWoHonestyPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- The requested first secrecy theorem, proved by the supplied finite plan and
the certified AND--OR sources. -/
theorem nonce_secrecy_check : nonceSecrecyWoHonestyProperty := by
  unfold nonceSecrecyWoHonestyProperty
  check nonceSecrecyWoHonestyPlan using minimalPSKSources

/-!
## Full nonce secrecy: the `Reveal ∧ Honest` escape

The stronger `minimal.spthy` escape requires the revealed agent to be `Honest`
*at the antecedent timepoint*.  Both `Honest` observations come from the
antecedent step itself (`actionOrigin` surfaces sibling actions).  Wherever a
branch reaches a compromise, the plan ties the revealed psk back to the known
registration: `freshUnique` equates the two registration steps, `stepActionEq`
equates the `Register` agents, and `rewriteObserved` rewrites the `Reveal`
observation to an antecedent agent, which the or-escape closer then matches
against its `Honest` sibling. -/

private def nonceSecrecyFullConsequent : TraceFormula protocolSig :=
  .or
    (.neg (.exT ⟨1⟩ (.action (.K (mv 2)) ⟨1⟩)))
    (.exM .msg ⟨3⟩ (.exT ⟨1⟩
      (.and (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)
        (.action (.ProtoAction .Honest [mv 3]) ⟨0⟩))))

example : nonceSecrecyFullConsequent.toNNF false =
    .and nonceKnowledge noRevealHonestEscape := by
  rfl

private def registerQ (a₁ a₂ key : protocolSig.GTermPattern) :
    GActionPattern protocolSig :=
  .ProtoAction .Register [a₁, a₂, key]

private def revealQ (x : protocolSig.GTermPattern) : GActionPattern protocolSig :=
  .ProtoAction .Reveal [x]

/-- Compromise revealed a registered psk: its registration collides with the
known one (`freshUnique`), the `Register` actions equate the agents
(`stepActionEq`), and the rewritten `Reveal` meets the antecedent's `Honest`
at the or-escape closer. -/
private def revealEscapePlan (a₁ a₂ key f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, key]))
    [.reduce (.freshUnique key)
      [.reduce (.stepActionEq (registerQ a₁ a₂ key) (registerQ f f₁ key))
        [.reduce (.rewriteObserved (revealQ f) f a₁) []]]]

/-- Compromise revealed a structured ciphertext: impossible, since a revealed
value is a registered psk with a fresh payload (fresh-function closer). -/
private def revealCipherPlan (cipher f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, cipher])) []

/-- `Out(t)` for the honest nonce: compromise would make the nonce a registered
psk, colliding its `Fr` with the sender's (`freshUnique` → rule mismatch); the
honest outputs are constructor-shaped and contradict freshness. -/
private def closeFreshNoncePlan (t f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out t))
    [.reduce (.producer (.ProtoFact .Psk [f, f₁, t]))
      [.reduce (.freshUnique t) []]]

/-- `Out(key)` for the session psk: compromise is the genuine escape and is
tied to the antecedent's `Honest`; the honest outputs contradict freshness. -/
private def closeFreshPskPlan (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out key))
    [revealEscapePlan a₁ a₂ key f f₁]

/-- Close knowledge of the session psk `key`, whose registration (with the
`Register(a₁, a₂, key)` observation) is already in the context. -/
private def closePskKnowledgePlan
    (key a₁ a₂ f f₁ _nextKey _g _g₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [.reduce (.producer (.KD key))
      -- the psk is only ever a key: its KD has a single deconstruction-complete
      -- source (a network output, i.e. `Reveal`), so no cipher-extraction branch.
      [closeFreshPskPlan key a₁ a₂ f f₁]]

/-- Strong initiator branch: the nonce chase is pinned to the session psk `?7`;
its registration is chased through the initiator's own setup before closing the
psk's knowledge (escape or collision). -/
private def initiatorNonceSecrecyFullPlan : Refutation.Plan protocolSig :=
  .reduce (.producer initiatorStateQ)
    [.reduce (.producer (.KU (mv 2)))
      [.reduce (.producer (.KD (mv 2)))
        [closeFreshNoncePlan (mv 2) (mv 8) (mv 9),
         .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
          [revealCipherPlan (firstCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
           .reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
            [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
              [closePskKnowledgePlan (mv 7) (mv 0) (mv 1)
                (mv 11) (mv 12) (mv 11) (mv 12) (mv 13)]]]]]]

/-- Strong responder branch: the antecedent's own registration
(`Register(?1, ?0, ?7)`) anchors every escape. -/
private def responderNonceSecrecyFullPlan : Refutation.Plan protocolSig :=
  .reduce (.producer responderStateQ)
    [.reduce (.producer responderSetupQ)
      [.reduce (.producer responderPskQ)
        [.reduce (.producer (.In acceptedFirstCipher))
          [.reduce (.producer (.KU acceptedFirstCipher))
            [-- KD of the accepted cipher: exact network output.
             .reduce (.producer (.KD acceptedFirstCipher))
              [.reduce (.producer (.Out acceptedFirstCipher))
                [revealCipherPlan acceptedFirstCipher (mv 8) (mv 9),
                 -- honest replay: nonce chase, pinned to the replayed psk `?7`
                 .reduce (.producer (.KU (mv 2)))
                  [.reduce (.producer (.KD (mv 2)))
                    [closeFreshNoncePlan (mv 2) (mv 11) (mv 12),
                     .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
                      [revealCipherPlan (firstCipherP (mv 2) (mv 7)) (mv 11) (mv 12),
                       closePskKnowledgePlan (mv 7) (mv 1) (mv 0)
                        (mv 14) (mv 15) (mv 14) (mv 15) (mv 16)]]]]],
             -- attacker construction: the psk itself was known
             closePskKnowledgePlan (mv 7) (mv 1) (mv 0)
               (mv 8) (mv 9) (mv 8) (mv 9) (mv 10)]]]]]

/-- Refutation of the negated full property: the same spine as the weak plan;
every compromise leaf now discharges the `Reveal ∧ Honest` escape. -/
def nonceSecrecyFullPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and nonceKnowledge noRevealHonestEscape))
    [.reduce (.openExistsAction nonceKnowledge)
      [.reduce (.consumes nonceKQ nonceKUQ 4)
        [.reduce (.actionOrigin secretQ)
          [responderNonceSecrecyFullPlan, initiatorNonceSecrecyFullPlan]]]]

def nonceSecrecyFullSeed : Ctx protocolSig :=
  [.observed secretQ ⟨0⟩,
   .formula (.and nonceKnowledge noRevealHonestEscape)]

example :
    checkPlan registry minimalPSKSources nonceSecrecyFullSeed nonceSecrecyFullPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- **Full nonce secrecy**, with the original `minimal.spthy` escape
`∃X #r. Reveal(X) @ #r ∧ Honest(X) @ #i`. -/
theorem nonce_secrecy_full_check : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlan using minimalPSKSources

/-!
### Hybrid acid test (design 3)

The same refutation with the *bookkeeping* suffix of each compromise leaf cut
off: `revealEscapePlanShort` stops after `stepActionEq` — no `rewriteObserved`
node and no or-escape closer match.  Those leaves stay open in
`checkPlanLeaves`; `check_open` realizes their constraints as ordinary
hypotheses and the fixed cocktail (`grind`) derives the contradiction that the
reified closer used to recognize syntactically.
-/

private def revealEscapePlanShort (a₁ a₂ key f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, key]))
    [.reduce (.freshUnique key)
      [.reduce (.stepActionEq (registerQ a₁ a₂ key) (registerQ f f₁ key))
        [.close .contra]]]

private def closeFreshPskPlanShort (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out key))
    [revealEscapePlanShort a₁ a₂ key f f₁]

private def closePskKnowledgePlanShort
    (key a₁ a₂ f f₁ _nextKey _g _g₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [.reduce (.producer (.KD key))
      [closeFreshPskPlanShort key a₁ a₂ f f₁]]

private def initiatorNonceSecrecyFullPlanShort : Refutation.Plan protocolSig :=
  .reduce (.producer initiatorStateQ)
    [.reduce (.producer (.KU (mv 2)))
      [.reduce (.producer (.KD (mv 2)))
        [closeFreshNoncePlan (mv 2) (mv 8) (mv 9),
         .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
          [revealCipherPlan (firstCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
           .reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
            [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
              [closePskKnowledgePlanShort (mv 7) (mv 0) (mv 1)
                (mv 11) (mv 12) (mv 11) (mv 12) (mv 13)]]]]]]

private def responderNonceSecrecyFullPlanShort : Refutation.Plan protocolSig :=
  .reduce (.producer responderStateQ)
    [.reduce (.producer responderSetupQ)
      [.reduce (.producer responderPskQ)
        [.reduce (.producer (.In acceptedFirstCipher))
          [.reduce (.producer (.KU acceptedFirstCipher))
            [.reduce (.producer (.KD acceptedFirstCipher))
              [.reduce (.producer (.Out acceptedFirstCipher))
                [revealCipherPlan acceptedFirstCipher (mv 8) (mv 9),
                 .reduce (.producer (.KU (mv 2)))
                  [.reduce (.producer (.KD (mv 2)))
                    [closeFreshNoncePlan (mv 2) (mv 11) (mv 12),
                     .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
                      [revealCipherPlan (firstCipherP (mv 2) (mv 7)) (mv 11) (mv 12),
                       closePskKnowledgePlanShort (mv 7) (mv 1) (mv 0)
                        (mv 14) (mv 15) (mv 14) (mv 15) (mv 16)]]]]],
             closePskKnowledgePlanShort (mv 7) (mv 1) (mv 0)
               (mv 8) (mv 9) (mv 8) (mv 9) (mv 10)]]]]]

/-- The shortened full plan: identical spine, three open compromise leaves. -/
def nonceSecrecyFullPlanShort : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and nonceKnowledge noRevealHonestEscape))
    [.reduce (.openExistsAction nonceKnowledge)
      [.reduce (.consumes nonceKQ nonceKUQ 4)
        [.reduce (.actionOrigin secretQ)
          [responderNonceSecrecyFullPlanShort, initiatorNonceSecrecyFullPlanShort]]]]

/-!
## Noninjective agreement

Both agreement antecedents (`Commit`) are emitted together with the two
`Honest` actions, so the escape reuses the nonce-secrecy pipeline.  The
`Running` witness lives on the *other* role's send step: the plan chases the
accepted ciphertext to the honest step that produced it, aligns that step's
freshened agents with the antecedent's through the shared psk registration
(`freshUnique` + `stepActionEq`), rewrites the surfaced `Running` observation
to the antecedent's agents, and closes against the negated witness with the
syntactic universal-negative closer. -/

/-- `Commit("I","R",⟨⟨A,B⟩,t⟩)` with `A=?0, B=?1, t=?2`. -/
def commitQA : GActionPattern protocolSig :=
  .ProtoAction .Commit [constP "I", constP "R", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- `Commit("R","I",⟨⟨A,B⟩,t⟩)`. -/
def commitQB : GActionPattern protocolSig :=
  .ProtoAction .Commit [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

private def runningIRW (a b : protocolSig.GTermPattern) : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "I", constP "R", pairP (pairP a b) (mv 2)]

private def runningRIW (a b : protocolSig.GTermPattern) : GActionPattern protocolSig :=
  .ProtoAction .Running [constP "R", constP "I", pairP (pairP a b) (mv 2)]

private def noRunningIR : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.atom false (.action (runningIRW (mv 0) (mv 1)) ⟨1⟩))

private def noRunningRI : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.atom false (.action (runningRIW (mv 0) (mv 1)) ⟨1⟩))

private def noninjectiveAgreementAConsequent : TraceFormula protocolSig :=
  .or
    (.exT ⟨1⟩ (.action (runningIRW (mv 0) (mv 1)) ⟨1⟩))
    (.exM .msg ⟨3⟩ (.exT ⟨1⟩
      (.and (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)
        (.action (.ProtoAction .Honest [mv 3]) ⟨0⟩))))

example : noninjectiveAgreementAConsequent.toNNF false =
    .and noRunningIR noRevealHonestEscape := by
  rfl

/-- Initiator commit: the accepted *second* ciphertext leads to the responder's
`b2Send`, whose `Running("I","R",…)` observation is the witness. -/
private def commitAChasePlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQA)
    [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 5, mv 1, mv 7, mv 2]))
      [.reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
        [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
          [.reduce (.producer (.In (secondCipherP (mv 2) (mv 7))))
            [.reduce (.producer (.KU (secondCipherP (mv 2) (mv 7))))
              [-- KD: the ciphertext came off the network
               .reduce (.producer (.KD (secondCipherP (mv 2) (mv 7))))
                [.reduce (.producer (.Out (secondCipherP (mv 2) (mv 7))))
                  [revealCipherPlan (secondCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
                   -- b2Send: freshened responder state ?8/?9/?10, key pinned to ?7
                   .reduce (.producer (.ProtoFact .St_R_1 [mv 8, mv 9, mv 10, mv 7, mv 2]))
                    [.reduce (.producer (.ProtoFact .Setup_R [mv 8, mv 9, mv 10, mv 7]))
                      [.reduce (.producer (.ProtoFact .Psk [mv 10, mv 8, mv 7]))
                        [.reduce (.freshUnique (mv 7))
                          [.reduce (.stepActionEq (registerQ (mv 0) (mv 1) (mv 7))
                              (registerQ (mv 10) (mv 8) (mv 7)))
                            [.reduce (.rewriteObserved (runningIRW (mv 10) (mv 8))
                                (mv 10) (mv 0))
                              [.reduce (.rewriteObserved (runningIRW (mv 0) (mv 8))
                                  (mv 8) (mv 1)) []]]]]]]]],
               -- KU: the attacker constructed it, so it knew the psk
               closePskKnowledgePlan (mv 7) (mv 0) (mv 1)
                 (mv 8) (mv 9) (mv 8) (mv 9) (mv 10)]]]]]]

def noninjectiveAgreementAPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunningIR noRevealHonestEscape))
    [commitAChasePlan]

def noninjectiveAgreementASeed : Ctx protocolSig :=
  [.observed commitQA ⟨0⟩,
   .formula (.and noRunningIR noRevealHonestEscape)]

example :
    checkPlan registry minimalPSKSources
      noninjectiveAgreementASeed noninjectiveAgreementAPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- **Noninjective agreement (initiator).** -/
theorem noninjective_agreement_A_check :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check noninjectiveAgreementAPlan using minimalPSKSources

/-- Hybrid acid test 2: `commitAChasePlan` with both bookkeeping suffixes cut —
the `Running` witness leaf stops after `stepActionEq` (dropping the two
`rewriteObserved` nodes and the universal-negative closer match) and the
compromise branch reuses the shortened psk-knowledge chain. -/
private def commitAChasePlanShort : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQA)
    [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 5, mv 1, mv 7, mv 2]))
      [.reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
        [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
          [.reduce (.producer (.In (secondCipherP (mv 2) (mv 7))))
            [.reduce (.producer (.KU (secondCipherP (mv 2) (mv 7))))
              [.reduce (.producer (.KD (secondCipherP (mv 2) (mv 7))))
                [.reduce (.producer (.Out (secondCipherP (mv 2) (mv 7))))
                  [revealCipherPlan (secondCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
                   .reduce (.producer (.ProtoFact .St_R_1 [mv 8, mv 9, mv 10, mv 7, mv 2]))
                    [.reduce (.producer (.ProtoFact .Setup_R [mv 8, mv 9, mv 10, mv 7]))
                      [.reduce (.producer (.ProtoFact .Psk [mv 10, mv 8, mv 7]))
                        [.reduce (.freshUnique (mv 7))
                          [.reduce (.stepActionEq (registerQ (mv 0) (mv 1) (mv 7))
                              (registerQ (mv 10) (mv 8) (mv 7)))
                            [.close .contra]]]]]]],
               closePskKnowledgePlanShort (mv 7) (mv 0) (mv 1)
                 (mv 8) (mv 9) (mv 8) (mv 9) (mv 10)]]]]]]

def noninjectiveAgreementAPlanShort : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunningIR noRevealHonestEscape))
    [commitAChasePlanShort]

/-- Responder commit: the accepted *first* ciphertext leads to the initiator's
`i1Send`, whose `Running("R","I",…)` observation is the witness. -/
private def commitBChasePlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQB)
    [.reduce (.producer (.ProtoFact .St_R_1 [mv 1, mv 5, mv 0, mv 7, mv 2]))
      [.reduce (.producer (.ProtoFact .Setup_R [mv 1, mv 5, mv 0, mv 7]))
        [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
          [.reduce (.producer (.In (firstCipherP (mv 2) (mv 7))))
            [.reduce (.producer (.KU (firstCipherP (mv 2) (mv 7))))
              [-- KD: the ciphertext came off the network
               .reduce (.producer (.KD (firstCipherP (mv 2) (mv 7))))
                [.reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
                  [revealCipherPlan (firstCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
                   -- i1Send: freshened initiator setup ?8/?9/?10, key pinned to ?7
                   .reduce (.producer (.ProtoFact .Setup_I [mv 8, mv 9, mv 10, mv 7]))
                    [.reduce (.producer (.ProtoFact .Psk [mv 8, mv 10, mv 7]))
                      [.reduce (.freshUnique (mv 7))
                        [.reduce (.stepActionEq (registerQ (mv 0) (mv 1) (mv 7))
                            (registerQ (mv 8) (mv 10) (mv 7)))
                          [.reduce (.rewriteObserved (runningRIW (mv 8) (mv 10))
                              (mv 8) (mv 0))
                            [.reduce (.rewriteObserved (runningRIW (mv 0) (mv 10))
                                (mv 10) (mv 1)) []]]]]]]],
               -- KU: the attacker constructed it, so it knew the psk
               closePskKnowledgePlan (mv 7) (mv 0) (mv 1)
                 (mv 8) (mv 9) (mv 8) (mv 9) (mv 10)]]]]]]

def noninjectiveAgreementBPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunningRI noRevealHonestEscape))
    [commitBChasePlan]

def noninjectiveAgreementBSeed : Ctx protocolSig :=
  [.observed commitQB ⟨0⟩,
   .formula (.and noRunningRI noRevealHonestEscape)]

example :
    checkPlan registry minimalPSKSources
      noninjectiveAgreementBSeed noninjectiveAgreementBPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- **Noninjective agreement (responder).** -/
theorem noninjective_agreement_B_check :
    tamarinProperty
      All A B t #i.
        Commit("R", "I", ⟨⟨A, B⟩, t⟩) @ #i
          ==> (Ex #j. Running("R", "I", ⟨⟨A, B⟩, t⟩) @ #j)
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check noninjectiveAgreementBPlan using minimalPSKSources

/-!
## The full disjunctive running lemma

The roles are quantified, so neither emitter's `.Running` pattern directionally
matches the query.  The initiator's `i1Send` logs the `Fresh` witness itself; for the
responder's `b2Send` the nonce must be traced back to an initiator's send unless the psk was
revealed.  The stored plan for this lemma chased the consumed `Fr` to the attacker's `fr` for
the built-in `Fresh` action that `fr` logs, which is not this lemma's `Fresh`, so the lemma is
proved by `certify`. -/

private def noFreshAll : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.atom false (.action (.ProtoAction .Fresh [mv 4]) ⟨1⟩))

/-- The escape for the five-variable antecedent: the reflected escape variable
is `?5`. -/
private def noRevealHonestEscape5 : NNFFormula protocolSig :=
  .allM .msg ⟨5⟩
    (.allT ⟨1⟩ (.or
      (.atom false (.action (.ProtoAction .Reveal [mv 5]) ⟨1⟩))
      (.atom false (.action (.ProtoAction .Honest [mv 5]) ⟨0⟩))))

private def runningFullConsequent : TraceFormula protocolSig :=
  .or
    (.exT ⟨1⟩ (.action (.ProtoAction .Fresh [mv 4]) ⟨1⟩))
    (.exM .msg ⟨5⟩ (.exT ⟨1⟩
      (.and (.action (.ProtoAction .Reveal [mv 5]) ⟨1⟩)
        (.action (.ProtoAction .Honest [mv 5]) ⟨0⟩))))

example : runningFullConsequent.toNNF false =
    .and noFreshAll noRevealHonestEscape5 := by
  rfl

set_option maxRecDepth 8000 in
/-- **The full disjunctive running lemma**, with quantified roles. -/
theorem running_implies_fresh_full_check :
    tamarinProperty
      All S1 S2 I R n #i.
        Running(S1, S2, ⟨⟨I, R⟩, n⟩) @ #i
          ==> (Ex #j. Fresh(n) @ #j)
            | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  certify using minimalPSKSources

/-!
## Injective agreement

The uniqueness conjunct negates to a second `Commit` observation at a
different timepoint.  `openExistsFormula` introduces it at a fresh slot, and
`chainUnique` collides the two observations through the certified linear
lineage `St_I_1 ← Fr n` (`chainCollision_sound`): the resulting index equality
is complementary to the opened inequality. -/

private def uniqViolation : NNFFormula protocolSig :=
  .exT ⟨1⟩ (.and (.atom true (.action commitQA ⟨1⟩)) (.atom false (.tEq ⟨0⟩ ⟨1⟩)))

private def noRunOrUniq : NNFFormula protocolSig := .or noRunningIR uniqViolation

private def injectiveAgreementAConsequent : TraceFormula protocolSig :=
  .or
    (.and (.exT ⟨1⟩ (.action (runningIRW (mv 0) (mv 1)) ⟨1⟩))
      (.allT ⟨1⟩ (.imp (.action commitQA ⟨1⟩) (.tEq ⟨0⟩ ⟨1⟩))))
    (.exM .msg ⟨3⟩ (.exT ⟨1⟩
      (.and (.action (.ProtoAction .Reveal [mv 3]) ⟨1⟩)
        (.action (.ProtoAction .Honest [mv 3]) ⟨0⟩))))

example : injectiveAgreementAConsequent.toNNF false =
    .and noRunOrUniq noRevealHonestEscape := by
  rfl

/-- The certified lineage gates, checked standalone: `St_I_1` is consumed by
the committing `a2Receive` (at offset 3) and uniquely produced by `i1Send`,
which consumes `Fr n`. -/
example :
    chainLinks registry (mv 2)
      [(.ProtoFact .St_I_1 [mv 0, mv 4, mv 1, mv 6, mv 2] :
        GFactPattern protocolSig)] = true := by
  native_decide

/- The gated form is the one the plan checker runs (`checkChainUniqueReduction`).  Its
former identity-normalizing twin is gone; this registry's folded carrier passes the
conditional law instead. -/
example :
    actionConsumesFactCheckCS registry commitQA
      (.ProtoFact .St_I_1 [mv 0, mv 4, mv 1, mv 6, mv 2]) 3 = true := by
  native_decide

def injectiveAgreementAPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunOrUniq noRevealHonestEscape))
    [.reduce (.decomposeFormula noRunOrUniq)
      [commitAChasePlan,
       .reduce (.openExistsFormula uniqViolation)
         [.reduce (.chainUnique commitQA (mv 2)
             [.ProtoFact .St_I_1 [mv 0, mv 4, mv 1, mv 6, mv 2]] 3) []]]]

def injectiveAgreementASeed : Ctx protocolSig :=
  [.observed commitQA ⟨0⟩,
   .formula (.and noRunOrUniq noRevealHonestEscape)]

example :
    checkPlan registry minimalPSKSources
      injectiveAgreementASeed injectiveAgreementAPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- **Injective agreement (initiator).** -/
theorem injective_agreement_A_check :
    tamarinProperty
      All A B t #i.
        Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #i
          ==> ((Ex #j. Running("I", "R", ⟨⟨A, B⟩, t⟩) @ #j)
                & (All #ii. Commit("I", "R", ⟨⟨A, B⟩, t⟩) @ #ii ==> #i = #ii))
            | (Ex C #r. Reveal(C) @ #r & Honest(C) @ #i) := by
  check injectiveAgreementAPlan using minimalPSKSources

/-!
## Formula constraints and checked propositional reductions

These small kernel-reduction tests exercise the general logical layer used by
negated consequents.  They deliberately call `checkPlan` directly: acceptance
comes from the verified structural checker, not from the interactive replay
tactic or from proof-search automation.
-/

private def atomA : FormulaAtom protocolSig := .action runningQ ⟨0⟩
private def atomB : FormulaAtom protocolSig := .action freshC ⟨1⟩
private def formulaA : NNFFormula protocolSig := .atom true atomA
private def formulaB : NNFFormula protocolSig := .atom true atomB
private def notFormulaA : NNFFormula protocolSig := .atom false atomA

example : checkPlan registry []
    [.formula formulaA, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry []
    [.observed runningQ ⟨0⟩, .formula notFormulaA] (.close .contra) = true := by
  rfl

example : checkPlan registry []
    [.formula (.and formulaA formulaB), .formula notFormulaA]
    (.reduce (.decomposeFormula (.and formulaA formulaB)) []) = true := by
  rfl

example : checkPlan registry []
    [.formula (.or formulaA formulaB), .formula notFormulaA,
      .formula (.atom false atomB)]
    (.reduce (.decomposeFormula (.or formulaA formulaB)) []) = true := by
  rfl

example :
    (TraceFormula.neg (.or (.action runningQ ⟨0⟩) (.action freshC ⟨1⟩))).toNNF true =
      NNFFormula.and (.atom false atomA) (.atom false atomB) := by rfl

/-!
## Source-refinement schema matching

This deliberately uses the conservative source set for each instance; the point
of the examples is applicability. One schema `KU(?0)` resolves queries with a
renamed meta and with a structured term, while a `KD` query correctly falls back.
-/

private def reversedSources {F : GFactPattern protocolSig}
    (sources : Sources registry F) : Sources registry F where
  rules := sources.rules.reverse

private theorem reversedSources_sound {F : GFactPattern protocolSig}
    {sources : Sources registry F} (h : sources.Sound) : (reversedSources sources).Sound where
  subset := fun _ hr => h.subset (by simpa [reversedSources] using hr)
  complete := by
    intro dt htr k hk qv hproduces
    simpa [reversedSources] using h.complete htr hk hproduces
  refined := fun _ hr => nomatch hr

private def anyKUSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    reversedSources (registry.rawSources (.KU ((mv 0).subst σ.toSubst)))

private instance : CertifiedSources [anyKUSources] := ⟨by
  simp only [List.mem_singleton, forall_eq]
  exact fun _ => reversedSources_sound (registry.rawSources_sound _)⟩

private def kuSourceCtx : Ctx protocolSig :=
  [.factInState (.KU (mv 17)) ⟨0⟩]

example :
    checkReduction registry [anyKUSources] kuSourceCtx (.producer (.KU (mv 17))) =
      some (producerBranches registry [anyKUSources] kuSourceCtx (.KU (mv 17)) ⟨0⟩) := by
  rfl

example : (anyKUSources.resolve? (.KU (mv 17))).isSome = true := by
  rfl

example :
    (anyKUSources.resolve? (.KU (pairP (mv 4) (constP "tag")))).isSome = true := by
  rfl

example : (anyKUSources.resolve? (.KD (mv 17))).isNone = true := by
  rfl

example :
    (registry.resolveSources [anyKUSources] (.KU (mv 17))).rules =
      (registry.rawSources (.KU (mv 17))).rules.reverse := by
  rfl

example :
    (registry.resolveSources [anyKUSources] (.KD (mv 17))).rules =
      (registry.rawSources (.KD (mv 17))).rules := by
  rfl

example (F : GFactPattern protocolSig) :
    (registry.resolveSources [] F).rules = (registry.rawSources F).rules := by
  rfl

set_option maxRecDepth 8000 in
theorem running_implies_fresh_check_with_sources :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  certify using [anyKUSources]

/-!
## Timepoint-ordering demos (leaf-first)

Each `producer` node now surfaces the strict ordering `ltIdx p slot` of the
producing step below the consuming one.  The plans stop at open leaves; the
ordering hypotheses realize as `Nat` inequalities and the hybrid cocktail
(`omega`/`grind`) closes them.  (The checker's closer orders slots too, since
`before` in `TimeGuard.lean`: `timeGuardClash` and `orderClash`.)
-/

/-- Witness ordering: the commit's state fact leads to `i1Send`, whose
`Running` sibling plus the producer edge is a complete `∃#j … ∧ #j < #i`
witness. -/
def commitRunningBeforePlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQA)
    [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 4, mv 1, mv 6, mv 2]))
      [.close .contra]]

/-- Antecedent-pair ordering: both observations consume the same `Fr` nonce —
the antecedent `Running` directly, the commit through its `i1Send` producer —
so `freshUnique` collides the producer with the `Running` step and the
producer edge orders it below the commit. -/
def runningBeforeCommitPlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin (runningRIW (mv 0) (mv 1)))
    [.reduce (.actionOrigin commitQA)
      [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 8, mv 1, mv 10, mv 2]))
        [.reduce (.freshUnique (mv 2))
          [.close .contra]]]]

/-- Fresh-witness ordering: commit → `i1Send`.  The `Fresh` witness is `i1Send`'s own action
(`minimal.spthy`'s `I_1_send`), one producer edge below the commit, so the plan is the
`Running` witness's one-hop chase. -/
def commitFreshBeforePlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQA)
    [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 4, mv 1, mv 6, mv 2]))
      [.close .contra]]

/-- The ordered negated witness: no `Running("I","R",…)` strictly before the
commit. -/
private def noRunningIRBefore : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.or (.atom false (.action (runningIRW (mv 0) (mv 1)) ⟨1⟩))
    (.atom false (.tLt ⟨1⟩ ⟨0⟩)))

/-- **Ordered noninjective agreement (initiator)**: identical chase to
`commitAChasePlanShort`; the witness leaf must additionally chain the
producer/refinement ordering edges `p_b2Send < q_Out < q_KD < p_isend < #i`
against the ordered negated witness. -/
def noninjectiveAgreementAOrderedPlanShort : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunningIRBefore noRevealHonestEscape))
    [commitAChasePlanShort]

/-!
## Flattened + pruned plans

The same refutations against the **flat** source list (`minimalPSKSourcesFlat`): the
`KU → [KD] →` coercion hops are gone (the flat refinements return the `KD`-level cases
directly), and every branch the syntactic contra closer discharges is omitted — the checker
now infers those (`checkPlan`'s pruned acceptance).  Open leaves of the hybrid plans are kept:
pruning removes only what closes syntactically. -/

private def revealEscapePlanFlat (a₁ a₂ key f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, key]))
    [.reduce (.freshUnique key)
      [.reduce (.stepActionEq (registerQ a₁ a₂ key) (registerQ f f₁ key))
        [.reduce (.rewriteObserved (revealQ f) f a₁) []]]]

private def revealCipherPlanFlat (cipher f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, cipher])) []

private def closeFreshNoncePlanFlat (t f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out t))
    [.reduce (.producer (.ProtoFact .Psk [f, f₁, t]))
      [.reduce (.freshUnique t) []]]

private def closeFreshPskPlanFlat (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out key))
    [revealEscapePlanFlat a₁ a₂ key f f₁]

/-- The psk-knowledge closer, flattened: the `KU → KD` hop is fused (the flat atomic `KU`
refinement returns the `KD` cases directly — one for the registered psk). -/
private def closePskKnowledgePlanFlat (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [closeFreshPskPlanFlat key a₁ a₂ f f₁]

private def initiatorNonceSecrecyFullPlanFlat : Refutation.Plan protocolSig :=
  .reduce (.producer initiatorStateQ)
    [.reduce (.producer (.KU (mv 2)))
      [closeFreshNoncePlanFlat (mv 2) (mv 8) (mv 9),
       .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
        [revealCipherPlanFlat (firstCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
         .reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
          [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
            [closePskKnowledgePlanFlat (mv 7) (mv 0) (mv 1) (mv 11) (mv 12)]]]]]

private def responderNonceSecrecyFullPlanFlat : Refutation.Plan protocolSig :=
  .reduce (.producer responderStateQ)
    [.reduce (.producer responderSetupQ)
      [.reduce (.producer responderPskQ)
        [.reduce (.producer (.In acceptedFirstCipher))
          [.reduce (.producer (.KU acceptedFirstCipher))
            [.reduce (.producer (.Out acceptedFirstCipher))
              [revealCipherPlanFlat acceptedFirstCipher (mv 8) (mv 9),
               .reduce (.producer (.KU (mv 2)))
                [closeFreshNoncePlanFlat (mv 2) (mv 11) (mv 12),
                 .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
                  [revealCipherPlanFlat (firstCipherP (mv 2) (mv 7)) (mv 11) (mv 12),
                   closePskKnowledgePlanFlat (mv 7) (mv 1) (mv 0) (mv 14) (mv 15)]]],
             closePskKnowledgePlanFlat (mv 7) (mv 1) (mv 0) (mv 8) (mv 9)]]]]]

/-- The flattened + pruned full-secrecy refutation. -/
def nonceSecrecyFullPlanFlat : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and nonceKnowledge noRevealHonestEscape))
    [.reduce (.openExistsAction nonceKnowledge)
      [.reduce (.consumes nonceKQ nonceKUQ 4)
        [.reduce (.actionOrigin secretQ)
          [responderNonceSecrecyFullPlanFlat, initiatorNonceSecrecyFullPlanFlat]]]]

/-! ### Hybrid (open-leaf) flat variants -/

private def revealEscapePlanFlatShort (a₁ a₂ key f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .Psk [f, f₁, key]))
    [.reduce (.freshUnique key)
      [.reduce (.stepActionEq (registerQ a₁ a₂ key) (registerQ f f₁ key))
        [.close .contra]]]

private def closeFreshPskPlanFlatShort (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out key))
    [revealEscapePlanFlatShort a₁ a₂ key f f₁]

private def closePskKnowledgePlanFlatShort (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [closeFreshPskPlanFlatShort key a₁ a₂ f f₁]

private def initiatorNonceSecrecyFullPlanFlatShort : Refutation.Plan protocolSig :=
  .reduce (.producer initiatorStateQ)
    [.reduce (.producer (.KU (mv 2)))
      [closeFreshNoncePlanFlat (mv 2) (mv 8) (mv 9),
       .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
        [revealCipherPlanFlat (firstCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
         .reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
          [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
            [closePskKnowledgePlanFlatShort (mv 7) (mv 0) (mv 1) (mv 11) (mv 12)]]]]]

private def responderNonceSecrecyFullPlanFlatShort : Refutation.Plan protocolSig :=
  .reduce (.producer responderStateQ)
    [.reduce (.producer responderSetupQ)
      [.reduce (.producer responderPskQ)
        [.reduce (.producer (.In acceptedFirstCipher))
          [.reduce (.producer (.KU acceptedFirstCipher))
            [.reduce (.producer (.Out acceptedFirstCipher))
              [revealCipherPlanFlat acceptedFirstCipher (mv 8) (mv 9),
               .reduce (.producer (.KU (mv 2)))
                [closeFreshNoncePlanFlat (mv 2) (mv 11) (mv 12),
                 .reduce (.producer (.Out (firstCipherP (mv 2) (mv 7))))
                  [revealCipherPlanFlat (firstCipherP (mv 2) (mv 7)) (mv 11) (mv 12),
                   closePskKnowledgePlanFlatShort (mv 7) (mv 1) (mv 0) (mv 14) (mv 15)]]],
             closePskKnowledgePlanFlatShort (mv 7) (mv 1) (mv 0) (mv 8) (mv 9)]]]]]

/-- The flattened + pruned hybrid secrecy plan: same three open compromise leaves. -/
def nonceSecrecyFullPlanShortFlat : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and nonceKnowledge noRevealHonestEscape))
    [.reduce (.openExistsAction nonceKnowledge)
      [.reduce (.consumes nonceKQ nonceKUQ 4)
        [.reduce (.actionOrigin secretQ)
          [responderNonceSecrecyFullPlanFlatShort, initiatorNonceSecrecyFullPlanFlatShort]]]]

private def commitAChasePlanFlatShort : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin commitQA)
    [.reduce (.producer (.ProtoFact .St_I_1 [mv 0, mv 5, mv 1, mv 7, mv 2]))
      [.reduce (.producer (.ProtoFact .Setup_I [mv 0, mv 5, mv 1, mv 7]))
        [.reduce (.producer (.ProtoFact .Psk [mv 0, mv 1, mv 7]))
          [.reduce (.producer (.In (secondCipherP (mv 2) (mv 7))))
            [.reduce (.producer (.KU (secondCipherP (mv 2) (mv 7))))
              [.reduce (.producer (.Out (secondCipherP (mv 2) (mv 7))))
                [revealCipherPlanFlat (secondCipherP (mv 2) (mv 7)) (mv 8) (mv 9),
                 .reduce (.producer (.ProtoFact .St_R_1 [mv 8, mv 9, mv 10, mv 7, mv 2]))
                  [.reduce (.producer (.ProtoFact .Setup_R [mv 8, mv 9, mv 10, mv 7]))
                    [.reduce (.producer (.ProtoFact .Psk [mv 10, mv 8, mv 7]))
                      [.reduce (.freshUnique (mv 7))
                        [.reduce (.stepActionEq (registerQ (mv 0) (mv 1) (mv 7))
                            (registerQ (mv 10) (mv 8) (mv 7)))
                          [.close .contra]]]]]],
               closePskKnowledgePlanFlatShort (mv 7) (mv 0) (mv 1) (mv 8) (mv 9)]]]]]]

/-- The flattened + pruned ordered noninjective agreement (initiator), hybrid leaves. -/
def noninjectiveAgreementAOrderedPlanFlatShort : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noRunningIRBefore noRevealHonestEscape))
    [commitAChasePlanFlatShort]

/-! ## The shallow statement shape through `check`

`tamarinCheckerProperty` states a property over the model's traces directly.  `check` enters
it through the same front end as `tamarinProperty`: the universal prefix and the antecedent are
introduced, and the consequent stays the goal. -/

/-- The existential consequent's plan: the only emitter of the `Running` antecedent,
`i1Send`, logs the `Fresh(n)` witness in the same step, so one `actionOrigin` refutes the
negation. -/
def runningOriginPlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin runningQ) []

set_option maxRecDepth 8000 in
example :
    tamarinCheckerProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  check runningOriginPlan

set_option maxRecDepth 8000 in
example :
    tamarinCheckerProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  check registerPlan

#print axioms running_implies_fresh_or_check
#print axioms running_implies_finish_or_fresh_check
#print axioms running_implies_fresh_check
#print axioms register_fresh_unique_check
#print axioms nonce_secrecy_check
#print axioms nonce_secrecy_full_check
#print axioms noninjective_agreement_A_check
#print axioms noninjective_agreement_B_check
#print axioms running_implies_fresh_full_check
#print axioms injective_agreement_A_check

end Tamalean.Examples.Minimal.RefutationPlans
