import TamaleanCore.Refutation
import TamaleanCore.RefutationTactic
import TamaleanCore.RefutationChecker
import TamaleanCore.ConsumeBridge
import TamaleanCore.Freshness
import TamaleanCore.Checker
import TamaleanCore.Sources
import TamaleanCore.DSL
import TamaleanMinimalExample.Registry
import TamaleanMinimalExample.Properties
import TamaleanMinimalExample.NonceSources

/-!
# Hand-written refutation plans, replayed against the existing Tamarin lemmas

This validates the refutation framework (`TamaleanCore.Refutation`) end-to-end on a
property `tamarin_check` already proves: `register_fresh_unique`, the depth-0
collision.  We (a) write the `Plan` value the solver would emit, and (b) *replay*
it by hand — applying each reduction's verified lemma and closing with `contra` —
showing the reduction/closer vocabulary composes into a real proof.  The interpreter
tactic will later mechanise exactly this replay.

`Register(a,b,n)@i & Register(c,d,n)@j ⟹ #i = #j`.  Negated: adds `#i ≠ #j` as a
hypothesis.
Plan: `consumes` on each `Register` (each emitter — only `registerPsk` — consumes
`Fr n`), `freshUnique n` (both consume the same `Fr n`, so the steps coincide),
then `contra` (`#i = #j` vs `#i ≠ #j`).
-/

namespace TamaleanMinimalExample.RefutationPlans

open TamaleanCore TamaleanCore.Refutation.Checker TamaleanMinimalExample.Signature
  TamaleanMinimalExample.Pattern TamaleanMinimalExample.Registry
  TamaleanMinimalExample.NonceSources

/-- `Register(a,b,n)` as a pattern, `a=?0, b=?1, n=?2`. -/
def regQ_ab : GActionPattern protocolSig := .ProtoAction .register [mv 0, mv 1, mv 2]

/-- `Register(c,d,n)` as a pattern, sharing `n=?2`, with `c=?3, d=?4`. -/
def regQ_cd : GActionPattern protocolSig := .ProtoAction .register [mv 3, mv 4, mv 2]

/-- The refutation **plan** for `register_fresh_unique` (the solver's target output).
Linear: two `consumes` reductions surfacing `Fr n ∈ premise` at `i` and `j`, then
`freshUnique` adding `#i = #j`, then `contra`. -/
def registerPlan : Refutation.Plan protocolSig :=
  .reduce (.consumes regQ_ab (.Fr (mv 2)) 3)
    [.reduce (.consumes regQ_cd (.Fr (mv 2)) 5)
      [.reduce (.freshUnique (mv 2))
        [.close .contra]]]

/-- **Replaying `registerPlan` by hand** through the framework's verified
reduction/closer lemmas — `actionConsumesFactU_sound` (the `consumes` reduction),
`fresh_consumed_unique` (the `freshUnique` reduction), `omega`-via-`exact` (the
`contra` closer). No new infrastructure: the refutation vocabulary alone proves it. -/
theorem register_fresh_unique_refute :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  intro a b c d n i j dt htr hfu hAnd
  obtain ⟨hi, hj⟩ := hAnd
  set qv : protocolSig.TermValuation := fun id => [a, b, n, c, d].getD id.val (.const "")
    with hqv
  -- view the two observations as `regQ_*.eval qv`
  have hAi : regQ_ab.eval qv = GAction.ProtoAction Action.register [a, b, n] := by
    simp [regQ_ab, GActionPattern.eval, GTermPattern.eval, mv, qv]
  have hAj : regQ_cd.eval qv = GAction.ProtoAction Action.register [c, d, n] := by
    simp [regQ_cd, GActionPattern.eval, GTermPattern.eval, mv, qv]
  rw [← hAi] at hi
  rw [← hAj] at hj
  -- `consumes` ×2 : each `Register` emitter consumes `Fr n` (linear)
  have hci := actionConsumesFactU_sound registry (A := regQ_ab) (L := .Fr (mv 2)) (off := 3)
    (by decide) (by decide) (by decide) htr qv hi
  have hcj := actionConsumesFactU_sound registry (A := regQ_cd) (L := .Fr (mv 2)) (off := 5)
    (by decide) (by decide) (by decide) htr qv hj
  rw [GFactPattern.eval_freshVal (by decide)] at hci
  rw [GFactPattern.eval_freshVal (by decide)] at hcj
  have hFr : (GFactPattern.Fr (mv 2)).eval qv = GFact.Fr n := by
    simp [GFactPattern.eval, mv, qv]
  rw [hFr] at hci hcj
  -- `freshUnique` : both consume the same `Fr n`, so the steps coincide → `#i = #j`
  -- (`contra` would refute `#i ≠ #j`; here the goal is the equality directly)
  have hwf : registry.frFromFresh := GRuleRegistry.frFromFresh_of_B (by decide)
  exact fresh_consumed_unique hwf htr hfu hi.1 hj.1 hci hcj

/-- The collision lemma, proved by replaying the `registerPlan` value. -/
theorem register_fresh_unique_replay :
    tamarinProperty
      All a b c d n #i #j.
        Register(a, b, n) @ #i & Register(c, d, n) @ #j ==> #i = #j := by
  replay registerPlan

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
## A reachability plan: `running_implies_fresh`

Where `registerPlan` was a *collision* (linear `consumes` ×2 + `freshUnique` +
`contra`), this is the other supported shape — **reachability** `A@i ⟹ Ex #j. C@j`.
Negated, the seed is `Running(…)@i ∧ ∀j ¬Fresh(n)@j`; the chase reduces the
antecedent backward until a step *emits* `Fresh(n)`, contradicting `∀j ¬Fresh(n)@j`.

The reduction sequence mirrors the manual `running_implies_fresh` exactly:
`actionOrigin` of the `Running` query (only `i1Send` emits it; the other rules
clash), then a `producer` of its consumed `Fr n` premise (only the attacker `fr`
rule produces it; the others clash), bottoming at `close contra` — at that leaf
`fr` has *emitted* `Fresh(n)@j`, the contradiction against the negated consequent.
The per-rule clash rule-outs need no reduction of their own (`contra` closes them,
via `not_emitter_of_clash` / `not_producer_of_clash`), so the plan records only the
two surviving backward steps. -/

/-- The `Running("R","I",⟨⟨I,R⟩,n⟩)` antecedent as a pattern, `I=?0, R=?1, n=?2`. -/
def runningQ : GActionPattern protocolSig :=
  .ProtoAction .running [constP "R", constP "I", pairP (pairP (mv 0) (mv 1)) (mv 2)]

/-- The chased freshness premise `Fr(n)`, sharing `n=?2`. -/
def frQ : GFactPattern protocolSig := .Fr (mv 2)

/-- The refutation **plan** for the reachability lemma `running_implies_fresh`.
`actionOrigin` the observed `Running`, `producer` its consumed `Fr n`, `close
contra` (the producer `fr` emits the witnessed `Fresh(n)@j`, refuting `∀j ¬Fresh`). -/
def runningPlan : Refutation.Plan protocolSig :=
  .reduce (.actionOrigin runningQ)
    [.reduce (.producer frQ)
      [.close .contra]]

/-- **Replaying `runningPlan` by hand** through the framework's reduction
primitives — `actionAtIdx_origin` (the `actionOrigin` reduction surfacing the
emitting step + its premises), the per-rule clash rule-outs via
`not_emitter_of_clash`, then `fact_origin` (the `producer` reduction on the
consumed `Fr n`) with `not_producer_of_clash` for its rule-outs.  The surviving
branch (`i1Send ← fr`) realises the existential consequent *positively*: `fr`
emits `Fresh(n)@j`, which is the `Fresh` witness (and the contradiction the plan's
`contra` would derive against the negated `∀j ¬Fresh(n)@j`).  This is the
reachability counterpart of `register_fresh_unique_refute`; the proof body is the
same backward chase as the manual `running_implies_fresh`, no checker tactic. -/
theorem running_implies_fresh_refute :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  intro I R n i dt htr _hvalid hrun
  -- view the antecedent as `runningQ.eval qv`
  set qv : protocolSig.TermValuation := fun id => [I, R, n].getD id.val (.const "") with hqv
  have hAeq : runningQ.eval qv = GAction.ProtoAction Action.running
      [.const "R", .const "I", GTerm.func Fun.pair [GTerm.func Fun.pair [I, R], n]] := by
    simp [runningQ, GActionPattern.eval, GTermPattern.eval, mv, pairP, constP, qv]
  rw [← hAeq] at hrun
  -- `actionOrigin` reduction: the observed action was emitted by step `i`
  obtain ⟨hi, hL, hrule, _hside, s₁, hpre, hprem⟩ := actionAtIdx_origin htr hrun
  rw [Properties.registry_rules] at hrule
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrule
  rcases hrule with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals
    first
      -- every rule but `i1Send` clashes the Running query: refuted (the `contra` leaf)
      | exact (not_emitter_of_clash hi hL (by rw [h]; decide)).elim
      -- `i1Send` is the emitter: chase `Fr(n)`, `producer` it to `fr`, which emits Fresh(n)
      | (have hn : dt[i].valuation ⟨4⟩ = n := by
           rw [GStep.mem_label] at hL
           obtain ⟨ap, hap, hev⟩ := hL
           rw [h] at hap
           simp only [i1Send, i1SendRule, List.mem_cons,
             List.not_mem_nil, or_false] at hap
           subst hap
           rw [hAeq] at hev
           simp_all [GActionPattern.eval, GTermPattern.eval, mv, pairP, constP]
         have hFr : GFact.Fr n ∈ s₁ := by
           apply hprem
           rw [GStep.mem_premise]
           refine ⟨.Fr (mv 4), ?_, ?_⟩
           · rw [h]; simp [i1Send, i1SendRule]
           · simp [GFactPattern.eval, mv, hn]
         -- `producer` reduction on `Fr n`: it was concluded by an earlier step
         obtain ⟨j, hj, _hji, hCj, hrulej, -⟩ := fact_origin hpre hFr
         have hFrQ : frQ.eval qv = GFact.Fr n := by simp [frQ, GFactPattern.eval, mv, qv]
         rw [← hFrQ] at hCj
         rw [Properties.registry_rules] at hrulej
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hrulej
         rcases hrulej with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'
         all_goals
           first
             | exact (not_producer_of_clash hj hCj (by rw [h']; decide)).elim
             -- surviving branch: `fr` emits `Fresh(n)@j` — the existential witness (contra leaf)
             | (have hn0 : dt[j].valuation ⟨0⟩ = n := by
                  rw [GStep.mem_conclusion] at hCj
                  obtain ⟨fp, hfp, hcev⟩ := hCj
                  rw [h'] at hfp
                  simp only [AttackerRules.fr, List.mem_cons,
                    List.not_mem_nil, or_false] at hfp
                  subst hfp
                  rw [hFrQ] at hcev
                  simp_all [GFactPattern.eval, GTermPattern.eval, AttackerRules.x_id]
                refine ⟨j, GDetailedTrace.actionAtIdx_intro hj ?_⟩
                rw [GStep.mem_label]
                refine ⟨.Fresh AttackerRules.x, ?_, ?_⟩
                · rw [h']; simp [AttackerRules.fr]
                · simp [GActionPattern.eval, AttackerRules.x, AttackerRules.x_id, hn0]))

/-- The reachability lemma, proved by replaying the `runningPlan` value: the
interpreter mechanises `running_implies_fresh_refute` — `actionOrigin runningQ`
(with the per-rule clash rule-outs auto-discharged via `not_emitter_of_clash`),
`producer frQ` (rule-outs via `not_producer_of_clash`), then the `contra` leaf
exhibiting the `Fresh(n)@j` witness the surviving `fr` branch emitted. -/
theorem running_implies_fresh_replay :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  replay runningPlan

/-!
The **same** reachability lemma, this time via the **structural** `checkPlan` /
`checkPlan_sound` replaying the *existing* `runningPlan` value unchanged.  We negate
the goal (`by_contra` → `∀ j, ¬ Fresh(n)@j`), seed the constraint context with the
observed `Running` antecedent (slot `0`) and the negated consequent as a `noAction`
(the `Fresh(n)` pattern), realise it with a single `qv` and `iv ⟨0⟩ ↦ i`, and let
`checkPlan_sound` — fed `runningPlan` and the `by decide`-rechecked acceptance —
derive `False`.  The `actionOrigin`/`producer` arms surface the emitter (`i1Send`)
and producer (`fr`) branches; the `contra` leaf closes via the reached `Fresh(n)`
action contradicting the seeded `noAction`. -/
/-- The negated reachability consequent as a pattern: `Fresh(n)`, sharing `n=?2`. -/
def freshC : GActionPattern protocolSig := .Fresh (mv 2)

set_option maxRecDepth 8000 in
theorem running_implies_fresh_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i ==> Ex #j. Fresh(n) @ #j := by
  check runningPlan

/-!
## Disjunctive consequent (the plan decomposes its negated NNF)

`check` reflects the whole disjunction and seeds its negated NNF, a conjunction of
the two negated reachability claims.  The plan must therefore record the logical
decomposition before reusing the reachability chase. -/

private def noFreshFormula : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.atom false (.action freshC ⟨1⟩))

private def finishC : GActionPattern protocolSig := .ProtoAction .finish []

private def noFinishFormula : NNFFormula protocolSig :=
  .allT ⟨1⟩ (.atom false (.action finishC ⟨1⟩))

def runningFreshOrFinishPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noFreshFormula noFinishFormula)) [runningPlan]

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j) | (Ex #k. Finish() @ #k) := by
  check runningFreshOrFinishPlan

/-!
The **swapped** disjuncts produce a syntactically different NNF conjunction, so
the plan records that structure as well.  Its child is still the same generic
freshness chase after both conjuncts have been exposed. -/

def runningFinishOrFreshPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noFinishFormula noFreshFormula)) [runningPlan]

set_option maxRecDepth 8000 in
theorem running_implies_finish_or_fresh_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #k. Finish() @ #k) | (Ex #j. Fresh(n) @ #j) := by
  check runningFinishOrFreshPlan

/-!
## Message-quantified escape and the `nonce_secrecy` formula shape

This exercises the full front-end path for the escape used by the security
lemmas: `Ex X #r. Reveal(X)@r & Honest(X)@i`.  Negating it changes both
existentials to universals and its conjunction to a disjunction of negative
atoms.  The freshness chase only needs the first outer conjunct, but the plan
must expose that conjunct explicitly.
-/

private def revealAtEscape : NNFFormula protocolSig :=
  .atom false (.action (.ProtoAction .reveal [mv 3]) ⟨1⟩)

private def honestAtAntecedent : NNFFormula protocolSig :=
  .atom false (.action (.ProtoAction .honest [mv 3]) ⟨0⟩)

private def noRevealHonestEscape : NNFFormula protocolSig :=
  .allM .msg ⟨3⟩ (.allT ⟨1⟩ (.or revealAtEscape honestAtAntecedent))

def runningFreshOrRevealPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and noFreshFormula noRevealHonestEscape)) [runningPlan]

set_option maxRecDepth 8000 in
theorem running_implies_fresh_or_reveal_check :
    tamarinProperty
      All I R n #i.
      Running("R", "I", ⟨⟨I, R⟩, n⟩) @ #i
        ==> (Ex #j. Fresh(n) @ #j)
          | (Ex X #r. Reveal(X) @ #r & Honest(X) @ #i) := by
  check runningFreshOrRevealPlan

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
      (.action (.ProtoAction .reveal [mv 3]) ⟨1⟩)))

private def nonceSecrecyConsequent : TraceFormula protocolSig :=
  .or
    (.neg (.exT ⟨1⟩ (.action (.K (mv 2)) ⟨1⟩)))
    (.exM .msg ⟨3⟩ (.exT ⟨1⟩
      (.action (.ProtoAction .reveal [mv 3]) ⟨1⟩)))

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
  .ProtoAction .secret [mv 0, mv 1, mv 2]

private def nonceKQ : GActionPattern protocolSig := .K (mv 2)
private def nonceKUQ : GFactPattern protocolSig := .KU (mv 2)

/-- An `Out(t)` source for an honestly fresh atom has three raw protocol
producers.  Compromise contradicts the no-reveal formula; both honest outputs
are constructor-shaped and contradict freshness. -/
private def closeFreshInputPlan (t : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out t))
    [.close .contra, .close .contra, .close .contra]

/-- Close knowledge of a value whose honest freshness consumption is already
present.  `KU(t)` first reduces to `KD(t)`.  The direct `Out(t)` input case is
handled explicitly; the only destructor case carries `t` in a first ciphertext
and also requires `KU(key)`.  Chasing that registered key once more reaches an
`i1Send` freshness consumption of the same value, so `freshUnique` equates it
with the registration step and the distinct rule identities contradict. -/
private def closeFreshKnowledgePlan
    (t key I sid R nextKey : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU t))
    [.reduce (.producer (.KD t))
      [closeFreshInputPlan t,
       .reduce (.producer (.Out (firstCipherP t key)))
        [.close .contra,
         .reduce (.producer (.ProtoFact .setupI [I, sid, R, key]))
          [.reduce (.producer (.ProtoFact .psk [I, R, key]))
            [.reduce (.producer (.KU key))
              [.reduce (.producer (.KD key))
                [closeFreshInputPlan key,
                 .reduce (.producer (.Out (firstCipherP key nextKey)))
                  [.close .contra,
                   .reduce (.freshUnique key) [.close .contra]]]]]]]]]

/-! `actionOrigin secretQ` freshens the hidden session identifier and PSK to
`?5` and `?7`: `?3` belongs to the quantified no-reveal formula, so the current
context ceiling is four and rule parameters are shifted by that offset. -/

private def responderStateQ : GFactPattern protocolSig :=
  .ProtoFact .stR1 [mv 0, mv 5, mv 1, mv 7, mv 2]

private def responderSetupQ : GFactPattern protocolSig :=
  .ProtoFact .setupR [mv 0, mv 5, mv 1, mv 7]

private def responderPskQ : GFactPattern protocolSig :=
  .ProtoFact .psk [mv 1, mv 0, mv 7]

private def acceptedFirstCipher : protocolSig.GTermPattern :=
  firstCipherP (mv 2) (mv 7)

private def initiatorStateQ : GFactPattern protocolSig :=
  .ProtoFact .stI1 [mv 0, mv 5, mv 1, mv 7, mv 2]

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
                [.close .contra,
                 closeFreshKnowledgePlan
                  (mv 2) (mv 7) (mv 8) (mv 9) (mv 10) (mv 14)]],
             -- Attacker construction: `KU(s)` is already present; the new
             -- obligation is the registered session key `KU(?7)`.
             closeFreshKnowledgePlan
               (mv 7) (mv 8) (mv 9) (mv 10) (mv 11) (mv 12)]]]]]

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

private def nonceSecrecySeed : Ctx protocolSig :=
  [.observed secretQ ⟨0⟩,
   .formula (.and nonceKnowledge noRevealEscape)]

/-- Kernel computation checks both AND--OR refinements and the explicit plan
which consumes their fact-only cases. -/
example :
    checkPlan registry nonceSources nonceSecrecySeed nonceSecrecyWoHonestyPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- The requested first secrecy theorem, proved by the supplied finite plan and
the proof-carrying AND--OR sources. -/
theorem nonce_secrecy_check : nonceSecrecyWoHonestyProperty := by
  unfold nonceSecrecyWoHonestyProperty
  check nonceSecrecyWoHonestyPlan using nonceSources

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
      (.and (.action (.ProtoAction .reveal [mv 3]) ⟨1⟩)
        (.action (.ProtoAction .honest [mv 3]) ⟨0⟩))))

example : nonceSecrecyFullConsequent.toNNF false =
    .and nonceKnowledge noRevealHonestEscape := by
  rfl

private def registerQ (a₁ a₂ key : protocolSig.GTermPattern) :
    GActionPattern protocolSig :=
  .ProtoAction .register [a₁, a₂, key]

private def revealQ (x : protocolSig.GTermPattern) : GActionPattern protocolSig :=
  .ProtoAction .reveal [x]

/-- Compromise revealed a registered psk: its registration collides with the
known one (`freshUnique`), the `Register` actions equate the agents
(`stepActionEq`), and the rewritten `Reveal` meets the antecedent's `Honest`
at the or-escape closer. -/
private def revealEscapePlan (a₁ a₂ key f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .psk [f, f₁, key]))
    [.reduce (.freshUnique key)
      [.reduce (.stepActionEq (registerQ a₁ a₂ key) (registerQ f f₁ key))
        [.reduce (.rewriteObserved (revealQ f) f a₁)
          [.close .contra]]]]

/-- Compromise revealed a structured ciphertext: impossible, since a revealed
value is a registered psk with a fresh payload (fresh-function closer). -/
private def revealCipherPlan (cipher f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.ProtoFact .psk [f, f₁, cipher]))
    [.close .contra]

/-- `Out(t)` for the honest nonce: compromise would make the nonce a registered
psk, colliding its `Fr` with the sender's (`freshUnique` → rule mismatch); the
honest outputs are constructor-shaped and contradict freshness. -/
private def closeFreshNoncePlan (t f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out t))
    [.reduce (.producer (.ProtoFact .psk [f, f₁, t]))
      [.reduce (.freshUnique t) [.close .contra]],
     .close .contra,
     .close .contra]

/-- `Out(key)` for the session psk: compromise is the genuine escape and is
tied to the antecedent's `Honest`; the honest outputs contradict freshness. -/
private def closeFreshPskPlan (key a₁ a₂ f f₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.Out key))
    [revealEscapePlan a₁ a₂ key f f₁,
     .close .contra,
     .close .contra]

/-- Close knowledge of the session psk `key`, whose registration (with the
`Register(a₁, a₂, key)` observation) is already in the context. -/
private def closePskKnowledgePlan
    (key a₁ a₂ f f₁ nextKey g g₁ : protocolSig.GTermPattern) :
    Refutation.Plan protocolSig :=
  .reduce (.producer (.KU key))
    [.reduce (.producer (.KD key))
      [closeFreshPskPlan key a₁ a₂ f f₁,
       .reduce (.producer (.Out (firstCipherP key nextKey)))
        [revealCipherPlan (firstCipherP key nextKey) g g₁,
         .reduce (.freshUnique key) [.close .contra]]]]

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
           .reduce (.producer (.ProtoFact .setupI [mv 0, mv 5, mv 1, mv 7]))
            [.reduce (.producer (.ProtoFact .psk [mv 0, mv 1, mv 7]))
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

private def nonceSecrecyFullSeed : Ctx protocolSig :=
  [.observed secretQ ⟨0⟩,
   .formula (.and nonceKnowledge noRevealHonestEscape)]

example :
    checkPlan registry nonceSources nonceSecrecyFullSeed nonceSecrecyFullPlan = true := by
  native_decide

set_option maxRecDepth 8000 in
/-- **Full nonce secrecy**, with the original `minimal.spthy` escape
`∃X #r. Reveal(X) @ #r ∧ Honest(X) @ #i`. -/
theorem nonce_secrecy_full_check : nonceSecrecyProperty := by
  unfold nonceSecrecyProperty
  check nonceSecrecyFullPlan using nonceSources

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
    (.reduce (.decomposeFormula (.and formulaA formulaB)) [.close .contra]) = true := by
  rfl

example : checkPlan registry []
    [.formula (.or formulaA formulaB), .formula notFormulaA,
      .formula (.atom false atomB)]
    (.reduce (.decomposeFormula (.or formulaA formulaB))
      [.close .contra, .close .contra]) = true := by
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
  subset := fun _ h => sources.subset (by simpa using h)
  complete := by
    intro dt htr k hk qv hproduces
    simpa using sources.complete htr hk hproduces

private def anyKUSources : SourceRefinement registry where
  pattern := .KU (mv 0)
  sourcesFor := fun σ =>
    reversedSources (registry.rawSources (.KU ((mv 0).subst σ.toSubst)))

private def kuSourceCtx : Ctx protocolSig :=
  [.factInState (.KU (mv 17)) ⟨0⟩]

example :
    checkReduction registry [anyKUSources] kuSourceCtx (.producer (.KU (mv 17))) =
      some (producerBranches registry [anyKUSources] kuSourceCtx (.KU (mv 17))) := by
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
  check runningPlan using [anyKUSources]

end TamaleanMinimalExample.RefutationPlans
