import TamaleanCore.DSL
import TamaleanCore.TamarinFrontend
import TamaleanCore.RefutationInteractive
import TamaleanTheories.DH

/-!
# A leaf benchmark over a non-trivial equational theory

Every `check_open` user in the repo sits over `MinimalPSK`, whose carrier is the free
algebra with a destructor layer — the one carrier where `normTerm` is the *identity* on
everything a run can produce.  Tuning the leaf closer against those goals would tune it
against the degenerate case.

This model exists to produce leaf goals over a carrier that genuinely normalizes.  It is
deliberately tiny: the point is not protocol realism but that every term in a realized
leaf carries a real `exp` normalizer, which is what the closer has to cope with.

**Why the commutation fragment and not the full group.**  Over full `diffie-hellman` the
honest-fresh `KU` source does not exist at all: `exp(x, one) = x` collapses a function
application onto a fresh name, so `FreshSafeOnConstructors` is false.  That is a genuine
theory-level fact, not a gap in this model -- but it stops a refutation in *source
analysis*, one layer above the leaf closer, so no leaf is ever reached.  The fragment has
no collapse rule, so freshness is available while `normTerm` still genuinely normalizes
(exponent towers are reordered).  That is exactly the combination a leaf benchmark needs.
-/

tamarin_theory DhLeaf
builtins: diffie-hellman-commutation

rule gen:
  [ Fr(~x) ]
  --[ Gen($A, ~x) ]->
  [ !Exp($A, ~x), Out('g'^~x) ]

rule reveal:
  [ !Exp($A, x) ]
  --[ Reveal($A) ]->
  [ Out(x) ]
end

namespace TamaleanDHExample.LeafBench

open TamaleanCore DhLeaf

/- The carrier really is Tamarin's DH group, and it is NOT the identity: that is the whole
point of the benchmark. -/
example : registry.theory.constructorStructural = false := rfl
example : registry.theory.normTerm
    (.func .exp [.func .exp [.const "g", .fresh 0], .fresh 1])
  = registry.theory.normTerm
      (.func .exp [.func .exp [.const "g", .fresh 1], .fresh 0]) := rfl


/-- The generated registry has the standard attacker-prefix shape the generic source
classifiers need — over the builtin's symbols, whose theory-deconstruction rules (`d_exp`)
the attacker also has. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, [gen, reveal], rfl, by decide, by decide⟩

/-- The one source refinement this benchmark needs: a fresh value the attacker knows was
either deconstructed out of something, or revealed.  Available here because the fragment
has no collapse rule, so its carrier is `freshSafe`. -/
def sources : List (SourceRefinement registry) :=
  [AtomicSources.honestFreshKUSources registry registry_standard
    (GRuleRegistry.frFromFresh_of_B (by decide))]

/-- **The benchmark property**: a generated exponent stays secret unless its owner is
compromised.  The refutation's compromise branch is the open leaf we want to study. -/
def expSecrecy : Prop :=
  tamarinProperty
    All A x #i #k.
    Gen(A, x) @ #i & Fresh(x) @ #k
      ==> not (Ex #j. K(x) @ #j)
        | (Ex #r. Reveal(A) @ #r)


/-! ## The leaf

`check_open` kernel-checks the plan's reduction spine and hands back whatever the
syntactic closer cannot discharge.  A deliberately *partial* plan is all this benchmark
needs: the point is not a complete refutation but a realized leaf over a carrier that
genuinely normalizes, so the leaf-closing automation can be measured against it.

Meta numbering read off the seed the tactic builds: `A = ?0`, `x = ?1`, with the observed
`Gen`/`Fresh` at slots 0/1 and the negated consequent introducing slot 2.
-/

/-- A metavariable pattern, as the examples spell it. -/
def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

def genQ : GActionPattern protocolSig := .ProtoAction .Gen [mv 0, mv 1]

def knowledge : NNFFormula protocolSig :=
  .exT ⟨2⟩ (.atom true (.action (.K (mv 1)) ⟨2⟩))

def noReveal : NNFFormula protocolSig :=
  .allT ⟨2⟩ (.atom false (.action (.ProtoAction .Reveal [mv 0]) ⟨2⟩))

/-- Reduce far enough to realize a leaf, then stop. -/
def leafPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and knowledge noReveal))
    [.reduce (.openExistsAction knowledge)
      [.close .contra]]


/-! ### Reproducing a leaf

    theorem probe : expSecrecy := by
      unfold expSecrecy
      check_open leafPlan using sources

fails with `the leaf cocktail did not close open leaf 0` and prints the realized leaf.
That is the intended use: the plan above is deliberately partial, so the leaf is one the
closer is *not* expected to discharge -- it is there to be read, and to measure the
automation against a goal whose every observation carries a real normalizer:

    henv : dt.actionAtIdx (registry.theory.normAction (GAction.K (tv {val := 1}))) (iv {val := 3})
         ∧ (∀ k, ¬dt.actionAtIdx (registry.theory.normAction (Reveal [tv {val := 0}])) k) ∧ ...
     ⊢ False

Note this leaf carries ONE spelling of the carrier.  MinimalPSK's leaves mix
`ofRTheoryCS` with `ofRTheory`, which is an artifact of its folded-destructor carrier
rather than of having a theory at all -- so canonicalizing spellings is a MinimalPSK
problem, while coping with a non-identity `normTerm` is the general one.
-/


/-! ## The full plan, and the compromise leaf

`certify` stops on this model with "no source refinement engages for `KU(?1)`".  Writing
the refutation by hand shows why, and it is a property of the *carrier*, not of the
model: on a carrier that genuinely normalizes and has `constructorStructural = false`
every rule instantiation (`actionOrigin`, `producer`) **freshens** the rule's own
variables and records *equations* to the query, where MinimalPSK's syntactic carrier
would have substituted.  Four consequences shape the plan below.

1. **`consumes` is refused.**  Its bridge `actionConsumesFactCheckCS` is gated on
   `certActionGate` (a constructor-structural carrier with a constructor-built query, or
   the pattern-local `argwiseNormal` condition), refused here at every offset.  The `K(x) ⇝ KU(x)` step therefore goes through
   `actionOrigin (K ?1)` instead, which surfaces `isend` at `#3` with premise `KU(?2)`
   and `?2 = ?1`, followed by a `rewriteFact` along that equation.
2. **The honest-fresh guard reads `frPremise` literally.**  `actionOrigin genQ` records
   `gen` at `#0` consuming `Fr(?3)` with `?3 = ?1`, so `honestFreshSlot? ?1` finds
   nothing and `producer (KU ?1)` splits into the four raw attacker cases.  Rewriting the
   query onto the rule's own fresh meta -- `KU(?1) ⇝ KU(?3)` -- makes the refinement
   engage with its single "learned via KD" case.  This is the ordering `certify` does not
   find.
3. **The `contra` closer's fresh-vs-function disjunct is one-hop literal too.**  Splitting
   `Out(?5)` gives the honest branch `exp($g, ?6) = ?5` next to `?5 = ?3` and
   `isFresh(?3)`, which survives; rewriting to `Out(?3)` first yields `exp($g, ?6) = ?3`
   directly and the branch is pruned.  So the honest `gen` output is *not* an open leaf.
4. **No reified step can collide the two `gen` instances.**  The compromise branch chases
   `!Exp(?6, ?3)` to a second `gen` at `#7` consuming `Fr(?8)` with `?8 = ?3`.
   `freshUnique` matches `Fr` patterns literally, `rewriteFact` only ever adds a
   `factInState` (never an `frPremise`), and `chainUnique` sits behind the same
   `certActionGate` as `consumes`.  The collision `#7 = #0`, hence `?9 = ?0`, hence
   `Reveal(?0)` against the negated escape, is therefore left to the leaf closer.

Meta bookkeeping, read off `visualize` at each node: `A = ?0`, `x = ?1`; the witness of
the knowledge existential lands at `#3`; `isend` there freshens `?2`; `gen` at `#0`
freshens `?3` (the exponent) and `?4` (the agent); the `KD` coercion sits at `#4`, `irecv`
at `#5` with `Out(?5)`; `reveal` at `#6` with `!Exp(?6, ?7)` and `Reveal(?6)`; the second
`gen` at `#7` with `Fr(?8)` and `Gen(?9, ?8)`. -/

def kQ : GActionPattern protocolSig := .K (mv 1)

def revealQ (a : protocolSig.GTermPattern) : GActionPattern protocolSig :=
  .ProtoAction .Reveal [a]

def expF (a x : protocolSig.GTermPattern) : GFactPattern protocolSig :=
  .ProtoFact .Exp [a, x]

/-- **The plan.**  With the checker's reduction gates pattern-local, the sharp reductions are
live on this carrier: `consumes` relates the `K` observation to `KU` directly, the honest-fresh
refinement engages on `KU ?1` without a rewrite, and the two `gen` instances are collided by
`freshUnique` + `stepActionEq` inside the checker rather than being left to the leaf closer.

The trailing `[]` is deliberate: after `rewriteObserved`, `Reveal(?0) @ #6` meets the negated
escape `∀k, ¬Reveal(?0)@k` and the branch is pruned by `contra`, so there is no sub-plan.

**The attacker's theory deconstruction.**  The `KD(?1)` producer step now also offers the
attacker's `d_exp` rules (`[KD x, KU y] --> [KD x^y]` at either position,
`AttackerRules.kdTheoryRule`).  Both branches are pruned on the spot — `exp(?a, ?b) = ?1`
against `isFresh(?1)` — so the step still has the single `irecv` case.  But a `KD`
conclusion at the non-argwise head `exp` now exists in the registry, so the sharp fact gate
(`registry.conclusionsArgwiseNormal`) refuses to substitute at `KD` queries: `irecv` is
instantiated with a fresh `Out(?2)` and the equation `?2 = ?1`.  One `rewriteFact` puts the
output back on `?1`, and every later freshened meta moves up by one (`reveal` at `#6` now
carries `!Exp(?3, ?4)`, the second `gen`'s agent is `?3`). -/
def expSecrecyPlan : Refutation.Plan protocolSig :=
  .reduce (.decomposeFormula (.and knowledge noReveal))
    [.reduce (.openExistsAction knowledge)
      [.reduce (.consumes kQ (.KU (mv 1)) 2)
        [.reduce (.actionOrigin genQ)
          [.reduce (.producer (.KU (mv 1)))
            [.reduce (.producer (.KD (mv 1)))
              [.reduce (.rewriteFact (.Out (mv 2)) (mv 2) (mv 1))
                [.reduce (.producer (.Out (mv 1)))
                  [.reduce (.rewriteFact (expF (mv 3) (mv 4)) (mv 4) (mv 1))
                    [.reduce (.producer (expF (mv 3) (mv 1)))
                      [.reduce (.freshUnique (mv 1))
                        [.reduce (.stepActionEq genQ (.ProtoAction .Gen [mv 3, mv 1]))
                          [.reduce (.rewriteObserved (revealQ (mv 3)) (mv 3) (mv 0))
                            []]]]]]]]]]]]]

def expSecrecySeed : Refutation.Checker.Ctx protocolSig :=
  [.observed genQ ⟨0⟩, .observed (.Fresh (mv 1)) ⟨1⟩, .formula (.and knowledge noReveal)]

/-- Kernel-checked, without `native_decide`: the plan's spine is accepted and **no leaf is
left open** -- the refutation is complete. -/
example :
    Refutation.Checker.checkPlanLeaves registry sources expSecrecySeed expSecrecyPlan
      = some [] := by
  decide +kernel

/-- **The benchmark property, proved.**  Over a carrier that genuinely normalizes. -/
theorem expSecrecy_check_open : expSecrecy := by
  unfold expSecrecy
  check_open expSecrecyPlan using sources

/-! ### The compromise leaf

    theorem expSecrecy_check_open : expSecrecy := by
      unfold expSecrecy
      check_open expSecrecyPlan using sources

fails with `check_open: the leaf cocktail did not close open leaf 0`.  The realized leaf
(the same goal `check_open? expSecrecyPlan using sources` hands back) has, besides the
trace hypotheses `dt✝ : GDetailedTrace protocolSig`, `a✝² : registry.DetailedTraces dt✝`,
`a✝¹ : dt✝.FreshUnique`, the antecedent witnesses `t✝¹ t✝ : protocolSig.GTerm`,
`k✝¹ k✝ : ℕ`, `a✝ : registry.actionAtIdx dt✝ (GAction.ProtoAction Action.Gen
[registry.theory.normTerm t✝¹, registry.theory.normTerm t✝]) k✝¹ ∧ registry.actionAtIdx
dt✝ (GAction.Fresh (registry.theory.normTerm t✝)) k✝`, and the valuations
`tv : protocolSig.TermValuation`, `iv : TimeValuation`, the single hypothesis `henv`,
whose conjuncts are (verbatim, one per line):

      dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Reveal [tv { val := 9 }])) (iv { val := 6 })
      iv { val := 7 } < iv { val := 6 }
      (∃ (h : iv { val := 7 } < List.length dt✝), dt✝[iv { val := 7 }].lawfulRule = gen)
      GTerm.IsFresh (registry.theory.normTerm (tv { val := 8 }))
      GTerm.IsConst (registry.theory.normTerm (tv { val := 9 }))
      dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Gen [tv { val := 9 }, tv { val := 8 }])) (iv { val := 7 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 7 }) dt✝) s ∧ (registry.theory.normFact (GFact.Fr (tv { val := 8 })) ∈ s.linear ∨ registry.theory.normFact (GFact.Fr (tv { val := 8 })) ∈ s.persistent))
      (∃ (h : iv { val := 7 } < List.length dt✝), registry.theory.normFact (GFact.Fr (tv { val := 8 })) ∈ filterLinear dt✝[iv { val := 7 }].premise)
      registry.theory.normTerm (tv { val := 9 }) = registry.theory.normTerm (tv { val := 6 })
      registry.theory.normTerm (tv { val := 8 }) = registry.theory.normTerm (tv { val := 3 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 6 }) dt✝) s ∧ (registry.theory.normFact (GFact.ProtoFact Fact.Exp [tv { val := 6 }, tv { val := 3 }]) ∈ s.linear ∨ registry.theory.normFact (GFact.ProtoFact Fact.Exp [tv { val := 6 }, tv { val := 3 }]) ∈ s.persistent))
      iv { val := 6 } < iv { val := 5 }
      (∃ (h : iv { val := 6 } < List.length dt✝), dt✝[iv { val := 6 }].lawfulRule = reveal)
      GTerm.IsConst (registry.theory.normTerm (tv { val := 6 }))
      dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Reveal [tv { val := 6 }])) (iv { val := 6 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 6 }) dt✝) s ∧ (registry.theory.normFact (GFact.ProtoFact Fact.Exp [tv { val := 6 }, tv { val := 7 }]) ∈ s.linear ∨ registry.theory.normFact (GFact.ProtoFact Fact.Exp [tv { val := 6 }, tv { val := 7 }]) ∈ s.persistent))
      (∃ (h : iv { val := 6 } < List.length dt✝), registry.theory.normFact (GFact.ProtoFact Fact.Exp [tv { val := 6 }, tv { val := 7 }]) ∈ dt✝[iv { val := 6 }].premise)
      registry.theory.normTerm (tv { val := 7 }) = registry.theory.normTerm (tv { val := 3 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 5 }) dt✝) s ∧ (registry.theory.normFact (GFact.Out (tv { val := 3 })) ∈ s.linear ∨ registry.theory.normFact (GFact.Out (tv { val := 3 })) ∈ s.persistent))
      iv { val := 5 } < iv { val := 4 }
      (∃ (h : iv { val := 5 } < List.length dt✝), dt✝[iv { val := 5 }].lawfulRule = AttackerRules.irecv protocolSig)
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 5 }) dt✝) s ∧ (registry.theory.normFact (GFact.Out (tv { val := 5 })) ∈ s.linear ∨ registry.theory.normFact (GFact.Out (tv { val := 5 })) ∈ s.persistent))
      (∃ (h : iv { val := 5 } < List.length dt✝), registry.theory.normFact (GFact.Out (tv { val := 5 })) ∈ dt✝[iv { val := 5 }].premise)
      registry.theory.normTerm (tv { val := 5 }) = registry.theory.normTerm (tv { val := 3 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 4 }) dt✝) s ∧ (registry.theory.normFact (GFact.KD (tv { val := 3 })) ∈ s.linear ∨ registry.theory.normFact (GFact.KD (tv { val := 3 })) ∈ s.persistent))
      iv { val := 4 } < iv { val := 3 }
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 3 }) dt✝) s ∧ (registry.theory.normFact (GFact.KU (tv { val := 3 })) ∈ s.linear ∨ registry.theory.normFact (GFact.KU (tv { val := 3 })) ∈ s.persistent))
      (∃ (h : iv { val := 0 } < List.length dt✝), dt✝[iv { val := 0 }].lawfulRule = gen)
      GTerm.IsFresh (registry.theory.normTerm (tv { val := 3 }))
      GTerm.IsConst (registry.theory.normTerm (tv { val := 4 }))
      dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Gen [tv { val := 4 }, tv { val := 3 }])) (iv { val := 0 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 0 }) dt✝) s ∧ (registry.theory.normFact (GFact.Fr (tv { val := 3 })) ∈ s.linear ∨ registry.theory.normFact (GFact.Fr (tv { val := 3 })) ∈ s.persistent))
      (∃ (h : iv { val := 0 } < List.length dt✝), registry.theory.normFact (GFact.Fr (tv { val := 3 })) ∈ filterLinear dt✝[iv { val := 0 }].premise)
      registry.theory.normTerm (tv { val := 4 }) = registry.theory.normTerm (tv { val := 0 })
      registry.theory.normTerm (tv { val := 3 }) = registry.theory.normTerm (tv { val := 1 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 3 }) dt✝) s ∧ (registry.theory.normFact (GFact.KU (tv { val := 1 })) ∈ s.linear ∨ registry.theory.normFact (GFact.KU (tv { val := 1 })) ∈ s.persistent))
      (∃ (h : iv { val := 3 } < List.length dt✝), dt✝[iv { val := 3 }].lawfulRule = AttackerRules.isend protocolSig)
      dt✝.actionAtIdx (registry.theory.normAction (GAction.K (tv { val := 2 }))) (iv { val := 3 })
      (∃ s, GSteps registry { linear := 0, persistent := ∅ } (List.take (iv { val := 3 }) dt✝) s ∧ (registry.theory.normFact (GFact.KU (tv { val := 2 })) ∈ s.linear ∨ registry.theory.normFact (GFact.KU (tv { val := 2 })) ∈ s.persistent))
      (∃ (h : iv { val := 3 } < List.length dt✝), registry.theory.normFact (GFact.KU (tv { val := 2 })) ∈ dt✝[iv { val := 3 }].premise)
      registry.theory.normTerm (tv { val := 2 }) = registry.theory.normTerm (tv { val := 1 })
      dt✝.actionAtIdx (registry.theory.normAction (GAction.K (tv { val := 1 }))) (iv { val := 3 })
      (∃ k, dt✝.actionAtIdx (registry.theory.normAction (GAction.K (tv { val := 1 }))) k)
      (∀ (k : ℕ), ¬dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Reveal [tv { val := 0 }])) k)
      dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Gen [tv { val := 0 }, tv { val := 1 }])) (iv { val := 0 })
      dt✝.actionAtIdx (registry.theory.normAction (GAction.Fresh (tv { val := 1 }))) (iv { val := 1 })
      (∃ k, dt✝.actionAtIdx (registry.theory.normAction (GAction.K (tv { val := 1 }))) k)
      ∀ (k : ℕ), ¬dt✝.actionAtIdx (registry.theory.normAction (GAction.ProtoAction Action.Reveal [tv { val := 0 }])) k

with goal `⊢ False`.

The leaf *is* contradictory, and the chain the closer would need is exactly item 4 above:
`a✝¹` on the two `Fr` premises (`Fr(tv 8)` at `iv 7`, `Fr(tv 3)` at `iv 0`, with
`normTerm (tv 8) = normTerm (tv 3)`) gives `iv 7 = iv 0`; `gen`'s single `Gen` action
then identifies `normTerm (tv 9) = normTerm (tv 0)`; and `Reveal [tv 9]` at `iv 6` meets
`∀ k, ¬Reveal [tv 0] @ k`.  The fixed cocktail (`omega`/`grind`/`simp_all`) does not find
it: `simp_all` makes progress but leaves the goal open.  Note that every observation here
carries a real `normTerm`/`normAction`, and that the honest-output leaf never reaches the
closer at all -- on this carrier the leaf benchmark *is* the compromise leaf. -/

end TamaleanDHExample.LeafBench
