module

public import Tamalean.Examples.DH.Model
meta import Tamalean.Examples.DH.Model

/-!
# Where a fresh name comes from, over every trace, on a carrier that collapses names

The exposure analysis (`Exposure.graphSource`) says through which outputs a fresh name that a
protocol rule drew can reach the attacker.  As a graph source of `KU(?0)` its cases are a step that
can log the name (a `coerce`, or a construction of a symbol whose application can normalize to a
name) with an output of the analysis before it.  Its certificate over every trace takes a collapse
law for the symbols whose constructions it leaves out (`Exposure.CollapseLaw`).  Diffie–Hellman's
`inv(inv(~n)) = ~n` and `exp(~n, one) = ~n` collapse constructions to names, so the law
`GTheory.FreshSafeOnConstructors`, which leaves out every constructor, fails; but a symbol at which
the carrier is argument-wise never collapses to a name (`Exposure.collapseLaw_argwise`, from the
field `GTheory.argwise_sound` every carrier has), and neither does the head of a ground equation
whose positions the table closes (`Exposure.collapseLaw_groundArgwise`).  So over a certified
theory with a model's equations the source (`Exposure.theoryGraphSource`) rests on the theory's
layer-atom law alone (`Exposure.graphSource_extendsOn_theoryNorm`), which Diffie–Hellman and xor
have, and the frontend registers it over every trace for every model over such a theory
(`Frontend.emitTheoryExposureSource`).

This file checks the source the frontend registers for the Diffie–Hellman example (`Examples/DH`,
the file `dh.spthy` read as written):

* the analysis's table, and the source's cases: at `Register_key`'s key, a `coerce` or a
  construction of `exp`, `*` or `inv`, each with `Corrupt_Ltk`'s output before it; at Alice's
  exponent, her two outputs (the table opens the exponent of `exp`); at a session identifier,
  none; at a term the context does not pin as a drawn name, the source declines;
* a signature source, copied from a hand proof of `ni_agreement_init` over every trace: the
  attacker knows a signature on a message of Bob's format only if it knew the key or Bob signed
  the message, proved by induction over the attacker's knowledge (`sig_invariant`) and stated as a
  trace formula over `KU` (`sigSource`), which the search seeds;
* `ni_agreement_init` and `i_agreement_init`, as the reader states them, proved by
  `certify_all_traces` with the signature source seeded and no redundancy criteria; with no graph
  source in place of the frontend's, the search loops on the deconstructions of a received
  `pk(~k)` until the fuel runs out.

What the two sources do not give, over every trace (`certify_all_traces`, the default fuel):

* `ni_agreement_resp` and `i_agreement_resp`: Bob receives Alice's signature on a message of
  format `'1'`, which the signature source does not cover; the search loops on the deconstructions
  of a received `pk(~k)` before it reaches a fresh name;
* `types` (stated over every trace): the signature source drops what the forger knew of the
  message, and with Bob's key known the lemma's `KU(Y)` before the receipt is not derived;
* `forward_secrecy`: the signature source does not order `KU(k)` before the signature, so a
  corruption after the claim is not excluded; and the agreed key `'g'^(x*y)` needs an argument
  about Diffie–Hellman terms that no source states.

Tamarin's counterpart is the precomputed source of `KU(~t)` with `~t` of sort fresh
(`absMsgFacts` in `precomputeSources`, `lib/theory/src/Theory/Constraint/Solver/Sources.hs`,
Tamarin `develop` 4c658fcf lines 437–439), applied where a goal `KU(t)` matches it
(`matchToGoal`, lines 279–296), and saturated under Tamarin's normal-form conditions; a
construction whose conclusion is not in normal form, such as `inv(inv(~n))`, is excluded there by
the condition that every term is normal (`hasNonNormalTerms`, `Contradictions.hs` lines 99–100).
Over every trace there is no such condition, so the source keeps the collapsing constructions as
cases, each with the same output before it.
-/

@[expose] public section

namespace Tamalean.Test.Sources.FreshNamesAllTraces

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.Normalization
open Tamalean.Examples.DH.Dh

/-! ## The carrier -/

abbrev Term := protocolSig.GTerm

/-- The registry's normalizer. -/
abbrev nrm : Term → Term := registry.theory.normTerm

/-- Tamarin's Diffie–Hellman theory, before the model's equations are layered on. -/
abbrev dhR : RTheory protocolSig.toGTermSignature := Tamalean.Theories.DHGroup.rtheory theorySymbols

/-- The theory composes with the model's equations. -/
theorem dhR_composable : dhR.Composable := Tamalean.Theories.DHGroup.rtheory_composable _

/-- The model's equations are over symbols outside the theory. -/
theorem eq_disjoint : equationRules.DisjointFrom dhR := ⟨by decide, by decide, by decide⟩

/-- The registry's normalizer is the one of the theory with the equations layered on. -/
theorem nrm_eq_norm : nrm = norm (destrTop dhR equationRules) := rfl

/-- The normalizer is argument-wise at a symbol outside the theory. -/
theorem nrm_argwise {f : Fun} (hf : rtheory.isOpaque f = true) (args : List Term) :
    nrm (.func f args) = .func f (args.map nrm) :=
  rtheory.gated.argwise f hf args

/-- **Where a signature in a normal form comes from**: a `sign`-headed subterm of the normal form
of `f(args)` is that normal form itself, at `f = sign`, or lies in the normal form of an
argument.  Normalization builds no signature: the theory's rules are over its own symbols
(`Composable.alien_subterm`), and the model's equations return a subterm of an argument or the
ground `true`. -/
theorem sign_sub {m k : Term} {f : Fun} {args : List Term}
    (h : (GTerm.func Fun.sign [m, k]).IsSubterm (nrm (.func f args))) :
    (f = Fun.sign ∧ GTerm.func Fun.sign [m, k] = nrm (.func f args)) ∨
      ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
  have hval : nrm (.func f args) =
      destrTop dhR equationRules f (args.map (norm (destrTop dhR equationRules))) := by
    rw [nrm_eq_norm, norm_func]
  rw [hval] at h ⊢
  set cs := args.map (norm (destrTop dhR equationRules)) with hcs
  have hmap : ∀ c ∈ cs, (GTerm.func Fun.sign [m, k]).IsSubterm c →
      ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
    intro c hc hsub
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact ⟨a, ha, hsub⟩
  have hcsR : ∀ c ∈ cs, Canon dhR.top c := by
    intro c hc'
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc'
    exact canon_c_to_r dhR equationRules eq_disjoint
      (canon_norm (destrTop_topCanon dhR equationRules dhR_composable eq_disjoint) a)
  -- an application kept as it is
  have kept : destrTop dhR equationRules f cs = .func f cs →
      (f = Fun.sign ∧ GTerm.func Fun.sign [m, k] = destrTop dhR equationRules f cs) ∨
        ∃ a ∈ args, (GTerm.func Fun.sign [m, k]).IsSubterm (nrm a) := by
    intro hk
    rw [hk] at h
    rcases isSubterm_func_cases h with he | ⟨c, hc, hsub⟩
    · refine .inl ⟨?_, by rw [hk, he]⟩
      injection he with hf
      exact hf.symm
    · exact .inr (hmap c hc hsub)
  cases hr : equationRules.ruleFor f with
  | none =>
      rw [destrTop_of_none _ _ hr] at h ⊢
      cases hop : dhR.isOpaque f with
      | false =>
          obtain ⟨c, hc, hsub⟩ := dhR_composable.alien_subterm f hop cs _ h
            (fun g bs he => by cases he; decide)
          exact .inr (hmap c hc hsub)
      | true =>
          have hk := top_opaque_id dhR hop hcsR
          rw [← destrTop_of_none dhR equationRules hr] at h hk ⊢
          exact kept hk
  | some r =>
      have hrm := (equationRules.ruleFor_some hr).1
      have hhead := (equationRules.ruleFor_some hr).2
      cases hm : dmatchList r.args cs [] with
      | none =>
          have hop : dhR.isOpaque f = true := hhead ▸ eq_disjoint.head_opaque r hrm
          have hk : destrTop dhR equationRules f cs = .func f cs := by
            rw [destrTop_of_nomatch _ _ hr hm]
            exact top_opaque_id dhR hop hcsR
          exact kept hk
      | some σ =>
          rw [destrTop_of_match _ _ hr hm] at h
          rcases match_result_cases equationRules hrm hm with ⟨c, hc, hsub⟩ | hg
          · exact .inr (hmap c hc (h.trans hsub))
          · exfalso
            rcases ground_result_cases dhR equationRules eq_disjoint hrm hg (DBind.toVal σ) with
              ⟨s, hs⟩ | ⟨c, -, hv, -, -, -⟩
            · rw [hs] at h; cases h
            · rw [hv] at h
              cases h with
              | func ha _ => cases ha

/-! ## The source of a fresh name

The frontend registers the exposure analysis of the model as its graph source over every trace
(`registry_exposureGraphSource`, `Frontend.emitTheoryExposureSource`), with the open table of the
theory and the model's equations.  The table is the analysis's result, written out as data and
checked by the kernel against the analysis (`registry_exposureTable_valid`); its certificate is
`graphSource_extendsOn_theoryNorm`, from the theory's layer-atom law alone
(`registry_exposureGraphSource_extendsOn`). -/

section FreshSource

open Tamalean.Core.Exposure Tamalean.Core.Refutation.Checker

/-- **The analysis's result**, for each rule that draws a fresh name: the outputs through which the
name can reach the attacker.  `Register_key`'s key only through `Corrupt_Ltk`'s output (`pk(~k)`
hides it); Alice's and Bob's session identifiers through none; Alice's and Bob's exponents through
their own outputs, since the table opens the exponent of `exp`. -/
def table : List (ExposureEntry protocolSig) :=
  [⟨Register_key, [(Corrupt_Ltk, .metaVar ⟨1⟩, ⟨1⟩)]⟩,
   ⟨Alice_init, []⟩,
   ⟨Alice_send, [(Alice_send, .func .«exp» [.const "g", .metaVar ⟨5⟩], ⟨5⟩),
     (Alice_recvAndSend, .func .«sign» [.func .«format» [.const "1", .metaVar ⟨1⟩, .metaVar ⟨2⟩,
       .metaVar ⟨6⟩, .func .«exp» [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩], ⟨5⟩)]⟩,
   ⟨Bob_init, []⟩,
   ⟨Bob_recvAndSend, [(Bob_recvAndSend, .func .«sign» [.func .«format» [.const "0", .metaVar ⟨1⟩,
     .metaVar ⟨2⟩, .metaVar ⟨6⟩, .func .«exp» [.const "g", .metaVar ⟨5⟩]], .metaVar ⟨3⟩], ⟨5⟩)]⟩]

/-- The frontend's table is this one. -/
example : registry_exposureTable = table := rfl

/-- The frontend emits with it the protocol fact positions each entry's analysis followed, the
clean positions of its rule, at which the kernel checked the table when the model was read
(`registry_exposureTable_valid`, by `tableValidAt`), without computing them again. -/
example : registry_exposureFollowed = table.map fun e =>
    cleanPositions registry_exposureArgwise registry_exposureOpen [] e.rule registry.rules := by
  decide +kernel

/-- The check needs the positions closed: following the key's position of `!Sk` too, which
`Register_key` fills with the key it draws, fails it. -/
example : tableValidAt registry_exposureArgwise registry_exposureOpen [] registry.rules
    registry_exposureTable (registry_exposureFollowed.map ((.«Sk», 1) :: ·)) = false := by
  decide +kernel

/-- **The source**: at `KU(?0)` where the context pins `?0` as a name a protocol rule drew, a step
that can log the name (a `coerce`, or a construction of a symbol at which a normal form can be a
name) with a terminal site of the rule's entry before it. -/
abbrev freshSource : GraphSource protocolSig := registry_exposureGraphSource

/-- It is the source of the open table of the theory and the model's equations. -/
example : freshSource = theoryGraphSource registry dhR equationRules table := rfl

/-- It is the model's one graph source over every trace, which `certify_all_traces` reads: over
Diffie–Hellman the frontend makes no source table over every trace. -/
example : DefaultGraphSources.sources (registry := registry) = [freshSource] := rfl

/-! ### Its cases -/

private def mv (n : Nat) : protocolSig.GTermPattern := .metaVar ⟨n⟩

/-- A step of `rule`, whose parameters are `?0`, `?1`, …, at `#0`, and `KU(?k)` at `#1`. -/
private def ctxAt (rule : GLawfulProtocolRule protocolSig) (k : Nat) : Ctx protocolSig :=
  [.node ⟨0⟩ (Node.ofSubst rule fun x => .metaVar x), Constraint.observed (.KU (mv k)) ⟨1⟩]

/-- The cases at `KU(?k)` logged at `#1`. -/
private def casesAt (rule : GLawfulProtocolRule protocolSig) (k : Nat) :
    Option (List (Supply × Ctx protocolSig)) :=
  graphActionCases? registry [freshSource] (Supply.ofCtx (ctxAt rule k)) (ctxAt rule k) ⟨1⟩
    (.KU (mv k))

/-- The rules of the nodes a case adds, in order. -/
private def caseRules (rule : GLawfulProtocolRule protocolSig) (k : Nat) :
    Option (List (List String)) :=
  (casesAt rule k).map fun cs => cs.map fun c =>
    (c.2.take (c.2.length - (ctxAt rule k).length)).filterMap fun d => match d with
      | .node _ n => some n.rule.rule.name
      | _ => none

-- At `Register_key`'s key: a `coerce` or a construction of `exp`, `*` or `inv` logs it, and
-- `Corrupt_Ltk` output it before.  `verify`'s construction is no case: its normal form is never a
-- name.
#guard caseRules Register_key 0 == some [["coerce", "Corrupt_Ltk"], ["ku_exp", "Corrupt_Ltk"],
  ["ku_mult", "Corrupt_Ltk"], ["ku_inv", "Corrupt_Ltk"]]

-- At Alice's exponent: her own two outputs, `'g'^~x` and her signed message, which carries it.
#guard caseRules Alice_send 5 == some [["coerce", "Alice_send", "fr"],
  ["coerce", "Alice_recvAndSend", "isend"], ["ku_exp", "Alice_send", "fr"],
  ["ku_exp", "Alice_recvAndSend", "isend"], ["ku_mult", "Alice_send", "fr"],
  ["ku_mult", "Alice_recvAndSend", "isend"], ["ku_inv", "Alice_send", "fr"],
  ["ku_inv", "Alice_recvAndSend", "isend"]]

-- At Alice's session identifier: no output, so no case, and the goal is closed.
#guard caseRules Alice_init 0 == some []

-- At a term the context does not pin as a name a rule drew (`Register_key`'s public name), the
-- source declines, and the rules solve the goal.
#guard caseRules Register_key 1 == none

end FreshSource

/-! ## Where the protocol's state facts come from -/

/-- A term valuation given by a list of values. -/
def valOf (ts : List Term) : protocolSig.TermValuation :=
  fun id => ts.getD id.val (.const "undef")

/-- Facts in a reachable state are normalized. -/
theorem normFact_of_mem {dt : GDetailedTrace protocolSig} {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {f : GFact protocolSig} (hf : f ∈ state) : registry.theory.normFact f = f := by
  have hstateNorm : state.Normalized registry.theory :=
    hpre.state_normalized (initialState_normalized registry.theory)
  rcases hf with hlinear | hpersistent
  · exact hstateNorm.1 _ hlinear
  · exact hstateNorm.2 _ hpersistent

section Provenance

variable {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)

include htr in
/-- `!Sk(a, s)` is made only by `Register_key`, which drew `s` fresh for the public name `a`. -/
theorem sk_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a s : Term} (h : GFact.ProtoFact Fact.Sk [a, s] ∈ state) :
    ∃ p, ∃ hp : p < dt.length, p < i ∧ (dt[p]'hp).lawfulRule = Register_key ∧
      GFact.Fr s ∈ filterLinear (dt[p]'hp).premise ∧
      nrm ((dt[p]'hp).valuation ⟨1⟩) = a ∧ nrm ((dt[p]'hp).valuation ⟨0⟩) = s ∧
      a.IsConst ∧ s.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨ha, hs⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT
      registry.theory (valOf [a, s]) ∈ state := by
    simpa [valOf, ha, hs] using h
  obtain ⟨p, hp, hpi, hrule, hconcl, hside, _s0, _hpre0, _hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Sk [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Sk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules = [Register_key] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Register_key, Register_keyRule, htheory, valOf, ha, hs] at hconcl
  obtain ⟨rfl, rfl⟩ := hconcl
  simp only [GStep.sideConditionsHold, hrule, Register_key, Register_keyRule, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, GTermCondition.evalT,
    GTermPattern.eval_metaVar, htheory] at hside
  refine ⟨p, hp, hpi, hrule, fr_mem_filterLinear ?_, rfl, rfl, hside.2, hside.1⟩
  rw [GStep.mem_premise, hrule]
  exact ⟨.Fr (.metaVar ⟨0⟩), by simp [Register_key, Register_keyRule], by simp [htheory]⟩

include htr in
/-- `!Pubk(a, t)` is made only by `Register_key`, for a public name `a`. -/
theorem pubk_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {a t : Term} (h : GFact.ProtoFact Fact.Pubk [a, t] ∈ state) : a.IsConst := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨ha, ht⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Pubk [.metaVar ⟨0⟩, .metaVar ⟨1⟩]).evalT
      registry.theory (valOf [a, t]) ∈ state := by
    simpa [valOf, ha, ht] using h
  obtain ⟨p, hp, -, hrule, hconcl, hside, -⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk [.metaVar ⟨0⟩, .metaVar ⟨1⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Pubk
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩])).rules = [Register_key] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Register_key, Register_keyRule, htheory, valOf, ha, ht] at hconcl
  simp only [GStep.sideConditionsHold, hrule, Register_key, Register_keyRule, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, GTermCondition.evalT,
    GTermPattern.eval_metaVar, htheory] at hside
  rw [hconcl.1]
  exact hside.2

include htr in
/-- `Setup_Alice(rid, A, B, skA, skB)` is made only by `Alice_init`, from `!Sk(A, skA)`: `skA` is a
fresh name. -/
theorem setupAlice_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 : Term}
    (h : GFact.ProtoFact Fact.Setup_Alice [x0, x1, x2, x3, x4] ∈ state) : x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Alice
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).rules = [Alice_init] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Alice_init, Alice_initRule, htheory, valOf, h0, h1, h2, h3, h4] at hconcl
  have hSk : GFact.ProtoFact Fact.Sk [x1, x3] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], by simp [Alice_init, Alice_initRule],
      by simp [htheory, hconcl]⟩
  exact (sk_origin htr hpre0 hSk).choose_spec.choose_spec.2.2.2.2.2.2

include htr in
/-- `Setup_Bob(rid, B, A, skB, skA)` is made only by `Bob_init`, from `!Sk(B, skB)` and
`!Pubk(A, pk(skA))`: `B` and `A` are public names, `skB` a fresh name. -/
theorem setupBob_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 : Term}
    (h : GFact.ProtoFact Fact.Setup_Bob [x0, x1, x2, x3, x4] ∈ state) :
    x1.IsConst ∧ x2.IsConst ∧ x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩])).producer
      (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.Setup_Bob
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩])).rules = [Bob_init] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Bob_init, Bob_initRule, htheory, valOf, h0, h1, h2, h3, h4] at hconcl
  have hSk : GFact.ProtoFact Fact.Sk [x1, x3] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Sk [.metaVar ⟨1⟩, .metaVar ⟨2⟩], by simp [Bob_init, Bob_initRule],
      by simp [htheory, hconcl]⟩
  have hPk :
      GFact.ProtoFact Fact.Pubk [x2, nrm (.func Fun.pk [(dt[p]'hp).valuation ⟨4⟩])] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Pubk [.metaVar ⟨3⟩, .func Fun.pk [.metaVar ⟨4⟩]],
      by simp [Bob_init, Bob_initRule], by simp [htheory, hconcl]⟩
  obtain ⟨-, -, -, -, -, -, -, hc, hf⟩ := sk_origin htr hpre0 hSk
  exact ⟨hc, pubk_origin htr hpre0 hPk, hf⟩

include htr in
/-- `St_Alice_1(rid, A, B, skA, skB, x)` is made only by `Alice_send`, from `Setup_Alice`: `skA` is
a fresh name. -/
theorem stAlice1_origin {i : Nat} {state : GState protocolSig}
    (hpre : GSteps registry initialState (dt.take i) state)
    {x0 x1 x2 x3 x4 x5 : Term}
    (h : GFact.ProtoFact Fact.St_Alice_1 [x0, x1, x2, x3, x4, x5] ∈ state) : x3.IsFresh := by
  have hnorm := normFact_of_mem hpre h
  simp only [registry.theory.normFact_eq, GFact.mapTerms, List.map_cons,
    List.map_nil, GFact.ProtoFact.injEq, List.cons.injEq, and_true, true_and] at hnorm
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hnorm
  have hmem : (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩]).evalT
      registry.theory (valOf [x0, x1, x2, x3, x4, x5]) ∈ state := by
    simpa [valOf, h0, h1, h2, h3, h4, h5] using h
  obtain ⟨p, hp, -, hrule, hconcl, -, s0, hpre0, hprem⟩ :=
    (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩,
        .metaVar ⟨5⟩])).producer (registry.rawSources_sound _) htr hpre hmem
  have hrules : (registry.rawSources (GFactPattern.ProtoFact Fact.St_Alice_1
      [(.metaVar ⟨0⟩ : protocolSig.GTermPattern), .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩,
        .metaVar ⟨4⟩, .metaVar ⟨5⟩])).rules = [Alice_send] := by
    rfl
  rw [hrules, List.mem_singleton] at hrule
  have htheory : (dt[p]'hp).theory = registry.theory := registry.step_theory htr hp
  rw [GStep.conclusion, hrule] at hconcl
  simp [Alice_send, Alice_sendRule, htheory, valOf, h0, h1, h2, h3, h4, h5] at hconcl
  have hS : GFact.ProtoFact Fact.Setup_Alice [x0, x1, x2, x3, x4] ∈ s0 := by
    apply hprem
    rw [GStep.mem_premise, hrule]
    exact ⟨.ProtoFact Fact.Setup_Alice
      [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩, .metaVar ⟨3⟩, .metaVar ⟨4⟩],
      by simp [Alice_send, Alice_sendRule], by simp [htheory, hconcl]⟩
  exact setupAlice_origin htr hpre0 hS

end Provenance

/-! ## The signature source: the first time the attacker knows a signature -/

/-- The protocol rules, in file order. -/
abbrev protocolRules : List (GLawfulProtocolRule protocolSig) :=
  [Register_key, Corrupt_Ltk, Alice_init, Alice_send, Alice_recvAndSend, Bob_init,
    Bob_recvAndSend, Bob_recv]

/-- The registry is the standard attacker plus the protocol rules. -/
theorem registry_standard : registry.StandardWith builtinSymbols :=
  ⟨by decide, axioms, protocolRules, rfl, by decide, by decide⟩

@[simp] theorem nrm_sign (a b : Term) :
    nrm (.func Fun.sign [a, b]) = .func Fun.sign [nrm a, nrm b] := by
  simpa using nrm_argwise (f := Fun.sign) (by decide) [a, b]

@[simp] theorem nrm_pk (a : Term) : nrm (.func Fun.pk [a]) = .func Fun.pk [nrm a] := by
  simpa using nrm_argwise (f := Fun.pk) (by decide) [a]

@[simp] theorem nrm_format (a b c d e : Term) :
    nrm (.func Fun.format [a, b, c, d, e]) =
      .func Fun.format [nrm a, nrm b, nrm c, nrm d, nrm e] := by
  simpa using nrm_argwise (f := Fun.format) (by decide) [a, b, c, d, e]

@[simp] theorem nrm_nrm (t : Term) : nrm (nrm t) = nrm t :=
  registry.theory.normTerm_idempotent t

@[simp] theorem nrm_const (c : String) : nrm (.const c) = .const c := rfl
@[simp] theorem nrm_fresh (n : Nat) : nrm (.fresh n) = .fresh n := rfl

/-- Every destructor equation of the model projects a direct argument of a `sign`, `format` or
`pair` application, at which the normalizer is argument-wise. -/
theorem axiom_carrier : ∀ ax ∈ axioms, ∃ f ps, GTermPattern.func f ps ∈ ax.rule.args ∧
    ax.rule.rhs.occursIn (.func f ps) = true ∧ ax.rule.rhs ∈ ps ∧ rtheory.isOpaque f = true := by
  intro ax hax
  simp only [axioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, List.mem_singleton.mpr rfl, by decide, by decide, by decide⟩

/-- A projected argument is a subterm of the normalized carrier. -/
theorem rhs_sub_carrier {f : Fun} {ps : List protocolSig.GTermPattern}
    {rhs : protocolSig.GTermPattern} (hf : rtheory.isOpaque f = true) (hrhs : rhs ∈ ps)
    (tv : protocolSig.TermValuation) :
    (nrm (rhs.eval tv)).IsSubterm (nrm ((GTermPattern.func f ps).eval tv)) := by
  rw [GTermPattern.eval_func, nrm_argwise hf]
  exact GTerm.IsSubterm.of_mem (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨rhs, hrhs, rfl⟩, rfl⟩)

/-- The conclusion of the signature source: the attacker logged the key as known, or Bob logged
the signed message as his. -/
def SigGoal (dt : GDetailedTrace protocolSig) (m k : Term) : Prop :=
  (∃ j, ∃ hj : j < dt.length, GAction.KU k ∈ (dt[j]'hj).label) ∨
    (∃ j, ∃ hj : j < dt.length, GAction.ProtoAction Action.OUT_BOB [m] ∈ (dt[j]'hj).label)

/-- A name or a constant contains no signature. -/
theorem atom_not_sign {m k T : Term} (h : (GTerm.func Fun.sign [m, k]).IsSubterm T)
    (hT : T.IsConst ∨ T.IsFresh) : False := by
  have := eq_of_isSubterm_atom h hT
  subst this
  rcases hT with hT | hT <;> simp [GTerm.IsConst, GTerm.IsFresh] at hT

/-- A part of a signed message of Bob's format is a subterm of the signature. -/
theorem sub_signed {u c b a e y k : Term} (hu : u ∈ [c, b, a, e, y]) :
    u.IsSubterm (.func Fun.sign [.func Fun.format [c, b, a, e, y], k]) :=
  (GTerm.IsSubterm.of_mem hu).trans (GTerm.IsSubterm.of_mem (List.mem_cons_self ..))

/-- A Diffie–Hellman share `'g'^x` of a fresh `x` contains no signature. -/
theorem share_not_sign {m k v : Term} (hv : (nrm v).IsFresh)
    (h : (GTerm.func Fun.sign [m, k]).IsSubterm (nrm (.func Fun.exp [.const "g", v]))) : False := by
  rcases sign_sub h with ⟨he, -⟩ | ⟨a, ha, hsub⟩
  · cases he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact atom_not_sign hsub (.inl (by simp [GTerm.IsConst]))
    · exact atom_not_sign hsub (.inr hv)

/-- **The signature invariant**, by strong induction over the attacker's knowledge: a term the
attacker knows that contains the signature `sign(m, k)` of a message `m` of Bob's format forces
the attacker to have known `k`, or Bob to have signed `m`. -/
theorem sig_invariant {dt : GDetailedTrace protocolSig} (htr : registry.DetailedTraces dt)
    {m k : Term} (hm : ∃ b a x y, m = .func Fun.format [.const "0", b, a, x, y]) :
    ∀ p T, (GTerm.func Fun.sign [m, k]).IsSubterm T → KnownAt registry dt p T →
      SigGoal dt m k := by
  refine knowledge_induction registry_standard registry_split htr _ (fun _ => SigGoal dt m k)
    (fun _ _ _ h => h) ?hatom ?hctor ?hout ?hkd ?hkdTheory (kdPath_vacuous (by decide))
    (by simp)
  case hatom =>
    intro p q hq _ T hP hT _
    exact (atom_not_sign hP hT).elim
  case hctor =>
    intro p below q hq hqp f as hnd hargs hlab hP
    rcases sign_sub hP with ⟨rfl, heq⟩ | ⟨a, ha, hsub⟩
    · rw [nrm_argwise (by decide)] at heq
      injection heq with _ hl
      have hk : k ∈ as.map nrm := by rw [← hl]; simp
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hk
      obtain ⟨j, hj, -, hlab⟩ := ku_logged registry_split (hargs a ha)
      exact .inl ⟨j, hj, hlab⟩
    · exact below q hqp _ hsub (.inl (hargs a ha))
  case hout =>
    intro p below r hr hrp hmem hside hpre T hOut hP
    obtain ⟨s, hpre, hprem⟩ := hpre
    have htheory : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
    -- the premises of the step, available before it
    have prem : ∀ F ∈ (dt[r]'hr).lawfulRule.rule.premises,
        F.evalT registry.theory (dt[r]'hr).valuation ∈ s := fun F hF =>
      hprem _ (GStep.mem_premise.mpr ⟨F, hF, by rw [htheory]⟩)
    -- what was received is known before the step
    have recv : ∀ t u, GFact.In t ∈ s → (GTerm.func Fun.sign [m, k]).IsSubterm u →
        u.IsSubterm t → SigGoal dt m k := fun t u hIn hu hut => by
      obtain ⟨j, hjr, hK⟩ := in_ku registry_split htr hpre hIn
      exact below j (Nat.lt_trans hjr hrp) _ (hu.trans hut) (.inl hK)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rw [GStep.conclusion] at hOut
    unfold GStep.sideConditionsHold at hside
    rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] at hOut hside
    all_goals simp [Register_key, Register_keyRule, Corrupt_Ltk, Corrupt_LtkRule, Alice_init,
      Alice_initRule, Alice_send, Alice_sendRule, Alice_recvAndSend, Alice_recvAndSendRule,
      Bob_init, Bob_initRule, Bob_recvAndSend, Bob_recvAndSendRule, Bob_recv, Bob_recvRule,
      htheory] at hOut
    all_goals subst hOut
    all_goals simp [Register_key, Register_keyRule, Corrupt_Ltk, Corrupt_LtkRule, Alice_send,
      Alice_sendRule, Alice_recvAndSend, Alice_recvAndSendRule, Bob_recvAndSend,
      Bob_recvAndSendRule, GTermCondition.evalT, htheory] at hside
    · -- `Register_key`: `pk(~sk)`
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · cases he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact (atom_not_sign hsub (.inr hside.1)).elim
    · -- `Corrupt_Ltk`: the key
      exact (atom_not_sign hP (.inr hside.2)).elim
    · -- `Alice_send`: a share
      exact (share_not_sign hside hP).elim
    · -- `Alice_recvAndSend`: Alice's signature on `format('1', …)`, whose parts she received
      have hIn := prem (.In (.func Fun.sign [.func Fun.format [.const "0", .metaVar ⟨2⟩,
        .metaVar ⟨1⟩, .func Fun.exp [.const "g", .metaVar ⟨5⟩], .metaVar ⟨6⟩], .metaVar ⟨4⟩]))
        (by rw [h]; simp [Alice_recvAndSend, Alice_recvAndSendRule])
      have hSt := prem (.ProtoFact Fact.St_Alice_1 [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩, .metaVar ⟨5⟩])
        (by rw [h]; simp [Alice_recvAndSend, Alice_recvAndSendRule])
      simp [-GState.mem_def] at hIn hSt
      obtain ⟨b, a, x, y, rfl⟩ := hm
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · simp at he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rcases isSubterm_func_cases hsub with he | ⟨c', hc', hsub'⟩
          · cases he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · exact (atom_not_sign hsub' (.inl (by simp [GTerm.IsConst]))).elim
            all_goals exact recv _ _ hIn hsub' (sub_signed (by simp))
        · exact (atom_not_sign hsub (.inr (stAlice1_origin htr hpre hSt))).elim
    · -- `Bob_recvAndSend`: Bob's signature, on a message logged as `OUT_BOB`
      have hSetup := prem (.ProtoFact Fact.Setup_Bob [.metaVar ⟨0⟩, .metaVar ⟨1⟩, .metaVar ⟨2⟩,
        .metaVar ⟨3⟩, .metaVar ⟨4⟩]) (by rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      have hIn := prem (.In (.metaVar ⟨6⟩))
        (by rw [h]; simp [Bob_recvAndSend, Bob_recvAndSendRule])
      simp [-GState.mem_def] at hSetup hIn
      obtain ⟨hB, hA, hSK⟩ := setupBob_origin htr hpre hSetup
      rcases isSubterm_func_cases hP with he | ⟨c, hc, hsub⟩
      · injection he with _ hl
        injection hl with hm' _
        refine .inr ⟨r, hr, ?_⟩
        rw [GStep.mem_label, h]
        refine ⟨.ProtoAction Action.OUT_BOB [.func Fun.format [.const "0", .metaVar ⟨1⟩,
          .metaVar ⟨2⟩, .metaVar ⟨6⟩, .func Fun.exp [.const "g", .metaVar ⟨5⟩]]],
          by simp [Bob_recvAndSend, Bob_recvAndSendRule], ?_⟩
        simp [GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq,
          GAction.mapTerms, htheory, hm']
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · rcases isSubterm_func_cases hsub with he | ⟨c', hc', hsub'⟩
          · cases he
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
            rcases hc' with rfl | rfl | rfl | rfl | rfl
            · exact (atom_not_sign hsub' (.inl (by simp [GTerm.IsConst]))).elim
            · exact (atom_not_sign hsub' (.inl hB)).elim
            · exact (atom_not_sign hsub' (.inl hA)).elim
            · exact recv _ _ hIn hsub' (.refl _)
            · exact (share_not_sign hside hsub').elim
        · exact (atom_not_sign hsub (.inr hSK)).elim
  case hkd =>
    intro p below q hq hqp ax hax _ hcar _ hP
    obtain ⟨f, ps, hcarm, hocc, hrhs, hop⟩ := axiom_carrier ax hax
    exact below q hqp _ (hP.trans (rhs_sub_carrier hop hrhs _)) (.inr (hcar _ hcarm hocc))
  case hkdTheory =>
    intro p below q _ hqp f hf _ as i hi _ _ hknown hP
    rcases sign_sub hP with ⟨rfl, _⟩ | ⟨a, ha, hsub⟩
    · simp [builtinSymbols] at hf
    · exact below q hqp _ hsub (hknown a ha)

/-- **The signature source, as a lemma over every trace**: the attacker knows a signature on a
message of Bob's format only if it knew the key, or Bob signed the message.  Stated over `KU`
and over every trace of the registry's attacker, so that the step tactics can seed it (`reuse`). -/
abbrev sigSourceFormula : TraceFormula protocolSig :=
  tamarinFormula
    All B A X Y k #i.
      KU(sign(format("0", B, A, X, Y), k)) @ #i
        ==> (Ex #j. KU(k) @ #j) | (Ex #j. OUT_BOB(format("0", B, A, X, Y)) @ #j)

theorem sigSource : sigSourceFormula.Holds registry := by
  intro dt htr hfu
  simp only [TraceFormula.evalT, TimeValuation.set, VarSort.ok,
    GActionPattern.evalT, GActionPattern.eval, registry.theory.normAction_eq, GAction.mapTerms]
  simp
  intro t0 t1 t2 t3 t4 i ⟨hi, hlab⟩
  have hc := ku_label_conclusion registry_split (registry.rule_mem_of_traces htr hi) hlab
  obtain ⟨s, hs, hK⟩ := avail_after htr hi hc
  rcases sig_invariant htr ⟨_, _, _, _, rfl⟩ (i + 1) _ (.refl _) (.inl ⟨s, hs, hK⟩) with
    ⟨j, hj, hl⟩ | ⟨j, hj, hl⟩
  · exact .inl ⟨j, hj, hl⟩
  · exact .inr ⟨j, hj, hl⟩

/-! ## Agreement for the initiator, over every trace

Both lemmas as the reader states them (`Dh.Lemmas`): against the full attacker, modulo every
equation of the file, over every trace.  `Examples/DH/Lemmas.lean` proves them by `certify` over
the traces the built-in criteria keep; here `certify_all_traces` proves them with no criteria,
from the two sources: the search follows Alice's commit back to the signature she received; the
signature source splits it into Bob's output and the attacker knowing Bob's key; and the source of
a fresh name gives that key's one way out, `Corrupt_Ltk`'s output, before the attacker knew it,
whose `Corrupt(B)` the lemma's conclusion has. -/

section Agreement

open Tamalean.Core.Refutation.Checker

section WithoutSource

/-- A file may register the empty list in place of the frontend's graph sources over every
trace. -/
local instance (priority := high) : DefaultGraphSources registry := ⟨[]⟩

/-- Without the source of a fresh name the search follows the key from the received `pk(~k)`
through the Diffie–Hellman deconstructions, with no end, until the fuel runs out; given by hand
(`using`), the source ends that chase. -/
example : Lemmas.ni_agreement_init := by
  fail_if_success certify_all_traces with [ReusableLemma.ofHolds sigSource]
  certify_all_traces using [registry_exposureGraphSource] with [ReusableLemma.ofHolds sigSource]

end WithoutSource

/-- **`lemma ni_agreement_init`, over every trace**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> (Ex #j. Running('I', 'R', <A, B, x>)@j) | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem ni_agreement_init : Lemmas.ni_agreement_init := by
  certify_all_traces with [ReusableLemma.ofHolds sigSource]

/-- **`lemma i_agreement_init`, over every trace**:

    All A B x #i. Commit('I', 'R', <A, B, x>)@i
      ==> ((Ex #j. Running('I', 'R', <A, B, x>)@j)
            & (All #ii. Commit('I', 'R', <A, B, x>)@ii ==> #i = #ii))
        | (Ex #k. Corrupt(A)@k) | (Ex #l. Corrupt(B)@l)
-/
theorem i_agreement_init : Lemmas.i_agreement_init := by
  certify_all_traces with [ReusableLemma.ofHolds sigSource]

end Agreement

/-! ## Axioms -/

/-- info: 'Tamalean.Core.Exposure.graphSource_extendsOn_theoryOpen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tamalean.Core.Exposure.graphSource_extendsOn_theoryOpen

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.ni_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ni_agreement_init

/-- info: 'Tamalean.Test.Sources.FreshNamesAllTraces.i_agreement_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms i_agreement_init

end Tamalean.Test.Sources.FreshNamesAllTraces
