module

public import Tamalean.Core.Search.Invariants
public import Tamalean.Engine.Proof.Sources.GraphSourceCases
import Tamalean.Core.Search.Invariant.Decompositions

/-!
# The cases of a graph source built of parts keep the invariant

The graph sources an invariant of the model's rules proves (the exposure analysis, the keyed
origin, the own outputs of a name) build each case of a few **parts** (`CasePart`): the step of a
rule at a slot under an instance the source writes out, with its side conditions and actions
(`nodeBody`) and its premises exploited (`withExploit`); an ordering of two slots; an equation;
an observed action; an edge or a chain.  The step at the goal and the witness of the shared
builders are such parts (`goalStepParts`, `witnessParts`), and so is the goal `KU(q)` logged at
`#0` behind a case.

**A context built of parts that fit keeps the invariant** (`Invariant.ofParts`), field by field,
because each part brings with it what the field asks (`CasePart.Fits`):

* a step is of a rule of the registry, under an instance whose patterns pass the shape tests, and
  is followed in the case where its rule logs no action and reads or concludes a `KD`
  (`FollowedIn`): its node then has its side conditions recorded and its actions observed next to
  it, and its `KU` premises logged before it, as the exploitation adds them;
* an edge joins two identical facts, a conclusion and a premise of nodes of the case, which every
  solution of the equations gives one normal form, whatever the carrier;
* a chain starts at a node of `irecv` or of a deconstruction rule that concludes a `KD` there, and
  ends at a node with a `KD` premise there;
* an equation and an observed action pass the shape tests.

No part writes a formula other than an atom, or a normal-form condition, so the invariants of
formulas hold of every such context.  A graph source each of whose cases, with its goal behind
it, is built of parts that fit, and has a node at the goal's slot, keeps the invariant
(`GraphSource.KeepsInvariant.ofParts`), whatever the using context: a case is renamed into it
only at a use (`Piece.imported`).  The exposure analysis is one
(`Exposure.graphSource_keepsInvariant`, `ExposureInvariant.lean`).
-/

@[expose] public section

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-! ## Parts -/

/-- **A part of a case of a graph source**, as the sources build them. -/
inductive CasePart (Sig : GProtocolSignature) where
  /-- The step of the rule `R` at `#s` under the instance `θ`, with its side conditions and actions
  (`nodeBody`), its premises exploited at the slots from `base` on (`withExploit`). -/
  | step (R : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId)
      (base : Nat)
  /-- `#i` before `#j`. -/
  | before (i j : TimeMetaId)
  /-- The equation of `l` and `r`. -/
  | eq (l r : Sig.GTermPattern)
  /-- The action `A` observed at `#s`. -/
  | observed (A : GActionPattern Sig) (s : TimeMetaId)
  /-- The edge from conclusion `k` of `#s` to premise `l` of `#t`. -/
  | edge (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)
  /-- The chain from conclusion `k` of `#s` to premise `l` of `#t`. -/
  | chain (s : TimeMetaId) (k : Nat) (t : TimeMetaId) (l : Nat)

/-- **The constraints of a part.** -/
def CasePart.denote (registry : GRuleRegistry Sig) [RegistryEvidence registry] :
    CasePart Sig → Ctx Sig
  | .step R θ s base => withExploit registry (nodeBody (Node.ofSubst R θ) s) base
  | .before i j => [Constraint.ltIdx i j]
  | .eq l r => [Constraint.eqTerm l r]
  | .observed A s => [Constraint.observed A s]
  | .edge s k t l => [.edge s k t l]
  | .chain s k t l => [.chain s k t l]

/-- **The context of the parts**: their constraints, in order. -/
def CasePart.ctx (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ps : List (CasePart Sig)) : Ctx Sig :=
  ps.flatMap (·.denote registry)

/-- **A part fits in the context `C` it is part of**: a step is of a rule of the registry, under
an instance whose patterns pass the shape tests of the scope, and is followed in `C` where its rule
logs no action and reads or concludes a `KD` (`FollowedIn`); an equation and an observed action
pass the shape tests; an edge joins identical facts, a conclusion and a premise of nodes of `C`; a
chain starts at a node of `C` of a rule a chain starts at (`ChainStartRule`), which concludes a
`KD` there, and ends at a node of `C` with a `KD` premise there. -/
def CasePart.Fits (registry : GRuleRegistry Sig) (C : Ctx Sig) : CasePart Sig → Prop
  | .step R θ s _ => R ∈ registry.rules ∧ SubstPasses ShapeTest.scope θ ∧
      FollowedIn C s (Node.ofSubst R θ)
  | .before _ _ => True
  | .eq l r => l.passes ShapeTest.scope = true ∧ r.passes ShapeTest.scope = true
  | .observed A _ => A.passes ShapeTest.scope = true
  | .edge s k t l => ∃ n n' F, Constraint.node s n ∈ C ∧ Constraint.node t n' ∈ C ∧
      n.conclusion? k = some F ∧ n'.premise? l = some F
  | .chain s k t l =>
      (∃ n, Constraint.node s n ∈ C ∧ ChainStartRule n.rule ∧ ConcludesKDAt n k) ∧
        ∃ n, Constraint.node t n ∈ C ∧ KDPremiseAt n l

theorem CasePart.ctx_append (registry : GRuleRegistry Sig) [RegistryEvidence registry]
    (ps qs : List (CasePart Sig)) :
    CasePart.ctx registry (ps ++ qs) = CasePart.ctx registry ps ++ CasePart.ctx registry qs :=
  List.flatMap_append

/-- A constraint of a part is a constraint of the context of the parts. -/
theorem CasePart.mem_ctx {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    {ps : List (CasePart Sig)} {p : CasePart Sig} (hp : p ∈ ps) {c : Constraint Sig}
    (hc : c ∈ p.denote registry) : c ∈ CasePart.ctx registry ps :=
  List.mem_flatMap.mpr ⟨p, hp, hc⟩

/-- The node of a step is among its constraints. -/
theorem CasePart.node_mem_step {registry : GRuleRegistry Sig} [RegistryEvidence registry]
    (R : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId)
    (base : Nat) :
    Constraint.node s (Node.ofSubst R θ) ∈ (CasePart.step R θ s base).denote registry :=
  subset_withExploit registry _ base List.mem_cons_self

/-! ## What a part adds -/

section Parts

variable {registry : GRuleRegistry Sig} [E : RegistryEvidence registry]

/-- A constraint of a node with its side conditions and actions is the node, a sort condition or
an action. -/
theorem cat_nodeBody {n : Node Sig} {s : TimeMetaId} {c : Constraint Sig} (h : c ∈ nodeBody n s) :
    c.cat = .node ∨ c.cat = .sort ∨ c.cat = .action := by
  simp only [nodeBody, List.mem_cons, List.mem_append, List.mem_map] at h
  rcases h with rfl | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
    simp [Constraint.cat, Constraint.observed]

/-- **A part writes no formula but atoms, and no normal-form condition.** -/
theorem CasePart.cat_of_mem {p : CasePart Sig} {c : Constraint Sig}
    (h : c ∈ p.denote registry) : c.cat ≠ .formula ∧ c.cat ≠ .normal := by
  have key : c.cat = .node ∨ c.cat = .sort ∨ c.cat = .action ∨ c.cat = .time ∨
      c.cat = .edge ∨ c.cat = .chain ∨ c.cat = .equation := by
    cases p with
    | step R θ s base =>
        have h : c ∈ withExploit registry (nodeBody (Node.ofSubst R θ) s) base := h
        rcases cat_withExploit registry h with h | h | h | h | h | h
        · rcases cat_nodeBody h with h | h | h <;> simp [h]
        all_goals simp [h]
    | before i j =>
        simp only [CasePart.denote, List.mem_singleton] at h; subst h
        simp [Constraint.cat, Constraint.ltIdx]
    | eq l r =>
        simp only [CasePart.denote, List.mem_singleton] at h; subst h
        simp [Constraint.cat, Constraint.eqTerm]
    | observed A s =>
        simp only [CasePart.denote, List.mem_singleton] at h; subst h
        simp [Constraint.cat, Constraint.observed]
    | edge s k t l =>
        simp only [CasePart.denote, List.mem_singleton] at h; subst h
        simp [Constraint.cat]
    | chain s k t l =>
        simp only [CasePart.denote, List.mem_singleton] at h; subst h
        simp [Constraint.cat]
  rcases key with h | h | h | h | h | h | h <;> simp [h]

/-- **A node of a part** is the node of a step, at its slot, or exploits a premise of it. -/
theorem CasePart.node_mem {p : CasePart Sig} {s : TimeMetaId} {n : Node Sig}
    (h : Constraint.node s n ∈ p.denote registry) :
    ∃ R θ t base, p = .step R θ t base ∧
      (s = t ∧ n = Node.ofSubst R θ ∨ ExploitNode (p.denote registry) s n) := by
  cases p
  case step R θ t base =>
    refine ⟨R, θ, t, base, rfl, ?_⟩
    have h' : Constraint.node s n ∈ withExploit registry (nodeBody (Node.ofSubst R θ) t) base := h
    rcases node_mem_withExploit registry h' with h' | h'
    · simp only [nodeBody, List.mem_cons, Constraint.node.injEq, List.mem_append, List.mem_map,
        reduceCtorEq, and_false, exists_false, Constraint.observed, or_false] at h'
      exact .inl h'
    · exact .inr h'
  all_goals simp [CasePart.denote, Constraint.ltIdx, Constraint.eqTerm, Constraint.observed] at h

/-- **A chain of a part** is the part itself. -/
theorem CasePart.chain_mem {p : CasePart Sig} {s : TimeMetaId} {k : Nat} {t : TimeMetaId}
    {l : Nat} (h : Constraint.chain s k t l ∈ p.denote registry) : p = .chain s k t l := by
  cases p
  case step R θ u base =>
    have h : Constraint.chain s k t l ∈ withExploit registry (nodeBody (Node.ofSubst R θ) u) base :=
      h
    rcases cat_withExploit registry h with h | h | h | h | h | h
    · rcases cat_nodeBody h with h | h | h <;> simp [Constraint.cat] at h
    all_goals simp [Constraint.cat] at h
  case chain =>
    simp only [CasePart.denote, List.mem_singleton, Constraint.chain.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  all_goals simp [CasePart.denote, Constraint.ltIdx, Constraint.eqTerm, Constraint.observed] at h

variable {C : Ctx Sig}

/-- **A part that fits passes the shape tests**, on a registry whose rules pass them. -/
theorem CasePart.passes (hrules : RulesPass ShapeTest.scope registry) {p : CasePart Sig}
    (hf : p.Fits registry C) : Passes ShapeTest.scope (p.denote registry) := by
  cases p with
  | step R θ s base =>
      exact withExploit_passes registry
        (nodeBody_passes (Node.passes_ofSubst (hrules R hf.1) hf.2.1) s) base
  | before i j => exact passes_cons.mpr ⟨rfl, passes_nil⟩
  | eq l r =>
      refine passes_cons.mpr ⟨?_, passes_nil⟩
      simp only [Constraint.passes_eqTerm, Bool.and_eq_true]
      exact hf
  | observed A s => exact passes_cons.mpr ⟨hf, passes_nil⟩
  | edge s k t l => exact passes_cons.mpr ⟨rfl, passes_nil⟩
  | chain s k t l => exact passes_cons.mpr ⟨rfl, passes_nil⟩

/-- **The edges and nodes of a part that fits keep both conjuncts in `C`**: a step's node observes
its actions next to it, and its exploitations join identical facts; an edge joins identical
facts. -/
theorem CasePart.unifiedIn {p : CasePart Sig} (hf : p.Fits registry C)
    (hsub : ∀ c ∈ p.denote registry, c ∈ C) : UnifiedIn registry.theory C (p.denote registry) := by
  cases p
  case step R θ s base =>
    exact unifiedIn_withExploit registry
      (unifiedIn_nodeBody fun c hc => hsub c (subset_withExploit registry _ base hc)) hsub
  case edge s k t l =>
    obtain ⟨n, n', F, hn, hn', hk, hl⟩ := hf
    refine ⟨fun s' k' t' l' he => ?_, fun _ _ h => by simp [CasePart.denote] at h⟩
    simp only [CasePart.denote, List.mem_singleton, Constraint.edge.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨n, n', F, F, hn, hn', hk, hl, fun _ _ => rfl⟩
  all_goals
    exact ⟨fun _ _ _ _ h => by
        simp [CasePart.denote, Constraint.ltIdx, Constraint.eqTerm, Constraint.observed] at h,
      fun _ _ h => by
        simp [CasePart.denote, Constraint.ltIdx, Constraint.eqTerm, Constraint.observed] at h⟩

/-- **The nodes of a part log their `KU` premises before them in `C`**, where the evidence says
that every rule concluding a `KU` logs it: a step's exploitation logs them. -/
theorem CasePart.kuLoggedBefore (hku : E.kuLogged = true) {p : CasePart Sig}
    (hsub : ∀ c ∈ p.denote registry, c ∈ C) {s : TimeMetaId} {n : Node Sig}
    (hn : Constraint.node s n ∈ p.denote registry) : KULoggedBefore registry.theory C s n := by
  cases p
  case step R θ t base =>
    have hsub : ∀ c ∈ withExploit registry (nodeBody (Node.ofSubst R θ) t) base, c ∈ C := hsub
    refine KULoggedIn.good (kuLoggedIn_withExploit registry hku (fun s' n' hn' => ?_) hsub)
      (.node s n) hn s n rfl
    simp only [nodeBody, List.mem_cons, Constraint.node.injEq, List.mem_append, List.mem_map,
      reduceCtorEq, and_false, exists_false, Constraint.observed, or_false] at hn'
    obtain ⟨rfl, rfl⟩ := hn'
    rfl
  all_goals simp [CasePart.denote, Constraint.ltIdx, Constraint.eqTerm, Constraint.observed] at hn

end Parts

/-! ## A context of parts keeps the invariant -/

/-- **A context built of parts that fit keeps the invariant**, on a registry whose rules pass the
shape tests of the scope, with the attacker's rules, whose side conditions are sort conditions on
variables, and whose evidence says that every rule concluding a `KU` logs it: the hypotheses of
`Reached.invariantOn` on the registry. -/
theorem Invariant.ofParts (registry : GRuleRegistry Sig) [E : RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) (hku : E.kuLogged = true)
    {ps : List (CasePart Sig)} (hfit : ∀ p ∈ ps, p.Fits registry (CasePart.ctx registry ps)) :
    Invariant registry (CasePart.ctx registry ps) := by
  have ha := AttackerRulesIn.of_attackerRulesB ha
  have hmem : ∀ {c}, c ∈ CasePart.ctx registry ps → ∃ p ∈ ps, c ∈ p.denote registry :=
    fun hc => List.mem_flatMap.mp hc
  have hsub : ∀ p ∈ ps, ∀ c ∈ p.denote registry, c ∈ CasePart.ctx registry ps :=
    fun p hp c hc => List.mem_flatMap.mpr ⟨p, hp, hc⟩
  -- the nodes: a step's, or one exploiting a premise of it
  have hnode : ∀ {s n}, Constraint.node s n ∈ CasePart.ctx registry ps →
      (∃ R θ base, CasePart.step R θ s base ∈ ps ∧ n = Node.ofSubst R θ) ∨
        ∃ p ∈ ps, ExploitNode (p.denote registry) s n ∧
          ∀ c ∈ p.denote registry, c ∈ CasePart.ctx registry ps := by
    intro s n hn
    obtain ⟨p, hp, hn⟩ := hmem hn
    obtain ⟨R, θ, t, base, rfl, ⟨rfl, rfl⟩ | h⟩ := CasePart.node_mem hn
    · exact .inl ⟨R, θ, base, hp, rfl⟩
    · exact .inr ⟨_, hp, h, hsub _ hp⟩
  have hcat : ∀ c ∈ CasePart.ctx registry ps, c.cat ≠ .formula ∧ c.cat ≠ .normal := fun c hc => by
    obtain ⟨p, -, hc⟩ := hmem hc
    exact CasePart.cat_of_mem hc
  have hoff : ∀ c ∈ CasePart.ctx registry ps, (c.cat == .formula) = false := fun c hc => by
    simpa using (hcat c hc).1
  have hdec : DecidedIn registry.theory false (CasePart.ctx registry ps) :=
    holds_decidedInv.mp fun c hc => (decidedInv registry.theory false).off (hoff c hc)
  refine
    { shape := fun c hc => ?_
      nodesOfRegistry := fun s n hn => ?_
      takersCover := fun s n hn => ?_
      sidesRecorded := fun _ s n hn => ?_
      actionsUnified := ?_
      edgesUnified := ?_
      kuPremisesLogged := fun s n hn => ?_
      noNormalForm := fun _ q => ⟨fun h => (hcat _ h).2 rfl, fun h => (hcat _ h).2 rfl⟩
      chainStarts := fun s k t l hc => ?_
      chainsAtKD := fun s k t l hc => ?_
      followed := fun s n hn => ?_
      guardedUniversals := guardedIn_iff.mp (holds_guardedInv.mp fun c hc => guardedInv.off
        (hoff c hc))
      decidedFormulas := hdec.weaken
      noAdjacency := adjEdges_eq_nil_of_decided hdec
      bindersOccur := holds_bindersInv.mp fun c hc => bindersInv.off (hoff c hc) }
  · obtain ⟨p, hp, hc⟩ := hmem hc
    exact CasePart.passes hrules (hfit p hp) c hc
  · rcases hnode hn with ⟨R, θ, base, hp, rfl⟩ | ⟨p, -, h, -⟩
    · exact (hfit _ hp).1
    · exact h.rule_mem ha
  · rcases hnode hn with ⟨R, θ, base, hp, rfl⟩ | ⟨p, -, h, -⟩
    · exact nodeCovers_ofSubst R θ
    · exact h.covers
  · rcases hnode hn with ⟨R, θ, base, hp, rfl⟩ | ⟨p, -, h, hsubp⟩
    · have hR := (hfit _ hp).1
      refine (nodeSidesIn_nodeBody (onVariable_of_mem hsv hR) (fun c hc m hm => ?_) s).mono
        fun d hd => hsub _ hp d (subset_withExploit registry _ base hd)
      simpa [Node.ofSubst] using Node.lt_paramCeil
        (Node.mem_params_of_side (n := Node.ofSubst R θ) hc m hm)
    · exact h.sides hsubp
  · intro s n hn
    obtain ⟨p, hp, hn⟩ := hmem hn
    exact (CasePart.unifiedIn (hfit p hp) (hsub p hp)).2 s n hn
  · intro s k t l he
    obtain ⟨p, hp, he⟩ := hmem he
    exact (CasePart.unifiedIn (hfit p hp) (hsub p hp)).1 s k t l he
  · obtain ⟨p, hp, hn⟩ := hmem hn
    exact CasePart.kuLoggedBefore hku (hsub p hp) hn
  · obtain ⟨p, hp, hc⟩ := hmem hc
    obtain rfl := CasePart.chain_mem hc
    obtain ⟨⟨n, hn, hr, -⟩, -⟩ := hfit _ hp
    exact ⟨n, hn, hr⟩
  · obtain ⟨p, hp, hc⟩ := hmem hc
    obtain rfl := CasePart.chain_mem hc
    obtain ⟨⟨n, hn, -, hk⟩, h⟩ := hfit _ hp
    exact ⟨⟨n, hn, hk⟩, h⟩
  · rcases hnode hn with ⟨R, θ, base, hp, rfl⟩ | ⟨p, -, h, -⟩
    · exact (hfit _ hp).2.2
    · exact fun hnil => absurd hnil h.actions_ne_nil

/-- **A graph source each of whose cases, with its goal behind it, is built of parts that fit, and
has a node at the goal's slot, keeps the invariant** (`GraphSource.KeepsInvariant`), where it is an
action source whose goal has no constraint but formulas and sort conditions, on a registry with
the hypotheses of `Invariant.ofParts`. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.KeepsInvariant.ofParts
    {registry : GRuleRegistry Sig} [E : RegistryEvidence registry]
    (hrules : RulesPass ShapeTest.scope registry) (ha : registry.attackerRulesB = true)
    (hsv : registry.sidesOnVariablesB = true) (hku : E.kuLogged = true) {g : GraphSource Sig}
    (hact : g.premise = none) (hgoal : g.goal.formulasAndSortsB = true)
    (hparts : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, ∃ ps : List (CasePart Sig),
      leaf ++ g.goal = CasePart.ctx registry ps ∧
        ∀ p ∈ ps, p.Fits registry (CasePart.ctx registry ps))
    (hstep : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ cs, ∀ A s,
      g.goalAction? = some (A, s) → ∃ n, Constraint.node s n ∈ leaf) :
    g.KeepsInvariant registry where
  action := hact
  goal := hgoal
  step := hstep
  keeps u ctx cs hcs leaf hl := by
    obtain ⟨ps, hps, hfit⟩ := hparts u ctx cs hcs leaf hl
    rw [hps]
    exact Invariant.ofParts registry hrules ha hsv hku hfit

/-! ## Further cases in front -/

/-- **A source with further cases in front of its own keeps the invariant where both parts do**
(`GraphSource.withCases`): the source keeps it, and so does each further case, where the source
gives cases, with the goal behind it, and has a node at the goal's slot.  The goal is the
source's. -/
theorem _root_.Tamalean.Core.Refutation.Checker.GraphSource.KeepsInvariant.withCases
    {registry : GRuleRegistry Sig} {g : GraphSource Sig} (hg : g.KeepsInvariant registry)
    {extra : EntryUse Sig → Ctx Sig → List (Ctx Sig)}
    (hextra : ∀ u ctx cs, g.cases u ctx = some cs → ∀ leaf ∈ extra u ctx,
      Invariant registry (leaf ++ g.goal) ∧
        ∀ A s, g.goalAction? = some (A, s) → ∃ n, Constraint.node s n ∈ leaf) :
    (g.withCases extra).KeepsInvariant registry where
  action := hg.action
  goal := hg.goal
  step u ctx cs hcs leaf hl A s hA := by
    simp only [GraphSource.withCases, Option.map_eq_some_iff] at hcs
    obtain ⟨cs₀, hcs₀, rfl⟩ := hcs
    rcases List.mem_append.mp hl with hl | hl
    · exact (hextra u ctx cs₀ hcs₀ leaf hl).2 A s hA
    · exact hg.step u ctx cs₀ hcs₀ leaf hl A s hA
  keeps u ctx cs hcs leaf hl := by
    simp only [GraphSource.withCases, Option.map_eq_some_iff] at hcs
    obtain ⟨cs₀, hcs₀, rfl⟩ := hcs
    rcases List.mem_append.mp hl with hl | hl
    · exact (hextra u ctx cs₀ hcs₀ leaf hl).1
    · exact hg.keeps u ctx cs₀ hcs₀ leaf hl

/-! ## The shared builders as parts -/

section Builders

variable (registry : GRuleRegistry Sig) [RegistryEvidence registry]

/-- **The parts of the equation of a step at the goal** (`goalStepEquations`): none where the
action's pattern `p` is a metavariable, otherwise the equation of `q` with `p`'s instance. -/
def goalStepEqParts (q p : Sig.GTermPattern) (off : Nat) : List (CasePart Sig) :=
  match p with
  | .metaVar _ => []
  | _ => [.eq q (p.subst (goalStepSubst q p off))]

/-- **The parts of the step at the goal** (`goalStepCase`): the step of `R` at `#0`, and, where
the action's pattern `p` is no metavariable, the equation of `q` with it. -/
def goalStepParts (q p : Sig.GTermPattern) (R : GLawfulProtocolRule Sig) (off base : Nat) :
    List (CasePart Sig) :=
  .step R (goalStepSubst q p off) ⟨0⟩ base :: goalStepEqParts q p off

theorem goalStepEquations_eq (q p : Sig.GTermPattern) (off : Nat) :
    goalStepEquations q p off = CasePart.ctx registry (goalStepEqParts q p off) := by
  cases p <;> simp [goalStepEqParts, goalStepEquations, CasePart.ctx, CasePart.denote]

theorem goalStepCase_eq (q p : Sig.GTermPattern) (R : GLawfulProtocolRule Sig) (off base : Nat) :
    goalStepCase registry q p R off base =
      CasePart.ctx registry (goalStepParts q p R off base) := by
  simp only [goalStepCase, goalStepParts, goalStepEquations_eq registry]
  simp [CasePart.ctx, CasePart.denote]

/-- The node of the step at the goal is among its constraints, at the goal's slot. -/
theorem node_mem_goalStepCase {q p : Sig.GTermPattern} {R : GLawfulProtocolRule Sig}
    {off base : Nat} :
    Constraint.node ⟨0⟩ (Node.ofSubst R (goalStepSubst q p off)) ∈
      goalStepCase registry q p R off base :=
  List.mem_append_left _ (subset_withExploit registry _ base List.mem_cons_self)

/-- **The parts of a witness** (`witnessCase`): the step of `R` at `#s`, before the goal's slot. -/
def witnessParts (R : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern) (s : TimeMetaId)
    (base : Nat) : List (CasePart Sig) :=
  [.step R θ s base, .before s ⟨0⟩]

theorem witnessCase_eq (R : GLawfulProtocolRule Sig) (θ : TermMetaId → Sig.GTermPattern)
    (s : TimeMetaId) (base : Nat) :
    witnessCase registry R θ s base = CasePart.ctx registry (witnessParts R θ s base) := by
  simp [witnessCase, witnessParts, CasePart.ctx, CasePart.denote]

end Builders

section Fits

variable {registry : GRuleRegistry Sig}

/-- The instance of a step at the goal passes the shape tests where the goal's term does: its
values are the goal's term and new metavariables. -/
theorem goalStepSubst_passes {q p : Sig.GTermPattern} (hq : q.passes ShapeTest.scope = true)
    {off : Nat} : SubstPasses ShapeTest.scope (goalStepSubst q p off) := fun x => by
  unfold goalStepSubst
  split
  · split
    · exact hq
    · rfl
  · rfl

/-- **The equation of a step at the goal fits in every context**, where the goal's term and the
action's pattern pass the shape tests. -/
theorem goalStepEqParts_fit {q p : Sig.GTermPattern} (hq : q.passes ShapeTest.scope = true)
    (hp : p.passes ShapeTest.scope = true) {off : Nat}
    (hθ : SubstPasses ShapeTest.scope (goalStepSubst q p off)) (C : Ctx Sig) :
    ∀ x ∈ goalStepEqParts q p off, x.Fits registry C := by
  intro x hx
  unfold goalStepEqParts at hx
  split at hx
  · nomatch hx
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨hq, GTermPattern.passes_subst hθ _ hp⟩

/-- **The parts of the step at the goal fit in every context**, for a step that a source keeps
there (`goalSteps`) and a goal's term that passes the shape tests, on a registry whose rules pass
them: its rule logs the action `KU p`, so it is followed wherever it stands, and the instance and
the action's pattern pass the tests. -/
theorem goalStepParts_fit (hrules : RulesPass ShapeTest.scope registry)
    {keep : GLawfulProtocolRule Sig → Sig.GTermPattern → Bool}
    {st : GLawfulProtocolRule Sig × Sig.GTermPattern} (hst : st ∈ goalSteps registry keep)
    {q : Sig.GTermPattern} (hq : q.passes ShapeTest.scope = true) (off base : Nat) (C : Ctx Sig) :
    ∀ x ∈ goalStepParts q st.2 st.1 off base, x.Fits registry C := by
  obtain ⟨R, p⟩ := st
  have hRA : R ∈ registry.rules ∧ GActionPattern.KU p ∈ R.rule.actions := by
    simp only [goalSteps, List.mem_flatMap, List.mem_filterMap] at hst
    obtain ⟨R', hR', A, hA, hst⟩ := hst
    cases A with
    | KU p' =>
        simp only at hst
        split at hst
        · simp only [Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          exact ⟨hR', hA⟩
        · cases hst
    | _ => simp at hst
  have hθ : SubstPasses ShapeTest.scope (goalStepSubst q p off) := goalStepSubst_passes hq
  have hp : p.passes ShapeTest.scope = true := by
    have := (GProtocolRule.passes_iff.mp (hrules R hRA.1)).2.1 _ hRA.2
    simpa using this
  intro x hx
  simp only [goalStepParts, List.mem_cons] at hx
  rcases hx with rfl | hx
  · refine ⟨hRA.1, hθ, fun hnil => absurd hRA.2 ?_⟩
    rw [show R.rule.actions = [] from hnil]
    simp
  · exact goalStepEqParts_fit hq hp hθ C x hx

/-- **The parts of a witness fit in `C`**, for a rule of the registry under an instance whose
patterns pass the shape tests, followed in `C`. -/
theorem witnessParts_fit {R : GLawfulProtocolRule Sig} (hR : R ∈ registry.rules)
    {θ : TermMetaId → Sig.GTermPattern} (hθ : SubstPasses ShapeTest.scope θ) {s : TimeMetaId}
    {C : Ctx Sig} (hfo : FollowedIn C s (Node.ofSubst R θ)) (base : Nat) :
    ∀ x ∈ witnessParts R θ s base, x.Fits registry C := by
  intro x hx
  simp only [witnessParts, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨hR, hθ, hfo⟩
  · trivial

end Fits

end Tamalean.Core.Refutation.Search
