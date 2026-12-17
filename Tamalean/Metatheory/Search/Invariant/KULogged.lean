module

import Tamalean.Metatheory.Search.Invariant.Unified
public import Tamalean.Metatheory.Search.Invariant.Shape
public import Tamalean.Metatheory.Search.Invariant.Unifiers
import Tamalean.Metatheory.Proof.Checker.KdChainsSound

/-!
# Every `KU` premise of a node is logged before the node, under every solution of the equations

A field of the invariant of reached contexts (`Invariant.kuPremisesLogged`): for every `KU`
premise of a node, the context observes an action at a slot ordered before the node's
(`OrderedIn`) that every solution of the context's equations, modulo the carrier's theory, gives
the normal form of the premise's `KU` (`KUPremisesLogged`).  It is stated over every solution of
the equations for the reasons the actions observed are (`Invariant/Unified.lean`): a substitution,
written in normal form, changes the patterns and keeps their normal forms.  The trace read off a solved leaf supplies a
node's `KU` premise from the step at the slot of that logging, so the replay of the trace reads
it.

It holds where the registry's evidence says that every rule concluding `KU p` logs `KU p`
(`RegistryEvidence.kuLogged`, which the search's evidence decides by `kuLoggedB`): a step's `KU`
premises are then logged before it as it is inserted (`exploitAt`, Tamarin's `exploitPrems`).
Where it does not, the checker logs no `KU` premise, as with the attacker rule
`[] --[]-> [KU('z')]` of `Test/Search/ReadOffGaps.lean`.

The invariant is one of the framework's (`kuLoggedInv`, in the category of nodes):

* a step and a recorded step log each `KU` premise of their node before it, and the step of
  `isend` that exploits an `In` premise logs its own `KU` premise before it (`exploitAt`); the
  step of `fr` that exploits an `Fr` premise has no premise;
* a `coerce` has a `KD` premise only;
* a substitution keeps the defining equation, so a solution of the case does not see it, and it
  keeps every ordering, edge and chain;
* a case of a graph source renames a leaf that keeps it with its goal behind it: an ordering of
  the leaf or of the goal that the case leaves out as the goal's, the using context has in its
  expansion (`GraphSource.goalAt`).
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory.Refutation.Search
open Tamalean.Engine Tamalean.Engine.Refutation Tamalean.Engine.Refutation.Search

open Tamalean.Metatheory Tamalean.Metatheory.Refutation Tamalean.Metatheory.Refutation.Checker
  Tamalean.Engine.Refutation.Checker

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature] {T : GTheory Sig}

/-! ## Orderings -/

/-- **`#j` is ordered before `#s` in `C`**: by an ordering of `C`, or by an edge or a chain of `C`
from `#j` to `#s`, which the expansion orders so (`Constraint.expandOne`). -/
@[expose] def OrderedIn (C : Ctx Sig) (j s : TimeMetaId) : Prop :=
  Constraint.ltIdx j s ∈ C ∨ ∃ k l, Constraint.edge j k s l ∈ C ∨ Constraint.chain j k s l ∈ C

theorem OrderedIn.mono {C D : Ctx Sig} {j s : TimeMetaId} (h : OrderedIn C j s)
    (hCD : ∀ c ∈ C, c ∈ D) : OrderedIn D j s := by
  rcases h with h | ⟨k, l, h | h⟩
  · exact .inl (hCD _ h)
  · exact .inr ⟨k, l, .inl (hCD _ h)⟩
  · exact .inr ⟨k, l, .inr (hCD _ h)⟩

/-- **A map that keeps an ordering, an edge and a chain keeps what orders a context.** -/
theorem OrderedIn.map {C : Ctx Sig} {j s : TimeMetaId} (h : OrderedIn C j s)
    {f : Constraint Sig → Constraint Sig} (hlt : f (Constraint.ltIdx j s) = Constraint.ltIdx j s)
    (he : ∀ k l, f (.edge j k s l) = .edge j k s l)
    (hc : ∀ k l, f (.chain j k s l) = .chain j k s l) : OrderedIn (C.map f) j s := by
  rcases h with h | ⟨k, l, h | h⟩
  · exact .inl (hlt ▸ List.mem_map_of_mem h)
  · exact .inr ⟨k, l, .inl (he k l ▸ List.mem_map_of_mem h)⟩
  · exact .inr ⟨k, l, .inr (hc k l ▸ List.mem_map_of_mem h)⟩

/-- **An ordering of the expansion orders the context**: it is one of the context, or the ordering
of an edge or a chain. -/
theorem OrderedIn.of_mem_expand {C : Ctx Sig} {j s : TimeMetaId}
    (h : Constraint.ltIdx j s ∈ C.expand) : OrderedIn C j s := by
  rcases Ctx.mem_expand h with h | ⟨a, k, b, l, he, hab⟩
  · exact .inl h
  · simp only [Constraint.ltIdx, Constraint.formula.injEq, NNFFormula.atom.injEq,
      FormulaAtom.tLt.injEq, true_and] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rcases he with he | he
    · exact .inr ⟨k, l, .inl he⟩
    · exact .inr ⟨k, l, .inr he⟩

/-- **What orders a context with a node is an ordering of its expansion**, which the readers of
orderings read. -/
theorem OrderedIn.mem_expand {C : Ctx Sig} {j s u : TimeMetaId} {n : Node Sig}
    (h : OrderedIn C j s) (hn : Constraint.node u n ∈ C) : Constraint.ltIdx j s ∈ C.expand := by
  have hany : C.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hn, rfl⟩
  rcases h with h | ⟨k, l, h | h⟩
  · exact Ctx.mem_expand_of_mem h rfl
  all_goals
    rw [Ctx.expand_eq_flatMap hany]
    exact List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne]⟩

/-! ## The invariant -/

/-- **The `KU` premises of the node `n` at `#s` are logged before it in `C`**: for each, `C`
observes an action at a slot ordered before `#s` (`OrderedIn`) to which every solution of `C`'s
equations gives the normal form of the premise's `KU` (`ActsUnified`). -/
@[expose] def KULoggedBefore (T : GTheory Sig) (C : Ctx Sig) (s : TimeMetaId)
    (n : Node Sig) : Prop :=
  ∀ l t, n.premise? l = some (.KU t) →
    ∃ B j, Constraint.observed B j ∈ C ∧ ActsUnified T C (.KU t) B ∧ OrderedIn C j s

/-- **Every `KU` premise of a node has a `KU` logging ordered before the node**, under every
solution of the equations (`KULoggedBefore`).  A field of the invariant of reached contexts
(`Invariant.kuPremisesLogged`). -/
@[expose] def KUPremisesLogged (T : GTheory Sig) (ctx : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ ctx → KULoggedBefore T ctx s n

theorem KULoggedBefore.mono {C D : Ctx Sig} {s : TimeMetaId} {n : Node Sig}
    (h : KULoggedBefore T C s n) (hCD : ∀ c ∈ C, c ∈ D) : KULoggedBefore T D s n := fun l t hl => by
  obtain ⟨B, j, hB, hu, ho⟩ := h l t hl
  exact ⟨B, j, hCD _ hB, hu.mono hCD, ho.mono hCD⟩

/-- **The invariant**: a node is good where its `KU` premises are logged before it.  It constrains
nodes. -/
@[expose] def kuLoggedInv (T : GTheory Sig) : LocalInv Sig :=
  .ofNodes (KULoggedBefore T) fun h hC => h.mono hC

theorem holds_kuLoggedInv {ctx : Ctx Sig} :
    (kuLoggedInv T).Holds ctx ↔ KUPremisesLogged T ctx :=
  ⟨fun h s n hn => h _ hn s n rfl, fun h _ hc s n he => h s n (he ▸ hc)⟩

/-- A context without nodes, edges and chains has no node. -/
theorem kuPremisesLogged_of_withoutGraphB {ctx : Ctx Sig}
    (h : ctx.withoutGraphB = true) :
    KUPremisesLogged T ctx := fun _ _ hn => by
  simpa [Constraint.withoutGraph] using
    List.all_eq_true.mp h _ hn

/-- **The nodes of the part `X` of `C` have their `KU` premises logged before them in `C`.** -/
def KULoggedIn (T : GTheory Sig) (C X : Ctx Sig) : Prop :=
  ∀ s n, Constraint.node s n ∈ X → KULoggedBefore T C s n

theorem KULoggedIn.mono {C D X : Ctx Sig} (h : KULoggedIn T C X) (hCD : ∀ c ∈ C, c ∈ D) :
    KULoggedIn T D X := fun s n hn => (h s n hn).mono hCD

/-- What a part of `C` whose nodes have their `KU` premises logged in `C` has is good in `C`. -/
theorem KULoggedIn.good {C X : Ctx Sig} (h : KULoggedIn T C X) :
    ∀ d ∈ X, (kuLoggedInv T).Good C d :=
  fun _ hd s n hn => h s n (hn ▸ hd)

/-! ## The nodes the pieces add -/

/-- **A `KU` premise of the node of `isend` at one pattern** is the `KU` of the pattern, its only
premise. -/
theorem isend_premise? {t w : Sig.GTermPattern} {l : Nat}
    (h : (⟨AttackerRules.isend Sig, [t]⟩ : Node Sig).premise? l = some (.KU w)) : w = t := by
  match l, h with
  | 0, h =>
      simp only [Node.premise?, AttackerRules.isend, List.getElem?_cons_zero, Option.map_some,
        GFact.subst, Option.some.injEq, GFact.KU.injEq] at h
      exact h.symm
  | _ + 1, h => simp [Node.premise?, AttackerRules.isend] at h

/-- The node of `fr` at one pattern has no premise. -/
theorem fr_premise? {t : Sig.GTermPattern} {l : Nat} :
    (⟨TextbookAttacker.fr Sig, [t]⟩ : Node Sig).premise? l = none := by
  simp [Node.premise?, TextbookAttacker.fr]

/-- **A `coerce` has no `KU` premise**: its premise is a `KD`. -/
theorem coerce_premise? {t w : Sig.GTermPattern} {l : Nat} :
    (Node.ofSubst (AttackerRules.coerce Sig) fun _ => t).premise? l ≠ some (.KU w) := by
  rw [Node.premise?_ofSubst]
  match l with
  | 0 => simp [AttackerRules.coerce, GFact.subst]
  | _ + 1 => simp [AttackerRules.coerce]

section Exploit

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry] {C : Ctx Sig}

/-- **The exploitation of a `KU` premise logs it before its node** (`exploitAt`), where the
evidence says that every rule concluding a `KU` logs it. -/
theorem logged_exploitAt (hku : E.kuLogged = true) {s : TimeMetaId} {base : Nat}
    {t : Sig.GTermPattern} {l : Nat} (hsub : ∀ c ∈ exploitAt registry s base (.KU t) l, c ∈ C) :
    ∃ B j, Constraint.observed B j ∈ C ∧ ActsUnified T C (.KU t) B ∧ OrderedIn C j s := by
  simp only [exploitAt, hku, ↓reduceIte] at hsub
  exact ⟨.KU t, _, hsub _ List.mem_cons_self, fun _ _ => rfl,
    .inl (hsub _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- **The nodes the exploitation of a premise adds log their `KU` premises before them**: the
step of `isend` for an `In` premise logs its `KU` premise before it, and the step of `fr` for an
`Fr` premise has none. -/
theorem kuLoggedIn_exploitAt {s : TimeMetaId} {base : Nat} {P : GFactPattern Sig} {l : Nat}
    (hsub : ∀ c ∈ exploitAt registry s base P l, c ∈ C) :
    KULoggedIn T C (exploitAt registry s base P l) := by
  intro s' n hn
  cases P with
  | KU t =>
      simp only [exploitAt] at hn
      split at hn
      · simp [Constraint.observed, Constraint.ltIdx] at hn
      · cases hn
  | In t =>
      simp only [exploitAt] at hn hsub
      split at hn
      · rename_i hev
        simp only [hev, ↓reduceIte] at hsub
        simp only [nodeBody, List.cons_append, List.append_assoc, List.mem_cons,
          Constraint.node.injEq, List.mem_append, List.mem_map, reduceCtorEq, and_false,
          exists_false, Constraint.observed, Constraint.ltIdx, List.not_mem_nil, or_false] at hn
        obtain ⟨rfl, rfl⟩ := hn
        intro l' w hl
        obtain rfl := isend_premise? hl
        refine ⟨.KU w, ⟨base + 2 * l + 1⟩, hsub _ ?_, fun _ _ => rfl, .inl (hsub _ ?_)⟩ <;>
          simp [nodeBody, Constraint.observed, Constraint.ltIdx]
      · cases hn
  | Fr t =>
      simp only [exploitAt] at hn
      split at hn
      · simp only [nodeBody, List.cons_append, List.mem_cons, Constraint.node.injEq,
          List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
          Constraint.observed, List.not_mem_nil, or_false] at hn
        obtain ⟨rfl, rfl⟩ := hn
        intro l' w hl
        rw [fr_premise?] at hl
        cases hl
      · cases hn
  | Out _ | KD _ | K _ | ProtoFact _ _ => simp [exploitAt] at hn

/-- **The exploitation of a node's premises logs its `KU` premises before it**, where the evidence
says that every rule concluding a `KU` logs it. -/
theorem kuLoggedBefore_exploitPremises (hku : E.kuLogged = true) {n : Node Sig}
    {s : TimeMetaId} {base : Nat} (hsub : ∀ c ∈ exploitPremises registry n s base, c ∈ C) :
    KULoggedBefore T C s n := by
  intro l t hl
  have hmem : (GFactPattern.KU t, l) ∈ n.premises.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr
      (by simpa [Node.premises, Node.premise?, List.getElem?_map] using hl)
  exact logged_exploitAt registry hku fun c hc => hsub c (List.mem_flatMap.mpr ⟨_, hmem, hc⟩)

/-- **The nodes the exploitation of a node's premises adds log their `KU` premises before
them.** -/
theorem kuLoggedIn_exploitPremises {n : Node Sig} {s : TimeMetaId} {base : Nat}
    (hsub : ∀ c ∈ exploitPremises registry n s base, c ∈ C) :
    KULoggedIn T C (exploitPremises registry n s base) := fun s' n' hn' => by
  obtain ⟨⟨P, l⟩, hPl, hn'⟩ := List.mem_flatMap.mp hn'
  exact kuLoggedIn_exploitAt registry (fun c hc => hsub c (List.mem_flatMap.mpr ⟨_, hPl, hc⟩))
    s' n' hn'

/-- **A body whose one node is its first constraint, with that node's premises exploited**, logs
every node's `KU` premises before it, where the evidence says that every rule concluding a `KU`
logs it. -/
theorem kuLoggedIn_withExploit (hku : E.kuLogged = true) {body : Ctx Sig} {base : Nat}
    (hhead : ∀ s n, Constraint.node s n ∈ body → body.head? = some (.node s n))
    (hsub : ∀ c ∈ withExploit registry body base, c ∈ C) :
    KULoggedIn T C (withExploit registry body base) := by
  unfold withExploit at hsub ⊢
  split
  · rename_i s₀ n₀ rest
    intro s n hn
    rcases List.mem_append.mp hn with hn | hn
    · have h := hhead s n hn
      simp only [List.head?_cons, Option.some.injEq, Constraint.node.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact kuLoggedBefore_exploitPremises registry hku fun c hc =>
        hsub c (List.mem_append_right _ hc)
    · exact kuLoggedIn_exploitPremises registry (fun c hc => hsub c (List.mem_append_right _ hc))
        s n hn
  · rename_i hno
    intro s n hn
    have h := hhead s n hn
    obtain ⟨rest, rfl⟩ : ∃ rest, body = .node s n :: rest := by
      cases body with
      | nil => cases hn
      | cons c rest => exact ⟨rest, by simpa using h⟩
    exact absurd rfl (hno s n rest)

end Exploit

/-- The record of a rule firing for a goal has one node, its first constraint. -/
theorem head_unifiedRuleBody {lr : GLawfulProtocolRule Sig} {u : Unified Sig} {off : Nat}
    {p s : TimeMetaId} {n : Node Sig} (h : Constraint.node s n ∈ unifiedRuleBody lr u off p) :
    (unifiedRuleBody lr u off p).head? = some (.node s n) := by
  simp only [unifiedRuleBody, matchedRuleBody, Unified.equations, List.cons_append,
    List.mem_cons, Constraint.node.injEq, List.mem_append, List.mem_map, List.mem_filterMap,
    reduceCtorEq, and_false, exists_false, Constraint.observed, false_or] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨e, -, he⟩
  · rfl
  · split at he <;> cases he

/-- The record of a step is one node, its first constraint. -/
theorem head_stepRecord {lr : GLawfulProtocolRule Sig} {σ : TermMetaId → Sig.GTermPattern}
    {d s : TimeMetaId} {n : Node Sig} (h : Constraint.node s n ∈ stepRecord lr σ d) :
    (stepRecord lr σ d).head? = some (.node s n) := by
  rw [stepRecord, List.mem_singleton] at h
  rw [h]
  rfl

/-- The action `KU` of a pattern and of another have one normal form where the facts `KU` do. -/
theorem actKU_evalT_eq {t w : Sig.GTermPattern} {θ θ' : Sig.TermValuation}
    (h : (GFactPattern.KU t).evalT T θ = (GFactPattern.KU w).evalT T θ') :
    (GActionPattern.KU t).evalT T θ = (GActionPattern.KU w).evalT T θ' := by
  simp only [GFactPattern.evalT, T.normFact_eq, GFact.eval, GFact.mapTerms,
    GFact.KU.injEq] at h
  simp [GActionPattern.evalT, T.normAction_eq, GAction.eval, GAction.mapTerms, h]

/-- **A case of a graph source logs the `KU` premises of its nodes before them**, where its leaf
does with the goal behind it and the goal has no constraint but formulas, sort conditions and
normal-form conditions: the
case renames the leaf's nodes, observations, orderings, edges and chains alike, and leaves out
only constraints of the goal, renamed, which the using context has, an ordering in its expansion
(`GraphSource.goalAt`). -/
theorem kuLoggedIn_caseAt (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [RegistryEvidence registry]
    {g : GraphSource Sig} {next : Supply} {ctx : Ctx Sig} {u : EntryUse Sig} {leaf : Ctx Sig}
    (hgoal : g.goal.formulasSortsAndNormalB = true) (hgoalAt : g.goalAt registry ctx u = true)
    (hleaf : KUPremisesLogged T (leaf ++ g.goal)) :
    KULoggedIn T (((leaf.map (g.renameAt next u)).filter
        fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) ++ ctx)
      ((leaf.map (g.renameAt next u)).filter
        fun c => !(g.goal.map (g.renameAt next u)).contains c && !c.isSolved) := by
  set σ := useSubst u.termOf (goalMetas g.goal) next.term
  set ρ := useSlots u.slotOf (ctxSlotCeil g.goal) next.slot
  have hren : ∀ c, g.renameAt next u c = c.rename σ ρ := fun _ => rfl
  intro s n₁ hn₁
  obtain ⟨c, hc, hce⟩ := List.mem_map.mp (List.mem_filter.mp hn₁).1
  obtain ⟨s₀, n, rfl, rfl, rfl⟩ := Constraint.rename_eq_node (hren c ▸ hce)
  intro l t₁ hl
  rw [Node.premise?_rename] at hl
  obtain ⟨G, hG, hGt⟩ := Option.map_eq_some_iff.mp hl
  cases G with
  | KU t =>
      simp only [GFact.subst, GFact.KU.injEq] at hGt
      subst hGt
      obtain ⟨B, j, hB, hu, ho⟩ := hleaf s₀ n (List.mem_append_left _ hc) l t hG
      refine ⟨B.subst σ, ρ j, caseAt_atom registry hgoalAt hB rfl fun _ _ => nofun,
        fun θ hθ => ?_, ?_⟩
      · have := hu _ (caseAt_unifies registry hgoalAt hθ)
        rw [← GActionPattern.evalT_subst, ← GActionPattern.evalT_subst] at this
        exact this
      · rcases ho with ho | ⟨k, l', ho | ho⟩
        · rcases caseAt_atom_expand registry hgoalAt ho rfl with h | h
          · exact .inl (List.mem_append_left _ h)
          · exact (OrderedIn.of_mem_expand h).mono fun _ hd => List.mem_append_right _ hd
        · exact .inr ⟨k, l', .inl (List.mem_append_left _ (caseAt_keep hgoal ho rfl))⟩
        · exact .inr ⟨k, l', .inr (List.mem_append_left _ (caseAt_keep hgoal ho rfl))⟩
  | _ => simp [GFact.subst] at hGt

/-- **Every piece keeps the invariant**, where the evidence says that every rule concluding a `KU`
logs it: a step and a recorded step log the `KU` premises of their node, and of the step of
`isend` that exploits an `In` premise, before them; a `coerce` has no `KU` premise; a case of a
graph source renames a leaf that keeps it with its goal behind it; every other piece adds no
node. -/
theorem kuLogged_keeps (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [E : RegistryEvidence registry]
    {sources : List (GraphSource Sig)} (hku : E.kuLogged = true)
    (ht : (kuLoggedInv T).OnSources sources) :
    ∀ p : Piece Sig, p.Keeps registry sources (kuLoggedInv T) := by
  intro p
  cases p
  case step lr u off p base =>
    intro _ _ _ _ _ _ hp
    exact (kuLoggedIn_withExploit registry hku (fun _ _ => head_unifiedRuleBody)
      fun _ hc => hp hc).good
  case recorded lr u off d base =>
    intro _ _ _ _ _ _ hp
    refine KULoggedIn.good fun s n hn => ?_
    rcases List.mem_append.mp hn with hn | hn
    · exact kuLoggedIn_withExploit registry hku (fun _ _ => head_stepRecord)
        (fun c hc => hp (List.mem_append_left _ hc)) s n hn
    · have := cat_unifiedEquations hn
      simp [Constraint.cat] at this
  case coerce t j =>
    intro _ _ _ _ _ _ _ c hc
    simp only [Piece.denote, List.mem_singleton] at hc
    subst hc
    intro s n hn
    simp only [Constraint.node.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    exact fun _ _ hl => absurd hl coerce_premise?
  case imported g n u leaf =>
    intro _ _ _ hf _ hctx hp
    obtain ⟨rfl, hg, cs, hcs, hleaf, happ, -⟩ := hf
    simp only [GraphSource.appliesAt, Bool.and_eq_true] at happ
    exact ((kuLoggedIn_caseAt registry (ht g hg).1 happ.1.1
      (holds_kuLoggedInv.mp ((ht g hg).2 _ _ cs hcs leaf hleaf))).mono
      fun _ hd => (List.mem_append.mp hd).elim (fun h => hp h) fun h => hctx h).good
  all_goals exact Piece.keeps_of_framed registry sources rfl

/-! ## The rewrites -/

/-- A `KU` premise of a node with the rule of `n` is the rule's `KU` premise under the node's
instance, and so under `n`'s. -/
theorem premise?_KU_of_rule {n n' : Node Sig} {l : Nat} {t' : Sig.GTermPattern}
    (h : n'.premise? l = some (.KU t')) (hr : n'.rule = n.rule) :
    ∃ t₀ : Sig.GTermPattern, n.premise? l = some (.KU (t₀.subst n.σ)) ∧
      t' = t₀.subst n'.σ := by
  obtain ⟨P₀, hP₀, hP⟩ := Option.map_eq_some_iff.mp h
  rw [hr] at hP₀
  cases P₀ with
  | KU t₀ =>
      simp only [GFact.subst, GFact.KU.injEq] at hP
      exact ⟨t₀, by simp [Node.premise?, hP₀, GFact.subst], hP.symm⟩
  | _ => simp [GFact.subst] at hP

theorem substitute_ltIdx (T : GTheory Sig) (x : TermMetaId) (t : Sig.GTermPattern)
    (j s : TimeMetaId) :
    Constraint.substitute T x t (Constraint.ltIdx j s) = Constraint.ltIdx j s := by
  simp [Constraint.substitute, substFormula, Constraint.ltIdx, NNFFormula.subst, FormulaAtom.subst]

/-- **A substituted context, with the defining equation, keeps the invariant**: a solution of its
equations solves the defining equation, so it does not see the substitution, and solves the
context's equations; the observations are substituted with the nodes, and the orderings, edges
and chains are the context's. -/
theorem kuPremisesLogged_substitute (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    {ctx : Ctx Sig}
    {x : TermMetaId} {t : Sig.GTermPattern} {X : Ctx Sig}
    (hf : SubstituteFits registry ctx x t X) (hk : KUPremisesLogged T ctx) :
    KUPremisesLogged T (X ++ ctx.map (Constraint.substitute registry.theory x t)) := by
  intro s n' hn'
  obtain ⟨d, hd, hde⟩ : ∃ d ∈ ctx, Constraint.substitute registry.theory x t d = .node s n' := by
    rcases List.mem_append.mp hn' with h | h
    · have := hf.equations _ h
      simp [Constraint.cat] at this
    · exact List.mem_map.mp h
  obtain ⟨n, rfl, rfl⟩ := Constraint.substitute_eq_node hde
  intro l t' hl
  obtain ⟨t₀, hP, rfl⟩ := premise?_KU_of_rule (n := n) hl rfl
  obtain ⟨B, j, hB, hu, ho⟩ := hk s n hd l _ hP
  refine ⟨B.subst (substAt x t), j, ?_, fun θ hθ => ?_,
    (ho.map (substitute_ltIdx _ x t j s) (fun _ _ => rfl) fun _ _ => rfl).mono
      fun _ hd => List.mem_append_right _ hd⟩
  · have := List.mem_append_right X
      (List.mem_map_of_mem (f := Constraint.substitute registry.theory x t) hB)
    rwa [substitute_observed] at this
  · have hρ := evalT_substAt (hf.solves θ hθ)
    rw [GActionPattern.evalT_subst_of hρ, ← hu θ (unifies_of_substitute _ hθ (hf.solves θ hθ))]
    exact actKU_evalT_eq (Node.evalT_fact_subst hρ n (.KU t₀))

/-- **The invariant reads the graph up to its slots**: the renaming of a slot renames a node's slot,
the slot of an observation and the ends of an ordering, an edge and a chain alike, and keeps every
equation of terms. -/
theorem kuLoggedInv_keptBySlots {T : GTheory Sig} : (kuLoggedInv T).KeptBySlots := by
  intro s t C c hc u n hn l p hl
  obtain ⟨u', rfl, rfl⟩ := slotMap_eq_node hn
  obtain ⟨B, j, hB, hu, ho⟩ := hc u' n rfl l p hl
  refine ⟨B, slotTo s t j, List.mem_map.mpr ⟨_, hB, slotMap_observed s t B j⟩,
    fun θ hθ => hu θ (unifies_map_slotMap.mp hθ), ?_⟩
  rcases ho with ho | ⟨k, l', ho | ho⟩
  · exact .inl (List.mem_map.mpr ⟨_, ho, slotMap_ltIdx s t j u'⟩)
  · exact .inr ⟨k, l', .inl (List.mem_map.mpr ⟨_, ho, slotMap_edge s t j k u' l'⟩)⟩
  · exact .inr ⟨k, l', .inr (List.mem_map.mpr ⟨_, ho, slotMap_chain s t j k u' l'⟩)⟩

/-- **The substitution of a definition keeps the invariant**, for every carrier: it keeps the
defining equation, which every solution of the case solves (`kuPremisesLogged_substitute`). -/
theorem kuLogged_rewrites (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (kuLoggedInv registry.theory).Rewrites registry where
  substitute hf hk := holds_kuLoggedInv.mpr
    (kuPremisesLogged_substitute registry hf (holds_kuLoggedInv.mp hk))
  renameSlot {_ s t} _ h := LocalInv.holds_map_slots kuLoggedInv_keptBySlots s t h
  drop {C x t} hf hk := fun c hc s n hn l u hl => by
    subst hn
    obtain ⟨hcC, hxc⟩ := mem_filter_drop hf hc
    obtain ⟨B, j, hB, hu, ho⟩ := hk _ hcC s n rfl l u hl
    have hxu : x ∉ (GActionPattern.KU u).metas := by
      have := Node.not_mem_metas_premise (n := n) hxc hl
      simpa using this
    have hxB := not_mem_metas_of_observed (hf.2 _ hB (by
      cases he : isSubstEquation _ _ (Constraint.observed B j)
      · rfl
      · exact absurd (cat_of_isSubstEquation he) (by simp [Constraint.observed, Constraint.cat])))
    refine ⟨B, j, mem_filter_drop_of_cat hB (by simp [Constraint.observed, Constraint.cat]),
      evalT_eq_of_dropDefinition hf (fun _ => GActionPattern.evalT_update_of_not_mem hxu)
        (fun _ => GActionPattern.evalT_update_of_not_mem hxB) hu, ?_⟩
    rcases ho with ho | ⟨k, l', ho | ho⟩
    · exact .inl (mem_filter_drop_of_cat ho (by simp [Constraint.ltIdx, Constraint.cat]))
    · exact .inr ⟨k, l', .inl (mem_filter_drop_of_cat ho (by simp [Constraint.cat]))⟩
    · exact .inr ⟨k, l', .inr (mem_filter_drop_of_cat ho (by simp [Constraint.cat]))⟩
  dropSlot {C s t} _ hk := fun c hc u n hn l v hl => by
    subst hn
    obtain ⟨B, j, hB, hu, ho⟩ := hk _ (List.mem_filter.mp hc).1 u n rfl l v hl
    refine ⟨B, j, mem_filter_dropSlot hB (fun _ _ h => by simp [Constraint.observed] at h),
      fun θ hθ => hu θ (unifies_of_filter_dropSlot hθ), ?_⟩
    rcases ho with ho | ⟨k, l', ho | ho⟩
    · exact .inl (mem_filter_dropSlot ho (fun _ _ h => by simp [Constraint.ltIdx] at h))
    · exact .inr ⟨k, l', .inl (mem_filter_dropSlot ho (fun _ _ h => by cases h))⟩
    · exact .inr ⟨k, l', .inr (mem_filter_dropSlot ho (fun _ _ h => by cases h))⟩

/-- **Every replacement keeps the invariant**: it keeps every node, observation, ordering, edge
and chain, and every solution of its equations solves those of its context
(`ReplaceFits.solves`). -/
theorem kuLogged_replaces (registry : GRuleRegistry Sig) [RegistryCarrier registry] :
    (kuLoggedInv registry.theory).Replaces registry := ⟨fun hf h c hc => by
  rcases List.mem_append.mp hc with hc | hc
  · refine (kuLoggedInv registry.theory).off ?_
    rcases hf.added c hc with h' | h' | h' <;> rw [h'] <;> rfl
  · intro s n hcn l t hl
    obtain ⟨B, j, hB, hu, ho⟩ := h c (List.mem_filter.mp hc).1 s n hcn l t hl
    refine ⟨B, j, hf.keeps_others hB (by simp [Constraint.observed, Constraint.cat])
      (by simp [Constraint.observed, Constraint.cat]), fun θ hθ => hu θ (hf.solves θ hθ), ?_⟩
    rcases ho with ho | ⟨k, l', ho | ho⟩
    · exact .inl (hf.keeps_others ho (by simp [Constraint.ltIdx, Constraint.cat])
        (by simp [Constraint.ltIdx, Constraint.cat]))
    · exact .inr ⟨k, l', .inl (hf.keeps_others ho (by simp [Constraint.cat])
        (by simp [Constraint.cat]))⟩
    · exact .inr ⟨k, l', .inr (hf.keeps_others ho (by simp [Constraint.cat])
        (by simp [Constraint.cat]))⟩⟩

end Tamalean.Metatheory.Refutation.Search
